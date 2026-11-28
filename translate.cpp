// translate.cpp (2.2.0): English text into another language, on this PC, for the TTS voice ("Speak it in Danish").
// CTranslate2 (MIT licence) runs the translation model; SentencePiece (Apache 2.0) cuts the text into the model's word
// pieces and joins them back. Built on its own (C++17, which LagEffect.cpp isn't) behind a small C interface.
// The model: quickmt-en-da (CC BY 4.0), a CTranslate2 model with SentencePiece vocabularies; loaded as 8-bit (int8)
// so it needs a quarter of the memory and runs faster on the processor.
#include <cstdint>                              // (before SentencePiece 0.2.0's header, which uses uint32_t without it)
#include <ctranslate2/translator.h>
#include <ctranslate2/models/model_reader.h>
#include <sentencepiece_processor.h>
#include <fstream>
#include <sstream>
#include <memory>
#include <string>
#include <vector>
#include <cstring>
#include <cstdio>

#ifdef _WIN32
typedef wchar_t lt_char;
static std::wstring LtJoin(const lt_char* dir, const std::string& name)   // (the folder can have any letters: Windows' wide names)
{
    std::wstring w(dir);
    if (!w.empty() && w.back() != L'\\' && w.back() != L'/') w += L'\\';
    for (unsigned char c : name) w += (wchar_t)c;   // (the model's own file names are plain ASCII)
    return w;
}
#else
typedef char lt_char;
static std::string LtJoin(const lt_char* dir, const std::string& name)
{
    std::string s(dir);
    if (!s.empty() && s.back() != '/') s += '/';
    return s + name;
}
#endif

namespace {
class LtReader : public ctranslate2::models::ModelReader {   // the model's files, opened by their wide names
public:
    explicit LtReader(const lt_char* dir) : _dir(dir) {}
    std::string get_model_id() const override { return "translate"; }
    std::unique_ptr<std::istream> get_file(const std::string& filename, const bool binary) override
    {
        auto f = std::make_unique<std::ifstream>(LtJoin(_dir.c_str(), filename).c_str(), binary ? std::ios::in | std::ios::binary : std::ios::in);
        if (!f->is_open()) return nullptr;
        return f;
    }
private:
#ifdef _WIN32
    std::wstring _dir;
#else
    std::string _dir;
#endif
};

struct Lt {
    std::unique_ptr<ctranslate2::Translator> tr;
    sentencepiece::SentencePieceProcessor src, tgt;
};

bool LtReadAll(const lt_char* dir, const char* name, std::string& out)
{
    std::ifstream f(LtJoin(dir, name).c_str(), std::ios::in | std::ios::binary);
    if (!f.is_open()) return false;
    std::ostringstream ss; ss << f.rdbuf(); out = ss.str();
    return !out.empty();
}

void LtErr(char* err, int cap, const char* what)
{
    if (err && cap > 0) { std::snprintf(err, (size_t)cap, "%s", what); }
}

// Sentences (on . ! ? and line ends), so each goes through the model the length it was trained on
std::vector<std::string> LtSentences(const char* text)
{
    std::vector<std::string> out; std::string cur;
    for (const char* p = text; *p; p++) {
        cur += *p;
        const bool end = *p == '.' || *p == '!' || *p == '?' || *p == '\n';
        if (end && (p[1] == ' ' || p[1] == '\n' || !p[1])) {
            size_t a = cur.find_first_not_of(" \n\t"); if (a != std::string::npos) out.push_back(cur.substr(a));
            cur.clear();
        }
    }
    size_t a = cur.find_first_not_of(" \n\t"); if (a != std::string::npos) out.push_back(cur.substr(a));
    return out;
}
}   // namespace

extern "C" {

// Opens the model in dir (model.bin, config.json, the two vocabularies, src.spm.model, tgt.spm.model). threads: how many
// processor threads it may use. nullptr if it can't (err says why).
void* lt_open(const lt_char* dir, int threads, char* err, int errcap)
{
    try {
        auto h = std::make_unique<Lt>();
        std::string s;
        if (!LtReadAll(dir, "src.spm.model", s) || !h->src.LoadFromSerializedProto(s).ok()) { LtErr(err, errcap, "src.spm.model couldn't be read"); return nullptr; }
        if (!LtReadAll(dir, "tgt.spm.model", s) || !h->tgt.LoadFromSerializedProto(s).ok()) { LtErr(err, errcap, "tgt.spm.model couldn't be read"); return nullptr; }
        ctranslate2::models::ModelLoader loader(std::make_shared<LtReader>(dir));
        loader.device = ctranslate2::Device::CPU;
        loader.compute_type = ctranslate2::ComputeType::INT8;
        ctranslate2::ReplicaPoolConfig cfg;
        cfg.num_threads_per_replica = threads > 0 ? (size_t)threads : 1;
        h->tr = std::make_unique<ctranslate2::Translator>(loader, cfg);
        return h.release();
    } catch (const std::exception& e) {
        LtErr(err, errcap, e.what());
    } catch (...) {
        LtErr(err, errcap, "the translation model couldn't be loaded");
    }
    return nullptr;
}

// in: English (UTF-8). out: the translation (UTF-8). 1 = ok.
int lt_translate(void* handle, const char* in, char* out, int cap)
{
    if (!handle || !in || !out || cap <= 0) return 0;
    out[0] = 0;
    Lt& h = *(Lt*)handle;
    try {
        const std::vector<std::string> sents = LtSentences(in);
        if (sents.empty()) return 1;
        std::vector<std::vector<std::string>> batch;
        for (const std::string& t : sents) { std::vector<std::string> pieces; h.src.Encode(t, &pieces); batch.push_back(pieces); }
        ctranslate2::TranslationOptions opt;
        opt.beam_size = 3;                       // (a little wider than greedy: better words, still quick on short lines)
        opt.max_decoding_length = 200;
        opt.max_input_length = 400;
        const std::vector<ctranslate2::TranslationResult> res = h.tr->translate_batch(batch, opt);
        std::string all;
        for (const auto& r : res) {
            if (r.hypotheses.empty()) continue;
            std::string t; h.tgt.Decode(r.hypotheses[0], &t);
            if (t.empty()) continue;
            if (!all.empty()) all += ' ';
            all += t;
        }
        std::snprintf(out, (size_t)cap, "%s", all.c_str());
        return 1;
    } catch (...) {
        return 0;
    }
}

void lt_close(void* handle)
{
    delete (Lt*)handle;
}

}   // extern "C"
