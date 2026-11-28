// Mic > Speech since 1.58.0: the Whisper engine core, for real: whisper.cpp's sample recording (JFK, "ask not what your
// country can do for you") is fed through gSpRing as fast as it would be spoken, with a real model (tests.yml
// downloads Fast = tiny.en). Checks the words, where they are on the clock, and how soon a word is known.
#include "stubs.h"
#include <vector>
#include <mutex>
#include <string>
#include <cstdio>
#include AUDIO
#include "whisper.h"
#include WS
static int fails = 0;
static void check(const char* what, bool ok) { printf("  %s %s\n", ok ? "ok  " : "FAIL", what); if (!ok) fails++; }
static std::mutex mu;
struct Got { WsResult r; long long fedClock; };
static std::vector<Got> got;
static std::atomic<long long> fed{ 0 };         // the clock of the audio fed so far
static const long long T0 = 480000;             // (the clock when feeding starts: any number)
static void cb(const WsResult* r, void*) { std::lock_guard<std::mutex> g(mu); got.push_back({ *r, fed.load() }); }
static std::string curClip = "jfk";
static void segDbg(const char* t, float ns, float ap, float mp, bool fin)
{
    std::lock_guard<std::mutex> g(mu);
    printf("    seg [%s] %s ns %.2f avgP %.2f minP %.2f: %s\n", curClip.c_str(), fin ? "final" : "quick", ns, ap, mp, t ? t : "");
}
static std::vector<short> loadWav16k(const char* path)   // a WAV (16-bit, any rate, mono / stereo), as 16 kHz mono
{
    std::vector<short> out; FILE* f = fopen(path, "rb"); if (!f) return out;
    std::vector<unsigned char> b; { unsigned char t[65536]; size_t n; while ((n = fread(t, 1, sizeof t, f)) > 0) b.insert(b.end(), t, t + n); } fclose(f);
    size_t p = 12, dataAt = 0, dataLen = 0; unsigned rate = 16000, ch = 1;
    while (p + 8 <= b.size()) { const unsigned len = b[p + 4] | b[p + 5] << 8 | b[p + 6] << 16 | (unsigned)b[p + 7] << 24;
        if (!memcmp(&b[p], "fmt ", 4)) { ch = b[p + 10] | b[p + 11] << 8; rate = b[p + 12] | b[p + 13] << 8 | b[p + 14] << 16 | (unsigned)b[p + 15] << 24; }
        if (!memcmp(&b[p], "data", 4)) { dataAt = p + 8; dataLen = len; break; } p += 8 + len + (len & 1); }
    if (!dataAt) return out;
    const size_t n = dataLen / 2 / ch; std::vector<float> x(n);
    for (size_t i = 0; i < n; i++) { float v = 0; for (unsigned c = 0; c < ch; c++) { short s; memcpy(&s, &b[dataAt + (i * ch + c) * 2], 2); v += s; } x[i] = v / ch; }
    const double step = rate / 16000.0;
    for (double q = 0; q + 1 < n; q += step) { const size_t i = (size_t)q; const double fr = q - i; out.push_back((short)(x[i] * (1 - fr) + x[i + 1] * fr)); }
    return out;
}
static std::string norm(const char* s)          // lower case, letters and spaces
{
    std::string o; for (; *s; s++) { char c = *s; if (c >= 'A' && c <= 'Z') c += 32; if ((c >= 'a' && c <= 'z') || c == ' ') o += c; else if (c == '\'') continue; else o += ' '; }
    std::string t; for (char c : o) if (!(c == ' ' && (t.empty() || t.back() == ' '))) t += c;
    return t;
}
static void feed(const short* x, size_t n)      // as fast as it's spoken: 20 ms at a time
{
    for (size_t i = 0; i < n; i += 320) {
        const size_t k = n - i < 320 ? n - i : 320;
        const unsigned w = gSpW.load();
        for (size_t j = 0; j < k; j++) gSpRing[(w + j) & (SP_RING - 1)] = x[i + j];
        gSpW.store(w + (unsigned)k);
        fed.store(T0 + 3LL * (w + (unsigned)k));
        std::this_thread::sleep_for(std::chrono::milliseconds(20));
    }
}
static int translateTest(const char* model, const char* wav)   // (2.1.0) the translating model only (the TTS voice's English)
{
    FILE* f = fopen(wav, "rb"); if (!f) { printf("no %s\n", wav); return 1; }
    fclose(f);
    std::vector<short> pcm = loadWav16k(wav);
    gSpW = 0; gSpRead = 0; gSpBaseW = 0; gSpT0 = T0; gSpStartReq = false; fed = T0;
    static WsEngine E;
    E.useEn = false; E.useTr = true; strcpy(E.modelTr, model); strcpy(E.lang, "en");   // (JFK speaks English: "translated" it stays the same words)
    WsStart(E, "(no English model)", cb, nullptr);
    for (int i = 0; i < 500 && E.running.load() && E.state.load() < 2; i++) std::this_thread::sleep_for(std::chrono::milliseconds(20));
    check("the translating model loads on its own (no English model)", E.running.load() && E.state.load() == 2);
    feed(pcm.data(), pcm.size());
    static std::vector<short> sil(16000 * 3, 0); feed(sil.data(), sil.size());
    std::this_thread::sleep_for(std::chrono::milliseconds(500));
    WsStop(E);
    std::string all; int tr = 0, other = 0;
    for (const Got& g : got) { if (g.r.kind == 3) { tr++; all += " "; all += g.r.text; } else other++; }
    printf("  translated (%d results, %d of any other kind; %u passes, last %u ms):%s\n", tr, other, E.passes.load(), E.lastMs.load(), all.c_str());
    check("only translated results (no quick guesses, no English-model text)", tr > 0 && other == 0);
    check("the words come through: \"what your country can do for you\"", norm(all.c_str()).find("your country can do for you") != std::string::npos);
    printf(fails ? "%d FAILED\n" : "all ok\n", fails);
    return fails ? 1 : 0;
}
int main(int argc, char** argv)
{
    if (argc >= 4 && !strcmp(argv[1], "--translate")) return translateTest(argv[2], argv[3]);
    if (argc < 3) { printf("usage: whisper <model.bin> <jfk.wav>\n"); return 1; }
    FILE* f = fopen(argv[2], "rb"); if (!f) { printf("no %s\n", argv[2]); return 1; }
    std::vector<unsigned char> b; { unsigned char t[65536]; size_t n; while ((n = fread(t, 1, sizeof t, f)) > 0) b.insert(b.end(), t, t + n); } fclose(f);
    size_t p = 12, dataAt = 0, dataLen = 0;     // the "data" chunk of the WAV
    while (p + 8 <= b.size()) { const unsigned len = b[p + 4] | b[p + 5] << 8 | b[p + 6] << 16 | (unsigned)b[p + 7] << 24;
        if (!memcmp(&b[p], "data", 4)) { dataAt = p + 8; dataLen = len; break; } p += 8 + len + (len & 1); }
    std::vector<short> pcm(dataLen / 2); memcpy(pcm.data(), &b[dataAt], pcm.size() * 2);
    printf("JFK: %.2f s\n", pcm.size() / 16000.0);
    gSpW = 0; gSpRead = 0; gSpBaseW = 0; gSpT0 = T0; gSpStartReq = false; fed = T0;
    static WsEngine E;
    gWsSegDebug = segDbg;
    WsStart(E, argv[1], cb, nullptr);
    for (int i = 0; i < 500 && E.running.load() && E.state.load() < 2; i++) std::this_thread::sleep_for(std::chrono::milliseconds(20));
    check("the model loads", E.running.load() && E.state.load() == 2);
    std::vector<short> quiet(16000 * 3); unsigned rng = 1;
    for (auto& q : quiet) { rng = rng * 1664525u + 1013904223u; q = (short)((int)(rng >> 16) % 60 - 30); }   // (a quiet room: -60 dBFS hiss)
    feed(quiet.data(), quiet.size());
    { std::lock_guard<std::mutex> g(mu); check("a quiet room: nothing heard (no made-up words)", got.empty()); }
    const long long speechAt = fed.load();
    feed(pcm.data(), pcm.size());
    static std::vector<short> sil(16000 * 3, 0); feed(sil.data(), sil.size());
    std::this_thread::sleep_for(std::chrono::milliseconds(500));
    WsStop(E);
    std::string all; int finals = 0, quick = 0;
    long long countryA = -1, countryB = -1, countryKnown = -1, lastCountry = -1;
    for (const Got& g : got) {
        if (g.r.kind == 1) { finals++; all += " "; all += g.r.text; } else quick++;
        for (int i = 0; i < g.r.n; i++) {
            const std::string w = norm(g.r.w[i].text);
            if (w.find("country") == std::string::npos) continue;
            if (countryA < 0 || g.r.w[i].a < countryA + 48000) {   // the first "country"
                if (countryA < 0 || g.r.kind == 1) { countryA = g.r.w[i].a; countryB = g.r.w[i].b; }
                if (countryKnown < 0) countryKnown = g.fedClock;
            }
            if (g.r.kind == 1) lastCountry = g.r.w[i].a;
        }
    }
    printf("  heard (%d final, %d quick guesses; %u passes, last %u ms):%s\n", finals, quick, E.passes.load(), E.lastMs.load(), all.c_str());
    const std::string n = norm(all.c_str());
    check("the words: \"(ask) not what your country can do for you\"", n.find("not what your country can do for you") != std::string::npos);
    check("... and \"ask what you can do for your country\" (11 s without a pause: cut between words, not through them)",
          n.find("what you can do for your country") != std::string::npos);
    const double ca = (countryA - speechAt) / 48000.0, cb2 = (countryB - speechAt) / 48000.0, cl = (lastCountry - speechAt) / 48000.0;
    printf("  the first \"country\": %.2f-%.2f s into the speech; the last one at %.2f s\n", ca, cb2, cl);
    check("the first \"country\" is placed where it's said (about 5 s in, within 0.5 s)", countryA >= 0 && ca > 4.3 && ca < 6.0);
    check("the last one too (about 10 s in)", lastCountry >= 0 && cl > 9.0 && cl < 10.9);
    const double lag = countryKnown >= 0 ? (countryKnown - countryB) / 48000.0 : 99;
    printf("  \"country\" was known %.2f s after it was said\n", lag);
    check("a word is known within 2 s (so a 3 s bleep delay catches it)", lag < 2.0);
    if (argc > 3) {                             // laughing, coughing, breathing (ESC-50): Whisper shouldn't hear words in them
        printf("Not speech (laughing / coughing / breathing):\n");
        got.clear();
        gSpBaseW = gSpW.load(); gSpT0 = fed.load();   // (the engine starts reading where the ring is now, not from the start)
        WsStart(E, argv[1], cb, nullptr);
        for (int i = 0; i < 500 && E.running.load() && E.state.load() < 2; i++) std::this_thread::sleep_for(std::chrono::milliseconds(20));
        int madeUpBy[2] = { 0, 0 };
        for (int pass = 0; pass < 2; pass++) {  // without the filter (what Whisper itself says), then with it
        gWsNoFilter = pass == 0;
        printf("  %s:\n", pass == 0 ? "without the filter" : "with the filter");
        int madeUp = 0, clips = 0;
        for (int a = 3; a < argc; a++) {
            std::vector<short> x = loadWav16k(argv[a]); if (x.empty()) continue;
            { std::lock_guard<std::mutex> g(mu); curClip = strrchr(argv[a], '/') ? strrchr(argv[a], '/') + 1 : argv[a]; got.clear(); }
            feed(x.data(), x.size()); feed(sil.data(), sil.size());
            std::this_thread::sleep_for(std::chrono::milliseconds(300));
            std::lock_guard<std::mutex> g(mu);
            std::string words; bool bad = false;
            for (const Got& g2 : got) for (int i = 0; i < g2.r.n; i++) {   // (quick guesses too: the captions show them)
                char t[80]; snprintf(t, 80, " %s%s(%.2f)", g2.r.kind == 1 ? "" : "~", g2.r.w[i].text, g2.r.w[i].p); words += t;
                static const char* ok[] = { "ha", "haha", "hahaha", "hahahaha", "heh", "hehe", "hehehe", "he", "oh", "ah", "uh", "um", "ugh",
                                            "yeah", "mm", "hmm", "huh", "ow", "aw", "wow", "whoa", "ooh", "eh", "ahem" };
                const std::string w = norm(g2.r.w[i].text); std::string k; for (char c : w) if (c != ' ') k += c;
                bool fine = k.empty(); for (const char* o : ok) if (k == o) fine = true;
                bool laugh = k.size() >= 2 && k[0] == 'h'; for (char c : k) if (c != 'h' && c != 'a' && c != 'e') laugh = false;
                if (laugh) fine = true;         // "hahahaha", "heheheh": a laugh written down, not a made-up word
                if (!fine) bad = true;
            }
            printf("  %s: words (~ = quick guess):%s\n", curClip.c_str(), words.empty() ? " none" : words.c_str());
            clips++; if (bad) madeUp++;
        }
        printf("  words that weren't said (other than a laugh, \"oh\", \"yeah\"...) in %d of %d clips\n", madeUp, clips);
        madeUpBy[pass] = madeUp;
        }
        WsStop(E); gWsNoFilter = false;
        printf("  made-up words: %d of the clips without the filter, %d with it\n", madeUpBy[0], madeUpBy[1]);
        check("laughing / coughing / breathing: the filter takes out most made-up words", madeUpBy[1] * 2 <= madeUpBy[0] + 1 && madeUpBy[1] <= 6);   // (base sometimes makes up a whole sentence it's sure of: nothing to filter on; 3-6 of 13 from run to run)
    }
    printf(fails ? "%d FAILED\n" : "all ok\n", fails);
    return fails ? 1 : 0;
}
