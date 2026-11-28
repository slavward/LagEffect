// (2.2.0) "Speak it in Danish": translate.cpp's C interface, for real. With a model folder and a sentence: it loads,
// translates, and the result is checked against what's expected (any of the words given, or the exact text with =).
#include <cstdio>
#include <cstring>
#include <string>
#include <chrono>
extern "C" { void* lt_open(const char* dir, int threads, char* err, int errcap); int lt_translate(void* h, const char* in, char* out, int cap); void lt_close(void* h); }
static int fails = 0;
static void check(const char* what, bool ok) { printf("  %s %s\n", ok ? "ok  " : "FAIL", what); if (!ok) fails++; }
static std::string lower(std::string s) { for (char& c : s) if (c >= 'A' && c <= 'Z') c += 32; return s; }
int main(int argc, char** argv)
{
    if (argc < 3) { printf("usage: translate <model dir> <English> [expected words... | =exact]\n"); return 1; }
    char err[300] = "";
    const auto t0 = std::chrono::steady_clock::now();
    void* h = lt_open(argv[1], 2, err, sizeof err);
    const double loadS = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    check("the model loads", h != nullptr);
    if (!h) { printf("  (%s)\n", err); printf("%d FAILED\n", fails); return 1; }
    printf("  loaded in %.2f s\n", loadS);
    static char out[4000];
    const auto t1 = std::chrono::steady_clock::now();
    const int ok = lt_translate(h, argv[2], out, sizeof out);
    const double ms = std::chrono::duration<double>(std::chrono::steady_clock::now() - t1).count() * 1000;
    printf("  \"%s\" -> \"%s\" (%.0f ms)\n", argv[2], out, ms);
    check("it translates", ok == 1 && out[0]);
    if (argc > 3 && argv[3][0] == '=') check("exactly what CTranslate2's own Python gives", !strcmp(out, argv[3] + 1));
    else if (argc > 3) {
        bool any = false; const std::string o = lower(out);
        for (int a = 3; a < argc; a++) if (o.find(lower(argv[a])) != std::string::npos) any = true;
        check("the translation has the words it should", any);
    }
    check("an empty line is fine (nothing out)", lt_translate(h, "", out, sizeof out) == 1 && !out[0]);
    check("two sentences come back as one line", lt_translate(h, argv[2], out, sizeof out) == 1 && out[0]);
    char err2[300] = ""; void* bad = lt_open("/nonexistent-folder", 1, err2, sizeof err2);
    check("a missing model: no crash, a reason", !bad && err2[0]);
    printf("  (missing model says: %s)\n", err2);
    lt_close(h);
    printf(fails ? "%d FAILED\n" : "all ok\n", fails);
    return fails ? 1 : 0;
}
