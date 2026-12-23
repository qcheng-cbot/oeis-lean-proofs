// Standalone review of the classification. Standard C++17, no OpenMP.
// Each worker starts from one units digit. All arithmetic is integral.
// The helper tables count absent digits, including an extra nonzero
// marker at forbidden multipliers, so they cannot trigger a complete row.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <numeric>
#include <string>
#include <thread>
#include <vector>

namespace {
constexpr int B = 2331, cap = 64, batch = 128;
constexpr int N = ((B+batch)/batch)*batch;
using Word = std::uint16_t;
constexpr Word all = 1023, banned = 1024;
Word missing[N];
struct alignas(64) Row { Word carry[N], left[N], need; };

struct Review {
    Row row[cap+1] {};
    std::string path;  // units first
    std::vector<std::string> exceptions;
    std::uint64_t visited = 0, folded = 0;
    int longest = 0;

    // Compare the literal digits on demand. No state machine.
    bool fits(int size) const {
        constexpr char block[] = "00041639587";
        for (int r=0; r<size; ++r)
            if (path[r] != block[10-r%11]) return false;
        return true;
    }
    // For suffix fraction x, each carry is floor(k*x). All vary in
    // the same direction, so equal sums force coordinatewise equality.
    static unsigned sum(const Row& a) {
        return std::accumulate(a.carry+1,a.carry+B+1,0u);
    }
    bool can_fold(int j) const {
        const auto& a = row[j];
        for (int i=1; i<j; ++i) {
            const auto& b = row[i];
            if (a.need!=b.need || a.carry[B]!=b.carry[B]) continue;
            if (sum(a)!=sum(b)) continue;
            // No extension of a mismatched prefix can be exceptional.
            // For a matching prefix, keep the exact phase after 19.
            if (!fits(i) || (i>=19 && (j-i)%11==0 && fits(j))) return true;
        }
        return false;
    }
    static bool at_end(const Row& a) {
        for (int k=1; k<=B; ++k)
            if (!(a.left[k] & banned) && !(a.left[k] & missing[a.carry[k]] & a.need))
                return true;
        return false;
    }
    [[noreturn]] void reject(const char* why) const {
        std::cerr << why << " " << std::string(path.rbegin(),path.rend()) << "\n";
        std::abort();
    }
    void search(int j, int d) {
        ++visited;
        longest = std::max(j,longest);
        const auto& a = row[j-1];
        auto& b = row[j];
        for (int off=0; off<N; off+=batch) {
            Word done = 0;
            for (int k=off; k<off+batch; ++k) {
                Word t = a.carry[k] + k*d;
                b.carry[k] = t/10;
                b.left[k] = a.left[k] & ~(1u<<(t%10));
                done |= (b.left[k]==0);
            }
            if (done) return;
        }
        path.push_back(char('0'+d));
        b.need = a.need | (1u<<d);
        if (d!=0 && !at_end(b)) {
            if (j<19 || (j-19)%11!=0 || !fits(j)) reject("outside family");
            exceptions.emplace_back(path.rbegin(),path.rend());
        }
        if (can_fold(j)) ++folded;
        else {
            if (j==cap) reject("unfinished");
            for (int next=0; next<10; ++next) search(j+1,next);
        }
        path.pop_back();
    }
    void run(int units) {
        for (int k=0; k<N; ++k) {
            bool allowed = k<=B && (missing[k] & 1020)!=1020;
            row[0].left[k] = allowed ? all : all|banned;
        }
        search(1,units);
    }
};
} // namespace
int main() {
    static_assert(10*N < UINT16_MAX && B*B < UINT32_MAX);
    for (int n=0; n<N; ++n) {
        missing[n]=all;  // a zero carry appends nothing
        if (n) for (char c: std::to_string(n)) missing[n] &= ~(1u<<(c-'0'));
    }
    std::array<std::unique_ptr<Review>,9> audit;
    std::vector<std::thread> threads;
    for (int u=1; u<=9; ++u) {
        audit[u-1]=std::make_unique<Review>();
        threads.emplace_back(&Review::run,audit[u-1].get(),u);
    }
    for (auto& t: threads) t.join();
    int u=0;
    std::cout << "units visited folded depth\n";
    for (const auto& a: audit) {
        std::cout << ++u << " " << a->visited << " " << a->folded << " " << a->longest << "\n";
        for (const auto& s: a->exceptions) std::cout << "exception " << s << "\n";
    }
    std::cout << "ALL PASS\n";
}
