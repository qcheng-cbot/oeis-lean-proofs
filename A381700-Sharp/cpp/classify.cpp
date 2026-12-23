// Exhaustive check for OEIS A381700 (= n A381946) outside the equality family.
// C++17, no special libraries. OpenMP is optional. No floating point.
// With no arguments checks all suffixes. With arguments LO HI checks
// the subrange LO <= n mod 1000 < HI of suffixes (1 <= LO < HI <= 1000).
// A zero units digit is removed by the trailing-zero lemma.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <string>

namespace {
using word = std::uint16_t;
using count_t = std::uint64_t;
constexpr int B = 2331;
constexpr int limit = 64; // hitting the limit without a proof is an error
constexpr int batch = 64;
constexpr int sizeK = ((B+batch-1)/batch)*batch;
constexpr word ALL = (1u<<10)-1;
static_assert(10*B <= UINT16_MAX);

word digits[B+1]; // ordinary decimal digits, with the empty set for zero
alignas(64) word add[10][sizeK];
int used = 0;

void initialize() {
    for (int k=1; k<=B; ++k)
        digits[k] = digits[k/10] | (1u<<(k%10));
    for (int k=B; k>=1; --k) {
        if (!(digits[k] & 0x3fc)) continue; // no digit 2..9
        for (int d=0; d<10; ++d) add[d][used] = d*k;
        ++used;
    }
    if (!used || used>sizeK) std::abort();
    // Pad the last batch with copies of the first multiplier.
    for (int j=used; j<sizeK; ++j)
        for (int d=0; d<10; ++d) add[d][j] = add[d][0];
}

struct alignas(64) State {
    word carry[sizeK], seen[sizeK]; // independent long multiplications
    int pattern;                   // state of the equality-family test
    word input;                    // all input digits, including zero
};

// Return false as soon as any product suffix already contains all digits.
// On this return the partial new state is never used.
bool extend(const State& a, State& b, int d) {
    // Reading from the right, match a periodic string of digits.
    // States 0..19 are matching lengths. State 19 accepts. On the next
    // matching input it becomes 9, since 20 - 11 = 9. State 20 is dead.
    constexpr char period[] = "78593614000";
    int p=a.pattern;
    b.pattern=(p==20 || d!=period[p%11]-'0') ? 20 : (p==19 ? 9 : p+1);
    b.input = a.input | (1u<<d);
    for (int start=0; start<sizeK; start+=batch) {
        word complete=0;
        #pragma omp simd reduction(|:complete)
        for (int j=start; j<start+batch; ++j) {
            word t = a.carry[j] + add[d][j];
            b.carry[j] = t/10;
            b.seen[j] = a.seen[j] | (1u<<(t%10));
            complete |= (b.seen[j]==ALL);
        }
        if (complete) return false;
    }
    return true;
}

// Terminate the input here, writing the remaining carry without padding.
bool covered(const State& s) {
    for (int j=0; j<used; ++j)
        if ((s.input & (s.seen[j] | digits[s.carry[j]])) == s.input)
            return true;
    return false;
}

struct Tally {
    count_t reached=0, full=0, terminal=0, repeat=0, expanded=0;
    void operator+=(const Tally& a) {
        reached+=a.reached; full+=a.full; terminal+=a.terminal;
        repeat+=a.repeat; expanded+=a.expanded;
    }
};
using Stats=std::array<Tally,limit+1>;

struct Check {
    State path[limit+1]; // path[0] is the empty input
    int digit[limit+1];
    Stats stats{};
    Check() { path[0]=State{}; }

    [[noreturn]] void fail(int l, const char* reason) const {
        std::string n;
        for (int i=l; i>0; --i) n += char('0'+digit[i]);
        std::cerr<<"FAIL "<<reason<<" at "<<n<<"\n";
        std::abort();
    }

    // A repeat applies only to STRICT extensions. The input ending at
    // this node must be tested before any pruning by a repeated state.
    bool repeat(int l) const {
        const State& now = path[l];
        for (int i=l-1; i>=1; --i) {
            const State& old=path[i];
            if (now.input!=old.input) break; // nested digit sets
            if (now.pattern!=old.pattern) continue;
            if (now.carry[0]!=old.carry[0]) continue;
            if (std::equal(now.carry,now.carry+used,old.carry)) return true;
        }
        return false;
    }

    void visit(int l, int d) {
        Tally& s=stats[l];
        ++s.reached;
        digit[l]=d;
        if (!extend(path[l-1],path[l],d)) { ++s.full; return; }
        if (d!=0) {
            ++s.terminal;
            if (!covered(path[l]) && path[l].pattern!=19)
                fail(l,"no multiplier outside the family");
        }
        if (l>=10 && repeat(l)) { ++s.repeat; return; }
        if (l==limit) fail(l,"unresolved branch");
        ++s.expanded;
        for (int next=0; next<=9; ++next) visit(l+1,next);
    }

    // Suffixes 001 through 999, with nonzero units digit. Each shorter
    // node is counted and tested only for its zero-padded representative.
    void shard(int low) {
        for (int l=1; l<=3; ++l) {
            int d=low%10;
            low/=10;
            digit[l]=d;
            if (!extend(path[l-1],path[l],d)) fail(l,"bad initialization");
            if (low==0) {
                ++stats[l].reached;
                ++stats[l].expanded;
                if (d!=0) {
                    ++stats[l].terminal;
                    if (!covered(path[l])) fail(l,"no multiplier");
                }
            }
        }
        for (int d=0; d<=9; ++d) visit(4,d);
    }
};
} // namespace

int main(int argc, char** argv) {
    if (argc!=1 && argc!=3) return 2;
    int lo=argc==1?1:std::stoi(argv[1]), hi=argc==1?1000:std::stoi(argv[2]);
    if (lo<1 || hi>1000 || lo>=hi) return 2;
    initialize();
    Stats total{};
    int finished=0;
    #pragma omp parallel
    {
        auto work=std::make_unique<Check>();
        #pragma omp for schedule(dynamic,1)
        for (int low=lo; low<hi; ++low)
            if (low%10!=0) {
                work->shard(low);
                #pragma omp critical
                {
                    ++finished;
                    if (finished%50==0) std::cerr<<"suffixes checked: "<<finished<<"\n";
                }
            }
        #pragma omp critical
        for (int i=1;i<=limit;++i) total[i]+=work->stats[i];
    }
    std::cout<<"B "<<B<<" multipliers "<<used<<" suffix_range "<<lo<<" "<<hi<<"\n"
             <<"length reached full terminal repeat expanded\n";
    for (int i=1;i<=limit;++i) {
        auto s=total[i];
        if (s.reached!=s.full+s.repeat+s.expanded) return 3;
        if (lo==1 && hi==1000 && s.reached!=(i==1?9:10*total[i-1].expanded)) return 4;
        if (s.reached) std::cout<<i<<" "<<s.reached<<" "<<s.full<<" "<<s.terminal
                                <<" "<<s.repeat<<" "<<s.expanded<<"\n";
    }
    std::cout<<(lo==1 && hi==1000?"ALL":"PARTIAL")<<" PASS\n";
}
