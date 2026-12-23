"""Short independent checks for A381700, with no dependency beyond Python 3.

This script checks witnesses, example counts and the structure of saved logs.
Running it alone does not check the universal quantifier. See README.md.
"""
import collections
from pathlib import Path
from random import Random

M = 41_639_587
P = 10**11
N = 4_163_958_700_041_639_587
K = 2332
DIRECTORY = Path(__file__).resolve().parent


def good(k):
    return k > 0 and any(c not in "01" for c in str(k))


def admissible(n, k):
    return good(k) and set(str(n)).issubset(str(n*k))


def b(n):
    return next(k for k in range(1, K+1) if admissible(n, k))


def witness_tests():
    assert N == M*(P+1)
    assert K*M == 97_103_516_884 < P
    assert K*N == 9_710_351_688_497_103_516_884
    assert set(str(K*N)) == set(str(N)) == set("013456789")
    assert not good(1001) and not good(1111)
    assert good(20) and good(1200)
    assert sum(not good(k) for k in range(1, K)) == 15
    failed = collections.Counter()
    for k in range(1, K):
        if good(k):
            missing = set(str(N)) - set(str(k*N))
            assert missing
            failed[min(missing)] += 1
    assert [failed[str(d)] for d in range(10)] == [701,547,0,370,242,193,110,71,50,32]
    print("Smaller multipliers by least missing digit:", dict(sorted(failed.items())))
    for n, expected in [(16,26), (42_941_736_805,270), (10_782_864_953,1112),
                        (1_749_023_865,1454), (M,333), (N,K), (N*10,333)]:
        assert b(n) == expected
        print(f"b({n}) = {expected}, product = {n*expected}")
    for count in (2,3,4,7,20):
        n = int("00041639587"*count)
        assert b(n) == K and b(10*n) == 333
        for k in range(1, K+1):
            assert set(str(k*n)) == set(str(k*N))
    print("Block and trailing-zero tests passed.")


def end_state(s):
    state = 0
    for c in reversed(s):
        if state == 20 or c != "78593614000"[state%11]:
            state = 20
        else:
            state = 9 if state == 19 else state+1
    return state


def pattern_tests():
    for count in range(1,12):
        s = str(int("00041639587"*count))
        assert (end_state(s) == 19) == (count >= 2)
        for i in range(len(s)):
            for c in "0123456789":
                if c != s[i]:
                    assert end_state(s[:i]+c+s[i+1:]) != 19
    print("Pattern tests passed, including every one-digit substitution.")


def step_tests():
    # Compare the column recurrence with direct multiplication, including
    # suffixes whose first digit on paper would be a padding zero.
    rng = Random(381700)
    for n in [1,10,16,M,N,N*10,42_941_736_805]+[rng.randrange(1,10**rng.randrange(1,90)) for _ in range(400)]:
        for k in (1,2,20,333,1001,2331,2332,rng.randrange(1,K+1)):
            q,seen,place = 0,set(),1
            for d in reversed(str(n)):
                q,r = divmod(q+k*int(d),10)
                seen.add(str(r))
                place *= 10
                assert q == k*(n%place)//place
            if q:
                seen.update(str(q))
            assert seen == set(str(k*n))
            assert (good(k) and set(str(n)) <= seen) == admissible(n,k)
    print("Column and unpadded carry tests passed.")


def log_tests(stem, bound):
    path = DIRECTORY / "cpp" / (stem+".txt")
    lines = path.read_text().splitlines()
    terms = sum(good(i) for i in range(1,bound+1))
    assert lines[0] == f"B {bound} multipliers {terms} suffix_range 1 1000"
    assert lines[1] == "length reached full terminal repeat expanded"
    assert lines[-1] == "ALL PASS"
    rows = [[int(i) for i in row.split()] for row in lines[2:-1]]
    expected = 9
    for depth, (length, reached, full, terminal, repeat, expanded) in enumerate(rows,1):
        assert length == depth and reached == expected and reached > 0
        assert reached == full+repeat+expanded
        assert 0 <= terminal <= reached-full
        assert min(full,repeat,expanded) >= 0
        expected = expanded*10
    assert expected == 0
    print(stem,"length",len(rows),"totals",tuple(sum(col) for col in list(zip(*rows))[1:]))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks.")
    witness_tests()
    pattern_tests()
    step_tests()
    log_tests("bound", 2332)
    log_tests("classify", 2331)
