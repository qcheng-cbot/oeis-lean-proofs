"""Independent decimal tests. Usage: python3 check_A381700.py [b381700.txt]
Optional table available from https://oeis.org/A381700/b381700.txt.
"""
from pathlib import Path
from random import Random
import sys

K = 10_234_567_890
P = 1_023_456_789
Q = 1_234_567_890
ALL = set("0123456789")


def eligible(n, k):
    return k > 0 and max(str(k)) > "1" and set(str(n)) <= set(str(n*k))


def least(n, upper):
    return next(k for k in range(1, upper+1) if eligible(n, k))


def construct(n):
    assert n > 0
    u = 1
    while u < n:
        u *= 10
    p = Q if u < 3*n else P
    m = (p*u+n-1)//n
    if p == Q:
        k = m
    elif m > K-2:
        k = K
    else:
        k = m+2 if m % 10 < 2 else m
    assert p*u <= k*n < (p+1)*u and str(k*n).startswith(str(p))
    assert k <= K and eligible(n,k) and set(str(k*n)) == ALL
    return k


def main():
    for n,k in [(16,26),(42_941_736_805,270),(10_782_864_953,1112)]:
        assert least(n,k) == k
        print(f"Least multiplier of {n} is {k}, product {k*n}.")
    if len(sys.argv)>1:
        lines = Path(sys.argv[1]).read_text().splitlines()
        pairs = [tuple(map(int,line.split("#")[0].split())) for line in lines
                 if line.split("#")[0].strip()]
        assert [n for n,a in pairs[:3500]] == list(range(1,3501))
        for n,a in pairs[:3500]:
            assert n * least(n,a//n) == a
        print("All 3500 published values agree with exhaustive search.")
    for n in range(1,100001):
        construct(n)
    rng = Random(381700)
    for t in (1,2,5,9,10,11,30,50,100,250,500,1000):
        u = 10**t
        for v in (u, u//3, u//10):
            for j in range(-2,3):
                if v+j > 0:
                    construct(v+j)
        for _ in range(100):
            construct(rng.randrange(u//10,u))
    print("Construction passed n=1..100000, powers of ten, branch boundaries,"
          " and reproducible large examples up to 1000 digits.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python's -O flag.")
    main()
