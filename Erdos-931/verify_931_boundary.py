"""Integer verification of the finite inequalities in the strict degree bound."""
from math import comb
from pathlib import Path

def weights():
    filename = Path(__file__).with_name("Erdos-931-strict-degree-bound.md")
    for row in filename.read_text(encoding="utf-8").splitlines():
        if row.startswith("|") and row[1].isdigit():
            k, D, A, B, R = row.strip("|").split("|")
            yield int(k), int(D), *[list(map(int, a.split(","))) for a in (A,B,R)]
    # At k=13 use common denominator 324 on the first five distances.
    yield 13,324,[324,648,1053,1458,1863],[0,81,81,81,80],[648,1053,1458,1863,1863]

def main():
    cases = list(weights())
    if [row[0] for row in cases] != list(range(4,14)):
        raise ValueError("missing cases")
    for k,D,A,B,R in cases:
        W = [comb(k-1,i) for i in range(len(A))]
        if 11*min(A) < max(R):
            raise ValueError(k)
        for a, u in enumerate(W):
            for b, v in enumerate(W):
                for q in range(1,11):
                    t = q * v
                    if (A[b] * q + D * (u == t) - R[a]) * t*t + B[a]*u*u < 0:
                        raise ValueError((k,a,b,q))
        if k<13:
            mult = [2]*(k//2) + [1]*(k%2)
            slack = sum(mult[i]*((k-1)*(R[i]-B[i])-k*A[i])
                        for i in range(len(A))) - 2*D*(k-1)
            if slack < 0 or not any(B[1:]):
                raise ValueError((k,slack))
            print(k, "slack", slack)
        else:
            print(k, "initial inequalities for the uniform weights hold")

if __name__ == "__main__":
    main()
