"""Exact tests for the three coefficient lists. Python 3.9+ standard library."""
from collections import defaultdict
from fractions import Fraction
from math import comb
from pathlib import Path


def multiply(A, B):
    # Truncated product of power series.
    return [sum(A[j]*B[i-j] for j in range(i+1)) for i in range(len(A))]


def expansion(k, w, point, max_power):
    grid = list(range(1-k, k, 2))
    derivative = 1
    for a in grid:
        if a != point:
            derivative *= point-a
    r = Fraction(1, derivative)

    def evaluate_P(X):
        value = [1] + [0]*(w-1)
        for a in grid:
            value = multiply(value, [X[0]-a] + X[1:])
        return value

    # X(0)=point, X'(0)=1, u X' = r P(X).
    X = [point, 1] + [0]*(w-2)
    for i in range(2, w):
        X[i] = r*evaluate_P(X)[i]/(i-1)
    if [r*x for x in evaluate_P(X)] != [i*x for i,x in enumerate(X)]:
        raise ValueError("formal coordinate")
    powers = [evaluate_P(X)]
    for a in range(max_power):
        powers.append(multiply(powers[-1], X))
    return r, powers


def check_mark(w, terms, left, right):
    r, A = left
    s, B = right
    coefficients = defaultdict(int)
    for c,d,e,a,b,z in terms:
        factor = z*r**(c+e)*s**(d+e)
        for i in range(1,w-1):
            if not A[a][i]:
                continue
            for j in range(1,w-i):
                if B[b][j]:
                    coefficients[i,j,c,d,e] += factor*A[a][i]*B[b][j]

    for p in range(1,w-1):
        for q in range(1,w-p):
            reduced = defaultdict(int)
            for (i,j,c,d,e), v in coefficients.items():
                remaining = w-p*i-q*j
                if not v or remaining <= 0:
                    continue
                for t in range(d+1):
                    for h in range(e+1):
                        degree = t+e-h
                        if degree+2*h < remaining:
                            reduced[i,j,degree,h] += (v*p**(c+e)*comb(d,t) *
                                                     q**(d-t)*comb(e,h))
            if any(reduced.values()):
                raise ValueError(("marked point",p,q))


def verify(k,w,beta):
    path = Path(__file__).with_name(f"Equal{k}-weight{w}.txt")
    terms = [tuple(map(int,line.split())) for line in
             path.read_text(encoding="ascii").splitlines() if line.strip()]
    leading = []
    for c,d,e,a,b,z in terms:
        if min(c,d,e,a,b)<0 or c+d+3*e!=w or z==0:
            raise ValueError("invalid term")
        I = (k-1)*(c+e)-k-a
        J = (k-1)*(d+e)-k-b
        if I+J<0 or (k-1)*I+k*J<beta:
            raise ValueError("endpoint inequalities")
        if (I,J)==(-beta,beta):
            leading.append((c,d,e,a,b))
    if len(leading)!=1:
        raise ValueError("unique leading term")
    top = max(max(t[3],t[4]) for t in terms)
    coordinates = [expansion(k,w,x,top) for x in range(1-k,k,2)]
    for left in coordinates:
        for right in coordinates:
            check_mark(w,terms,left,right)
    print("length", k, "terms", len(terms), "leading", leading[0],
          "grid points verified", k*k)


if __name__ == "__main__":
    verify(4,10,2)
    verify(5,6,1)
    verify(6,5,1)
