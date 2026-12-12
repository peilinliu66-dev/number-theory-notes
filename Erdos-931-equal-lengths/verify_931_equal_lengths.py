"""Exact finite checks for the equal-length cubic-differential argument.
Requires only the Python standard library.
"""
from fractions import Fraction
from itertools import product
from math import comb


def columns(k, q):
    p = q+1
    groups = {(i,j): [] for i,j in product((0,1),repeat=2)}
    for r in range(4):
        limit = (k-1)*((r-1)*q + (2-r)*p)-q-p
        for a in range(k):
            for b in range(k):
                slack = limit - a*q - b*p
                if slack > 0:
                    parity = ((a+(k-1)*r)%2, (b+(k-1)*(3-r))%2)
                    groups[parity].append((slack,r,a,b))
    return groups


def reduce_column(column, basis):
    for pivot in sorted(basis):
        multiplier = column[pivot]
        if multiplier:
            column = [x-multiplier*y for x,y in zip(column,basis[pivot])]
    return column


def decisive(k, q):
    groups = columns(k, q)
    for (u,v), terms in groups.items():
        dimension = ((k+1-u)//2)*((k+1-v)//2)
        if len({t[0] for t in terms})>dimension:
            return "dimension"
    weights = [(-1)**i*comb(k-1,i) for i in range(k)]
    for parity, terms in groups.items():
        basis = {}
        for gap in sorted({t[0] for t in terms},reverse=True):
            pending = []
            for slack,r,a,b in terms:
                if slack != gap:
                    continue
                vector = [Fraction(weights[i]**r * weights[j]**(3-r) *
                                   (2*i-k+1)**a * (2*j-k+1)**b)
                          for i,j in product(range(k),repeat=2)]
                reduced = reduce_column(vector,basis)
                if not any(reduced):
                    return parity, gap, (r,a,b), len(basis)
                pending.append(reduced)
            # Only strictly greater slacks may be used in the span test.
            for vector in pending:
                reduced = reduce_column(vector,basis)
                if any(reduced):
                    j = next(i for i,x in enumerate(reduced) if x)
                    basis[j] = [x/reduced[j] for x in reduced]
    raise ValueError((k,q))


if __name__ == "__main__":
    count = 0
    for k in range(7,17):
        for q in range(k,2*k-3):
            result = decisive(k,q)
            if result != "dimension":
                print(k,q,result)
            count += 1
    print(count,"cases verified")
