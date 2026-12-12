"""Check the higher differentials for the 21 small pairs of lengths."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod
from pathlib import Path
import json
from verify_931_triples import check_polys, dec, expansion, noroot

HERE = Path(__file__).resolve().parent

def read_json(name):
    return json.loads((HERE / name).read_text(encoding="ascii"))

def nonzero(P,L,H):
    # Expand (1+x)^w P((L+Hx)/(1+x)). One sign suffices on x>0.
    w=len(P)-1
    A=[0]*(w+1)
    for i,z in enumerate(P):
        if not z: continue
        for j in range(i+1):
            c=z*comb(i,j)*L**(i-j)*H**j
            for h in range(w-i+1):
                A[j+h]+=c*comb(w-i,h)
    if any(A) and (min(A)>=0 or max(A)<=0): return
    noroot(P,L,H)

def polydata():
    out = {}
    for key, raw in read_json("small-jets.json").items():
        w, o = map(int, key.split("-"))
        polys = [{(dec(c), dec(d)): z for c,d,z in row} for row in raw]
        deg = check_polys(w, o, polys)
        out[w, o] = polys, deg, [expansion(P) for P in polys]
    return out

def marks(r, a, s):
    for i in range(r):
        v = 2*i+1-r
        yield v, (-1)**i * comb(r-1, i), a if v else s

def regularity(args, co, info):
    k,l,w,o,x,y,s,t = args
    _,deg,exp = info
    # Expand the coefficient polynomial at every ordered pair of marked levels.
    for (X,R,h),(Y,S,e) in product(marks(k,x,s),marks(l,y,t)):
        assert h >= 1 and e >= 1
        by_type = defaultdict(lambda: defaultdict(int))
        for d,a,b,z in co:
            u,v = deg[d]
            c = z * R**u * S**v
            for i in range(min(a+1,w-h-e)):
                left = c * comb(a,i) * X**(a-i)
                if not left: continue
                for j in range(min(b+1,w-h-e-i)):
                    by_type[i+h,j+e][d] += left * comb(b,j) * Y**(b-j)
        for (i,j),block in by_type.items():
            D = defaultdict(int)
            for d,z in block.items():
                if not z: continue
                u,v = deg[d]
                for T,c in exp[d]:
                    if sum(T)+i+j < w:
                        D[T,u,v-len(T)] += c*z
            for p in range(1, (w-j-1)//i+1):
                for q in range(1, (w-p*i-1)//j+1):
                    acc = defaultdict(int)
                    for (T,u,v),z in D.items():
                        if p*i+q*j+sum(T) < w:
                            acc[T] += z*p**u*q**v
                    assert not any(acc.values()), (args,X,Y,i,j,p,q)

def infinity(args, co, info, L, H, left_open, point, I, J):
    k,l,w,o,x,y,s,t = args
    polys,deg,_ = info
    A,B = k-1,l-1
    C,E = (-2)**A * factorial(A), (-2)**B * factorial(B)
    xf,yf = 2*(k//2)*x+(s if k%2 else 0), 2*(l//2)*y+(t if l%2 else 0)
    assert (L == H) == bool(point) and L <= H
    assert not point or not left_open
    assert I+J*H >= 0 and I+J*L >= 0 and I+J*(L+H)/2 > 0
    if not left_open: assert I+J*L > 0
    sums = defaultdict(lambda:[0]*(w+1))
    for d,a,b,z in co:
        assert d >= 0 and a >= 0 and b >= 0 and z
        u,v = deg[d]
        i,j = A*u-xf-a, B*v-yf-b
        assert i+j*L >= I+J*L and i+j*H >= I+J*H
        if (i,j) != (I,J) and (left_open or i+j*L != I+J*L): continue
        for (c,r),f in polys[d].items():
            den = prod(factorial(h-1) for h in c+r)
            assert factorial(w)%den == 0
            val = z*f*C**u*E**v*(-A)**(sum(c)-u)*(-B)**(sum(r)-v)
            sums[i,j][sum(r)] += val*(factorial(w)//den)
    main = sums.pop((I,J))
    if not point: nonzero(main,L,H)
    if not left_open:
        def eval_at_L(P):
            return sum(z*L.numerator**d*L.denominator**(w-d) for d,z in enumerate(P))
        assert eval_at_L(main) and all(eval_at_L(P)==0 for P in sums.values())

def check(rows, verbose=False):
    data = polydata()
    for n, (args,lo,hi,op,pt,I,J,co) in enumerate(rows):
        L,H = Q(*lo),Q(*hi)
        info = data[tuple(args[2:4])]
        if verbose: print(n,args[:2],L,H,flush=True)
        infinity(args,co,info,L,H,op,pt,I,J)
        regularity(args,co,info)
    print("Verified",len(rows),"integer differential identities.",flush=True)

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Assertions must be enabled.")
    check(read_json("small-identities.json"))
