"""Exact checks for the two triples, over Z. No external packages."""
from pathlib import Path
from itertools import product
from collections import defaultdict, Counter
from functools import lru_cache
from fractions import Fraction
from math import comb, factorial, prod, gcd
import sys,json
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
def dec(s):
    return tuple(map(int,s.split(','))) if s else ()
def read(name):
    fn=Path(__file__).with_name(name+'.txt')
    with fn.open() as f:
        w,o,s,t,A,B=map(int,f.readline().split())
        coeff=[tuple(map(int,l.split())) for l in f if l.strip()]
    raw=json.loads(fn.with_name('jets-'+str(w)+'-'+str(o)+'.json').read_text())
    polys=[{(dec(a),dec(b)):z for a,b,z in c} for c in raw]
    return w,o,s,t,A,B,coeff,polys
def check_polys(w,o,polys):
    uv={}
    for k,pol in enumerate(polys):
        degrees={(len(a),len(b)) for a,b in pol}
        assert len(degrees)==1
        uv[k]=degrees.pop()
        for (a,b),v in pol.items():
            assert sum(a+b)==w and min(a+b)>=1 and max(a+b)<=o
            assert isinstance(v,int)
        for m in range(2,o+1):
            D=defaultdict(int)
            for ab,z in pol.items():
                for side in range(2):
                    for i,p in enumerate(ab[side]):
                        if p>=m:
                            pair=list(ab)
                            L=list(pair[side])
                            L[i]-=m-1
                            pair[side]=tuple(sorted(L))
                            pair[1-side]=tuple(sorted(pair[1-side]))
                            D[tuple(pair)]+=z*p
            assert not any(D.values())
    return uv
def expansion(pol):
    # After multiplication by z^w, replace F_i by (-1)^(i-1), G_i by (-1)^(i-1) + T_i.
    result=defaultdict(int)
    for (a,b),z in pol.items():
        exp={():z*(-1)**(sum(a)-len(a))}
        for i in b:
            new=defaultdict(int)
            for t,c in exp.items():
                new[t]+=(-1)**(i-1)*c
                new[tuple(sorted(t+(i,)))]+=c
            exp=new
        for t,c in exp.items():result[t]+=c
    return [(t,z) for t,z in result.items() if z]
def marks(w,s,t,A,B,coeff,polys,uv):
    assert min(s,t,A,B)>0
    L=[expansion(pol) for pol in polys]
    cases=0
    for r,h in product([1,-2],repeat=2):
        mat=defaultdict(lambda:defaultdict(int))
        for a,b,k,z in coeff:
            u,v=uv[k]
            for i in (range(a+1) if r==1 else [a]):
                X=A+i if r==1 else s+2*i
                if X>=w:continue
                for j in (range(b+1) if h==1 else [b]):
                    Y=B+j if h==1 else t+2*j
                    if X+Y>=w:continue
                    mat[X,Y][k]+=z*comb(a,i)*comb(b,j)*r**u*h**v
        for (X,Y),vec in mat.items():
            E=defaultdict(int)
            for k,z in vec.items():
                u,v=uv[k]
                for powers,c in L[k]:
                    if X+Y+sum(powers)<w:
                        E[powers,u,v-len(powers)]+=c*z
            for p in range(1,w//X+1):
                for q in range(1,w//Y+1):
                    if X*p+Y*q>=w:break
                    acc=defaultdict(int)
                    for (powers,u,v),c in E.items():
                        if X*p+Y*q+sum(powers)<w:
                            acc[powers]+=c*p**u*q**v
                    assert not any(acc.values()),(r,h,X,Y,p,q)
                    cases+=1
    return cases
def trim(P):
    while P and not P[-1]:P.pop()
    while P and not P[0]:P.pop(0)
    return P
def remove_linear(P,p,q):
    m=0
    while len(P)>1:
        # Pseudo-division by q X - p.
        aux=[P[-1]]
        for i,z in enumerate(reversed(P[1:-1])):aux.append(z*q**(i+1)+aux[-1]*p)
        if P[0]*q**(len(P)-1)+aux[-1]*p:break
        P=list(reversed([x*q**(len(aux)-1-j) for j,x in enumerate(aux)]))
        m+=1
    return P,m
def noroot(P,L,H):
    P=trim(list(P));assert P
    for l in range(1,20):
        for h in range(-2*l,3*l+1):
            if h==0 or gcd(l,h)>1 or L<Fraction(h,l)<H:continue
            P,m=remove_linear(P,h,l)
    g=gcd(*P)
    P=[z//g for z in P]
    if len(P)==1:return 1
    # a nonzero leading coefficient modulo a prime rules out a root at infinity
    for prime in range(2,3000):
        if not P[-1]%prime or any(prime%j==0 for j in range(2,int(prime**.5)+1)):continue
        def val(x):
            y=0
            for z in reversed(P):y=(x*y+z)%prime
            return y
        if all(val(x) for x in range(prime)):return prime
    raise ValueError('need another non-vanishing test')
def infinity(w,s,t,A,B,coeff,polys,uv,lo,hi,target):
    I,J=target
    poly=[0]*(w+1)
    for a,b,k,z in coeff:
        u,v=uv[k]
        i,j=2*u-2*a-s-2*A,2*v-2*b-t-2*B
        assert i+j*lo>=I+J*lo and i+j*hi>=I+J*hi,(i,j)
        if (i,j)!=(I,J):continue
        for (c,d),x in polys[k].items():
            D=prod(factorial(i-1) for i in c+d)
            assert factorial(w)%D==0
            poly[sum(d)]+=z*(-1)**(u+v)*x*(factorial(w)//D)
    assert I+J*lo>=0 and I+J*hi>=0 and I+J*(lo+hi)/2>0
    return noroot(poly,lo,hi)
def ends(w,s,t,A,B,coeff,polys,uv,lo,hi,target):
    for x in (lo,hi):
        I,J=target
        sums=defaultdict(int)
        for a,b,k,z in coeff:
            u,v=uv[k]
            i,j=2*u-2*a-s-2*A,2*v-2*b-t-2*B
            if i+j*x!=I+J*x:continue
            for (c,d),v0 in polys[k].items():
                D=prod(factorial(i0-1) for i0 in c+d)
                sums[i,j]+=z*v0*(-1)**(u+v)*(factorial(w)//D)*x.denominator**sum(c)*x.numerator**sum(d)
        assert I+J*x>0 and sums.pop(target) and not any(sums.values())
        print('closed endpoint',x,'OK',flush=True)
def verify(name,lo,hi,target):
    w,o,s,t,A,B,co,polys=read(name)
    uv=check_polys(w,o,polys)
    assert all(min(a,b)>=0 and z for a,b,k,z in co)
    test=infinity(w,s,t,A,B,co,polys,uv,lo,hi,target)
    print(name,'infinity OK',lo,hi,target,'test',test,flush=True)
    n=marks(w,s,t,A,B,co,polys,uv)
    print('regularity OK,',n,'cases,',len(co),'terms',flush=True)
    if name=='triple-middle':ends(w,s,t,A,B,co,polys,uv,lo,hi,target)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled.')
    verify('triple-low',Fraction(1),Fraction(5,4),(-1,1))
    verify('triple-middle',Fraction(5,4),Fraction(4,3),(-1,1))
    verify('triple-high',Fraction(4,3),Fraction(3,2),(-1,1))
