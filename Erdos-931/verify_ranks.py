"""Interval rank certificates for the first-derivative construction."""
from math import comb, gcd
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import json
import numpy as np
from flint import nmod_mat

P = 100003
assert all(P % i for i in range(2,317))

def constraints(w, x, y, i, j):
    # The order at a ratio u/v is the required multiplicity.
    tests=[]
    for u in range(1,w):
        for v in range(1,w):
            if gcd(u,v)!=1: continue
            for h in range(w-(x+i)*u-(y+j)*v):
                tests.append([comb(r,h)*u**r*v**(w-r) for r in range(w+1)])
    if len(tests)>w:
        return np.eye(w+1,dtype=np.int64)
    return np.array(tests,dtype=np.int64)%P

def count(w,x,y,i,j):
    return min(w+1,sum(max(0,w-u*(x+i)-v*(y+j))
        for u in range(1,w) for v in range(1,w) if gcd(u,v)==1))

@lru_cache(32)
def power_grid(k, parity, amax, w):
    I=np.arange((k+1-parity)//2,dtype=np.int64)
    X=2*I+1-k
    W=np.array([(-1)**i*comb(k-1,i)%P for i in range(len(I))],np.int64)
    def table(z,n):
        M=np.ones((len(z),n+1),np.int64)
        for j in range(n): M[:,j+1]=M[:,j]*z%P
        return M
    return table(X,amax),table(W,w)

def side(k,parity,exponents,powers,j,w):
    n=int(max(exponents))
    X,W=power_grid(k,(parity+j)%2,n,w)
    b=np.array([comb(h,j)%P for h in range(n+1)],np.int64)[exponents]
    return (W[:,powers]*X[:,np.maximum(0,exponents-j)]%P)*b%P

def check_interval(record):
    k,l,Ln,Ld,op,Hn,Hd,w,x,y,u,v,I,J,r,a,b=record
    L,H=Q(Ln,Ld),Q(Hn,Hd)
    A,B=k-1,l-1
    assert 0<=r<=w and a>=0 and b>=0 and min(x,y)>=1 and x+y<w<=7
    assert (a+A*r)%2==u and (b+B*(w-r))%2==v
    assert (I,J)==((r-x)*A-x-a,(w-r-y)*B-y-b)
    assert L<H and I+J*L>=0 and I+J*H>=0 and 2*I+J*(L+H)>0
    assert op or I+J*L>0
    columns=[]
    for d in range(w+1):
        c=(d-x)*A-x-I
        e=(w-d-y)*B-y-J
        for h in range((v-B*(w-d))%2,int(c/L+e)+2,2):
            cut=min(c+(e-h)*L,c+(e-h)*H)
            for g in range((u-A*d)%2,int(cut)+1,2):
                left=c-g+(e-h)*L
                right=c-g+(e-h)*H
                if left>=0 and right>=0 and left+right>0 and (op or left>0):
                    columns.append((d,g,h))
    d,g,h=np.asarray(columns,dtype=np.int64).T
    blocks=[]
    for i in range(w-x-y):
        R=side(k,u,g,d,i,w)
        for j in range(w-x-y-i):
            S=side(l,v,h,w-d,j,w)
            base=(R[:,None,:]*S[None,:,:]%P).reshape(-1,len(d))
            C=constraints(w,x,y,i,j)
            for row in C:
                blocks.append((base*row[d])%P)
    M=np.vstack(blocks)
    assert M.shape[0]<=M.shape[1]
    assert nmod_mat(M.tolist(),P).rank()==M.shape[0],record

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Assertions must be enabled.")
    entries=json.loads(Path(__file__).with_name("rank-intervals.json").read_text())
    for n,record in enumerate(entries,1):
        check_interval(record)
        if n%250==0: print(n,"intervals verified",flush=True)
    print("Verified",len(entries),"interval ranks.")
