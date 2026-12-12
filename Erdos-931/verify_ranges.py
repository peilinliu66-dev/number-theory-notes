"""Cover the length and slope parameters. All comparisons are exact."""
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict, Counter
from math import comb,gcd
import numpy as np
from flint import nmod_mat
from verify_ranks import count,P
from verify_small import read_json

K0 = {3:197, 4:128, 5:89, 6:84, 7:80, 8:85, 9:87}
def large_k(l):
    # Cover h=(k-1)/rho by intervals on which a fixed list of layers works.
    k=K0.get(l,234)
    h=Q((l-1)*(k-1),k)
    choices=[(3,1,1),(4,2,1),(5,3,1),(5,2,1)]
    while h<=l:
        right=h
        for w,x,y in choices:
            c=2*w-x-y-1
            for v in range(2):
                E=sum(count(w,x,y,i,j)*((l+1-(v+j)%2)//2)
                      for i in range(w-x-y) for j in range(w-x-y-i))
                layers=[]
                for r in range(w+1):
                    a=r-x
                    b=(l-1)*(w-r-y)-y
                    for j in range((v-(l-1)*(w-r))%2,b+a*(l if a>=0 else l-2),2):
                        layers.append((a,b-j))
                layers.sort(key=lambda T:T[0]*h+T[1],reverse=True)
                A,B=-k*E,0
                for n,(a,b) in enumerate(layers):
                    A+=(k-1)*a-x-c*n
                    B+=(k-1)*b
                    if A*h+B<=0:continue
                    stop=Q(-B,A) if A<0 else Q(l+1)
                    right=max(right,stop)
        assert right>h,(l,k,h)
        h=right

def check_segments():
    cases=defaultdict(list)
    for a in read_json("rank-intervals.json"):
        k,l,n,d,op,r,s=a[:7]
        cases[k,l].append((Q(n,d),Q(r,s),op,False))
    for args,L,H,op,point,*_ in read_json("small-identities.json"):
        k,l=args[:2]
        cases[k,l].append((Q(*L),Q(*H),op,point))
    for (k,l),S in cases.items():
        L,H=Q(k-1,l),Q(k,l-1)
        assert k>l>=3
        ends={L,H}
        for a,b,op,point in S:
            assert L<=a<=b<=H and (a==b)==bool(point)
            assert op in (0,1) and (not point or not op)
            ends.update([a,b])
        cuts=sorted(ends)
        for a,b in zip(cuts,cuts[1:]):
            assert any(x<=(a+b)/2<y for x,y,_,_ in S),(k,l,a,b)
            if a>1: assert any(x==a and not op or x<a<y for x,y,op,_ in S),(k,l,a)
    return set(cases)

@lru_cache(None)
def bounds(k,l,w,x,y):
    return tuple(sum(count(w,x,y,i,j)*((k+1-(u+i)%2)//2)*((l+1-(v+j)%2)//2)
        for i in range(w-x-y) for j in range(w-x-y-i))
        for u in range(2) for v in range(2))

def generic(k,l):
    # Common positive columns when q >= 2(l-1).
    A,B=k-1,l-1
    ans=[0]*4
    for r in range(4):
        for b in range(B):
            I,J=(r-1)*A-1,(2-r)*B-1-b
            D=min(Q(I)+J*Q(A,l),Q(I)+J*Q(k,B))
            n=-(-D.numerator//D.denominator)
            v=(b+B*(3-r))%2
            for u in range(2):
                ans[2*u+v]+=max(0,(n+1-(u-A*r)%2)//2)
    return any(a>b for a,b in zip(ans,bounds(k,l,3,1,1)))

def shifted(k,l,q,p,w,x,y):
    A,B=k-1,l-1
    c=2*w-x-y-1
    bins=defaultdict(list)
    for r in range(w+1):
        D=((r-x)*A-x)*q+((w-r-y)*B-y)*p
        assert D<=k*p*q
        for b in range((D-1)//p+1):
            J=(w-r-y)*B-y-b
            bins[J%(2*q)].append((D-p*b,A*r%2))
    ans=[0]*4
    for j,S in bins.items():
        v=(j+y*l)%2
        for n,(D,u) in enumerate(sorted(S,reverse=True)):
            bound=D-c*q*n
            if bound<=0:break
            ans[2*u+v]+=(bound+2*q-1)//(2*q)
            ans[2*(1-u)+v]+=(bound+q-1)//(2*q)
    return any(a>b for a,b in zip(ans,bounds(k,l,w,x,y)))

@lru_cache(None)
def moments(k,second):
    # Monic orthogonal polynomials on the symmetric grid.
    X=np.arange(1-k,k,2,dtype=np.int64)
    W=np.array([(-1)**i*comb(k-1,i)%P for i in range(k)],np.int64)
    weights=W*W%P if second else np.ones(k,dtype=np.int64)
    U=np.ones((k,k),np.int64)
    powers=np.ones((k,k),np.int64)
    previous=0
    for i in range(1,k):
        powers[i]=powers[i-1]*X%P
        norm=int((U[i-1]**2)@weights)%P
        assert norm
        U[i]=X*U[i-1]%P
        if i>=2: U[i]-=(norm*pow(previous,-1,P)%P)*U[i-2]
        U[i]%=P
        previous=norm
    assert int((U[-1]**2)@weights)%P
    result={}
    for r in (0,3):
        d=3-r if second else r-1
        mult=np.array([pow(int(t),d,P) for t in W],np.int64)
        result[r]=((U*mult%P)@powers.T)%P
    return result

def cubic(k,l,q,p):
    A,B=k-1,l-1
    X=moments(k,False)
    Y=moments(l,True)
    D=[(r-1)*A*q+(2-r)*B*p-q-p for r in range(4)]
    options=[]
    for u in range(2):
        for v in range(2):
            C=[]
            for r in range(4):
                for b in range((v-B*(3-r))%2,l,2):
                    t=D[r]-b*p-q*((u-A*r)%2)
                    if t>0:C.append((t-1)%(2*q)+1)
            if C:options.append((min(C),u,v))
    for cut,u,v in sorted(options):
        a,b=np.mgrid[(u-A)%2:k:2,v:l:2]
        s=a*q+b*p
        mask=(s>=D[1]-cut)&(A*q+B*p-s>=D[2]-cut)
        a,b=a[mask],b[mask]
        size=len(a)
        if not size:return True
        for sample in (True,False):
            blocks=[]
            for r in (0,3):
                i,j=np.mgrid[(u-A*r)%2:k:2,(v-B*(3-r))%2:l:2]
                good=i*q+j*p<D[r]-cut
                i,j=i[good],j[good]
                if sample and len(i)>2*size:
                    keep=np.flatnonzero((i<8)|(j<8))
                    if len(keep)>2*size:
                        keep=keep[np.linspace(0,len(keep)-1,2*size,dtype=int)]
                    i,j=i[keep],j[keep]
                blocks.append(X[r][a[:,None],i[None,:]]*Y[r][b[:,None],j[None,:]]%P)
            M=np.hstack(blocks)
            if M.shape[1]>=size and nmod_mat(M.tolist(),P).rank()==size:return True
    return False

def verify():
    stats=Counter()
    for l in range(3,31):large_k(l)
    covered=check_segments()
    print("Range tests passed for large k and",len(covered),"pairs with interval data.",flush=True)
    for l in range(3,108):
        for k in range(l+1,K0.get(l,234)):
            if (k,l) in covered:continue
            if 2*(l-24)*(k-1)>=l*(12+3*l):continue
            assert generic(k,l),(k,l)
            stats["generic"]+=1
            for q in range(1,2*(l-1)):
                if 2*(l-24)*(k-1)*q>=l*(12*q+3*l):break
                for p in range(max(q+1,((k-1)*q+l-1)//l),(k*q-1)//(l-1)+1):
                    if gcd(p,q)!=1 or (2*p-3)*l>=48*p+12*q:continue
                    if shifted(k,l,q,p,3,1,1) or shifted(k,l,q,p,4,2,1):
                        stats["shift"]+=1
                    else:
                        assert cubic(k,l,q,p),(k,l,q,p)
                        stats["projected"]+=1
    print("Finite range covered.",dict(stats),flush=True)

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Assertions must be enabled.")
    verify()
