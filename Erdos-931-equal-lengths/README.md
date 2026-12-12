# Finiteness for two blocks of the same length at least four

[Peilin Liu](https://github.com/peilinliu66-dev) · Version 1, 13 December 2026

**Theorem.** For every fixed integer $k\ge4$ there are only finitely many integers $x\ge0,\ y\ge x+k$ for which

$$
\operatorname{rad}\prod_{i=1}^k(x+i)=
\operatorname{rad}\prod_{j=1}^k(y+j).
$$

This treats the indicated equal-length cases of [Erdős 931](https://www.erdosproblems.com/931).

## 1. The numerical range for a putative curve

Use the reduction and equal-degree exclusion in [*Power separation for disjoint blocks with equal prime divisors*](https://github.com/peilinliu66-dev/number-theory-notes/blob/91db66fdde17e974c5cecf371941b7efee8b918a/Erdos-931-power-separation.md), based on [Venkat, §§3.1, 3.5 and 4.8](https://hexagonmath.org/pdf/2611.00599v1#page=6) and [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L286).

If the assertion fails, after centering and doubling each coordinate the marked values form the grid $V=\{2i-k+1:0\le i<k\}$. We have either polynomials $f,g$ of degrees $m,n$, with at most one point in the symmetric difference of $f^{-1}(V)$ and $g^{-1}(V)$, or Laurent polynomials with poles of orders $m,n$ respectively at each of $0,\infty$ and identical marked preimages. In the Laurent case the two real conjugate poles have been moved to $0,\infty$ by a real fractional linear map. Here $m,n$ denote the orders *per pole*. Power separation gives $n>m$. By the [strict degree bound, including §5 for one unmatched point](Erdos-931-strict-degree-bound.md), in either case $(k-1)n<km$.

Put $A=k-1$ and reduce $n/m=p/q$, writing $h=p-q$. Then

$$
h\ge1,\qquad q>Ah,\qquad q\ge k.
$$

Sections 2–4 treat $k\ge7$. Section 5 treats $4\le k\le6$ using the same reduction.

## 2. A cubic differential

Put $P(X)=\prod_{v\in V}(X-v)$ and use the derivation $\partial=d/dt$ for polynomials and $t\,d/dt$ for Laurent polynomials. Define

$$
U=\frac{\partial f}{P(f)},\qquad W=\frac{\partial g}{P(g)}.
$$

For $0\le r\le3$, $a,b\ge0$ integers, consider

$$
J_{rab}=P(f)P(g)f^a g^b U^r W^{3-r}.
$$

Call the integer

$$
d_{rab}=A((r-1)q+(2-r)p)-q-p-aq-bp
$$

the slack of this term. We use only strictly positive slacks. If $s=\gcd(m,n)$, the leading power at infinity is $t^{-sd_{rab}-3}$ in the polynomial case and $t^{-sd_{rab}}$ in the Laurent case, with nonzero coefficient. At zero in the Laurent case the leading power is $t^{sd_{rab}}$.

At a common marked point where the local degrees are $u,v$, the two fractions have at most simple poles and the factor $P(f)P(g)$ vanishes to order $u+v$. A pole is possible only for $u=v=1$. In that case the residue is a nonzero common factor independent of $r,a,b$ times the evaluation

$$
C_{rab}(i,j)=(2i-k+1)^a(2j-k+1)^b w_i^r w_j^{3-r},\qquad
w_i=(-1)^i\binom{A}i ,
$$

where the two marked values have indices $i,j$. Indeed $1/P'(2i-k+1)$ is a constant multiple of $w_i$, and the local coordinate factor from $\partial$ occurs three times. We take the zeroth power to be one, including at zero. At an unmatched point each term has pole order at most two.

It suffices to give a linear relation among the columns $C_{rab}\in\mathbb Q^{k^2}$ in which exactly one term with nonzero coefficient has the smallest slack. In fact the same linear combination of the $J_{rab}$ has no pole at any common mark. In the polynomial case it has at most one finite pole, of order at most two, while it decays at least as $t^{-4}$ at infinity. In the Laurent case it is regular everywhere and vanishes at both poles. The combination must therefore vanish identically. This contradicts its unique leading term at infinity.

## 3. Selecting noncolliding terms

Reflection of the two grid indices splits the column space by the two parities

$$
(a+Ar \bmod 2,\ b+A(3-r)\bmod 2).
$$

Columns of different parities lie in a direct sum of eigenspaces. It therefore suffices to choose more than $k^2$ columns such that no two of the same parity have the same slack. A dependence splits into dependences of definite parity, and any nonzero one has a unique least slack. More generally, for parity $(u,v)$ alone it suffices to exceed

$$
\left\lfloor\frac{k+1-u}2\right\rfloor
\left\lfloor\frac{k+1-v}2\right\rfloor .
$$

Indeed these two factors are the respective dimensions of the even or odd functions on a single grid.

For two equal-slack terms of the same parity with $r\ge r'$ we necessarily have

$$
(a-a'-(r-r')A,\ b-b'+(r-r')A)=2z(p,-q),\qquad z\in\mathbb Z . \tag{1}
$$

This follows by taking the dot product with $(q,p)$ and using coprimality and evenness of both entries.

In all cases the following triangles of exponents are permitted:

$$
a+b\le k-3\quad(r=0,1),\qquad
a+b\le k-4\quad(r=2),\qquad
a+b\le k-5\quad(r=3). \tag{2}
$$

To check strict positivity use $d_{rab}=(k-3-a-b)q+((2-r)A-1-b)h$ and $q>Ah$.

**If $p\ge 2k-2$**, the first entry in (1) has absolute value at most $3A+k-3<2p$. Thus $z=0$, and the range of $a$ forces equality of the two triples. For $k\ge8$ the triangles in (2) supply $2k^2-9k+11>k^2$ columns. For $k=7$ their even-even part alone has $6+6+3+3=18$ columns and dimension at most $16$.

The remaining range has $h=1$ and $k\le q\le 2k-4$, since $h\ge2$ would imply $p=q+h>2A+2$.

**If $k\ge17$ and $q\ge k+1$**, take the first two triangles and the part $b\le3$ of the third. In (1) a difference of zero or one in $r$ cannot give a collision since the absolute value of the first entry is less than $2p$, with $z=0$ forcing identical triples. For a difference of two the only possible nonzero value of $z$ is $-1$. This requires $b\ge 2(q-A)\ge4$ for the $r=2$ term. Thus all chosen columns qualify, and their number is

$$
(k-1)(k-2)+4k-18=k^2+k-16>k^2.
$$

**If $k\ge17$ and $q=k$**, again take the first two triangles, adding for $r=0$ the layer $a+b=k-2,\ b\le k-4$. Its slack is $k-3-b>0$. For $r=2$ take $b\le1$ in (2) and for $r=3$ take $b\le1,\ a\le k-6$. Differences of zero or one in $r$ are handled as before, and a difference of two requires $b\ge2$. For a difference of three, the first entry of (1) has absolute value less than $4p$ and is negative, forcing $z=-1$. It would follow that $a\ge3A-2p=k-5$ for the $r=3$ term, which is excluded. The total is

$$
(k-1)(k-2)+(k-3)+(2k-7)+(2k-10)=k^2+2k-18>k^2.
$$

## 4. Finite linear algebra

This leaves $7\le k\le16,\ k\le q\le2k-4,\ p=q+1$. The supplied [standard-library Python program](verify_931_equal_lengths.py) checks all 85 cases over the rationals. It uses only $0\le a,b<k$ and the positive-slack test. In 80 cases, for at least one parity the number of distinct slacks exceeds the corresponding dimension. Take one representative per slack.

In each of the other five cases a column of even-even parity belongs to the span of the even-even columns of strictly greater slack. The following table gives the column and the dimension of that span.

| $k$ | $q$ | $(r,a,b)$ | Slack | Dimension |
|---|---|---|---|---|
|7|7|$(1,2,2)$|3|15|
|7|8|$(1,4,0)$|5|15|
|7|9|$(1,4,0)$|5|15|
|8|8|$(1,3,2)$|4|15|
|9|9|$(0,0,6)$|9|24|

For reproducibility, the program processes the columns of each parity in decreasing order of slack, using rational Gaussian elimination. Before adding any column of a given slack to the basis, it tests all the columns of that slack against the previous basis. A reduction to zero gives the required relation. This completes the proof for $k\ge7$.

## 5. Lengths four, five and six

We use ordinary derivatives and retain the centered grid and the numerical range $1<n/m<k/(k-1)$ from §1. Set

$$
U=f'/P(f),\quad V_1=g'/P(g),\quad Z=U V_1'-U'V_1.
$$

The coefficients $U,V_1,Z$ transform with weights $1,1,3$ under a local change of parameter. In $Z$ the terms involving the second derivative of the change cancel. For each line of the following table take the indicated finite sum

$$
J=P(f)P(g)\sum C_{cdeab}\, f^a g^b U^c V_1^d Z^e,\qquad c+d+3e=w.
$$

The linked files list $c,d,e,a,b,C_{cdeab}$ as integers on each line. Unlisted terms have coefficient zero.

| Length | $w$ | $\beta$ | Terms | Unique leading $(c,d,e,a,b)$ |
|---|---|---|---|---|
| 4 | 10 | 2 | [916](Equal4-weight10.txt) | $(2,2,2,10,6)$ |
| 5 | 6 | 1 | [176](Equal5-weight6.txt) | $(3,3,0,8,6)$ |
| 6 | 5 | 1 | [143](Equal6-weight5.txt) | $(1,4,0,0,13)$ |

The following identities are checked using only rational arithmetic in [verify_931_lengths_4_to_6.py](verify_931_lengths_4_to_6.py).

### 5.1. Finite poles

At a common mark let $P(\xi)=P(\eta)=0$ be the two marked levels. Write $r=1/P'(\xi)$ and $s=1/P'(\eta)$. Use local target coordinates $u,v$ with

$$
f=F_\xi(u),\quad g=F_\eta(v),\quad
F_\xi(0)=\xi,\quad F_\xi'(0)=1,\quad u F_\xi'(u)=rP(F_\xi(u))
$$

and analogously at $\eta$. To see existence one can integrate the regular part of $df/(rP(f))$ after subtracting $df/(f-\xi)$, and multiply $f-\xi$ by the exponential of that primitive, normalized to one at $\xi$. Equivalently, for $a\ge2$ the coefficient of $u^a$ in $F_\xi$ is $r/(a-1)$ times that coefficient in $P(F_{\xi,<a})$, where the subscript means truncation before order $a$.

In a new source parameter $z$ take $u=z^p$, $v=z^q B(z)$ with $B(0)\ne0$ and $p,q$ the local degrees for this calculation. Put $T=zB'/B$ and $S=zT'-T$, of orders at least one and two respectively. In this parameter the three coefficients are

$$
U_z=rp/z,\qquad (V_1)_z=s(q+T)/z,\qquad Z_z=rps(T+S)/z^3.
$$

After multiplication by $z^w$ the coefficient of $J\,dt^w$ therefore becomes

$$
\sum C_{cdeab}
 P(F_\xi(u))F_\xi(u)^a\,P(F_\eta(v))F_\eta(v)^b
 (rp)^{c+e}s^{d+e}(q+T)^d(T+S)^e.
$$

For every ordered pair of marked levels and every $p,q\ge1$, the coefficients of all monomials $u^i v^j T^l S^h$ with $pi+qj+l+2h<w$ vanish. This is the first finite test. Each term contains $uv$, so only $p+q<w$ needs testing, and only series through degree $w-1$ enter. The program multiplies the series by convolution and uses the binomial theorem for the two remaining factors. It follows that $J$ has no pole at a common mark.

At a single unmatched point one of $U,V_1$ is regular, the other has a simple pole, and $Z$ has at most a double pole. The initial factor $P(f)P(g)$ vanishes at least once. The resulting pole order is at most $w-1$.

### 5.2. Behaviour at the poles of the coordinates

For a monomial put

$$
I=(k-1)(c+e)-k-a,\qquad L=(k-1)(d+e)-k-b.
$$

The second finite test checks that

$$
I+L\ge0,\qquad (k-1)I+kL\ge\beta,
$$

and that exactly one monomial in the table for each $k$ has $(I,L)=(-\beta,\beta)$. Therefore, if $1<n/m<k/(k-1)$, the quantity $Im+Ln$ is strictly positive and has its unique minimum at that monomial. This follows by comparing the two endpoints of the interval for $n/m$ and using linearity.

At infinity $U,V_1$ have leading powers $t^{-(k-1)m-1},t^{-(k-1)n-1}$ respectively, and $Z\sim (k-1)(m-n)UV_1/t$. In particular the leading coefficient of each individual term is nonzero. Its exponent at infinity is $-w-Im-Ln$. Hence $J$ is nonzero by uniqueness of the leading term, but decays at least as $t^{-w-1}$.

With polynomial coordinates this is impossible for a rational function having at most one finite pole, of order at most $w-1$. With Laurent coordinates, at zero the corresponding order is $Im+Ln-w$ by the same calculation in the reciprocal parameter. Thus the only possible finite pole again has order at most $w-1$. This gives the same contradiction and completes the proof for all $k\ge4$.
