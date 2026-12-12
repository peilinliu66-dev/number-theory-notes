# Unequal lengths and the translation of differentials

[Peilin Liu](https://github.com/peilinliu66-dev) · 13 December 2026

This is the unequal-length part of [the proof of Erdős 931](../JSP-000773.md). We first describe the algebraic obstruction and then give the details of the finite verification. The construction works over $\mathbb C$.

**Proposition.** Let $k>\ell\ge3$, put $A=k-1,\ B=\ell-1$ and let

$$
X_i=2i-A\quad(0\le i\le A),\qquad Y_j=2j-B\quad(0\le j\le B).
$$

Suppose $f,g$ have poles of orders $m,n$ respectively at infinity. Consider either of the following configurations.

* Both are polynomials and the inverse images of the two grids have symmetric difference of cardinality at most one.
* Both are Laurent polynomials with poles of the same respective orders $m,n$ at zero, and the two sets of marked preimages are equal.

Neither configuration is possible when

$$
1<\rho=\frac nm,\qquad \frac{A}{\ell}\le \rho<\frac{k}{B}. \tag{1}
$$

## 1. A finite interpolation problem

Write $P(X)=\prod_i(X-X_i)$ and $Q(Y)=\prod_j(Y-Y_j)$. Define

$$
U=\frac{(-2)^A A!\, f'}{P(f)},\qquad V=\frac{(-2)^B B!\,g'}{Q(g)}.
$$

The residues of the corresponding differentials on the two target lines are $W_i=(-1)^i\binom Ai$ and $Z_j=(-1)^j\binom Bj$. At a common marked point of local degrees $e,d$, the two pullback residues are $eW_i,dZ_j$.

Fix integers $w,x,y$ with $x,y\ge1$ and $h=w-x-y\ge1$. For a polynomial $R(X,Y,T)$ of $T$-degree at most $w$ consider

$$
\mathcal D_R=P(f)^x Q(g)^y V^w R(f,g,U/V)\,(dt)^w . \tag{2}
$$

The expression involving $U,V$ is expanded homogeneously, so zeros of $V$ produce no poles. At a common mark the quotient $U/V$ equals $eW_i/(dZ_j)$ up to terms of positive order. For $a,b\ge0$ let $R_{ab}(T)$ be the coefficient of $(X-X_i)^a(Y-Y_j)^b$ in $R$. We impose the following condition at every pair of marked levels.

$$
\operatorname{ord}_{T=eW_i/(dZ_j)} R_{ab}(T)
\ \ge\ \max(0,w-e(x+a)-d(y+b)) \quad(e,d\ge1). \tag{3}
$$

It suffices to take coprime $e,d$ since a common factor only decreases the required multiplicity. The Taylor expansion proves regularity of (2) at all common marks. A lone unmatched point gives a pole of order at most $w-1$, since the prefactor vanishes at least once.

For a monomial $X^aY^bT^r$ set

$$
I=(r-x)A-x-a,\qquad J=(w-r-y)B-y-b,\qquad D=I+\rho J. \tag{4}
$$

Call $D$ its slack. The coefficient of $(dt)^w$ in its differential has leading power $t^{-w-mD}$ at infinity with nonzero coefficient. This follows from $f\sim \lambda t^m,\ g\sim\mu t^n$ and $U\sim (-2)^A A!\,m\lambda^{-A}t^{-1-Am}$, with the corresponding formula for $V$. In the Laurent case, the same calculation in the coordinate $1/t$ gives order $mD-w$ at zero in the $t$ coordinate.

Consequently, if every monomial has $D>0$ and (3) holds, the differential must vanish. For polynomials its coefficient has at most one finite pole of order at most $w-1$ and decays faster than $t^{-w}$. For Laurent polynomials the coefficient multiplied by $t^w$ is regular everywhere and vanishes at infinity. In particular a relation satisfying (3) with positive slacks and a **unique** least-slack monomial is impossible.

### Counting equations

Work within a fixed parity class

$$
u\equiv a+Ar\pmod 2,\qquad v\equiv b+B(w-r)\pmod 2.
$$

For a given Taylor order $i,j$ write

$$
N_{ij}=\min\left(w+1,\ \sum_{\substack{e,d\ge1\\(e,d)=1}}
       (w-e(x+i)-d(y+j))_+\right),\qquad
H_n(u)=\left\lfloor\frac{n+1-(u\bmod 2)}2\right\rfloor .
$$

At one grid point the prescribed multiplicities either give that many linear equations or force the whole polynomial of degree at most $w$ to vanish. Reflection in the first grid multiplies $W_i$ by $(-1)^A$ and changes the sign of the grid coordinate. Reflection in the second has the corresponding effect on $Z_j$. Equations at reflected points therefore agree up to signs. At a central level a Taylor coefficient of odd parity vanishes. In particular (3) requires at most

$$
E_{uv}=\sum_{i,j\ge0} H_k(u+i)H_\ell(v+j)N_{ij} \tag{5}
$$

equations in class $u,v$. For example one can use the Euler-normalized derivative rows $T^s R_{ij}^{(s)}(T)/s!$ at the required values. Their columns, after multiplication by a nonzero common factor, are

$$
\binom ai X_\alpha^{a-i}\binom bj Y_\beta^{b-j}
  W_\alpha^r Z_\beta^{w-r}\binom rs e^r d^{w-r}. \tag{6}
$$

A binomial coefficient with lower index exceeding its upper index makes the term zero. If $N_{ij}=w+1$ we can replace the last three factors $\binom rs e^r d^{w-r}$ by the indicator $r=s$. The same reflection count applies. When $w=3,x=y=1$ there is just the evaluation condition at $e=d=1$, Taylor order $(0,0)$, and $E_{uv}=H_k(u)H_\ell(v)$.

## 2. Separating terms of the same slack

The arithmetic progression structure allows finite differences on (3). Put $c=w+h-1$ and define

$$
\begin{aligned}
\Delta_X R={}&(X-A)^h(X+A+2)^w
 R\left(X+2,Y,T\frac{X-A}{X+A+2}\right)-X^{w+h}R,\\
\Delta_Y R={}&(Y-B)^{w+h}
 R\left(X,Y+2,T\frac{Y+B+2}{Y-B}\right)-Y^{w+h}R.
\end{aligned} \tag{7}
$$

Both expressions are polynomials and preserve (3). For the first one use $W_{i+1}/W_i=(X_i-A)/(X_i+A+2)$ at every level except the last. More explicitly, assign weights $e,d,1$ to the deviations in $X,Y,T$ at the point in (3). The condition asks for weighted order at least $w-ex-dy$. The translated deviations have weights at least $e,d,1$, since the multiplier of $T$ is regular and has the prescribed nonzero value. At $X=A$ the translated summand is divisible by $(X-A)^h$, which suffices since $eh\ge w-ex-dy$. The argument for $Y$ uses the reciprocal consecutive ratio for the $Z_j$ and the factor $(Y-B)^h$ remaining after denominators are cleared.

On the monomial in (4) the first operator raises the $X$ exponent by at most $c$, with coefficient at that exponent

$$
2(a-kr)+w(A+2)-hA.
$$

The second raises the $Y$ exponent by at most $c$, with coefficient $2(b+\ell r)-(w+h)B$. These follow by expanding the two highest terms in (7). Write

$$
\alpha=a-kr,\qquad \beta=b+\ell r .
$$

Suppose a nonzero relation satisfying (3) has least slack $D>0$. For all $i,j\ge0$ with $c(i+\rho j)<D$, apply the two operators $i,j$ times. All new slacks are positive. The vanished differential gives a relation among the original least-slack coefficients, each multiplied by its original nonzero leading constant, by the common factor $\lambda^{ci}\mu^{cj}$, and by a polynomial of degree $i$ in $\alpha$ times one of degree $j$ in $\beta$. The last two polynomials are products of the displayed linear factors with successive increments $2c$. Terms that gain less than the maximum exponent do not enter this leading coefficient. By triangularity the same vanishing holds against **every** monomial $\alpha^i\beta^j$ with $c(i+\rho j)<D$.

We use two consequences.

1. If the least-slack group has $s$ distinct $\alpha$'s, one per term, and $D>c(s-1)$, the Vandermonde matrix is invertible. This is impossible.
2. On a fixed slack group, $\alpha+\rho\beta$ equals a constant plus $(\rho-1)r$, by (4). Since $\rho>1$, the terms with largest $r=r_0$ can be isolated by a polynomial of degree $r_0$ in this linear form, vanishing for $0\le r<r_0$. If there are $s$ terms with $r=r_0$, it suffices that $D>c(\rho r_0+s-1)$. Indeed, multiply this polynomial by $1,\alpha,\ldots,\alpha^{s-1}$ and apply the first argument on that row.

For $\rho=p/q$ in lowest terms, equality of $\alpha$ and slack for two terms implies $p\mid(r-r')$. In fact $a-a'=k(r-r')$ and $\rho(\beta-\beta')=(\rho-1)(r-r')$. Thus the $\alpha$'s are distinct whenever $0\le a<kp$ for every term. Within a fixed parity and a fixed $r$, different terms of equal slack have their $a$ exponents separated by a multiple of $2p$.

## 3. Two bounds that leave finitely many lengths

### 3.1. Large shorter length

Take $w=3,x=y=1$. Write $D_r=(r-1)A+(2-r)B\rho-1-\rho$. For each $0\le r\le3$ take all nonnegative $a,b$ with

$$
\left(1+\frac{3}{2p}\right)a+\rho b < D_r-3r\rho. \tag{8}
$$

In each parity a relation among the resulting columns is impossible by the second consequence of (7). In the highest row of its least-slack group the largest $a$ is at least $2p(s-1)$, so (8) supplies precisely the required strict inequality.

If there are more than $k\ell$ columns a relation exists in some parity by (5). The number of lattice points under each strict cut in (8) is at least the area of its triangle, strictly greater for a nonempty triangle of positive area. This follows by covering it by unit squares with the counted points as lower left corners. The mean of the four right sides is $(k-3+(\ell-12)\rho)/2$. By convexity of $(t_+)^2$ and the arithmetic-geometric mean inequality, when $\ell>12+3/\rho$ the total area is at least

$$
\frac{(k-3+(\ell-12)\rho)^2}{2\rho(1+3/(2p))}
\ \ge\ \frac{2k(\ell-12-3/\rho)}{1+3/(2p)} .
$$

We have therefore excluded every case with

$$
(2p-3)\ell\ge48p+12q. \tag{9}
$$

This includes $\ell\ge108$, by taking $p=2,q=1$ separately and using $p\ge3,\ q<p$ otherwise. Also (9) follows from

$$
2(\ell-24)(k-1)q\ge \ell(12q+3\ell)
$$

by (1). For $31\le\ell\le107$ and $k\ge234$ the latter holds already for $q=1$, by checking the two endpoints of the concave quadratic inequality in $\ell$. If it holds at one $q$ it holds for larger $q$.

### 3.2. Large first length

For $3\le\ell\le30$ we use (7) in the $X$ direction. The following small rational calculation gives a bound $k\ge K$ above which this direction alone suffices.

| $\ell$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 through 30 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $K$ | 197 | 128 | 89 | 84 | 80 | 85 | 87 | 234 |

Choose $(w,x,y)$ from $(3,1,1),(4,2,1),(5,3,1),(5,2,1)$. The slack at $a=b=0$ is less than $k$ for the first three choices and less than $2k$ for the last. To see this, it suffices to check $r=0,w$ by linearity. At zero use $B\rho<k$, and at $w$ use $\ell\rho\ge k-1$. Hence $a<kp$ for every positive-slack term.

Put $\theta=(k-1)/\rho$. It lies between $(\ell-1)(K-1)/K$ and $\ell$. For a fixed second parity $v$, list the layers $(r,b)$ with $b\equiv v-B(w-r)\pmod 2$, in decreasing order of

$$
Z_{rb}=(r-x)\theta+(w-r-y)B-y-b.
$$

Only layers with $Z_{rb}>0$ can help. For the layer of index $n$ starting at zero, select all $a\ge0$ with $a<\rho Z_{rb}-x-cn$. For a given slack each layer supplies at most one term. Among the terms of any least-slack group the largest layer index is at least its size minus one, so the first consequence of (7) applies. The total equation bound in the two first parities is $kE$ with $E=\sum_{i,j} H_\ell(v+j)N_{ij}$. Thus the first $M$ layers suffice if

$$
(K-1)\left(\sum_{n=0}^{M-1} Z_n-E\theta\right)
>\theta\left(E+Mx+\frac{cM(M-1)}2\right). \tag{10}
$$

Indeed this inequality persists with $k$ in place of $K$ and gives $\sum_n(\rho Z_n-x-cn)>kE$. Negative summands only weaken the lower bound. The chosen list is allowed to stay fixed even if its order ceases to be optimal.

The function **large_k** in [verify_ranges.py](verify_ranges.py) checks (10) using rational numbers. Starting at the left endpoint, sort the layers there for each choice of parameters. For each initial segment the inequality is affine in $\theta$. Among those giving strict inequality at the current point, extend to the furthest right boundary of validity and start again there. The program requires strict progress until passing $\ell$. The list bound in the loop follows from $\ell-2\le\theta\le\ell$. This proves the table.

## 4. The finite range for the first derivatives

All that remains is $3\le\ell\le107$, $\ell<k<234$, with the smaller bounds of §3.2 when applicable. There are still infinitely many possible rational slopes. Here is the precise reduction used by [verify_ranges.py](verify_ranges.py).

### 4.1. Intervals and individual points

For 410 pairs of lengths we give a cover by intervals and, where needed, singletons. **check_segments** takes the union of the two data sets described here and in §5. It checks every left endpoint greater than one and a midpoint between each two consecutive endpoints, including the two limits in (1) among the cuts. On each such open segment membership is constant. The right endpoint $k/B$ is excluded by (1).

Each row of [rank-intervals.json](rank-intervals.json) gives

$$
k,\ell,L_n,L_d,\mathrm{op},H_n,H_d,w,x,y,u,v,I,J,r,a,b .
$$

The endpoints are $L=L_n/L_d$ and $H=H_n/H_d$. The right endpoint is excluded. The left endpoint is included if $\mathrm{op}=0$. The last five integers specify a term with the indicated pair $(I,J)$ from (4) and the indicated parity. Its slack is positive on this interval. Take all terms of the same parity with slack strictly greater throughout. This test is linear in the slope, so it suffices to check weak inequalities at both ends, strict inequality at any included end and strict inequality at the midpoint.

The matrix (6) on these other terms has full row rank modulo $100003$ for every one of the 1,624 rows, as checked in [verify_ranks.py](verify_ranks.py). Hence it has full row rank over $\mathbb Q$, since the entries are integers. The specified column is therefore a linear combination of those other columns. The unique least-slack test of §1 applies. This reasoning uses only a lower bound on rank from modular arithmetic.

### 4.2. All other pairs of lengths

First take $q\ge2B$. For the cubic construction select $0\le b<B$ and all $a\ge0$ for which the slack is positive at both limits $A/\ell,k/B$. For each remaining pair of lengths the function **generic** finds a parity with more columns than (5). There are no ties in this parity. Indeed $J$ varies in an interval of length at most $3B+B-1<2q$. A tie would require $J-J'$ to be a multiple of $2q$, since both coordinate differences are even and $p,q$ are coprime. Equal $J$ forces identical $r,b$ by the bound on $b$, and then identical $a$.

For $1\le q<2B$ the loop takes precisely the coprime $p>q$ with $\ell p\ge Aq,\ Bp<kq$, omitting cases already covered by (9). The function **shifted** tries $(3,1,1)$ and $(4,2,1)$. In a parity class a tie requires $J\equiv J'\pmod{2q}$. Within each such bin the layers $(r,b)$ are ordered by decreasing slack with $a=0$. As in §3.2 take every $a$ with slack greater than $cn$ in the layer of zero-based index $n$. It suffices for one of the four resulting counts to exceed (5).

### 4.3. Cubic rank after two triangular changes of basis

The last test at a fixed rational slope uses the cubic construction. In a parity choose a term with smallest positive slack $s$. We test whether the columns of **strictly** greater slack span the whole parity space modulo $100003$. The following dimension reduction keeps the matrices small.

Divide the grid rows by $W_i Z_j^2$. The four types of column are now $W_i^{r-1} Z_j^{1-r}X_i^a Y_j^b$. Use monic orthogonal polynomials $H_a$ in the first grid with uniform weights, and $G_b$ in the second with weights $Z_j^2$. The functions in **moments** use the recurrence $H_{a+1}=XH_a-(h_a/h_{a-1})H_{a-1}$ with $h_a$ the squared norm, and likewise for $G$. This follows by expanding $XH_a$ in the orthogonal basis, using the symmetry of multiplication by $X$ and reflection in zero. All required norms are checked to be nonzero in the prime field. The space has basis $H_aG_b$ with $0\le a\le A$, $0\le b\le B$, $a\equiv u-A,\ b\equiv v\pmod2$.

The $r=1$ columns of slack greater than $s$ span the basis elements with $a+\rho b<D_1-s$ by triangularity. For $r=2$ the corresponding region is $(A-a)+\rho(B-b)<D_2-s$. Indeed

$$
\sum_i W_i X_i^j=0\quad(0\le j<A),\qquad \sum_i W_i X_i^A\ne0
$$

by finite differences, and likewise for $Z_j$. Thus $W_i X_i^d$ starts at degree $A-d$ when expanded in the $H$ basis. The vector $Y_j^e/Z_j$ starts at degree $B-e$ in the $G$ basis, since the inner product has weights $Z_j^2$. The first nonzero coefficients are invertible. This gives the opposite triangular change of basis, with the asserted span.

Discard both regions and project the $r=0,3$ columns of slack greater than $s$ to the remaining coordinates. Up to nonzero row factors the entries for the column $(r,d,e)$ are

$$
\left(\sum_i H_a(X_i)W_i^{r-1}X_i^d\right)
\left(\sum_j G_b(Y_j)Z_j^{3-r}Y_j^e\right).
$$

The function **cubic** checks full row rank on this complement, trying a subset of the columns first. There is no numerical tolerance in this test. The moduli, grid sizes and all dot products in the programs fit in signed 64-bit arithmetic after the displayed modular reductions. Rank computations over the prime field use FLINT.

The range verifier uses **generic** for 13,259 pairs of lengths. Among the individual slopes that require a test after (9), 564,107 pass the translation count and 2,428 pass the projected rank test.

## 5. Higher derivatives for small lengths

The other part of the interval data consists of 144 explicit integer identities, in [small-identities.json](small-identities.json). The polynomials used are specified in [small-jets.json](small-jets.json). They use the invariant differential construction of [the triple case, §2](Erdos-931-triples.md), now with

$$
F_i=\frac{U^{(i-1)}}{(i-1)!},\qquad G_i=\frac{V^{(i-1)}}{(i-1)!}.
$$

The same infinitesimal change-of-variable check applies because $U,V$ are derivatives of local primitives. For a polynomial $B_d$ of weight $w$ in the list indexed by $w,o$, let $u_d,v_d$ be its respective degrees in the $F$ and $G$ variables. Define

$$
P_{x,s}(X)=
\prod_{X_i\ne0}(X-X_i)^x
\begin{cases}X^s&k\text{ odd},\\1&k\text{ even},\end{cases}
$$

and define $Q_{y,t_0}(Y)$ the same way for the second grid. A record consists of the parameter list $(k,\ell,w,o,x,y,s,t_0)$, the two endpoint fractions as numerator-denominator pairs, a left-open flag, a singleton flag, two integers $I,J$ and a list of rows $(d,a,b,C)$. For a singleton the two endpoints coincide. Otherwise the right endpoint is excluded. Form the differential

$$
P_{x,s}(f)Q_{y,t_0}(g)\sum C f^a g^b B_d(F,G)\,(dt)^w.
$$

At a pair of marked levels with prefactor orders $h_1,h_2$ and local degrees $e,d'$ choose a source parameter $z$ giving

$$
z^iF_i=W_\alpha e(-1)^{i-1},\qquad
z^iG_i=Z_\beta(d'(-1)^{i-1}+T_i),\qquad
\operatorname{ord} T_i\ge i .
$$

Such a parameter follows by integrating $U$ near its simple pole and absorbing the analytic part in $z$, as in the triple case. After removing the common prefactor, expand $f^a g^b$ by the binomial theorem about the two marked levels. For Taylor orders $i,j$ and a monomial $\prod_{\nu\in D}T_\nu$ check vanishing whenever

$$
e(h_1+i)+d'(h_2+j)+\sum_{\nu\in D}\nu<w .
$$

These are finite integer checks since $h_1,h_2\ge1$. They give regularity at every common mark and again there is at most a pole of order $w-1$ at a lone unmatched point.

At infinity use $dt=t\,d\xi$. A term has exponent bounded above in the $\xi$ coordinate by $-m(I'+\rho J')$ with

$$
I'=Au_d-\deg P_{x,s}-a,\qquad J'=Bv_d-\deg Q_{y,t_0}-b .
$$

For each record $I+\rho J>0$ and $I'+\rho J'\ge I+\rho J$ throughout the indicated set. To compute the leading coefficient for a tied pair, replace the symbols by

$$
F_i\longmapsto \frac{(-2)^A A!(-A)^{i-1}}{(i-1)!},\qquad
G_i\longmapsto \frac{(-2)^B B!(-B)^{i-1}}{(i-1)!}\rho^i.
$$

Indeed these are the leading constants after removing $m^w\lambda^{-I'}\mu^{-J'}$ from each term. The sum for the specified pair is nonzero and, at any included left endpoint, the sums for the other tied pairs vanish separately. On the interior the verifier tests the leading polynomial $S$ after clearing denominators. One sufficient test is that $(1+z)^w S((L+Hz)/(1+z))$ has nonzero coefficients of just one sign. Otherwise it uses the rational-root exclusion of [the triple case, §4](Erdos-931-triples.md). Only rational values of $\rho$ are needed.

The [integer verifier](verify_small.py) checks the change of variable identities, all regularity conditions and these leading assertions. The argument at zero in the Laurent case uses the same weight bounds in the reciprocal parameter. We obtain a nonzero differential that must vanish as in §1, completing the proof of the proposition.
