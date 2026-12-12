# Power separation for disjoint blocks with equal prime divisors

[Peilin Liu](https://github.com/peilinliu66-dev) · Version 1, 13 December 2026

Fix $k\ge\ell\ge3$, put $F_j(x)=\prod_{i=1}^j(x+i)$, and call a pair of nonnegative integers $(x,y)$ admissible if

$$
y\ge x+k,\qquad \operatorname{rad}F_k(x)=\operatorname{rad}F_\ell(y).
$$

The order of the lengths follows [Erdős problem 931](https://www.erdosproblems.com/931).

**Theorem.** There is a $\delta=\delta(k,\ell)>0$ such that all but finitely many admissible pairs satisfy $y>x^{1+\delta}$. In particular, for every fixed $C>0$ only finitely many admissible pairs satisfy $y\le C(x+k)$. This proves the finiteness assertion in the [additional-condition variant](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/931.lean). For all but finitely many pairs there is a prime strictly between $x$ and $y$.

The case $C=2$ is the question about finitely many exceptions to the separation suggested by Erdős. The proof reduces the problem to finitely many curves and excludes equal growth of the two coordinates. The key case is a pair of polynomials of equal degree whose marked inverse images can differ by a single point.

## 1. Reduction to curves

Use the reduction of [S. Venkat, *Equal prime divisors in disjoint blocks of consecutive integers*, §§3.1 and 3.5](https://hexagonmath.org/pdf/2611.00599v1#page=6), with the height inequality supplied by [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L286). Write $V=\{-k,\ldots,-1\}$ and $H=\{-\ell,\ldots,-1\}$. On $\mathbb P^1\times\mathbb P^1$ mark the vertical fibres over $V\cup\{\infty\}$ and horizontal fibres over $H\cup\{\infty\}$. This reduced divisor $D$ has simple normal crossings and $K+D$ has bidegree $(k-1,\ell-1)$. Outside a proper closed set, the inequality for degree-one points, with the ample bundle $\mathcal O(1,1)$ and $0<\eta<1/2$ rational, gives for positive admissible pairs

$$
(k-1-\eta)\log x+(\ell-1-\eta)\log y
\le \log\operatorname{rad}(F_k(x)F_\ell(y))+O(1)
\le k\log x+O(1).
$$

A prime at a crossing is counted only once. Since $y\ge x$ and $\ell\ge3$, both coordinates are bounded outside that closed set. For each fixed $x$ the consecutive integers $y+1,y+2$ are supported on a fixed finite set of primes, so the $S$-unit equation gives only finitely many such $y$. A fixed $y$ bounds $x$ as well.

We may thus work on finitely many geometrically irreducible curves containing infinitely many admissible pairs. Each is defined over $\mathbb Q$, since distinct conjugates have only finitely many intersections. On the smooth projective normalization let $f,g$ be the coordinate functions. Write $I$ for the union of their pole sets and put
$E=f^{-1}(V)\setminus I,\ J=g^{-1}(H)\setminus I$, as sets of geometric points.

The rational lifts of nonsingular admissible points are $S$-integral away from $I\cup(E\triangle J)$ for a fixed finite set $S$. Indeed, after passing to a splitting field and omitting the primes of bad reduction and of coincidence of distinct marked values and their images, reduction to a pole contradicts integrality. At a point of $E\setminus J$, reduction gives $f$ in the first grid and $g$ outside the second, contradicting equality of prime supports. The reverse discrepancy works the same way. Siegel's theorem now gives genus zero and $|I|+|E\triangle J|\le2$. The normalization has a rational point, hence is $\mathbb P^1$ over $\mathbb Q$.

If $I$ consists of two rational points, a rational parameter sending them to $0,\infty$ takes values of bounded denominator both for itself and its inverse at the integral lifts. Indeed, a rational function regular off $I$ is integral over the affine coordinate ring by finiteness of normalization. A monic equation with polynomial coefficients over $\mathbb Q$ then bounds denominators at integral lifts by a common multiple of the coefficient denominators. This would give only finitely many lifts. Thus there is either one rational pole or a pair of quadratic conjugate poles. In the latter case both coordinates have both poles, and they are real because the coordinates become unbounded along real points of the normalization.

At a single pole take a rational parameter putting it at infinity. Both coordinates become polynomials. Write $m=\deg f$ and $n=\deg g$. For two poles write $m,n$ for the total degrees of the maps, whose pole orders at each pole are $m/2,n/2$. In either situation $y\asymp x^{n/m}$ along the unbounded admissible points, hence $n\ge m$. In the two-pole case $E=J$, and the trace criterion of [Venkat, §4.8](https://hexagonmath.org/pdf/2611.00599v1#page=13) excludes $n=m$ since then the reduced denominator of the order ratio is one and $\ell\ge3$.

## 2. Equal polynomial degrees

**Proposition.** Let $f,g$ be nonconstant polynomials of degree $d$ over $\mathbb C$ whose leading coefficient ratio $a=\operatorname{lc}(g)/\operatorname{lc}(f)$ is real and at least one. Let $V,H$ be intervals of consecutive integers of cardinalities $k\ge\ell\ge3$. If the geometric sets $f^{-1}(V)$ and $g^{-1}(H)$ have symmetric difference of cardinality at most one, then $g$ is affine in $f$.

For the ordered problem the leading coefficient hypothesis follows by taking the limit of $g(t)/f(t)$ along the infinite positive branch. The initial reduction follows the first-moment argument of [Venkat, Lemma 5.4](https://hexagonmath.org/pdf/2611.00599v1#page=16).

**Proof.** Assume that $g$ is not affine in $f$. Translate the target intervals to start at zero. Define the averages

$$
(SP)(x)=\frac1d\sum_{f(t)=x} P(g(t)),\qquad
(TP)(y)=\frac1d\sum_{g(t)=y} P(f(t)),
$$

where roots are counted with multiplicity. For a monic polynomial $P$ of positive degree $r$, these are polynomials of degree $r$ with leading coefficients $a^r$ and $a^{-r}$ respectively. Indeed, symmetric polynomials of the roots of $f(t)-x$ are polynomials in $x$ after normalization by the fixed leading coefficient. Every root tends to infinity as $|x|\to\infty$, so $g(t)/x$ tends to $a$ on every sheet. The reverse calculation is identical.

A level is completely matched if every point over it maps into the other marked grid. For $r$ distinct levels of a polynomial of degree $d$ there are at least $rd-(d-1)$ distinct points above them, since a root of multiplicity $e$ uses $e-1$ zeros of the derivative.

Among at least $k-1$ completely matched $f$-levels, the extreme ones differ by at least $k-2$. The first moment $S(Y)=ax+b$ takes values in $[0,\ell-1]$ there. Equality in the width bound would put both endpoint averages at the two extremes, so $g=af+b$ at every point of those two fibres. They have at least $2d-(d-1)=d+1$ distinct roots between them, by the derivative bound. Thus equality would give an affine relation. Consequently $a(k-2)<\ell-1$, hence $k=\ell$. Write $L=k-1$.

The two outer $f$-levels cannot both be completely matched, since their averages would differ by $aL\ge L$. The unique mismatch is therefore an $f$-point over one endpoint. Reflect both target grids by $z\mapsto L-z$ if necessary to place this endpoint at $0$. Every $g$-level is completely matched. Applying the endpoint argument in reverse now excludes $a=1$, so

$$
1<a<\frac L{L-1}.
$$

Let $N$ count the distinct points in $g^{-1}(H)$, all of which are common. The derivative bound gives $N\ge Ld+1$. On functions on the grid $\{0,\ldots,L\}$, $T$ is a stochastic operator. Interpolation identifies this function space with polynomials of degree at most $L$. In the monomial basis $T$ is triangular, giving

$$
\operatorname{tr}(T)=\sum_{r=0}^L a^{-r}.
$$

At most $d$ distinct common points lie on the diagonal $f=g$. All others contribute at least $1/d$ each to the off-diagonal sum of $T$ in the point basis. Thus

$$
Ld+1\le N\le d+d(k-\operatorname{tr}(T)),
\qquad \operatorname{tr}(T)<2.
$$

If $L\ge3$, then $1/a>(L-1)/L\ge2/3$ and already $1+1/a+1/a^2>2$. This leaves $L=2$, with $a>(1+\sqrt5)/2>8/5$.

For this last case use the following nonnegative weights, indexed by the two grids.

| $i$ | $P_i(Y)$ | $Q_i(X)$ |
|---|---|---|
| $0$ | $2(Y+2)^2$ | $9X(2-X)+18X$ |
| $1$ | $4Y(2-Y)+9Y$ | $18(X-1)(X-2)$ |
| $2$ | $23(2-Y)+4Y+2(Y-1)(Y-2)$ | $9X(2-X)$ |

All these weights are nonnegative on $\{0,1,2\}$. The exceptional opposite coordinate is real even over $\mathbb C$. The first moment $S(Y)=ax+b$ is real on the two matched levels, hence at $0$. In the average over $0$ all values except the one exceptional value are real, and the latter occurs with positive multiplicity. Thus $P_0$ is also nonnegative at that value.

The matrix of $P_i(j)+Q_j(i)+19\mathbf{1}_{i=j}$, indexed by row $i$ and column $j$, is

$$
\begin{pmatrix}
27&54&32\\
27&32&27\\
86&27&27
\end{pmatrix}.
$$

Since each common point is counted at least once in each average before normalization, each weight is nonnegative where used, and the diagonal contains at most $d$ points, this implies

$$
\frac{27N}{d}
\le 19+\sum_{i=0}^2 (SP_i)(i)+\sum_{j=0}^2 (TQ_j)(j).
$$

Using $S(Y)=ax+b$ and $S(Y^2)=a^2x^2+cx+e$, the first sum is $4a^2-33a+58$. The unknown constants cancel because the quadratic coefficients are $(2,-4,2)$ and the linear coefficients are $(8,17,-25)$. Similarly the reverse sum is $36-18/a-18/a^2$ by the coefficient lists $(-9,18,-9)$ and $(36,-54,18)$. Hence

$$
54<\frac{27N}d\le 4a^2-33a+113-\frac{18}a-\frac{18}{a^2}.
$$

The right side is decreasing on $[8/5,2]$, since its derivative is at most $16-33+18(5/8)^2+36(5/8)^3<0$. Its value at $8/5$ is less than $54$, a contradiction. This proves the proposition.

## 3. Conclusion

An affine relation in the ordered application is also excluded directly. If $g=af+b$, then $a\ge1$ and the two target sets $V$ and $(H-b)/a$ have symmetric difference at most one, since every level of $f$ has a preimage. Hence $k\le\ell+1$. For $k=\ell$ they must coincide, forcing $a=1$ and $b=0$ in the original common coordinate system. For $k=\ell+1$ the shorter progression is contained in the longer one. Its step $1/a$ is a positive integer at most one, so it is one. Its translation then gives $g-f=0$ or $1$ on the original grids $\{-k,\ldots,-1\}$ and $\{-\ell,\ldots,-1\}$. All cases violate $g-f\ge k$.

It follows that $n/m>1$ on each of the finitely many curves under consideration. Choose $\delta>0$ strictly below all the positive numbers $n/m-1$, taking any $\delta>0$ if there are no such curves. For each remaining curve, $y\asymp x^{n/m}$ now implies $y>x^{1+\delta}$ for large $x$. In particular $y>C(x+k)$ eventually for each fixed $C$. Taking $C=2$ and applying Bertrand's postulate to $x+k$ also gives the assertion about primes.
