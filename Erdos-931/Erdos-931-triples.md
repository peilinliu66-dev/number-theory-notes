# Finiteness for two disjoint triples with equal prime support

**Theorem.** Only finitely many pairs of integers $x\ge0,\ y\ge x+3$ satisfy
$$
\operatorname{rad}((x+1)(x+2)(x+3))=\operatorname{rad}((y+1)(y+2)(y+3)).
$$
Together with the [equal length proof for $k\ge4$](Erdos-931-equal-lengths.md) this settles all equal lengths in [Erdős 931](https://www.erdosproblems.com/931).

## 1. The geometric statement

Apply the [marked preimage reduction and power separation](https://github.com/peilinliu66-dev/number-theory-notes/blob/91db66fdde17e974c5cecf371941b7efee8b918a/Erdos-931-power-separation.md), based on [Venkat, §§3.1, 3.5 and 4.8](https://hexagonmath.org/pdf/2611.00599v1#page=6) and [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L286). After centering, write $S=\{-1,0,1\}$. An infinite family would yield rational functions $f,g$ of one variable $t$ in one of the following cases.

* Polynomials, with $f^{-1}(S)$ and $g^{-1}(S)$ differing by at most one point.
* Real Laurent polynomials with poles at $0,\infty$, the two orders of each function equal, with $f^{-1}(S)=g^{-1}(S)$.

Let $m,n$ denote the orders **per pole** of $f,g$, respectively. The power separation result and the [strict degree bound](Erdos-931-strict-degree-bound.md) give
$$1<\rho=\frac nm<\frac32.$$
We rule out this whole open interval over $\mathbb C$ under the stated preimage conditions. Once the interval is known we no longer use reality.

## 2. The differentials

Put $L=\log(1-f^{-2})$, $M=\log(1-g^{-2})$ locally off the exceptional levels. In a variable $t$ set
$$
F_i=\frac{L^{(i)}}{(i-1)!},\qquad G_i=\frac{M^{(i)}}{(i-1)!}\qquad (1\le i\le o).
$$
All these derivatives are rational. An index $k$ in a coefficient file designates a polynomial $B_k$ in these symbols, homogeneous of degree $u_k$ in the $F_i$, degree $v_k$ in the $G_i$, and weight $w$ when the subscript is the weight. In the accompanying JSON files the list of polynomials is indexed starting at zero. A triple $[c,d,z]$ represents $z\prod_{i\in c} F_i\prod_{j\in d}G_j$ with the index multisets recorded as comma-separated strings.

Each $B_k$ is killed by each derivation
$$
D_h F_i=\begin{cases}iF_{i-h+1}&i\ge h,\\0&i<h,\end{cases}\qquad
D_h G_i=\begin{cases}iG_{i-h+1}&i\ge h,\\0&i<h,\end{cases}
\qquad 2\le h\le o.
$$
These identities and the degrees are checked by the function **check_polys**. Indeed $D_h$ gives the infinitesimal substitution of $z+\epsilon z^h$ for the local variable at zero, by the normalization of the derivatives. Its exponential is the substitution by the flow of $z^h\,d/dz$, truncated at order $o$. Any truncated coordinate change tangent to the identity is a product of these flows, by successively matching its coefficients from order two up. A linear scaling multiplies the value by the $w$-th power of its scalar. Thus $B_k\,dt^w$ is a well-defined differential of weight $w$.

Each coefficient file has header $w,o,s,t_0,A,B$ and following rows $a,b,k,C_{abk}$. We use
$$
J\,dt^w=f^s g^{t_0}(f^2-1)^A(g^2-1)^B
\sum_{a,b,k}C_{abk}f^{2a}g^{2b} B_k(F,G)\,dt^w.
$$
The three choices are given below. The symbol $t_0$ here denotes an integer in the header.

| Range of $\rho$ | Coefficients | Polynomials | Terms |
|---|---|---|---:|
| $(1,5/4)$ | [low](triple-low.txt) | [weight 19](jets-19-5.json) | 4267 |
| $[5/4,4/3]$ | [middle](triple-middle.txt) | [weight 18](jets-18-4.json) | 3956 |
| $(4/3,3/2)$ | [high](triple-high.txt) | [weight 17](jets-17-4.json) | 2626 |

## 3. Regularity at the finite marked points

Let a common mark have local degrees $p,q\ge1$. Write $r=1$ at the two outer levels for $f$ and $r=-2$ at the center. Use $h$ for the analogous value for $g$. Choose a local parameter $z$ so that $L=rp\log z+\mathrm{const}$. This is possible by extracting a root of a nonzero analytic unit. Then $M=h(q\log z+E(z))$ up to a constant, with $E$ analytic. Consequently
$$
z^i F_i=rp(-1)^{i-1},\qquad z^i G_i=h(q(-1)^{i-1}+T_i),\qquad \operatorname{ord}_z T_i\ge i.
$$
The last assertion follows with $T_i=z^i E^{(i)}/(i-1)!$.

At an outer $f$-level, factor out the common unit $f^s$ and expand $f^{2a}=(1+(f^2-1))^a$. Index $i$ has factor $\binom ai$ and gives order $pX$ with $X=A+i$. At the central level factor out the common unit $(f^2-1)^A$ and use only $i=a$, with $X=s+2i$. In each case the remaining factor for a fixed index is the same analytic function for all terms. Make the corresponding choices $j,Y$ for $g$. The orders of these factors are $pX$ and $qY$.

For each $X,Y$ and each monomial $\prod_{\nu\in D}T_\nu$, collect the coefficients in $z^w J$ after the above substitutions, treating the common factors at $X,Y$ as formal labels. The function **marks** checks that the coefficient is zero whenever
$$
pX+qY+\sum_{\nu\in D}\nu<w.
$$
Since $X,Y\ge1$, only finitely many $p,q$ need to be tested. These identities prove regularity at every common mark. At a lone unmatched point each derivative of order $i$ has pole order at most $i$ and the displayed prefactor has a zero, so $J$ has pole order at most $w-1$. At other points off the poles of $f,g$ all terms are regular.

## 4. Nonzero leading coefficient at infinity

Use a logarithmic variable $\xi$ with $dt=t\,d\xi$. Write $f\sim\lambda t^m,\ g\sim\mu t^n$ at infinity. In the $\xi$ coordinate
$$
F_i\sim-\frac{(-2m)^i}{(i-1)!}\lambda^{-2}t^{-2m},\qquad
G_i\sim-\frac{(-2n)^i}{(i-1)!}\mu^{-2}t^{-2n}.
$$
For each term put $I=2u_k-2a-s-2A$ and $J'=2v_k-2b-t_0-2B$. Its coefficient in the $\xi$ coordinate is $O(t^{-m(I+\rho J')})$. The function **infinity** checks
$$
I+\rho J'\ge -1+\rho
$$
at both endpoints, hence throughout the interval. Equality in its interior is possible only for $(I,J')=(-1,1)$. Up to the common nonzero factor $\lambda\mu^{-1}(-2m)^w/w!$, the leading coefficient of this group is the value at $X=\rho$ of
$$
\sum_{(I,J')=(-1,1)} C_{abk}(-1)^{u_k+v_k}
\sum_{(c,d,z)\in B_k} z X^{\sum_{\nu\in d}\nu}
\frac{w!}{\prod_{\nu\in c\sqcup d}(\nu-1)!}.
$$
It cannot vanish at a rational number in the indicated open interval. The verifier removes powers of $X$ and exact rational linear factors outside the open interval by integer polynomial division. It divides out the content and reduces modulo $7,19,19$, respectively. The resulting polynomials keep their degree and have no roots in the corresponding prime fields. This also excludes rational roots with denominator divisible by the prime, since the leading coefficient survives. At each endpoint of the middle range the function **ends** checks the same leading sum directly. The $(-1,1)$ sum is nonzero and the sum for every other tied pair is zero separately, independently of $\lambda,\mu$.

We obtain $J(t)\sim c\,t^{-w-(n-m)}$ with $c\ne0$. In the polynomial case the only possible finite pole has order at most $w-1$, which contradicts this asymptotic. In the Laurent case the same order estimates in the parameter $1/t$ at the other pole imply $t^w J(t)=O(t^{n-m})$ near zero. The rational function $t^w J(t)$ is therefore regular on the sphere and vanishes at infinity, contrary to $c\ne0$. This completes the proof.

All finite identities use the [standalone verifier](verify_931_triples.py) with integer and rational arithmetic. Run it with Python 3 and assertions enabled.
