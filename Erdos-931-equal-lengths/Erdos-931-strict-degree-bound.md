# A strict degree bound for two marked intervals

[Peilin Liu](https://github.com/peilinliu66-dev) · Version 1, 13 December 2026

Let $k\ge\ell\ge3$. Let $f,g$ be nonconstant rational functions on $\mathbb P^1$ of degrees $m,n$, with the same pole set $I$. Assume that either

* $I$ is a singleton, or
* $I$ consists of two real points, the functions are real, and each function has equal pole orders at those points.

Let the inverse images of the intervals $V=\{0,\ldots,k-1\}$ and $L=\{0,\ldots,\ell-1\}$ coincide as sets, with common set $E$. These are the exact matching cases of the reduction of [Venkat, §§3.1 and 3.5](https://hexagonmath.org/pdf/2611.00599v1#page=6) for [Erdős 931](https://www.erdosproblems.com/931), after translating the two intervals.

**Theorem.** Except when $k=\ell$ and $m=n=1$, we have

$$
(\ell-1)n+2-|I| < km .
$$

## 1. The extremal configuration

Riemann–Hurwitz bounds the total ramification of $g$ away from its poles by $n+|I|-2$, in fact with equality. Therefore

$$
(\ell-1)n+2-|I|\le |E|\le km.
$$

If equality holds throughout, every finite critical point of $g$ off the poles lies in $E$, and $f$ is unramified at every point of $E$. We argue by contradiction from now on. Write

$$
P(X)=\prod_{i=0}^{k-1}(X-i),\quad
Q(Y)=\prod_{j=0}^{\ell-1}(Y-j),\quad
w_i=(-1)^i\binom{k-1}{i},\quad z_j=(-1)^j\binom{\ell-1}{j}.
$$

The following quotient of differentials is a rational function.

$$
H=\frac{(-1)^{k-1}(k-1)!\,df/P(f)}
{(-1)^{\ell-1}(\ell-1)!\,dg/Q(g)} .
$$

It has no poles off $I$. Indeed both differentials have simple poles at all points of $E$, and the denominator has no zeros elsewhere off $I$. At a point over $(i,j)$ at which $g$ has local degree $q$, taking residues gives

$$
H(t)=\frac{w_i}{q z_j}.
$$

In the one-pole case, $H$ has pole order $(\ell-1)n-(k-1)m=m-1$. In the two-pole case its order at each pole is $m/2$.

For $h=1,2$ put

$$
M_h(x)=\frac1m\sum_{f(t)=x}H(t)^h
$$

with multiplicities. These traces are polynomials since they have no finite poles. In the one-pole case their degrees are respectively at most zero and one by growth at infinity. With two poles their degrees are at most one and two, and $M_2$ has strictly positive quadratic coefficient. Indeed half the sheets tend to each pole, and the two real limits of $H/f$ there are nonzero. The leading coefficient is the average of the squares of these limits. All trace values on the marked grid are real.

In particular $M_2$ is convex on the real interval spanned by $V$. At each endpoint $|H(t)|\le1$ at every point of the fibre, so $M_2(i)\le1$ throughout $V$, strictly at interior levels in the two-pole case.

## 2. Unequal lengths

For a fixed $i$, the identity $q|z_j|=|w_i|/|H(t)|$ and Jensen's inequality for $s\mapsto s^{-1/2}$ give

$$
\sum_{f(t)=i} q |z_{g(t)}|
\ge m|w_i| M_2(i)^{-1/2}\ge m|w_i|.
$$

After summing, $n2^{\ell-1}\ge m2^{k-1}$, strictly for two poles. If $k>\ell$ then $2^{k-\ell}\ge k/(\ell-1)$, first at $k=\ell+1$ by $\ell\ge3$, and then by induction. This contradicts the extremal value of $n/m$, which is strictly below $k/(\ell-1)$ for one pole and equal to it for two poles.

For $k=\ell$ and one pole, $m=1$ forces $n=1$. This is exactly the excluded case. Henceforth $H$ is nonconstant, has degree at most $m$, and $|H(t)|=1$ at no more than $2m$ points of $E$.

## 3. Two triples

For $k=\ell=3$ put $I_i=2/w_i,\ J_j=2/z_j$, so that both lists are $(2,-1,2)$. At any point over $(i,j)$ write $h=H(t)=J_j/(I_iq)$. We claim

$$
2q-\frac{2q}{J_j}+\frac{2}{I_i}(2h-3h^2)+2\mathbf1_{h=1}
\ \ge\
\begin{cases}2&I_i=2,\\ 7&I_i=-1.\end{cases}
$$

Indeed for $(I_i,J_j)=(2,2),(2,-1),(-1,2),(-1,-1)$ respectively the left sides are

$$
q+2/q-3/q^2+2\mathbf1_{q=1},\quad
4q-1/q-3/(4q^2),\quad
q+8/q+24/q^2,\quad
4q-4/q+6/q^2+2\mathbf1_{q=1}.
$$

The first two inequalities follow at once. In the third check $1\le q\le6$, and in the fourth check $q=1,2$ separately. The bounds for larger $q$ follow from the linear terms.

Sum over $E$. The second term sums to zero by the three $g$-fibres. The sum of the third terms is nonpositive, strictly negative for two poles, since $M_1$ is affine and $M_2$ is convex and the coefficients $2/I_i$ form the second difference. At most $m$ points can satisfy $H=1$. Thus $11m\le6n+2m$, strictly for two poles. This contradicts $2n+2-|I|=3m$ in both cases.

## 4. Equal lengths at least four

Write $a=\min(i,k-1-i), b=\min(j,k-1-j)$ and $W_a=\binom{k-1}a$. Let $b_a$ be the number of levels at distance $a$ from an endpoint. It is two except at the unique middle level when $k$ is odd. We use nonnegative weights $A,B,R$ indexed by these distances and a positive integer $D$, satisfying

$$
R_a\le A_b q+B_a\left(\frac{W_a}{qW_b}\right)^2+
D\mathbf1_{W_a=qW_b}\quad(q=1,2,\ldots), \tag{1}
$$

$$
\sum_a b_a\left(R_a-B_a-\frac{k}{k-1}A_a\right)\ge 2D . \tag{2}
$$

All $A_a$ are positive and some $B_a$ at an interior level is positive. Summing (1) over the marked points, using $M_2(i)\le1$ and the bound for $|H|=1$, gives

$$
m\sum_a b_a R_a\le n\sum_b b_b A_b + m\sum_a b_a B_a+2mD.
$$

This contradicts (2) since $n/m<k/(k-1)$ in the one-pole case, and the $M_2$ bound is strict at interior levels in the two-pole case.

Here are weights for $4\le k\le12$.

| $k$ | $D$ | $A$ | $B$ | $R$ |
|---|---|---|---|---|
|4|1|1,2|0,1|2,4|
|5|27|27,54,86|0,9,32|54,90,126|
|6|1|1,2,4|0,1,1|2,4,6|
|7|1|1,2,4,6|0,1,2,3|2,4,7,9|
|8|1|1,2,4,5|0,1,1,2|2,4,5,8|
|9|1|1,2,3,5,7|0,1,1,1,4|2,3,5,7,11|
|10|1|1,2,3,5,6|0,1,1,1,2|2,3,5,6,9|
|11|1|1,2,3,5,7,9|0,1,1,1,2,3|2,3,5,7,10,11|
|12|1|1,1,2,4,6,7|0,0,1,1,1,3|1,1,4,6,7,11|

For (1) it suffices to substitute $q=1,\ldots,10$ since $11\min A\ge\max R$. After multiplying (2) by $k-1$ the respective slacks are $0,0,6,4,4,3,2,5,2$. See [verify_931_boundary.py](verify_931_boundary.py) for the integer checks.

For $k\ge13$ use $D=1$ and the following lists, where the final entry stands for all distances at least four.

$$
A=(1,2,13/4,9/2,23/4),\quad
B=(0,1/4,1/4,1/4,20/(k-4)^2),\quad
R=(2,13/4,9/2,23/4,23/4).
$$

For $b>a$ we have $A_b\ge R_a$. For $a=b$, the cases $q=1$ and $q\ge2$ follow directly. For $a>b$ it suffices to treat $b\le3$ and $q\le5$. Replacing any $a>4$ by $4$ decreases the squared ratio without changing the required bound. For $a\le3$ the ratio $W_a/W_b$ increases with $k$. For $a=4$ use

$$
B_4 (W_4/W_b)^2=\frac54(W_3/W_b)^2,
$$

also nondecreasing. Thus (1) follows from the finite substitutions at $k=13$. The left side of (2) is

$$
\frac94+\frac{75}{4(k-1)}-\frac{20(k-8)}{(k-4)^2}
\ge\frac94-\frac5{4(k-1)}>2.
$$

This proves the strict bound in every case.

## 5. A single unmatched point

Suppose now that $f,g$ are real polynomials and the two inverse images have symmetric difference of size at most one. Then

$$
(\ell-1)n < km .
$$

Indeed, if equality or the reverse inequality held, $g$ would have at least $(\ell-1)n+1\ge km+1$ distinct marked preimages. Hence exactly $km$ points are shared, one additional point belongs just to the $g$-set, and $(\ell-1)n=km$. All marked $f$-preimages are simple and all critical points of $g$ are marked. The quotient $H$ of §1 is still a polynomial, with a zero at the extra point. Its degree is now $m$, so $M_1$ is affine and $M_2$ is strictly convex, the leading coefficient of $M_2$ being the positive square of the leading coefficient ratio of $H$ and $f$.

In §2 the sum over the common set of the quantities $q|z_j|$ is strictly smaller than $n2^{\ell-1}$, so the argument excluding unequal lengths still works. In §3 the sum of $2q-2q/J_j$ is strictly smaller than $6n$, since the omitted term is positive. The other terms use complete $f$-fibres, and the same contradiction follows. In §4 the sum of $A_b q$ is strictly smaller than $n\sum b_b A_b$ for the same reason. This proves the assertion.
