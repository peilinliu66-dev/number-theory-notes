# A lower bound for sums of three like powers

[Peilin Liu](https://github.com/peilinliu66-dev) · Version 1, 13 December 2026

**Theorem ([Erdős 325](https://www.erdosproblems.com/325), [weaker bound](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/325.lean)).** For every fixed integer $k\ge3$ and every $\varepsilon>0$, the number $f_{k,3}(x)$ of integers up to $x$ representable as a sum of three nonnegative $k$th powers satisfies

$$
f_{k,3}(x)\gg_{k,\varepsilon} x^{3/k-\varepsilon}.
$$

**Proof.** Use [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem C(i)](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L436-L452) over $\mathbb Q$ with empty boundary. For a smooth projective geometrically integral variety of positive dimension and general type, the [geometric exceptional set](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L371-L388) is proper and closed, and there are only finitely many rational points outside it. Adjoining those points to the exceptional set gives weak Bombieri–Lang over $\mathbb Q$.

Set $P=\lfloor(x/3)^{1/k}\rfloor$ and $S(\alpha)=\sum_{a=1}^P e^{2\pi i\alpha a^k}$. By [M. Davidson and T. D. Wooley, *Bombieri–Lang, Hypothesis $K^*$, and Waring's problem*, Theorem 1.2](https://hexagonmath.org/pdf/2612.01182v1#page=2), for each integer $d\ge2$,

$$
\int_0^1 |S(\alpha)|^{2k}\,d\alpha\ll_{k,d} P^{k+2/d}.
$$

Let $r(n)$ count ordered triples in $\{1,\ldots,P\}^3$ with sum of $k$th powers equal to $n$. Orthogonality and Hölder's inequality on the unit interval give

$$
\sum_n r(n)^2
=\int_0^1 |S(\alpha)|^6\,d\alpha
\le \left(\int_0^1 |S(\alpha)|^{2k}\,d\alpha\right)^{3/k}
\ll_{k,d}P^{3+6/(kd)}.
$$

Every represented value here is at most $3P^k\le x$. Since $\sum_n r(n)=P^3$, Cauchy–Schwarz yields

$$
f_{k,3}(x)\ge\frac{P^6}{\sum_n r(n)^2}
\gg_{k,d}P^{3-6/(kd)}
\gg_{k,d} x^{3/k-6/(k^2d)}.
$$

Choosing $d\ge2$ with $6/(k^2d)\le\varepsilon$ proves the bound.
