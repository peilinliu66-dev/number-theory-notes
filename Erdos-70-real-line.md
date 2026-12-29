# A transfer for triples on the real line

[Peilin Liu](https://github.com/peilinliu66-dev) · Version 2, 29 December 2026

Write $L\longrightarrow(\beta,n)^3$ if every red-blue colouring of the three-element subsets of a linearly ordered set $L$ has a red copy of the ordinal $\beta$ or a blue set of size $n$. We use the usual order on $\mathbb R$ and write $\mathfrak c$ for the initial ordinal of cardinality $|\mathbb R|$.

**Theorem.** For every finite $n\ge 2$,

$$
(\mathbb R,<)\longrightarrow(\omega\cdot 2+1,n)^3.
$$

In particular this gives the case $(\omega\cdot 2,4)$ of [Erdős Problem 70](https://www.erdosproblems.com/70), singled out in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/70.lean#L134-L146).

The reflection argument and this theorem appear in [J. Rusakiewicz Serna, Proposition 0](https://github.com/jrusakie/erdos70-real-orders/blob/7287ae1dde7316d0f0d6011f7a3e3795cd28fc67/proof.md). The case $(\omega\cdot2,4)$ also appears in [Open Math Agents](https://github.com/elinalise-dragonroad/open-math-agents/commit/db63f2b290cd37671ce157617025acab5e299bb2). For a preprint treating all $\beta<\omega^3$, see [DotCSV and OpenAI Codex, *Triple colourings of the real line and the first uncountable ordinal*](https://github.com/dotcsv/ErdosProblems/blob/bff903818b5465a2c4d11014de133263e854c9d4/problems/70/paper.pdf).

The input is [Jones's theorem](https://doi.org/10.1090/proc/13503) that $\omega_1\longrightarrow(\omega\cdot 2+1,m)^3$ for every finite $m$. The application to the initial ordinal of the continuum by restriction to $\omega_1$ is recorded in [Erdős Problem a Day, report 70](https://erdosproblemaday.com/report/70). To pass to the usual order on the real line, we use the following lemma.

**Transfer lemma.** Let $\beta$ be an infinite ordinal and $n\ge4$ a finite integer. Put $M=(n-1)^2+1$. If an ordinal $\lambda\le\mathfrak c$ satisfies $\lambda\longrightarrow(\beta,M)^3$, then $(\mathbb R,<)\longrightarrow(\beta,n)^3$.

**Proof.** Suppose $c$ is a colouring of real triples with no blue $n$-set. Choose any injection $t:\lambda\to\mathbb R$. For $\xi<\eta<\zeta$ put $(x,y,z)=(t(\xi),t(\eta),t(\zeta))$. Give the index triple the colour

$$
\begin{cases}
c(\{x,y,z\}) & \text{if } x<y<z,\\
c(\{-x,-y,-z\}) & \text{if } x>y>z,\\
\text{blue} & \text{otherwise}.
\end{cases}
$$

If $M$ indices formed a blue set, their images in index order would have a monotone subsequence of length $n$ by the Erdős–Szekeres theorem. In the increasing case its entries, and in the decreasing case their negatives, would form a blue $n$-set for $c$.

There is therefore a red index set $H$ of order type $\beta$. All its triples are monotone under $t$. Indeed all pairwise comparisons on $H$ have the same direction, since two pairs sharing an index belong to one triple, and two disjoint pairs are joined by a pair meeting both. Thus one of $t$ and $-t$ is strictly increasing on $H$. Its image is a red copy of $\beta$ for $c$. $\square$

Applying the lemma with $\lambda=\omega_1$ and $\beta=\omega\cdot 2+1$ proves the theorem for $n\ge4$. For $n=2$ any pair suffices. For $n=3$ either there is a blue triple or every triple is red.

**Converse.** For each countably infinite ordinal $\beta$, the two statements

$$
\begin{aligned}
&(\mathbb R,<)\longrightarrow(\beta,n)^3 &&\text{for all finite }n\ge2,\\
&\mathfrak c\longrightarrow(\beta,n)^3 &&\text{for all finite }n\ge2
\end{aligned}
$$

are equivalent. One direction is the transfer lemma. For the other, fix $n\ge4$ and a colouring of $[\mathfrak c]^3$ with no blue $n$-set. Choose a bijection $u:\mathbb R\to\mathfrak c$. Colour a triple of reals red if its images in real index order are strictly monotone and form a red triple in $\mathfrak c$, and blue otherwise. By Erdős–Szekeres there is no blue set of size $(n-1)^2+1$. A red real copy of $\beta$ maps monotonically into the ordinals. As $\beta$ is infinite, the image cannot be strictly decreasing. Thus it gives a red copy of $\beta$ in $\mathfrak c$. The small finite targets follow at once.

### References

- P. Erdős, [Some problems on finite and infinite graphs](https://www.renyi.hu/~p_erdos/1987-28.pdf), *Contemporary Mathematics* **65** (1987), 223–228, Problem 3.
- P. Erdős and G. Szekeres, [A combinatorial problem in geometry](https://www.numdam.org/item/CM_1935__2__463_0/), *Compositio Mathematica* **2** (1935), 463–470.
- A. L. Jones, [Even more on partitioning triples of countable ordinals](https://doi.org/10.1090/proc/13503), *Proceedings of the American Mathematical Society* **146** (2018), 3529–3539, Proposition 5.2.
