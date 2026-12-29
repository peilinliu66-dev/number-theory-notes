# A partition relation for triples of order type $\omega^2$

[Peilin Liu](https://github.com/peilinliu66-dev) · Version 2, 29 December 2026

For a linear order $L$, write $L\longrightarrow(\alpha,k)^3$ if every red-blue colouring of the three-element subsets of $L$ admits a red copy of $\alpha$ or a blue set of size $k$.

**Theorem 1.** For each finite $k\geq3$,

$$
\omega_1\longrightarrow(\omega^2,k)^3
\quad\text{and}\quad
\mathbb R\longrightarrow(\omega^2,k)^3,
$$

where $\mathbb R$ has its usual order.

In particular, $\omega_1\longrightarrow(\omega\cdot2+2,4)^3$. This includes the case singled out at the end of [Jones's paper](https://doi.org/10.1090/proc/13503), where Proposition 5.2 proves $\omega_1\longrightarrow(\omega\cdot2+1,k)^3$ for every finite $k$. Theorem 1 gives [Erdős Problem 70](https://www.erdosproblems.com/70) for all $\beta\leq\omega^2$ and all finite $k\geq2$, since the initial ordinal of the continuum contains $\omega_1$ and $k=2$ is immediate.

For $k=4$, [Komjáth, §10/A](https://doi.org/10.1017/bsl.2025.1) records Schipperus's unpublished result with red target $\omega^2+1$. For general finite $k$, [DotCSV and OpenAI Codex, *Triple colourings of the real line and the first uncountable ordinal*](https://github.com/dotcsv/ErdosProblems/blob/bff903818b5465a2c4d11014de133263e854c9d4/problems/70/paper.pdf) gives a preprint argument for all $\beta<\omega^3$. The proof below uses a different construction for $\omega^2$. For the reflection argument on the real line see also [J. Rusakiewicz Serna, Proposition 0](https://github.com/jrusakie/erdos70-real-orders/blob/7287ae1dde7316d0f0d6011f7a3e3795cd28fc67/proof.md).

We use the forcing approach of Milner–Prikry and Jones. First we prove a relative version in an auxiliary model. We construct an infinite sequence of rows using ultrafilters on tuples and arrange that the mixed-triple tests admit common bounds on uncountable sets. These bounds allow us to add rows and points of earlier rows in the same recursion.

Assume $\mathrm{MA}_{\aleph_1}$ and Todorčević's relation

$$
\omega_1\longrightarrow(\omega_1,(\omega_1\,;\mathrm{fin}\ \omega_1))^2.
\tag{T}
$$

We use (T) in the following form. In any graph $G$ on an uncountable subset $S$ of $\omega_1$ with no uncountable independent set, there are an uncountable $A\subseteq S$ and an uncountable family of pairwise disjoint finite subsets $F$ of $S$ such that every $x\in A$ below $\min F$ has a neighbour in $F$. In particular, if a nonprincipal ultrafilter $U$ is concentrated on a countable subset of $A$, then uncountably many $y\in S$ satisfy $N_G(y)\in U$. Indeed, each $F$ above that countable subset supplies at least one such $y$.

By Todorčević's Theorem 5, these hypotheses also imply $\omega_1\to(\omega_1,\alpha)^2$ for each countable ordinal $\alpha$. We use $\mathrm{MA}_{\aleph_1}$ through two familiar consequences. A family of at most $\aleph_1$ subsets of a countable set with the strong finite intersection property has an infinite pseudointersection, and a family of at most $\aleph_1$ functions in $\omega^\omega$ has a common eventual upper bound.

Here a pseudointersection is a set almost contained in each member of the family, with only finitely many exceptions per member. For the first consequence, use conditions consisting of a finite sequence of distinct points and a finite subfamily. Extensions enlarge the subfamily and append points in the intersection of the old subfamily. Conditions with the same sequence are centred. Meeting the dense sets for including each member and for arbitrarily long sequences gives the assertion, since every finite intersection is infinite. For the second consequence use finite sequences of integers and finite subfamilies of functions, requiring each new term to dominate the values of the old functions at its index. The same argument applies.

**Theorem 2.** Under these assumptions, let $G$ be a graph on an uncountable subset $S$ of $\omega_1$ with no uncountable independent set. Colour its triangles red and blue. For each integer $k\geq 3$, either there is a $G$-clique of order type $\omega^2$ with only red triangles, or there is a $G$-clique of size $k$ with only blue triangles.

We use $c$ for the colouring and assign red to all other triples, including tuples with repetitions. For $U$ an ultrafilter, $U_x P(x)$ means that $\{x:P(x)\}\in U$. Quantifiers are evaluated from the inside out.

## 1. Deleting links

Put $\theta=\omega^2$. The case $k=3$ follows from the pair relation. Assume the theorem for $k-1$ and suppose that $G,c$ witness its failure for $k$. Write

$$
L(U)=\{y\in S:U_x(x\sim_G y)\}.
$$

On $L(U)$ define a graph $D_U$ by joining $y,z$ when $y\sim_G z$ and $U_x(c(x,y,z)=\mathrm{blue})$. There is no uncountable subset of $L(U)$ on which $D_U$ has no uncountable independent set. Otherwise, the induction hypothesis applied to $D_U$ would give a red $\theta$-clique or a blue $(k-1)$-clique. A red clique works in $G$, while a blue clique extends to a blue $k$-clique in $G$ by intersecting the finitely many adjacency and colour tests in $U$. For $U$ principal at $v$ we write $D_v$.

Consequently deleting any finite number of the $D_U$ from $G$ leaves a graph with no uncountable independent set. Indeed, on a purported uncountable independent set for the remaining graph one may successively thin to uncountable independent sets for the deleted graphs, contradicting the hypothesis on $G$. Each $D_U$ is extended outside $L(U)$ by isolated vertices.

## 2. A countably supported ultrafilter

**Lemma.** Let $T\subseteq S$ be uncountable. Let $G_0\supseteq G_1\supseteq\cdots$ be subgraphs of $G$ on $S$, each with no uncountable independent set. Let $H\subseteq S$ be countable, and let $f_j:S\times S\to E_j$ for $j<\omega$ have countable ranges. There is a free ultrafilter $U$ concentrated on a countable set $C\subseteq T$ such that for every $j$,

$$
U_x U_z(x\sim_{G_j} z),\qquad
\forall w\in C\cup H\ \exists d\in E_j\ U_z(f_j(w,z)=d),
\tag{1}
$$

and uncountably many $y\in T\cap L(U)$ satisfy

$$
U_x U_z(c(x,z,y)=\mathrm{red}).
\tag{2}
$$

**Proof.** Suppose otherwise. For every such $U$ satisfying (1), all but countably many members of $T\cap L(U)$ satisfy the blue version of (2).

For every positive integer $r$ and every uncountable $R\subseteq T$ we now construct an ultrafilter $P$ on a countable family of increasing blue $r$-cliques in $R$ with these properties.

1. The $r$ coordinate projections of $P$ coincide with one nonprincipal ultrafilter $U$ satisfying (1).
2. For all but countably many $y\in T\cap L(U)$ we have

   $$
   P_X\bigl(X\cup\{y\}\text{ is a blue }(r+1)\text{-clique}\bigr).
   \tag{3}
   $$

Here (3) concerns $T$ even when $R$ is a proper subset. For $r=1$ choose $x_i$ successively from decreasing uncountable sets $S_i$ starting with $S_0=R$. Choose $x_i$ with uncountably many larger $G_i$-neighbours in $S_i$, and restrict $S_{i+1}$ to these neighbours. Such a point exists, since otherwise a recursion of length $\omega_1$ would give an uncountable independent set in $G_i[S_i]$. Further restrict $S_{i+1}$ by finitely many requirements of the form $f_j(w,z)=d$, choosing $d$ with uncountable fibre on the current set. At stage $i$ handle $j\leq i$, the first $i$ points of $H$ and $x_0,\ldots,x_i$. Each required test is constant on a tail of the sequence. A free ultrafilter on the sequence works, since for $i\geq j$ every later point is a $G_j$-neighbour of $x_i$. For singletons (3) is the definition of $L(U)$.

We first record how to thin a family carrying such a $P$. One may preserve the values of any at most $\aleph_1$ prescribed tests on the tuples, keeping equality of the coordinate projections. Replace each test by its complement if necessary so that each prescribed set lies in $P$, and include tests that the tuples avoid each specified vertex of their countable support. For any finite intersection $E$ of prescribed sets and any finite colouring of the support, some tuple in $E$ is monochromatic. Indeed the unique colour class in $U$ contains every coordinate of a $P$-large collection of tuples. By compactness of the product of finitely many colours over the support, for each $m$ some finite subfamily of $E$ already admits no $m$-colouring avoiding monochromatic tuples.

Apply the pseudointersection principle to the countable set of finite subfamilies of the tuple family. Require that the finite subfamily be contained in each prescribed set and, separately for every $m$, that it admit no $m$-colouring avoiding monochromatic tuples. These requirements have the strong finite intersection property by the previous paragraph since a finite witness may be enlarged arbitrarily within the infinite set $E$. We obtain a sequence of finite subfamilies satisfying each requirement eventually. Any tail of this sequence still contains a monochromatic tuple for each finite colouring. Hence on the union of any tail there is an ultrafilter $P'$ containing the tail unions and the sets of tuples monochromatic for each finite colouring. The finite intersection property follows by taking the common refinement of finitely many colourings. Its coordinate projections coincide, since this holds for the two-colouring given by every subset of the support. It preserves each prescribed test.

In particular, prescribe the values of (3) and of the first-coordinate $G$-neighbourhood tests for every $y\in T$. The new common projection $U'$ then has $T\cap L(U')=T\cap L(U)$ and has (3) with $P'$. If uncountably many $y$ in a specified set satisfy a chosen positive test each, one tail consists entirely of tuples passing the tests of an uncountable subset of those $y$. This follows by counting the possible starting indices of the tails.

For the induction step begin with $S_0=R$. At stage $i$, apply (T) to $G_i[S_i]$ to obtain $A_i\subseteq S_i$, and use the induction hypothesis for $r$ on $A_i$. The resulting common projection is $G_i$-linked to uncountably many $y\in S_i$ by the observation following (T). Except for countably many of them, a large set of tuples both extends to a blue $(r+1)$-clique with $y$ and has every coordinate $G_i$-adjacent to $y$. Include these joint tests in the thinning argument. We obtain a tuple family $\mathcal F_i$, an ultrafilter $P_i$ on it with common coordinate projection $U_i$, and an uncountable $S_{i+1}\subseteq S_i$ above its countable support $C_i$ such that

$$
X\cup\{z\}\text{ is a blue }(r+1)\text{-clique},\quad x\sim_{G_i}z\ \text{ for all }x\in X
\qquad(X\in\mathcal F_i,\ z\in S_{i+1}).
\tag{4}
$$

Before proceeding, further thin $S_{i+1}$ by finitely many of the tests $f_j(w,z)=d$, keeping it uncountable. At stage $i$ handle $j\leq i$, the first $i$ points of $H$ and the first $i$ vertices in a fixed enumeration of each $C_h$ for $h\leq i$. Every required test is eventually handled.

Take a free ultrafilter $V$ on $\omega$. Define $U$ by $U_x=V_i(U_i)_x$, and define a new tuple ultrafilter by

$$
P_{(X,z)}=V_i(P_i)_X U_z .
$$

The notation specifies the quantifiers defining membership. By (4), $P$ concentrates on increasing blue $(r+1)$-cliques, since $U$ concentrates on each $S_{i+1}$. All coordinate projections are $U$. With $C=\bigcup_i C_i$ condition (1) follows, since for each $j$ the adjacency in (4) suffices for all $i\geq j$, and each scheduled test is constant on some $S_{i+1}\in U$. For all but countably many $y\in T\cap L(U)$, the blue version of (2) holds for $U$, and (3) holds for every $i$ for which $y\in L(U_i)$. The union of the exceptional sets for the countably many $i$ is still countable. For each such $y$ outside this union the indices with $y\in L(U_i)$ form a $V$-large set. Therefore $P$-almost every $(X,z)$ has $X\cup\{y\}$ blue and $z\sim_G y$. For each coordinate $x$ of $X$, the joint projection of $(x,z)$ is exactly $U_x U_z$, so $c(x,z,y)$ is blue for $P$-almost every $(X,z)$. Intersecting these finitely many conditions proves (3) for $r+1$.

At $r=k$ we have a contradiction. $\square$

## 3. Constructing countably many rows

We construct uncountable sets $T_0\supseteq T_1\supseteq\cdots$ with $T_0=S$ and rows $A_n\subseteq T_n$ of order type $\omega$, with $A_n<T_{n+1}$. Each row is a red clique. All edges between $A_n$ and $T_{n+1}$ are in $G$, and every triple with two vertices in $A_n$ and one in $T_{n+1}$ is red. For any $G$-edge $yz$ of $T_{n+1}$ the label

$$
f_n(y,z)=\{a\in A_n:c(a,y,z)=\mathrm{blue}\}
\tag{5}
$$

will be finite. Extend $f_n$ by the empty set elsewhere.

When row $A_n$ is chosen it will additionally satisfy the following two conditions.

* For every $a\in\bigcup_{i<n} A_i$, all triples $a,z,z'$ with distinct $z,z'$ sufficiently far along $A_n$ are red.
* For each $i<n$ and $w\in\bigcup_{j\leq n}A_j$, the label $f_i(w,z)$ is constant for all sufficiently late $z\in A_n$.

Before stage $n$ we have nested thinnings $A_i^{(n)}\subseteq A_i$ for $i<n$, each infinite, and a nonempty countable family $\mathcal B_n$ of tuples $(x_0,\ldots,x_{n-1})$ drawn from these thinnings. The family carries an ultrafilter $P_n$ with all coordinate projections free. Begin with the empty tuple. For $i<j<n$ we have colours $p_{ij}$ such that on every tuple

$$
c(x_i,x_j,x_h)=p_{ij}\quad(j<h<n),\qquad
c(x_i,x_j,y)=p_{ij}\quad(y\in T_n).
\tag{6}
$$

On first choosing $p_{ij}$ we also require that

$$
\text{for every }x\in A_i^{(j+1)},\ y\in T_{j+1},
\quad c(x,z,y)=p_{ij}\text{ for all but finitely many }z\in A_j.
\tag{7}
$$

The original rows $A_i$ in (5) stay fixed. The thinnings are only used in (6) and (7).

**The step at $n$.** Apply the lemma to $T=T_n$ with $H=\bigcup_{i<n}A_i$. Use increasing finite sets $H_j$ with union $H$, and take $G_j$ to be $G$ with the links $D_a$, $a\in H_j$, deleted. Section 1 applies to each $G_j$. The functions in (1) are the previously defined $f_i$ for $i<n$, supplemented by constants.

Take $U,C$ given by the lemma. Choose an uncountable $Y\subseteq T_n\cap L(U)$ above $C$ satisfying (2) and thin it to be independent in $D_U$ by Section 1. For each $i<n$ and $y\in Y$, let $p_{in}(y)$ be the colour given by

$$
(P_n)_{\mathbf x} U_z\bigl(c(x_i,z,y)=p_{in}(y)\bigr).
$$

Thin $Y$ further so this finite vector is constant, with values $p_{in}$.

We choose a sequence from the countable support of the product $(P_n)_{\mathbf x}U_z$. For each $y\in Y$ and $i<n$ require both tests

$$
c(x_i,z,y)=p_{in},\qquad
U_t(c(x_i,t,y)=p_{in}).
\tag{8}
$$

Both are large in the product. On the last coordinate require all the following $U$-large tests.

* Adjacency to every fixed $y\in Y$ and $c(z,y,y')=\mathrm{red}$ for each fixed $G$-edge $yy'$ of $Y$. The latter tests are large by independence for $D_U$.
* For each $w\in C\cup H$ and $i<n$, the equation $f_i(w,z)=d$ supplied by (1).
* For every $a\in H$ and $y\in Y$, require $c(a,z,y)$ to take its $U_z$-value.
* For each relation $R$ among the $G_j$ and the relations $R_y(z,t)$ meaning $c(z,t,y)=\mathrm{red}$ for $y\in Y$, include the test $U_t R(z,t)$ and all the large sections $R(w,z)$ with $w\in C$.

Include the tests avoiding each specified vertex in each coordinate. The resulting at most $\aleph_1$ tests are large for the product and have the strong finite intersection property, since the last projection is free. A pseudointersection gives a sequence passing each test eventually. Pass to a subsequence with no repetitions in any one coordinate and with strictly increasing last coordinates $z_h$. Such a subsequence exists by first removing repetitions and then using the infinite Ramsey theorem for the order on the last coordinates.

For each of the relations $R$, for all sufficiently large $h$ the section at $z_h$ is large, so $R(z_h,z_t)$ holds for every $t$ beyond some bound $g_R(h)$. Dominate these functions eventually by one function and thin the sequence so each successive index exceeds its value at the preceding index. Thus each $R$ holds on all pairs of some tail. In particular each $G_j$ does, giving the first additional condition above for every earlier $a$. On a tail the last coordinates form a $G$-clique. Thin once more by Ramsey's theorem to make its triangles red, since there is no blue $k$-clique.

For each $y\in Y$, the adjacencies to $y$, both tests in (8) for every $i<n$, and the pair condition $R_y$ hold on a tail. One common tail works for an uncountable $T_{n+1}\subseteq Y$. Keep that tail of tuples as $\mathcal B_{n+1}$. Its last coordinates form $A_n$, and the coordinate ranges are $A_i^{(n+1)}$ for $i\leq n$. Take any free ultrafilter on this family as $P_{n+1}$.

The tests on $G$-edges of $Y$ give finiteness of (5), and the constant-value tests give the second additional condition. For (6), the earlier tuples already realize the required colours with every point of $T_n$, including the new last coordinate. The first test in (8) gives the new colours with every $y\in T_{n+1}$. For (7), each fixed $x\in A_i^{(n+1)}$ satisfies the second test in (8) for every such $y$. For fixed $x,y$ the last coordinates eventually give this $U$-value by the third bullet.
We strengthen (7) by restricting $T_{n+1}$ further. For $i<n$, $x\in A_i^{(n+1)}$ and $y\in T_{n+1}$ let $b_y(i,x)$ bound the positions of $z\in A_n$ where $c(x,z,y)\ne p_{in}$. For $i<n$ and $z\in A_n$ let $d_y(i,z)$ bound the positions of the points in $f_i(z,y)$ within $A_i$. These are finite bounds by (7) and (5). Here $z,y$ are adjacent and both in $T_{i+1}$. All their arguments apart from $y$ range over a countable set. Code the two functions together on $\omega$. By eventual domination take a common bound modulo finite exceptions. By countable pigeonholing, on an uncountable subset of $T_{n+1}$ the finite sets of exceptions and the values there are fixed. Enlarging the bound there gives common pointwise bounds. Thus on the restricted $T_{n+1}$ we have, for $i<n$,

$$
\begin{aligned}
&\forall x\in A_i^{(n+1)}\quad
 \text{for all sufficiently late }z\in A_n\quad
 \forall y\in T_{n+1}\quad c(x,z,y)=p_{in},\\
&\forall z\in A_n\quad
 \text{for all sufficiently late }x\in A_i\quad
 \forall y\in T_{n+1}\quad c(x,z,y)=\mathrm{red}.
\end{aligned}
\tag{9}
$$

Finally, for each $i\leq n$ and each of the first $n+1$ vertices $a$ of $A_i$ thin $T_{n+1}$ to an uncountable $D_a$-independent subset using Section 1. Only finitely many restrictions occur at this stage. This guarantees that for every $a\in\bigcup_i A_i$ there is $N(a)$ with

$$
c(a,z,y)=\mathrm{red}\quad\text{for every }G\text{-edge }zy\text{ of }T_{N(a)}.
\tag{10}
$$

Indeed all later points are adjacent to $a$. This finishes the recursion.

## 4. Selecting a red clique of type $\omega^2$

Use Ramsey's theorem on the colours $p_{ij}$ to obtain an infinite homogeneous set $I$ of row indices. Its colour is red. Otherwise take $k$ of its indices and go to any stage beyond them. By (6) the corresponding coordinates of any one tuple give a blue $k$-clique.

Activate one row of $I$ at each stage, with index larger than all earlier active indices and all $N(a)$ for the finitely many points $a$ already selected. Then select one new point from each active row, in any fixed order. With $n$ the largest active index, select the new point of row $i$ from $A_i^{(n+1)}$, above all previously selected points of that row. We specify finitely many additional requirements at each selection. Each permits all sufficiently late points of that thinning.

First consider a pair of selected points $x\in A_i$, $z\in A_j$ with $i<j$. We require

$$
c(x,z,y)=\mathrm{red}\quad\text{for all }y\in T_{j+1}.
\tag{11}
$$

If $x$ is selected second this follows from the second line of (9) by taking it sufficiently late. If $z$ is selected second and $j$ was active when $x$ was selected, then $x\in A_i^{(j+1)}$, so the first line of (9) applies. If $j$ was activated later, (10) already applies to $x$ and the edge $zy$, since $z,y\in T_{N(x)}$.

It remains to handle triples with one point $x$ in $A_i$ and two distinct points $z,z'$ in $A_j$, $i<j$. Take $z$ to be selected before $z'$. Use the following rules.

* If $x$ comes after both, choose it outside the finite set $f_i(z,z')$.
* If $x$ comes between them, then when choosing $x$ avoid the finite eventual value of $f_i(z,t)$ along $t\in A_j$, which exists by the second additional condition of Section 3. When choosing $z'$ require it to be late enough for that value to have stabilized.
* If $x$ comes before both and $j$ was already active when $x$ was chosen, require both $z,z'$ to be in the tail for $x$ from the first additional condition of Section 3. If $j$ was activated later, (10) suffices.

The requirements for pairs and triples only refer to earlier selected points and the finitely many active rows. In particular, when choosing $x$ between $z$ and a future $z'$, only one finite set has to be avoided per previously chosen $z$. When $x$ comes before both, the tail bound depends only on $x$ and the later row. Thus the choices can be continued indefinitely.

Every triple in three distinct rows is red by (11). A triple with two points in the earlier row and a point in the later row is red by construction. The remaining triples are covered by the rules above or lie inside a red row. All pairs are edges of $G$. There are infinitely many active rows in increasing order, each containing infinitely many selected points and having order type $\omega$. This proves Theorem 2. $\square$

## 5. Returning to ZFC

Fix a colouring $c$ of the triples of $\omega_1$ with no blue $k$-clique.

We may start the argument from GCH. To see this, first force CH using countable partial functions from $\omega_1$ into the reals, ordered by extension. This forcing is countably closed, preserves $\omega_1$ and adds no reals. Its generic union enumerates all reals. In that extension take $D\subseteq\omega_1$ coding this enumeration and the values of $c$ on triples of countable ordinals. Use, for example, the canonical ordinal pairing function to code finite tuples of countable ordinals. The inner model $L[D]$ then has the same reals and $\omega_1$, contains $c$, and satisfies CH.

For completeness, GCH holds in $L[D]$ also at every infinite cardinal $\kappa\geq\omega_1$ of that model. Working there, each $x\subseteq\kappa$ belongs to an elementary substructure of size $\kappa$ of a sufficiently high limit level of the relativized constructible hierarchy, with the predicate $D$, containing all ordinals up to and including $\kappa$. Its transitive collapse fixes $x$ and all of $D$. By condensation it is a level $L_\beta[D]$ with $\beta<\kappa^+$. Thus $\mathcal P(\kappa)\subseteq L_{\kappa^+}[D]$, as required. A witness obtained in $L[D]$ works in the CH extension, and the final tree argument below transfers it to the original universe.

Starting from GCH, the forcing construction in Todorčević's proof of [Theorem 1](https://doi.org/10.1090/S0002-9947-1983-0716846-0) gives an extension with the same $\omega_1$ in which $\omega_1\to(\omega_1,\eta)^2$ holds for every countable ordinal $\eta$. Indeed, his mixed iteration preserves $\aleph_1$ by Lemma 2 and the observation on p. 712. The subsequent finite-support iteration is c.c.c. (p. 713). Parts (i) and (ii) of his Theorem 1 supply $\mathrm{MA}_{\aleph_1}$ and (T) themselves, as well as the hypotheses of his Theorem 5 (p. 716).

In this extension Theorem 2 for the complete graph on the original $\omega_1$ supplies a red clique of type $\theta=\omega^2$. Fix an enumeration of $\theta$ by the natural numbers in the ground model. The tree of finite order embeddings on initial parts of this enumeration into the ground-model $\omega_1$ whose images have only red triples has an infinite branch in the extension. If it were well founded in the ground model, a rank function there would still rule out such a branch. This gives a red clique already in $L[D]$, hence in the CH extension. Applying the same argument to the initial forcing proves the ordinal assertion in ZFC.

Finally let $c$ colour the real triples with no blue $k$-clique. Fix any injection $t:\omega_1\to\mathbb R$. Colour $\xi<\zeta<\rho$ red if some $s\in\{1,-1\}$ makes $st(\xi)<st(\zeta)<st(\rho)$ and the corresponding real triple red for $c$. Otherwise colour it blue. A blue set of size $(k-1)^2+1$ would have a monotone subsequence of length $k$ by Erdős–Szekeres, giving a blue $k$-clique for $c$ in one sign. By the ordinal assertion we get a red set of type $\theta$. The sign is constant on that set, since the comparisons on any two pairs sharing a point agree by the triple condition. Its image in the corresponding sign gives the result. $\square$

## References

* P. Erdős, [Some problems on finite and infinite graphs](https://www.renyi.hu/~p_erdos/1987-28.pdf), Contemporary Mathematics **65** (1987), 223–228, Problem 3.
* P. Erdős and G. Szekeres, [A combinatorial problem in geometry](https://www.numdam.org/item/CM_1935__2__463_0/), Compositio Mathematica **2** (1935), 463–470.
* A. L. Jones, [Even more on partitioning triples of countable ordinals](https://doi.org/10.1090/proc/13503), Proceedings of the American Mathematical Society **146** (2018), 3529–3539.
* E. C. Milner and K. Prikry, [A partition relation for triples using a model of Todorčević](https://doi.org/10.1016/0012-365X(91)90336-Z), Discrete Mathematics **95** (1991), 183–191.
* S. Todorčević, [Forcing positive partition relations](https://doi.org/10.1090/S0002-9947-1983-0716846-0), Transactions of the American Mathematical Society **280** (1983), 703–720.
