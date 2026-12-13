# A superquadratic Ramsey lower bound for the single-edge subdivision of $K_4$

[Peilin Liu](https://github.com/peilinliu66-dev) · Version 1, 13 December 2026

**Theorem ([Erdős 567](https://www.erdosproblems.com/567), [part (iii)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/567.lean)).** Let $H_5$ be the graph obtained from $K_4$ by subdividing one edge once. For every sufficiently large integer $s$,

$$
R(H_5,K_s)>s^{2+10^{-8}}.
$$

In particular, **the answer for $H_5$ is negative**. The ratio $R(H_5,H)/e(H)$ is unbounded even when $H$ ranges only over complete graphs.

## 1. The problem and the construction

A graph $F$ is Ramsey size-linear if some constant $C_F$ satisfies $R(F,H)\le C_F e(H)$ for every finite simple graph $H$ without isolated vertices. Here $R(F,H)$ is the least order of a complete graph in which every red-blue edge colouring contains a red copy of $F$ or a blue copy of $H$. Copies need not be induced. Erdős, Faudree, Rousseau and Schelp asked about the graph denoted by $G_5$ in [Question 2 of their paper](https://doi.org/10.1017/S096354830000078X). We write $F=H_5$ for this graph. For bipartite targets $H$, the linear bound holds by [Bradač, Gishboliner and Sudakov, Theorem 3](https://arxiv.org/abs/2202.10388).

For a graph $J$, let $\mathcal D(J)$ be the set of unordered pairs of distinct vertices $x,y$ such that $N_J(x)\cap N_J(y)$ contains an edge $uv$. Call $uv$ a *root edge* and $x,y$ two of its *pages*. The third common neighbour of two pages would be the subdivision vertex. Thus

$$
 F\not\subseteq J
 \quad\Longleftrightarrow\quad
 |N_J(x)\cap N_J(y)|=2
 \quad\text{for every }\{x,y\}\in\mathcal D(J).
 \tag{1}
$$

In particular, we can add edges to an $F$-free graph if we create no new triangles and give no pair of pages a third common neighbour. We abbreviate the relations $E(J)$ and $\mathcal D(J)$ to $E$ and $D$. An $ED$ path uses one pair of each type, in either order.

The starting point is a small $F$-free graph, called the seed, in which the independence number of **every** neighbourhood is a vanishing fraction of the degree. We place many copies of the seed on a set of labels. Each label stands for a fibre of vertices. We lift these copies to the vertices by means of affine lines over a finite field, then add a sparse set of supplementary edges between fibres whose labels have a common neighbour.

We superimpose two independent constructions on the same vertex set, discarding whole lifted copies and individual supplementary edges to avoid conflicts. In any putative large independent set, many vertices have distinct labels in one construction. They should span an edge there unless almost all their pairs are blocked by the other construction. We show that this forces a positive fraction of the set into the fibres over a single label neighbourhood in that other construction. There, the supplementary edges impose geometric restrictions in each coordinate. A rank bound for mutually separated subsets of lines reduces the remaining count to the independence numbers of neighbourhoods in the seed.

## 2. A seed with small independent sets in every neighbourhood

Let $r=2^{2j}$ with $j$ a positive integer tending to infinity, let $K=\mathbb F_{r^2}$, and put

$$
 q=2r^{12},\qquad d_*=r^4.
$$

In particular $q$ is a power of two. All asymptotic estimates are along this sequence.

**Lemma 2.1.** There exists a graph $`J_*`$ on $q$ vertices with $`F\not\subseteq J_*`$ and $`E(J_*)\cap\mathcal D(J_*)=\varnothing`$ such that every vertex $v$ satisfies

$$
 d_*\le d_{J_*}(v)\le 2d_*,
 \qquad \alpha(J_*[N_{J_*}(v)])\le C d_* q^{-1/72}.
 \tag{2}
$$

### 2.1. A sparse graph of directions

Let $`S=\{h\in K^\times:h^{r+1}=1\}`$. This multiplicative group has order $r+1$, which is coprime to $3$. For distinct $h,g\in S$ the sum $u=h+g$ satisfies $u^r=u/(hg)$. Hence a nonzero sum determines the unordered pair of summands. If also $u\in S$, then $u^2=hg$, so $h/g$ is a nontrivial cube root of unity in $S$, a contradiction. Thus the graph on $K$ joining points whose difference lies in $S$ is triangle-free.

For every nontrivial additive character $\psi$ of $K$,

$$
 \left|\sum_{h\in S}\psi(h)\right|=O(r^{3/4}).
$$

Indeed, summing fourth powers of these absolute values over all additive characters gives, by orthogonality, $r^2$ times the number of solutions to $h_1+h_2=h_3+h_4$ in $S$. The zero sum contributes $|S|^2$ solutions and the others contribute at most $2|S|^2$. For a fixed nontrivial $\psi$, the $r+1$ characters $\psi(t\,\cdot)$ with $t\in S$ are distinct and give the same sum. This proves the estimate.

The additive characters form an orthogonal eigenbasis of the adjacency matrix, with eigenvalue $r+1$ on constants. Decomposing the indicator of $A\subseteq K$ into its constant and orthogonal parts, we obtain at least

$$
 \frac{r+1}{r^2}|A|^2-Cr^{3/4}|A|
$$

ordered edges in $A$. Thus every $A$ of size at least $u_0=\lceil r^{11/6}\rceil$ spans at least $c|A|^2/r$ unordered edges.

Retain each edge independently with probability $r^{-2/3}$. A binomial tail bound gives maximum degree at most $3r^{1/3}$ with probability $1-o(1)$. The probability of an independent set of size $u_0$ is at most

$$
 \binom{r^2}{u_0}\exp(-c u_0^2 r^{-5/3})=o(1).
$$

The original graph has $O(r^4)$ four-cycles. Indeed, two distinct neighbours of a vertex have at most one further common neighbour by uniqueness of the unordered summands of a nonzero sum. The expected number of surviving four-cycles is $O(r^{4/3})$. Fix a realization satisfying the degree and independence bounds with at most $r^{3/2}$ four-cycles. Delete one edge from each remaining four-cycle. Each deletion increases the independence number by at most one. This gives a graph $L$ on $K$ whose edge differences belong to $S$ and for which

$$
 C_3\not\subseteq L,\quad C_4\not\subseteq L,\qquad
 \Delta(L)\le 3r^{1/3},\qquad \alpha(L)=O(r^{11/6}).
 \tag{3}
$$

### 2.2. Definition of the seed

Write $T_x(a)=xa^r+x^2a$. For $x\ne 0$ this is an $\mathbb F_r$-linear map whose nonzero kernel elements satisfy $a^{r-1}=x$. Since the image of $a\mapsto a^{r-1}$ on $K^\times$ is $S$, the kernel of $T_x$ has size $r$ for $x\in S$, and $T_x$ is invertible otherwise. For $h\in S$ put $I_h=\operatorname{im}T_h$. We have $|I_h|=r$ and every $l\in I_h$ satisfies $l^r=h^{-3}l$. Since $3\nmid r+1$, distinct $h,g\in S$ give $`I_h\cap I_g=\{0\}`$.

Define the additive maps

$$
 P_h(t)=(ht,h^2t,ht^2),\qquad P'_h(t)=(ht,ht^2,h^2t).
$$

For distinct nonzero $h,g$, we have $`P_h(K)\cap P_g(K)=\{0\}`$ by taking the ratio of the second coordinate to the first. The analogous statement holds for $P'_h$.

Take two parts $U,V$, each a copy of $K^2\times K^4$, with vertices $u=(x,z,y)$ and $v=(a,w,b)$ respectively. Define

$$
 B(x,z\mid a,w)=(T_x(a)+T_w(z),\,xw+za,\,x^2w,\,xw^2).
$$

This map is additive in each of its two input pairs. Join $u$ and $v$ across the parts precisely when

$$
 y+b=B(x,z\mid a,w).
 \tag{4}
$$

Within $U$, join $(x,z,y)$ to $(x+h,z,y')$ if $`\{x,x+h\}\in E(L)`$ and $y'+y\in I_h\times P_h(K)$. Within $V$, join $(a,w,b)$ to $(a,w+h,b')$ if $`\{w,w+h\}\in E(L)`$ and $b'+b\in I_h\times P'_h(K)$. These are all the edges. Exchanging $x$ with $w$, $z$ with $a$, and the last two output coordinates interchanges the two rules.

Every vertex has cross-degree exactly $`r^4=d_*`$ and internal degree at most $3r^{1/3}r\cdot r^2=3r^{10/3}$. Fix $v\in V$. Its cross-neighbours are indexed by $(x,z)$. For each fixed $z$ they induce a copy of $L$ as $x$ varies, since the difference in (4) for a step $h$ in $x$ is $(T_h(a),P_h(w))$. By (3), the independence number of the entire neighbourhood is at most

$$
 r^2 O(r^{11/6})+3r^{10/3}
 =O(r^4r^{-1/6})=O(d_*q^{-1/72}).
$$

The other part is symmetric.

### 2.3. Verification of the forbidden configuration

Neither part contains a triangle, since each maps homomorphically to $L$. We check (1) and also show that any two pages of an edge are nonadjacent.

**An internal root edge.** Suppose the edge lies in $U$ and has difference $(h,0,l,P_h(t))$, with the last two entries grouped as an element of $K^4$. Every page lies in $V$ and satisfies $w=t$ and $T_h(a)=l$ by (4). Distinct pages therefore have distinct values of $a$. They are nonadjacent and have no common neighbour in $V$, since internal edges there preserve $a$.

Take two pages and put $s=a_1+a_2\ne 0$. For a common neighbour $(x',z',y')$ in $U$, subtract (4) for the two pages. The second component uniquely determines $z'$. The first gives an equation in $x'$ with linearized polynomial $s^r x'+s(x')^2$, whose kernel has exactly two elements. Each solution determines $y'$ uniquely. The endpoints of the root edge already give two solutions.

**A cross root edge.** Fix $u,v$ satisfying (4). Its pages in $U$ are

$$
 u_h=u+(h,0,B(h,0\mid a,w)),\qquad \{x,x+h\}\in E(L),
$$

and those in $V$ are $v_t=v+(0,t,B(x,z\mid 0,t))$ with $`\{w,w+t\}\in E(L)`$. Consider distinct $u_h,u_g$. They are nonadjacent since $L$ is triangle-free. In $V$, the second component of the difference of (4) fixes $w$ uniquely and the first then fixes $a$ uniquely, since $h+g\notin S$ and $T_{h+g}$ is invertible. Thus their sole common neighbour in $V$ is $v$. A common neighbour $(x',z,y')$ in $U$ has $x'=x$, for otherwise $L$ contains a four-cycle. Hence

$$
 y'+y\in (I_h\times P_h(K))\cap (I_g\times P_g(K))=\{0\},
$$

so this neighbour is $u$.

Finally, for the mixed pair $u_h,v_t$, the discrepancy in (4) is $B(h,0\mid 0,t)=(0,P_h(t))\ne 0$. They are nonadjacent. If a common neighbour in $U$ is reached by an internal step $g$ from $u_h$, its cross-edge to $v_t$ forces the output difference of this step to be

$$
 B(g,0\mid a,w+t)+B(h,0\mid 0,t).
$$

The last three coordinates must lie in $P_g(K)$. The first term already has this property, so $P_h(t)\in P_g(K)$. As $P_h(t)\ne 0$, we have $g=h$. This recovers $x,z$, and (4) recovers $y$. The common neighbour is $u$. Symmetrically the only common neighbour in $V$ is $v$. These cases and their symmetric counterparts prove Lemma 2.1. $\square$

## 3. A sparse graph on the labels

### 3.1. Parameters

Use the following fixed parameters. The large exponents separate the scales of the estimates.

$$
\begin{gathered}
 k_0=24,\quad b=q^{k_0},\quad M=b^3=q^{72},\quad n=q^{600},\quad N=nM=q^{672},\\
 \eta=10^{-5},\quad \gamma=10^{-4},\quad
 a=(1/10+\eta-\gamma)/k_0,\quad \delta=5\cdot 10^{-4},\\
 t=\lceil q^{336-\eta}\rceil,\quad h=\lfloor t q^{-5}\rfloor,\quad
 d=q^{288.1},\quad D_0=qd,\quad \pi=q^{-a},\quad p=q^6/t.
\end{gathered}
\tag{5}
$$

In particular,

$$
 \frac{D_0^2}{n}=q^{-21.8},\qquad D_0b^2\le tq^{1.11},\qquad
 \frac{db^2\pi^{k_0}}{t}=(1+o(1))q^\gamma.
 \tag{6}
$$

Take $n$ labels, and give each label $x$ a fibre $`[x]`$ of $M$ vertices. The fibres are pairwise disjoint. Write $\bar u$ for the label of a vertex $u$ in their union. Throughout, *with high probability* means with probability tending to one. Constants may depend on the fixed exponents.

### 3.2. Conditioning

**Lemma 3.1.** Consider finitely many independent Bernoulli variables with success probabilities $p_i$, where $\max_i p_i=o(1)$. Each bad event $B\in\mathcal B$ is the event that all variables in a specified nonempty set of size at most three succeed. Suppose that for every $i$,

$$
 \sum_{B\ni i}\Pr(B)\le \xi p_i,\qquad \xi=o(1).
$$

We may condition on the event $\mathcal A$ that no bad event occurs. If an event $A$ depends only on the variables in $I$, then

$$
 \Pr(A\mid\mathcal A)\le\Pr(A)\exp\left(4\xi\sum_{i\in I}p_i\right).
 \tag{7}
$$

Under this conditioning the probability of fewer than $\mu/2$ successes in $I$, where $\mu=\sum_{i\in I}p_i$, is at most $\exp(-c\mu)$. For any increasing event its conditional probability is at most its original probability.

*Proof.* Make events adjacent when their variable sets intersect, and put $x_B=2\Pr(B)$. The sum of weights of neighbours of $B$ is at most $6\xi\max_i p_i=o(1)$, so $\Pr(B)\le x_B\prod_{C\sim B}(1-x_C)$. Given avoidance of any set of other bad events, the conditional probability of $B$ is at most $x_B$. To see the usual local lemma induction, first condition on avoiding the non-neighbours, which leaves the probability of $B$ unchanged. The conditional probability of also avoiding the neighbours is at least the product of their $1-x_C$ by the chain rule and induction on the number of conditions. Dividing by this lower bound proves the claim and also gives positivity of the conditioning events.

For $A$, first condition on avoidance of events disjoint from $I$. The remaining weights sum to at most $2\xi\mu$, giving (7) since $-\log(1-x)\le 2x$ for small $x\ge 0$. The lower-tail assertion follows from the Chernoff bound. The last assertion is Harris's inequality, as $\mathcal A$ is decreasing. It also follows by induction on the number of variables, since over the last variable the two conditional expectations are respectively increasing and decreasing. $\square$

### 3.3. Random blocks

Select each injection of the seed vertex set into the $n$ labels independently with probability

$$
 p_0=\frac{nd}{q d_*(n)_q},\qquad (n)_q=n(n-1)\cdots(n-q+1).
$$

Call the image of each selected injection a *block*, retaining the correspondence with the seed. Placing the seed edges in every block gives the label graph $J_0$. Completing every block to a clique gives the shadow graph $P$, with neighbourhoods $P(x)$. Before conditioning, the expected number of blocks containing each label is $`d/d_*`$. For a fixed pair of distinct labels the expected number containing the pair is

$$
 \rho=\frac{(q-1)d}{(n-1)d_*}\le D_0/n.
$$

Condition on avoiding the following bad events.

1. Two specified distinct injections sharing at least two labels are both selected.
2. Three specified distinct injections are all selected, where three distinct labels have their three pairs covered by the three images, one pair in each.

Given the selection of one injection, the sum of the conditional probabilities of bad events involving it is at most $q^2\rho$ for the first type and $q^2n\rho^2$ for the second. For the second bound, choose two labels of the given injection and a third label, then sum over the other two distinct injections. Both bounds are $o(1)$ by (6), so Lemma 3.1 applies. We use this conditioned distribution from now on.

Distinct blocks meet in at most one label and every triangle of $P$ lies in a single block. Thus each edge and each triangle of $J_0$ belongs to a unique block, as do two triangles sharing a root edge. Their two pages are in the same block. Any common neighbour of the pages must belong to it too, by the triangle property of $P$. Lemma 2.1 gives

$$
 F\not\subseteq J_0,\qquad \mathcal D(J_0)\subseteq E(P)\setminus E(J_0).
 \tag{8}
$$

**Lemma 3.2.** With high probability the following properties hold simultaneously.

1. Each label is in at most $`2d/d_*`$ blocks and $\Delta(P)\le D_0$.
2. Two distinct labels have at most $q^2$ common neighbours in $P$.
3. For distinct nonadjacent labels $x,y$ of $P$,

$$
 |\{z\in P(x):P(z)\cap P(y)\ne\varnothing\}|\le d q^{-17}.
 \tag{9}
$$

*Proof.* For the first property use a binomial upper tail, Lemma 3.1 for increasing events, and $`d_*\ge 2`$. For the second, if the labels are adjacent, all their common neighbours are in their unique block. Otherwise, each common neighbour uses two distinct blocks. Choosing a common neighbour rules out at most $2q$ choices using either of its blocks. More than $q^2$ common neighbours would thus allow a greedy choice of 100 of them using 200 distinct blocks. Existence of such a configuration is increasing. Summing over intermediate labels, distinct injections and the two endpoints bounds its probability by $n^2(n\rho^2)^{100}=o(1)$.

For the third property, first work before conditioning and expose all injections containing $x$ or $y$. If both shadow neighbourhoods have size at most $D_0$, the expected number of remaining selected injections covering a pair of distinct labels between the two neighbourhoods is at most $D_0^2\rho\le d q^{-20.8}$. These trials are still independent. The probability that their count exceeds $d q^{-19}$ is at most $\exp(-c d q^{-19})$. The event of an excessive count using the full, untruncated neighbourhoods is increasing. Its unconditional probability is at most this tail bound plus the unconditional probabilities that either neighbourhood exceeds $D_0$. Apply Lemma 3.1 and sum over the endpoints.

Each such block contributes at most $q$ choices of $z$. If a block joining $z$ to some label in $P(y)$ contains $x$, that label lies in $P(x)\cap P(y)$ and determines the block together with $x$. If the block contains $y$, then $z$ itself is in $P(x)\cap P(y)$. The second property bounds these two contributions by $q^2(q+1)$ in total. This gives (9). $\square$

### 3.4. Two-step paths between large sets

Put

$$
 F_z=\bigcup_{x\in P(z)}[x],\qquad U_z=\bigcup_{x\in N_{J_0}(z)}[x].
$$

Thus $U_z$ uses the actual neighbours of $z$ in $J_0$, and $F_z$ also includes the other labels sharing a block with $z$. Fractions of pairs between two vertex sets $X,Y$ are measured in $X\times Y$, allowing overlap.

**Lemma 3.3.** For some sufficiently small fixed $\epsilon>0$, with high probability the following holds simultaneously for all vertex sets $X,Y$ of size at least $h$ and all sets of labels $\mathcal Z$ satisfying

$$
 |F_z\cap X|\le\epsilon |X|,\qquad |F_z\cap Y|\le\epsilon |Y|
 \quad(z\in\mathcal Z).
 \tag{10}
$$

Fewer than $|X||Y|/20$ pairs $(u,v)\in X\times Y$ have $u,v\in F_z$ for some $z\in\mathcal Z$. Moreover, even without (10), the fraction of pairs with equal or shadow-adjacent labels is $o(1)$.

*Proof.* By Lemma 3.2, $|F_z\cap F_w|\le q^2M$ for $z\ne w$. The equal-label fraction is at most $M/h$. Let $f(u)$ count vertices of $Y$ whose labels are adjacent to $\bar u$ in $P$. Expanding the square and separating the cases in which the two vertices of $Y$ have equal or different labels gives

$$
 \sum_{u\in X}f(u)^2\le M|Y||X|+q^2M|Y|^2.
$$

Cauchy–Schwarz proves the last assertion, since $h/(q^6 M)\to\infty$.

Fix a sufficiently large even integer $k$. With high probability there are no $k$ distinct labels with at least $k^2/1000$ pairs joined by two-step shadow paths for which **all** blocks used by the paths are distinct. Indeed, for each connection sum over the middle label and over the distinct injections, at a cost of at most $n\rho^2$ per connection. Existence is increasing, so the probability is at most

$$
 n^k 2^{k^2}(n\rho^2)^{k^2/1000}=o(1).
 \tag{11}
$$

We may take $k=10^6$ here and in the later sampling argument.

If the asserted bound on pairs fails, choose a witnessing path through a label of $\mathcal Z$ for each pair that can be connected. Draw $k/2$ vertices independently and uniformly with replacement from each of $X,Y$. The expected number of connected cross-pairs of sample positions is at least $k^2/80$. Since the count is at most $k^2/4$, it is at least $k^2/1000$ with probability bounded below by an absolute positive constant. By the last assertion, applied also within each set, the sampled labels are distinct and pairwise nonadjacent with probability $1-o(1)$. Each witnessing path then uses two different blocks.

We must avoid block repetitions between paths. Given the two sampled endpoints of one witnessing path, the probability that a new sampled endpoint of a second path belongs to either of its blocks is at most $4qM/h=o(1)$. Any remaining repetition must occur at a shared sample position, with the middle label of the second path in the specified block at that endpoint of the first path.

For each $W=X,Y$, call a label $z\in\mathcal Z$ significant for $W$ if $|F_z\cap W|>\epsilon|W|/q$. There are at most $2q/\epsilon$ such labels. Otherwise, taking just over this many and applying the first two terms of inclusion-exclusion gives a union in $W$ of size at least $2|W|-O_\epsilon(q^4M)>|W|$. At most $O_\epsilon(q^2)$ blocks contain two significant labels for a given $W$, since each pair shares at most one block. Their fibres contain only $O_\epsilon(q^3M)=o(h)$ vertices. The sample avoids these exceptional vertices for both choices of $W$ with probability $1-o(1)$.

For a nonexceptional shared endpoint, each incident block contains at most one significant label for each $W$. That label covers a fraction at most $\epsilon$ of $W$ by (10), and all other eligible labels in the block together cover at most $\epsilon$. Thus, after fixing the first path with nonexceptional endpoints, the new draw for the second path lies in the union of the eligible shadow neighbourhoods of the specified block with probability at most $2\epsilon$. No additional conditioning on the new draw is needed. Sum over $O(k^4)$ possible repetitions and take $\epsilon$ sufficiently small. With positive probability the sample then gives a configuration excluded by (11), a contradiction. $\square$

In particular, for $X,Y\subseteq F_{z_0}$ of size at least $h$, every label other than $z_0$ automatically satisfies (10), because $q^2M=o(h)$.

## 4. Lifting the seed by affine lines

### 4.1. An elliptic quadric and a rank estimate

On $\mathbb F_q^4$ take

$$
 Q(x)=x_1x_2+x_3^2+x_3x_4+\beta x_4^2,
$$

where $\beta$ has absolute trace one. The form in the last two variables is anisotropic, since the image of $X^2+X$ is the trace-zero subspace. In this section a line always has a nonzero direction $v$ satisfying $Q(v)=0$. Use the fourth coordinate to define layers and call a line *transverse* if that coordinate is nonconstant. The normalized directions are

$$
 (1,c^2+ce+\beta e^2,c,e)\quad(c,e\in\mathbb F_q),\qquad (0,1,0,0).
$$

There are $q^2+1$ directions, of which $q(q-1)$ are transverse. The polar form $Q(v+w)-Q(v)-Q(w)$ is nonzero for distinct normalized directions. For two directions of the first type it is the anisotropic form evaluated at the parameter differences, and for different types it is one. Thus three distinct points whose pairwise differences are zeros of $Q$ lie on a single line. Each layer partitions into $q^2$ lines parallel to the first coordinate axis.

**Lemma 4.1.** Let $C_1,\ldots,C_u$ be nonempty sets, each on a line, such that $Q(x-y)\ne 0$ whenever $x,y$ belong to different sets. Write

$$
 A=\log_2 6,\qquad \lambda=A-2,\qquad \sigma=3-A=1-\lambda.
$$

For each $w=2^j\le q$ with $j\ge 0$,

$$
 \#\{i:|C_i|\ge w\}\le C(1+j)q^A w^{-\lambda}.
 \tag{12}
$$

In particular,

$$
 \begin{aligned}
 \#\{i:|C_i|\ge q^{1-\delta}\}&\le C(1+\log q)q^{2+\lambda\delta},\\
 \sum_{|C_i|<q^{1-\delta}} |C_i|&\le C(1+\log q)^2q^{3-\sigma\delta}.
 \end{aligned}
 \tag{13}
$$

*Proof.* At least one of the first two direction coordinates is nonzero. Split the sets into two classes accordingly, choosing a line parallel to the first axis for any singleton. Consider the class with first direction coordinate nonzero. Choose $w$ points from each set of size at least $w$ and form, on all the chosen points, the matrix over $\mathbb F_q$

$$
 K(x,y)=(x_1-y_1)^{w-1}\big(1+Q(x-y)^{q-1}\big),
$$

where the first factor is identically one if $w=1$. Off-diagonal blocks vanish. Within a set the first coordinates are distinct and the block is $(x_1-y_1)^{w-1}$, of rank exactly $w$. Indeed, in characteristic two,

$$
 (X-Y)^{w-1}=\sum_{i=0}^{w-1}X^iY^{w-1-i},
$$

so the block is the product of a Vandermonde matrix, the reversal permutation matrix and the transpose of the Vandermonde matrix.

Write $q=2^e$. The matrix given by the first factor alone has rank at most $w$. For the other term, first extract

$$
 Q(x-y)^{q-w}=\prod_{i=j}^{e-1}Q(x-y)^{2^i}.
$$

Each factor is a sum of at most six products of a function of $x$ and a function of $y$, coming from $Q(x),Q(y)$ and the four terms of the polar form, since Frobenius powers preserve this description. This gives at most $6^{e-j}$ such products.

For the remaining factor $(x_1-y_1)^{w-1}Q(x-y)^{w-1}$ we may work over a quadratic extension, which does not change rank. Factor the form in the last two variables into two linear forms. Denoting the four differences in these coordinates by $X,Y,Z,T$, with the first two unchanged, we have

$$
 X^{w-1}(XY+ZT)^{w-1}
 =\sum_{i=0}^{w-1}X^{w-1+i}Y^i Z^{w-1-i}T^{w-1-i}.
$$

A difference raised to the power $v$ gives at most $2^{s(v)}$ separated products, where $s(v)$ is the number of ones in the binary expansion of $v$. The term $i=0$ gives at most $w^3$. For $i>0$,

$$
 s(w-1+i)=1+s(i-1)=s(i)+v_2(i),\qquad s(w-1-i)=j-s(i),
$$

where $v_2$ is the 2-adic valuation. The term indexed by $i$ therefore gives at most $w^2 2^{v_2(i)}$ products. Their sum for $1\le i<w$ is at most $jw^3$, by grouping according to $v_2(i)$. Thus the whole matrix has rank at most $w+6^{e-j}(1+j)w^3$. Divide by $w$ and add the bound with the first two coordinates exchanged. Since $6^{e-j}w^2=q^A w^{2-A}$, this proves (12). Taking the largest power of two at most the threshold gives the first part of (13). Summing over dyadic size classes gives the second, since $1-\lambda=\sigma$. $\square$

### 4.2. Lifted copies

Identify the vertices of $`[x]`$ with $(x,v)$, where $v=(v_1,\ldots,v_{k_0})\in(\mathbb F_q^3)^{k_0}$. Independently for each label block $C$ and coordinate $i$, make the following choices.

1. Assign the $q$ labels of $C$ to the $q$ layers by a uniformly random bijection, writing $\ell_{Cix}$ for the layer of $x$. Give each label an independent uniform translation $\tau_{Cix}\in\mathbb F_q^3$. The representation of $(x,v)$ in this coordinate is $(v_i+\tau_{Cix},\ell_{Cix})$.
2. Activate every transverse line independently with probability $\pi$, independently of the preceding choices.

A *product line* is a tuple of transverse lines, one in each coordinate. It is active in a block if all its lines are active there. It picks out precisely one vertex of each fibre over the block by intersection with the assigned layers. On these vertices put a copy of the corresponding seed for each active product line. Write $J$ for the union of the edges of all these lifted copies.

Each edge determines its label block uniquely. Its endpoints lie in different layers in every coordinate, so they determine the product line in that block as well. Each triangle has distinct labels in a single block and lies on a single transverse line in each coordinate. Consequently, two triangles sharing a root edge lie in the same lifted copy. Their pages have distinct labels forming a pair in $\mathcal D(J_0)$. Any common neighbour of the pages must have one of the two root labels by (8) and (1). Its edges to the pages use that same block, and in each coordinate it must lie on the same line by the collinearity property of $Q$. Hence it is one of the two original root vertices. We have shown

$$
 F\not\subseteq J,\qquad E(J)\text{ projects into }E(J_0),\qquad
 \mathcal D(J)\text{ projects into }\mathcal D(J_0).
 \tag{14}
$$

Every pair in $\mathcal D(J)$ comes from a lifted copy. For any vertex and any other label, the number of vertices in that fibre related to the given vertex by $E(J)$ or by $\mathcal D(J)$ is at most $b^2$ for each relation. Indeed, the block is unique, and in each coordinate there are at most $q^2$ transverse lines through a point, each meeting the other layer once. The sum of the two maximum degrees is thus at most $2D_0 b^2$ whenever Lemma 3.2 holds.

### 4.3. Coordinates relative to a label

Fix a label $z$. For $x\in N_{J_0}(z)$ let $C$ be the unique block containing $z,x$. Assign a vertex $(x,v)\in U_z$ the following cell in coordinate $i$,

$$
 G_i(x,v)=\big(v_i+\tau_{Cix}-\tau_{Ciz},\,\ell_{Cix}-\ell_{Ciz}\big)\in\mathbb F_q^4.
$$

In these coordinates the fibre of $z$ is in layer zero with its original coordinates unchanged. All cells used by $U_z$ are outside layer zero. Translate activation records in the same way. For a given tuple of cells each label contributes at most one vertex.

**Lemma 4.2.** With high probability the following hold simultaneously for all labels $z$ and all the indicated choices.

1. Prescribe a cell in each coordinate and $`j_i\in\{0,1,2\}`$ distinct transverse lines through the prescribed cell in coordinate $i$. The number of vertices of $U_z$ in this tuple of cells whose corresponding blocks activate every prescribed line is at most

$$
 C(d/b)\pi^{\sum_i j_i}.
 \tag{15}
$$

2. For any product line in the relative coordinates, the number of blocks containing $z$ in which it is active is at most

$$
 C\pi^{k_0}d/d_*.
 \tag{16}
$$

*Proof.* Fix the label construction satisfying Lemma 3.2. Each block containing $z$ has at most $`2d_*`$ neighbour labels of $z$. For each such label, the probability of a prescribed tuple of nonzero layer differences is $(q-1)^{-k_0}=O(1/b)$. The first three coordinates then determine the vertex. The extra activation requirements multiply the probability by $\pi^{\sum_i j_i}$, giving the asserted expectation bound for (15). In each block a given relative product line is active with probability $\pi^{k_0}$. In both cases the count is a sum of independent block contributions bounded by $q$. Taking the constants in (15) and (16) sufficiently large, the required deviation in either case exceeds $d q^{-25}$. There are at most $2d$ summands, so Hoeffding's inequality gives an upper tail of at most $\exp(-c d q^{-52})$. The number of choices is $q^{O(1)}$, allowing a union bound. $\square$

## 5. Supplementary edges and blocking

### 5.1. The supplementary graph

From here on, $E$ and $D$ within one construction refer to $E(J)$ and $\mathcal D(J)$ before adding supplementary edges. A pair of vertices is a *candidate* if both of the following hold.

- Their labels are distinct and nonadjacent in $P$, and both vertices lie in $U_z$ for some $z$.
- There is no $EE$ or $ED$ path between them.

Write $V$ for the graph of candidate pairs. By (6),

$$
 \Delta(V)\le D_0^2 M=Nq^{-21.8}.
 \tag{17}
$$

Select each candidate independently with probability $p=q^6/t$ and then condition on avoiding two kinds of bad events.

1. Two specified supplementary edges sharing an endpoint are selected and their other endpoints form an $E$ or $D$ pair.
2. Three specified supplementary edges forming a triangle are selected.

If the label graph fails Lemma 3.2, mark the construction as failed and take the supplementary graph to be empty. Otherwise fix a candidate $x,y$. If $w$ is an $E$ or $D$ neighbour of $x$ and $w,y$ is a candidate, then $\bar w\in P(\bar x)$ and $P(\bar w)\cap P(\bar y)\ne\varnothing$. By (9) and the per-fibre bound after (14), there are at most $2b^2d q^{-17}$ choices of $w$. Include the reverse orientation and the possible third vertex of a wholly supplementary triangle. Given the selection of a supplementary edge, the sum of conditional probabilities of bad events involving it is at most

$$
 4b^2d q^{-17}p+N q^{-21.8}p^2\le q^{-9}.
 \tag{18}
$$

Thus Lemma 3.1 applies. Denote the conditioned supplementary graph by $B$. By (17), the increasing-event bound in Lemma 3.1 and a binomial upper tail, with high probability

$$
 \Delta(B)\le t q^{-15},
 \tag{19}
$$

since $Nq^{-21.8}p\le t q^{-15.8+2\eta}$.

Every triangle of $J\cup B$ belongs to $J$. A triangle with one supplementary edge is excluded by the candidate condition, and triangles with two or three by the conditioning. Thus $\mathcal D(J\cup B)=\mathcal D(J)$. If two pages gained a common neighbour via one supplementary edge and one original edge, the supplementary edge would have its endpoints joined by an $ED$ path. The first bad event prevents a gain via two supplementary edges. Hence $J\cup B$ is $F$-free.

### 5.2. The blocking relation

Call $J\cup B$ together with its labels, blocks and all auxiliary data one construction. Define a symmetric relation $\mathcal O$ on pairs of distinct vertices by including a pair in any of the following cases.

1. The labels are equal or adjacent in $P$.
2. For some label $z$, one endpoint belongs to $U_z$ and the other to $F_z$.
3. A two-step path between the endpoints consists of one supplementary edge and one $E$ or $D$ pair.
4. A two-step path consists of two supplementary edges.

Call a pair in $\mathcal O$ blocked. In particular, distinct endpoints of a path formed by two edges of $J\cup B$, or by one such edge and a pair in $\mathcal D(J)$, are blocked. By (6) and (19), with high probability

$$
 \Delta(\mathcal O)\le M(1+D_0+D_0^2)+4D_0 b^2\Delta(B)+\Delta(B)^2
 \le N q^{-13}.
 \tag{20}
$$

**Lemma 5.1.** Decreasing the constant $\epsilon$ of Lemma 3.3 if necessary, with high probability the following holds for all $X,Y,\mathcal Z$ satisfying (10) with $|X|,|Y|\ge h$. Fewer than $|X||Y|/20$ pairs of $X\times Y$ are blocked by type 3 or 4 via an intermediate vertex whose label lies in $\mathcal Z$.

*Proof.* Fix the label graph satisfying Lemma 3.2 and fix its lift. For any two vertices with distinct, shadow-nonadjacent labels, the sum of the probabilities of the specified paths before conditioning on the supplementary edges is at most $q^{-9}$. This is the count in (18), which did not require the endpoints themselves to be candidates.

Consider $k$ vertices with distinct, pairwise shadow-nonadjacent labels. Suppose at least $k^2/1000$ pairs have such paths with distinct intermediate vertices, all different from the $k$ endpoints. The supplementary edge variables on different paths are then disjoint. Fix the endpoints and pairs, and sum over the possible witnessing paths before conditioning. The sum is bounded by the product of the individual bounds from (18). As existence of this configuration is increasing in the supplementary edges, its probability after conditioning is at most

$$
 N^k 2^{k^2}q^{-9k^2/1000}=o(1)
$$

for $k=10^6$.

If the conclusion fails, fix one witnessing path per connected cross-pair and draw $k/2$ vertices with replacement from each set as in Lemma 3.3. By the last assertion of that lemma and (19), with probability $1-o(1)$ the sampled labels are distinct and pairwise shadow-nonadjacent and no two sample vertices form a supplementary edge. Indeed $\Delta(B)/h=o(1)$. No middle vertex can then be a sample vertex. Given the two endpoints of a first path, a second path reusing its middle vertex $w$ must have a new sampled endpoint in $F_{\bar w}\cup N_B(w)$. By (10) and (19) the fraction of this set in either sampling population is at most $\epsilon+o(1)$. A union bound over $O(k^4)$ possible repetitions, taking $\epsilon$ sufficiently small, still leaves a fixed positive probability of obtaining at least $k^2/1000$ paths of the excluded form. This proves the lemma. $\square$

### 5.3. Two consequences of blocking

**Proposition 5.2.** On the preceding high-probability events, suppose $|T|\ge ct$ for a fixed $c>0$ and all but $o(t^2)$ pairs in $T$ are blocked by $\mathcal O$. Then some label $z$ satisfies $|U_z\cap T|\ge c't$ for a fixed $c'>0$.

*Proof.* Under (10), blocking through labels in $\mathcal Z$ together with type 1 blocking accounts for at most a fraction $1/10+o(1)$ of the pairs by Lemmas 3.3 and 5.1. First take $X=Y=T$ and all labels. Some $z$ must satisfy $|T\cap F_z|>\epsilon |T|$. Write $T'=T\cap F_z$. Almost all pairs in $T'$ are still blocked. Now set $X=Y=T'$ and take all labels other than $z$. Condition (10) holds by the observation after Lemma 3.3. Neither type 3 nor type 4 can use a middle vertex of label $z$, since supplementary edges cannot join shadow-adjacent labels. Hence a fraction at least $9/10-o(1)$ of the pairs are blocked via $z$ by type 2. Each has an endpoint in $U_z$, which implies $|U_z\cap T'|\ge |T'|/3$. $\square$

**Proposition 5.3.** Suppose $X,Y\subseteq U_z$ each have at least $h$ vertices and there is no $EE$ path between the sets through a vertex of $`[z]`$. Then at least $4/5$ of the cross-pairs are candidates.

*Proof.* By Lemma 3.3 and the observation following it, a fraction at most $1/20+o(1)$ have equal labels, shadow-adjacent labels or a two-step shadow path through another label. A path via $`[z]`$ cannot use $D$, since the endpoint labels are adjacent to $z$ in $J_0$ and (8), (14) project $D$ to nonedges of $J_0$. The remaining pairs are therefore candidates. This conclusion uses only the labels and the original lift, before any supplementary edges are exposed. $\square$

## 6. Superimposing two constructions

### 6.1. Retention and exclusion of the forbidden graph

Generate two independent constructions. Independently place the vertices of each on a common $N$-element set $\Omega$ by a uniform random bijection. Each blocking relation is computed **before** any deletions. Apply the following rules to each construction.

- Discard a whole lifted copy if any two of its distinct vertices are blocked by the other construction. Otherwise retain the copy.
- Discard a supplementary edge if its endpoints are blocked by the other construction. Otherwise retain the edge.

Write $G$ for the union of the retained edges. Each edge survives from at most one construction. Indeed an original edge is covered by type 1 blocking in its own construction, and the endpoints of a supplementary edge lie together in some $U_z$, so they are covered by type 2. In a mixed triangle the two edges from one construction would block the third edge from the other. Hence every triangle comes from a single construction and from its original graph. Two triangles sharing a root edge must belong to a single retained lifted copy.

If two pages of such a root edge have an additional common neighbour, consider the two edges to that neighbour. If both come from the original construction, this violates its $F$-freeness. If both come from the other construction, the page pair is blocked and the entire lifted copy would have been discarded. If one comes from each, the edge of the other construction is blocked by a two-step path consisting of an edge of the original construction and its $D$ pair of pages. This proves

$$
 F\not\subseteq G.
 \tag{21}
$$

### 6.2. Relative positions

Use unprimed notation for the current construction and primes for the other. Whenever the other construction is fixed in a probability estimate, we fix its data and placement before deletions. We never condition on its retention outcomes. At the end we intersect the high-probability events for both orders of the two constructions.

**Lemma 6.1.** With high probability all the following hold.

1. Every $t$-set has at least $t/3$ distinct labels in one of the two constructions.
2. For each label $x$ and vertex $v$, the fraction of $`[x]`$ blocked with $v$ by $\mathcal O'$ is at most $q^{-9}$.
3. For any labels $z,w$ of the two constructions, $|F_z\cap F'_w|\le h/q$.
4. For each label $z$ and each fixed product line in its relative coordinates, among the blocks containing $z$ in which the line is active, at most $`q^{-1}\pi^{k_0}d/d_*`$ of the corresponding lifted copies are discarded.

*Proof.* For the first assertion let $u=\lceil t/3\rceil$. Failure implies that the unions of some $u$ fibres in each construction intersect in at least $t$ vertices. Given the placement of the first construction, the probability is at most

$$
 \binom nu^2\binom{uM}{t}(uM/N)^t .
$$

The natural logarithm of this expression divided by $t$ is at most $-(1/3+o(1))\log(n/t)+\log M+O(1)$, which tends to minus infinity because $(264+\eta)/3>72$.

For the second assertion fix the other construction and placement satisfying (20). The current placement is uniform and independent. A hypergeometric upper tail bounds the failure probability for a given $x,v$ by $\exp(-cMq^{-9})$, sufficient for a union bound. This assertion uses the placement of the current fibres alone, independently of the current label graph.

For the third assertion fix the two constructions before placement, on the events of Lemma 3.2. Under their random relative placement the expected intersection size is at most $(D_0M)^2/N\le M q^{-21.8}=o(h/q)$. Another hypergeometric upper tail and union bound suffice. In particular, whenever $X,Y\subseteq F_z$ both have size at least $h$, the other construction satisfies (10) for all labels. Its relation $\mathcal O'$ therefore blocks at most a fraction $1/10+o(1)$ of their cross-pairs by Lemmas 3.3 and 5.1.

For the fourth assertion fix the two constructions before placement, satisfying (16) and (20). Fix a label $z$ and a relative product line. The relevant lifted copies share the same vertex of $`[z]`$, since coordinates there are unchanged. All their other vertices are distinct because blocks intersect in at most one label. Expose the image in the other construction of the common vertex, then successively expose the remaining vertices of each copy. At most $`1+2qd/d_*=o(N)`$ vertices are involved. Given all past exposures, the probability of a blocked pair in the next copy is at most $2q^2q^{-13}\le q^{-10}$, by revealing one vertex at a time and summing over pairs. There are at most $`C\pi^{k_0}d/d_*`$ trials by (16). The probability of exceeding the asserted discard bound is at most $`\exp(-c q^{-1}\pi^{k_0}d/d_*)`$. Independence is unnecessary here. For any specified set of trials multiply the successive conditional bounds, then sum over sets of the required size. The bound still tends to zero after summing over all $z$ and product lines. $\square$

### 6.3. Sets with distinct labels

**Lemma 6.2.** With high probability, in either construction, every $T\subseteq\Omega$ of at most $t$ vertices with distinct labels and no retained original edge of this construction satisfies

$$
 \#\{\{x,y\}\subseteq T:\{x,y\}\notin\mathcal O'\}<t^2q^{-\gamma/2}.
 \tag{22}
$$

*Proof.* Fix the other construction and its placement, then the current placement, requiring assertion 2 of Lemma 6.1. The current label construction and the choices in Section 4 retain their distributions. Fix a set $T$ with distinct labels. Call its pairs unblocked by the other construction target pairs, and suppose their number is $u\ge t^2q^{-\gamma/2}$.

Among the injections of Section 3, consider those containing exactly two labels from $T$, corresponding to a target pair and forming a cross-edge of the seed. Each injection counts toward just one pair. Before conditioning, the expected number of selected injections giving a fixed target pair as a cross-edge, without the restriction on the other labels, is exactly $d/(n-1)$, since each block has $`qd_*/2`$ cross-edges. Requiring the other $q-2$ labels to avoid the remaining labels of $T$ loses a fraction at most $qt/(n-2)=o(1)$. Thus the unconditional expected count is at least $ud/(2n)$. By Lemma 3.1, except with probability $\exp(-cud/n)$ at least $ud/(4n)$ such blocks occur under the label distribution.

Given the selected blocks, examine only the designated target pair in each of these blocks. In each coordinate its layers are distinct and the first three coordinates are independently uniform. Given the layers, the probability that the points share a transverse line is $q(q-1)/q^3$, since exactly $q(q-1)$ points of the other layer are accessible from a given point. Including activation and multiplying over coordinates gives probability at least $c_0\pi^{k_0}/b$ for some fixed $c_0>0$.

Given the positions of the target pair, layer assignments and the relevant activations, the vertices selected by this product line in the other fibres of the block are independently uniform in those fibres by the independent translations. The target pair is unblocked. By assertion 2 of Lemma 6.1, the probability that the other construction blocks some other pair in this copy is at most $q^2 q^{-9}=o(1)$.

The trials in distinct blocks are independent, since even blocks sharing a label use separate translations, layer assignments and activations. No supplementary randomness of the current construction is used. Thus the probability that $T$ has no retained original edge is at most

$$
 \exp(-cud/n)+\exp(-c'ud\pi^{k_0}/(nb)).
$$

The magnitude of the second exponent is at least a constant times

$$
 t^2 q^{-\gamma/2}\frac{db^2\pi^{k_0}}{N}
 =\Theta(t q^{\gamma/2-2\eta}).
$$

Since $\gamma/2-2\eta=3\cdot 10^{-5}>0$, both bounds permit a union bound over at most $N^{t+1}$ sets. $\square$

### 6.4. Sets over a common label neighbourhood

**Lemma 6.3.** With high probability the following holds for either construction, every label $z$ and all disjoint $X,Y\subseteq U_z$ each of size at least $h$. If there is no retained supplementary edge of this construction between $X$ and $Y$, then some $x\in X,y\in Y$ are joined through a vertex of $`[z]`$ by two original edges of this construction before deletions.

*Proof.* Fix the other construction and its placement, the current placement and the current original lift, leaving the current supplementary edges unexposed. If there is no $EE$ path through $`[z]`$, Proposition 5.3 and the cross-pair bound from assertion 3 of Lemma 6.1 give at least $|X||Y|/2$ candidates unblocked by $\mathcal O'$. The events used for this bound do not involve the current supplementary choices.

It suffices to consider sets of size exactly $h$, by passing to subsets. By Lemma 3.1 and (18), the probability that no supplementary edge is chosen from at least $h^2/2$ such candidates is at most $\exp(-cph^2)$. Since $ph=\Theta(q)$, we may sum over at most $nN^{2h}$ choices. Do this for each order of the constructions and take a union bound. $\square$

## 7. Excluding a large independent set

Fix a realization in which the preceding high-probability events all hold. Suppose $G$ has an independent set $T$ of size $t$. By assertion 1 of Lemma 6.1, in one construction we can choose at least $t/3$ vertices of $T$ with distinct labels. By Lemma 6.2 all but $o(t^2)$ pairs of this subset are blocked by the other construction. Proposition 5.2 then gives a label $z$ of the other construction with

$$
 T_0=T\cap U_z,\qquad |T_0|\ge ct
 \tag{23}
$$

for some fixed $c>0$. We use the notation of this latter construction for the rest of the argument.

### 7.1. Restrictions in each coordinate

Use the cells relative to $z$ defined in Section 4.3. In each coordinate call a cell large if at least $h$ vertices of $T_0$ project to it in that coordinate. All large cells are determined from the original $T_0$. Call two distinct large cells adjacent if their difference is a zero of $Q$.

No two large cells in the same layer are adjacent. Indeed, a point in layer zero collinear with both would have to lie on their joining line, which is contained in their common nonzero layer. On the other hand, each cell contains at least $h$ vertices and the two sets have no retained supplementary edge between them, so Lemma 6.3 supplies just such a point via a path through $`[z]`$. Since each layer partitions into $q^2$ lines, there are at most $q^2$ large cells per layer and at most $q^3$ in total.

If two large cells $v,w$ are adjacent, their line $\ell$ is transverse. The only possible point in layer zero collinear with both is the intersection of $\ell$ with layer zero. Consequently, fewer than $h$ vertices of $T_0$ in $v$ can have a corresponding block relative to $z$ in which $\ell$ is inactive in this coordinate. Otherwise apply Lemma 6.3 to $h$ vertices without that activation and the vertices in $w$. The resulting two-step path must use $\ell$ in this coordinate, a contradiction. This uses uniqueness of the block containing $z$ and each neighbour label.

In each coordinate, if a large cell lies on at least two lines each containing another large cell, prescribe two such lines for it. Temporarily set these cells aside. In the adjacency graph of the remaining large cells every nontrivial connected component lies on a single line, since each cell is incident with at most one line to other remaining cells. Prescribe this line for each of its cells. Prescribe no line for isolated cells. Distinct remaining components have no adjacent pair between them.

Now remove from $T_0$ every vertex lying in a small cell in any coordinate or failing to activate every line prescribed for its cell in the corresponding block. There are at most $q^4$ cells per coordinate and at most two prescriptions per large cell. By the preceding exception bound, the total loss is at most

$$
 k_0(q^4+2q^3)h=o(t).
$$

All cell classifications and prescriptions remain fixed after these removals.

### 7.2. Counting products of cells

Call each nontrivial component left after setting aside the cells with two prescriptions a *segment*. It is short if it has fewer than $q^{1-\delta}$ cells and long otherwise. Give a large cell weight $\pi^j$ if it has $j$ prescribed lines. The following bounds for the total weights in one coordinate follow from (12) with $w=1$ for the isolated cells, (13) for the short segments, and the bound of $q^3$ large cells.

$$
\begin{array}{c|c|c}
 \text{cells}&\text{total weight at most}&\text{bound divided by }q^3\pi\\ \hline
 \text{two prescriptions}&q^3\pi^2&\pi\\
 \text{isolated}&C q^A&Cq^{-\sigma}/\pi\\
 \text{in short segments}&C(1+\log q)^2 q^{3-\sigma\delta}\pi&
       C(1+\log q)^2q^{-\sigma\delta}\\
 \text{in long segments}&q^3\pi&1
\end{array}
$$

Apply (15) to each full tuple of cells and sum. The sum of product weights factors as the product of the coordinate sums, with no independence assumption on the choice of $T_0$. Summing over which coordinate fails to lie in a long segment bounds the total number of remaining vertices with at least one such coordinate by

$$
 C\frac{d}{b}(q^3\pi)^{k_0}
 \big(\pi+q^{-\sigma}/\pi+(1+\log q)^2q^{-\sigma\delta}\big)=o(t).
$$

Indeed $d(q^3\pi)^{k_0}/b=db^2\pi^{k_0}=\Theta(tq^\gamma)$, while $\gamma<a$, $\gamma<\sigma-a$ and $\gamma<\sigma\delta$.

### 7.3. Long segments and the seed neighbourhoods

Every vertex still to be counted lies in a long segment in each coordinate and its block activates the corresponding lines. By (13) there are at most

$$
 \big(C(1+\log q)\big)^{k_0}q^{k_0(2+\lambda\delta)}
$$

product lines involved. Fix one. By (16) at most $`C\pi^{k_0}d/d_*`$ blocks containing $z$ activate it. Each gives a lifted copy. In a retained copy the vertices being counted are neighbours of the vertex over $z$ in this copy, and they form an independent set there since $T$ is independent. Thus there are at most $`Cd_*q^{-1/72}`$ of them by (2). For a discarded copy use $`2d_*`$ instead and bound the number of such copies by assertion 4 of Lemma 6.1. Since a product line selects just one vertex per label in a block, the total contribution for the fixed product line is at most

$$
 C\pi^{k_0}d q^{-1/72}+2q^{-1}\pi^{k_0}d.
$$

Summing over the product lines and dividing by $t$ gives at most

$$
 C(1+\log q)^{k_0}q^{\gamma-1/72+k_0\lambda\delta}=o(1),
$$

because $k_0\lambda\delta<0.0071$ and $\gamma=0.0001$. Together with the two previous losses this contradicts (23). Therefore $\alpha(G)<t$.

### 7.4. The Ramsey bound

Colour the edges of $G$ red and all other pairs blue. By (21) and the independence bound,

$$
 R(F,K_t)>N=q^{672},\qquad t=\lceil q^{336-\eta}\rceil.
$$

Here $q=2^{24j+1}$, so successive values of $t$ have bounded ratio. For any sufficiently large integer $s$ take the largest term $t\le s$ in this sequence. Then $t\ge cs$ for a fixed $c>0$. By monotonicity and the definition of $t$,

$$
 R(F,K_s)\ge R(F,K_t)>q^{672}\ge c' s^{672/(336-\eta)}.
$$

Since $672/(336-\eta)-2=2\eta/(336-\eta)>10^{-8}$, this proves the theorem. In particular, $e(K_s)=s(s-1)/2$ gives

$$
 \lim_{s\to\infty}\frac{R(H_5,K_s)}{e(K_s)}=\infty.
 \qquad\square
$$

## References

1. P. Erdős, R. J. Faudree, C. C. Rousseau and R. H. Schelp, [Ramsey size linear graphs](https://doi.org/10.1017/S096354830000078X), *Combinatorics, Probability and Computing* **2** (1993), 389–399, Question 2.
2. D. Bradač, L. Gishboliner and B. Sudakov, [On Ramsey size-linear graphs and related questions](https://arxiv.org/abs/2202.10388), Theorem 3.
3. T. F. Bloom (ed.), [Erdős Problem 567](https://www.erdosproblems.com/567), [problem history](https://www.erdosproblems.com/history/567).
