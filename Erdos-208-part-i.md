# Subpower gaps between consecutive squarefree integers

[Peilin Liu](https://github.com/peilinliu66-dev) · Version 1, 13 December 2026

**Theorem ([Erdős 208](https://www.erdosproblems.com/208), [part (i)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/208.lean)).** If $1=s_1<s_2<\cdots$ are the squarefree positive integers, then for every $\varepsilon>0$,

$$
s_{n+1}-s_n\ll_\varepsilon s_n^\varepsilon.
$$

The implication from $abc$ is due to [A. Granville, *ABC Allows Us to Count Squarefrees*, IMRN (1998), 991–1009](https://dms.umontreal.ca/~andrew/PDF/polysq3.pdf). Here is a direct finite-difference proof using [OpenAI, *The abc conjecture*, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L119-L137).

**Proof.** Fix an integer $L\ge3$ and write

$$
c_j=(-1)^{j-1}\binom{L-1}{j-1},\qquad
A(T)=\prod_{c_j>0}(T+j)^{c_j},\qquad
B(T)=\prod_{c_j<0}(T+j)^{-c_j}
\quad (1\le j\le L).
$$

Both polynomials are monic of degree $d=2^{L-2}$. The finite-difference identity $\sum_j c_j j^r=0$ for $0\le r\le L-2$ gives $\log(A(T)/B(T))=O_L(T^{1-L})$ by expansion at positive infinity. Thus $A-B$ is a nonzero polynomial of degree at most $d-L+1$.

For large positive integers $m$, set $g=\gcd(A(m),B(m))$. This is bounded in terms of $L$, since the two polynomials are coprime over $\mathbb Q$ and a fixed nonzero integer is an integral polynomial combination of them. Apply Theorem A with exponent $1+1/(2d)$ to the smaller of $A(m)/g,B(m)/g$ plus $|A(m)-B(m)|/g$ equalling the larger. The three integers are positive and coprime. Writing $\Pi=\prod_{j=1}^L(m+j)$ and denoting the product of distinct prime divisors by $\operatorname{rad}$, we get

$$
m^{d-1/2}\le m^{d/(1+1/(2d))}
\ll_L\operatorname{rad}(\Pi)\,|A(m)-B(m)|
\ll_L\operatorname{rad}(\Pi)m^{d-L+1}.
$$

In particular $\Pi/\operatorname{rad}(\Pi)\ll_L m^{3/2}$.

Now take $0<\varepsilon<1$, $x=s_n$ and $H=\lfloor x^\varepsilon\rfloor$. Among $x+1,\ldots,x+H$, the number of entries divisible by $p^2$ for some prime $p\le H$ is at most

$$
H\sum_{j=2}^\infty j^{-2}+\pi(H)
=(\pi^2/6-1+o(1))H.
$$

Consequently at least $H/3$ entries survive for large $x$. Fix an integer $R>3/(2\varepsilon)$ and choose $L>4R$. In any consecutive block of $L$ entries starting at $m+1$ in the interval, fewer than $R$ entries can have a square divisor $p^2$ with $p>H$. Otherwise the $R$ witnessing primes would be distinct, since $p^2>L$. Their product divides $\Pi/\operatorname{rad}(\Pi)$ and exceeds $H^R$, contradicting the bound above since $m\le 2x$ and $\varepsilon R>3/2$.

Splitting into disjoint blocks of length $L$ and a final remainder leaves at most $RH/L+L<H/3$ entries divisible by such a large prime square. At least one survivor is therefore squarefree. This proves $s_{n+1}-s_n\le H$ for all sufficiently large $n$, and larger exponents follow immediately.
