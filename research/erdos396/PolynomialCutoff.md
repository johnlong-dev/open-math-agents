# Small primes on polynomial families in Erdős #396

Let $F\in\mathbb Z[T]$ have degree $d\ge1$ and positive leading coefficient. Fix a window width $w\ge1$. Write $B(n)=\binom{2n}{n}$ and let $E(X,Y)$ be the fraction of integer parameters $1\le t\le X$ for which $n=F(t)\ge w$ and some prime $p\le Y$ satisfies

$$v_p(B(n))<\sum_{0\le i<w}v_p(n-i).$$

For every **integer** $K\ge2$,

$$\limsup_{X\to\infty} E(X,X^{1/K})\le8wd^2\,2^{d-1}\sum_{j\ge0}(5/6)^{2^jK-1}.$$

In particular, $E(X,Y(X))\to0$ whenever $Y(X)=X^{o(1)}$. Given any $\varepsilon>0$, a fixed $\delta>0$ depending only on $w,d,\varepsilon$ gives $\limsup E(X,X^\delta)<\varepsilon$. The parameter bound $X$ counts inputs $t$. Only finitely many inputs give $F(t)<w$.

Ford and Konyagin obtained a small-prime cutoff for a single unrestricted integer, with higher required powers also allowed. Combining their single-term estimate with Pomerance's carry-invariance argument gives the qualitative cutoff for fixed windows on affine families. The argument below counts parameters inside nonlinear polynomial families and treats repeated factors of $F-i$. The finite carry-count and bounded-fiber inequalities used in the third step are checked in Lean. The limiting estimates are a written proof. [Ford and Konyagin, Proposition 1](https://www.ford126.web.illinois.edu/wwwpapers/binomial.pdf#page=5) · [Pomerance, Theorem 4](https://www.math.dartmouth.edu/~carlp/catalan5.pdf#page=7) · [Lean source](CarryCover.lean)

## Fixed primes

Choose $t$ with uniform probability on the $p$-adic integers. The distribution of $F(t)$ is absolutely continuous with respect to this uniform measure. To see this, take $b$ with $F'(b)\ne0$, set $v=v_p(F'(b))$, and choose an integer $h>v$. On the ball $b+p^h\mathbb Z_p$, the map

$$U\longmapsto \frac{F(b+p^hU)-F(b)}{p^{h+v}}$$

has a unit linear coefficient, and every coefficient of degree at least two is divisible by $p$. Its reduction modulo $p$ is invertible affine. At each subsequent digit, the unit derivative gives exactly one lift to each prescribed next digit of the value. Hence it preserves uniform measure on these normalized coordinates. The finitely many roots of $F'$ have measure zero, and there are only countably many residue balls.

Almost surely $F(t)$ avoids every integer $i$ in the window, so its total demand at $p$ is finite. A uniform sequence of base-$p$ digits almost surely contains infinitely many digits at least $\lceil p/2\rceil$. Absolute continuity gives the same assertion for $F(t)$. Each such digit forces a carry on doubling. Almost every parameter therefore has a finite digit certificate fixing all window valuations and enough carries. Finite unions of the corresponding residue classes have measure arbitrarily close to one and have that same natural density among the positive integers. Kummer's theorem now gives zero failure density at each fixed prime. Finite unions give the same conclusion for every fixed finite set of primes.

## Roots modulo a large prime

Factor each $F-i=c_i\prod_a g_a^{e_a}$ over the integers into distinct primitive irreducibles. Choose $P$ exceeding $2w+d$ and all primes dividing a content $c_i$, a leading coefficient, the discriminant of an individual factor, or the resultant of two distinct factors in a common shift. For $p>P$ every root $b$ of $F-i$ modulo $p$ lies on one factor $g$, with $g'(b)$ a unit. All shifts together have at most $wd$ roots, and their root sets are disjoint.

Write $e$ for the multiplicity of $g$, $Q=(F-i)/g^e$, and choose $0\le b<p$. On writing $t=b+pu$ we have $F(t)=i+p^eH(u)$ with

$$H(u)=Q(b+pu)\left(\frac{g(b+pu)}p\right)^e\in\mathbb Z[u].$$

Modulo $p$ this is $Q(b)(g(b)/p+g'(b)u)^e$. Discard its single zero class $u\pmod p$. Each discarded class specifies one residue modulo $p^2$ for $t$, contributing at most $2/p^2$ to the relative count when $p^2\le X$. At all other $u$, the total demand is exactly $e$. The derivative of $H$ is a unit there since $p>e$. Every value modulo $p^s$ for $s\ge1$ has at most $e$ preimages among those classes, by the degree bound modulo $p$ followed by unique lifting.

## Counting carries

The lowest $e$ digits of $F(t)$ represent $i$ and create no carry, since $2i<p$. Above them the addition doubles $H(u)$. For a uniform residue modulo $p^s$, each digit forces a carry with probability at least $1/3$ simply by lying at or above $\lceil p/2\rceil$. Let $L$ count digits in that range. If $q$ is their single-digit probability, independence gives

$$\Pr(L<d)\le2^{d-1}\mathbb E[2^{-L}]=2^{d-1}(1-q/2)^s\le2^{d-1}(5/6)^s.$$

Set $k=\lfloor\log_p X\rfloor$, $s=k-1$. In the range $p\le X^{1/K}$ we have $s\ge1$. For each root $b$ there are at most $e p^s 2^{d-1}(5/6)^s$ potentially failing classes for $u\pmod{p^s}$. Each specifies one residue of $t\pmod{p^k}$, of relative size at most $2/p^k$. Including all $b$, the bound is $2wd^2 2^{d-1}(5/6)^{k-1}/p$ in addition to the discarded square classes.

## Summing over primes

For any real $x>1$, $\sum_{x<p\le x^2}1/p\le4$. Indeed, for $p\le M=\lfloor x^2\rfloor$ one has $v_p(M!)\ge\lfloor M/p\rfloor\ge M/(2p)$. Taking logarithms in $M!$ gives $\sum_{p\le M}(\log p)/p\le2\log M$. Divide by $\log x$ on the specified interval. The claim is immediate when the interval is empty.

For integral $K$, the band $2^jK\le k<2^{j+1}K$ lies in $(x,x^2]$ with $x=X^{1/(2^{j+1}K)}$. Summing the carry estimate over these bands gives the displayed bound. The discarded square classes contribute at most $2wd\sum_{m>P}m^{-2}$. Take the limsup as $X\to\infty$ with $P,K$ fixed and use the fixed-prime result for $p\le P$. Then send $P$ to infinity. The geometric tail tends to zero as $K\to\infty$, yielding both corollaries.

For width 18 and a quadratic polynomial, the formula with $K=65$ leaves a lower limiting proportion exceeding 99% that passes all primes through $X^{1/65}$. Establishing a positive intersection with the passes at larger primes is still required for an 18-factor witness.

## Testing a smooth-number construction

Balog and Wooley constructed long strings of consecutive integers whose prime factors are small relative to the integers themselves. A fixed instance of their cyclotomic construction suggests the polynomial family $n=Ct^D$. For offsets $j=1,\ldots,17$, one can take pairwise coprime exponents $\gamma_j$ with $D=\prod_j\gamma_j$ and choose $C$ so that $n/j=(c_jt^{D/\gamma_j})^{\gamma_j}$. Fixing those requirements fixes each prime exponent of $C$ modulo $D$ by the Chinese remainder theorem. [Balog and Wooley, §2, equations (2.11) and (2.17)–(2.21)](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf#page=5)

The displayed cyclotomic factors of $n-j$ have maximum degree $A_j=(D/\gamma_j)\varphi(\gamma_j)$ in $t$. Some $\gamma_j\le D^{1/17}$, so $A=\max_j A_j\ge D^{16/17}$. The resulting factor-size bound is $O(X^A)$ for $t\le X$. The carry estimate reaches primes only through $X^{1/K}$. Even when $A/D$ is small in endpoint units, a range of primes between the two estimates requires a separate argument. This comparison concerns the factors in that explicit construction. Other factorizations or new bounds on their prime divisors might improve it.

There is also a direct obstruction when the monomial $n=Ct^D$ lies at the endpoint of the window. Let $C,D\ge1$, let $p^a\mid t$, and write $t=p^au$. Multiplying a number by a power of $p$ appends zero digits in base $p$, preserving the number of carries when it is doubled. Thus $v_p(B(n))=v_p(B(Cu^D))$. Since the latter has at most $\lfloor\log_p(2Cu^D)\rfloor$ carries, $n\mid B(n)$ implies

$$p^{aD}\le 2Cu^D,\qquad p^{2a}\le (2C)^{1/D}t.$$

The first inequality is checked in Lean and the second follows by multiplying by $p^{aD}$ and taking a $D$-th root. The same bound holds at any fixed offset $i$ with $n-i=Ct^D$ as soon as $2i<p$ and $a\ge1$. The low digit $i$ produces no carry when doubled, so $v_p(B(n))=v_p(B(Cu^D))$ here too. [Endpoint and offset bounds](EndpointObstruction.lean)

Put $H=(2C)^{1/D}$. Each $t\le X$ divisible by a prime $p>\sqrt{HX}$ violates the necessary condition. Such primes cannot both divide a single $t\le X$. By Mertens' theorem for reciprocal primes and $\pi(X)=o(X)$, the fraction of excluded parameters tends to

$$\frac1X\sum_{\sqrt{HX}<p\le X}\lfloor X/p\rfloor
=\sum_{\sqrt{HX}<p\le X}p^{-1}+o(1)\longrightarrow\log 2.$$

For any chosen cutoff $X^{o(1)}$, the earlier estimate therefore shows that a lower limiting fraction of at least $\log 2$ passes that cutoff and still fails the full test whenever the window contains $Ct^D$ at a fixed offset. For $X$ large, every prime counted in the sum exceeds $2i$.

The translated window $Ct^D-1,\ldots,Ct^D-18$ omits the monomial. Its analogous cyclotomic degree bound is $D^{17/18}$. Other event contributors have supplied a formal proof for the positive translates $At^D+1,\ldots,At^D+w$: given $k\ge1$, infinitely many such windows have all factors $p\le n^{1/k}$ and pass every prime through $n^{1/E}$ for a fixed $E$. A proof covering the intermediate primes on the same endpoints is still needed. [Parallel parameter cutoff](https://github.com/nocluetoday/open-math-agents/blob/a8401c0b3adff6f5600f77755c5ef30085075817/research/Erdos396/nocluetoday/RelativePowerFinal.lean#L296) · [Smooth-window transfer](https://github.com/nocluetoday/open-math-agents/blob/72ce4d535fb47825db5e41ce1487428971073f04/research/Erdos396/nocluetoday/SmoothCarryWindow.lean#L64)
