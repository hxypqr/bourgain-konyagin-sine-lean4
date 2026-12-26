# A discrete proof of the sine-sum bound

For $N\ge1$ let $A$ consist of $N$ distinct positive integers. Write

$$
M=\sup_{t\in\mathbb R}\left|\sum_{a\in A}\sin(2\pi at)\right|,\qquad
D=\sup_{u>0}|A\cap[u,2u]|,\qquad L=\log(2N).
$$

Put $\ell=\sqrt L\,\log(2+L)$. The proof gives the uniform bounds

$$
M\sqrt D\ge cN e^{-C\ell},\qquad
\inf_{|A|=N}M\ge c'N^{2/3}e^{-C'\ell}.
$$

All constants are absolute. The sharper loss comes from a polynomial of degree $O(\sqrt L)$ that directly damps finer scales. Part I of v3 uses $\sqrt L\,[\log(2+L)]^{3/2}$ in the exponent. [Main](Sine/Main.lean) gives the stronger estimates in `tradeoff_sharp_loss` and `minimax_sharp_loss` and recovers the two v3 statements as `theorem_I_1_2` and `theorem_I_1_1`, respectively. A nonempty band can start at its least member without losing points, so [Dyadic](Sine/Dyadic.lean) computes $D$ by a finite maximum. [Extrema](Sine/Extrema.lean) also checks that periodicity and compactness give a maximizing phase in $[0,1]$. The theorem `exists_phase` puts the existential quantifier for this phase after the choice of $A$.

The signed shifts and asymmetric weights follow v3. The main changes are a binary reverse process in place of Gaussian smoothing, two separate scales for detecting direction and stopping the tail, and a Fourier integral that extracts the linear part of a bounded product.

## 1. The edge test

For large $N$ and $N^{-2}\le p\le1/2$, select each element of $A$ independently with probability $p$. Let $P$ be the law of the sum, $E$ its support and $H=-\sum_xP(x)\log P(x)$. Combining equal sums cannot increase entropy, so $H\le Np\log(e/p)$. On $E$ we have $P(x)\ge p^N$. Define

$$
W(x,y)=\min\{\sqrt{P(x)P(y)},\sqrt p\,P(x)\}.
$$

For $a\in A$ let $Q$ be the law after removing $a$. Then $P(x)\ge(1-p)Q(x)$ and $P(x+a)\ge pQ(x)$. Both terms in the minimum dominate $\sqrt p(1-p)Q(x)$, giving forward mass at least $\sqrt p(1-p)$ per frequency. See [Bernoulli](Sine/Bernoulli.lean).

For a real kernel $K$ consider

$$
J(K)=\sum_{a\in A}\sum_{x\in E}
[W(x,x+a)K(x,x+a)-W(x,x-a)K(x,x-a)].
$$

A complex matrix on $E\times E$ has cost at most $B$ if every linear functional bounded by $t$ on products $r(x)s(y)$ with $|r|,|s|\le1$ is bounded by $Bt$ on the matrix. Costs add under sums, multiply under pointwise products and bound every entry. The product rule follows by absorbing separated factors into the two test functions. See [Kernel](Sine/Kernel.lean) and [KernelExtra](Sine/KernelExtra.lean).

The signed shift multiplier $\sum_{a\in A}(e^{2\pi\mathrm i at}-e^{-2\pi\mathrm i at})$ has modulus at most $2M$. Parseval and Cauchy–Schwarz with $\|\sqrt P\|_2=1$ give $|J(K)|\le 2M\cdot16L\cdot B$ for a kernel of cost $B$. The extra $16L$ pays for the cap $\min(1,u/v)$ with $u=\sqrt{pP(x)}$, $v=\sqrt{P(y)}$. Write $u=2^{-i}z$, $v=2^{-j}w$ with $z,w\in[1/2,1]$ and $i,j\le N(N+1)$. The cap equals one on $i<j$, $\min(z,w)/w$ on equality, and $2^{-r}z/w$ on $i=j+r$ for $r>0$. Equality of labels costs one since $\mathbb E[\varepsilon_i\varepsilon_j]=\mathbf1_{i=j}$ for independent fair signs. For strict comparison, sum over the most significant unequal bit, testing equality of the higher bits and a separated pair of bit values. This costs one per bit. The minimum is an integral of products of threshold indicators, and the last coefficients sum geometrically. See [Operator](Sine/Operator.lean), [KernelOrder](Sine/KernelOrder.lean), [KernelCap](Sine/KernelCap.lean) and [BalanceEdge](Sine/BalanceEdge.lean).

## 2. Two estimates from one bit

The next estimates hold for any finitely supported law. Put $M_j(w)=\sum_{0\le z<2^j}P(w-z)$ and let $A_j f(x)$ average $f(x+z)$ over the same integers. With $b=2^j$,

$$
M_{j+1}(w)=M_j(w)+M_j(w-b),\qquad
s_j(w)=\frac{M_j(w-b)-M_j(w)}{M_{j+1}(w)}.
$$

The score $s_j$ is the posterior mean of the sign of the new high bit, set to zero at zero mass. At observable index $i$ let $h_i=2^i$ and average $s_{i+1}(x+z)$ over $h_i\le z<3h_i$ to get $u_i(x)$. Thus $|u_i|\le1$ and moving the window gives $|u_i(x+a)-u_i(x)|\le |a|/h_i$. See [NoiseDef](Sine/NoiseDef.lean) and [NoiseBasic](Sine/NoiseBasic.lean).

**Fidelity.** Let $r_j(x)$ average the squared difference between $s_j(x+z)$ and the true sign, negative on $[0,b)$ and positive on $[b,2b)$. For $P(x)>0$ let $q$ be the mass of the true half divided by the total window mass. The squared error $4(1-q)^2$ is at most $-4\log q$. Averaging gives

$$
r_j(x)\le4\big[A_{j+1}(\log M_{j+1})(x)-A_j(\log M_j)(x)\big].
$$

The terms telescope from $\log P(x)$ to at most zero. For $|a|\le h_i$ both central windows fit inside $[0,4h_i)$ and the translated ideal sign has average $a/h_i$. Each window mean has squared error at most $2r_{i+1}(x)$ by Cauchy–Schwarz. Thus with $e_i(x)^2=8r_{i+1}(x)$,

$$
|u_i(x+a)-u_i(x)-a/h_i|\le e_i(x),\qquad
\sum_x P(x)\sum_{i\in I}e_i(x)^2\le32H.
$$

See [NoiseResponse](Sine/NoiseResponse.lean) and [NoiseFidelity](Sine/NoiseFidelity.lean).

**Exponential moment.** Fix any integer shift $a$. Put $F_j(w)=\sqrt{M_j(w)M_j(w+a)}$ and $Z_j(w)=(s_j(w+a)-s_j(w))^2/8$. The binary Hellinger estimate is

$$
[F_j(w)+F_j(w-b)]e^{Z_j(w)}\le F_{j+1}(w).
$$

Indeed for square-root probability vectors $(x,r),(y,s)$ the squares of $xy+rs$, $x^2-y^2$ and $xr-ys$ sum to one. Hence the affinity $xy+rs$ is at most $\exp(-(x^2-y^2)^2/2)$. Zero masses give the inequality directly.

Write $T_j=\sum_{l<j}A_{l+1}Z_l$. Inductively, for every terminal function $f$,

$$
\sum_x F_0(x)e^{T_j(x)+A_j f(x)}
\le 2^{-j}\sum_w F_j(w)e^{f(w)}.
$$

To advance one step use the preceding bound with terminal function
$[g(w)+g(w+b)]/2$, $g=Z_j+f$. Convexity of the exponential and a shift in the second sum give exactly the two affinities above. At $f=0$ the right side is at most one by the arithmetic–geometric mean inequality. Using the central half costs a factor two in Jensen's inequality. Consequently for every finite $I$,

$$
\sum_x\sqrt{P(x)P(x+a)}
\exp\!\left(\frac1{16}\sum_{i\in I}[u_i(x+a)-u_i(x)]^2\right)\le1.
$$

See [NoiseHellinger](Sine/NoiseHellinger.lean) and [NoiseEnergy](Sine/NoiseEnergy.lean).

## 3. Why the test reads a scale 80 levels earlier

Retain the union $I$ of $j(a)=\lceil\log_2 a\rceil$ and $j(a)+80$ over $a\in A$. Read larger indices first. For $v_i=u_i(y)-u_i(x)$ define

$$
g(t)=1-\cos t+\tfrac12(1-\cos 2t),\qquad h(t)=\sin t(1-\cos t),
\qquad S_i=\sum_{l\in I,\ l>i}g(v_l).
$$

We have $|h(t)|\le g(t)\le\min(3,2t^2)$. On the ball $\sum v_i^2\le R=128L$, every $S_i$ lies in $[0,2R]$. Define $w_0=1-s/R$, $f_0=1$, $w_{n+1}=2w_n^2-1$, $f_{n+1}=f_n(1+w_n)/2$. Choose the first $k$ with $4^k\ge10^{44}R$. Set

$$
D_k(s)=f_k(s)^2,\qquad \Phi(v)=\sum_{i\in I}h(v_i)D_k(S_i).
$$

The recurrence gives $0\le f_k\le1$, $4^k(s/R)f_k=1-w_k$ and $f_k\ge1-4^ks/R$. Hence $D_k\ge1/4$ when $4^ks\le R/2$. Also $(1+s)^2D_k(s)\le4$, improving to $10^{-82}$ for $s\ge1/128$. Since $g\le3$, each charge $g(v_i)/(1+S_i)^2$ is at most $4/(1+S_i)-4/(1+S_i+g(v_i))$. The sum telescopes to at most four. In particular $|\Phi|\le16$ on the ball. See [Screen](Sine/Screen.lean), [Decay](Sine/Decay.lean) and [Potential](Sine/Potential.lean).

On a forward edge $y=x+a$ put $r_i=a/2^i$ and $Z=\sum_{i\in I,\ r_i\le1}r_i e_i(x)^2$. Suppose $Z\le10^{-90}$. At both retained indices for $a$, $r_i\ge2^{-81}$, so fidelity gives $v_i\ge r_i/2$.

- At $i=j(a)+80$, $v_i\ge2^{-82}$ and $S_i\le2r_i^2\le2\cdot2^{-160}$ by the geometric Lipschitz bound. Since $4^k\le4\cdot10^{44}R$, damping leaves at least a quarter. The inequality $h(t)\ge t^3/16$ for $0\le t\le1$ gives a contribution at least $10^{-77}$.
- At $i=j(a)$, $v_i\ge1/4$, so $g(v_i)\ge v_i^2/8\ge1/128$. Every finer index has this much preceding energy. Its total possible negative contribution, summed over the entire finer tail, is at most $4\cdot10^{-82}$.
- At any remaining index with $r_i\le1$, a negative $v_i$ has $|v_i|\le e_i(x)$ and $|v_i|\le r_i$. Hence its loss is at most $r_i e_i(x)^2$.

For $Z>10^{-90}$ the bound $|\Phi|\le16$ suffices. In both cases $\Phi(v)\ge10^{-78}-10^{96}Z$. Oddness handles backward edges. For each $i$, dyadic bands give $\sum_{a\le2^i,\ a\in A}r_i\le2D$, so fidelity bounds $\sum_{a,x}P(x)Z$ by $128DH$. See [Coarse](Sine/Coarse.lean), [Direction](Sine/Direction.lean), [Oriented](Sine/Oriented.lean) and [Penalty](Sine/Penalty.lean).

## 4. A Fourier probe of a bounded product

The key is to approximate weighted sums of $g(v_i)$ and $h(v_i)$, for arbitrary complex weights of modulus at most one, without a factor $|I|$ in the cost. The identity

$$
z(t)=-g(t)+\mathrm i h(t)=e^{\mathrm i t}+\tfrac12e^{-2\mathrm i t}-\tfrac32
$$

makes $1+\alpha z(v_i)$ a convex combination of three separated kernels of cost one for $0\le\alpha\le1/2$. Start with $0\le c_i\le1$ and put $V_i=c_i z(v_i)$, $U=10^7R^2$, $n(t)=1-\cos(2\pi t)$. Then $F(t)=\prod_i(1+n(t)V_i/U)$ has cost at most one for each $t$.

Use the probe $\mathcal P_m F=\int_0^1 W_m(t)F(t)\,dt$ where

$$
W_m(t)=-\sum_{|l|\le m}l^2e^{-2\pi\mathrm i lt}.
$$

It sends $e^{2\pi\mathrm i lt}$ to $-l^2$ within the cutoff. Multiplying by $n(t)$ takes the value at $l$ minus the mean of its neighbours, sending the quadratic to one and then to zero. Thus $\mathcal P_m(n^r)=\mathbf1_{r=1}$ for $0\le r\le m$. This normalization uses the integer mode $l$, without a factor $(2\pi)^2$.

Apply the probe to the full product. The terms of degree at most $m$ give exactly $\sum V_i/U$. On the ball $\sum |V_i|\le4R$, so the sum of the absolute perturbations is at most $q=1/(10^6R)$. Dividing each perturbation by $q$ bounds the absolute subset expansion by $e$. The discarded terms therefore have size at most $3q^{m+1}$. Since $|W_m|\le3m^3$, the kernel $U\mathcal P_m F$ has global cost at most $3Um^3$ and error at most $2^{-m}/8$ on the ball. Taking real parts after rotation and splitting complex coefficients into four nonnegative parts gives either weighted sum at cost $B=10^{10}R^2m^3$ and error at most $2^{-m}$. See [LinearProbe](Sine/LinearProbe.lean), [LinearTail](Sine/LinearTail.lean) and [LinearForms](Sine/LinearForms.lean).

Rank the retained indices and take $2^d>|I|$. Binary comparison separates $\mathbf1_{i<j}$ at cost $d$. Inserting a preceding sum therefore multiplies the cost bound by $dB$. Under products, errors measured as fractions of the cost bounds add, by expanding $K_1K_2-F_1F_2=(K_1-F_1)K_2+F_1(K_2-F_2)$. Assign constants their absolute values and the variable the bound $dB$. Add these bounds for sums and multiply them for products. Induction in the recurrence for $D_k$ gives degree at most $Y=2^{k+1}$ and cost bound $(8dB)^Y$. Thus [Triangular](Sine/Triangular.lean), [Near](Sine/Near.lean), [Ordered](Sine/Ordered.lean) and [Approx](Sine/Approx.lean) give a real $K$ with

$$
\operatorname{cost}(K)\le B_* = B(8dB)^Y,\qquad
|K-\Phi|\le2^{-m}(1+Y)B_*\quad\text{on the ball}.
$$

## 5. Closing the estimates

Choose $m=d=\lceil1000L\rceil$. Since $|I|\le2N$, only the ranks of the scales matter. Now $Y=O(\sqrt L)$ and $B,d$ grow polynomially in $L$. The [budget estimate](Sine/ParametersBudget.lean) gives $B\le L^{11}$ and $8dB\le L^{14}$ for large $N$, hence $\log B_*=O(\ell)$. For sufficiently large $N$, [Parameters](Sine/Parameters.lean) gives $B_*\le N$, approximation error at most $10^{-84}$ and $N^2e^{-R/16}\le10^{-84}$.

Inside the ball charge the directional penalty against $W\le\sqrt p\,P(x)$. Outside it use $|K|\le N$ and $W\le\sqrt{P(x)P(y)}$ with the exponential moment. The two orientations cost at most $4N^2e^{-R/16}$ in total outside, while $N\sqrt p\ge1$. The penalty therefore carries no factor of $B_*$. With $c_0=10^{-78}$ the two orientations give

$$
J(K)\ge c_0\sum_{a,x}W(x,x+a)-\tfrac14 c_0N\sqrt p-10^{100}\sqrt p\,DH.
$$

Combining the forward mass, entropy and multiplier bounds yields

$$
N\sqrt p\,[c-CDp\log(e/p)]\le M e^{C\ell}.
$$

The estimates are assembled in [EdgeTest](Sine/EdgeTest.lean), [Assembly](Sine/Assembly.lean) and [BalanceMaster](Sine/BalanceMaster.lean). The [ordered test](Sine/TestDef.lean) is built for an arbitrary law before specializing to the subset sums.

Take $p=1/(DL^2)$. For large $N$ this is admissible as $1\le D\le N$ and $L^2\le N$. The bracket stays positive and the factor $L$ is absorbed by increasing $C$. For all $N$, averaging the sine sum at $t/(4u)$ over $0\le t\le1$ gives nonnegative contributions and at least $1/\pi$ per frequency in $[u,2u]$. Thus $D\le\pi M$. This covers the finitely many small sizes after decreasing $c$ and converts the tradeoff into a bound on $M^{3/2}$. Taking the infimum proves the minimax estimate. Since $\ell=o(\log N)$, `epsilon_bound` gives the exponent $2/3-\delta$ for every fixed $\delta>0$. See [BalanceParameter](Sine/BalanceParameter.lean), [BalanceTradeoff](Sine/BalanceTradeoff.lean) and [Balance](Sine/Balance.lean).
