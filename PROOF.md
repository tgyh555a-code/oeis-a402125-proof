# The first-reading density in an infinite deck with age-dependent reinsertion

This note proves the convergence conjecture in [OEIS A402125](https://oeis.org/A402125). Alper Ferudun's [notes on A402125](https://oeis.org/A402125/a402125.txt) establish the order and composition identities below and identify the only possible value of the limit. His [notes on A402446](https://oeis.org/A402446/a402446.txt), Sections 7, 10 and 14, establish convergence for twice the age and leave the original rule open.

## Statement

Begin with cards $1,2,\ldots$ in order. At step $t$ read the top card, remove it and place it below exactly $d(t-s)$ of the remaining cards, where $s$ is the last time it was read, initially zero. Here $d\ge1$ is a fixed integer. Let $C_r(t)$ be the number of cards read at least $r$ times through step $t$. Each such card contributes one step of rank $r$, so $\sum_{r\ge1} C_r(t)=t$.

**Theorem.** There is a unique positive sequence of total mass one satisfying

$$
H_r=\sum_{i=1}^r b_i,\qquad b_{r+1}=b_r H_r/d.
$$

For this sequence $\sum_{r\ge1}|C_r(t)/t-b_r|\to0$. For $d=1$ the first component $b_1$ equals the Somos threshold $\lambda$ of [A268107](https://oeis.org/A268107), approximately $0.39952466709679946$.

To see existence, start with $b_1=x$. The set of $x\ge0$ for which every $H_r\le1$ is a closed initial interval in $[0,1]$, containing $[0,1/4]$ by geometric comparison. If at the upper endpoint the sum were less than $q<1$, for some $R$ we would have $H_R+b_{R+1}/(1-q)<q$. This strict inequality persists for slightly larger $x$ and traps all subsequent partial sums below $q$, a contradiction. Strict growth in $x$ of the first term and monotonicity of the rest give uniqueness. At $d=1$ this is exactly the threshold recurrence $H_{r+1}=H_r(1+H_r-H_{r-1})$ with $H_0=0$.

## Discrete identities

Write $t_r(j)$ for reading time $r$ of label $j$, with $t_0(j)=0$. Put $g_r(j)=t_r(j)-t_{r-1}(j)$ and let $q_i(t)$ count the readings of label $i$. Since a waiting card advances by at most one place per step, $g_{r+1}(j)\ge d g_r(j)+1$. Every card returns. Otherwise its position eventually becomes constant, with a fixed finite set of cards above it. At least one of them is read infinitely often, so its increasing insertion depths must take it past the waiting card.

We recall Ferudun's counting argument, allowing any $d$. Every card crosses all smaller labels on reinsertion. For an induction assume this holds up to just before step $t$. At this point label $i$ has position

$$
p_i=i+dL_i-\sum_{h>i}q_h-(i-1)q_i-E_i
$$

where $L_i$ is its last reading time and $E_i$ counts smaller labels currently below it. Its own displacements sum to $dL_i$. Each larger card has crossed it once per reading. Each smaller card has crossed it $q_i$ times plus once more if currently below it, by alternation of crossings. If the top card $j$ is about to be read for the $r$-th time, each smaller label has already had at least $r$ readings, since it had to pass $j$ before each visit. Putting $p_j=1$ gives

$$
dL_j=\sum_{h>j}q_h+(j-1)(r-1).
$$

For $i<j$ we have $\sum_{h>i}q_h+(i-1)q_i\ge dL_j+j-2$. Using $L_i\le t-1$ yields $p_i\le d(t-L_j)+i-j+2-d\le d(t-L_j)$. This proves the induction step. Consequently every rank is read in label order.

Set $S_r=\sum_{h\le r}C_h$. At $u=t_{r+1}(j)$, precisely the first $j$ labels have more than $r$ readings. Therefore $S_r(u)=rj+\sum_{h>j}q_h(u)=d t_r(j)+r$. By monotonicity, at integer $t$ we have

$$
C_r(\lfloor(S_r(t)-r-1)/d\rfloor)\le C_{r+1}(t)
\le C_r(\lfloor(S_r(t)-r)/d\rfloor).
$$

Interpolate linearly and extend by zero at negative arguments. Both $S_r$ and $C_r$ are 1-Lipschitz. Thus $C_{r+1}(t)=C_r(S_r(t)/d)+O(r+1)$ uniformly in $t$.

## Uniform control of high ranks

For $d\ge2$, the time identity implies $t_r(j)\ge d^{r-1}j$, which suffices. For $d=1$ subtract the top-card identity from the total count at $t_r(j)$ to get

$$
g_r(j)=r+j-1+\sum_{i<j}(q_i(t_r(j))-r).
$$

Every summand is nonnegative. Hence $g_r(j)-g_r(i)\ge j-i$ for $j>i$.

Fix $m\ge1,r\ge2$, and write $i=3m$, $j=4m$, $G=g_{2r}(j)$ and $D_s=t_s(j)-t_s(i)$. We claim $G\ge m(r-1)/(4\log r)$. We may assume $G<mr$. For $1\le s\le r$ put $u=t_s(i)$ and $v=t_s(j)$. For $2m<k\le3m$ we have $q_k(v)<2r$. Otherwise each of the first $k$ labels has count at least $2r$, forcing $G\ge g_s(j)\ge k(2r-s)>mr$.

All gaps of $k$ through its first reading strictly after $v$ are thus bounded by $G$, by monotonicity in rank and label. It follows that $q_k(v)-q_k(u)\ge D_s/G-1$. Subtract the gap identities at $j$ and $i$, retaining the increments of these $m$ labels. For the endpoint $k=i$, use $q_i(u)=s$. This gives

$$
D_s-D_{s-1}\ge m+m(D_s/G-1)=mD_s/G.
$$

As $D_1\ge m$ and $D_s$ is increasing, $rG\ge D_r\ge m(1+m/G)^{r-1}$. Taking logarithms and using $m\le G<mr$ proves the claim.

For any label $j\ge4$, take $m=\lfloor j/4\rfloor\ge j/7$. Then $t_{4r}(j)\ge2r g_{2r}(4m)\gg jr^2/\log r$. For $j<4$ use $g_s(j)\ge s$. Rounding ranks down to multiples of four gives $C_h(t)\ll t(1+\log h)/h^2$. In particular, for every $d$,

$$
\lim_{R\to\infty}\sup_{t\ge1}\frac{t-S_R(t)}t=0.
$$

## Rigidity of every scaling limit

Along any sequence $N\to\infty$ take a diagonal subsequence on which $C_r(Nu)/N$ converges uniformly on $[0,1]$ for every fixed $r$. This is possible by the Lipschitz bounds. Denote the limits by $c_r$ and their partial sums by $s_r$. The preceding identities give

$$
c_{r+1}=c_r\circ(s_r/d),\qquad s_r(u)\uparrow u .
$$

Let $p_r=c_r'$ and $P_r=s_r'$ almost everywhere. Then $P_r\uparrow1$ almost everywhere, since $P_r$ increases, is bounded by 1 and integrates to $s_r(1)\to1$.

Define $L(v,w)=v\log(v/w)-v+w$, with $L(0,w)=w$ and $L(0,0)=0$. This is nonnegative, with equality precisely on the diagonal. Write $a_r=1+b_r/d$. Direct expansion yields

$$
\frac{x}{d}L(dz/x,b_r)
=L(z,b_{r+1})+L(x,H_r)-L(x+z,H_{r+1})+L(x+z,a_rx).
$$

This holds for $x>0,z\ge0$ and also at $x=z=0$ with the left side taken as zero. With $x=P_r$, $z=p_{r+1}$, the integral of the left side is $\int_0^{s_r(1)/d} L(p_r(v),b_r)\,dv$ by the chain rule and monotone substitution. On $\{P_r=0\}$ the derivative of the composition vanishes by the Lipschitz bound. Where $P_r>0$, the preimage of the exceptional null set for $c_r'$ has measure zero by the same substitution formula.

Write $I_r=\int_0^1 L(p_r,b_r)$ and $J_r=\int_0^1 L(P_r,H_r)$. The preceding integral is at most $I_r$. Sum the identity through $R$, using $I_1=J_1$, to obtain

$$
I_{R+1}+\sum_{r=1}^R\int_0^1 L(P_{r+1},a_rP_r)\le J_{R+1}\longrightarrow0.
$$

The limit follows by bounded convergence since $H_r\ge b_1>0$. Each summand must vanish. Thus $P_r/H_r$ is independent of $r$ almost everywhere and tends to 1. Integrating gives $c_r(u)=b_r u$. Every subsequential limit agrees, and the uniform high-rank bound upgrades coordinate convergence to convergence in $\ell^1$. This proves the theorem.

The [Chinese manuscript](A402125.pdf) also gives a finite-partition proof with explicit asymptotic bounds on the error.
