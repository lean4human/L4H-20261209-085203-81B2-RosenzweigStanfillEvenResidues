# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Rosenzweig–Stanfill Open Problem 1.6(iv) on vanishing of even-index residues

## Original statement

    For every even nonnegative integer $m$ and every real angle $0<\alpha<\pi$, show that the bracket in (1.13) of Theorem 1.5 vanishes. In the notation below, show $R_m(\alpha)=0$.
    
    $$
    R_m(\alpha)=
    \sum_{\ell=1}^{m+1}(-1)^\ell\ell!\,p_{m+1-\ell,S_2}(-m)A_\ell(\alpha)
    +\frac12\sum_{\ell=0}^{m}(-1)^\ell\ell!\,p_{m-\ell,S_2}(-m)A_\ell(\alpha).
    $$

## Source or original work

    Bart Rosenzweig and Jonathan Stanfill, On the fundamental solutions of two nonlocal parabolic equations related to logarithmic Laplacians, arXiv:2606.04225v1 (2 June 2026). Open Problem 1.6(iv), printed p. 4, Theorem 1.5 and (1.13)–(1.14). See also Definition 1.1 and (1.5) on p. 2, (1.20)–(1.21) on p. 6, Lemma 2.11 and (2.49) on p. 13, and (2.61) on p. 15.

## Definitions and assumptions

    Let $B_k$ be the Bernoulli numbers with $B_1=-1/2$, and set $s_k=-B_k/k$ for $k\ge 1$. Use the polynomial of Definition 1.1 and the partial ordinary Bell polynomial of (1.20)–(1.21). The indices $j_r$ in the Bell sum are nonnegative integers.
    
    $$
    p_{n,S_2}(t)=\sum_{k=0}^n\frac{(-1)^k}{k!}\widehat B_{n,k}(s_1,\ldots,s_{n-k+1})t^k.
    $$
    
    $$
    \widehat B_{n,k}(z_1,\ldots,z_{n-k+1})=
    \sum_{\substack{j_1+\cdots+j_{n-k+1}=k\\j_1+2j_2+\cdots+(n-k+1)j_{n-k+1}=n}}
    \frac{k!}{j_1!\cdots j_{n-k+1}!}\prod_{r=1}^{n-k+1}z_r^{j_r}.
    $$
    
    Use the following arrays from (1.13)–(1.14), with the rising factorial $(a)_k=\prod_{q=0}^{k-1}(a+q)$.
    
    $$
    A_\ell(\alpha)=\sum_{k=0}^{\lfloor\ell/2\rfloor}\frac{(1/2)_k^2}{(k!)^2}b_{\ell-2k,k}(\alpha),
    \qquad
    b_{i,k}(\alpha)=\sum_{h=0}^{\lfloor i/2\rfloor}d_{k+h,k}(\alpha)c_{i-2h}(\alpha).
    $$
    
    Set $d_{j,0}(\alpha)=\delta_{j,0}$. For $j\ge k\ge 1$, use the finite difference formula below.
    
    $$
    d_{j,k}(\alpha)=\frac{1}{(2j)!}\sum_{h=k}^{j}\binom{h-1}{k-1}\frac{(-1)^{h-k}}{4^h\sin^{2h}(\alpha)}
    \sum_{v=0}^{2h}(-1)^v\binom{2h}{v}(h-v)^{2j}.
    $$
    
    Set $c_0(\alpha)=1/(2\sin\alpha)$. For $j\ge 1$, use the recursion in (1.14) as stated in Lemma 2.11.
    
    $$
    c_j(\alpha)=
    \begin{cases}
    \displaystyle\sin(\alpha)\left(-\frac{[\mathrm{i}\cot(2\alpha)]^{(1+(-1)^j)/2}}{j!}\operatorname{Li}_{-j}(e^{2\mathrm{i}\alpha})
    -\sum_{n=1}^{j-1}c_n(\alpha)c_{j-n}(\alpha)\right), & \alpha\ne\pi/2,\\[6pt]
    \displaystyle\frac{(2^{j+1}-1)B_{j+1}}{(j+1)!}, & \alpha=\pi/2 .
    \end{cases}
    $$
    
    The negative-integer polylogarithm here is $\operatorname{Li}_{-j}(z)=(z\,d/dz)^j[z/(1-z)]$ for $z\ne1$, as in (2.49). The outside factor $2e^{\gamma_E m}/\pi$ in (1.13) is nonzero, so vanishing of (1.13) is equivalent to $R_m(\alpha)=0$.
