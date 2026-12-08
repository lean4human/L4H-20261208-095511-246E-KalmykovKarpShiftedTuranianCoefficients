# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kalmykov–Karp Conjecture 1 on Nonnegative Shifted Turánian Coefficients for p ≤ q

## Original statement

    For parameter vectors $\mathbf a=(a_1,\ldots,a_p)$ and $\mathbf b=(b_1,\ldots,b_q)$, define the Gamma product ratio and the series of equation (10).
    
    $$
    c(t)=\frac{\prod_{i=1}^{p}\Gamma(a_i+t)}
    {\prod_{j=1}^{q}\Gamma(b_j+t)},\qquad
    f(\mu;x)=\sum_{n=0}^{\infty}c(\mu+n)\frac{x^n}{n!}.
    $$
    
    Equation (9) defines the generalized Turánian and its Taylor coefficients.
    
    $$
    \Delta_f(\alpha,\beta;x)
    =f(\mu+\alpha;x)f(\mu+\beta;x)
    -f(\mu;x)f(\mu+\alpha+\beta;x)
    =\sum_{m=0}^{\infty}\delta_m x^m.
    $$
    
    In particular, the coefficient of degree $m$ is given by the Cauchy product.
    
    $$
    \delta_m=\sum_{k=0}^{m}
    \frac{c(\mu+\alpha+k)c(\mu+\beta+m-k)
    -c(\mu+k)c(\mu+\alpha+\beta+m-k)}{k!(m-k)!}.
    $$
    
    Under the assumptions below, must $\delta_m\ge 0$ hold for every $m\in\mathbb N_0$?

## Source or original work

    S. I. Kalmykov and D. B. Karp, Log-concavity and Turán-type inequalities for the generalized hypergeometric function, arXiv:1611.06724v1, 21 November 2016. arXiv:1611.06724v1, §3, p. 6, Conjecture 1 and the preceding symmetry paragraph. The p ≤ q coefficient clause of Theorem 3 and equations (9), (10), and (13) are on p. 5. The journal publication is Analysis Mathematica 43(4) (2017), 567–580, DOI 10.1007/s10476-017-0503-z. Section 2, p. 2, assumes a nonempty shifted numerator for its study of (3). Section 3 states no explicit lower bound on p. This formulation follows the TrureTuring dossier's empty-product convention.

## Definitions and assumptions

    Let $p,q\in\mathbb N_0$ with $p\le q$, and require every entry of both vectors to be strictly positive. Empty products are $1$. Write $e_k$ for the elementary symmetric polynomial of degree $k$, with $e_0=1$. Require the consecutive inequalities of equation (13) for all integer indices $j$ in the indicated range.
    
    $$
    \frac{e_{q-j}(\mathbf b)}{e_{p-j}(\mathbf a)}
    \le \frac{e_{q-j-1}(\mathbf b)}{e_{p-j-1}(\mathbf a)}
    \qquad (0\le j<p).
    $$
    
    The chain has no inequalities when $p=0$. Let $\mu,\alpha,\beta\in\mathbb R$ satisfy $\mu\ge1$, $\alpha,\beta\ge0$, and $\alpha\le\beta+1$. The coefficients are symmetric in the two shifts, so every nonnegative shift pair can be oriented to satisfy this last inequality.
