# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the Fourier LDOI lower bound for LOCC discrimination tight (Johnston–Russo, Example 17)?

## Original statement

    Let $n\ge 3$ be an integer and let $\lvert i,j\rangle=\lvert i\rangle\otimes\lvert j\rangle$ be the computational basis of $\mathbb{C}^n\otimes\mathbb{C}^n$, indexed by $0\le i,j<n$. Let $U$ be the normalized Fourier matrix with entries $U_{ik}=n^{-1/2}\exp(2\pi\mathrm{i}\,ik/n)$. Consider the orthonormal locally diagonal orthogonally invariant (LDOI) basis defined by
    
    $$\lvert\phi_{ii}\rangle=\sum_{k=0}^{n-1}U_{ik}\lvert k,k\rangle,\qquad \lvert\phi_{ij}\rangle=\frac{\lvert i,j\rangle+\lvert j,i\rangle}{\sqrt{2}},\qquad \lvert\phi_{ji}\rangle=\frac{\lvert i,j\rangle-\lvert j,i\rangle}{\sqrt{2}}\quad(i<j),$$
    
    where the first formula holds for each $i$. Let $\mathcal E_n$ be the ensemble of pure states $\lvert\phi_{ij}\rangle\langle\phi_{ij}\rvert$ with one state for each ordered pair $(i,j)$ and prior $1/n^2$ per state. Write $\operatorname{opt}_{\mathrm{LOCC}}(\mathcal E_n)$ for the supremum of the average probability of correctly identifying the ordered label using local operations and classical communication (LOCC). Is the lower bound of Eq. (61) tight for every integer $n\ge 3$? That is, does
    
    $$\operatorname{opt}_{\mathrm{LOCC}}(\mathcal E_n)=\frac{1}{2}-\frac{n-2}{2n^2}$$
    
    hold in every such dimension?

## Source or original work

    Nathaniel Johnston and Vincent Russo, “Distinguishability of locally diagonal orthogonally invariant quantum states,” arXiv:2604.12808v1 (14 April 2026). Example 17, pp. 18–19, Eq. (61) and the final paragraph on p. 19. The basis is specified in Definition 6, Eq. (21), p. 9. See also §4, p. 20.

## Definitions and assumptions

    The two local spaces are both $\mathbb{C}^n$. For the Lean objective, a finite-round LOCC protocol is a finite tree of complete local Kraus instruments, with the next move conditioned on each outcome and one ordered guess at each leaf. The success probability is averaged with prior $1/n^2$. The finite-round and full LOCC classes give the same supremum of this continuous measurement objective by the LOCC closure relation cited below.
