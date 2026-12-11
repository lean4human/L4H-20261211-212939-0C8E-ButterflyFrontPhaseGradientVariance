# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sharp gradient variance for a single pass of the unitary butterfly

## Original statement

    Consider the literal single-pass unitary butterfly $U_B$ initialized with independent uniform angles. For distinct output modes $i,j$, use the two-body occupation readout $\hat n_i\hat n_j$ and the loss
    $$
    L(\theta,\phi;x)=\langle\psi(x)\mid U_B(\theta,\phi)^\dagger \hat n_i\hat n_j U_B(\theta,\phi)\mid\psi(x)\rangle.
    $$
    Let $\phi_{1,r}$ be the phase parameter at mode $r$ in the first trainable phase layer, and let the variance be over the full initialization. Does there exist a filling bound $\gamma>0$, a threshold $N_0$, and constants $c,C>0$ such that for every $n=2^K\ge N_0$, every admissible even $k$ with $2\le k\le\gamma n$, every data input $x$, every distinct pair $i,j$, and every $r$,
    $$
    c\,\frac{k^3}{n^5}\ \le\ \operatorname{Var}\!\left[\frac{\partial L}{\partial\phi_{1,r}}\right]\ \le\ C\,\frac{k^3}{n^5}\,?
    $$

## Source or original work

    Iordanis Kerenidis, Scalable Quantum Machine Learning: Trainability, Expressivity and Efficiency. arXiv preprint, 2026, second version. Section Eight, concluding paragraph on page Thirty-Three. Section Four, subsection C, Theorem Nineteen and Equation Thirty-Seven on page Sixteen, and the discussion preceding Claim One on page Seventeen.

## Definitions and assumptions

    There are $n=2^K$ fermionic modes numbered from zero. In each of the first $k/2$ consecutive four-mode blocks, the input is $(\lvert1100\rangle+\lvert0011\rangle)/\sqrt{2}$. The other $n-2k$ modes start in vacuum. Apply the passive fermionic lift of the normalized Walsh–Hadamard matrix, then the data phase gates $R_z(\phi_i(x))$ of the encoding to obtain $\lvert\psi(x)\rangle$. Equivalently for the variance, the data phases can be any fixed real vector, since each merely shifts one independent, uniform angle in the first trainable phase layer modulo $2\pi$.
    
    For each layer $\ell=1,\ldots,K$ of $U_B$, apply an $R_z$ phase gate at every mode, then an RBS rotation on every disjoint pair whose binary mode labels differ only in bit $\ell-1$. Use the RBS convention of the source. Initialize every trainable rotation angle and phase angle independently and uniformly on $[0,2\pi)$. The filling bound can be taken at most $1/4$ by shrinking it, so the block preparation fits.
