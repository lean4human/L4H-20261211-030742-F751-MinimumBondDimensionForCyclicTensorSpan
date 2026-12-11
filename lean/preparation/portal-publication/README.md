# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum bond dimension for uniform matrix product states to span the cyclic tensor space

## Original statement

    Let $n$ and $d$ be arbitrary positive integers. For each positive integer $m$, take all $n$-tuples $A=(A_0,\ldots,A_{n-1})$ of complex $m\times m$ matrices and define the tensor $\phi_{m,n,d}(A)\in(\mathbb C^n)^{\otimes d}$ by its coordinates in the standard tensor basis.
    
    $$
    (\phi_{m,n,d}(A))_{i}=\operatorname{tr}(A_{i_0}\cdots A_{i_{d-1}}),
    \qquad i=(i_0,\ldots,i_{d-1})\in\{0,\ldots,n-1\}^{d}.
    $$
    
    Let $\mathrm{uMPS}(m,n,d)$ be the Zariski closure of the image of $\phi_{m,n,d}$ and put $S_{m,n,d}=\operatorname{span}_{\mathbb C}\mathrm{uMPS}(m,n,d)$. Write $\operatorname{Cyc}^{d}(\mathbb C^n)$ for the subspace invariant under cyclic rotation of the $d$ tensor factors.
    
    Determine the least positive bond dimension $b(n,d)$ for which $S_{m,n,d}=\operatorname{Cyc}^{d}(\mathbb C^n)$. Characterize all positive $m,n,d$ for which this equality holds.
    
    The Lean target asks for an exact finite rank formula for the threshold. Take $E_{m,n,d}$ to be the integer matrix with one column per length-$d$ word $i$ and one row per $n$-tuple $A$ of $m\times m$ matrices whose entries independently range over $\{0,\ldots,d\}$. The entry is $\operatorname{tr}(A_{i_0}\cdots A_{i_{d-1}})$. Let $N(n,d)=\frac{1}{d}\sum_{s=0}^{d-1}n^{\gcd(d,s)}$ be the number of orbits of words under cyclic rotation. Prove that
    
    $$
    b(n,d)=1+\#\bigl\{m\in\{1,\ldots,d-1\}:
      \operatorname{rank}_{\mathbb Q} E_{m,n,d}<N(n,d)\bigr\}.
    $$
    
    Show that this value is the least positive bond dimension giving equality and that $S_{m,n,d}=\operatorname{Cyc}^{d}(\mathbb C^n)$ holds exactly when $m\ge b(n,d)$.

## Source or original work

    Claudia De Lazzari, Harshit J. Motwani, and Tim Seynnaeve, The Linear Span of Uniform Matrix Product States, SIGMA 18 (2022), 099, DOI 10.3842/SIGMA.2022.099, arXiv:2204.10363v3. Question 2.6 in Section 2.1, page 4, is the second item of Problem 1.1 on page 2. The parametrization is Definition 2.1 and equation (2.1) on page 3.

## Definitions and assumptions

    All dimensions and the length are positive integers. A linear subspace of the tensor space is Zariski closed, so the complex spans of the parametrized image and its closure coincide. The ambient space uses the physical dimension $n$, as in the definition and Observation 2.5. Question 2.6 prints $m$ in that position. The finite rank formula is an editorial formulation of the requested threshold. The row space of $E_{m,n,d}$ is taken over $\mathbb Q$.
