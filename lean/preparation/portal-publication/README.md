# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lovász theta number of the generalized CHSH orthogonality graphs

## Original statement

    Determine the Lovász theta number of the orthogonality graph $\Gamma_{\mathrm{CHSH}}(d)$ constructed by Howard, Brennan and Vala for every prime dimension $d$. The Lean target asks for the exact evaluation
    
    $$\vartheta(\Gamma_{\mathrm{CHSH}}(d))=\frac{d(d+\sqrt d)}{2}.$$
    
    The parameter optimizes over orthogonal representations of the graph and their handles. In the equivalent semidefinite program below, the matrix $X$ ranges over all real matrices indexed by the vertices.

## Source or original work

    Mark Howard, Eoin Brennan and Jiri Vala, Quantum Contextuality with Stabilizer States, Entropy 15(6), 2340–2362 (2013), DOI 10.3390/e15062340. Fixed text arXiv:1501.04342v1. Page 18, the caption of Table 5 and the Lovász theta column in the general dimension row. Section 2.2 gives the theta convention and Section 3.2 constructs the graph.

## Definitions and assumptions

    Let $d$ be any prime, including $d=2$. The vertex set is $V_d=\mathbb F_d^3$. A vertex $(j,k,a)$ labels the product of the rank-one outcome projectors for the two local settings $j,k$ and outcomes $a,b$, where $b=-jk-a$ in $\mathbb F_d$. The qubit construction uses the Pauli settings $X,Y$. In odd prime dimension the settings are the Weyl measurements of Section 3.2. Two vertices are adjacent when their projectors are orthogonal, equivalently when
    
    $$
    (j,k,a)\sim (j',k',a') \quad\Longleftrightarrow\quad
    (j=j'\ \text{and }a\ne a')\ \text{or }\
    (k=k'\ \text{and }b\ne b').
    $$
    
    In this convention the Lovász theta number is given by
    
    $$
    \vartheta(\Gamma_{\mathrm{CHSH}}(d))=
    \max\left\{\sum_{u,v\in V_d} X_{uv} :
    X=X^{\mathsf T}\succeq 0,\ \sum_{u\in V_d}X_{uu}=1,\
    X_{uv}=0\ \text{if }u\sim v\right\}.
    $$
