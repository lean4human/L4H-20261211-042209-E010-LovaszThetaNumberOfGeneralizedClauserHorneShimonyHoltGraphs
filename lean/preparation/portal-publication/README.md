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

## Source attribution

Authors: Mark Howard, Eoin Brennan, Jiri Vala

Location: Page 18, the caption of Table 5 and the Lovász theta column in the general dimension row. The graph is defined in Section 3.2, pages 15–17. The theta convention is given in Section 2.2, pages 8–9.

Howard, Brennan and Vala posed the general evaluation in Table 5. They gave the exact qubit value and numerical values in dimensions three and five. The explicit proposed value in this entry comes from an unpublished calculation prepared for the import. A citable literature solution has not been established.

Previous manuscript commit: `9ff39bed21fc567b08b15002268a9be4f923b7c8`

## 中文题面

对每个素数维数 $d$，确定 Howard、Brennan 和 Vala 所构造的正交图 $\Gamma_{\mathrm{CHSH}}(d)$ 的 Lovász theta 数。Lean 目标要求证明下列精确取值。

$$\vartheta(\Gamma_{\mathrm{CHSH}}(d))=\frac{d(d+\sqrt d)}{2}.$$

这个图参数允许优化正交表示及其手柄向量。下列等价半定规划中的矩阵 $X$ 遍历以顶点为指标的全部实矩阵。
