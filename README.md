# On Flat Rectangular Numerical Semigroup Algebras

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24614510.svg)](https://doi.org/10.5281/zenodo.24614510)


**Author:** Linh V. H. Le  
**Informal Exposition (AI-Generated):** [`NOTE.md`](NOTE.md)  
**Lean 4 Problem Statement (<80 lines):** [`HuangJafari/Statement.lean`](HuangJafari/Statement.lean)  
**Lean 4 Proof:** [`HuangJafari/FlatRectangle.lean`](HuangJafari/FlatRectangle.lean) (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`)

## Overview

> **Author & AI Disclosure:** The author has no mathematics background. Both the mathematical proof search and the informal exposition (`NOTE.md`) were generated entirely by AI agents and mechanically verified against the concise formal problem specification in Lean 4 (`Statement.lean`).

This repository contains a self-contained mathematical proof (`NOTE.md`) and a machine-checked Lean 4 formalization (`HuangJafari/FlatRectangle.lean`) resolving **both parts of Questions 4.13** of I-Chiau Huang and Raheleh Jafari, *"Factorizations in numerical semigroup algebras"*, *Journal of Pure and Applied Algebra* **223**(5) (2019), 2258–2272 (`doi:10.1016/j.jpaa.2018.09.010`, `arXiv:1808.10616`):

1. **Question 2 (Affirmative, Lean 4 verified):** For every flat numerical semigroup algebra $R'/R$ ($n \ge 0$ minimal monomials, over any field $\kappa$) whose Apéry monomials form a rectangle of size $\beta_1 \times \cdots \times \beta_n$, there exists a permutation matrix $P$ such that $P(\log_{\mathbf{Y}}\mathbf{Z})P^{\mathsf{T}}$ is lower triangular with diagonal $(\beta_{\sigma(1)}, \dots, \beta_{\sigma(n)})$. Hence
   $$\det(\log_{\mathbf{Y}}\mathbf{Z}) = \prod_{i=1}^n \beta_i = [G(S') : G(S)] \ge 2^n \ge 1,$$
   so the rectangle is always non-singular (`HuangJafari.huang_jafari_flat_rectangle_nonsingular`).
2. **Question 1 (Affirmative):** Every flat rectangular numerical semigroup algebra $R'/R$ is a complete intersection (immediate from Question 2 via [HJ, Theorem 4.9], and also proved directly via a weight-graded monic tower in `NOTE.md` §6.3).

### Proof Synopsis

Flatness identifies $\operatorname{Ap}(S'/S)$ bijectively with $\mathbb{Z}/d\mathbb{Z}$ where $d = [G(S'):G(S)]$ (after scaling $S \subseteq S' \subseteq \mathbb{N}$ with $\gcd(S') = 1$). Rectangularity makes the box map $\varphi : \operatorname{Box}(\beta) \to \mathbb{Z}/d\mathbb{Z}$ a bijection, factoring $\mathbb{Z}/d\mathbb{Z} = A_1 \oplus \cdots \oplus A_n$ into cyclic subsets $A_i = \{0, g_i, \dots, (\beta_i - 1)g_i\}$ while row $i$ of $\log_{\mathbf{Y}}\mathbf{Z}$ equals $\beta_i e_i - \varphi^{-1}(\beta_i g_i)$. Applying a character-sum step (the relative cyclic case of Hajós's theorem) inductively constructs a subgroup chain $0 = H_0 \subset H_1 \subset \cdots \subset H_n = \mathbb{Z}/d\mathbb{Z}$ in which each $\beta_{\sigma(k)} g_{\sigma(k)} \in H_{k-1}$, making $\varphi^{-1}(\beta_{\sigma(k)} g_{\sigma(k)})$ supported on $\{\sigma(1), \dots, \sigma(k-1)\}$ and forcing simultaneous lower triangularity.

## Reproducing the Lean 4 Verification

Requires [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.33.1`):

```bash
lake exe cache get
lake build
lake env leanchecker
```

`lake build` compiles `HuangJafari/FlatRectangle.lean` with zero `sorry`s and executes `#print axioms HuangJafari.huang_jafari_flat_rectangle_nonsingular`, confirming dependence solely on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Methodology

The proof and Lean 4 formalization were developed using an AI-assisted mathematical search and verification workflow (Claude Opus and Gemini) directed and verified by the author.

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).
