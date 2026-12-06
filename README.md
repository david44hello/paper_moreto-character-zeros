# Moretó's (2021) conjecture on character-table zeros: Part I proven, Part II disproven

**Author:** Dave Goel  
**Version:** 1.00 (First version: December 6, 2026; 20 pages)

## Abstract

For a finite group G, let m(G) denote the maximum number of zeros in a row of its character table. Extending Landau's theorem and Burnside's zero theorem, Moretó and Sangroniz (2004) conjectured that for finite solvable groups, both the Fitting index |G : F(G)| and the derived length are bounded in terms of m(G). Moretó (2021) proved that |G : F_8(G)| (where F_8(G) is the eighth Fitting subgroup) is bounded in terms of m(G) for all finite groups, and conjectured in two parts that |G : F(G)| is always bounded in terms of m(G) and that |G| itself is bounded whenever F(G) is nonabelian.

We completely resolve Moretó's (2021) conjecture—proving the first part and disproving the second—and thereby settle the Fitting-index clause of the 2004 Moretó–Sangroniz conjecture for all finite groups. First, we prove that |G : F(G)| is bounded purely in terms of m(G) for every finite group, breaking past the classical F_8(G) large-orbit barrier via a p-ary tree 2-coloring lemma and a coprime normal-closure stabilizer theorem. Second, we disprove the second part by constructing infinite families of finite solvable Frobenius groups with nonabelian Fitting subgroup, unbounded order, and constant m(G) (as small as 6). We also show that even the central index |G : Z(F(G))| can grow without bound at constant m(G) = 62, using 2-adic ring extensions and a quadratic-form parity obstruction. Finally, we prove that bounded derived length of F(G) guarantees a normal abelian subgroup of index bounded in terms of m(G) and dl(F(G)). We also establish a doubly logarithmic derived-length lower bound ⌈log_2 log_2(m(G) + 2)⌉ along m(G) = 2^d - 2 (d odd prime) via skew-power-series Frobenius groups, leaving as the main open question whether the derived length of F(G) is bounded in terms of m(G).

## Contents

- `Goel_moreto_sangroniz_zeros.pdf` — standalone focused paper, version 1.00 (20 pages).
- `moreto_sangroniz_zeros.tex` — self-contained LaTeX source (all TikZ/pgfplots figures inlined).

## Rights

Copyright (C) Dave Goel. All rights reserved.

(No code is included in version 1.00; the Lean 4 formalization will enter with version 2 under Apache License 2.0.)
