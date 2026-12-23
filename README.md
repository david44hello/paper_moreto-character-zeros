# Moretó's (2021) conjecture on character-table zeros: Part I proven, Part II disproven

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v4  
**Permanent record:** https://mathpreprints.org/BXHEA.GKTVI  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25569597  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.24889286  
**Hexagon:** https://hexagonmath.org/2612.00628  

## Summary

For a finite group G, let m(G) denote the maximum number of zeros in a row of its character table. Extending Landau's theorem and Burnside's zero theorem, Moretó and Sangroniz (2004) conjectured that for finite solvable groups, both the Fitting index |G : F(G)| and the derived length are bounded in terms of m(G). Moretó (2021) proved that |G : F_8(G)| (where F_8(G) is the eighth Fitting subgroup) is bounded in terms of m(G) for all finite groups, and conjectured in two parts that |G : F(G)| is always bounded in terms of m(G) and that |G| itself is bounded whenever F(G) is nonabelian.

We completely resolve Moretó's (2021) conjecture—proving the first part and disproving the second—and thereby settle the Fitting-index clause of the 2004 Moretó–Sangroniz conjecture for all finite groups. First, we prove that |G : F(G)| is bounded purely in terms of m(G) for every finite group, breaking past the classical F_8(G) large-orbit barrier via a p-ary tree 2-coloring lemma and a coprime normal-closure stabilizer theorem. Second, we disprove the second part by constructing infinite families of finite solvable Frobenius groups with nonabelian Fitting subgroup, unbounded order, and constant m(G) (as small as 6). We also show that even the central index |G : Z(F(G))| can grow without bound at constant m(G) = 62, using 2-adic ring extensions and a quadratic-form parity obstruction. Finally, we prove that bounded derived length of F(G) guarantees a normal abelian subgroup of index bounded in terms of m(G) and dl(F(G)). We also establish a doubly logarithmic derived-length lower bound ⌈log_2 log_2(m(G)+2)⌉ along m(G) = 2^d - 2 (d odd prime) via skew-power-series Frobenius groups, leaving as the main open question whether the derived length of F(G) is bounded in terms of m(G).

## Repository Contents

- `./Goel_moreto_sangroniz_zeros_v4.pdf` — Frozen `v4` manuscript PDF (20 pages).
- `./Goel_moreto_sangroniz_zeros_v4.tex` — Public LaTeX source for `v4`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v2.00`](https://github.com/david44hello/paper_moreto-character-zeros/tree/v2.00/lean), Apache License 2.0).
- Earlier releases: tags [`v1.00`](https://github.com/david44hello/paper_moreto-character-zeros/tree/v1.00), [`v2.00`](https://github.com/david44hello/paper_moreto-character-zeros/tree/v2.00), [`v2.03`](https://github.com/david44hello/paper_moreto-character-zeros/tree/v2.03), [`v3`](https://github.com/david44hello/paper_moreto-character-zeros/tree/v3).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_moreto-character-zeros/tree/v2.00/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-07-000021` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000021&version=1 registers 7 selected statements, namely Theorem 1.2(a)–(b) with both unboundedness consequences, Theorem 1.3(b)(i), the derived-length and center formulas of Theorem 1.3(b)(ii), and Lemma 3.2, on tag https://github.com/david44hello/paper_moreto-character-zeros/tree/v2.03/lean ). 19 of 25 checked statements are proved unconditionally (Theorems 1.2(a)–(b) with both unboundedness consequences, Theorem 1.3(b)(i), the derived-length and center formulas of Theorem 1.3(b)(ii), display (2.1), Lemmas 3.1, 3.2, 3.3, 3.4(1), 3.5, and 3.6, display (4.1), the Section 6 arithmetic checks, and the Table 1 normal-abelian lower bound), and 6 (Theorem 1.1, Theorem 1.3(a), the odd-prime zero count of Theorem 1.3(b)(ii), Lemma 3.4(2), Proposition 3.7, and the Remark 1.4 and Conjecture 6.1 equivalence) are proved from four explicit inputs comprising Moretó's eighth-Fitting-subgroup bound, the Shalev–Jaikin-Zapirain bounded-centralizer theorem (together with one short deduction of this paper from automorphisms with few fixed points to an element with small centralizer), the Isaacs–Passman abelian-index theorem, and the Hanaki–Okuyama odd-prime conjugacy and support input, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The four cited group-theoretic inputs (with that short centralizer deduction), computational remarks outside the 25 compared declarations, and the open problem of whether the derived length of the Fitting subgroup is bounded in terms of m(G) are not formalized as stated.

## Rights

- **Manuscript and LaTeX source (repository root):** Copyright © Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_moreto-character-zeros/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_moreto-character-zeros/blob/main/timestamps/v3/SHA256SUMS.txt) (45 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 18:43:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980968** (`2026-12-20 18:49:28 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_moreto-character-zeros/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_moreto-character-zeros/blob/main/timestamps/v4/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 14:25:04 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
