# Kernel axiom audit

Lean reported dependencies for 25 distinct declarations in 25 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MoretoZeros.Paper.eq_2_1_quotient_mono` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.eq_4_1_quad_sum` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.lem_3_1_tree_odd` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.lem_3_1_tree_two` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.lem_3_2_coprime_nc` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.lem_3_3_metabelian_cent` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.lem_3_3_metabelian_supp` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.lem_3_4_bdl_general` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.lem_3_4_bdl_metabelian` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.lem_3_5_prime_bound` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.lem_3_6_abelian_collapse` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.prop_3_7_descent` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.rem_1_4_conj_6_1_equiv` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.sec_6_D0_le_4` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.sec_6_anz_part2a` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.tab_1_normal_abelian_lower_bound` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.thm_1_1_part1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.thm_1_2a_disproof_part2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.thm_1_2a_part2_false` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.thm_1_2b_central_index_unbounded` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.thm_1_2b_disproof_central_index` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.thm_1_3a_normal_abelian_index` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.thm_1_3bi_d5_benchmark` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.thm_1_3bii_derived_length` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MoretoZeros.Paper.thm_1_3bii_max_zeros` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
