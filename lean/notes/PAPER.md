# The paper read against Lean: sentences to correct, and the claims without a number

**Scope.** This historical note concerns an earlier manuscript snapshot (not included); its theorem numbers and line references have not been checked against Version 1. In `Main.theorem_1_…`, the note's 1.6, 1.7, 1.8, 1.9 correspond to 1.8, 1.9, 1.10, 1.11; 1.10 and Remark 1.11 correspond to 1.6 and 1.7.

The note covers tex lines 136 to 6246 of that snapshot. Lean: `lean/RationalBilliards`. Written by an AI helper; no mathematician has checked this list.

**How this was made.** I read the paper once from start to end and checked each displayed formula and each claim in running text by hand (exponents, constants, dimension counts, orders of choice, tables). I then looked up where Lean has it. Nothing was compiled for this list. The names in class (b) are entry points, found through the tex lines cited in the Lean docstrings; I read their docstrings, not their proofs. Every name was checked to exist.

**Result.** I found no error in the main line of a proof. One sentence is false as worded (item 1), one sentence of the introduction is not a valid inference as worded (item 2); neither is used in a proof. The rest is wording.

## A. Sentences to correct or make precise

**1. tex 800–801: "The tautological plane and B are Hodge-orthogonal, symplectic, flat-invariant summands of V_a." False as worded when n ≥ 1.**
The tautological plane at Z = (x, y) is span(πx, πy). As Z moves in the period chart, πx and πy run through an open set of V_a, of dimension 2n+2 > 2, so the plane is not locally constant, and neither is B = span(πx, πy)^⊥. The next sentence of the paper says that V_a is irreducible (tex 802–804), which also excludes a flat splitting; and tex 2501–2503 uses that F ⊂ B depends on x. What is true, and all that is used later, is the equivariance along the SL₂-action, which the paper states at tex 785–789.
*Lean:* the frame `bframe p` of B depends on the point p, and only equivariance under the action is used (`transport_harmonic`, `bframe_mul_balCocycle`; `Sat19St.star_flat` is the invariance of V_a under the Hodge star). A docstring (`MarkedCover/ComponentsAndSection.lean:158`) quotes the paper's sentence with "flat-invariant" and should be corrected with it.
*Proposed:* "The tautological plane and B are Hodge-orthogonal symplectic subbundles of V_a, and the cocycle A_a(g,·) carries them to the corresponding subbundles at gZ; they are not flat on M."

**2. tex 610–612 (outline): "ν dominates a multiple of μ, whence ν = μ." The conclusion does not follow from the premise.**
A U-invariant ν = ½μ + ½μ' also dominates a multiple of μ. The proof itself (tex 5052–5065) is right: it applies the domination to the normalized part of ν with labels ≠ μ and gets a contradiction.
*Lean:* the argument of the proof (`backward_moment_criterion_of_sections`, `smul_le_of_box`, `false_of_ae_label_ne`).
*Proposed:* "… shows that the part of ν whose ergodic labels differ from μ, if nonzero, would dominate a multiple of μ. This is impossible, since μ is U-ergodic; hence ν = μ."

**3. tex 225–228, 232–234, 749–756, 768–769: the letter M has two meanings, and X₀ is used as a point of M.**
(i) M is the closure of the orbit of X₀, so has area one (tex 225), but also "locally the set of pairs of rows in V" (tex 768), which is the cone. (ii) M is regarded as the source of the immersion (tex 227), while X₀ is a point of the stratum; Theorem 1.1 evaluates φ at a_t r_θ X₀. The lift is unique, by the paper's own argument: the multiple-branch set is closed, invariant and proper (tex 1008–1012), and the orbit of X₀ is dense.
*Lean:* `Sat22M.theorem_1_1_M` is stated for every point of M over X₀.
*Proposed:* after tex 228, "The orbit of X₀ is dense, so X₀ lies on a single branch (Section 2.4) and is a point of M."; after tex 769, "We use the same letter for the unit-area locus."

**4. tex 1958–1959 "both D_j and d/b_j tend to zero" and tex 3080 "When Q ≠ 0 we have b_j → 0": in probability is missing.**
The estimate log b_j = λ_k j + o_P(j) gives convergence in probability at compact hits, not at every hit. This is how it is used.
*Lean:* `Setting.log_bj`, `Setting.log_bj_flat`.
*Proposed:* "… tend to zero in probability"; "we have b_j → 0 in probability".

**5. tex 945–953, 1316–1317, 1842, 4622, 4658: two facts on the systole are used without being said.**
(i) "The same passage to the limit applies to the systole moment" needs lower semicontinuity of sys^{-3/2}, that is, sys upper semicontinuous (known; now a theorem in Lean, `Background.upperSemicontinuous_sys`). (ii) The systole moment of the affine measure μ ("the affine systole moment", tex 4622) is used for the ergodic theorem, but tex 1316 states only (4.1) for μ.
*Lean:* `Setting.initial_μ` proves both bounds for μ.
*Proposed:* at 953, "… to the systole moment, since the systole is upper semicontinuous: a saddle connection persists under small changes of the surface."; at 1316, "Both (2.3) and (4.1) hold also for μ, by (2.4) and lower semicontinuity."

**6. tex 171: "Hence c₁R² ≤ N_Q(R) ≤ c₂R² for every rational polygon" needs "for large R".** The lower bound fails for small R, where N_Q(R) = 0. The preceding sentence has the condition.
*Lean:* not stated separately; follows from `Main.theorem_1_4`.
*Proposed:* "Hence c₁R² ≤ N_Q(R) ≤ c₂R² for every rational polygon and all large R."

**7. tex 5539–5541: slits that end on another side or slit.** "No new absorbing points are inserted in open reflecting sides" can be read as the opposite of the convention the author has chosen (the end point counts as a vertex on both banks), although "boundary junctions" are named just before.
**The convention changes the constant**, so the paper has to state it. Test: the square `[0,4]²` with the slits `[1,3]×{2}` and `{2}×[2,3]`, which meet at `(2,2)`. Cylinders of circumference at most `L` in the unfolding (area 64, not rescaled), counted by a program outside Lean, in agreement with an outside review for `L = 40`:

| `L` | `(2,2)` is a vertex on both banks (the paper) | the far bank reflects there |
|---|---|---|
| 20 | 128 | 110 |
| 40 | 436 | 382 |
| 80 | 1764 | 1546 |

*Lean:* the common point is a vertex on both banks (`Table.IsPolygonalDomain`; README, "Slits that meet").
*Proposed:* "If a slit ends in the interior of another side or slit, the common point is a vertex on both banks: the side is subdivided there, and trajectories that reach it from either bank stop. No other absorbing points are inserted."

**8. Small wording.**
- tex 1706–1708 (Proposition 5.3 (ii)): λ_i is not defined for i = 0, while tex 1699 allows i = 0. Add "for 1 ≤ i ≤ 2n" to the operator norm bound.
- tex 1206 "left triangular cosets": A(g,X)^{-1}F(gX) is invariant under g ↦ pg with p triangular, so it is a function of the coset Pg, usually called a right coset. Proposed: "of the respective cosets Pg alone".
- tex 4053–4060 (order of choices): the paragraph does not place the fine widths c, c_r; tex 3979 says that they are chosen after h. Add "then the fine widths c, c_r" after h. (Lean: `StageDisc.StageRestGB24.experiment` in this order.)
- tex 4333–4345 (Lemma 10.2), optional: the proof uses "sufficiently narrow full row bins first when ℓ > 0", but the statement does not say that the side ε_h of the bins depends on τ. Harmless, since both are chosen after h. Proposed: "For every τ > 0, and for ℓ > 0 if ε_h is small enough in terms of τ, …". Lean has this dependence (`MixFcAtR`).

**9. Withdrawn (Dec 28).** An earlier version said that the paper applies the theorems of [EMM15], [EM18] on finite covers. It does not: the proof of Lemma 2.3 projects to the ambient stratum first (v18, lines 1094-1099) and heights are pulled back (v18, lines 1014-1015). The numbered zeros in axioms 3 and 5 are a choice of the Lean version. v19 says in one sentence that the results are used on the stratum itself.
*Sources on this point:* [EM18], arXiv v6, p. 3: H(α) is always replaced by a finite cover that is a manifold, for example by a level 3 structure, and the introduction suppresses this. [EMM15], arXiv v4, pp. 19 and 31: mapping classes fix each zero; the zeros are labelled. p. 2: the affine measure on an affine manifold is unique, since it is ergodic.

**10. The corrections are carried out** in `paper-v19/` on v18, the version on Hexagon. The mathematics of v18 is that of v14.

## B. A question that was withdrawn

**Lemma 11.5, tex 4693 (degenerate pencils v + bw = 0).** An earlier README said that the paper's proof covers only pencils that vanish at no parameter. That was wrong. The proof of Lemma 11.5 follows that of Proposition 6.1, which discards the b with ‖W(b)‖ ≤ e^{-εm} (tex 2129–2132; the bound 8r on the diameter holds also if W has a zero) and puts an auxiliary plane at a zero input (tex 2149–2151); tex 4697 says "every nonzero input is simple". Lean needs the approximation `PencilApprox.two_interval_all` only because its formal version of the step requires a nonzero wedge for every b. No change of the paper is needed. (Read a second time by another instance of the model, with the same result.)

## C. Known points, not repeated above

[Fi17, Corollary 1.7 or 1.3] (tex 803, 1039); the multiplicative ergodic theorem without reference (tex 492, 1149, 1190, 1843); the reading of [AEZ16, Figure 4]; the uniqueness of the affine measure (tex 227) is not in the cited [EMM15, Theorem 2.1] (Lean proves it: `Sat15.affineUnique`); ccyl(μ_X) against the constant of [EMZ03] (tex 310–312, GAPS.md).

## D. Counts

387 claims: (a) in Lean as a statement **107**; (b) inside a Lean proof in some form **256**; (c) not needed, Lean goes another way **15**; (d) nowhere **9**. Several neighbouring displays of one computation are often one row. The class is my judgement from reading, not a mechanical test.

### Class (d), nowhere in Lean

| tex | claim | Lean | remark |
|---|---|---|---|
| 140-144 | for a simply connected polygon, "rational" means every angle is in πℚ | (half) Main.remark_1_5_1 | Lean has angles ⇒ rational; the converse (elementary: r_e r_f is a rotation by twice the angle) is not stated |
| 168-171 | c₁R² ≤ N_Q(R) ≤ c₂R² (Masur) | follows from Main.theorem_1_4 | "for large R" is missing in the second sentence, see A6 |
| 310-312 | ccyl(μ_X) is the constant of [EMZ03] | – | known gap (GAPS.md) |
| 802-804 | V_a has full symplectic monodromy, so is irreducible | – | not needed; citation number is question 1 of README |
| 1621-1623 | no uniform control over conditional labels | – | remark |
| 2381 | full support is not asserted | – | remark |
| 5268-5273 | q is not claimed injective | – | remark |
| 6011-6032 | explicit search; decidable by quantifier elimination and enclosures of π | – | Lean has existence only (exists_seq, exists_liouville_pair); not needed for the theorem. By hand: equality is impossible as π is irrational |
| 6244-6246 | covers need not be unfoldings | – | remark |

### Class (c), Lean goes another way

| tex | claim | Lean | remark |
|---|---|---|---|
| 227 | X₀ is a point of M (not only of the stratum) | `Sat22M.theorem_1_1_M` | Lean: for every point of M over X₀. See A3 |
| 610-612 | "ν dominates a multiple of μ, whence ν = μ" | `smul_le_of_box`, `false_of_ae_label_ne` | not a proof as worded, see A2 |
| 801 | … "flat-invariant summands of V_a" | `transport_harmonic`, `bframe_mul_balCocycle` | false for n ≥ 1, see A1; Lean has equivariance along the action only |
| 801-806 | ⋆V_a = V_a | `Sat19St.star_flat` | Lean: second variation of log det and no zero exponents, not irreducible monodromy |
| 1016-1023 | generic stabilizer acts trivially on the period tangent space | `Sng.tangent`, `Sng.fib` | Lean works on the level cover, a manifold; for M: Sat22M.orbifold |
| 1226-1240 | determinant line, hull preserves the kernel; cone extension | `EFW18.hull_balanced` | the axiom is stated for invariant subspaces (in the form used) |
| 1247-1252 | descent of the hull input to labelled loci and covers | `EFW18.hull_balanced` | statement on the level cover |
| 1352-1366 | I_l is annihilated by one, hence all, isotropic l-wedges | `HullSetup.no_bad_plane_ae`, `frameDense_orb_ae` | Lean: Zariski density of the pulled back flags instead of the invariant subspace I_l |
| 4541-4556 | essential span of the lines ∧ⁿN, its determinant line | `essAnn_PhiH_smul`, `hshear_of_EFW18` | Lean works with the annihilator of the span |
| 4625-4639 | span commutes with projection; descent to the cover | `hshear_of_EFW18` | axiom in the form used |
| 5088-5089 | X_Q has at least three obstacles | `two_le_xqN` | true (≥ 3 corners); Lean proves ≥ 2, which is what is needed |
| 5673-5680 | half-turn: six fixed points, quotient a sphere, −1 on homology; preserves each cylinder | half_sameFam (Sec15_LShape/HalfTurn) | Lean: reversal of the order of the legs; the topological argument (tex 5675–5679) is nowhere, I checked it by hand |
| 5731-5738 | lines use the intended sheets of the cone | `Sec15_LShape/TrajectoriesPersist`, `DeformedChains` | Lean: chains of legs in three rectangles, no cone |
| 5860-5873 | Mellin transform, Hurwitz zeta, shift to −1/2 | `Lambert.sigma_neg_one_asymp`, `Lambert.sum_R0_dedekind` | Lean: transformation laws of E₂ and η from Mathlib, Euler–Maclaurin; residues checked by hand |
| 5875-5883 | Σ(σ₃/n)zⁿ, Σ w^u z^{dw}, derivative at u=1 | `LambertThree`, `lam_Pn_asymp` | Lean: real Lambert series; checked by hand |

## E. The table

| tex | claim | class | Lean | remark |
|---|---|---|---|---|
| 140-144 | for a simply connected polygon, "rational" means every angle is in πℚ | d | (half) Main.remark_1_5_1 | Lean has angles ⇒ rational; the converse (elementary: r_e r_f is a rotation by twice the angle) is not stated |
| 146-149 | a periodic trajectory is never isolated; outside finitely many directions it lies in a band of one length | b | `Table.unfolding_identityG`, `finite_families_of_directionG` | used for the count; "never isolated" is not a statement |
| 168-171 | c₁R² ≤ N_Q(R) ≤ c₂R² (Masur) | d | follows from Main.theorem_1_4 | "for large R" is missing in the second sentence, see A6 |
| 197 | weak asymptotics (1.1) with C_Q | a | `Main.remark_1_5_2` | consequence of 1.4 in Lean |
| 225-228 | M affine invariant, unique ergodic affine μ of full support | a | `Sat22M.measure`, `Sat15.affineUnique` | uniqueness is not in the cited theorem; proved in Lean |
| 227 | X₀ is a point of M (not only of the stratum) | c | `Sat22M.theorem_1_1_M` | Lean: for every point of M over X₀. See A3 |
| 258-264 | marked surface, cylinder, N_X(L) | a | `Main.theorem_1_3`, `Sat18Cnt.cylCount_lt_top'` | same definitions; finiteness proved |
| 266-283 | μ_X in three cases, support, limit | a | `Main.measure_muX` |  |
| 285-286 | every marked surface is in one of the cases; first and third agree | a | `Paper.proposition_13_4_iii`, `Main.measure_muX` |  |
| 286-291 | ccyl(μ_X), mean number of cylinders of circumference ≤ 1 | a | `Main.theorem_1_3` |  |
| 306-308 | N_X is asymptotic to its mean | a | `Main.theorem_1_3` |  |
| 308-312 | a.e. surface: μ_X = Masur–Veech | a | `Paper.almost_every_surface` |  |
| 310-312 | ccyl(μ_X) is the constant of [EMZ03] | d | – | known gap (GAPS.md) |
| 315-321 | X_Q: area \|G_Q\|·area(Q), lengths divided by √A, all vertex images marked | a | `Sat19.surfQ`, `Main.unfolding_identity` |  |
| 336-341 | off finitely many directions a family has exactly \|G_Q\| lifts | b | `Table.no_tau_orbitG` |  |
| 345-349 | domains with slits and holes; includes simple rational-angled polygons | a | `Table.IsPolygonalDomain`, `Main.remark_1_5_1` | junctions of slits: see A7 |
| 351-353 | a convergent function has the same logarithmic averages | a | `Main.remark_1_5_2` |  |
| 360-364 | rectangle: \|G\|=4, four marks, 6/π², C_Q=3/(8πab) | a | `Main.remark_1_5_3` | checked by hand |
| 365-370 | L: \|G\|=4, double zero, five regular marks, each cylinder cut in two; 20/π², 10/π² | a | `Main.remark_1_5_4`, `Paper.cylinders_cut_in_two`, `Paper.remark_1_5_4_H2` | checked by hand (also against π²c_area/3 = 10/9) |
| 413-415 | 1.4+1.6: N_Q−(5/4π)R² > R²/log₂R on an unbounded set | a | `Main.exact_constant_no_rate` |  |
| 447-452 | the counts on all covers at a rate ⇒ the count on the base | a | `Paper.lemma_15_14` |  |
| 461-468 | f_N, A_M countable | a | `Main.exists_heights`, `EMM15.Stratum.countable_affine_submanifolds` | axioms 1 and 4 |
| 483-489 | every circle limit has bounded backward moments | b | `Sat21.Setting.section_2_3`, `tendsto_circleProb` |  |
| 492-497 | V_a symplectic of rank 2n+2 | a | `Paper.hodge_bundle_of_component`, `Sat19Com.theorem_1_9_of_class` |  |
| 507-509 | component of a stratum: V_a is the whole Hodge bundle | a | `Paper.hodge_bundle_of_component` |  |
| 557-568 | outline of §2 | b | `Setting.section_2_3` |  |
| 571-586 | outline of §4–5 | a | `Setting.lemma_4_2`, `Setting.Initial.prop_5_3_i` |  |
| 598-606 | order of the induction | a | `Setting.section_12_1` |  |
| 610-612 | "ν dominates a multiple of μ, whence ν = μ" | c | `smul_le_of_box`, `false_of_ae_label_ne` | not a proof as worded, see A2 |
| 621-631 | incidence and cost; I₀ > R₀ is contradictory | a | `Setting.lemma_9_2`, `Setting.lemma_9_7` |  |
| 635-651 | Table 1.1 | b | `DiscreteAssembly.disc_rate_gap`, `RelDirections.rel_rates_rank_one` | all six rows recomputed; they agree with §9–11 |
| 656-671 | two centred measures; the time shift lowers the cost from 2+s to s | b | `Setting.lemma_7_17`, `Setting.lemma_8_8` |  |
| 702-707 | some primitive orbit exceeds 10/π for arbitrarily large odd n | a | `Paper.proposition_15_9` |  |
| 749-756 | M orbifold, finite normal level cover with labelled zeros | a | `Sat22M.orbifold`, `Sat19.strataFacts` | area-one locus and cone share the letter M, see A3 |
| 758-764 | period coordinates, a_t(x,y), u_s(x,y) | b | Cover (MarkedCover/CoverStructure) | same |
| 766-776 | V, π, V_a, K; Ω symplectic on V_a; Ω(x,y)=1; rank n+1 | b | `VModel`, `exists_bframe` | same |
| 777-782 | tautological plane, B_Z, dim 2n; K fixed in labelled frames | b | `exists_bframe`, `HarmPeriods` | same |
| 785-789 | transport preserves Ω and carries B_Z to B_{gZ} | b | `bframe_perp`, `exists_cocycleMatrix` | same |
| 788-790 | exponents ±1 on the plane, 0 on K | a | `Setting.ergodic_theorem_relative`, `Main.theorem_1_9` |  |
| 795 | Λ_{2n−i}=Λ_i | b | `Setting.Mrate_eq` |  |
| 800-801 | tautological plane and B are Hodge-orthogonal, symplectic | b | `RowStar.star_y` |  |
| 801 | … "flat-invariant summands of V_a" | c | `transport_harmonic`, `bframe_mul_balCocycle` | false for n ≥ 1, see A1; Lean has equivariance along the action only |
| 801-806 | ⋆V_a = V_a | c | `Sat19St.star_flat` | Lean: second variation of log det and no zero exponents, not irreducible monodromy |
| 802-804 | V_a has full symplectic monodromy, so is irreducible | d | – | not needed; citation number is question 1 of README |
| 806-807 | (πx,πy) Hodge-orthonormal, complement ⋆-stable | b | `RowStar.star_y`, `SurfaceModel.HarmPeriods` |  |
| 809-812 | ‖A(a_t)\|_B^{±1}‖ ≤ e^{\|t\|} | a | `HarmData.forni` |  |
| 813 | flat and Hodge norms uniformly comparable on compact sets | a | `exists_ambient_comparison`, `exists_ambM_bound` |  |
| 853-860 | 1≤f_N≤f; {f_N≤L} ⊂ cl{f≤L+1}; f_N=∞ exactly on N; distortion passes over | b | `Sat21.lemma_2_1` |  |
| 862-870 | contraction for the regularization (Fatou) | b | `SurfaceModel.IsHeight.regularize` |  |
| 892-894 | each height has its own bound | a | `Main.theorem_1_8` |  |
| 912-916 | bounds at real times; tightness | a | `BackwardMoments.height_moment`, `BackwardMoments.sysmoment` |  |
| 918-923 | limits of averages are P-invariant and avoid the loci and the multiple branches | b | `ErgodicDecompositionP.tendsto_backward_averages''`, `multBranchInLoci_of_closed` |  |
| 925-932 | the projection is affine; ζ ≤ 2μ ⇒ ζ=μ | b | `supportDichotomy_of_cover`, `tendsto_backward_averages''` |  |
| 934-938 | discrete averages, by extremality | b | `integral_eq_of_avgBack_eq`, `tendsto_nat_of_real` |  |
| 945-954 | uniform moments of circle limits, same bound for all j | b | `circle_limit`, `circleProb` | usc of sys used silently, see A5 |
| 951-952 | X₀ ∉ N as its orbit is dense | b | `exists_mem_excludedLoci`, `circle_limit` |  |
| 954-958 | a_t r a_{-t} → u_s, limits are U-invariant | b | `tendsto_circleProb` | identity checked |
| 962-967 | arcs: domination by (2π/\|I\|)μ, shift error 2\|s\|e^{-2t}/\|I\| | b | `Sat21.Source.arcs` | checked |
| 969-973 | a_t u_s = ū a a_t r (exact identity) | b | `Sat21.Source.arcs` | checked by hand |
| 986-990 | uniform lift; paths lift; rotation by 2π is the identity | b | `markedCover`, `Cover` |  |
| 998-1003 | projection of an ergodic label is ergodic; enough to exclude labels ≠ μ | b | `Labels.exists_label`, `false_of_ae_label_ne` |  |
| 1006-1014 | multiple-branch set closed, invariant, null for all limits | a | `Thm18.Cover.isClosed_multBranch`, `multBranchInLoci_of_closed`, `ae_sng` |  |
| 1016-1023 | generic stabilizer acts trivially on the period tangent space | c | `Sng.tangent`, `Sng.fib` | Lean works on the level cover, a manifold; for M: Sat22M.orbifold |
| 1034-1036 | hull on B is Sp(B) | a | `EFW18.hull_balanced` | axiom 10 |
| 1038-1039 | no zero exponent | a | `Fi17.no_zero_exponents` | axiom 9 |
| 1039-1043 | exponents on B in (−1,1), strict Hodge distortion | a | `HarmData.strict`, `not_ae_exponent_ge_one`, `eq_smul_of_re` |  |
| 1045-1047 | A(g,X)^{±1} bounded for g in compacts | b | `harm_rot`, `hodge_rot` |  |
| 1078-1085 | conditional independence suffices; equivariance times form a group | b | `InvarianceSetup.equivariant_of_ae_const`, `ae_const_of_indep` |  |
| 1088-1096 | one block of digits detects dependence; partition with null boundary | b | `exists_bdry_lt`, `infoD_nonneg` |  |
| 1106-1114 | (X_j,r,v_j) given p has the original law | b | `rescale`, `law_vj` | checked |
| 1117-1132 | prediction from a coarse cell; Lipschitz constant ≪ cond | b | `infoD_le_infoW_add`, `tendsto_measure_Ld` | checked for all dimensions |
| 1135-1143 | chain rule and contradiction | b | `sum_infoW_le`, `InvarianceSetup.invariance_lemma` |  |
| 1156-1162 | F, F' isotropic, perfect pairings, U ≅ V ≅ E^λ | b | `form_eq_zero_of_slow`, `exists_flagFrames` |  |
| 1164-1167 | T(F,F') rational on transverse pairs | b | gHat (FourFlags) |  |
| 1169-1177 | a_t-equivariant family on P(E^λ) exists, also under −I | a | `exists_directionFamily`, `exists_flow_equivariant_kernel` |  |
| 1183-1187 | F equivariant under upper, F' under lower unipotents | a | `Setting.flags_equivariant` |  |
| 1187-1191 | quotient cocycles: one exponent, bounded for bounded unipotents | b | `SimplicitySetup.κ_tri`, `SimplicitySetup.β_tri` |  |
| 1203-1208 | pulled back flags depend on the coset only | b | `orbΦ_smul`, `orbΦ'_smul` | "left cosets" should be Pg, see A8 |
| 1208-1211 | the two cosets are independent up to class; (3.1) for a.e. pair | b | `four_flags` |  |
| 1219-1224 | vanishing polynomials form a measurable equivariant space | b | `mem_vanishSet_orbΦ_smul` |  |
| 1226-1240 | determinant line, hull preserves the kernel; cone extension | c | `EFW18.hull_balanced` | the axiom is stated for invariant subspaces (in the form used) |
| 1242-1245 | Sp(B) transitive, so all equations vanish | b | `exists_symplectic_map_of_isotropic`, `SimplicitySetup.frameDense_orbΦ` |  |
| 1247-1252 | descent of the hull input to labelled loci and covers | c | `EFW18.hull_balanced` | statement on the level cover |
| 1256-1268 | (3.2) preserves κ₀; Zariski closure contains all its values | b | `four_flags`, `projStab` | checked |
| 1270-1276 | in block coordinates the product is I − ST | b | `gHat_special` | checked |
| 1276-1278 | symmetric matrices generate GL_k | b | `closure_symm_eq_top`, `projZariskiDense_of_symm` |  |
| 1286-1295 | the three cases (subspace, unbounded, bounded) | b | `not_projZariskiDense_of_subspace`, `exists_subspace_of_unbounded`, `not_projZariskiDense_of_bounded` |  |
| 1299-1302 | multiplicity one for all exponents | a | `Main.theorem_1_9` |  |
| 1314-1316 | (4.1) under the hypotheses of 1.8, for restrictions | a | `Setting.Law`, `Setting.law_unlabelled_iff` |  |
| 1316-1317 | (4.1) for μ | a | `Setting.initial_μ` | (2.3) for μ is used later and not said, see A5 |
| 1340-1350 | I_l measurable, equivariant, Sp-invariant; L_l P⁻-equivariant | b | `mem_slowB_lower`, `HullSetup.no_bad_plane_ae` |  |
| 1352-1366 | I_l is annihilated by one, hence all, isotropic l-wedges | c | `HullSetup.no_bad_plane_ae`, `frameDense_orb_ae` | Lean: Zariski density of the pulled back flags instead of the invariant subspace I_l |
| 1368-1373 | every l-plane pairs non-trivially with an isotropic one, l ≤ n | a | `exists_isotropic_pairing` | checked |
| 1375-1380 | l > n by duality | b | `PlaneBundle.hasRate_of_perp` |  |
| 1415-1420 | a_j u_{R_j}, \|R_j\| ≤ R_*, density 1/4 on [−1,1], shift \|η\|/4 | b | `stepProd_eq`, `lintegral_shearSum_eq`, `abs_shearSum_translate_le` | checked |
| 1430-1438 | P^m f ≤ C_* ∫ f(a_m r_θ X) | b | `lintegral_walk_le_circleAvg` | checked |
| 1440-1457 | drift ⇒ occupation | b | `IsRegularHeight.walk_drift`, `WalkSetup.occupation` | constants checked |
| 1459-1476 | conditioned empirical measures are tight, avoid loci | b | `occMeasure_real_le`, `occMeasure_f_eq_top` |  |
| 1478-1490 | limits stationary; mean of S_N/N → ν(D₁) | b | `exists_stationary_limit`, `abs_mean_sub_integral_D₁_le` |  |
| 1492-1501 | stationary ⇒ U- and a₁-invariant, projects to μ | b | `stationary_invariant`, `map_proj_eq` |  |
| 1503-1517 | lower space event is null; ν(D₁)=Λ_l | b | `ae_eq_comp_of_expanding`, `integral_step_cocycle_eq` |  |
| 1520-1529 | operator norm from coordinate planes; backward transport | b | `growth_walk`, `FlatBundle.growth_norm_stratum` | checked |
| 1531-1537 | transfer to an invariant plane law | b | `FlatBundle.growth_jac_stratum` |  |
| 1539-1540 | single shear dominated by twice the walk | a | `GrowthSetup.growth_single_shear` | checked |
| 1544-1550 | two examples | a | `Setting.remark_4_3_bottom`, `Setting.remark_4_3_tensor` |  |
| 1566-1572 | concentration for functions of the base point, also n=0 | b | `concentration_bwMean` |  |
| 1574-1596 | a_{-(N-k)}Y = u_T X_k; truncation; martingale blocks | b | `aSL_neg_smul_stepProd`, `abs_shearSum_sub_le`, `integral_exp_blockSum_le` | checked |
| 1598-1604 | mean μ(h) under every admissible stationary measure; a.s. version | b | `Setting.mean_eq`, `Setting.prop_4_4` |  |
| 1614-1618 | continuous time; dominated convergence | a | `Setting.corollary_4_5` |  |
| 1621-1623 | no uniform control over conditional labels | d | – | remark |
| 1643-1651 | harmonic splitting, triangular transport, K fixed | a | `Setting.shearFull_transport` |  |
| 1665-1673 | cone disks 10r, flat disks r, diameter O(1/r) | b | `harm_le_of_charts`, `pathLen_deform` | checked; used through the bound of paths |
| 1675-1684 | harmonic forms O(1/r); representative with the same relative periods | b | `harm_le_of_charts`, `exists_prim_zero` | checked |
| 1686-1691 | (5.1) from path lengths | b | `HarmPeriods.shear` | checked |
| 1692-1693 | exponential tails | a | `Setting.lemma_5_2_tails_full` |  |
| 1718-1733 | singular values, angle to 0, uniqueness, F_i^⊥=F_{2n−i} | b | `PlaneBundle.exists_canonical_plane`, `PlaneBundle.backward_opNorm_bound` | (ii) speaks of λ_i, so i ≥ 1, see A8 |
| 1735-1752 | series (5.2), tail, size C e^{ξL} | a | `Setting.Initial.prop_5_3_iii_full`, `Setting.Initial.prop_5_3_iii_tail_full` | checked |
| 1754-1762 | the lift lies in V, equivariance | a | `Setting.Initial.prop_5_3_iii_full` |  |
| 1765-1766 | forward contracting lift Ê⁻ over μ | b | fwdSub (Sec11_Relative/ContractingSpace) |  |
| 1770-1772 | domination passes to limits | a | `Sat21.convention_5_4` |  |
| 1777-1795 | J_Z is an isomorphism; the induced cocycle; norms equivalent on compacts | a | `exists_ambM_leftInverse`, `exists_ambM_bound` |  |
| 1814-1833 | block expansion, lower bound by a diagonal block | b | `RelCocycle.ext_norm_bound`, `Setting.Initial.extNorm_general` | count of slots and slacks checked |
| 1839-1840 | M₁<1; dT → 0 in probability | a | `Setting.Mrate_one_lt`, `Setting.dT_tendsto` |  |
| 1842-1848 | MET in both relative norms, r zero exponents, M_i | a | `Setting.ergodic_theorem_relative`, `Setting.Mrate_eq` | needs the systole moment of μ, see A5 |
| 1850-1853 | the same with K_all | a | `Setting.lemma_5_5_full`, `Setting.relRate_one_lt` |  |
| 1867-1870 | y has harmonic norm one and transports to e^{-l}y' | b | `yperp_split_amb`, `ambRes_row` | checked |
| 1875-1882 | planes P_i^a, P_i^r; component | a | `Setting.Initial.lemma_5_7` | same definitions |
| 1892-1909 | the whole path returns to one chart with one matrix | b | `FlagFlow.range_relPl_eq_of_charts`, `Sat6.diagCharts` |  |
| 1911-1933 | m_h, Γ_h, second singular value of ∧^k T | b | `secondRow_relPlanes_eq` | checked, also relative i = n |
| 1936-1939 | projected flags are functions of y on a slice; v − Ω(x,v)y | b | `shear_splitV`, `exists_cmp_frame` | checked |
| 1948-1953 | terminal norm depends on y and the projected flags only | b | `Sat8Depth.FlatLineIn`, `flatLog` |  |
| 1958 | log b_j = λ_k j + o_P(j); D_j → 0, d/b_j → 0 | a | `Setting.log_bj`, `Setting.log_bj_flat` | "in probability" is missing, see A4 |
| 1961-1966 | q_j ∈ v_j + G_j, T q_j = ±b_j·(representative) | b | `qE`, `Setting.corollary_5_9` |  |
| 1970-1983 | the two exact sequences and χ | b | `RelPrefix58.PrefixIn`, `Setting.lemma_5_8_second_row` | checked |
| 1984-1992 | reference inverse of norm one; quotient norms ≤ 1 | b | `refYp`, `choiceYp` |  |
| 2015-2023 | telescoping, Δ_l | b | `incr_total_le` | checked |
| 2028-2041 | exponents of the two factors | b | `prefixB_mass`, `prefixS_mass` | checked |
| 2043-2052 | crude moment, Hölder | b | `crude_mom` | e^{3l} checked |
| 2054-2062 | T_R S^{[j]} = S^{[j−R]} T̄_R; no independence used | b | `cut_tail` | checked |
| 2082-2086 | bounds on G_Y and F_Y | a | `Setting.corollary_5_9` |  |
| 2098-2104 | γ<2, g>0; flags fixed along the chord | b | `Setting.prop_6_1` |  |
| 2124-2132 | s=b+e^{-2m}t, a_R u_s=…, diameter ≤ 8r; discard small W(b) | b | `two_interval_tested` | checked |
| 2134-2144 | first interval | b | `two_interval_tested` | checked |
| 2146-2157 | second interval; V simple and chosen before t | b | `two_interval_tested` | checked |
| 2159-2166 | difference; choice of ε | b | `two_interval` | checked |
| 2168-2174 | simultaneity | b | `simultaneous_of_tested` |  |
| 2176-2179 | closedness | a | `Sat21.isClosed_pencilTestB` |  |
| 2184-2189 | marked covering with global periods, countable deck matrices, counting lift | b | `markedCover`, `Cover` |  |
| 2221-2240 | Φ on balls by late returns, gluing | b | `complete_of_balls` |  |
| 2242-2246 | the image is the component | b | `complete_of_section` |  |
| 2248-2256 | completeness is Borel, evaluation Borel | a | `isGδ_isCpl`, `Sat9Top.CoverCore.measurable_joint_Φ` |  |
| 2261-2268 | R_w is an action, commutes with U, a_sR_wa_{-s}=R_{e^s w} | a | `Rw_spec`, `Rw_aSL`, `Rw_uSL` |  |
| 2269-2271 | the uniform lift of μ is R_w-invariant | b | StratumInputs.h73_of_inputs (Sec07_Leaves/RelativeTranslationsVolume) |  |
| 2281-2292 | conjugation to a_q; phases project to μ; contradiction | b | `StratumInputs.h73_of_inputs` | checked |
| 2301 | stabilizer mod S discrete, countable | b | `StratumInputs.isClosed_relStabGroup`, `SK_eq_connectedComponentIn` |  |
| 2301-2305 | S(η) measurable in η | b | `exists_compact_laws`, `isClosed_labels_of_isCompact` |  |
| 2313-2317 | mapping theorem for a_qR_z | b | `StratumInputs.map_eq_of_genericPair_diag` |  |
| 2331-2342 | uniform separation of stabilizers | b | `exists_graph`, `mem_SK_of_tendsto` |  |
| 2344-2350 | M₀+1 parameters contradict | b | `exists_lists`, `finite_list_of_displacements` | checked |
| 2355-2362 | component index is Borel, chains of slices | b | `slices`, `StratumInputs` |  |
| 2366-2367 | a complete component is closed in the marked space | b | `complete_of_section`, `Setting.exists_leafMap` |  |
| 2369-2380 | weight w, m_b=w⁻¹p_b Radon | b | `Setting.exists_weightDisint`, `ae_isLocallyFiniteMeasure_of_disint` |  |
| 2381 | full support is not asserted | d | – | remark |
| 2394-2396 | proof of Lemma 7.7; diagonal transport linear on rows | a | `Sat21.lemma_7_7_weight`, `Setting.lemma_7_7_flow` |  |
| 2399-2404 | flags may be put into b | b | `exists_cmp_frame` |  |
| 2406-2414 | nested partitions compose | b | `nested_disint`, `secLeaf_nested` |  |
| 2416-2422 | one Borel version; a.e. pair would not suffice | b | `GsetU`, `ae_matchKernel_fiber` |  |
| 2429-2445 | rational translations, then continuity | b | `ae_leaf_translation_invariant` |  |
| 2448-2449 | counterexample e^{-\|t\|}/2 | a | `Sat21.remark_7_9` |  |
| 2467-2475 | flat volume in W times Radon on W⁺/W, bump function | b | `StratumInputs.stageWpos_eq`, `quotMeas_add` |  |
| 2477-2489 | scalar by pairing; Q coordinate; positive spaces fixed; F varies by πy | b | `CanonStageData.coordProps_coordOfProj` | checked |
| 2491-2492 | ℓ=n forces S=K | a | `Setting.prop_11_1` |  |
| 2495-2505 | negative stages, offsets of F | b | `Setting.StageData.sec_neg_of_pos`, `leafSectionConclusion_of_flatAlong_top` | checked |
| 2507-2515 | F, G fixed on the section; D a graph over P mod S | b | `GeomAtlas.AtlasData.toLabelAtlasL` | checked |
| 2522-2526 | older labels unchanged along the section | b | `recP_congr` |  |
| 2530-2541 | θ_x a function of the label; normalized rays standard Borel | b | `LabelMeas.measurable_rayStab_translations` |  |
| 2553-2558 | proof of (7.5) | b | `Setting.transport_rule` | checked |
| 2568-2570 | J_x closed, measurable, independent of recentering | a | `LabelMeas.rayStab`, `LabelMeas.measurable_rayStab_translations` |  |
| 2576-2583 | generic points separated by the translation | b | `StratumInputs.hJQ_of_genericPairs` |  |
| 2591-2612 | product identity on enlarged sections | b | `CosetSec.secAtQ_of_step`, `Setting.lemma_7_14_line` |  |
| 2616-2618 | identity component 0, scalar, mixed; whole labels | a | `Setting.corollary_7_15` |  |
| 2636-2647 | multiplier exponential; (7.6) | b | `perUnit_boundQ`, `leaf_box_bound` | checked |
| 2649-2655 | short direction contradiction | b | `EquivStageClass.ae_Mmes_eq_zero_perUnit` |  |
| 2658-2660 | scalar line advances the induction | a | `Setting.lemma_7_14` |  |
| 2669-2684 | normalized row, coordinates a_hH…Z₀ | b | `nrm`, `StratumInputs.h77_of_secAt` | checked |
| 2685-2693 | (7.7): du dΘ, Θ Radon | a | `Setting.lemma_7_17` |  |
| 2703-2707 | index j shifts h by −j | b | `qcP_aSL`, `h77_recenter` | checked |
| 2719-2728 | closed subgroup; flow of the field | b | `isClosedGroup_rayGroup` | checked |
| 2730-2745 | (r,α) injective, constant, basis | b | `exists_cosetField`, `fieldsB` | checked |
| 2747-2761 | ξ_j, ζ_j, transformation, (7.9) | b | `xi0Q`, `zetaOne`, `Sat11Floor.cocycleFloor` | checked |
| 2763-2781 | P_L, multiplier e^{χL}, displacement | b | `measure_image_of_fibers`, `exists_oneSheets` | checked |
| 2783-2790 | χ=0 | b | `IsMult.conj`, `retBack` | checked |
| 2792-2804 | r=0, α=1 | b | `ZeroOneSheetE`, `exists_fieldZeroOneRay` | checked (L=−4j, e^{−2j}) |
| 2806-2812 | r=1, α ≥ 0 | b | `exists_oneSheets`, `SliceAgree1` | checked |
| 2814-2827 | r=1, α<0 | b | `no_field_one_neg` | checked |
| 2847-2859 | boxes; outer label measure not renormalized | b | `DiscreteLoss.experiment`, `meanLossN` |  |
| 2861-2866 | 0 ≤ W_j − m_j < 2 | b | `StratumSkel.matchIdx` | checked |
| 2867-2884 | matching rule: cells of P and D/S, same η | b | `hgapc`, `StdChoice.code` | same |
| 2887-2908 | kernel K_m symmetric, both marginals L_j | b | `StratumSkel.condDens`, `partner_law_le_of_charts_at` |  |
| 2910-2924 | the source determines the history; only density-one losses | b | `earlyPt`, `DiscreteLoss.experiment` |  |
| 2927-2932 | meaning of "arbitrarily small averaged loss" | a | `DiscreteAssembly.meanLossN` |  |
| 2937-2957 | cubes on sections, hits, finite family | b | `AtlasData` |  |
| 2965-2973 | m_j known from the past, the label and ⌊W_J⌋ | b | `Sat8Depth.FlatLineIn.flatLog_sub`, `StratumSkel.matchIdx` |  |
| 2989-3003 | W_j − W_J is in the history | b | `flatTr_mul`, `Sat8Depth.FlatLineIn.flatLog_sub` |  |
| 3005-3018 | coupling bounds the total variation | b | `StratumDisc.historyTV_of_resample` |  |
| 3020-3041 | histories agree but for O(N e^{-δl}); N⁻² | b | `YTail.stage`, `recP_congr` | checked |
| 3043-3066 | entropy of ⌊W_J⌋, chain rule, Pinsker | b | first_row_estimate (Basic/Pinsker, Basic/FiniteEntropy) | checked |
| 3071-3083 | H, Δ, their sizes; Δ=L'(I+H)−L | b | `gIncN_kill`, `Sat15Disc.std_abs` | "b_j → 0" in probability, see A4 |
| 3085-3090 | P_Y: kernel TD, image in Y₂^⊥, fixes Q, independent of x | b | `PyOK.ker`, `exists_PYB_le`, `measurable_pyM` |  |
| 3102-3118 | proof of (8.6) | b | `Sat15Com.exists_pyt` | exponents checked |
| 3120-3127 | R_T h₀=o(1); (8.7) solvable; x+v₀ ∈ D' | b | `correction_linear`, `corr_mem` | checked |
| 3128-3143 | M, inverse, Jacobian of the section map | b | `near_of_corr` | formula checked |
| 3149-3155 | endpoints in the chart; the matrix at the partner is T | b | `exists_depthPre`, `mk_unique'` | checked |
| 3159-3170 | p, γ, σ; dist(q_j,G)=dist(p,G_Y+L)=1 | b | `exists_depthLow`, `qE` |  |
| 3182-3210 | gap(TG',G_Y) ≪ γ, the ratio | b | `depth_ratio_sub_one_le`, `Sat17Disc.depthsOK_of` | checked |
| 3226-3243 | countable partition by T; images of distinct T disjoint | b | `DiscreteBuilder22.PatchBranch.hdom` |  |
| 3245-3277 | density bound, sum over m | b | `corrected_partner_le` | 2⌈C₂⌉+1 checked |
| 3312-3318 | occupied cells, actual witnesses | b | `ae_witness_of_condDens_pos`, `exists_occupied_rel` |  |
| 3353-3365 | common identity neighbourhood; compact retained set | b | `locSymBall_map_dScale` |  |
| 3367-3381 | scaled rays and maps are functions of V_j | b | `AltInP`, `qFlat` |  |
| 3389-3399 | (8.11); scales bounded; compact family of rays | b | `Sat17Disc.scale_law`, `PairWit` | checked |
| 3401-3413 | at most M₀ balls, M₀ independent of ζ | b | `AltModelSE`, `Thr` |  |
| 3415-3433 | limits: Y'=a_{−log κ}H_wY, coordinates of w | b | `TerminalPair`, `TerminalPair.identity` | checked |
| 3435-3447 | L ∈ 𝒢, L_*θ₁ ~ θ₂, Lξ=0 | b | `limG`, `hlim_of_terminal` | checked |
| 3449-3467 | finitely many pieces, one ball each | b | `parBox`, `tendsto_integral_gAct` |  |
| 3469-3478 | linear strips | b | `volume_affine_small_le`, `RowCore` | checked |
| 3480-3490 | second row at k=2n | b | `mem_of_absP_zero`, `StageReads` | checked |
| 3492-3507 | constants D₁, L, ζ, R | b | `exists_exponents`, `LenTest` | checked |
| 3509-3524 | maps 𝖡, 𝖡'; failure ⇒ norm ≥ σ | b | `HOKw`, `graphAlt_of_not_DOKw` | checked |
| 3526-3540 | upper bound at a witness and in its cell | b | `upper_at_witness`, `exists_mesh` | checked |
| 3542-3563 | neighbouring rows, chords | b | `towardY`, `exists_numbers` |  |
| 3566-3578 | total failure mass; order: compacts, u, N | b | `patchCoreOfExc`, `fail_lintegral_le_add_exc` |  |
| 3585-3587 | the label costs nothing in the count | b | `DiscreteAssembly.averaged_counting_of_labels` |  |
| 3620-3622 | no coupling between visits | b | `skelWith` |  |
| 3635-3655 | det T\|_D ≍ Jac(T_a\|_F); coarea identity | a | `Setting.eq_9_1`, `Setting.eq_9_1_neg` | checked |
| 3658-3674 | integration over the section, uniform in the label | b | `Sat6Inc.IncPinnedJ.hinc`, `termSet` |  |
| 3677-3692 | one box per visit; a message fixes the kernel | b | `codingOf`, `StageCodingV3.msgS` |  |
| 3703-3712 | finite subsets, supremum | b | `weighted_count` |  |
| 3717-3728 | norms of A_i, L_i; bin scale r_b | b | `exists_growth`, `hgapc` | checked |
| 3744-3776 | ellipsoids, multiplicity ≤ 2^{dim V} | b | `row_packing` | checked |
| 3781-3789 | graph over R_i | a | `gramDet_graph_le` | checked |
| 3792-3808 | discrete case k<2n: cost D_*−Λ | b | `jac_ref_plane_le`, `DiscreteAssembly.pack_card_le` | checked |
| 3810-3821 | k=2n: rows near ℝy'+S, cost s | b | `planeData_of_frames`, `exists_rowLow` | checked; Lean takes b = a source row instead of y' |
| 3823-3831 | rows modulo a kernel subspace, J=1 | b | `RowFr0` | used in §10 for ℓ=0 |
| 3853-3859 | proof of 9.6; directed gaps equal | a | `Sat21.lemma_9_6` | checked |
| 3862-3869 | partner image independent of the source; O(1) cells | b | `NearGroup`, `NearGroup.hnear` |  |
| 3871-3883 | absolute plane: O(cD_{j+h}) | b | `amAbs`, `stratum_hsecAbs` | checked |
| 3885-3897 | full plane: O(e^{-h}t_*) | b | `IncLip.hHu`, `cells_near` | checked |
| 3897-3903 | O(h+1) next integers; crude gap bound | b | `abs_dot_le`, `dist_transport_le` |  |
| 3905-3918 | M=C(1+h)^q e^{(R₀+ε)h} | b | `GridLow.key`, `GridLow.card_key_le` |  |
| 3920-3941 | gaps of length l: e^{2l dim V}, e^{4l}, e^{3l} | b | `DiscreteLoss.gap_count` | checked; constants independent of the fine widths |
| 3943-3947 | first visit | b | `hinitc` |  |
| 3990-4004 | weights w_σ sum to p₀ | b | `sum_patWeight`, `sum_zeros_mul_patWeight` |  |
| 4006-4040 | bound for one pattern | b | `tsum_tree_le`, `LabelCounting` | g ≥ L−1−2m and j−gh ≤ h(1+2m) checked |
| 4042-4050 | Jensen, average over offsets | b | `pattern_average`, `offset_bound`, `averaged_counting` | checked |
| 4053-4069 | order of choices | b | `StageDisc.StageRestGB24.experiment`, `disc_excluded_stage_base` | the widths c, c_r are not mentioned, see A8 |
| 4077-4081 | excess 2Λ_k, 2 | a | `Setting.prop_9_8` |  |
| 4084-4088 | one kernel per index suffices in §10, 11 | b | `PatchBranchPre.toZero` |  |
| 4111-4117 | z₀ from η, v̂ flat along horocycles, no moment needed | b | `dtAt`, `distTo_le_of_projCoord` |  |
| 4119-4132 | enlarged plane, dim 3+ℓ+s; volume; admissible data | a | `Setting.section_10_1` |  |
| 4136-4151 | T⁻¹v̂_Y=αp̂; \|α\| ≍ b_j; the limit plane contains z₀ | b | `exists_Eh`, `LowV` | checked |
| 4153-4170 | Q', D̄, bounded inverse, complement N_a | b | `linv`, `Sat16Com.graphOp_N` |  |
| 4172-4188 | matching rule, row bins only for ℓ>0 | b | `meshR`, `meshT`, `MixedGrid` |  |
| 4192-4199 | P_Y exists, bounded; P_YTp̂=−z₀/α | b | `Q_inf_Dp`, `dec_Q` | checked |
| 4210-4213 | normalization Ω(p,q_j)=1 | b | `ChordTest`, `pin_mem` |  |
| 4215-4246 | operator estimate, rate λ_i−max(λ_{i+1},0) | a | `MixedCase.mixed_PYT_rate` | checked, also i=n |
| 4248-4259 | v₀=o(1), x+v₀ in the partner plane | a | `Setting.eq_10_3` |  |
| 4265-4276 | margins, distinct T do not overlap, no sum over bins | b | `exists_pos_pair`, `measurableSet_planeY` |  |
| 4280-4301 | fixed data; α constant on the enlarged section | b | `RowSpec`, `GraphRowsT` |  |
| 4327-4331 | [p̂] bounded below; choice of u and w | b | `genK`, `StageMixPre.row_size` |  |
| 4339-4345 | list of alternatives; "sufficiently narrow full row bins first when ℓ>0" | b | `MixFcAtR`, `StageMixPre.row_perp` | order of the bin side and τ is not in the lemma, see A8 |
| 4347-4354 | ℓ=0: radical at distance O(\|α\|), row test | b | `RowBds`, `volume_affine_small_le` | checked |
| 4356-4375 | 𝖡_a, 𝖡'_{z'}; failure ⇒ lower bound | b | `covCoord`, `CoverList` | sign checked |
| 4377-4392 | covector ≫ e^{-u}; F(x)=P_ℓ(x)^⊥ | b | `Sat9Mix.PairGeo.Dx`, `UF` |  |
| 4394-4404 | chords; order: compacts, u, errors | b | `mixed_ops`, `upper_at_witness` |  |
| 4409-4416 | incidence D_*+Λ_ℓ | b | `Sat7Mix.EnlInc.hinc` | checked |
| 4418-4435 | counts for ℓ>0 and ℓ=0 | b | `RowFr0`, `hrad_of_given` | checked |
| 4437-4450 | Ap̂ ≡ (α₁/α)p̂₁; r_{j+h}, t_{j+h} | b | `PhTr`, `hrad_of_given` | checked |
| 4452-4476 | two successor gaps | b | `map_dtAt`, `map_dbAt`, `MixedNearCells` | checked |
| 4498-4501 | relative translations mod S countable | b | `RelLabelFacts`, `relWalkPin` |  |
| 4519-4530 | C_Y, C_j=T⁻¹C_Y determined by charts, T, y, D | b | `projQ`, `infDist_rankOne_le` |  |
| 4532-4535 | ‖T\|_{C_j}‖=o_P(1) | b | `PrefixGood`, `RelPrefix58.relPrefixTail_stratum` |  |
| 4541-4556 | essential span of the lines ∧ⁿN, its determinant line | c | `essAnn_PhiH_smul`, `hshear_of_EFW18` | Lean works with the annihilator of the span |
| 4556-4565 | the hull contains the shears and preserves the span | a | `EFW18.shear_hull` | axiom 11 |
| 4567-4571 | span over G = span over U | a | `Setting.relHoro`, `Top17.hhoro_of_cell` |  |
| 4580-4613 | a line of the span transverse to P | b | `RelDirections.rel_transversality_of_frameDense` | dimensions checked |
| 4617-4625 | Ê⁻ intrinsic; subexponential distortion | b | `fwdSub`, `ae_sublinear_of_moment` | uses the affine systole moment, see A5 |
| 4625-4639 | span commutes with projection; descent to the cover | c | `hshear_of_EFW18` | axiom in the form used |
| 4642-4659 | star norm: finite, continuous, ≤ C r^{-2d₀}, distortion 4d₀ log‖h‖ | b | `star`, starJ (Sec11_Relative/FlatBundle) | checked |
| 4672-4690 | walk with the star norm | b | `RelFlat.rel_forward_growth_flat` |  |
| 4694-4697 | nonzero inputs are simple | b | `visitOf_bound` |  |
| 4706-4735 | first interval loss 1; second interval; difference | b | `RelForecastTests.rel_two_interval_simultaneous` | checked |
| 4737-4742 | compact family, simultaneity, closedness | b | `PencilApprox.two_interval_all` | see B |
| 4745-4760 | C_j transverse; projection to 𝓑 does not increase J | b | `SplitBd`, `PinS` |  |
| 4762-4775 | w_𝓑=e+z+𝒫Sθ+uz_* | a | `Setting.eq_11_4`, `RelDirections.rel_wedge_upper` | M_{d₀−1}=Λ_n checked |
| 4787-4815 | matching along C_j⊕Q; v_Q=Γ_j(Hx)+O((cd)²); relation of the limits | b | `projQ`, `LateSrc`, `RelDisp76` | checked |
| 4827-4833 | list (0,z_i) | b | `RelLists76.RelDisp76.eventually_lists` |  |
| 4835-4848 | 𝖡_i, β; row failure by strips | b | `RelForecastTests.rel_row_label_le` | checked |
| 4850-4862 | constants; dist(w,D) ≤ C max_i | b | `exists_thresholds_le`, `LiftBd` | checked |
| 4863-4881 | chords; n=0 only strips | b | `RelForecastTests.rel_graph_label_le_on`, `first_dir_pos` |  |
| 4883-4895 | failure fraction; order: compacts, m, late visits | b | `StageRelIn24`, `LateSrc` |  |
| 4901-4921 | radicals within O(cd); determinant e^{−Λ_n h} | b | `RelRowFramesG`, `jac_radical_le` | checked |
| 4922-4941 | matrices e^{(n+s−Λ_n+ε)h}; graph error e^{−7h} | b | `card_key_le`, `flatCast_fix` | arithmetic checked |
| 4943-4950 | incidence 2+n+s+Λ_n; gap 2+2Λ_n | b | `Sat10Inc.incPinnedJ_relSkel21`, `blkF` | checked |
| 4965-4983 | the induction, final plane V | a | `Setting.section_12_1` |  |
| 4987-4995 | first-row conditionals on a box are normalized flat volumes | b | `IsBoxLift` |  |
| 4997-5012 | box, density ∝ Ω(p,y)^{−dim V}, full transverse support | b | `dens_eq`, `flat_slice`, `transverse` | checked |
| 5026-5036 | equicontinuity | a | `Sat21.lemma_12_1` | checked |
| 5038-5044 | mixing from U-ergodicity; averages over I' | b | `koopman_hyps`, `tendsto_setIntegral_leafAvg` | checked |
| 5046-5050 | uniform convergence | a | `tendstoUniformlyOn_leafAvg` |  |
| 5053-5065 | ρ̄ ≥ c₀μ contradicts the choice of labels | b | `backward_moment_criterion_of_sections`, `smul_le_of_box` |  |
| 5080-5084 | obstacles, unordered; stratum with order-zero points | a | `Paper.muX_unlabelled`, `StratumPt` |  |
| 5088-5089 | X_Q has at least three obstacles | c | `two_le_xqN` | true (≥ 3 corners); Lean proves ≥ 2, which is what is needed |
| 5090-5092 | one obstacle: only zero of genus ≥ 2, or torus | b | `Sec13.section13_exists`, `Main.measure_muX` |  |
| 5096-5107 | cover exists, orders 3a+2, genus 3g−2+\|Σ\| ≥ 3 | a | `Paper.section_13_1` | Lean: cube root of a function, no π₁ (Sec13_MarkedPoints/CubeRootSurface); formula checked |
| 5131-5136 | translation automorphisms fixing a zero embed in ℤ/(a+1) | b | `root_lemma`, `IsDeckThree.unique` |  |
| 5138-5150 | the group persists in limits | b | `Conv.deck_limit`, `uniqueDeckThree_orbCl` | Lean: limits of maps, not proper discontinuity |
| 5152-5158 | no translation automorphism fixes a regular point; quotient has genus and orders of X | b | `IsTripleCover.fibre_marked`, `IsTripleCover.uniqueDeckThree` |  |
| 5177-5185 | invariant relative cohomology = cohomology downstairs | b | `Sec13.lemma132_i` | Lean: closed forms, no triangulation |
| 5187-5193 | finitely many covers of one surface | a | `finite_covers` |  |
| 5194-5200 | properness | b | `isCompact_covers`, `isProperMap_quot'` |  |
| 5202-5205 | image is the orbit closure | a | `Paper.lemma_13_2_iii_M` |  |
| 5240-5251 | support; cone measure is a finite sum of Lebesgue measures | b | `haar_map`, `local_piece` |  |
| 5253-5265 | circle limits pass to X; independence | a | `Paper.proposition_13_4_ii` |  |
| 5268-5273 | q is not claimed injective | d | – | remark |
| 5284-5296 | ξ_X; ξ_X(B̄(0,L))=N_X(L) | a | `Paper.display_14_1` | same definition |
| 5323-5327 | μ is μ_X, c = ccyl | a | `Paper.mean_xi` |  |
| 5330-5342 | cylinder charged to a saddle connection and a side; lower bound of circumference | a | `Cylinder.exists_charge`, `exists_boundary_saddle` |  |
| 5344-5351 | vectors on ∂W are null | b | `continuousWithinAt_xiM` |  |
| 5354-5373 | collapsing cylinders lie on zero sets of determinants | b | `exists_arc`, `exists_countable_arcs`, `Sec13.Conv.collapse` |  |
| 5375-5392 | cylinders persist, distinct ones stay distinct | b | `Sec13.Conv.persist`, `Sec13.Conv.separate`, `exists_strip_of_core` | Lean: strips in the plane instead of the annulus criterion |
| 5394-5405 | limits of cylinders are cylinders, no multiples | b | `Sec13.Conv.strip_limit`, `Str.exists_primitive` |  |
| 5407-5413 | cylinders of a_tkX through saddles of a_tkZ, factor √3 | b | `exists_above` |  |
| 5415-5424 | sup_t ∫ ξ^{6/5} < ∞ | b | `cylCount_le`, `NRW20.saddle_count_bound` | exponents checked |
| 5425-5439 | first moments converge; mean measure c·dv; c>0 | a | `Paper.mean_xi`, `xiM_ne_zero_iff` |  |
| 5441-5454 | squeeze with W | a | `Squeeze.tendsto_count_of_circleMean`, `circleMean_bounds` | checked |
| 5459-5463 | only tori with one point remain; their orbit closure is SL/SL(ℤ) | a | `Paper.lemma_14_2` |  |
| 5477-5482 | one cylinder per primitive ±v; lattice points, Möbius | a | `IsTorus.two_mul_cylCount`, `abs_ncard_prim_sub_le` |  |
| 5484-5502 | N_Y(L) ≤ 9L²; mean; constant | a | `Torus.siegelVeech_torus`, `ncard_lattice_ball_le` | checked |
| 5531-5541 | completion, banks, sectors; no new absorbing points in open sides | b | `Table.IsPolygonalDomain` | slits that end on slits: see A7 |
| 5543-5551 | gluing g ~ g r_e, connected, cone angle 2mπ | b | `unfolding_isGlued`, `Sat19.surfQ` | checked |
| 5553-5566 | off reflection lines: same copy, same length, maximal bands = G-orbits | b | `Table.unfolding_identityG`, `isCycle_actG` |  |
| 5568-5574 | only −I could stabilize a cylinder, and does not | b | `no_tau_orbitG` | checked; the paper's reason is the fixed point, Lean's the reversed orbit |
| 5576-5584 | finitely many families in the excluded directions | b | `finite_families_of_directionG` |  |
| 5604-5613 | rectangle: two bands per primitive direction | a | `Paper.example_14_4`, `IsTorusN.cylCount_eq` | checked |
| 5656-5663 | X ∈ H(2), only the zero marked; D_ij | a | `Paper.surface_X`, `Sat19.forgetsRegular_lshape` |  |
| 5673-5680 | half-turn: six fixed points, quotient a sphere, −1 on homology; preserves each cylinder | c | half_sameFam (Sec15_LShape/HalfTurn) | Lean: reversal of the order of the legs; the topological argument (tex 5675–5679) is nowhere, I checked it by hand |
| 5680-5688 | two fixed points on the middle circle; each diagonal closes up | b | `lShapeHalfCount`, `exists_exchange` | checked |
| 5691-5699 | side ratios of Liouville parameters not exceptional; limit 1/(2π); targets 5/(4π), 10/π | b | `not_lExceptional_of_liouville`, `AEZ16.weak_asymptotic_diagonals` | numbers checked (1/(2π) also from the square) |
| 5712 | the augmented list is finite | b | `finite_Dr` |  |
| 5721-5729 | loops in opposite cyclic order; (u,−d),(v,d) open a strip | b | `TrajectoriesPersist` | checked |
| 5731-5738 | lines use the intended sheets of the cone | c | `Sec15_LShape/TrajectoriesPersist`, `DeformedChains` | Lean: chains of legs in three rectangles, no cone |
| 5738-5743 | loops part of an integral basis; new classes distinct | b | `loops_indep₁`, `eq_zero_of_exact` | Lean: linear independence; distinctness by the legs |
| 5745-5754 | core heights and widths a basis; det realizes every functional | b | `exists_dual_ne`, `detF_eq` | checked |
| 5754-5760 | one sign realizes half; old cylinders persist; rescaling | b | `exists_sign`, `exists_velocity`, `lemma154` | checked |
| 5781-5788 | cutoff √nL/r, density 3/π, cusp widths | a | `Sq.veechFormula`, `Cusp.width` | checked |
| 5811-5814 | one cylinder: w(w−1)(w−2)/6 surfaces | b | `sum_oneData`, `card_T3` | checked, n=3 by hand |
| 5814-5821 | two cylinders; Ramanujan's identity | b | `sum_twoData`, `sum_quad_σ` | Lean: the count by an involution on (u,v,r,s), Ramanujan's identity is not stated; formula checked for n=3,4 |
| 5822-5824 | S_n by symmetry | b | `sum_quad_div`, `Tn_eq_sum_quad` | checked |
| 5829-5834 | inner sum = log w+γ−ζ(2)+O(1/w) | a | `Paper.inner_sum`, `Paper.display_15_5` | checked |
| 5838-5843 | A_k, Dedekind sum | a | `Paper.lemma_15_7_i` |  |
| 5860-5873 | Mellin transform, Hurwitz zeta, shift to −1/2 | c | `Lambert.sigma_neg_one_asymp`, `Lambert.sum_R0_dedekind` | Lean: transformation laws of E₂ and η from Mathlib, Euler–Maclaurin; residues checked by hand |
| 5875-5883 | Σ(σ₃/n)zⁿ, Σ w^u z^{dw}, derivative at u=1 | c | `LambertThree`, `lam_Pn_asymp` | Lean: real Lambert series; checked by hand |
| 5883-5887 | cubic and t^{-2}log t terms cancel; error of τ(n) | b | `Lambert.excess_root_limit` | checked; K ≈ −0.360 |
| 5891-5898 | filter mod 120, weight 16/25, B_k | a | `Paper.display_15_8`, `sum_J2` | checked |
| 5906-5910 | K>−2/5; −ζ'(2)<1; total > 0.038 | a | `Kconst_gt`, `neg_zetaDeriv2_lt`, `log_two_pi_lt` | checked, the row sums to 294 |
| 5926-5938 | rational check of the table | a | `Sat21.table_15_1`, `term_le` | checked |
| 5942-5951 | F_n=Σσ₁(l)F_d^*, Hermite bases | a | `Fstar_eq`, `sum_H`, `sumS_H` | checked |
| 5959-5962 | finitely many d would give F_n/n ≤ C log 2n | a | `exists_odd_Fstar_pos'` | checked |
| 5967-5969 | two primitive orbits for odd n ≥ 5, 1 or 3 integral points | a | `exists_two_orbits`, `mcMullenWP` |  |
| 5978-5987 | choice of h,k,w,p; coprime widths | b | `Sq.lModels`, `IsModel` | checked, one class per prime |
| 5988-5995 | offsets of the five Weierstrass points | b | `isHalf_L`, `half_unique` | checked |
| 5999-6009 | excess (5/4π+η/8)4^m on an open box | b | `LShape.Inputs₄.open_excess`, `diagPersist` | checked |
| 6011-6032 | explicit search; decidable by quantifier elimination and enclosures of π | d | – | Lean has existence only (exists_seq, exists_liouville_pair); not needed for the theorem. By hand: equality is impossible as π is irrational |
| 6034-6040 | the point is Liouville; coefficient and 2^{−mδ}=o(1/m) | b | `exists_liouville_pair`, `Main.theorem_1_6` | checked |
| 6040-6042 | the excess is compatible with a quadratic limit | a | `Main.exact_constant_no_rate` |  |
| 6065-6071 | "converges at rate r", Φ_Q, Φ_Z | a | `Paper.lemma_15_13`, `ConvergesAtRate` | same definition |
| 6090-6100 | proof of the majorant | a | `Paper.lemma_15_12` | checked |
| 6111-6113 | scaling | a | `Paper.lemma_15_13` |  |
| 6131-6137 | core curve nonzero mod p; probability β | a | `nonempty_class`, `ncard_ker`, `card_nonzero` | checked |
| 6138-6151 | preimages of cylinders | b | `mon_core`, `count_coverOfClass`, `sameFam_up_of_hol_ne` |  |
| 6153-6178 | contraction with θ<1/p | a | `convergesAtRate_of_contraction` | checked |
| 6182-6186 | no rate r ⇒ limsup=∞ for every c | b | `theorem_1_7_i_of_inputs₄` |  |
| 6188-6220 | table for ρ | b | `Table.LShape_exists_excess` | checked |
| 6222-6230 | genus two, Φ_Q=Φ_X/8+O(R⁻²) | b | `lShapeUnfolds` | checked |
| 6232-6241 | product of primes, genus g, g−1 double zeros | b | `IsDZ.exists_cover`, `noPrescribedRate_cover` | checked |
| 6244-6246 | covers need not be unfoldings | d | – | remark |

**11. Theorem 1.10, saddle connections and generalized diagonals (version 20).** New in the paper: Section 1.2 (Theorem 1.10, Remark 1.11) and Section 14.4 (Lemma 14.5, Proposition 14.6, Example 14.7). *Lean:* `Main.theorem_1_10`, `Main.theorem_1_10_billiards`, `Main.diagonal_unfolding_identity`, `Main.csc_torus_one`, `Main.rectangle_generalized_diagonals`. Nothing earlier in the paper changes.

**12. Version 21.** The theorem on saddle connections stands directly after Remark 1.5, as Theorem 1.6, with Remark 1.7; the theorems after it move by two. New: (1.5), (1.6), Remark 1.7 (the two constants compared, with examples), the torsion tori in Example 14.7, Proposition 14.8. *Lean, with the new numbers:* `Main.theorem_1_6`, `Main.theorem_1_6_billiards`, `Main.constants_compared`, `Main.diagonals_per_family`, `Paper.torsion_constants`. Not in Lean: the constant `40/π²` of `H(2)` in Remark 1.7 (3), which is cited from [EMZ03, Example 14.7].
