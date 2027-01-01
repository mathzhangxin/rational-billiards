# What is not in Lean in full strength

Every numbered statement and every numbered display of the paper (version 14) that Lean does not have in the full strength of the paper, what is missing, and an estimate of the work.
Everything not listed here is in Lean as in the paper, by the table [`MAP.md`](MAP.md). The comparison was made by reading. "Used": whether a theorem of the introduction depends on the
missing part. **The answer is no in every row**: the theorems of `Main.lean` are proved without a hypothesis, so nothing that is missing here is missing in their proofs.

Work: *tiny* under 50 lines of Lean, *small* 50 to 200, *medium* 200 to 1,000, *large* more. The estimates are guesses, not measured.

## 1. Something of the statement is missing

| paper | tex | what Lean has | what is missing | work |
|---|---|---|---|---|
| almost every surface | 308–312 | for almost every surface of a component `μ_X` is the Masur–Veech measure, for every stratum, with regular marked points and tori, and with or without names of the marked points (`Paper.almost_every_surface` (`Statements/Sec01_AlmostEverySurface.lean:41`), `Paper.almost_every_surface_unlabelled` (`Statements/Sec01_AlmostEverySurfaceUnlabelled.lean:66`)); the ergodicity is deduced from the axioms, not cited | that `c_cyl(μ_X)` is the constant computed in [EMZ03]: the formulas of [EMZ03] | large |
| the space `M` as an orbifold | 225–228, 749–756 | `M`, its proper immersion, and Theorems 1.1, 1.2, 1.10, 1.11 on it (`Sat22M.main` (`OrbitClosure/Theorems.lean:260`), `Sat22M.theorem_1_11_M` (`OrbitClosure/Exponents.lean:162`)); `M` is connected and has one dimension (`Sat22M.connectedSpace_M` (`OrbitClosure/ConnectedOneDimension.lean:50`), `Sat22M.one_dimension` (`OrbitClosure/ConnectedOneDimension.lean:86`)); near every point it is the quotient of an open set of the area-one locus by a finite linear group, and there `μ` is a constant multiple of Lebesgue measure of the cone (`Sat22M.orbifold_with_measure` (`OrbitClosure/MeasureInOrbifoldCharts.lean:313`)) | that the stratum itself is an orbifold with an atlas, and the immersion one between the two atlases. The changes of charts of `M` are linear and preserve `Ω`, and `c·\|Δ\| = c'·\|Δ'\|·det(L)²` for the constants (`Sat22M.orbifold_atlas` (`OrbitClosure/OrbifoldAtlas.lean:445`)); that `det(L) = ±1` is not said | medium |

## 2. Small differences in lemmas of Sections 8 to 11

These lemmas are stated for the points of a stratum in the words of the paper. Small differences are left; none makes a statement empty.

| paper | tex | difference | work |
|---|---|---|---|
| Lemmas 8.2, 8.7 | 2975, 3300 | the cubes are cut into `(N+1)^p` cells, not `N^p` | – |
| Lemma 8.2 | 2975 | the depths `W_j` of the matching are said to exist, with a bounded difference from `-log D_j` on compact sets; they are not given by a formula. The paper takes a flat norm on `F/G`, and in Lean this choice is inside the plaque labels | – |
| Lemma 8.5 | 3213 | the retained sources, the patches and the bound of the widths are said to exist, the patches before the widths; the constant depends on the loss. Nothing is retained at finitely many early visits, which costs nothing in the average (the paper: "at late visits", tex 3179, 3207–3210) | – |
| Lemmas 8.8, 10.2, 11.6 | 3333, 4333, 4817 | the loss is fixed first, so the patches may depend on it; the paper chooses the patches before `τ`, as Lean does, and does not say how they depend on the loss. The retained sources are said to exist | – |
| Lemma 9.7 | 3951 | the bounds (ii), (iii) on the number of messages are hypotheses, as in the paper; (i) is proved at the stages (`Setting.lemma_9_7_incidence` (`Statements/Sec09_Lemma97_Stratum.lean:315`)). That the forecasts give (ii) and (iii) at a stage is proved inside the proofs of Propositions 9.8, 10.3, 11.1 and is not a separate statement. `B ≥ 0` is asked, `ah > log 2` is not | medium |

Lemmas 8.8, 10.2, 11.6 have the standing assumption of their case (discrete, mixed, relative), which Propositions 9.8, 10.3, 11.1 refute in the end: so they speak of no measure on a stratum. The same holds for the lemmas of Section 7 on exceptional labels (7.3, 7.5, 7.6, 7.17): by Theorem 1.10 almost no label is exceptional (`Setting.Initial.ae_not_exceptional` (`Statements/Sec02_NoExceptionalLabel.lean:111`)). The paper argues in the same way, by contradiction.

## 3. Read on the level cover

The paper regards `M` as a space over the stratum without numbers and computes on a finite cover (tex 752–754). Lean states Sections 2 to 12 on this cover. The mathematics is the same.

| paper | tex | on the level cover | work |
|---|---|---|---|
| Sections 2 to 12 | 752 | the statements `Setting.…`. Their loci are those of the paper, for the stratum without numbers, or the family that the setting carries. For every orbit closure there is a setting whose loci are exactly those of the paper (`Setting.exists_unlabelled` (`Statements/Sec02_LociUnlabelledZeros.lean:145`)), and for it the hypothesis on `ν` is that of the paper (`Setting.initial_unlabelled_iff` (`Statements/Sec02_LociUnlabelledZeros.lean:98`)). `Main.theorem_1_10` has the loci of the paper only | none |

## 4. The form that the proof uses

Here the statement of the paper is a rule or a definition for the reader, or an estimate inside a proof, and Lean has the consequence or the coding that the proof needs. A statement closer to the words of the paper would be new text without use.

| paper | tex | Lean form | work |
|---|---|---|---|
| (7.4), Definition 7.10 (plaque label) | 2510, 2517 | component, base point of the plaque and label; the other entries are functions of these (`GeomAtlas.AtlasData.toLabelAtlasL`) | small |
| (7.9), (7.10) | 2757, 2768 | the bound of the transport between compact sets; the lifts on the sheets of a finite atlas | small |
| (8.5), (8.8) | 3074, 3145 | the estimates in the coordinates of the stage | small each |

## 5. Other unnumbered statements of the introduction, and Remark 13.5

| tex | claim | work |
|---|---|---|
| 508–516 | comparison of Theorem 1.11 with the theorems of [AV07], [BDGGS21], [Ha25]. That `V_a` is the whole Hodge bundle for a component of a stratum is proved (`Paper.hodge_bundle_of_component` (`Statements/Sec01_SimplicityOfComponents.lean:178`)) | – |
| 239–243, 310–312, 353, 417 | statements about other papers | – |
| 635–650 | Table 1.1, a summary of the bounds of Sections 9 to 11; the bounds are proved there | – |
| 5268 | Remark 13.5, a comment | – |

## 6. Displays without a number

These and the claims in running text (387 in all) were gone through once, by reading: [`PAPER.md`](PAPER.md) has the table. 107 are statements in Lean, 256 are inside Lean proofs in some form, 15 are not needed because Lean goes another way, 9 are nowhere (remarks, the search of tex 6011–6032 as an algorithm, the monodromy of tex 802–804, and the like). No theorem depends on these 9.
