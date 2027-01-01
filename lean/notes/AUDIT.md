<!-- Written on 27 Dec 2026 by a helper (an instance of the model) that had written none of the project, on the tree
aead8b6. File names were brought up to date afterwards, line numbers left out. Of the defects at the end, 4 and 5 are
repaired since (the systole axiom is a theorem, the comments are corrected). The compiled files A0 to A9 are not part of
the repository. Section 5 was added on 28 Dec 2026, from the report of another review, on the tree d0340c0,
and section 6 from the report of a third one, on the tree b635b97. -->

# Is anything degenerate? Audit of the tree at aead8b6 (round 21)

**Scope:** This is an AI-generated historical review, not an independent human mathematical audit. Its compilation claims refer to the earlier tree, not verification of this presentation snapshot.

**Theorem numbers in this note are those of versions 14 to 20**, also in the names `Main.theorem_1_…`: 1.6, 1.7, 1.8, 1.9 are 1.8, 1.9, 1.10, 1.11 in version 21 and in Lean now, 1.10 and Remark 1.11 are 1.6 and 1.7.

**No degeneracy found.** The constructed stratum is the real one (a finite level cover of a component of `H_1(κ)`),
the five statements that are now theorems are real mathematics, not weakened shells, and the main theorems on the
L-shaped example are about non-degenerate objects. What I found are limits of what is *said* in Lean and stale
comments, listed at the end.

Marks: **[compiled]** = a theorem I wrote and compiled against the tree (`A*.lean`, output in `A*.out`; no `sorry`), or
`#print axioms` run by me; **[read]** = I read the definition or proof; **[numeric]** = my own program, outside Lean.
Files without a path are in `lean/RationalBilliards/` (relative to the repository root). "No axiom" = only Lean's own three.
I relied on the compiled files of the tree. I recompiled 22 key files from their sources (definitions, axioms, the five proofs' last
files, `Main.lean`) without error, against the tree's compiled files for the rest; I did not rebuild the whole tree.

## 1. The constructed stratum

**a. As a set.** Fix a closed smooth surface `S₀` with marked points and orders `κ`. The space `Sp p₀ κ`
(Strata/C07_Space.lean) is *all* pairs (complex structure, holomorphic 1-form with zeros of the given orders at the
marked points), modulo isomorphisms that fix the marked points and act trivially on `H₁(S₀, Σ; ℤ/3)` (`Lev`, :48).
The stratum used is a connected component of it (`Cp`, Strata/C25_Components.lean), and its points of area one.
[read]
* Every structure on `S₀` is a point by definition; two points are the same surface if and only if a diffeomorphism that
  fixes the marked points carries one to the other. [compiled: `points`, A7; tree: `exists_dif`, Strata/LevelGroup.lean]
* The transformations of the level are finitely many (matrices mod 3). [compiled: `level_finite`, A7] So each surface
  occurs finitely often, and the points over it are one orbit of a finite group: the cover is finite and normal.
  [tree: `finite_deckGroup`, `deck_iff`, Strata/FiniteNormalCover.lean, 103; read]
* Every marked surface of area one, tori and regular marked points included, is a point of such a space:
  `Sat19.strataFacts` (Sec01_Theorems/SurfacesInStrata.lean), no axiom. [compiled: A0]
* Continuous paths of structures stay in one component. [compiled: `same_component`, A7]
* Not said in Lean: the space is built on the smooth surface of the given `Z`. That every surface of the same genus,
  orders and component appears in the *same* space needs the classification of compact surfaces, which is not there. No
  theorem uses it; each theorem is stated for every model that contains the given surface.

**b. Topology.** The topology is the finest one in which continuous families of structures are continuous
(Strata/C07_Space.lean). Hausdorff, second countable, locally compact are proved (Strata/C25_Components.lean, 59, 73). [read]
* The relative periods along an integral basis of `H₁(S₀, Σ; ℤ)` are a homeomorphism of a neighbourhood of every point
  onto a non-empty open set of `ℝ^(2(2g+m-1))`; for the L-shaped surface the dimension is 8. [compiled: `dim_H2`, A8;
  `exists_chart`, Strata/C07_Space.lean, read]
* No point is isolated, the space is infinite. [compiled: `no_isolated`, `orbit_infinite`, A1]
* The area-one locus is not compact, for every space of the class. [compiled: `not_compact`, A3]

**c. Measure.** For every constructed component with `2g+m-1 ≥ 3` there are a measure `vol` and a probability `ν` with:
`vol` *equals* Lebesgue measure in every period chart (integral basis, so lattice of covolume one); `vol{area ≤ 1}` is
finite; every non-empty open set has positive measure; `vol` is a constant times the cone over `ν`; the support of `ν`
is everything; every `SL(2,ℝ)`-orbit has `ν`-measure zero. [compiled: `masurVeech`, A2, no axiom]
Points have measure zero, for `ν` and for every invariant probability measure. [compiled: `point_null`, A1]

**d. Action.** By definition of the class, `B·x` is the surface with an affine homeomorphism of derivative `B` from `x`,
and in charts `B` acts on the pairs (Re, Im) of periods (`IsAffineHomeo`, Strata/AbelianStratum.lean; `isIntegralPeriodManifold`,
Strata/C21_PeriodManifold.lean). [read]
* Stabilizers are discrete, so orbits are immersed 3-manifolds. [compiled: `stabilizer_discrete`, A3]
* Not transitive on the area-one locus of `H(2)`. [compiled: `not_transitive`, A2] There are proper orbit closures
  [tree: Strata/ProperOrbitClosureCircles.lean, no axiom] and, with two of the cited theorems of [EMM15], dense orbits in every stratum of
  genus ≥ 2 whose marked points are all zeros. [compiled: `exists_dense`, A6]

**e. Verdict.** It is the real `H(κ)`: a finite normal level-three cover of a component, zeros labelled. The suspicion
(discrete/indiscrete, atomic or zero measure, single orbit, trivial cocycle) is refuted point by point.

## 2. The five statements that are now theorems

All five: no axiom. [compiled: A0, A8] "Lines" counts the files written for the proof; they also use older files.

**Finite Masur–Veech volume.** `Sat20.finiteVolume` (Strata/C35_Instances.lean): for each constructed component, Lebesgue
measure in integral period coordinates of `{area ≤ 1}` is finite. Literature (Masur 1982, Veech 1982): the same.
Difference: none that matters (zeros labelled, finite cover, one component at a time; marked regular points allowed). It gives no value.
Proof, Sat20Str* (about 3,500 lines): (1) points with periods in `(1/n)ℤ[i]`, scaled by `n`, are square-tiled surfaces with at most
`n²` squares; (2) a square-tiled surface is coded by separatrix data: lengths are a flow on a graph, plus a height and a
twist per cylinder; (3) this gives at most `K N^d` surfaces with `≤ N` squares, `d = 2g+m-1`; (4) at most `3^(d²)` points per
surface; (5) lattice points at most `K n^(2d)` for all `n`, hence finite volume. This is the known counting proof. [read; the exponent
is the sharp one, so nothing is hidden in the count]

**McMullen's theorem.** `Sq.mcMullenDistinct` (Sec15_LShape/McMullenClassification.lean): for odd `n ≥ 5`, two `SL(2,ℤ)`-orbits of *primitive*
`n`-square surfaces in `H(2)` with the same number of integral Weierstrass points are equal. Paper, tex 5967.
This is a **part** of the literature: only square-tiled, only odd `n ≥ 5`, only "the invariant separates". Not contained: other
discriminants, even `n`, and that both orbits exist. `Sq.mcMullenWP` adds that the invariant is 1 or 3. The paper needs no more.
Proof, about 2,300 lines (Sat20TopMcA–G): elementary moves on one- and two-cylinder diagrams bring every orbit to a normal form
`S2(1, n-a, …)`, then the parity of `a` decides, and `a` is reduced to 1 or 2.
Check: enumeration with the Lean definitions gives for n = 3, 4, 5, 6, 7 the primitive orbits (size, invariant) (3,1); (9,2);
(18,1),(9,3); (36,2); (54,1),(36,3), the known sizes. [numeric: veech_mcmullen.py]

**Veech's formula.** `Sq.veechAt` (Sec15_LShape/VeechFormula.lean), used as `Sq.veechFormula` (:265): for every square-tiled surface in
`H(2)`, every map `diag(s,1/s)` and every cusp of its orbit, #{primitive vectors mod ±, of that cusp, of length ≤ R}/R² → (3/π)·(cusp width)/|orbit|.
Paper, tex 5782. It is the asymptotic formula for square-tiled surfaces in `H(2)`, not for all lattice surfaces: a special case of Veech 1989.
Proof, about 1,800 lines (Sat20Top Cnt, Lim, Orb, Tri, Veech, Vol, Word): mixing of `a_t` on `SL(2,ℝ)/Δ` (finite covolume, Mautner), thin triangles, circle averages, then every
cusp has the same share per direction. By hand: the cusps together give (6/π²)·πR²/2 = (3/π)R², as they must. For n = 3 the two cusps give 1/π
and 2/π: counted 0.3182 and 0.6367 at R = 250, s = 1.3. Both orbits for n = 5 agree too. [numeric: numeric.out]

**Multiplicative ergodic theorem.** `Sat19Met.met : Ruelle79.METStatement` (Lyapunov/MultiplicativeErgodic.lean; statement Lyapunov/ErgodicTheoremStatement.lean):
for *every* probability space, invertible measure preserving map, dimension `m` and measurable `T : Ω → GL_m(ℝ)` with `log⁺‖T^{±1}‖`
integrable: the limit of `(T_n* T_n)^{1/2n}`, the exponents, the filtration, the measurable invariant splitting with
two-sided rates, constancy if ergodic. The cocycle is arbitrary, exponents may differ, ergodicity is not assumed. This is Ruelle's Theorems 1.6 and
3.1, invertible case. Differences: finite exponents (invertible matrices), no volume clause, the sample space in the lowest universe of Lean.
Proof, 3,600 lines (nine files Sat19Com*): Kingman's theorem for exterior powers; convergence of spectral projections (Ruelle, Prop. 1.3);
the backward cocycle; transversality by recurrence; splitting by oblique projections.
Example: for `T = diag(2,1/2)` over any such map the theorem yields exponents `log 2` and `-log 2`. [compiled: `met_example`, A4]

**Semicontinuity of the systole.** `Usc.upperSemicontinuous_sys` (Strata/SystoleSemicontinuous.lean): the statement of the axiom, with fewer
hypotheses, typechecked against it. [compiled: A8] In this commit the main theorems still use the *axiom*
(Axioms/External.lean); replacing it is possible. Proof, 1,550 lines: a saddle connection is a `C¹` path; on nearby
structures its period is near and non-zero; a path with non-zero period forces a saddle connection of nearly that length.

## 3. The main theorems on the L-shaped example

`theorem_1_4_lshape` (Main.lean), unfolded: for `0 < a, b < 1` let `Q(a,b)` be the six-sided L of the paper, scaled to area one.
There is `C > 0` with `N_Q(R)/R² → C`. `N_Q(R)` (Sec14_Billiards/Polygon.lean, Sec14_Billiards/Flow.lean) is the number of classes of unit-speed periodic billiard
trajectories that miss the vertices, two being equivalent under time shift, sliding inside a band of periodic trajectories,
and reversal, whose lengths are at most `R`. That is the paper's count (tex 139–155). [read]
* Not a zero count: `N_Q(R) → ∞`, and `cR² ≤ N_Q(R) ≤ c'R²` for large `R` with `c > 0`. [compiled: `growth`, A5]
* The statement determines the constant; a wrong constant would make it false. [compiled: `constant_unique`, A5] The general
  theorem (`theorem_1_4`, :223) also says which constant: `π c_cyl(μ)/(|G|² area)`, with `0 < c_cyl < ∞`.
* Independent test. I counted `N_Q(R)` by simulating trajectories from the definition, for two tables: it equals the sum of the ten
  diagonal counts at `R/2` exactly for R = 4, 6, …, 14 (Lemma 15.2). At R = 120 the ratio is 0.393 and 0.398; the value `5/(4π)` of Theorem 1.6 is
  0.398. [numeric: numeric.out] For the rectangle, `3/(8πab)` is proved without any axiom [compiled: A8] and is right by hand.

**The measure.** In 1.1 and 1.9, `μ` is the affine probability measure whose support is the orbit closure; it charges no point. [compiled: `point_null`, A1]
In 1.3 and 1.4, `μ_X` on the stratum charges no point either. [compiled: `muX_null`, A8]

**The spectrum in 1.9.** For a dense orbit in the component of `H(2)` of any L-shaped surface: the
cocycle has dimension 4 and the spectrum is `1 > λ > -λ > -1`, four different numbers. [compiled: `spectrum_dense`,
`spectrum_H2`, `hodge_dim`, A6; uses four of the cited axioms] Caution: for one *given* L the dimension is 4 or 2 (2 for instance for a square-tiled L, where the
theorem says only `1 > -1`). Lean does not say which L have a dense orbit.

**Theorem 1.8** is not about an empty set: `μ` itself satisfies the moment hypotheses. [compiled: `mu_satisfies`, A9]
**Theorem 1.3** gives `0 < c_cyl < ∞` and the exact mean `π c_cyl L²` for all `L`; for tori `3/π²`, for the rectangle `6/π²`. [read]
**Theorem 1.1**: limits of circle averages for all bounded continuous functions on a non-compact space; not trivial. [read]

## 4. Degenerate objects in the chain from the axioms

None found.
* The systole is not the infimum of an empty set and is positive at every point. [compiled: `sys_pos`, A7]
* `Fi17.no_zero_exponents` speaks of "return times"; if there were none, any number would be an exponent and the axiom would be
  false. Not so: recurrence is used and the exponents are unique. [tree: `Sat20.spectrum_unique`, Sec01_Theorems/HodgeNormExponents.lean; read]
* `EFW18.hull_balanced`, `shear_hull` quantify over marked covers; the fields tie them to the period charts, the
  action and the deck group. For Teichmüller curves the balanced space is 0 and they say nothing, as they should. [read]
* `SurfaceModel` has an optional extra family of loci (`own`, Strata/Moduli.lean) that could change the meaning of Theorem 1.8. In the constructed model
  it is empty, so the loci are those of [EMM15]. [compiled: `own_none`, A7]
* Dimension 0 appears once, as a separate trivial case of the ergodic theorem (`met_zero`), not used for a stratum. [read]

## 5. The space `M` (a later review, tree d0340c0)

The review was made by another instance of the model, which had not written these files. Compiled there; the first two are now theorems of the project (`Sat22M.dense_orbit_M`, `Sat22M.connectedSpace_M`, `Sat22M.one_dimension`, in `OrbitClosure/ConnectedOneDimension.lean`), the last two are not part of the repository:

* the orbit of every point of `M` over `X_0` is dense in `M`, and `M` is connected; [compiled]
* every branch of the orbit closure has the same dimension; [compiled]
* the measure `μ` on `M` has the hypotheses of Theorem 1.8 on `M`, for every family of heights, so this theorem is not about an empty set; [compiled]
* for the L of three equal squares the immersion of `M` is not onto the stratum. [compiled]

No defect of the definition of `M` was found. The two defects of middle weight were in Lemmas 8.8 and 10.2, in the order of the choices: data of the matching bins were
said to exist after `τ`. No theorem of the introduction uses these statements. Both are repaired (section 6).

## 6. Lemmas 15.14, 8.8 and others (a third review, tree b635b97)

The review was made by an instance of the model that had not written these files. No defect of high or middle weight was found. The files that were compiled for it are not part of the repository.

* **Lemma 15.14** (`Paper.lemma_15_14`) uses no axiom. [compiled] The cover is the right one: a loop lifts to a loop if and only if the class vanishes on it, and the count depends on the class only. [compiled]
  For the L-shaped surface and `p = 2` there are 16 classes, and all 15 nonzero ones have covers. [compiled] The identity (15.10) was compared with a count by a program outside Lean, for the L of three squares, all covers for
  `p = 2` (15) and `p = 3` (80), and seven values of `R`: it is exact. [numeric] The Lean count `N` itself was not evaluated on the L.
* **Lemma 8.8** (`Setting.lemma_8_8`): patch indices that depend on `τ` are no longer possible, and with such indices the older statement could be satisfied without content. [compiled]
* **Lemma 7.11** (`Setting.lemma_7_11_all`): the direction of time, the factor `e^j / b_j` and the planes agree with tex 2543–2557. [read] The rule determines `b`. [compiled]
* **Lemma 9.7** (`Setting.lemma_9_7`): the constants, the order of the choices, (9.3) and the last sentence agree with tex 3951–3990. [read] The set of visits in `Setting.lemma_9_7_incidence` is shown to be not empty only with nothing retained. [compiled]
  Whether the hypotheses (ii), (iii) hold for visits with retained hits was not checked.
* **Convention 7.1 in the cone**: round every point of the cone there is a chart as the statement asks. [compiled]

## 7. The statements on `M` in Sections 13 and 14, and others (a fourth review)

Again by an instance of the model that had not written them. No defect of high weight. Two of middle weight, both repaired: the statement on the charts of `M` did not say that the charts are linear in period coordinates (`Sat22M.orbifold_with_measure` says it now),
and `Paper.lemma_13_2_i_M` did not say that its surface is a triple cover of some surface (it does now). Proposition 14.1 on `M` was compiled with its hypothesis supplied by Theorem 1.1 on `M`; Lemma 3.3 and Proposition 5.3 (iii) were compiled in genus three with `n ≥ 1` and a kernel of positive dimension. [compiled]

## 8. `H(2)` is connected (a fifth review)

Again by an instance of the model that had not written it. No false or empty statement was found in `Paper.h2_connected` and `Paper.remark_1_5_4_H2`. [compiled] The first clause of `h2_connected` is part of the definition of a level cover; the content is the second (the docstring says so now).
The matching of a point with a surface is as strong as an isomorphism of translation surfaces. [compiled] The proof does not start from a special component. [read] A program outside Lean confirmed for 3 to 7 squares that every primitive orbit contains an L-shaped surface. [numeric]
`Paper.h2_path` was added after the review.

## 9. A review from outside, and the repairs (28 December 2026)

The state 7b98a47 was built and its statements, definitions and axioms were reviewed by a model of another company (ChatGPT). It found no contradiction, no hidden axiom and no false theorem. Its findings were compared with the code and the paper:

* **`AffineNear` was too weak** (tex 5222–5225): right. The neighbourhood in the level cover could contain a part of another sheet, and a density with a jump passed. Repaired: every neighbourhood of every point over `z`; `Checks/AffineNearSmallNeighbourhoods` excludes such measures.
* **`Sat22M.orbifold_with_measure` used a chart at a point not said to be in its domain**: right. Repaired; `Sat22M.orbifold_atlas` has the transition maps too.
* **Remark 1.5 (4) said only that `N_{X_Q} − 2 N_X` is bounded**: right. Repaired: every cylinder is cut into two, `N_{X_Q}(L) = 2 N_X(L)`.
* **`exists_heights` did not say "bounded on compact sets"**: right. Repaired. The hypothesis of Theorem 1.8 has never asked it, which makes that theorem stronger.
* **The axiom on heights was stated with numbered zeros**: right, the source has none. Repaired: axioms 1, 2 and 4 are on the stratum of the paper. Axioms 3 and 5 are not; the README says so. The reading of "affine" and the cone measure are disclosed there as well.
* **Slits that meet**: the convention is the author's decision; the paper has to state it, with numbers in `PAPER.md`, item 7.
* Small ones: the side of a table may be stored in either direction in `remark_1_5_1`; `remark_1_5_4_constant` and `exact_constant_no_rate` have all properties of the table of Theorem 1.6; axiom 7 counts vectors; the class of level covers does not fix the level.

The repairs were reviewed by an instance of the model that had not written them: nothing false or empty was found. [compiled in part]

## Addition to section 3

After the audit above, defect 2 is partly answered: near every L-shaped surface, for all side lengths outside countable sets, the orbit is dense in its component of `H(2)`
(`Generic.exists_generic`, `Sec01_Theorems/LSurfacesGeneric.lean`), so that the spectrum there has 4 numbers. For dense orbits in general this is `Paper.theorem_1_9_of_component` (`Statements/Sec01_SimplicityOfComponents.lean`): `2g` different numbers.

## Defects

1. (low, wording) McMullen, Veech: the names promise more than the statements. A summary should say "the part for
   square-tiled surfaces of odd degree ≥ 5 in `H(2)`" and "for square-tiled surfaces in `H(2)`".
2. (low) Theorem 1.9 for a *given* L-shaped surface does not say whether the spectrum has 2 or 4 numbers.
3. (low) "All surfaces of type (g, κ) in one space" is not stated (classification of surfaces); see 1a.
4. (low) The systole axiom is still used by the main theorems although its proof exists.
5. (comments only) Out of date: Strata/AbelianStratum.lean ("For `g ≥ 2` no instance is constructed"), Axioms/External.lean and 291 ("no stratum is
   constructed", "does not construct the stratum"), Strata/C25_Components.lean, 301, 366 ("the one field that is not constructed"). A reader who trusts these comes to the very suspicion audited here.

## Not checked

* I did not rebuild the whole tree (98 of its 1,218 sources carry a later date than their compiled files, most likely from the
  checkout; the ones among my 22 recompiled without error) and did not re-read the 466,000 lines behind the main theorems; I read statements, definitions and the outlines of the five proofs.
* Consistency and truth of the cited axioms beyond the points in section 4; literature quoted from memory and from the docstrings, no source opened.
* Theorem 1.7 and the case of tori in the level structure were not looked at separately.
