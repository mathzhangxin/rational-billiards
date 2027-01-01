# A Lean 4 formalization of *Expanding circles and periodic families in rational billiards*

This directory contains a Lean 4 formalization using Mathlib. The statements are in [`RationalBilliards/Main.lean`](RationalBilliards/Main.lean).


* **The theorems have no hypothesis other than those of the paper.** The space `M` of the paper, the source of the immersion of the orbit closure into the stratum, is
  constructed in [`OrbitClosure`](RationalBilliards/OrbitClosure/Theorems.lean), with Theorems 1.1, 1.2, 1.10 and 1.11 on it (`Sat22M.main`, `Sat22M.theorem_1_11_M`).
* **They use 12 axioms.** Each is a theorem of another paper, which the paper cites. They are listed below with their sources.
  Everything else is proved, down to Mathlib.
* **No mathematician has checked this yet**: neither that the Lean statements say what the paper says, nor that the axioms say what their sources say.
  Lean checks the proofs only.
* **Build status:** the source README reports a full build (Lean 4.37.0, no error, no `sorry`); see "How to build" below to reproduce it.*

| to read | what it is |
|---|---|
| 1. [`RationalBilliards/Main.lean`](RationalBilliards/Main.lean) | the theorems; its head explains how the objects are read, its end lists the axioms of each theorem |
| 2. [`notes/TRUST.md`](notes/TRUST.md) | all definitions on which the statements of `Main.lean` and the statements on `M` depend, each in a few words, and the places where care is needed |
| 3. [`notes/LEDGER.md`](notes/LEDGER.md) | what has to be trusted in short, and how each axiom reads its source |
| 4. [`notes/MAP.md`](notes/MAP.md) | the paper statement by statement, with the Lean theorem of each |
| 5. [`notes/GAPS.md`](notes/GAPS.md) | what is not in Lean, or only in a weaker form |
| [`notes/PAPER.md`](notes/PAPER.md) | unreviewed notes on paper wording and unnumbered claims, with their place in Lean |
| 6. [`notes/AUDIT.md`](notes/AUDIT.md) | an AI-assisted review of whether the strata, their measure and the classical theorems proved here are the real ones, not degenerate models |

## What is proved

A name without a prefix is in the namespace `RationalBilliards.Main`, in the file `Main.lean`; `Sat22M.` is in the folder `OrbitClosure`, `Paper.` in `Statements`. The column "axioms" gives the numbers of the next table, as `#print axioms` shows them,
besides the three axioms of Lean's logic (`propext`, `Classical.choice`, `Quot.sound`).

| paper | tex | Lean | axioms |
|---|---|---|---|
| Theorem 1.1, circle averages converge to the measure of the orbit closure, along all times | 230 | `theorem_1_1` | 1–6, 9–11 |
| Corollary 1.2, the same for arcs | 246 | `corollary_1_2` | 1–6, 9–11 |
| the measure `μ_X`: existence, uniqueness, support, circle limit | 266 | `measure_muX` | 1–6, 9–11 |
| Theorem 1.3, `N_X(L) ~ π c_cyl(μ_X) L²` for every marked translation surface, and (1.2) | 294 | `theorem_1_3` | 1–11 |
| `μ_X` and Theorem 1.3 on the stratum whose marked points have no numbers | 266, 294 | `muX_unlabelled`; with "affine in period coordinates": `Paper.muX_unlabelled` | 1–11 |
| for almost every surface of a component `μ_X` is the Masur–Veech measure | 308 | `Paper.almost_every_surface`; without numbers of the marked points: `Paper.almost_every_surface_unlabelled` | 1–6, 9–11 |
| Theorem 1.4, `N_Q(R) ~ C_Q R²` for every rational polygonal domain, slits and holes allowed | 324 | `theorem_1_4` | 1–11 |
| (1.3), the unfolding identity | 333 | `unfolding_identity` | none |
| Remark 1.5 (1) and (2) | 345 | `remark_1_5_1`, `remark_1_5_2` | none; 1–11 |
| Remark 1.5 (3), the rectangle: `C_Q = 3/(8πab)` | 360 | `rectangle_asymptotic`, `remark_1_5_3` | none for the count alone; 1–11 |
| Remark 1.5 (4), the L-shaped tables; the five regular points cut every cylinder into two | 365 | `remark_1_5_4`, `remark_1_5_4_constant`; `Paper.cylinders_cut_in_two` | 1–11; 1–12; none |
| Remark 1.5 (4), last sentence: `10/π²` is the constant of the stratum `H(2)` | 370 | `Paper.remark_1_5_4_H2` | 1–12 |
| `H(2)` is connected (behind the words "the stratum `H(2)`") | 370 | `Paper.h2_connected`, `Paper.h2_path` | none |
| Theorem 1.6 (i), `N^sc_X(L) ~ π c_sc(μ_X) L²` for the saddle connections of every marked translation surface, and the mean formula | v21 | `theorem_1_6`; without numbers of the marked points: `Sat21.saddle_connections_unlabelled` | 1–7, 9–11 |
| Theorem 1.6 (ii), `D_Q(R) ~ π c_sc(μ_{X_Q}) / (\|G_Q\|² area(Q)) R²` for the generalized diagonals of every rational polygonal domain | v21 | `theorem_1_6_billiards` | 1–7, 9–11 |
| Proposition 14.6, the unfolding identity for generalized diagonals | v21 | `diagonal_unfolding_identity` | none |
| Remark 1.7: `c_sc = 3/π²` for a torus with one marked point; the rectangle, `D_Q(R) ~ 3/(πab) R²`, `c_sc = 48/π²` | v21 | `csc_torus_one`; `rectangle_generalized_diagonals` | none; 1–7, 9–11 |
| Proposition 14.8 and (1.5): `c_cyl(μ_X) ≤ c_sc(μ_X)`, with equality only for a torus with one marked point | v21 | `constants_compared`; without the constants, `N_X(L) ≤ N^sc_X(L)`: `Sat19.MarkedSurface.N_le_Nsc` | 1–11; none |
| (1.6): `D_Q(R)/N_Q(R) → c_sc(μ_{X_Q})/c_cyl(μ_{X_Q}) > 1` | v21 | `diagonals_per_family` | 1–11 |
| Remark 1.7 (2), Example 14.7: the torus marked at its points of order dividing `n`: `3n/π²` and `3n⁴/π²` | v21 | `Paper.torsion_constants` | 1–11 |
| Theorem 1.8, no power saving | 400 | `theorem_1_8` | 12 |
| after Theorem 1.8, a table with `N_Q(R) ~ 5/(4π) R²` and an error above `R²/log₂ R` | 414 | `exact_constant_no_rate` | 1–12 |
| Theorem 1.9 (i), (ii), no prescribed rate | 432 | `theorem_1_9` | 12 |
| Theorem 15.11, the same with one table for all genera | 6052 | `theorem_15_11`; with its last sentence in full: `Paper.theorem_15_11` | 12 |
| the heights `f_N` of Theorem 1.10 exist, bounded on compact sets that miss `N` | 461 | `exists_heights` | 1, 5 |
| Theorem 1.10, the backward moment criterion | 471 | `theorem_1_10` | 1–6, 9–11 |
| Theorem 1.11, simplicity of the spectrum | 499 | `theorem_1_11` | 9, 10 |
| for a component of a stratum `V_a` is the whole Hodge bundle; Theorem 1.11 there, with `2g` exponents | 507 | `Paper.hodge_bundle_of_component`; `Paper.theorem_1_11_of_component` | 4, 5; 4, 5, 9, 10 |
| the space `M`: its proper immersion, uniqueness, linear charts | 227, 749 | `Sat22M.space`, `Sat22M.space_unique`, `Sat22M.orbifold` | 5 |
| `M` is connected and has one dimension | 225, 768 | `Sat22M.connectedSpace_M`, `Sat22M.one_dimension` | 5 |
| the measure `μ` on `M`; in linear charts it is a constant multiple of Lebesgue measure of the cone | 225 | `Sat22M.measure`; `Sat22M.orbifold_with_measure`; with linear transition maps: `Sat22M.orbifold_atlas` | none |
| Theorems 1.1, 1.2, 1.10 on `M`, together with the properties of `M` and of `μ` | 230, 246, 471 | `Sat22M.main` | 1–6, 9–11 |
| Theorem 1.11 on `M` | 499 | `Sat22M.theorem_1_11_M` | 9, 10 |
| Theorems 1.1 and 1.3 for an explicit surface of `H(2)` | – | `lshape_surface` | 1–11 |

The counts `N_Q(R)`, `N_X(L)` are numbers of elements of finite sets; Theorems 1.3, 1.4, 1.8, 1.9, 15.11 and the unfolding identity say so.
`Sat22M.main` does not contain the linear charts, the uniqueness, the connectedness and the dimension of `M`, nor the form of `μ` in the charts; these are the separate statements of the table.
The numbered statements of Sections 2 to 15 are in the folder `Statements`; `notes/MAP.md` points to them. Lemmas 13.1, 13.2 and Proposition 14.1 are there also on the space `M` (names that end in `_M`),
and Lemma 15.14 for every translation surface of genus at least two (`Paper.lemma_15_14`, no axiom).

## The axioms

Each docstring quotes the source word for word and says how it is read. The quotations were compared with the arXiv versions, not with the journals.
"Paper" is where the paper uses the statement; tex 729–737 is its own list of the results that it takes from the literature.

| # | Lean | source | what it says | paper |
|---|---|---|---|---|
| 1 | `EMM15.Stratum.exists_height` (`Axioms/External.lean:444`) | [EMM15, Proposition 2.13] | every affine invariant submanifold, and `∅`, has a height function | tex 463: "let `f_N` be the height function of [EMM15, Proposition 2.13]"; Lemmas 2.1, 2.3, 4.2, Theorem 1.1 |
| 2 | `EM18.Stratum.P_invariant_SL2_invariant` (`Axioms/External.lean:453`) | [EM18], in the form [EMM15, Theorem 1.3] | a probability measure invariant under the triangular group is `SL(2, ℝ)`-invariant | tex 732: "[EM18], in the form [EMM15, Theorem 1.3]"; tex 927: "Apply [EMM15, Theorem 1.3] to the ergodic components"; Lemma 2.3 |
| 3 | `EM18.Stratum.ergodic_P_invariant_affine` (`Axioms/External.lean:464`) | [EM18], in the form [EMM15, Theorem 1.3] | an ergodic one is affine | as 2 |
| 4 | `EMM15.Stratum.countable_affine_submanifolds` (`Axioms/External.lean:470`) | [EMM15, Proposition 2.16] | the affine invariant submanifolds of a stratum are countably many | tex 730: "countability theorems of [EMM15, … Propositions 2.13 and 2.16]"; tex 466: "the (countably many) affine invariant manifolds"; Lemma 2.3 |
| 5 | `EMM15.Stratum.orbit_closure_affine` (`Axioms/External.lean:476`) | [EMM15, Theorem 2.1] | orbit closures are affine invariant submanifolds | tex 225: "By [EMM15, Theorem 2.1] the closure `M` is an affine invariant manifold" |
| 6 | `NRW20.systole_circle_moment` (`Axioms/External.lean:502`) | [NRW20, Theorem 2.3] | the circle averages of `sys^{-α}`, `1 ≤ α < 2`, are bounded, uniformly on compact sets | tex 945: "By [NRW20, Theorem 2.3] the circle measures have uniformly bounded inverse systole moment"; 5416 |
| 7 | `NRW20.saddle_count_bound` (`Axioms/ExternalCited.lean:76`) | [NRW20, Theorem 2.2] ([EM01]) | the number of vectors (holonomies) of saddle connections of length at most `R` is at most `C sys^{-α}`, `α > 1`; two saddle connections with one vector count once | tex 5416: "Theorems 2.2 and 2.3 of [NRW20] give a bound"; Proposition 14.1 |
| 8 | `Vo03.exists_closed_geodesic` (`Axioms/ExternalCited.lean:90`) | [Vo03, Theorem 1.3] | every translation surface has a periodic cylinder | tex 5436: "the existence of a periodic cylinder on every compact translation surface"; Proposition 14.1 |
| 9 | `Fi17.no_zero_exponents` (`Axioms/ExternalCited.lean:125`) | [Fi17, Corollary 1.3 (i)] in arXiv v2 | no exponent on the absolute part of the tangent bundle is zero | tex 1038: "There are no zero exponents on `V_a`, by [Fi17, Corollary 1.7]"; 803 |
| 10 | `EFW18.hull_balanced` (`Axioms/ExternalCited.lean:163`) | [EFW18, Definition 2.2, Theorem 1.2 (1)] | the algebraic hull on the balanced space `B` is the symplectic group, in the form that is used | tex 1034: "The `G`-algebraic hull on `B` is `Sp(B)`"; Lemmas 3.4, 4.1 |
| 11 | `EFW18.shear_hull` (`Axioms/ExternalCited.lean:189`) | [EFW18, Definition 2.2, Theorem 1.2 (1)] | the relative hull contains the shears `v ↦ v + f(π v)`, in the form that is used | tex 4556: "By [EFW18, Definition 2.2 and Theorem 1.2(1)], its stabilizer contains every shear"; Lemma 11.2 |
| 12 | `AEZ16.weak_asymptotic_diagonals` (`Axioms/External.lean:536`) | [AEZ16, Theorem 1.7 (ii)] | the weak asymptotics `1/(2π)` of the generalized diagonals of an L-shaped table | tex 5692; part (i) of Theorem 1.8 |

* Axioms 10 and 11 are consequences of the source in the form in which the proofs use them, not transcriptions.
* Axioms 1, 2 and 4 are on the stratum of the paper, whose zeros have no names (`Sat21.UStr`), as in the source. **Axioms 3 and 5 are on the stratum with numbered zeros**, a finite cover of it.
  The source does not number the zeros. To deduce 3 and 5 from the statement without numbers one has to know that a renaming carries an affine measure to an affine one; this is not in Lean.
* "Affine measure" ([EMM15, Definition 1.1]) is read as: the image of an *ergodic* affine measure on the finite level cover. That such a lift exists is more than the words of the definition; it is the theorem of Eskin and Mirzakhani
  applied to the finite cover, as the paper does (tex 752–756, 985–990). The cone over a measure of area one is taken with the density `n r^(n-1) dr` of Lebesgue measure, `n` the real dimension; [EMM15] writes `da`.
* Axioms 1 to 11 are stated for every space with the properties listed in the class `IsAbelianStratum` (genus at least two, all orders at least one).
  The strata constructed here have these properties; the axioms would also apply to another space that has them.
* The paper uses one more fact without a reference: the systole is upper semicontinuous (tex 953). It is a theorem here,
  `Background.upperSemicontinuous_sys` (`Axioms/External.lean:512`), proved in `Strata/SystoleSemicontinuous.lean`.

## How the objects of the paper are read

* **Surface.** `MarkedSurface` (`Sec01_Theorems/MarkedSurfaces.lean:50`): a compact connected surface with a complex structure and a holomorphic form of area one, and *numbered* marked points
  that contain all the zeros. A regular marked point has order 0. The surface `X_0` of Theorem 1.1 is one whose marked points are all zeros.
* **Level cover.** `StratumPt` (`Sec01_Theorems/MarkedSurfaces.lean:96`): a finite normal cover of a component of the stratum with numbered zeros, a manifold with period
  coordinates, and a point of it. Every marked surface is such a point (`Sat19.strataFacts` (`Sec01_Theorems/SurfacesInStrata.lean:116`), proved, without axiom); each theorem says this, and holds for every such cover.
* **Stratum.** `Sat21.UStr` (`Strata/StratumWithoutNames.lean:49`) is the stratum `H₁(κ)` of the paper: surfaces up to isomorphisms that may permute the zeros (tex 219–222).
  Theorems 1.1, 1.2 and 1.10 are stated there. The measure `μ_X` and Theorems 1.3 and 1.4 are stated first on the stratum with *numbered* marked points; `muX_unlabelled` says that
  forgetting the numbers changes nothing in Theorem 1.3, and `Paper.muX_unlabelled` that the image of `μ_X` has all the properties of `μ_X`.
* **`M`**, "the source of its proper immersion into the stratum" (tex 227). It is constructed as the space of the branches of the orbit closure at the points of the stratum, `Sat22M.MSp` (`OrbitClosure/Theorems.lean:71`). A branch at a point
  (`Sat22M.IsBranch` (`OrbitClosure/Branches.lean:60`)) is the germ of a maximal linear subspace, in a period chart, that lies in the orbit closure ([EMM15, Definition 1.1]).
  `Sat22M.main` (`OrbitClosure/Theorems.lean:260`) says: the immersion is proper with the orbit closure as image; the image of a small neighbourhood of a point of `M` is a branch, and every branch at a point of the stratum belongs to exactly one point of `M`;
  exactly one measure on `M` has the image `μ`; Theorems 1.1, 1.2 and 1.10 hold on `M`. Theorem 1.11 on `M` is `Sat22M.theorem_1_11_M` (`OrbitClosure/Exponents.lean:162`).
  `Sat22M.space_unique` (`OrbitClosure/Theorems.lean:140`): a space with a proper map to the stratum whose local images are the branches of the orbit closure, each of them exactly once, is `M`; all of this is needed: a proper map with the right image does not suffice in general.
  `M` is connected (`Sat22M.connectedSpace_M` (`OrbitClosure/ConnectedOneDimension.lean:50`)) and all branches have one dimension. `Sat22M.orbifold_with_measure` (`OrbitClosure/MeasureInOrbifoldCharts.lean:313`): near every point
  `M` is the quotient of an open set of the area-one locus of a linear space by a finite linear group, and there `μ` is a constant multiple of Lebesgue measure of the cone. `Sat22M.orbifold_atlas` (`OrbitClosure/OrbifoldAtlas.lean:445`): the changes between these charts are linear and preserve `Ω`, and the constants of two charts are compared.
  In `Main.lean` the statements on `M` are for **every** space `N` with continuous equivariant maps `M̃/Γ → N → H₁(κ)` (`Sat21.Source`), where `M̃/Γ` is the source of the immersion over the level cover; `M` is one of them (`Sat22M.source`).
* **Loci and heights in Theorem 1.10.** The loci are `∅` and the closures of `SL(2, ℝ)`-orbits in the stratum. The heights `f_N` are any functions with the properties of Lemma 2.1; `exists_heights` says that there are some.
* **Tables.** `Table` (`Sec14_Billiards/Polygon.lean:33`) is an open set of the plane with a finite list of sides; `IsPolygonalDomain` (`Sec14_Billiards/Polygon.lean:44`): bounded, connected, the frontier is the union of the sides, and
  distinct sides meet only at end points. A slit is a side with the domain on both banks. The billiard flow is an explicit piecewise map; a trajectory ends at a vertex, that is, at an end point of a side.
* **Slits that meet.** If a slit ends in the interior of another slit, the common point is a vertex on *both* banks of the other slit: this one is cut into two sides there, and a trajectory that comes from the far side stops too.
  This is the convention chosen by the author. The constant `C_Q` depends on it. The paper does not state it: tex 5532–5541 cuts the segments at their intersections and counts "boundary junctions" among the obstacles,
  but adds that "no new absorbing points are inserted in open reflecting sides"; tex 345–350 says nothing about it. A sentence there would settle it.
* **`N_Q(R)`, `N_X(L)`** count periodic families and cylinders once, without orientation, by primitive length. "`limsup = ∞`" is "not bounded for large `R`".
* **`N^sc_X(L)`, `D_Q(R)`** (Theorem 1.6): a saddle connection is a straight segment between marked points, regular ones allowed, with none inside; it counts once, without orientation, and different ones with the same holonomy count separately.
  A generalized diagonal is a trajectory from a vertex to a vertex that meets none in between, without orientation; the sides of `Q` are not counted (`Table.diagonalCount` (`Sec14_Billiards/GeneralizedDiagonals.lean:124`)).
* **Lyapunov exponents** (Theorem 1.11): one list `1 > λ₁ > … > -λ₁ > -1` of `dim V_a` numbers. They are the growth rates in period charts along the returns of the geodesic, with a full flag of the tangent space
  (`SimpleWith` (`Sec01_Theorems/ExponentsOneList.lean:214`)); and, for almost every point, the growth rates of the Hodge norm: every nonzero class of `V_a` grows at one of them, and each of them occurs.

## The folders

A file is named after what it proves. All paths are in `RationalBilliards/`.

| folder | contents |
|---|---|
| `Main.lean` | the theorems of the introduction |
| `Statements` | the numbered statements of Sections 2 to 15 in the words of the paper, and some of the introduction (`Sec01_…`) |
| `Checks` | small theorems that test the definitions: Theorem 1.4 written with notions of Mathlib only, four explicit tables, the cylinders of a torus, an explicit surface with a proper orbit closure, an orbit closure in `H(2)` for which the parts of Sections 5 to 11 that need `dim B ≥ 2` are about something, one in genus three with relative directions, and others. No other theorem depends on them |
| `Axioms` | the cited theorems |
| `Sec01_Theorems` | the assembly of the main theorems; marked surfaces, the stratum without numbers, `μ_X`, the surface `X_Q` |
| `Sec02_Criterion` … `Sec12_Closing` | the proof of Theorem 1.10, one folder for each section of the paper |
| `Sec13_MarkedPoints`, `Sec14_Billiards`, `Sec15_LShape` | the triple cover; cylinders, billiards and the unfolding; the L-shaped tables |
| `OrbitClosure` | the space `M` of the paper, and Theorems 1.1, 1.2, 1.10, 1.11 on it |
| `Strata` | the strata: their definition, their construction, translation surfaces, the systole |
| `MarkedCover` | the marked cover of an orbit closure |
| `Hodge` | harmonic forms, the Hodge norm, the subspace `V_a` under the Hodge star |
| `Lyapunov` | the multiplicative ergodic theorem, the exponents |
| `Basic` | general analysis, measure theory, linear algebra |

The folders are for the reader; they are not layers, and files of different folders import each other. Names of theorems often begin with a prefix such as `Sat19.` or `Sat21.`.
These are namespaces without a meaning; they are not names of files.

## Lean and the paper: differences in what is proved

Proved in Lean, cited or used as known in the paper:

* strata: a finite normal level cover with period coordinates, the actions, the area, and the finite volume of Masur and Veech, `Sat19.strataFacts` (`Sec01_Theorems/SurfacesInStrata.lean:116`);
* the upper semicontinuity of the systole (tex 953), `Usc.upperSemicontinuous_sys` (`Strata/SystoleSemicontinuous.lean:1545`);
* Veech's orbit formula for square-tiled surfaces (tex 5782), `Sq.veechFormula` (`Sec15_LShape/VeechFormula.lean:261`);
* the part of McMullen's classification of the square-tiled surfaces of `H(2)` that is used (tex 5967), `Sq.mcMullenDistinct` (`Sec15_LShape/McMullenClassification.lean:296`);
* the multiplicative ergodic theorem, `Sat19Met.met` (`Lyapunov/MultiplicativeErgodic.lean:476`);
* [Fi16a, Theorem 1.3], the Hodge star preserves the tangent bundle (tex 802), `Sat19St.star_flat` (`Hodge/StarFlat.lean:248`), from axiom 9;
* the uniqueness of the affine measure of an orbit closure (tex 226), `Sat15.affineUnique` (`MarkedCover/DeckGroups.lean:197`);
* the energy bound of the Hodge norm (tex 809) and its strict form, `Sat11Top.HarmData.forni` (`Hodge/ForniBound.lean:119`), `Sat11Top.HarmData.strict` (`Hodge/ForniBound.lean:139`).

In the paper, not in Lean (the full list is [`notes/GAPS.md`](notes/GAPS.md)):

* that `c_cyl(μ_X)` is the constant computed in [EMZ03] for almost every surface of a stratum (tex 308–312);
* that the stratum itself is an orbifold with an atlas, so that the immersion of `M` is one of orbifolds in this sense (tex 749–756); Lean has the atlas of `M`, and the immersion is linear in the period charts of the level cover.

No theorem of the introduction depends on a missing part. Small differences in the lemmas of Sections 8 to 11 are in the same file.

## How to build

The versions are pinned: Lean 4.37.0 (`lean-toolchain`), Mathlib v4.37.0, PaperLib and TauCeti (`lakefile.toml`, `lake-manifest.json`). With the packages in `.lake/packages`, compiled, no network is needed:

```sh
lake build                                 # the whole project, 1,407 files, 15,537 jobs; takes hours
lake build RationalBilliards.Main          # the main theorems and what they import
echo 'import RationalBilliards.Main
#print axioms RationalBilliards.Main.theorem_1_4' > /tmp/a.lean && lake env lean /tmp/a.lean
```

PaperLib (`google-deepmind/formal-papers`) gives the definitions of translation structures and affine measures; its class of strata has no instance in genus at least two
(`not_paperLib_isAbelianStratum` (`Strata/PaperLibClassEmpty.lean:410`)), so the project has its own.

## How it was made

The Lean code (517,300 lines) and these documents were written by an AI model on the basis of the paper. Other instances of the model reviewed the work and
tried to refute the statements. **No human has checked the statements or the definitions.** The files `notes/*.md` other than those named above were written during the work and are out of date in many places;
some docstrings are too. [`notes/DELETED.md`](notes/DELETED.md) lists theorems that no longer exist.

## Third-party notice

`RationalBilliards/Strata/C00_ContinuousMaps.lean` identifies proofs copied from Mathlib's `Mathlib/Topology/ContinuousMap/SecondCountableSpace.lean` (copyright 2024 Yury Kudryashov). Mathlib's Apache 2.0 license is reproduced in [Mathlib-LICENSE](Mathlib-LICENSE). See the source file for attribution.

`notes/TorusInstance.lean` identifies a proof derived from PaperLib's `TorusUniformization.lean` (Google DeepMind). PaperLib's Apache 2.0 license is reproduced in [PaperLib-LICENSE](PaperLib-LICENSE). See the source file for attribution; this note is not part of the build.

`RationalBilliards/Strata/FormNearPoint.lean` identifies proofs copied from TauCeti's `Primitive.lean` and `IdentityTheorem.lean` (Apache 2.0). TauCeti's license is reproduced in [TauCeti-LICENSE](TauCeti-LICENSE); see the source file for attribution. Upstream source copyright (c) 2026 The Tau Ceti contributors. All rights reserved.