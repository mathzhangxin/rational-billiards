> History: verdicts of the rounds, kept for the record. Superseded by [`../LEDGER.md`](../LEDGER.md), which lists what is assumed now; files and names here may no longer exist ([`../DELETED.md`](../DELETED.md)).

# The class of strata, clause by clause (rounds 12 and 13)

`RationalBilliards.IsAbelianStratum g κ A` (`Strata/AbelianStratum.lean`) is PaperLib's `Dynamics.IsAbelianStratum` with one
clause replaced (round 12) and one clause added (round 13: `A` is the flat area). PaperLib's class is empty for `g ≥ 2` (`PaperLibFalse.not_paperLib_isAbelianStratum`,
`Strata/PaperLibClassEmpty.lean`, compiled), so before round 12 every theorem of the project on strata was vacuous.

**Object tested.** `T` = Teichmüller space of translation surfaces of genus `g` with `m` labelled zeros of orders `κ`, `X` = a
connected component of `T / Γ`, `Γ` the subgroup of the mapping class group that fixes the zeros and acts trivially on `H₁(S; ℤ/3)`.
`Γ` acts freely (a translation automorphism of finite order that acts trivially on `H₁(S; ℤ/3)` is the identity), so `X` is a
manifold, and `X` is a finite cover of a component of `H(κ)` with labelled zeros. Charts: periods of a basis of `H₁(S, Σ; ℤ)`
made of arcs between zeros. `S₀` = a fixed smooth surface with marked points, `α x` = a structure on `S₀` that represents `x`.

**Verdict of the whole: `UNVERIFIED`** for `g ≥ 2` in the sense of the rules: no instance is constructed in Lean. For `g = 1`,
one marked point, PaperLib proves its own class for the torus stratum (`isAbelianStratum_torusStratum`), and
**ours has the same instance**: `RationalBilliards.TorusInstance.isAbelianStratum_torus`
(`lean/notes/TorusInstance.lean`, compiled in round 14 outside the build, section "The instance in genus one"). All arguments below are readings, except where "Lean"
is written.

| clause | true for `X`? | argument |
|---|---|---|
| `admissible` | yes | Gauss–Bonnet, `Σ κᵢ = 2g − 2`; `m ≥ 1` |
| `periodManifold`: scaling, continuity, invariance of the area, commuting actions | yes | the area is a quadratic form in the periods. `SL(2, ℝ)` itself acts, not only its universal cover: `B` carries the level structure by the affine map `S → B S`. For an arbitrary finite cover only the universal cover of `SL(2, ℝ)` need act, so the class excludes some covers; no harm |
| `periodManifold.integral_transitions` | yes | two bases of `H₁(S, Σ; ℤ)`, locally constant along `X`: a matrix in `GL_d(ℤ)` near each point, which is what is asked |
| `periodManifold.local_sl2_linear`, `local_posReal_linear` | yes | asked for `B` near 1, depending on the point and the chart |
| `connected_unitArea` | yes | `X` connected, `X ≅ ℝ₊ × X₁` |
| `exists_masurVeechMeasure` | yes | finite volume (Masur, Veech), normalized; in a chart the cone measure is a multiple of Lebesgue measure, one branch `V = ⊤` |
| `p₀` injective | yes | |
| finite fibres of `x ↦ [α x]` | yes | at most the degree of the cover; two structures related by a `C¹` marked diffeomorphism are the same point of the stratum with labelled zeros |
| **`SL(2, ℝ)`** (corrected) | yes | the identity `S → B S` is affine, `C^∞` off the zeros; compose with the representing maps, which are `C¹` diffeomorphisms. PaperLib's version: **false**, Lean |
| positive scaling (PaperLib's text kept) | yes | `r ω` is holomorphic for the same complex atlas: `β = r α`. Lean: `exists_isLinearlyDeformedBy_scale` |
| local period charts: a jointly continuous family `β` on one smooth surface over a neighbourhood `U` of any point, `β y ≅ α y` | yes | the family of surfaces over a small ball `U` is a proper smooth submersion with disjoint smooth sections (the zeros), so it is smoothly trivial with constant sections (Ehresmann); the relative form is smooth on the total space. The defect of the `SL(2, ℝ)` clause does not occur here: the trivialization is not affine near the zeros, and nothing is asked on how `ω_{β y}` depends on `y` except continuity |
| … arcs `γ j`, `C¹` on `ℝ`, through zeros allowed | yes | each basis class is represented by a smooth arc between two marked points; `ω` is continuous, so the period integral of a `C¹` arc converges also at a zero |
| … `A y` = bilinear form of the first `2g` coordinates after `P ∈ GL_d(ℤ)` | yes | `H₁(S)` is a direct summand of `H₁(S, Σ)`, so a symplectic basis extends to a basis; `P` is constant on `U`. PaperLib's `Im (conj A_j · B_j)` is the area with the usual orientation |
| **`A x` = total flat area of `α x`** (added in round 13, tex 776) | yes | `A` is the area; next section |
| path lifting for every continuous family `β : [0, 1] → TranslationStructure S₀ p₀ κ` | yes | transport the level structure along the constant surface `S₀`; needed: `t ↦ [β t]` is continuous in period coordinates. Off small discs about the zeros the forms are uniformly close. In a disc about a zero the developing map is a branched cover of degree `k + 1` with one branch point, whose value moves little (the forms are small there), so the disc is determined by its collar and the branch value. The orientation is constant along the path, as `ω` is injective off the zeros |

**Converse direction** (the axioms quantify over every instance of the class). By the chart clause `x ↦ [α x]` is a local
homeomorphism to the orbifold, by the lifting clause and the finite fibres a finite cover, by connectedness onto one
component; by the `SL(2, ℝ)` clause and continuity it is equivariant. So an instance is a finite cover of a component, and an
axiom that is true for all of these is true for the class. Normality of the cover does not follow (known, `CoverGeomAll`).
The scale of `A` was not pinned up to round 13a (next section). The
axioms have no explicit constants, so they were not affected.

## The clause on the area (round 13)

**What was wrong.** The chart clause says that `A` is a Riemann bilinear expression in the periods of some arcs, not that this is the area. With one zero, the
charts `N • e` (each arc run `N` times) and the functional `N² A` satisfied every clause for the same surfaces `α` (found by the review of round 12). So the area could not be read
off the class, and `HarmPeriods.area` was a field (now `HarmData.area`, a theorem).

**The clause.** Last clause of `surfaceModel` (and of `SurfaceModel.spec`): `∀ x : X, Sat13.flatArea (α x) = ENNReal.ofReal (A x)`. `Sat13.flatArea α` (`Strata/FlatArea.lean`, below
the class) is the total mass of the measure `(i/2) ω ∧ ω̄`, i.e. `|h|² dA` in every chart in which `ω = h dw`. The measure exists and is the only one with this property
(`exists_isEnergy`, `IsEnergy.unique`, Lean), so the definition depends on no choice. Asked at every point of `X`, not only on the unit-area locus.

| check | how | result |
|---|---|---|
| true for the object above | reading | `A` of a surface is its area |
| with the `SL(2, ℝ)` clause and the invariance of `A` | Lean: `flatArea_affine`, `flatArea_smul`, `area_smul_of_clause` | an affine homeomorphism with linear part `B` multiplies the flat area by `abs (det B)`; the marked points have measure zero |
| with the clause on scaling and `A (r • x) = r² A x` | Lean: `flatArea_scale`, `area_scale_of_clause` | the same factor `r²` |
| does not depend on the representative `α x` | Lean: `flatArea_markedDiffeo` | marked equivalent structures have the same area |
| with the chart clause | reading | Riemann's bilinear relation `(i/2) ∫ ω ∧ ω̄ = Σ Im (ā_k b_k)` for a symplectic basis of `H₁(S; ℤ)`, and `P` carries the basis of arcs to one that begins with a symplectic basis. The sign is that of the orientation of the complex structures, which is constant on `X`. Not in Lean: no module of Mathlib, PaperLib or TauCeti has the relation |
| the counterexample `N² A` | Lean: `not_rescaled`, `areaFunctional_unique` (`Sat13TopAreaPin.lean`) | for `c ≠ 1` the functional `c A` violates the clause at every point. (The surfaces `N ω` with the functional `N² A` satisfy it: they are the same stratum with the surfaces rescaled, and `N² A` is their area) |

**What the clause adds to the chart clause** (reading). On the open set of a chart the two say that the area form of `H¹(S, Σ; ℂ)` is `Σ Im (q̄_k q_{g+k})` in the first `2g` of the classes
`P γ`. Its radical is the kernel of the map to `H¹(S; ℂ)`, so these classes are absolute, and they are a symplectic basis of `H₁(S; ℤ)`. The arcs are independent, so their end
points form a connected graph on the zeros and their boundaries generate all of the reduced `H₀(Σ; ℤ)`. So the arcs of a chart generate `H₁(S, Σ; ℤ)`: the charts are the integral
period coordinates. Before round 13 this did not follow.

**`of_paperLib`** now has the hypothesis `hA`: PaperLib's clause `surfaceModel`, word for word, for a model whose area is `A`. It cannot be asked of all models of PaperLib's class: with one zero,
if `(α, γ)` realizes the charts, then so does `(α / N, N γ)`, and its area is `A / N²` (reading).

**Verdict: unchanged, `UNVERIFIED`** for `g ≥ 2`. The new clause is an assumption moved from `HarmPeriods` (a field about the points of `supp μ`) to the class, where it is part of the definition of
the unit-area locus. It is one clause more for whoever constructs a stratum.

**Independent review** (round 12, before the clause on the area, by somebody who wrote none of this): same verdict on every clause
and on pairs of clauses; all 15 axioms of that time (13 since round 16) true over the class, by reading, with one remark on fidelity (axiom 1 speaks of labelled
loci, `Axioms/External.lean`, modelling choice 1). Compiled there: for every `h` in `SL(2, ℝ)` and `n ≥ 1` a homeomorphism `f` of `ℂ`,
smooth with its inverse off `0`, with `f(z)^n = h · z^n`; for `h = a_t` its derivative is bounded off `0`.

**The other places where smoothness at the zeros mattered.**

* `SurfaceModel.Equiv.smul`: needs that an affine homeomorphism with linear part 1 is a `C¹` marked diffeomorphism. Lean:
  `IsAffineHomeo.isMarkedDiffeoEquiv` (removable singularities).
* Saddle connections: `C¹` in the open interval only, so `IsSaddleConnection.affine` holds. Lean.
* `Sat11Top.HarmPeriods.ev_smul`: asked a `C¹` diffeomorphism, **false** at a zero; corrected, with the class of paths `IsRelPath`
  now closed under affine homeomorphisms. See the head of `Hodge/ShearBound.lean`, field by field.

## The instance in genus one (round 14)

`lean/notes/TorusInstance.lean`: `isAbelianStratum_torus : IsAbelianStratum 1 (![0] : Fin 1 → ℕ) torusStratumArea`, for PaperLib's stratum of marked flat tori. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
All clauses but the area come from PaperLib's instance through `IsAbelianStratum.of_paperLib`. The clause on the area is `flatArea_torus`: the torus with period matrix `p` has flat area `det p`.
Its proof: the form is `dw` in the charts of the deformed atlas (`coeff_one`); a set of the torus inside a chart and its preimage in the unit square have the same Lebesgue measure (`volume_rep`, both are sets of
representatives for `ℤ[i]`); the charts differ from those of `ℂ / ℤ[i]` by the linear map with matrix `p`; countably many disjoint pieces cover.

**Verdict of the class: `SAT` for `g = 1`, `UNVERIFIED` for `g ≥ 2`** (no instance; since round 18 its surfaces exist, last section; there PaperLib's class is empty). In genus one the balanced space is `0`, so the instance is not a test of Theorem 1.8, only of the class:
its clauses, the one on the area included, do not contradict each other when there is one marked point of order 0. The clauses that PaperLib's class got wrong (smoothness at a zero of positive order) are not tested by it.

**How it was compiled.** `PaperLib.Dynamics.HomogeneousTeichmullerRigidity.TorusUniformization` and what it imports are not in the compiled dependencies: 71 modules (3 of PaperLib, 62 of TauCeti, 6 of Mathlib). They were
compiled from the local sources, without network, into a directory outside the tree, in 7 minutes; nothing in the shared packages was changed. Then the file is checked with that directory first in `LEAN_PATH`.
To have the instance in the build, import the module in a file of the project; `lake build` then compiles the 71 modules in the shared packages. The file is under `notes/` so that this stays a decision.

## Round 15: what follows from the class about affine measures

`Sat15.affine_ac`: for every integral period manifold (so for every space of the class) two affine measures with the same support have the same null sets. With ergodicity they are equal (`Sat15.affineUnique`). Used of the class: period charts with linear
transitions, and PaperLib's definition of an affine measure, in which all local branches have one dimension. No model of the surface is used. Verdict of the class: unchanged (`SAT` for `g = 1`, `UNVERIFIED` for `g ≥ 2`).

The class allows marked points of order zero (`κ i = 0`) and genus one. Section 13 of the paper is stated for such strata downstairs and for the ordinary stratum of orders `3 κ i + 2` upstairs (`Sec13_MarkedPoints/CyclicCover.lean`, `Sec13_MarkedPoints/QuotientMap.lean`); every statement there takes the two strata as
hypotheses, so it says nothing if one of them has no model.

## Round 18: the surfaces of genus two exist in Lean; what the class still needs

**What is constructed** (`Sat18Geo*.lean`, no axiom but `propext`, `Classical.choice`, `Quot.sound`).

* `Sat18.GeoSys S`: `S : PolySystem ι` is a translation surface (`IsTranslationSurface`) with finitely many connected pieces, linked, with simple corners (at each corner of a piece one side starts). Convexity is not used.
* `Sat18.GeoSys.Space`: the closed pieces glued along their sides. Lean: compact, Hausdorff, connected.
* Charts: positions in the plane; at a corner of total angle `2πn` the chart `z` with `zⁿ = position − corner` (`exists_chart_frontier`). The changes of charts are holomorphic (`analyticAt_of_pow`: a continuous function with a holomorphic power is holomorphic), so the surface has a smooth and a
  complex structure (`IsManifold`, every order).
* `GeoSys.translationStructure`: the form `dz` of the pieces is a `Dynamics.TranslationStructure`, with a zero of order `n − 1` at a point of angle `2πn`. `GeoSys.flatArea_eq`: `Sat13.flatArea` = the area of the pieces.
* **The L**: `PolySystem.Dims.trans : TranslationStructure D.Sf D.zero ![2]` for the L with real sides (`Dims.surf`, tex 5656–5658), `flatArea_trans = a₀b₀ + a₁b₀ + a₀b₁`.
* All surfaces of Theorem 1.7 (ii): `exists_structure_of_isDZ` (`g − 1` zeros of order 2, every `g ≥ 2`; not empty by `exists_isDoubleZeroSurface`).
* **All tables**: `Table.exists_structure_unfolding`: the unfolding of a rational polygonal domain without slits whose boundary does not touch itself at a vertex, with area `|G_Q| · area Q`. For domains that touch themselves at a vertex the closed pieces in `ℂ` identify two corners that the
  completion of tex 5531–5541 separates; excluded here.

**Why this construction.** A triple cover of a torus needs coverings with a branch point, and gives only square-tiled surfaces; the curve `w² = z⁵ − 1` has an area that is not elementary and is no billiard table. Gluing needs one topological lemma (a cone swept once by polar coordinates is a disc, by compactness) and one analytic lemma (roots), and gives every unfolding.

**Verdict of the class `IsAbelianStratum` for `g ≥ 2`: unchanged, `UNVERIFIED`.** New: the set of structures on which the clause `surfaceModel` speaks is not empty in genus two. A point is not a stratum. What an instance `IsAbelianStratum 2 ![2] A` still needs, clause by clause (classification by reading):

| clause | object to construct or fact to prove | kind |
|---|---|---|
| `admissible` | `Dims.admissible` | **Lean** |
| the type `X` | structures on one surface `S₀` with marking of `H₁(S; ℤ/3)`, modulo marked diffeomorphisms that respect it; its topology | elementary (definitions) |
| `T2Space X` | two structures that are limits of one sequence of pairs of isomorphic ones are isomorphic: limits of maps, Arzelà–Ascoli. For structures on a fixed surface the limit argument is in Lean (`Sec13.exists_limit`, `Conv.deck_limit`) | elementary |
| `ChartedSpace (PeriodSpace 4) X`, locally compact, second countable | the period map is a local homeomorphism. Literature: Veech 1986, Masur 1982, Hubbard–Masur 1979. By hand: a triangulation by saddle connections stays one for nearby sides, and nearby structures come from nearby triangles | **literature**, or long but elementary (existence of a triangulation by saddle connections included) |
| `SL(2, ℝ)` and `ℝ₊` act | `B • S`: apply `B` to the polygons; on classes well defined and an action. The group itself acts, not its universal cover: the marking goes along the affine map | elementary |
| `periodManifold`: scaling and invariance of `A`, commutation | in Lean for `Sat13.flatArea` of given structures (`area_smul_of_clause`, `area_scale_of_clause`) | elementary |
| `continuousSMul_sl2`, `local_sl2_linear`, `local_posReal_linear` | from the charts: periods are linear in `B` | elementary, after the charts |
| `integral_transitions` | two integral bases of `H₁(S, Σ; ℤ)`, locally constant | elementary, after the charts; needs `H₁(S, Σ; ℤ) ≅ ℤ⁴` for the glued surface (cellular homology of the polygons) |
| `connected_unitArea` | by definition, if `X` is a component of the level cover (that `H(2)` itself is connected is Veech 1990, Kontsevich–Zorich 2003, and is not needed) | elementary |
| `exists_masurVeechMeasure`, finite | finiteness of the volume of `H₁(2)` | **literature**: Masur 1982, Veech 1982 |
| … invariant, affine, full support | the cone measure of Lebesgue measure in the charts | elementary, after the charts |
| `S₀`, `p₀` injective | `Dims.Sf`, `Dims.zero` | **Lean** |
| `α : X → TranslationStructure S₀ p₀ ![2]` | representatives on the *one* smooth surface `S₀`. For a surface given by other polygons: a homeomorphism to `S₀`, `C¹` with its inverse, at the zero too | long but elementary near one surface (below); globally the classification of surfaces, or a path in `X` |
| finite fibres | order of `Sp(4, 𝔽₃)`; translation automorphisms are finite in number | elementary |
| `SL(2, ℝ)` clause | the affine map `S → B S` followed by a diffeomorphism from the smooth surface of `B S` to `S₀`; the two smooth structures differ at the zero only, by `z ↦ (B z³)^{1/3}`, which is isotopic to a rotation through homogeneous maps | long but elementary |
| scaling clause | `exists_isLinearlyDeformedBy_scale` | **Lean** |
| chart clause: a jointly continuous family on `S₀` over a neighbourhood | local triviality of the family of surfaces: Ehresmann's theorem, or by hand: piecewise affine maps between triangulations, smoothed at the edges and at the zero | **literature** (Ehresmann), or long but elementary |
| … arcs `γ j`, `C¹` on `ℝ` | the sides of the polygons, run so that the velocity vanishes at the zero | elementary |
| … `A` = Riemann bilinear form of the periods | for the L: `a₀b₀ + a₁b₀ + a₀b₁` = `Im(ā b)` summed over a symplectic basis; for all nearby surfaces the shoelace formula of the deformed polygons | elementary for polygons; in general Riemann's bilinear relations (literature) |
| path lifting | lift the class of the marking along a continuous family on the fixed surface; needs: `t ↦ [β t]` is continuous into `X`, i.e. the periods of a continuous family determine the structure locally | long but elementary, after the charts |
| `flatArea (α x) = A x` | `GeoSys.flatArea_eq` for polygons, `flatArea_markedDiffeo` for the representative | **Lean**, once every point is given by polygons |

So three theorems of the literature are behind an instance, all of them older than the paper: period coordinates (Veech, Masur, Hubbard–Masur), finite volume (Masur, Veech), local triviality (Ehresmann). Only the finite volume has no short elementary substitute. The rest is long: no part of `X` as a space is in Lean.

### The fields of `StratumCylindersG` after round 18 (Section 14.1)

`Sat18.StratumCylindersGeo.toG` (`Sat18GeoBridge.lean`) gives a `StratumCylindersG P A` from fewer fields; the cylinders are no longer data but those of the surfaces: `Sat18.Cyl α` = primitive closed geodesics off the marked points modulo bands of parallel ones and reversal (tex 5285–5287).

| field | now | by |
|---|---|---|
| `Cyl`, `vec`, `Ξ` | definitions: `Cyl (β z)`, `cvec`, `xiT (β z)` | `Sat18GeoCyl`, `Sat18GeoField` |
| `vec_ne` | theorem | `cvec_ne` |
| `vec_smul`, `Ξ_smul` | theorems from the equivariance of the surfaces | `exists_equiv_affine`, `xiT_affine` |
| `cyl_of_geodesic` | theorem | `nonempty_cyl` |
| `fam`, `fam_len`, `s_pos` | theorems from the one hypothesis "`P`, scaled by `s`, is the surface `ϖ(x₀)`" (`Placement`) | `Marks.famEquiv`, `Marks.mem_familiesUpTo` |
| `charge` (tex 5407–5421) | theorem, standard axioms only, for every `TranslationStructure` with a marked point | `Sat18.charge`: cylinders of circumference `≤ R` ≤ `Σ 2(κ_i + 1)` × holonomies of saddle connections of length `≤ R` |
| `vec_fin` (tex 5330–5342) | theorem from `charge` and [NRW20, Theorem 2.2], an axiom of the tree that Theorem 1.3 uses anyway | `StratumCylindersGeo.fin`; for polygonal surfaces without it: `Marks.finite_cyl` |
| `hg`, `hκ`, `𝔐`, `x₀`, `s` | data and setting | – |
| `K, chart, J, dom, hol, enum` (tex 5383–5392) | still asked | the persistence of a closed geodesic under small changes of the structure, and that two cylinders of one class are equal; not in Lean |
| `N, O, Φ, Φ_hom, Φ_poly, cont` (tex 5344–5405) | still asked | convergence of cylinders whose heights are bounded below, and that periods of all relative classes are linear in the chart: the arcs of the chart generate `H₁(S, Σ; ℤ)` |

* In situation (a) (`ϖ = id`): `StratumCylindersA`; the relation of `ϖ(z)` to `z` is a theorem.
* In situation (b) (tex 5307–5311, the case of an unfolding with every vertex marked): `StratumCylindersB` (`Sat18GeoBridgeB.lean`). The three facts on `ϖ` that `StratumCylindersGeo` asks are theorems from the objects of Section 13: `β_smul` (`below_smul`), `β_geo` (`IsTripleCover.closed_down`), `β_saddle` (`IsTripleCover.saddle_up`, tex 5411–5413: a saddle connection lifts to the triple cover). Asked: the cover `Sec13.Covers`, as in Section 13 (`Sec13.ThickCompact`, a field `hcpt` in round 18, is gone in round 19: the quotient is `Sec13.lemma131`). Theorem 1.3 with its constant no longer goes through these bridges (`Sec14_Billiards/CountingConstants.lean`).
* `count_tendsto_of_A`, `count_tendsto_of_B` (`Sat18GeoUse`, `Sat18GeoBridgeB`): Theorem 1.3 from these bridges and `Thm11.AllInputs38X'`. A check that the bridges fit; the bridges have no instance in genus `≥ 2`.
* Propositional fields (counted by a script, `scratch/disc/ax18c.lean`): `StratumCylindersG` 22, and the datum `fam`; `StratumCylindersA` 14, `StratumCylindersB` 14 (15 with `hcpt`, round 18), and in both the datum `place : Placement P _ s` (`Placement` has 4 propositional fields; instance: `Dims.placement`). Verdicts: `Placement` SAT; `StratumCylindersA`, `StratumCylindersB`, `StratumCylindersGeo` UNVERIFIED (no instance of the class in genus `≥ 2`).
* **The link from a table to the stratum is `Placement` and nothing else.** `Placement.ofHomeo`: it follows from a homeomorphism, differentiable off the marked points, with `f^* ω = s ω_P`. For the L: `Dims.famEquiv : D.surf.Family ≃ Cyl D.trans`, `Dims.count_eq` (its counting function counts the cylinders of `D.trans`), `Dims.placement`. For unfoldings: `Table.exists_famEquiv_unfolding`.
* Not proved: that `D.trans` is the structure of a point of a given `X` with `IsAbelianStratum 2 ![2] A`. The class does not say that every structure occurs in `X` (path lifting reaches those that a path joins to one of `X`), so `place` stays a hypothesis even for the L.
* Limits: the marked points of `Placement` are *all* corners of the pieces and the marked points of `P` (tex 5522–5523 marks every vertex). In situation (a), where all marked points are zeros, `P` must not have corners of total angle `2π`; the L has none (`Dims.zero_spec`). A table with such corners is situation (b).
* **A way to the step "Continuity" (not done).** For structures `b_n → b₀` on one surface (`Sec13.Conv`), with the flat discs `Sat18.Fl`: (1) a short path from the centre of a flat disc stays in it; (2) limits of flat discs of radius `ε` are flat discs of radius `ε` (`Conv.far` gives equicontinuity); (3) a closed geodesic of `b₀` persists for large `n`; (4) one cylinder = one immersed strip, so two cylinders that persist stay different, the number of steps between them being bounded by the largest radius of a flat disc (`not_full`). (1)–(4) would give `enum`'s use (measurability, without homotopy classes) and `cont` except for cylinders whose heights tend to zero; for these the linearity of periods in the chart remains.

## Round 19: one hypothesis on strata, `Sat19.StrataFacts`

**STATUS 11:50 UTC Dec 27: written, NOT COMPILED** (no build of the merge 129d636 in this tree). Every "Lean" in this section is a claim about files `Sat19Main*.lean.wip`, `Main.lean.wip` that no run has checked. Remove this line only after they compile.

`lean/RationalBilliards/Sec01_Theorems/MarkedSurfaces.lean`. `StrataFacts`: every `MarkedSurface` `Z` (compact connected surface, numbered marked points of orders `κ`, holomorphic form of area one whose zeros are marked) is the point `P.x`
of some `P : StratumPt g Z.κ` (`P.IsPt Z` = `Sec13.Realizes`: a homeomorphism that numbers the points in the same way, `C¹` with its inverse off them, and carries one form to the other). All theorems of `Main.lean` that speak of strata
have this hypothesis, the multiplicative ergodic theorem, and no other. Verdicts are by reading, except where "Lean" is written.

| clause of `StratumPt` | class | paper / literature | true for the object? |
|---|---|---|---|
| `X`, `A`, `str : IsAbelianStratum g κ A` | (D), and literature: period coordinates (Veech, Masur, Hubbard–Masur), finite volume (Masur, Veech), local triviality (Ehresmann) | tex 752–776 | yes: the component of the level-3 cover that contains the class of `Z`; clause by clause in the tables above |
| `Σ κ = 2g − 2` (part of `str`) | degree of the canonical divisor; `g` is not data of `Z`, it is found (`genus_unique`, Lean) | tex 219–222 | yes. The clause also contains that `Σ κ` is even |
| `𝔐` | (D), exists by `str` (Lean, `SurfaceModel.nonempty`) | tex 753–757 | yes |
| `x`, `IsPt` | (D) "We regard `X_0` as a point of the unit-area locus" | tex 219–222, 266–268 | yes: the class of `Z` with any level structure; the numbering of the zeros is that of `Z` |
| `cover : Sat15.CoverGeom₀ 𝔐` | (G) "a normal torsion-free level structure with labelled zeros" | tex 752–756, 985–990 | yes: the group of level 3 is normal, so the stabilizer of a component acts on it with quotient the component of `H₁(κ)`; it is finite and changes periods by a matrix of `GL_d(ℤ)` |
| `marked` | (G) the marked cover of an orbit closure, tex 985–1012; (D) harmonic representatives, tex 766–812; (X) `star_flat`, [Fi16a, Theorem 1.3]; `ProperMod`, tex 1006–1007, [EMM15, Def. 1.1] | tex 1640–1694, 2184–2204 | as for `Inputs38XBase` (`mix.md`, `top.md`): asked for the affine measure of an orbit closure only, `g ≥ 2`, all orders `≥ 1` |

**Not stronger than true: the cases looked at.**

* Several components of `H(κ)` (hyperelliptic, spin): `X` depends on `Z`; nothing says that one `X` contains all surfaces of the type.
* The level cover may be disconnected: `X` is one component of it, as the class asks (`connected_unitArea`).
* Proper orbit closures (Teichmüller curves, eigenform loci, covers): `marked` is asked for each orbit measure, no full support is asked.
* The type `(1, (0))`: `marked` is not asked (premise `2 ≤ g`). The class has the instance `TorusInstance.isAbelianStratum_torus` (Lean).
* Regular marked points (`κ i = 0`): `marked` is not asked (premise `1 ≤ κ i`). The class with such points: periods of `H¹(S, Σ; ℂ)`; finite volume, since the fibre over the surface without the points is a power of a surface of area one.
* Numbered zeros: `Realizes` respects the numbers, so a surface with two numberings gives two `Z`.
* The base surface: `Z.T₀` is any smooth surface; `𝔐.S₀` is another, and `Realizes` asks no smoothness at the marked points.

**What is no longer assumed.** The triple cover of Section 13 as a point of an ordinary stratum: `exists_covers` (Lean), from `StrataFacts` for the constructed cover. The placement of a table: `X_Q` is constructed (`surfQ`), of area one, and
`StrataFacts` is applied to it. The case of the definition of `μ_X`: `cases_complete`. The space of tori: on the stratum of any model of the type `(1, (0))` the action is transitive, there is one invariant probability measure
(`existsUnique_torus`), and Theorem 1.3 holds for it with `3/π²`.

**Verdict of `StrataFacts`: `UNVERIFIED`** (no instance of `str` in genus `≥ 2`). It is a statement on all surfaces, so it is false if the class has no model for one type; it is not vacuous by a contradiction inside the class for the reason given in round 14 in genus one only.
