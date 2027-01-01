# Soundness audit of the 15 axioms (Axioms/External.lean: 7, Axioms/ExternalCited.lean: 8)

> **Update 23 Dec 2026 (faithfulness to the sources).**  The six [EMM15] axioms are now stated on
> the stratum `𝔐.Stratum` (quotient of the unit-area locus by `SurfaceModel.Equiv`), verbatim to
> the source (`EMM15.Stratum.*`, all in `Axioms/External.lean`: 9 axioms there, 6 in `Axioms/ExternalCited.lean`).
> The former cover statements (items 1–4, 8, 9 below, same names) are **theorems**, proved from the
> stratum axioms and the explicit (G) hypothesis `SurfaceModel.CoverFacts 𝔐` (properness of
> `proj` and four lifting statements for measures).  This makes premise **G1** explicit: it is no
> longer a hidden assumption of an axiom but a hypothesis carried by every theorem that uses it
> (field `cover` of `Thm18.Inputs`/`InputsX`; `Thm11.Inputs` requires it of its model;
> `Thm13.InputsG.cover : SurfaceModel.CoverFactsAll`).  `coverFacts_of_injective` checks that the
> hypothesis holds for a one-sheeted model.  Item 15 is **repaired**: `EFW18X` quantifies only over
> s-finite `ρ` (`[SFinite ρ]`), the consumers take `[SFinite ηH]`, and `Thm18.Inputs`/`InputsX`
> have the (D) field `hηH : SFinite ηH`.  The analysis below is kept as written on 22 Dec 2026.

Date: 22 Dec 2026. Read: `Axioms/External.lean`, `Axioms/ExternalCited.lean`, `notes/ExternalCited.md`,
`Strata/Moduli.lean` (`SurfaceModel`, `sys`, `IsStratumLocus`, `IsHeight`), `Sec14_Billiards/CountingStatements.lean`
(`saddleHol`, `HasClosedGeodesic`), `Sec01_Theorems/SimplicityStatement.lean`, `Sec03_Simplicity/SimplicityFromInputs.lean` (`KZ.Spectrum`),
`MarkedCover/CoverStructure.lean` (`Cover`, `balCocycle`), `Sec05_Flags/RelativeCocycleOnStratum.lean` (`relCocycle`, `shearB`),
`Sec11_Relative/StageObjects.lean` (`relArel`, `relPi`), `Sec11_Relative/ContractingSpace.lean` (`EFW18X`, `hshear_of_EFW18`),
`Sec03_Simplicity/Setup.lean` (`HullSymplectic`), PaperLib `AffineStratum.lean`
(`IsAbelianStratum`, `IsAffineInvariantMeasure`, `TranslationStructure`) and PaperLib's
megatheorem + corollaries.

## Verdict table

| # | Axiom | Free data beyond PaperLib's class | Verdict |
|---|---|---|---|
| 1 | `EMM15.exists_height` | `𝔐`, `N` | SAFE given G1 |
| 2 | `EMM15.ergodic_P_invariant_affine` | `η` (hyp. P-ergodic prob.) | SAFE |
| 3 | `EMM15.P_invariant_SL2_invariant` | `η` | SAFE |
| 4 | `EMM15.countable_affine_submanifolds` | `𝔐` | SAFE (any `𝔐`) |
| 5 | `NRW20.systole_circle_moment` | `𝔐`, `K`, `α₂` | SAFE (any `𝔐`) |
| 6 | `Background.upperSemicontinuous_sys` | `𝔐` | SAFE (any `𝔐`) |
| 7 | `AEZ16.weak_asymptotic_diagonals` | none (concrete tables) | SAFE (no free data) |
| 8 | `EMM15.affine_measure_unique` | `η₁, η₂` | SAFE |
| 9 | `EMM15.orbit_closure_affine` | `x₀` | SAFE |
| 10 | `NRW20.saddle_count_bound` | `𝔐`, `R`, `α₁` | SAFE (any `𝔐`, see argument) |
| 11 | `Vo03.exists_closed_geodesic` | `𝔐`, `x` | SAFE (any `𝔐`) |
| 12 | `NRW20.systole_integrable` | `𝔐`, `μ`, `α₂` | SAFE (any `𝔐`) |
| 13 | `Fi17.no_zero_exponents` | `μ`, `S : KZ.Spectrum` (fields `p χ k V E`) | SAFE (fields pinned) |
| 14 | `EFW18.hull_balanced` | `μ`, `G : Cover`, `m' k` | SAFE (cocycle pinned up to measurable symplectic frame) |
| 15 | `EFW18.shear_hull` | `𝔐`, `μ`, `I : StratumInputs`, `n`, and inside `EFW18X`: `S, ρ, Φ` | **UNSAFE** (measurability loophole); repair below |

Global premises (not specific to any axiom):

* **G0** — every `X` with `[IsAbelianStratum g κ A]` is a genuine connected finite manifold
  cover of a stratum component with `A` its area.  This is PaperLib's modelling assumption; its
  own megatheorem quantifies over the same class, so the moduli axioms here are at the same trust
  level.  No instance with `g ≥ 2` exists in Lean, so no counter-instance can be *built* in Lean
  for axioms 1–6, 8–14; all counter-instance arguments below are semantic (in the intended model).
* **G1** — for every `𝔐 : SurfaceModel`, `x ↦ [𝔐.α x]` is a finite covering of a component of
  `H(κ)` (so `𝔐.Equiv` is "same point of the stratum").  Plausible from `SurfaceModel.spec`
  (local continuity up to equivalence, finite fibres, path lifting) but not proved in Lean.  Only
  axiom 1 needs it; the others mentioning `𝔐` were checked to hold for *every* model (below).

## Per-axiom notes

**Is `sys` canonical? (axioms 5, 6, 10, 11, 12).**  `sys x` is the systole of the genuine
translation surface `𝔐.α x` (a `TranslationStructure` is a real Riemann surface with a holomorphic
form of divisor `Σκᵢpᵢ`), so all of these are statements about genuine surfaces of `H(κ)`.  The
only way a model could matter is through the area of `𝔐.α x` versus `A x`.  The ratio
`c(x) = area(𝔐.α x) / A x` is continuous (locally `𝔐.α ≅ β` with `β` a continuous family), positive,
`SL(2,ℝ)`-invariant (equivariance field of `spec`, `det = 1`) and scale invariant; `unitAreaLocus`
is connected and has a dense orbit (Baire + countably many proper orbit closures, PaperLib's EMM
corollary + EMM 2.16), so `c` is a constant `c₀`.  Hence for *any* model the unit-area locus is
the locus of flat area `c₀`, and all the cited bounds hold with rescaled constants:
* 5: `𝔐.α '' K` is compact in `H(κ)`, [EM01]/[NRW20, Thm 2.3] uniform on compacts. SAFE.
* 6: systole continuous in continuous families. SAFE.
* 10: [EM01, Thm 5.1] uniform over `H₁(κ)`, applied at area `c₀`. SAFE.
* 11: every translation surface has a cylinder [Vo03]; pointwise, no area needed. SAFE.
* 12: push `μ` to the stratum (ergodic affine), `sys` is `Equiv`-invariant. SAFE.

**1 `exists_height`.**  `IsHeight` requires `f` constant on `𝔐.Equiv` classes and `N` is
`𝔐`-saturated.  Under G1, `f = f_stratum ∘ π` ([EMM15, Prop 2.13] on the stratum; compactness
transported by properness of the finite cover).  SAFE given G1.  (Repair if wanted: hypothesis
"`𝔐.Equiv` is the fibre relation of a finite covering", or replace `equiv` by the fibre relation
of PaperLib's chart structure.)

**2, 3 (P-invariance).**  No free data.  2 is essentially PaperLib's
`eskinMirzakhani_measureClassification` (stated there for `upperParabolicSubgroup`; here
`SL2.upperTriangular` contains `−I`, so not literally derivable, but it is [EM18, Thm 1.3]).
SAFE.

**4 `countable_affine_submanifolds`.**  `{N | 𝔐.IsStratumLocus N} ⊆ saturate '' {closure (SL₂·y)}`,
the image of a countable family (EMM 2.16 on the finite cover `X`) — countable for every `𝔐`.
SAFE.

**8, 9.**  No free data.  8: two ergodic measures are equal or singular; both are equivalent to
branch Lebesgue on the (conull) single-branch part of the common support. 9: PaperLib already
proves the non-ergodic version (`eskinMirzakhaniMohammadi_orbitClosure`); ergodicity is [EMM15,
Def 1.2] applied on the cover (orbit closure in `X` = support of one ergodic component of the
lifted affine measure). SAFE ("author to check transport" remark stands but is not a soundness
issue).

**13 `Fi17`.**  `S.χ, S.k, S.V, S.E` are free fields, but `filtration` pins them at a.e. point:
`V` by `IsTangentSpace`, and every step `E (j+1) \ E j` (dimension `k ≥ 1`) consists of vectors
with forward exponent `χ (rev j)` along **every** return sequence with a cocycle matrix in the
same chart.  On a genuine stratum such sequences exist a.e. (Poincaré recurrence for `a_1`;
cocycle matrices = integral continuation of charts), so `HasForwardExponent` is not vacuous and
the `χ` are exactly the Lyapunov exponents of KZ on `V/(V∩W) = p(TM)` (chart norm ≍ Hodge norm at
returns).  No measurability of `V, E` is needed (pointwise pinning). SAFE.

**14 `EFW18.hull_balanced`.**  Data of `G : Cover μ` that enter `balCocycle`: `dev, ρ, sec,
deckElt, bframe, hodgeG`.  Pinning: the chart tie `e ∘ pr = ι ∘ dev` (ι injective linear,
locally constant) with `dev_local` makes `dev` the genuine developing map up to a locally
constant linear map; `dev_deck` then determines `ρ γ`; `dev_area` forces `Ωf = ι*`(area form),
so `V.J` is the intersection form; hence `ρabs(deckElt h x)⁻¹` is the KZ transport and
`balCocycle` is KZ on `B` in the measurable frames `bframe ∘ sec`, which are `Jb`-symplectic
(`bframe_symp`), and `hodgeG` only enters through the exact left inverse `bframeᵀ H` on `B`.
Different admissible choices change the cocycle by a measurable `Sp`-valued coboundary, and
`HullSymplectic` (invariance under all of `Sp(Jb)`) is invariant under such coboundaries.
`HullSymplectic`'s subbundles `W x = ker (B x)|_{deg ≤ d}` are genuinely measurable (each
`B x f g` measurable), so no loophole of the kind in 15.  SAFE.

**15 `EFW18.shear_hull` — UNSAFE.**  `relArel` itself is fine (re-audited: `relCocycle =
[[balCocycle, 0], [shearB, 1]]`, and `transport_harmonic` shows it is the KZ transport on
`𝓑 = π⁻¹B` in the measurable frames `(α, z) ↦ vec(bframe α, hs·bframe α + z)`; changing the free
continuous field `hs` or `bframe` conjugates by block lower-triangular measurable matrices, which
normalize the shear group, so the conclusion is frame-independent).  The problem is in
`EFW18X`: it quantifies over **any** measurable space `S` and **any** measure `ρ`, and
`x ↦ essAnn ρ (Φ x)` need not be measurable, while [EFW18] only constrains *measurable*
invariant subbundles.

Counter-instance (intended model): `μ` = Masur–Veech measure on a component with `m ≥ 2` zeros
and `g ≥ 2` (so `r = dim K ≥ 1`, `dim B ≥ 2`), `n = 1`, `S := unitAreaLocus A` with the discrete
σ-algebra `⊤`, `ρ := Measure.count`, `Φ x s := if x = s then w s else 0`.  Choose `w` by the axiom
of choice: on each orbit with trivial stabilizer (a conull invariant set) pick a base point `x₀`
and a vector `v₀ ∈ 𝓑` with nonzero `B`-part, put `w (h • x₀) := relArel h x₀ v₀`; `w := 0` on the
other orbits.  Then (i) `Φ` is jointly measurable for `Borel ⊗ ⊤` (diagonal is Borel, `w ∘ snd`
is `⊤`-measurable); (ii) `essAnn count (Φ x) = {a | a (w x) = 0}`; (iii) the everywhere
equivariance hypothesis holds by `relArel_mul`; (iv) `relArel` preserves "nonzero `B`-part", so at
every good trivial-stabilizer `x` the line `ℝ w x` is not shear-invariant (`w + f(π w) ∉ ℝ w` for
`f` with `f(π w) ≠ 0 ∈ K`), and the conclusion fails on a conull set.  So `EFW18X I μ 1` is false
and `EFW18.shear_hull` is false in the intended model.
Lean check of (i)+(ii) (compiled, scratch since deleted; `import RationalBilliards.StratumRelative`):
```lean
def Disc (Y : Type) : Type := Y
instance (Y : Type) : MeasurableSpace (Disc Y) := ⊤
noncomputable def Φ (w : Y → Fin n → V) (x : Y) (s : Disc Y) : Fin n → V :=
  if x = (s : Y) then w s else 0
theorem measurable_Φ (w : Y → Fin n → V) : Measurable fun p : Y × Disc Y => Φ w p.1 p.2
theorem essAnn_count_Φ [FiniteDimensional ℝ V] (w : Y → Fin n → V) (hn : 0 < n) (x : Y)
    (a : V [⋀^Fin n]→ₗ[ℝ] ℝ) :
    a ∈ essAnn (Measure.count : Measure (Disc Y)) (Φ w x) ↔ a (w x) = 0
```
(`Y` second countable T2 Borel, `w` arbitrary.)

**Repair (checked in Lean, scratch since deleted).**  Add `[SFinite ρ]` to the `∀ S ρ` of
`EFW18X` (call it `EFW18Xs`).  Then for each `a`, `x ↦ ρ {s | a (Φ x s) ≠ 0}` is measurable
(Tonelli, `measurable_measure_prodMk_left`), and `essAnn ρ (Φ x)` = kernel of the measurable
quadratic form `∫ a(Φ x s)² /(1+‖Φ x s‖^{2n}) dρ'` for a finite `ρ' ~ ρ`, a measurable invariant
subbundle of `(∧ⁿ𝓑)*`; [EFW18] then gives the conclusion.  Compiled:
* `EFW18Xs_of_EFW18X : EFW18X I μ₀ n → EFW18Xs I μ₀ n` (the repair is weaker);
* `hshear_of_EFW18s`: identical conclusion to `hshear_of_EFW18` from `EFW18Xs` plus
  `[SFinite ηH]` (same proof).
Required changes (existing files, not edited): replace the axiom's conclusion by
`EFW18Xs I μ n`; in `Thm18.Inputs` / `Thm18.InputsX` change the field `EFW` to `EFW18Xs` (or
derive it) and add a (D) field `hηH : SFinite ηH` (true for the paper's probability measure in
the Haar class, "against an equivalent probability measure"); thread `[SFinite ηH]` through the
callers of `hshear_of_EFW18` (`StageRelV7` l. 503, `RelFlatBundle` l. 1465/1895/2737,
`L57Rest` l. 1855, `Theorem18Top14/15`, `MainResults` l. 417).  `EFW18.EFW_of_axiom` then returns
`EFW18Xs`; `InputsX.toInputs` is unchanged otherwise.  Alternative with no change to `Inputs`:
specialise the axiom to `S := SL(2,ℝ)`, `ρ := ηH` with `ηH` s-finite.

## Summary

* 14 of 15 axioms: no unsafe free data found (axiom 1 relies on G1; all on PaperLib's G0).
* `EFW18.shear_hull` is false in the intended model because `EFW18X` admits non-measurable
  "subbundles" via non-s-finite `ρ`; repaired by `[SFinite ρ]`, which still suffices for the only
  consumer once `ηH` is required s-finite.
* Theorem 1.8's `#print axioms` contains `EFW18.shear_hull`, so this repair is needed before the
  final audit.
