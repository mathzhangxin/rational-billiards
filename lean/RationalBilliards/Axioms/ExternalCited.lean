/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.CountingStatements
import RationalBilliards.Sec02_Criterion.AffineMeasuresEquivalent
import RationalBilliards.Strata.SystoleIntegrable
import RationalBilliards.Sec11_Relative.ContractingSpace

/-!
# Cited external theorems for the main results, as axioms

This file adds, as `axiom`s, external theorems with the statements of their sources
(`notes/ExternalCited.md`):

* `NRW20.saddle_count_bound` — [NRW20, Theorem 2.2] = [EM01, Theorem 5.1];
* `Vo03.exists_closed_geodesic` — [Vo03, Theorem 1.3] (existence part only);
* `Fi17.no_zero_exponents` — [Fi17, Corollary 1.3 (i)] (arXiv:1410.2129v2 numbering);
* `EFW18.hull_balanced`, `EFW18.shear_hull` — [EFW18, Definition 2.2 and Theorem 1.2 (1)].

[EMM15, Theorem 2.1], used here, is an axiom on the stratum in `Axioms/External.lean`; its cover
version
`EMM15.orbit_closure_affine` is a theorem there, under the (G) hypothesis `SurfaceModel.CoverFacts`.
Two cited facts are theorems here: `NRW20.systole_integrable`, the last sentence of [NRW20, Theorem
2.3], from the sentences before it (`NRW20.systole_circle_moment`), and the uniqueness of the affine
measure of a manifold ([EMM15, p. 2]).

Each axiom has a docstring quoting its source verbatim and a line saying why the Lean statement
is not stronger.  Like the axioms of `Axioms/External.lean`, the moduli-space axioms are stated for
ordinary strata of genus `≥ 2` and transported to the finite cover `X` of the
stratum (see the module docstring of `Axioms/External.lean`).

The second part derives from the axioms the cited facts in the form in which the proofs use them:

* `EMM15.affineUnique`: uniqueness of the affine measure of a manifold; `NRW20.thm22`,
  `Vo03.thm13`: the two axioms on saddle connections and closed geodesics;
* `NRW20.hmom_of_axiom` gives `hmom` (with `ℓr = log sys⁻¹`, `pm = 1`) as an inequality
  `∫ exp(ℓr ∘ a_k) dμ ≤ ∫ sys⁻¹ dμ`, proved from the `a_k`-invariance of `μ` alone: despite its
  name it uses no axiom; the finiteness of the right-hand side is
  `NRW20.systole_integrable` ([NRW20, Theorem 2.3, last sentence]), applied separately by the
  callers.  `EFW18.EFW_of_axiom` is [EFW18] in the form of the discrete case,
  `Thm18.hinvR_of_affine` the invariance of an affine measure;
* `KZ.InputsX` is `KZ.Inputs` without the field `nonzero` (derived from [Fi17]).

The multiplicative ergodic theorem is not an axiom: it is proved in
`Lyapunov/MultiplicativeErgodic.lean`
(`Sat19Met.met`).
-/

open MeasureTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards

open Dynamics Moduli

section Axioms

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- **[NRW20, Theorem 2.2]** (Nevo–Rühr–Weiss, *Effective counting on translation surfaces*,
Adv. Math. 360 (2020), arXiv:1708.06263v3, p. 4; = [EM01, Theorem 5.1]): "Theorem 2.2.
[EM01, Theorem 5.1] For any stratum `H`, any configuration `C`, any compact set `B ⊂ R²`, any
`x ∈ H`, and any `α₁ > 1`, `|V_C(x) ∩ B| ≪_{H,B,α₁} ℓ(x)^{-α₁}`."  Here (p. 4) "Let `ℓ(x)` be the
Euclidean length of a shortest saddle connection in `x`", `V(x)` is the set of holonomy vectors
of saddle connections (p. 1), and `f ≪_A g` means `f ≤ C g` with `C` depending only on `A`
(p. 1).

Not stronger: the configuration "any saddle connection" (`V_C = V`), the compact set `B` a closed
disk of radius `R`, and `x` in the unit-area locus; the constant depends only on the stratum,
`R` and `α₁` (`𝔐` is a fixed model of the stratum).  `ℓ(x)^{-α₁}` is `𝔐.sysInv α₁ x`.  This is
exactly the body of `NRW20Thm22` (`Sec14_Billiards/CountingStatements.lean`). -/
axiom NRW20.saddle_count_bound (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (R α₁ : ℝ) (hα₁ : 1 < α₁) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x : unitAreaLocus A,
      ((saddleHol (𝔐.α (x : X)) ∩ Metric.closedBall 0 R).encard : ℝ≥0∞) ≤ C * 𝔐.sysInv α₁ x

/-- **[Vo03, Theorem 1.3]** (Vorobets, *Periodic geodesics on translation surfaces*,
arXiv:math/0307249v1, p. 2): "Theorem 1.3 Let `m` be the sum of multiplicities of singular
points of a translation surface `M`, and `S` be the area of `M`. Then there exists a cylinder of
periodic geodesics of length at most `β_m √S`, where `β_m = 2^{2^{4m}}`, and of area at least
`S/m`."

Not stronger: only the existence of one periodic (closed, nonsingular) geodesic is stated, for
the surfaces of ordinary strata of genus `≥ 2`.  This is exactly the body of
`Vo03Thm13` (`Sec14_Billiards/CountingStatements.lean`). -/
axiom Vo03.exists_closed_geodesic (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (x : unitAreaLocus A) : HasClosedGeodesic (𝔐.α (x : X))

/-- **[NRW20, Theorem 2.3], last sentence** (arXiv:1708.06263v3, pp. 4–5; attributed there to
[EM01, Theorem 5.2, Lemma 5.5] and [Vee98, Corollary 2.8]): "Theorem 2.3 … For any `x ∈ L`, and
for any `1 ≤ α₂ < 2`, (2.2) `sup_{t>0} π_L(Σ_t)(ℓ(x)^{-α₂}) < ∞`. The bound can be taken to be
uniform as `x` ranges over compact sets in `L`. Furthermore, for any locus `(L, μ)`, we have
`ℓ(·)^{-α₂} ∈ L¹(L, μ)`."  A locus (p. 1): "let `L ⊂ H` be the closure of a `G`-orbit in `H`. By
… [EM18, EMM15], `L` … is the support of a smooth ergodic probability measure `μ`, which we will
call the flat measure of `L`. We will refer to `(L, μ)` as a locus".

Not stronger: `μ` is an ergodic affine invariant probability measure; its support is the closure
of the orbit of `μ`-almost every point (ergodicity, second countability), so `(supp μ, μ)` is a
locus; the conclusion is integrability of `ℓ^{-α₂}` for `1 ≤ α₂ < 2`, nothing more. -/
theorem NRW20.systole_integrable (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (μ : Measure (unitAreaLocus A)) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (α₂ : ℝ) (h1 : 1 ≤ α₂) (h2 : α₂ < 2) :
    ∫⁻ x, 𝔐.sysInv α₂ x ∂μ ≠ ∞ :=
  Sat15.systole_integrable_of_circle hg hκ 𝔐 μ hμ herg α₂ h1 h2

/-- **[Fi17, Corollary 1.3 (i)]** (S. Filip, *Zero Lyapunov exponents and monodromy of the
Kontsevich–Zorich cocycle*, Duke Math. J. 166 (2017); arXiv:1410.2129v2, p. 4; the paper cites
it as "Corollary 1.7" — the numbering of the published version is to be checked): "Corollary
1.3 Let `M` be an affine invariant manifold of a stratum of flat surfaces. In particular, `M`
could be the whole stratum or a Teichmüller curve. (i) Let `p(TM)` be the subbundle of the
Kontsevich-Zorich cocycle corresponding to its tangent space. Then no zero exponents can occur
in `p(TM)`, or any of its Galois conjugates."  (The paper works "in some finite cover of a
stratum where orbifold issues do not appear", p. 6.)

Not stronger: `S : KZ.Spectrum A μ` lists exponents `χ` that are, by its field `filtration`,
forward growth rates (`KZ.HasForwardExponent`, along returns, modulo the relative directions
`V ∩ W`) of vectors of the tangent space `V` of `supp μ` in PaperLib's period charts, i.e.
Lyapunov exponents of the Kontsevich–Zorich cocycle on `V / (V ∩ W) = p(TM)` for the ergodic
affine measure `μ`; every `χ i` is attained (multiplicities `≥ 1`), at points of a set of full
`μ`-measure.  The conclusion is only that none of them is `0`. -/
axiom Fi17.no_zero_exponents (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (S : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) (i : Fin S.p) : S.χ i ≠ 0

end Axioms

section AxiomsCover

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- **[EFW18, Definition 2.2 and Theorem 1.2 (1)]** for the cocycle on the balanced space `B`
(Eskin–Filip–Wright, *The algebraic hull of the Kontsevich–Zorich cocycle*, Ann. of Math. 188
(2018); arXiv:1702.02074v2, pp. 3, 6).  Definition 2.2: "The algebraic hull for a cocycle
`V → X` over an `A`-action is the collection of all groups `G_x ⊂ GL(V_x)` such that `G_x` is
the largest group preserving the fibers of all the `A`-invariant line subbundles of tensor power
constructions on `V`."  Theorem 1.2: "Let `M` be an affine invariant submanifold. (1) The
algebraic hulls `A_{p(TM)}` and `A_{TM}` are the full group of endomorphisms that respect the
symplectic form, the tautological plane, and, in the case of `TM`, the kernel of the map `p` from
relative to absolute cohomology."  (Setting, §3.1: "an affine invariant submanifold `M` equipped
with a Lebesgue class probability measure, invariant and ergodic under `SL₂(R)`".)

Form used (`HullSymplectic`, the field `hull` of `StratumInputs`, tex 1034–1036): `B` is the
symplectic complement of the tautological plane in `p(TM)`, an invariant direct summand; every
symplectic endomorphism of `B`, extended by the identity on the tautological plane, respects the
symplectic form and the tautological plane, so it lies in the hull of `p(TM)`; a measurable family
of subspaces of polynomials of degree `≤ d` on frames of `B` that is equivariant under the
generators of `SL(2, ℝ)` is an invariant subbundle of a tensor construction (its determinant line
is an invariant line), hence preserved by the hull at almost every point.  Not stronger: the
source's premises (affine `μ`, ergodicity, measurability and invariance of the subbundle) are kept;
quantifying over `G : Cover` is legitimate because the (G) fields `Cover.chart`, `dev_smul`,
`dev_deck`, `ρ_K`, `bframe_*` force `balCocycle` to be the Kontsevich–Zorich cocycle on `B` in the
measurable frames `bframe` (on the full-measure set `G.good`), and the source is
frame-independent. -/
axiom EFW18.hull_balanced (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (G : Thm18.Cover (g := g) (κ := κ) μ) (m' k : ℕ) :
    HullSymplectic μ G.V.Jb G.balCocycle m' k

/-- **[EFW18, Definition 2.2 and Theorem 1.2 (1)]** for the relative cocycle on
`𝓑 = π⁻¹ B ⊂ TM`, in the form `StageRelV7.EFW18X` (verbatim source in the docstrings of
`EFW18X` and of `EFW18.hull_balanced`; also "An endomorphism respects `ker(p)` if it acts as the
identity on `ker(p)`; in that case it respects the symplectic form if the induced map on the
image in `H¹` preserves the symplectic form", p. 3).

Form used: the shears `v ↦ v + f(π v)`, `f : B → K`, act as the identity on `K = ker p ∩ TM`
and on the image in absolute cohomology, and (extended by the identity on the tautological plane,
an invariant complement of `𝓑` in `TM`) preserve the tautological plane, so they lie in the hull
`A_{TM}`; the annihilator of the essential span of an equivariant measurable frame family is an
invariant subbundle of the dual of `∧ⁿ𝓑` (a tensor construction).  Not stronger: `EFW18X` keeps
the source's premises (invariance and ergodicity of the measure, measurability of the family,
invariance of the subbundle) and concludes only that the shears preserve the annihilator at
almost every point; the affine hypothesis `hμ` is kept.  The parameter measure `ρ` of `EFW18X` is
s-finite, so that the annihilator family is a measurable invariant subbundle, which is what the
source constrains; for a `ρ` that is not s-finite the statement would be false
(`notes/design/AxiomSoundness.md`, item 15).  Quantifying over `I : StratumInputs` is
legitimate for the same reason as in `EFW18.hull_balanced` (the cover's (G) fields force
`relArel` to be the Kontsevich–Zorich cocycle on `𝓑` in a measurable frame, `ρ_K` making it the
identity on `K`). -/
axiom EFW18.shear_hull (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (μ : Measure (unitAreaLocus A)) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (I : Thm18.StratumInputs 𝔐 μ) (n : ℕ) : StageRelV7.EFW18X I μ n

end AxiomsCover

/-! ### The (X) fields, derived from the axioms -/

section Derived

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- The field `huniq` of `Thm18.Inputs` (`AffineUnique`), [EMM15, p. 2]; proved by
`Sat15.affine_ac` and ergodicity (`hg`, `hκ`, `CoverFacts` are not used). -/
theorem EMM15.affineUnique (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    [𝔐.CoverFacts] (x₀ : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀)) :
    BackwardMoments.AffineUnique g κ A x₀ μ := fun η hη hηe hηs =>
  have := hS.periodManifold
  have := hμ.2.1
  have := hη.2.1
  eq_of_absolutelyContinuous_of_ergodicSMul (G := SL(2, ℝ))
    (fun c => (measurePreserving_smul c η).map_eq)
    (Sat15.affine_ac (d := abelianPeriodDim g m) hη hμ (hηs.trans hsupp.symm))

/-- `-log sys`, the log-height `ℓr` of Lemma 11.4 ("the uniform systole moment", tex 4688;
ClosingPlan §1.6): `exp (p ℓr) = sys^{-p}`. -/
noncomputable def SurfaceModel.logSysInv (𝔐 : SurfaceModel g κ A) (y : unitAreaLocus A) : ℝ :=
  -Real.log (𝔐.sys (y : X))

lemma SurfaceModel.ofReal_exp_logSysInv_le (𝔐 : SurfaceModel g κ A) (y : unitAreaLocus A) :
    ENNReal.ofReal (Real.exp (1 * 𝔐.logSysInv y)) ≤ 𝔐.sysInv 1 y := by
  simp only [one_mul, SurfaceModel.logSysInv, SurfaceModel.sysInv, ENNReal.rpow_one]
  rcases lt_or_ge 0 (𝔐.sys (y : X)) with hs | hs
  · rw [Real.exp_neg, Real.exp_log hs, ENNReal.ofReal_inv_of_pos hs]
  · rw [ENNReal.ofReal_of_nonpos hs, ENNReal.inv_zero]
    exact le_top

/-- The (D) field `hℓr` for `ℓr = log sys⁻¹`: measurability along the diagonal orbit (the systole
is upper semicontinuous, `Background.upperSemicontinuous_sys`). -/
theorem SurfaceModel.measurable_logSysInv_smul (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) (k : ℕ) :
    Measurable fun x : unitAreaLocus A => 𝔐.logSysInv (SL2.aSL k • x) := by
  have h1 : Measurable fun x : unitAreaLocus A => 𝔐.sys (x : X) :=
    (Background.upperSemicontinuous_sys hg hκ 𝔐).measurable
  exact ((Real.measurable_log.comp h1).neg).comp (measurable_const_smul _)

/-- The (D) field `hinvR` of `Thm18.Inputs`: an affine invariant measure is
`SL(2, ℝ)`-invariant. -/
theorem Thm18.hinvR_of_affine (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (h : SL(2, ℝ)) :
    μ.map (fun x => h • x) = μ := by
  obtain ⟨_, _, hinv, -⟩ := hμ
  exact MeasureTheory.map_smul h μ

/-- **The field `hmom` of `Thm18.Inputs`**, with `ℓr = log sys⁻¹` and `pm = 1`: the exponential
moments of `ℓr` along `a_k` are bounded by `∫ sys⁻¹ dμ`, by `a_k`-invariance of `μ`.

The name is historical: this theorem uses **no axiom** of the project (it is the inequality
`exp(log sys⁻¹) ≤ sys⁻¹` and a change of variables; `#print axioms` gives only `propext`,
`Classical.choice`, `Quot.sound`).  The finiteness `∫ sys⁻¹ dμ < ∞` of the bound, which the
paper takes from [NRW20, Theorem 2.3, last sentence], is `NRW20.systole_integrable`; callers apply
it separately (e.g. `Thm18.backward_moment_criterion_top38`). -/
theorem NRW20.hmom_of_axiom (𝔐 : SurfaceModel g κ A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (k : ℕ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (1 * 𝔐.logSysInv (SL2.aSL k • x))) ∂μ ≤
      ∫⁻ x, 𝔐.sysInv 1 x ∂μ := by
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (1 * 𝔐.logSysInv (SL2.aSL k • x))) ∂μ
      ≤ ∫⁻ x, 𝔐.sysInv 1 (SL2.aSL k • x) ∂μ :=
        lintegral_mono fun x => 𝔐.ofReal_exp_logSysInv_le _
    _ = ∫⁻ x, 𝔐.sysInv 1 x ∂(μ.map fun x => SL2.aSL k • x) :=
        (lintegral_map_equiv (μ := μ) (𝔐.sysInv 1) (MeasurableEquiv.smul (SL2.aSL k))).symm
    _ = ∫⁻ x, 𝔐.sysInv 1 x ∂μ := by rw [Thm18.hinvR_of_affine μ hμ]

/-- [NRW20, Theorem 2.2] in the form in which Section 14 uses it. -/
theorem NRW20.thm22 : NRW20Thm22 := by
  intro g m κ X _ _ _ _ _ _ _ _ _ A _ hg hκ 𝔐 R α₁ hα₁
  exact NRW20.saddle_count_bound hg hκ 𝔐 R α₁ hα₁

/-- [Vo03, Theorem 1.3] in the form in which Section 14 uses it. -/
theorem Vo03.thm13 : Vo03Thm13 := by
  intro g m κ X _ _ _ _ _ _ _ _ _ A _ hg hκ 𝔐 x
  exact Vo03.exists_closed_geodesic hg hκ 𝔐 x

/-- **`KZ.Inputs` without the field `nonzero`**, which follows from [Fi17]
(`KZ.InputsX.toInputs`): the exponents given by the multiplicative ergodic theorem (`spec`), the
largest exponent (`top`), the symmetry (`symm`), and the data of Sections 3.2–3.4 (`block`). -/
structure KZ.InputsX (A : X → ℝ) [hS : IsAbelianStratum g κ A] (μ : Measure (unitAreaLocus A))
    where
  /-- the multiplicative ergodic theorem -/
  spec : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ
  /-- the largest exponent is `1`, with multiplicity one -/
  top : ∃ h : 0 < spec.p, spec.χ ⟨0, h⟩ = 1 ∧ spec.k ⟨0, h⟩ = 1
  /-- the spectrum is symmetric -/
  symm : ∀ i, spec.χ (Fin.rev i) = -spec.χ i ∧ spec.k (Fin.rev i) = spec.k i
  /-- the data of Sections 3.2–3.4 for every exponent on the balanced space -/
  block : ∀ i, 0 < spec.χ i → spec.χ i < 1 →
    ∃ N m' : ℕ, Nonempty (SimplicityData (unitAreaLocus A) N m' (spec.k i))

/-- The field `nonzero` of `KZ.Inputs` from [Fi17, Corollary 1.3 (i)] (`Fi17.no_zero_exponents`):
`KZ.InputsX` gives `KZ.Inputs`. -/
def KZ.InputsX.toInputs (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) {μ : Measure (unitAreaLocus A)}
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (H : KZ.InputsX (g := g) (m := m) (κ := κ) A μ) :
    KZ.Inputs (g := g) (m := m) (κ := κ) A μ :=
  { H with nonzero := Fi17.no_zero_exponents hg hκ μ hμ herg H.spec }

end Derived

section DerivedCover

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- The (X) field `EFW` of `Thm18.Inputs` from [EFW18] (`EFW18.shear_hull`). -/
theorem EFW18.EFW_of_axiom (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) {𝔐 : SurfaceModel g κ A}
    {μ : Measure (unitAreaLocus A)} (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (I : Thm18.StratumInputs 𝔐 μ) (n : ℕ) : StageRelV7.EFW18X I μ n :=
  EFW18.shear_hull hg hκ 𝔐 μ hμ I n

end DerivedCover

end RationalBilliards
