/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.L717_FromDiscreteness

/-!
# Lemma 7.14 for the mixed line on the stratum

The slicing identity of (7.7) for the centred quotient measures (`SliceLink0`), and the form with
retained centres almost everywhere that follows from it (`sliceLink_of_retained`). Paper: tex
2585–2609, 2629–2657, 4117–4124.
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace MixedLine714

open Thm18 Thm18.StratumInputs Dynamics Moduli Centered LabelMeas Units2

/-! ## 1. The sheared coordinate data: the mixed line as the scalar line -/

/-! ### Full rank and injectivity of a frame -/

section Frame

variable {n ι : Type*} [Fintype n] [Fintype ι] [DecidableEq ι]

lemma det_gram_ne_zero_iff (Z : Matrix n ι ℝ) :
    (Zᵀ * Z).det ≠ 0 ↔ Function.Injective Z.mulVec := by
  constructor
  · intro h a b hab
    have hu : IsUnit (Zᵀ * Z) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
    have h2 : (Zᵀ * Z) *ᵥ a = (Zᵀ * Z) *ᵥ b := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hab]
    exact (Matrix.mulVec_injective_iff_isUnit.2 hu) h2
  · intro hinj
    have hu : IsUnit ((Zᵀ * Z).det) := by
      rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
      intro v w hvw
      apply hinj
      have h0 : (Zᵀ * Z).mulVec (v - w) = 0 := by
        rw [Matrix.mulVec_sub, hvw, sub_self]
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.conjTranspose_mul_self_mulVec_eq_zero, Matrix.mulVec_sub] at h0
      exact sub_eq_zero.1 h0
    exact hu.ne_zero

end Frame

/-! ### The sheared coordinate data -/

section ShearData

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ}

variable {dw dq : ℕ} (Dl : I.CoordData dw dq) (lv : I.G.Cmp → Fin dq → ℝ) (hlv : Measurable lv)

lemma full_iff_injective {dw dq : ℕ} (D : I.CoordData dw dq) (p : I.G.Mt) :
    D.Full p ↔ Function.Injective (D.Z p).mulVec :=
  det_gram_ne_zero_iff _

end ShearData

/-! ## 4. The slice link of the enlarged data -/

section Slice

open RaysV3 Meas77

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ}

/-- **The slicing identity of (7.7) for the centered quotient measures** (G): as
`StageRaysV3.SliceLink`, but with the quotient measure `ζ₀` of the larger-coset leaf at the slice
point (defined at every center: "recover the latter measure using a compact bump function of
integral one in the `W` coordinate", tex 2473–2474) instead of its retained version `zetaU` (which
is the point mass at the discarded centers).  At almost every center `p`, for `Θ_p`-almost every
`x = (h, t, z)` and almost every free coordinate `u`, the slice of `Θ_p` at time `h` is, up to an
invertible affine change of `W⁺/W` and a positive finite scalar, the quotient measure of the
larger-coset leaf at the point `Ψ p (x, u)`: "Slicing first at `h` and then at `(t, z)` gives
precisely the previous cosets" (tex 2686); "At another center of the same larger coset the measure
is its translate, when expressed in the same units" (tex 2532–2533); the change of coordinates
(7.8) (tex 2697–2703) is affine with "Only a constant Jacobian … from `u`".  Unlike `SliceLink`,
this statement contains no claim that the slice points are retained (flat volume along `W̃`), which
is the content proved here (`sliceLink_of_retained`). -/
def SliceLink0 {dw dq : ℕ} (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    {B : Type*} (qc : I.G.Mt → B) (lc : B → Measure I.G.Mt) {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞) (Ψ : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin w → ℝ) → I.G.Mt) :
    Prop :=
  ∀ᵐ p ∂(I.G.lift η), ∀ᵐ x ∂(theta77 φ (Ψ p) (lc (qc p))),
    ∀ᵐ u ∂(volume : Measure (Fin w → ℝ)), ∃ (L : (ℝ × (Fin dq → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin dq → ℝ)))
      (v : ℝ × (Fin dq → ℝ)) (a : ℝ≥0∞), a ≠ 0 ∧ a ≠ ∞ ∧
      sliceK (theta77 φ (Ψ p) (lc (qc p))) x.1 =
        a • ((D.ζ₀ η (Ψ p (x, u))).map fun z => L z + v)

/-- **`SliceLink` from the slicing identity and retained centers almost everywhere**: if almost
every center (for the counting lift) is retained, then by (7.7) so are `Θ_p ⊗ du`-almost all points
`Ψ p (x, u)` of the leaf through almost every center (`ae_ae_leaf`, the nonzero scalar of (7.7)),
and there `zetaU = ζ₀`.  Hypotheses: `hdis` (D: the enlarged disintegration); `hΨ` (G: measurable
coordinates); `h77` (formula (7.7)); `SL0` (G: `SliceLink0`); `hG` (retained centers a.e., from
good centers a.e., `ae_mem_GsetU`). -/
theorem sliceLink_of_retained {dw dq : ℕ} (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    {B : Type*} [MeasurableSpace B] {qc : I.G.Mt → B} {νc : Measure B}
    {lc : B → Measure I.G.Mt} (hdis : IsFiberDisintegration (I.G.lift η) qc νc lc) {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin w → ℝ) → I.G.Mt)
    (hΨ : ∀ p, Measurable (Ψ p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lc (qc p) = c • ((theta77 φ (Ψ p) (lc (qc p))).prod
        (volume : Measure (Fin w → ℝ))).map (Ψ p))
    (SL0 : SliceLink0 D η qc lc φ Ψ)
    (hG : ∀ᵐ q ∂(I.G.lift η), q ∈ D.GsetU η) :
    SliceLink D η qc lc φ Ψ := by
  filter_upwards [I.ae_leaf_ne_zero hdis, SL0, ae_ae_leaf hdis hG, h77] with p hl0 hsl hgood
    ⟨c, hc⟩
  set Θ := theta77 φ (Ψ p) (lc (qc p)) with hΘ
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hl0 hc
  have hgood' : ∀ᵐ y ∂(Θ.prod (volume : Measure (Fin w → ℝ))), Ψ p y ∈ D.GsetU η := by
    rw [hc, Measure.ae_ennreal_smul_measure_iff hc0] at hgood
    exact ae_of_ae_map (hΨ p).aemeasurable hgood
  filter_upwards [Measure.ae_ae_of_ae_prod hgood', hsl] with x hx hx'
  filter_upwards [hx, hx'] with u hu hu'
  obtain ⟨L, v, a, ha0, hat, hκ⟩ := hu'
  exact ⟨L, v, a, ha0, hat, by rw [D.zetaU_of_mem η hu]; exact hκ⟩

end Slice

end MixedLine714
end RationalBilliards
