/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.L717_CentredCoordinates

/-!
# The recentering (7.8) of the coordinates of a stage

`Top38.cenH`: the map of (7.8) in the coordinates `(h, t, z)` (tex 2694–2701). The slicing identity
(7.7) holds for the centred coordinates when it holds for the plain ones (`sliceLinkZ_PsiCL`,
`sliceLink_PsiCL`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

/-! ## 1. The recentering (7.8) as a homeomorphism; transfer of the coordinate facts -/

namespace RationalBilliards
namespace Thm18
namespace Top38

open Dynamics Moduli StratumInputs GeomCoords Stage717 SheetInputs Meas77

section Recenter

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {w : ℕ}

/-- **the recentering (7.8) of the coordinates `(h, t, z)` at `c₁ = (h₀, t₀, z₀)`**, as a
homeomorphism: `x ↦ cenG c₁ • x = (h + h₀, e^{-h₀} t + t₀, e^{-h₀} z + z₀)` -/
noncomputable def cenH (c₁ : ℝ × ℝ × Q) : (ℝ × ℝ × Q) ≃ₜ (ℝ × ℝ × Q) where
  toFun x := cenG c₁ • x
  invFun y := (y.1 - c₁.1, Real.exp c₁.1 * (y.2.1 - c₁.2.1), Real.exp c₁.1 • (y.2.2 - c₁.2.2))
  left_inv x := by
    obtain ⟨h, t, z⟩ := x
    simp only [cenG_smul, add_sub_cancel_right, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul, smul_smul, one_smul]
  right_inv y := by
    obtain ⟨h, t, z⟩ := y
    simp only [cenG_smul, sub_add_cancel, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul, smul_smul, one_smul]
  continuous_toFun := by
    simp only [cenG_smul]
    fun_prop
  continuous_invFun := by fun_prop

/-- **the affine change of the free coordinate** `u ↦ e^{-h₀} u + u₀` of (7.8), as a
homeomorphism -/
noncomputable def affH (h₀ : ℝ) (u₀ : Fin w → ℝ) : (Fin w → ℝ) ≃ₜ (Fin w → ℝ) where
  toFun u := Real.exp (-h₀) • u + u₀
  invFun u := Real.exp h₀ • (u - u₀)
  left_inv u := by
    simp only [add_sub_cancel_right, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul]
  right_inv u := by
    simp only [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul,
      sub_add_cancel]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **the recentering (7.8) of all coordinates** at `c = ((h₀, t₀, z₀), u₀)`:
`((h, t, z), u) ↦ (cenG (h₀, t₀, z₀) • (h, t, z), e^{-h₀} u + u₀)` -/
noncomputable def recH (c : (ℝ × ℝ × Q) × (Fin w → ℝ)) :
    ((ℝ × ℝ × Q) × (Fin w → ℝ)) ≃ₜ ((ℝ × ℝ × Q) × (Fin w → ℝ)) :=
  (cenH c.1).prodCongr (affH c.1.1 c.2)

lemma recH_apply (c : (ℝ × ℝ × Q) × (Fin w → ℝ)) (x : (ℝ × ℝ × Q) × (Fin w → ℝ)) :
    recH c x = (cenG c.1 • x.1, Real.exp (-c.1.1) • x.2 + c.2) := rfl

end Recenter

section PsiCLRec

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

/-- **the centred stage coordinates are the uncentred ones after the recentering (7.8) at the
coordinates of the center** (definitional: `PsiCL = PsiC`, `PsiL = PsiN`) -/
lemma PsiCL_eq_PsiL_recH {dw dq : ℕ} (D : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (q : I.G.Mt)
    (x : (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) :
    PsiCL D lab q x = PsiL D lab q (recH (coordsN (D (lab (I.G.pr q))) q) x) := rfl

end PsiCLRec

end Top38
end Thm18
end RationalBilliards

namespace RationalBilliards
namespace Thm18
namespace Top38

open Dynamics Moduli StratumInputs GeomCoords Stage717 SheetInputs Meas77

section Transfer

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}
  {dq w : ℕ} {Ψ Ψ' : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin w → ℝ) → I.G.Mt}
  {c : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin w → ℝ)}

lemma recenter_eq (hΨ' : ∀ p x, Ψ' p x = Ψ p (recH (c p) x)) (p : I.G.Mt) :
    Ψ' p = Ψ p ∘ recH (c p) := funext fun x => hΨ' p x

/-- the recentred coordinates of a center are a measurable embedding if the coordinates are -/
lemma measurableEmbedding_recenter (hΨ' : ∀ p x, Ψ' p x = Ψ p (recH (c p) x)) {p : I.G.Mt}
    (h : MeasurableEmbedding (Ψ p)) : MeasurableEmbedding (Ψ' p) := by
  rw [recenter_eq hΨ' p]
  exact h.comp (recH (c p)).toMeasurableEquiv.measurableEmbedding

/-- the recentred coordinates of a center are continuous if the coordinates are -/
lemma continuous_recenter (hΨ' : ∀ p x, Ψ' p x = Ψ p (recH (c p) x)) {p : I.G.Mt}
    (h : Continuous (Ψ p)) : Continuous (Ψ' p) := by
  rw [recenter_eq hΨ' p]
  exact h.comp (recH (c p)).continuous

/-- the recentred coordinates of a center have the same range -/
lemma range_recenter (hΨ' : ∀ p x, Ψ' p x = Ψ p (recH (c p) x)) (p : I.G.Mt) :
    range (Ψ' p) = range (Ψ p) := by
  rw [recenter_eq hΨ' p, (recH (c p)).surjective.range_comp]

/-- the translations of the free coordinate of (7.7) by a dense family are translations by a
dense family in the recentred coordinates (`u ↦ e^{-h₀} u + u₀` conjugates `u ↦ u + v` to
`u ↦ u + e^{h₀} v`) -/
lemma tauPsi_recenter (hΨ' : ∀ p x, Ψ' p x = Ψ p (recH (c p) x)) {p : I.G.Mt}
    {τ : ℕ → I.G.Mt → I.G.Mt}
    (h : ∃ v : ℕ → Fin w → ℝ, DenseRange v ∧ ∀ i e u, τ i (Ψ p (e, u)) = Ψ p (e, u + v i)) :
    ∃ v : ℕ → Fin w → ℝ, DenseRange v ∧ ∀ i e u, τ i (Ψ' p (e, u)) = Ψ' p (e, u + v i) := by
  obtain ⟨v, hv, hτ⟩ := h
  refine ⟨fun i => Real.exp (c p).1.1 • v i, ?_, fun i e u => ?_⟩
  · have hs : Function.Surjective fun x : Fin w → ℝ => Real.exp (c p).1.1 • x := fun y =>
      ⟨Real.exp (-(c p).1.1) • y, by
        simp only [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]⟩
    exact hs.denseRange.comp hv (continuous_const_smul _)
  · rw [hΨ', hΨ', recH_apply, recH_apply, hτ]
    simp only
    congr 2
    rw [smul_add, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    abel

/-- **The coordinate facts (7.7) are invariant under the recentering (7.8)**: if `Ψ'` is `Ψ`
composed at every center `p` with the recentering at `c p` (an affine homeomorphism, translations
of the free coordinate conjugated to translations), then `Coord77` for `Ψ` gives `Coord77` for
`Ψ'` with the same translations `τ`: `hΨe`, `hΨc` by composition, `hrange` since the recentering
is onto, `hτΨ` with the dense family `e^{h₀} v`. -/
def coord77_recenter {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {S : Set (Measure (unitAreaLocus A))}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {B : Type} [MeasurableSpace B] {qc : I.G.Mt → B} {φ : (Fin w → ℝ) → ℝ≥0∞}
    (C : F77.Coord77 I ν lab S Wst qc φ Ψ) (hΨ' : ∀ p x, Ψ' p x = Ψ p (recH (c p) x)) :
    F77.Coord77 I ν lab S Wst qc φ Ψ' where
  hφ := C.hφ
  hφ1 := C.hφ1
  hΨe := C.hΨe.mono fun _ h hS => (h hS).mono fun _ hp => measurableEmbedding_recenter hΨ' hp
  hΨc := C.hΨc.mono fun _ h hS => (h hS).mono fun _ hp => continuous_recenter hΨ' hp
  hrange := C.hrange.mono fun _ h hS => (h hS).mono fun p hp => by
    rwa [range_recenter hΨ' p]
  τ := C.τ
  hτ := C.hτ
  hτqc := C.hτqc
  hτΦ := C.hτΦ
  hτΨ := C.hτΨ.mono fun _ h hS => (h hS).mono fun _ hp => tauPsi_recenter hΨ' hp

end Transfer

section TransferPsiCL

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}
  {dw dq : ℕ} {D : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

/-- **`Coord77` for the centred stage coordinates `PsiCL` from `Coord77` for the uncentred ones
`PsiL`**. -/
noncomputable def coord77_toPsiCL {ν : Measure (unitAreaLocus A)}
    {S : Set (Measure (unitAreaLocus A))}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {B : Type} [MeasurableSpace B] {qc : I.G.Mt → B} {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞}
    (C : F77.Coord77 I ν lab S Wst qc φ (PsiL D lab)) :
    F77.Coord77 I ν lab S Wst qc φ (PsiCL D lab) :=
  coord77_recenter C (c := fun q => coordsN (D (lab (I.G.pr q))) q) (PsiCL_eq_PsiL_recH D lab)

end TransferPsiCL

end Top38
end Thm18
end RationalBilliards

/-! ## 2. The slices of (7.7) under the recentering (7.8) -/

namespace RationalBilliards
namespace Thm18
namespace Top38

open Meas77 RaysV3

section SliceUnique

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-- **Uniqueness of the slices of a measure on `ℝ × (ℝ × Q)` at fixed time, up to a positive
finite scalar**: two disintegrations `(m₁, κ₁)`, `(m₂, κ₂)` of the same measure `Θ` over the time
`h` (the second one finite on balls almost surely) agree up to a positive finite factor at
`Θ`-almost every point: `κ₂ = (dm₁/dn)/(dm₂/dn) κ₁` with `n = m₁ + m₂` (Radon–Nikodym, tested on
a countable `π`-system of bounded open sets, `LabelMeas.TestBasis`).  This is the sense in which
the slices of tex 2686 ("Slicing first at `h`") are determined. -/
theorem ae_slices_unique (Θ : Measure (ℝ × ℝ × Q)) (m₁ m₂ : Measure ℝ) [SigmaFinite m₁]
    [SigmaFinite m₂] (κ₁ κ₂ : ℝ → Measure (ℝ × Q))
    (hκ₁ : ∀ B, MeasurableSet B → Measurable fun h => κ₁ h B)
    (hκ₂ : ∀ B, MeasurableSet B → Measurable fun h => κ₂ h B)
    (hd₁ : ∀ A B, MeasurableSet A → MeasurableSet B → Θ (A ×ˢ B) = ∫⁻ h in A, κ₁ h B ∂m₁)
    (hd₂ : ∀ A B, MeasurableSet A → MeasurableSet B → Θ (A ×ˢ B) = ∫⁻ h in A, κ₂ h B ∂m₂)
    (hf₂ : ∀ᵐ h ∂m₂, ∀ n : ℕ, κ₂ h (Metric.closedBall 0 n) ≠ ∞) :
    ∀ᵐ x ∂Θ, ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧ κ₂ x.1 = r • κ₁ x.1 := by
  obtain ⟨T⟩ := LabelMeas.TestBasis.nonempty (X := ℝ × Q)
  set n := m₁ + m₂ with hn
  have hac₁ : m₁ ≪ n := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hac₂ : m₂ ≪ n := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have e₁ : n.withDensity (m₁.rnDeriv n) = m₁ := Measure.withDensity_rnDeriv_eq m₁ n hac₁
  have e₂ : n.withDensity (m₂.rnDeriv n) = m₂ := Measure.withDensity_rnDeriv_eq m₂ n hac₂
  have hU : ∀ U ∈ T.S, ∀ᵐ h ∂n,
      m₁.rnDeriv n h * κ₁ h U = m₂.rnDeriv n h * κ₂ h U := by
    intro U hUS
    have hUm : MeasurableSet U := (T.isOpen U hUS).measurableSet
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      ((Measure.measurable_rnDeriv _ _).mul (hκ₁ U hUm))
      ((Measure.measurable_rnDeriv _ _).mul (hκ₂ U hUm)) fun A hA _ => ?_
    have h1 := setLIntegral_withDensity_eq_setLIntegral_mul n (Measure.measurable_rnDeriv m₁ n)
      (hκ₁ U hUm) hA
    have h2 := setLIntegral_withDensity_eq_setLIntegral_mul n (Measure.measurable_rnDeriv m₂ n)
      (hκ₂ U hUm) hA
    rw [e₁] at h1
    rw [e₂] at h2
    simp only [Pi.mul_apply] at h1 h2
    rw [← h1, ← h2, ← hd₁ A U hA hUm, ← hd₂ A U hA hUm]
  have hall : ∀ᵐ h ∂n, ∀ U ∈ T.S, m₁.rnDeriv n h * κ₁ h U = m₂.rnDeriv n h * κ₂ h U :=
    (ae_ball_iff T.countable).2 hU
  have h1 : ∀ᵐ h ∂m₁, (∀ U ∈ T.S, m₁.rnDeriv n h * κ₁ h U = m₂.rnDeriv n h * κ₂ h U) ∧
      m₁.rnDeriv n h < ∞ ∧ m₂.rnDeriv n h < ∞ ∧ 0 < m₁.rnDeriv n h := by
    filter_upwards [hac₁.ae_le hall, hac₁.ae_le (Measure.rnDeriv_lt_top m₁ n),
      hac₁.ae_le (Measure.rnDeriv_lt_top m₂ n), Measure.rnDeriv_pos hac₁] with h a b c d
    exact ⟨a, b, c, d⟩
  have h2 : ∀ᵐ h ∂m₂, 0 < m₂.rnDeriv n h ∧ ∀ k : ℕ, κ₂ h (Metric.closedBall 0 k) ≠ ∞ := by
    filter_upwards [Measure.rnDeriv_pos hac₂, hf₂] with h a b
    exact ⟨a, b⟩
  filter_upwards [ae_fst_of_ae Θ m₁ κ₁ hd₁ h1, ae_fst_of_ae Θ m₂ κ₂ hd₂ h2] with x hx hx'
  obtain ⟨heq, hf1, hf2, hp1⟩ := hx
  obtain ⟨hp2, hfin⟩ := hx'
  refine ⟨m₁.rnDeriv n x.1 / m₂.rnDeriv n x.1, (ENNReal.div_pos_iff.2 ⟨hp1.ne', hf2.ne⟩).ne',
    (ENNReal.div_lt_top hf1.ne hp2.ne').ne, ?_⟩
  refine Measure.ext_of_generateFrom_of_iUnion T.S T.B T.generate T.isPiSystem T.iUnion_B
    T.B_mem (fun i => ?_) fun U hUS => ?_
  · obtain ⟨r, hr⟩ := (T.isBounded _ (T.B_mem i)).subset_closedBall 0
    obtain ⟨k, hk⟩ := exists_nat_ge r
    exact ne_top_of_le_ne_top (hfin k)
      (measure_mono (hr.trans (Metric.closedBall_subset_closedBall hk)))
  · have e := heq U hUS
    rw [smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul, mul_assoc, e, ← mul_assoc,
      ENNReal.inv_mul_cancel hp2.ne' hf2.ne, one_mul]

end SliceUnique

section ThetaRec

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q] {w : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M]

lemma extract_smul (φ : (Fin w → ℝ) → ℝ≥0∞) {E : Type*} [MeasurableSpace E]
    (k : ℝ≥0∞) (lam : Measure (E × (Fin w → ℝ))) :
    extract φ (k • lam) = k • extract φ lam := by
  rw [extract, withDensity_smul_measure, Measure.map_smul _ measurable_fst.aemeasurable, extract]

lemma extract_prod (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ) {E : Type*}
    [MeasurableSpace E] (Θ : Measure E) [SFinite Θ] (ν : Measure (Fin w → ℝ)) [SFinite ν] :
    extract φ (Θ.prod ν) = (∫⁻ u, φ u ∂ν) • Θ := by
  ext s hs
  rw [extract_apply φ hφ _ hs]
  have e : slab (Θ.prod ν) s = Θ s • ν := by
    ext t ht
    rw [slab_apply _ _ ht, Measure.prod_prod, smul_apply, smul_eq_mul]
  rw [e, lintegral_smul_measure, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- Lebesgue measure on the free coordinate under the affine change `u ↦ e^{-h₀} u + u₀`, or its
inverse, is a positive finite multiple of Lebesgue measure -/
lemma map_affH_volume (h₀ : ℝ) (u₀ : Fin w → ℝ) :
    (∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ∞ ∧ (volume : Measure (Fin w → ℝ)).map (affH h₀ u₀) = k • volume) ∧
    ∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ∞ ∧
      (volume : Measure (Fin w → ℝ)).map (affH h₀ u₀).symm = k • volume := by
  constructor
  · obtain ⟨k, hk0, hkt, hk⟩ := SlicePL.map_affine_haar (volume : Measure (Fin w → ℝ)) volume
      (LinearEquiv.smulOfNeZero ℝ (Fin w → ℝ) (Real.exp (-h₀)) (Real.exp_pos _).ne')
    exact ⟨k, hk0, hkt, hk u₀⟩
  · obtain ⟨k, hk0, hkt, hk⟩ := SlicePL.map_affine_haar (volume : Measure (Fin w → ℝ)) volume
      (LinearEquiv.smulOfNeZero ℝ (Fin w → ℝ) (Real.exp h₀) (Real.exp_pos _).ne')
    refine ⟨k, hk0, hkt, ?_⟩
    rw [← hk (-(Real.exp h₀ • u₀))]
    congr 1
    funext u
    show Real.exp h₀ • (u - u₀) = _
    simp [sub_eq_add_neg]

omit [TopologicalSpace M] in
/-- **The enlarged measure (7.7) in recentred coordinates.**  If the coordinates `Ψ` of a
center are a measurable embedding and the leaf measure is `l = k (Θ ⊗ du) ∘ Ψ⁻¹` (formula (7.7)),
then the extraction of (7.7) in the recentred coordinates `Ψ ∘ recH c` is a finite multiple of
the image of `Θ` under the inverse recentering of `(h, t, z)` (the free coordinate only changes
the scalar, by the Jacobian of `u ↦ e^{-h₀} u + u₀`). -/
theorem theta77_recenter (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    {Ψ : (ℝ × ℝ × Q) × (Fin w → ℝ) → M} (hΨ : MeasurableEmbedding Ψ) {l : Measure M}
    {k : ℝ≥0∞} (Θ : Measure (ℝ × ℝ × Q)) [IsFiniteMeasureOnCompacts Θ]
    (h77 : l = k • (Θ.prod volume).map Ψ) (c : (ℝ × ℝ × Q) × (Fin w → ℝ)) :
    ∃ k' : ℝ≥0∞, k' ≠ ∞ ∧ theta77 φ (Ψ ∘ recH c) l = k' • Θ.map (cenH c.1).symm := by
  have hR : MeasurableEmbedding (Ψ ∘ recH c) :=
    hΨ.comp (recH c).toMeasurableEquiv.measurableEmbedding
  have hc1 : l.comap (Ψ ∘ recH c) = (l.comap Ψ).map (recH c).symm := by
    ext s hs
    rw [hR.comap_apply, Measure.map_apply (recH c).symm.measurable hs,
      hΨ.comap_apply, Set.image_comp, Homeomorph.preimage_symm]
  have hc2 : l.comap Ψ = k • Θ.prod volume := by
    ext s hs
    rw [hΨ.comap_apply, h77, smul_apply, Measure.map_apply hΨ.measurable
      (hΨ.measurableSet_image' hs), hΨ.injective.preimage_image, smul_apply]
  obtain ⟨k₂, -, hk₂t, hk₂⟩ := (map_affH_volume (w := w) c.1.1 c.2).2
  have hsymm : ((recH c).symm : _ → _) = Prod.map (cenH c.1).symm (affH c.1.1 c.2).symm := rfl
  have hext : extract φ (l.comap (Ψ ∘ recH c)) = (k * k₂) • Θ.map (cenH c.1).symm := by
    rw [hc1, hc2, Measure.map_smul _ (recH c).symm.measurable.aemeasurable, hsymm,
      ← Measure.map_prod_map Θ volume
      (cenH c.1).symm.measurable (affH c.1.1 c.2).symm.measurable, hk₂, extract_smul]
    have : SFinite (k₂ • (volume : Measure (Fin w → ℝ))) := inferInstance
    rw [extract_prod φ hφ, lintegral_smul_measure, hφ1, smul_eq_mul, mul_one, smul_smul]
  unfold theta77
  rw [hext]
  split_ifs with hfin
  · by_cases h0 : Θ.map (cenH c.1).symm = 0
    · exact ⟨0, ENNReal.zero_ne_top, by rw [h0, smul_zero, smul_zero]⟩
    · refine ⟨k * k₂, fun htop => h0 ?_, rfl⟩
      rw [htop] at hfin
      have hK : ∀ K, IsCompact K → Θ.map (cenH c.1).symm K = 0 := fun K hK => by
        have := hfin.lt_top_of_isCompact hK
        rw [smul_apply, smul_eq_mul] at this
        by_contra hne
        rw [ENNReal.top_mul hne] at this
        exact lt_irrefl _ this
      rw [← Measure.measure_univ_eq_zero, ← iUnion_compactCovering]
      exact measure_iUnion_null fun i => hK _ (isCompact_compactCovering _ i)
  · exact ⟨0, ENNReal.zero_ne_top, by rw [zero_smul]⟩

end ThetaRec

end Top38
end Thm18
end RationalBilliards

namespace RationalBilliards
namespace Thm18
namespace Top38

open Meas77 RaysV3

section SliceRec

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q] {w : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M]

omit [TopologicalSpace M] in
/-- **The slicing identity of (7.7) at one center is invariant under the recentering (7.8).**
Let `Ψ` be the coordinates of a center (a measurable embedding), `l` the leaf measure with
formula (7.7) `l = k (Θ ⊗ du) ∘ Ψ⁻¹`, `Θ = theta77 φ Ψ l`, and suppose that for `Θ`-a.e. `x` and
a.e. `u` the slice of `Θ` at time `x.1` is an affine image of `ζ (Ψ (x, u))` up to a positive
finite scalar.  Then the same holds for the recentred coordinates `Ψ' = Ψ ∘ recH c` and
`Θ' = theta77 φ Ψ' l`.  Proof: `Θ'` is a finite multiple of the image of `Θ` under the inverse
recentering `(h, t, z) ↦ (h - h₀, e^{h₀}((t, z) - (t₀, z₀)))` (`theta77_recenter`); this gives a
disintegration of `Θ'` by the shifted slices of `Θ` pushed by the affine map of `(t, z)`, which
agrees with the chosen slices of `Θ'` up to positive finite scalars almost everywhere
(`ae_slices_unique`); the almost-everywhere quantifiers transfer since the recentering of `(h, t,
z)` and of `u` are homeomorphisms with Lebesgue measure mapped to a multiple of itself. -/
theorem slice_recenter {ζ : M → Measure (ℝ × Q)} (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ)
    (hφ1 : ∫⁻ u, φ u = 1) {Ψ Ψ' : (ℝ × ℝ × Q) × (Fin w → ℝ) → M} (hΨ : MeasurableEmbedding Ψ)
    {l : Measure M} {k : ℝ≥0∞} (h77 : l = k • ((theta77 φ Ψ l).prod volume).map Ψ)
    (c : (ℝ × ℝ × Q) × (Fin w → ℝ)) (hΨ' : Ψ' = Ψ ∘ recH c)
    (SL : ∀ᵐ x ∂(theta77 φ Ψ l), ∀ᵐ u ∂(volume : Measure (Fin w → ℝ)),
      ∃ (L : (ℝ × Q) ≃ₗ[ℝ] (ℝ × Q)) (v : ℝ × Q) (a : ℝ≥0∞), a ≠ 0 ∧ a ≠ ∞ ∧
        sliceK (theta77 φ Ψ l) x.1 = a • ((ζ (Ψ (x, u))).map fun z => L z + v)) :
    ∀ᵐ x ∂(theta77 φ Ψ' l), ∀ᵐ u ∂(volume : Measure (Fin w → ℝ)),
      ∃ (L : (ℝ × Q) ≃ₗ[ℝ] (ℝ × Q)) (v : ℝ × Q) (a : ℝ≥0∞), a ≠ 0 ∧ a ≠ ∞ ∧
        sliceK (theta77 φ Ψ' l) x.1 = a • ((ζ (Ψ' (x, u))).map fun z => L z + v) := by
  subst hΨ'
  set Θ := theta77 φ Ψ l with hΘdef
  obtain ⟨k', hk't, hΘ'⟩ := theta77_recenter φ hφ hφ1 hΨ Θ h77 c
  by_cases hk0 : k' = 0
  · have h0 : theta77 φ (Ψ ∘ recH c) l = 0 := by rw [hΘ', hk0, zero_smul]
    rw [ae_iff]
    exact measure_mono_null (subset_univ _) (by simp [h0])
  set c₁ := c.1 with hc₁
  -- the second disintegration of `Θ'`: shifted slices of `Θ` pushed by the affine map
  set Aff : ℝ × Q → ℝ × Q := fun y => Real.exp c₁.1 • (y - c₁.2) with hAffdef
  have hAff : Measurable Aff := by
    have : Continuous Aff := by fun_prop
    exact this.measurable
  set m₂ : Measure ℝ := (sliceM Θ).map fun h => h - c₁.1 with hm₂
  set κ₂ : ℝ → Measure (ℝ × Q) := fun h => k' • (sliceK Θ (h + c₁.1)).map Aff with hκ₂def
  have hκ₂ : ∀ B, MeasurableSet B → Measurable fun h => κ₂ h B := fun B hB => by
    simp only [κ₂, smul_apply, Measure.map_apply hAff hB, smul_eq_mul]
    exact ((measurable_sliceK Θ _ (hAff hB)).comp (measurable_add_const _)).const_mul _
  have hpre : ∀ (A : Set ℝ) (B : Set (ℝ × Q)), (cenH c₁).symm ⁻¹' (A ×ˢ B) =
      ((fun h => h - c₁.1) ⁻¹' A) ×ˢ (Aff ⁻¹' B) := by
    intro A B
    ext ⟨h, t, z⟩
    exact Iff.rfl
  have hd₂ : ∀ A B, MeasurableSet A → MeasurableSet B →
      theta77 φ (Ψ ∘ recH c) l (A ×ˢ B) = ∫⁻ h in A, κ₂ h B ∂m₂ := by
    intro A B hA hB
    have hm : Measurable fun h : ℝ => h - c₁.1 := measurable_sub_const _
    rw [hΘ', smul_apply, smul_eq_mul, Measure.map_apply (cenH c₁).symm.measurable (hA.prod hB),
      hpre, slice_apply Θ (hm hA) (hAff hB), setLIntegral_map hA (hκ₂ B hB) hm]
    simp only [κ₂, smul_apply, Measure.map_apply hAff hB, smul_eq_mul, sub_add_cancel]
    rw [lintegral_const_mul _ (measurable_sliceK Θ _ (hAff hB))]
  have huniq := ae_slices_unique (theta77 φ (Ψ ∘ recH c) l) m₂ (sliceM (theta77 φ (Ψ ∘ recH c) l))
    κ₂ (sliceK (theta77 φ (Ψ ∘ recH c) l)) hκ₂ (measurable_sliceK _) hd₂
    (fun A B hA hB => slice_apply _ hA hB)
    (ae_slices_fin _ _ _ (measurable_sliceK _) (fun A B hA hB => slice_apply _ hA hB))
  -- the slicing identity of `Θ` at the recentred points
  have hSL' : ∀ᵐ x' ∂(theta77 φ (Ψ ∘ recH c) l), ∀ᵐ u ∂(volume : Measure (Fin w → ℝ)),
      ∃ (L : (ℝ × Q) ≃ₗ[ℝ] (ℝ × Q)) (v : ℝ × Q) (a : ℝ≥0∞), a ≠ 0 ∧ a ≠ ∞ ∧
        sliceK Θ (cenH c₁ x').1 = a • ((ζ (Ψ (cenH c₁ x', u))).map fun z => L z + v) := by
    rw [hΘ']
    refine Measure.ae_smul_measure ?_ _
    refine ((cenH c₁).symm.toMeasurableEquiv.measurableEmbedding.ae_map_iff).2 ?_
    filter_upwards [SL] with x hx
    have e : cenH c₁ ((cenH c₁).symm.toMeasurableEquiv x) = x := (cenH c₁).apply_symm_apply x
    rw [e]
    exact hx
  -- the free coordinate
  obtain ⟨k₃, -, -, hk₃⟩ := (map_affH_volume (w := w) c.1.1 c.2).1
  have hu : ∀ {P : (Fin w → ℝ) → Prop}, (∀ᵐ u ∂(volume : Measure (Fin w → ℝ)), P u) →
      ∀ᵐ u ∂(volume : Measure (Fin w → ℝ)), P (affH c.1.1 c.2 u) := by
    intro P hP
    have := (affH c.1.1 c.2).toMeasurableEquiv.measurableEmbedding.ae_map_iff
      (μ := (volume : Measure (Fin w → ℝ))) (p := P)
    refine this.1 ?_
    have e : (volume : Measure (Fin w → ℝ)).map (affH c.1.1 c.2).toMeasurableEquiv =
        k₃ • volume := hk₃
    rw [e]
    exact Measure.ae_smul_measure hP _
  filter_upwards [huniq, hSL'] with x' hr hx'
  obtain ⟨r, hr0, hrt, hr⟩ := hr
  filter_upwards [hu hx'] with u ⟨L, v, a, ha0, hat, heq⟩
  have hLv : Measurable fun z : ℝ × Q => L z + v :=
    (L.toContinuousLinearEquiv.continuous.add continuous_const).measurable
  refine ⟨L.trans (LinearEquiv.smulOfNeZero ℝ (ℝ × Q) (Real.exp c₁.1) (Real.exp_pos _).ne'),
    Real.exp c₁.1 • (v - c₁.2), r * k' * a, ?_, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero hr0 hk0) ha0
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hrt hk't) hat
  · have e1 : (cenH c₁ x').1 = x'.1 + c₁.1 := rfl
    rw [hr]
    simp only [κ₂]
    rw [← e1, heq, Measure.map_smul _ hAff.aemeasurable, Measure.map_map hAff hLv, smul_smul,
      smul_smul]
    have e2 : Aff ∘ (fun z => L z + v) = fun z =>
        (L.trans (LinearEquiv.smulOfNeZero ℝ (ℝ × Q) (Real.exp c₁.1) (Real.exp_pos _).ne')) z +
          Real.exp c₁.1 • (v - c₁.2) := by
      funext z
      simp only [Function.comp_apply, Aff, LinearEquiv.trans_apply,
        LinearEquiv.smulOfNeZero_apply, add_sub_assoc, smul_add]
    rw [e2, mul_assoc]
    rfl

end SliceRec

end Top38
end Thm18
end RationalBilliards

namespace RationalBilliards
namespace Thm18
namespace Top38

open Dynamics Moduli StratumInputs GeomCoords Stage717 SheetInputs Meas77 RaysV3

section SliceStratum

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

/-- **The slicing identity of (7.7) (`CDQ.SliceLinkZ`) is invariant under the recentering
(7.8)**: if `Ψ'` is `Ψ` recentred at every center `p` (at `c p`), `Ψ p` is a measurable embedding
and formula (7.7) holds for `Ψ` at almost every center, then the slicing identity for `Ψ` gives
the slicing identity for `Ψ'` (`slice_recenter` at each center).  Hypotheses: `hφ, hφ1` (D: the
bump, tex 2690), `hemb` (G: the coordinates are a measurable embedding, tex 2681–2683, 2691),
`h77` (formula (7.7), derived on the stratum by `F77.Coord77.h77S`), `SL` (G: the slicing
identity, tex 2686, 2532–2533). -/
theorem sliceLinkZ_recenter {dq w : ℕ} (ζ : I.G.Mt → Measure (Tq dq))
    (η : Measure (unitAreaLocus A)) {B : Type*} (qc : I.G.Mt → B) (lc : B → Measure I.G.Mt)
    (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    {Ψ Ψ' : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin w → ℝ) → I.G.Mt}
    {c : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin w → ℝ)}
    (hΨ' : ∀ p x, Ψ' p x = Ψ p (recH (c p) x))
    (hemb : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (Ψ p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ k : ℝ≥0∞,
      lc (qc p) = k • ((theta77 φ (Ψ p) (lc (qc p))).prod volume).map (Ψ p))
    (SL : CDQ.SliceLinkZ ζ η qc lc φ Ψ) : CDQ.SliceLinkZ ζ η qc lc φ Ψ' := by
  unfold CDQ.SliceLinkZ at SL ⊢
  filter_upwards [hemb, h77, SL] with p he hk hp
  obtain ⟨k, hk⟩ := hk
  exact slice_recenter φ hφ hφ1 he hk (c p) (recenter_eq hΨ' p) hp

/-- **`SliceLinkZ` for the centred stage coordinates `PsiCL` from `SliceLinkZ` for the uncentred
ones `PsiL`**, given (7.7) for `PsiL` at almost every center -/
theorem sliceLinkZ_PsiCL {dw dq : ℕ} (D : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (ζ : I.G.Mt → Measure (Tq dq))
    (η : Measure (unitAreaLocus A)) {B : Type*} (qc : I.G.Mt → B) (lc : B → Measure I.G.Mt)
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hemb : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiL D lab p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ k : ℝ≥0∞,
      lc (qc p) = k • ((theta77 φ (PsiL D lab p) (lc (qc p))).prod volume).map (PsiL D lab p))
    (SL : CDQ.SliceLinkZ ζ η qc lc φ (PsiL D lab)) :
    CDQ.SliceLinkZ ζ η qc lc φ (PsiCL D lab) :=
  sliceLinkZ_recenter ζ η qc lc φ hφ hφ1 (c := fun q => coordsN (D (lab (I.G.pr q))) q)
    (PsiCL_eq_PsiL_recH D lab) hemb h77 SL

/-- **`SliceLink` (the slicing identity of (7.7) with the centered measures `θ` of the coordinate
data) for the centred coordinates `PsiCL` from `SliceLink` for `PsiL`**, given (7.7) for `PsiL` at
almost every center (`SliceLink` is `SliceLinkZ` of `zetaU`) -/
theorem sliceLink_PsiCL {dw dq dw' : ℕ} (D : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (D' : I.CoordData dw' dq)
    (η : Measure (unitAreaLocus A)) {B : Type*} (qc : I.G.Mt → B) (lc : B → Measure I.G.Mt)
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hemb : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiL D lab p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ k : ℝ≥0∞,
      lc (qc p) = k • ((theta77 φ (PsiL D lab p) (lc (qc p))).prod volume).map (PsiL D lab p))
    (SL : SliceLink D' η qc lc φ (PsiL D lab)) : SliceLink D' η qc lc φ (PsiCL D lab) :=
  sliceLinkZ_PsiCL D lab (D'.zetaU η) η qc lc φ hφ hφ1 hemb h77 SL

end SliceStratum

end Top38
end Thm18
end RationalBilliards
