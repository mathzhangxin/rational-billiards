/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.CanonicalStage
import RationalBilliards.Sec07_Leaves.L716_FromBoxes

/-!
# Labels, coordinates and section leaves along the diagonal flow

`a_t` carries labels to labels (Definition 2.4, `BoxFlow.isLabel_map_aSL`); the section coordinates
are carried by a flat linear map (Lemma 7.2, `BoxFlow.flat_transport`); the disintegration over the
components pulls back to one, so that a section leaf at `τ_t b` is the flat transport of the leaf
at `b` (`BoxFlow.secLeaf_pull_map`). Paper: tex 2649–2654, 2650.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Thm18
namespace BoxFlow

open Dynamics Moduli CanonStage GeomCoords

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ}
  {dw dq : ℕ} {k : ℕ}

/-! ## A5. The fix: the shortest representative, not normalized -/

/-- **The scalar coordinate (7.3) does not see the free directions** ("The free directions do not
affect the multiplier", tex 2648): when the frame of `W` at the component is first-row and spans
a subspace of `span(y, A)` and the coordinates are full, the shortest representative has the
scalar coordinate of `e`. -/
theorem csc_shortDir (D : I.CoordData dw dq) (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ)
    (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (p : I.G.Mt)
    (h : I.G.comp p ∈ I.G.completeC → D.Full p ∧
      (∀ c, I.G.V.Ωf (WF (I.G.comp p) *ᵥ c) (I.G.secY (I.G.comp p)) = 0) ∧
      LinearMap.range (WF (I.G.comp p)).mulVecLin ≤ LinearMap.range (Mw D p).mulVecLin) :
    D.csc (shortDir WF e) p = D.csc e p := by
  by_cases hc : I.G.comp p ∈ I.G.completeC
  · obtain ⟨hF, hWy, hle⟩ := h hc
    obtain ⟨u, hu⟩ := hle (secι_shortDir_sub_mem e hc hWy)
    change Mw D p *ᵥ u = _ at hu
    have h1 : I.G.secι (I.G.comp p) (shortDir WF e (I.G.comp p)) =
        I.G.secι (I.G.comp p) (e (I.G.comp p)) - D.Z p *ᵥ cz 0 0 u := by
      rw [← Mw_mulVec_eq_Z, hu]; abel
    simp only [StratumInputs.CoordData.csc]
    rw [h1, Matrix.mulVec_sub, D.Lm_Z_mulVec hF, Pi.sub_apply]
    simp [cz]
  · simp only [StratumInputs.CoordData.csc, I.G.secι_of_not_complete hc, LinearMap.zero_apply]

/-- the multiplier per unit of the shortest representative is that of `e` -/
theorem Mup_shortDir (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (WF : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin k) ℝ)
    (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (p : I.G.Mt)
    (h : I.G.comp p ∈ I.G.completeC → D.Full p ∧
      (∀ c, I.G.V.Ωf (WF (I.G.comp p) *ᵥ c) (I.G.secY (I.G.comp p)) = 0) ∧
      LinearMap.range (WF (I.G.comp p)).mulVecLin ≤ LinearMap.range (Mw D p).mulVecLin) :
    D.Mup η (shortDir WF e) p = D.Mup η e p := by
  simp only [StratumInputs.CoordData.Mup, csc_shortDir D WF e p h]

/-! ## B1. Labels along the diagonal flow; the earlier law -/

section LabelsFlow

open BackwardMoments

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]

private lemma aSL_mul_neg (t : ℝ) : SL2.aSL t * SL2.aSL (-t) = 1 := by
  rw [SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero]

private lemma aSL_neg_mul (t : ℝ) : SL2.aSL (-t) * SL2.aSL t = 1 := by
  rw [SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero]

/-- `a_t` normalizes the horocycle group -/
theorem aSL_conj_mem (t : ℝ) {g : SL(2, ℝ)} (hg : g ∈ horocycleSubgroup) :
    SL2.aSL t * g * SL2.aSL (-t) ∈ horocycleSubgroup := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rw [mul_assoc, uSL_mul_aSL', ← mul_assoc, aSL_mul_neg, one_mul]
    exact uSL_mem_horocycleSubgroup _
  | one => rw [mul_one, aSL_mul_neg]; exact one_mem _
  | mul x y _ _ hx hy =>
    have e : SL2.aSL t * (x * y) * SL2.aSL (-t) =
        (SL2.aSL t * x * SL2.aSL (-t)) * (SL2.aSL t * y * SL2.aSL (-t)) := by
      simp only [mul_assoc]
      rw [← mul_assoc (SL2.aSL (-t)) (SL2.aSL t), aSL_neg_mul, one_mul]
    rw [e]; exact mul_mem hx hy
  | inv x _ hx =>
    have e : SL2.aSL t * x⁻¹ * SL2.aSL (-t) = (SL2.aSL t * x * SL2.aSL (-t))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      simp only [mul_assoc]
      rw [← mul_assoc (SL2.aSL (-t)) (SL2.aSL t), aSL_neg_mul, one_mul, ← mul_assoc x⁻¹ x,
        inv_mul_cancel, one_mul, aSL_mul_neg]
    rw [e]; exact inv_mem hx

omit [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [ContinuousSMul SL(2, ℝ) Z] in
private lemma smul_aSL_comm (t : ℝ) (c : SL(2, ℝ)) (z : Z) :
    c • SL2.aSL t • z = SL2.aSL t • (SL2.aSL (-t) * c * SL2.aSL t) • z := by
  rw [← mul_smul, ← mul_smul, ← mul_assoc, ← mul_assoc, aSL_mul_neg, one_mul]

/-- `a_t` carries a positive-time generic point of `η` to one of `(a_t)_* η` -/
theorem isPositiveGeneric_map_aSL (t : ℝ) {η : Measure Z} {z : Z}
    (h : IsPositiveGeneric η z) :
    IsPositiveGeneric (η.map fun y => SL2.aSL t • y) (SL2.aSL t • z) := by
  intro φ
  set ψ : Z →ᵇ ℝ := φ.compContinuous ⟨fun y => SL2.aSL t • y, continuous_const_smul _⟩
  have hψ : ∀ y, ψ y = φ (SL2.aSL t • y) := fun y => rfl
  have hint : ∫ y, φ y ∂(η.map fun y => SL2.aSL t • y) = ∫ y, ψ y ∂η :=
    integral_map (continuous_const_smul (SL2.aSL t)).measurable.aemeasurable
      φ.continuous.aestronglyMeasurable
  rw [hint]
  set c : ℝ := Real.exp (-2 * t) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hpt : ∀ s : ℝ, φ (SL2.uSL s • SL2.aSL t • z) = ψ (SL2.uSL (c * s) • z) := by
    intro s
    rw [hψ, ← mul_smul, uSL_mul_aSL', mul_smul]
  have heq : ∀ T : ℝ, T⁻¹ * ∫ s in (0 : ℝ)..T, φ (SL2.uSL s • SL2.aSL t • z) =
      (c * T)⁻¹ * ∫ r in (0 : ℝ)..(c * T), ψ (SL2.uSL r • z) := by
    intro T
    simp_rw [hpt]
    rw [intervalIntegral.integral_comp_mul_left (fun r => ψ (SL2.uSL r • z)) hc0.ne',
      mul_zero, smul_eq_mul, mul_inv, ← mul_assoc, mul_comm T⁻¹ c⁻¹]
  simp_rw [heq]
  exact (h ψ).comp (tendsto_id.const_mul_atTop hc0)

/-- `a_t` carries a `U`-ergodic measure to a `U`-ergodic measure (`a_t` normalizes `U`) -/
theorem ergodicSMul_map_aSL (t : ℝ) {η : Measure Z}
    (h : ErgodicSMul horocycleSubgroup Z η) :
    ErgodicSMul horocycleSubgroup Z (η.map fun y => SL2.aSL t • y) := by
  have hm : ∀ g : SL(2, ℝ), Measurable fun y : Z => g • y :=
    fun g => (continuous_const_smul g).measurable
  have hconj : ∀ c : horocycleSubgroup,
      SL2.aSL (-t) * (c : SL(2, ℝ)) * SL2.aSL t ∈ horocycleSubgroup := fun c => by
    have := aSL_conj_mem (-t) c.2
    rwa [neg_neg] at this
  have hpre : ∀ (c : horocycleSubgroup) (s : Set Z),
      (fun y => SL2.aSL t • y) ⁻¹' ((fun y => c • y) ⁻¹' s) =
        (fun y => (⟨_, hconj c⟩ : horocycleSubgroup) • y) ⁻¹'
          ((fun y => SL2.aSL t • y) ⁻¹' s) := by
    intro c s
    ext y
    simp only [mem_preimage, Subgroup.smul_def]
    rw [smul_aSL_comm t (c : SL(2, ℝ)) y]
  have hinvm : SMulInvariantMeasure horocycleSubgroup Z (η.map fun y => SL2.aSL t • y) := by
    refine ⟨fun c s hs => ?_⟩
    have hmc : Measurable fun x : Z => c • x := hm (c : SL(2, ℝ))
    rw [Measure.map_apply (hm _) (hmc hs), Measure.map_apply (hm _) hs, hpre c s]
    exact h.toSMulInvariantMeasure.measure_preimage_smul _ ((hm _) hs)
  refine ⟨fun {s} hs hinv => ?_⟩
  · set s' := (fun y => SL2.aSL t • y) ⁻¹' s
    have hQ : QuasiMeasurePreserving (fun y => SL2.aSL t • y) η
        (η.map fun y => SL2.aSL t • y) :=
      (MeasurePreserving.mk (hm _) rfl).quasiMeasurePreserving
    have hinv' : ∀ c : horocycleSubgroup, (fun y => c • y) ⁻¹' s' =ᵐ[η] s' := by
      intro c
      set c'' : horocycleSubgroup := ⟨_, aSL_conj_mem t c.2⟩
      have e : (fun y => c • y) ⁻¹' s' =
          (fun y => SL2.aSL t • y) ⁻¹' ((fun y => c'' • y) ⁻¹' s) := by
        ext y
        simp only [s', c'', mem_preimage, Subgroup.smul_def]
        rw [← mul_smul, ← mul_smul, mul_assoc, aSL_neg_mul, mul_one]
      rw [e]
      exact hQ.preimage_ae_eq (hinv c'')
    have h1 := h.aeconst_of_forall_preimage_smul_ae_eq ((hm _) hs) hinv'
    rw [eventuallyEmptyOrUniv_iff] at h1 ⊢
    rcases h1 with h1 | h1
    · exact Or.inl ((ae_map_iff (hm _).aemeasurable hs).2 h1)
    · exact Or.inr ((ae_map_iff (hm _).aemeasurable hs.compl).2 h1)

/-- **Labels are carried by `a_t`** (Definition 2.4): if `η` is the label of `z`, then
`(a_t)_* η` is the label of `a_t z` -/
theorem isLabel_map_aSL (t : ℝ) {η : Measure Z} {z : Z} (h : IsLabel η z) :
    IsLabel (η.map fun y => SL2.aSL t • y) (SL2.aSL t • z) := by
  have := h.1
  exact ⟨inferInstance, ergodicSMul_map_aSL t h.2.1, isPositiveGeneric_map_aSL t h.2.2⟩

private lemma ae_map_smul_iff (t : ℝ) (ν : Measure Z) {P : Z → Prop} :
    (∀ᵐ x ∂(ν.map fun y => SL2.aSL t • y), P x) ↔ ∀ᵐ z ∂ν, P (SL2.aSL t • z) := by
  set E : Z ≃ᵐ Z := (Homeomorph.smul (SL2.aSL t)).toMeasurableEquiv
  have hE : (E : Z → Z) = fun y => SL2.aSL t • y := rfl
  rw [← hE, ← MeasurableEquiv.map_ae E ν]
  rfl

/-- **A labelling of the earlier law** (Definition 2.4): if `lab` labels `ν`, then
`x ↦ (a_t)_* lab(a_{-t} x)` labels `(a_t)_* ν` -/
theorem isLabelling_map_aSL (t : ℝ) {ν : Measure Z} {lab : Z → Measure Z}
    (h : IsLabelling ν lab) :
    IsLabelling (ν.map fun y => SL2.aSL t • y)
      (fun x => (lab (SL2.aSL (-t) • x)).map fun y => SL2.aSL t • y) := by
  have hm : ∀ g : SL(2, ℝ), Measurable fun y : Z => g • y :=
    fun g => (continuous_const_smul g).measurable
  refine ⟨(Measure.measurable_map _ (hm _)).comp (h.1.comp (hm _)), ?_⟩
  rw [ae_map_smul_iff]
  filter_upwards [h.2] with z hz
  rw [← mul_smul, aSL_neg_mul, one_smul]
  exact isLabel_map_aSL t hz

/-- **Labellings are unique almost surely** (Definition 2.4: the label of a point is unique) -/
theorem ae_eq_of_isLabelling [TopologicalSpace.PseudoMetrizableSpace Z] {ν : Measure Z}
    {lab lab' : Z → Measure Z} (h : IsLabelling ν lab) (h' : IsLabelling ν lab') :
    lab =ᵐ[ν] lab' := by
  filter_upwards [h.2, h'.2] with z hz hz'
  have := hz.1
  have := hz'.1
  exact IsPositiveGeneric.unique hz.2.2 hz'.2.2

/-- **A measurable map agreeing a.e. with a labelling is a labelling** -/
theorem isLabelling_congr {ν : Measure Z} {lab lab' : Z → Measure Z} (h : IsLabelling ν lab)
    (hm : Measurable lab') (heq : lab =ᵐ[ν] lab') : IsLabelling ν lab' := by
  refine ⟨hm, ?_⟩
  filter_upwards [h.2, heq] with z hz he
  rwa [← he]

/-- **A labelling of `ν` labels the earlier law iff it agrees with the transported labelling**:
`lab` labels `(a_t)_* ν` exactly when `lab x = (a_t)_* lab₀ (a_{-t} x)` for `(a_t)_* ν`-a.e. `x`,
`lab₀` a labelling of `ν` -/
theorem isLabelling_map_iff [TopologicalSpace.PseudoMetrizableSpace Z] (t : ℝ) {ν : Measure Z}
    {lab₀ lab : Z → Measure Z} (h₀ : IsLabelling ν lab₀) (hm : Measurable lab) :
    IsLabelling (ν.map fun y => SL2.aSL t • y) lab ↔
      lab =ᵐ[ν.map fun y => SL2.aSL t • y]
        fun x => (lab₀ (SL2.aSL (-t) • x)).map fun y => SL2.aSL t • y := by
  constructor
  · intro h
    exact ae_eq_of_isLabelling h (isLabelling_map_aSL t h₀)
  · intro h
    exact isLabelling_congr (isLabelling_map_aSL t h₀) hm h.symm

end LabelsFlow

/-! ## B2. The section hypothesis along the diagonal flow -/

section SecFlow

private lemma aSL_neg_smul_aSL (t : ℝ) {Z : Type*} [MulAction SL(2, ℝ) Z] (q : Z) :
    SL2.aSL (-t) • SL2.aSL t • q = q := by
  rw [← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]

private lemma aSL_smul_aSL_neg (t : ℝ) {Z : Type*} [MulAction SL(2, ℝ) Z] (q : Z) :
    SL2.aSL t • SL2.aSL (-t) • q = q := by
  rw [← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]

variable (I) in
/-- **the linear part of the flat transport of section coordinates** from a component `b` to
`τ_t b` ("The first row receives the common factor `e^{t}`", tex 2553) -/
noncomputable def flatLmap (t : ℝ) (b : I.G.Cmp) :
    (Fin (I.G.V.dV - 1) → ℝ) →ₗ[ℝ] (Fin (I.G.V.dV - 1) → ℝ) :=
  I.G.secCoord (I.G.τa t b) ∘ₗ (Real.exp t • I.G.secι b)

variable (I) in
/-- the offset of the flat transport of section coordinates -/
noncomputable def flatC (t : ℝ) (b : I.G.Cmp) : Fin (I.G.V.dV - 1) → ℝ :=
  I.G.secCoord (I.G.τa t b) (Real.exp t • I.G.secX b - I.G.secX (I.G.τa t b))

/-- the second row of `τ_t b` is `e^{-t}` times the second row of `b` -/
theorem secY_τa (t : ℝ) {b : I.G.Cmp} (hb : b ∈ I.G.completeC) :
    I.G.secY (I.G.τa t b) = Real.exp (-t) • I.G.secY b := by
  have h1 : I.G.comp (SL2.aSL t • I.G.Φ b 0) = I.G.τa t b := by
    rw [I.G.comp_a, I.G.comp_Φ b hb]
  have hb' : I.G.comp (SL2.aSL t • I.G.Φ b 0) ∈ I.G.completeC := by
    rw [h1]; exact I.G.complete_τa t b hb
  rw [← h1, I.G.secY_comp hb', I.G.dev_aSL, (I.G.sec_spec hb).2.2.2]

/-- `ι_{τ_t b} (L w) = e^t ι_b w` -/
theorem secι_flatLmap (t : ℝ) {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (w : Fin (I.G.V.dV - 1) → ℝ) :
    I.G.secι (I.G.τa t b) (flatLmap I t b w) = Real.exp t • I.G.secι b w := by
  refine I.G.secι_secCoord (I.G.complete_τa t b hb) ?_
  rw [secY_τa t hb, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    (I.G.sec_spec hb).2.2.1 w, smul_zero, smul_zero]

/-- the offset of the flat transport, developed -/
theorem secι_flatC (t : ℝ) {b : I.G.Cmp} (hb : b ∈ I.G.completeC) :
    I.G.secι (I.G.τa t b) (flatC I t b) = Real.exp t • I.G.secX b - I.G.secX (I.G.τa t b) := by
  have hb' := I.G.complete_τa t b hb
  refine I.G.secι_secCoord hb' ?_
  rw [map_sub, LinearMap.sub_apply, (I.G.sec_spec hb').2.1, secY_τa t hb, map_smul,
    map_smul, LinearMap.smul_apply, (I.G.sec_spec hb).2.1, smul_eq_mul, smul_eq_mul,
    mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero, sub_self]

/-- the linear part of the flat transport is injective -/
theorem flatLmap_injective (t : ℝ) {b : I.G.Cmp} (hb : b ∈ I.G.completeC) :
    Function.Injective (flatLmap I t b) := fun w1 w2 h => by
  have h1 := congrArg (I.G.secι (I.G.τa t b)) h
  rw [secι_flatLmap t hb, secι_flatLmap t hb] at h1
  exact (I.G.sec_spec hb).1 (smul_right_injective _ (Real.exp_pos t).ne' h1)

/-- the linear part of the flat transport is surjective -/
theorem flatLmap_surjective (t : ℝ) {b : I.G.Cmp} (hb : b ∈ I.G.completeC) :
    Function.Surjective (flatLmap I t b) :=
  LinearMap.injective_iff_surjective.1 (flatLmap_injective t hb)

/-- **Flat transport of the section coordinates** (Lemma 7.2 and the diagonal action on the
developed rows): `a_t Φ_b(w) = Φ_{τ_t b}(L w + c)` -/
theorem flat_transport (t : ℝ) {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (w : Fin (I.G.V.dV - 1) → ℝ) :
    SL2.aSL t • I.G.Φ b w = I.G.Φ (I.G.τa t b) (flatLmap I t b w + flatC I t b) := by
  have hb' := I.G.complete_τa t b hb
  obtain ⟨w'', hw''⟩ := I.G.surj_Φ _ hb' (SL2.aSL t • I.G.Φ b w)
    (by rw [I.G.comp_a, I.G.comp_Φ b hb])
  rw [← hw'']
  congr 1
  apply (I.G.sec_spec hb').1
  have h1 := congrArg (fun p => (I.G.dev p).1) hw''
  simp only [I.G.dev_aSL, (I.G.sec_spec hb').2.2.2, (I.G.sec_spec hb).2.2.2, smul_add] at h1
  rw [map_add, secι_flatLmap t hb, secι_flatC t hb, eq_sub_of_add_eq' h1]
  abel

private lemma comp_aSL_neg (t : ℝ) (q : I.G.Mt) :
    I.G.comp (SL2.aSL (-t) • q) = (I.G.τa t).symm (I.G.comp q) := by
  have h := I.G.comp_a t (SL2.aSL (-t) • q)
  rw [aSL_smul_aSL_neg] at h
  rw [h, MeasurableEquiv.symm_apply_apply]

/-- **The disintegration over the components, pulled back by `a_t`** -/
theorem isFiberDisintegration_pull (t : ℝ) (η : Measure (unitAreaLocus A))
    {β' : Measure I.G.Cmp} {κ'' : I.G.Cmp → Measure I.G.Mt}
    (h : IsFiberDisintegration (I.G.lift (η.map fun y => SL2.aSL t • y)) I.G.comp β' κ'') :
    IsFiberDisintegration (I.G.lift η) I.G.comp (β'.map (I.G.τa t).symm)
      (fun b => (κ'' (I.G.τa t b)).map fun q => SL2.aSL (-t) • q) := by
  have hf : Measurable fun q : I.G.Mt => SL2.aSL (-t) • q :=
    (I.G.continuous_smul_const _).measurable
  have hft : Measurable fun q : I.G.Mt => SL2.aSL t • q :=
    (I.G.continuous_smul_const _).measurable
  refine ⟨I.G.measurable_comp, fun E hE => ?_, fun E hE => ?_, fun b B hB hbB => ?_⟩
  · have e : (fun b => ((κ'' (I.G.τa t b)).map fun q => SL2.aSL (-t) • q) E) =
        fun b => κ'' (I.G.τa t b) ((fun q => SL2.aSL (-t) • q) ⁻¹' E) :=
      funext fun b => Measure.map_apply hf hE
    rw [e]
    exact (h.measurable_leaf _ (hf hE)).comp (I.G.τa t).measurable
  · rw [lintegral_map_equiv]
    simp only [MeasurableEquiv.apply_symm_apply, Measure.map_apply hf hE]
    rw [← h.measure_eq _ (hf hE), I.G.lift_map_smul, Measure.map_apply hft (hf hE)]
    congr 1
    ext q
    simp [aSL_neg_smul_aSL]
  · rw [Measure.map_apply hf (I.G.measurable_comp hB)]
    have e : (fun q => SL2.aSL (-t) • q) ⁻¹' (I.G.comp ⁻¹' B) =
        I.G.comp ⁻¹' ((I.G.τa t).symm ⁻¹' B) := by
      ext q
      simp only [mem_preimage, comp_aSL_neg]
    rw [e]
    refine h.fiber _ _ ((I.G.τa t).symm.measurable hB) ?_
    simpa only [mem_preimage, MeasurableEquiv.symm_apply_apply] using hbB

/-- the flat transport of section coordinates is a measurable map -/
private lemma measurable_flatT (t : ℝ) (b : I.G.Cmp) :
    Measurable fun w => flatLmap I t b w + flatC I t b :=
  ((flatLmap I t b).continuous_of_finiteDimensional.add continuous_const).measurable

/-- **The section leaf at `τ_t b` is the flat transport of the section leaf at `b`** -/
theorem secLeaf_pull_map (I7 : Sec7Inputs I.G) (t : ℝ) {κ'' : I.G.Cmp → Measure I.G.Mt}
    {b' : I.G.Cmp} (hb' : b' ∈ I.G.completeC) :
    I.G.secLeaf κ'' b' =
      (I.G.secLeaf (fun b => (κ'' (I.G.τa t b)).map fun q => SL2.aSL (-t) • q)
        ((I.G.τa t).symm b')).map fun w =>
          flatLmap I t ((I.G.τa t).symm b') w + flatC I t ((I.G.τa t).symm b') := by
  set e := I.G.τa t
  set b := e.symm b'
  have heb : e b = b' := MeasurableEquiv.apply_symm_apply _ _
  have hbc : b ∈ I.G.completeC := by
    have h1 : b = I.G.comp (SL2.aSL (-t) • I.G.Φ b' 0) := by
      rw [comp_aSL_neg, I.G.comp_Φ b' hb']
    rw [h1, I.G.comp_a]
    exact I.G.complete_τa _ _ (by rw [I.G.comp_Φ b' hb']; exact hb')
  have hf : Measurable fun q : I.G.Mt => SL2.aSL (-t) • q :=
    (I.G.continuous_smul_const _).measurable
  set T : (Fin (I.G.V.dV - 1) → ℝ) → (Fin (I.G.V.dV - 1) → ℝ) :=
    fun w => flatLmap I t b w + flatC I t b with hT
  have hTm : Measurable T := measurable_flatT t b
  have hΦb := Cover.measurableEmbedding_Φ I7 hbc
  have hΦb' := Cover.measurableEmbedding_Φ I7 hb'
  ext s hs
  rw [Measure.map_apply hTm hs, Cover.secLeaf, Cover.secLeaf, hΦb'.comap_apply,
    hΦb.comap_apply, heb, Measure.map_apply hf (hΦb.measurableSet_image' (hTm hs))]
  congr 1
  ext q
  simp only [mem_preimage, mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w, hw⟩ := flatLmap_surjective t hbc (v - flatC I t b)
    refine ⟨w, ?_, ?_⟩
    · change flatLmap I t b w + flatC I t b ∈ s
      rw [hw, sub_add_cancel]; exact hv
    · have h2 := flat_transport (I := I) t hbc w
      rw [hw, sub_add_cancel] at h2
      change SL2.aSL t • I.G.Φ b w = I.G.Φ (e b) v at h2
      rw [heb] at h2
      rw [← h2, aSL_neg_smul_aSL]
  · rintro ⟨w, hw, hwq⟩
    refine ⟨T w, hw, ?_⟩
    have h2 := flat_transport (I := I) t hbc w
    change SL2.aSL t • I.G.Φ b w = I.G.Φ (e b) (T w) at h2
    rw [heb] at h2
    rw [← h2, hwq, aSL_smul_aSL_neg]

end SecFlow

end BoxFlow
end Thm18
end RationalBilliards
