/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.F77_FromSectionVolume
import RationalBilliards.Sec07_Leaves.SecCaseMeasurability

/-!
# The three cases of a stage do not depend on the choices

Leaves of two fibre disintegrations over the same map differ by a factor in `(0, ∞)` at almost
every point (`ae_eq_smul_pos`), so the trichotomy of Corollary 7.15 (tex 2530–2570) does not depend
on the frames and the disintegration chosen for each label. The measurability of the three cases
follows from that of case sets without choices (`hcase_disc_pos_of_choiceFree`,
`hcase_mix_pos_of_choiceFree`, `hcase_neg_of_choiceFree`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18
namespace CaseMeas

section Disint

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B] {m : Measure X} {π π' : X → B}
  {β β₀ : Measure B} {κ κ₀ : B → Measure X}

/-- almost every point lies on a nonzero leaf -/
theorem ae_leaf_ne_zero (h : IsFiberDisintegration m π β κ) : ∀ᵐ x ∂m, κ (π x) ≠ 0 := by
  set N := {b | κ b univ = 0} with hN
  have hNm : MeasurableSet N :=
    (h.measurable_leaf univ MeasurableSet.univ) (measurableSet_singleton 0)
  have h0 : m (π ⁻¹' N) = 0 := by
    rw [h.measure_eq _ (h.measurable_proj hNm)]
    refine (lintegral_congr fun b => h.leaf_preimage hNm b).trans ?_
    have : (fun b => N.indicator (fun b => κ b univ) b) = fun _ => 0 := by
      funext b
      by_cases hb : b ∈ N
      · rw [indicator_of_mem hb]; exact hb
      · rw [indicator_of_notMem hb]
    rw [this, lintegral_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hκ
  apply hx
  change κ (π x) univ = 0
  rw [hκ]; rfl

/-- almost every leaf integrates an integrable weight finitely -/
theorem ae_lintegral_ne_top (h : IsFiberDisintegration m π β κ) {w : X → ℝ≥0∞}
    (hw : Measurable w) (hwm : ∫⁻ x, w x ∂m ≠ ∞) : ∀ᵐ x ∂m, ∫⁻ y, w y ∂(κ (π x)) ≠ ∞ := by
  have hm : Measurable fun b => ∫⁻ y, w y ∂(κ b) :=
    (Measure.measurable_lintegral hw).comp h.measurable_kappa
  have hb : ∀ᵐ b ∂β, ∫⁻ y, w y ∂(κ b) ≠ ∞ :=
    (ae_lt_top hm (by rwa [← h.lintegral_eq hw])).mono fun b hb => hb.ne
  exact F77.ae_comp_of_ae_base h hb

/-- **Uniqueness of the leaves up to a positive finite factor**, read at the points: two
fiber disintegrations of `m` over `π` have, at almost every point, leaves differing by a factor
in `(0, ∞)`. -/
theorem ae_eq_smul_pos [MeasurableSpace.CountablyGenerated X]
    (h : IsFiberDisintegration m π β κ) (h₀ : IsFiberDisintegration m π β₀ κ₀)
    {w : X → ℝ≥0∞} (hw : Measurable w) (hw0 : ∀ x, w x ≠ 0) (hwtop : ∀ x, w x ≠ ∞)
    (hwm : ∫⁻ x, w x ∂m ≠ ∞) :
    ∀ᵐ x ∂m, ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧ κ (π x) = r • κ₀ (π x) := by
  have hs := F77.ae_comp_of_ae_base h (Centered.ae_eq_smul_of_disint h h₀ hw hw0 hwtop hwm)
  filter_upwards [hs, ae_leaf_ne_zero h, ae_leaf_ne_zero h₀, ae_lintegral_ne_top h hw hwm]
    with x ⟨r, hr⟩ h1 h2 h3
  refine ⟨r, ?_, ?_, hr⟩
  · rintro rfl
    rw [zero_smul] at hr
    exact h1 hr
  · rintro rfl
    have hpos : ∫⁻ y, w y ∂(κ₀ (π x)) ≠ 0 := by
      intro h0
      rw [lintegral_eq_zero_iff hw] at h0
      have : κ₀ (π x) {y | w y ≠ 0} = 0 := by
        rw [← ae_iff]
        exact h0
      have hu : {y | w y ≠ 0} = univ := eq_univ_of_forall fun y => hw0 y
      rw [hu, Measure.measure_univ_eq_zero] at this
      exact h2 this
    rw [hr, lintegral_smul_measure, smul_eq_mul, ENNReal.top_mul hpos] at h3
    exact h3 rfl

/-- **Changing the label map on a null set**: a disintegration over `π'` restricted to the
measurable conull set where `π = π'` is a disintegration over `π`. -/
theorem disint_restrict (h : IsFiberDisintegration m π' β κ) {G : Set X} (hG : MeasurableSet G)
    (hGc : m Gᶜ = 0) (hπ : Measurable π) (hππ' : ∀ x ∈ G, π x = π' x) :
    IsFiberDisintegration m π β (fun b => (κ b).restrict G) where
  measurable_proj := hπ
  measurable_leaf E hE := by
    simp_rw [Measure.restrict_apply hE]
    exact h.measurable_leaf _ (hE.inter hG)
  measure_eq E hE := by
    simp_rw [Measure.restrict_apply hE]
    rw [← h.measure_eq _ (hE.inter hG), measure_inter_conull hGc]
  fiber b A hA hb := by
    rw [Measure.restrict_apply (hπ hA)]
    refine measure_mono_null (fun x hx => ?_) (h.fiber b A hA hb)
    change π' x ∈ A
    rw [← hππ' x hx.2]
    exact hx.1

/-- the leaves of a disintegration do not charge a null set, at almost every point -/
theorem ae_leaf_null (h : IsFiberDisintegration m π' β κ) {N : Set X} (hN : MeasurableSet N)
    (hN0 : m N = 0) : ∀ᵐ x ∂m, κ (π' x) N = 0 := by
  have hb : ∀ᵐ b ∂β, κ b N = 0 := by
    have h1 : ∫⁻ b, κ b N ∂β = 0 := by rw [← h.measure_eq _ hN, hN0]
    exact (lintegral_eq_zero_iff (h.measurable_leaf _ hN)).1 h1
  exact F77.ae_comp_of_ae_base h hb

/-- the leaf through almost every point is carried by the fiber of that point -/
theorem ae_leaf_fiber [MeasurableEq B] (h : IsFiberDisintegration m π β κ) (x : X) :
    ∀ᵐ y ∂(κ (π x)), π y = π x := by
  rw [ae_iff]
  have e : {y | ¬π y = π x} = π ⁻¹' {π x}ᶜ := rfl
  rw [e]
  exact h.fiber _ _ (measurableSet_singleton _).compl (by simp)

end Disint

open Dynamics Moduli Centered Units2 StratumInputs StratumInputs.CoordData

set_option linter.unusedSectionVars false

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

section LinAlg

/-- the coordinate vector of the scalar direction `e` -/
def ce : IZ dw dq → ℝ := Sum.elim 0 (Sum.elim (fun _ => 1) 0)

lemma convL_ce : convL dw dq (ce (dw := dw) (dq := dq)) = (0, ((1 : ℝ), 0)) := by
  rw [convL_apply]
  rfl

/-- the decomposition of a coordinate vector along `W`, `e`, `Q` -/
lemma decomp (c : IZ dw dq → ℝ) :
    c = cW (dq := dq) (convL dw dq c).1 + (convL dw dq c).2.1 • ce +
      cq (convL dw dq c).2.2 := by
  funext j
  rcases j with i | (u | k)
  · simp [cW, ce, cq, convL_apply]
  · simp [cW, ce, cq, convL_apply]
  · simp [cW, ce, cq, convL_apply]

/-- `cW` as a linear map -/
def cWL : Ew dw →ₗ[ℝ] (IZ dw dq → ℝ) where
  toFun w := cW w
  map_add' w w' := by funext j; rcases j with i | j <;> simp [cW]
  map_smul' a w := by funext j; rcases j with i | j <;> simp [cW]

lemma cW_inj {w w' : Ew dw} (h : cW (dq := dq) w = cW w') : w = w' := by
  have := congrArg (fun c => (convL dw dq c).1) h
  simpa [convL_cW] using this

/-- the orthogonal projection onto `W⁺` -/
lemma Z_Lm_transpose (D : I.CoordData dw dq) (p : I.G.Mt) :
    (D.Z p * D.Lm p).transpose = D.Z p * D.Lm p := by
  rw [CoordData.Lm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

lemma mat_ext {n : Type*} [Fintype n] [DecidableEq n] {M N : Matrix n n ℝ}
    (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by
    simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, h])

/-- **The projection killing `W⁺` depends only on `W⁺`**: two full frames with the same column
space have the same `Mm`. -/
theorem Mm_eq_of_range (D D' : I.CoordData dw dq) {p : I.G.Mt} (hF : D.Full p) (hF' : D'.Full p)
    (h : ∀ c, ∃ c', D.Z p *ᵥ c = D'.Z p *ᵥ c') (h' : ∀ c, ∃ c', D'.Z p *ᵥ c = D.Z p *ᵥ c') :
    D.Mm p = D'.Mm p := by
  set P := D.Z p * D.Lm p with hP
  set P' := D'.Z p * D'.Lm p with hP'
  have k1 : P' * P = P := mat_ext fun v => by
    have e1 : P *ᵥ v = D.Z p *ᵥ (D.Lm p *ᵥ v) := by rw [hP, Matrix.mulVec_mulVec]
    obtain ⟨c', hc'⟩ := h (D.Lm p *ᵥ v)
    have e2 : P' *ᵥ (D'.Z p *ᵥ c') = D'.Z p *ᵥ c' := by
      rw [hP', ← Matrix.mulVec_mulVec, D'.Lm_Z_mulVec hF']
    rw [(Matrix.mulVec_mulVec v P' P).symm, e1, hc', e2]
  have k2 : P * P' = P' := mat_ext fun v => by
    have e1 : P' *ᵥ v = D'.Z p *ᵥ (D'.Lm p *ᵥ v) := by rw [hP', Matrix.mulVec_mulVec]
    obtain ⟨c', hc'⟩ := h' (D'.Lm p *ᵥ v)
    have e2 : P *ᵥ (D.Z p *ᵥ c') = D.Z p *ᵥ c' := by
      rw [hP, ← Matrix.mulVec_mulVec, D.Lm_Z_mulVec hF]
    rw [(Matrix.mulVec_mulVec v P P').symm, e1, hc', e2]
  have hPP : P = P' := by
    have t1 := Z_Lm_transpose D p
    have t2 := Z_Lm_transpose D' p
    rw [← hP] at t1
    rw [← hP'] at t2
    calc P = P.transpose := t1.symm
      _ = (P' * P).transpose := by rw [k1]
      _ = P.transpose * P'.transpose := Matrix.transpose_mul _ _
      _ = P * P' := by rw [t1, t2]
      _ = P' := k2
  simp only [CoordData.Mm]
  rw [← hP, ← hP', hPP]

/-- **Change of coordinate data with the same planes** (proof of Corollary 7.15: the
coordinates (7.3) of two frames of `W⁺ = W ⊕ ℝe ⊕ Q` adapted to `W` and `Q`): the coordinates in
the second frame of a vector of `W⁺` are obtained from those in the first by a map
`(w, (t, q)) ↦ (N₁ w + N₂ (t, q), (a t, q))`, `N₁` invertible, `a ≠ 0`. -/
theorem exists_coordChange (D D' : I.CoordData dw dq) {p : I.G.Mt} (hF : D.Full p)
    (hF' : D'.Full p) (hW : ∀ w : Ew dw, ∃ w', D.Z p *ᵥ cW (dq := dq) w = D'.Z p *ᵥ cW w')
    (hW' : ∀ w : Ew dw, ∃ w', D'.Z p *ᵥ cW (dq := dq) w = D.Z p *ᵥ cW w')
    (he : ∃ (w' : Ew dw) (a : ℝ), D.Z p *ᵥ ce = D'.Z p *ᵥ (cW w' + a • ce))
    (hQ : D.ιQ = D'.ιQ) :
    ∃ (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw) (a : ℝ), a ≠ 0 ∧
      ∀ c : IZ dw dq → ℝ, convL dw dq (D'.Lm p *ᵥ (D.Z p *ᵥ c)) =
        (N₁ (convL dw dq c).1 + N₂ (convL dw dq c).2, dilS a (convL dw dq c).2) := by
  set T : (IZ dw dq → ℝ) →ₗ[ℝ] (IZ dw dq → ℝ) := (D'.Lm p * D.Z p).mulVecLin with hT
  have hTapp : ∀ c, T c = D'.Lm p *ᵥ (D.Z p *ᵥ c) := fun c => by
    rw [hT, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  set N₁L : Ew dw →ₗ[ℝ] Ew dw :=
    LinearMap.fst ℝ _ _ ∘ₗ convL dw dq ∘ₗ T ∘ₗ cWL (dq := dq) with hN₁L
  have hTW : ∀ w, T (cW w) = cW (N₁L w) := fun w => by
    obtain ⟨w', hw'⟩ := hW w
    have h1 : T (cW w) = cW w' := by rw [hTapp, hw', D'.Lm_Z_mulVec hF']
    rw [h1]
    congr 1
    change w' = (convL dw dq (T (cW w))).1
    rw [h1, convL_cW]
  have hinj : Function.Injective N₁L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    obtain ⟨w', hw'⟩ := hW w
    have h1 : cW (dq := dq) w' = cW 0 := by
      rw [← D'.Lm_Z_mulVec hF' (cW w'), ← hw', ← hTapp, hTW, hw]
    have h2 : w' = 0 := cW_inj h1
    have h3 : D.Z p *ᵥ cW (dq := dq) w = 0 := by
      rw [hw', h2]
      have : (cW (dq := dq) (0 : Ew dw)) = 0 := map_zero (cWL (dq := dq))
      rw [this, Matrix.mulVec_zero]
    have h4 : cW (dq := dq) w = cW 0 := by
      rw [← D.Lm_Z_mulVec hF (cW w), h3, Matrix.mulVec_zero]
      exact (map_zero (cWL (dq := dq))).symm
    exact cW_inj h4
  obtain ⟨n, a, hna⟩ := he
  have hTe : T ce = cW n + a • ce := by rw [hTapp, hna, D'.Lm_Z_mulVec hF']
  have hTq : ∀ q, T (cq q) = cq q := fun q => by
    rw [hTapp, D.Z_cq, hQ, ← D'.Z_cq, D'.Lm_Z_mulVec hF']
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hna
    obtain ⟨n', hn'⟩ := hW' n
    rw [hn'] at hna
    have : (ce : IZ dw dq → ℝ) = cW n' := by
      rw [← D.Lm_Z_mulVec hF ce, hna, D.Lm_Z_mulVec hF]
    have := congrFun this (Sum.inr (Sum.inl ()))
    simp [ce, cW] at this
  refine ⟨LinearEquiv.ofInjectiveEndo N₁L hinj, (LinearMap.fst ℝ ℝ (Fin dq → ℝ)).smulRight n, a,
    ha, fun c => ?_⟩
  rw [← hTapp]
  conv_lhs => rw [decomp c]
  rw [T.map_add, T.map_add, T.map_smul, hTW, hTe, hTq]
  simp only [map_add, map_smul, convL_cW, convL_ce, convL_cq, dilS_apply,
    LinearEquiv.coe_ofInjectiveEndo, LinearMap.smulRight_apply, LinearMap.fst_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp [mul_comm]
  · simp

end LinAlg

section Theta

/-- **The larger-coset leaf through `p` read in the coordinates (7.3) at `p`**, for an
arbitrary family of leaves `κ` over the larger cosets (the chosen disintegration gives
`CoordData.θc`). -/
noncomputable def θk (D : I.CoordData dw dq) (κ : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt)
    (p : I.G.Mt) : Measure (Ew dw × Tq dq) :=
  (κ (D.qc p)).map fun p' => D.F (p, p')

lemma θc_eq_θk (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A)) (p : I.G.Mt) :
    D.θc η p = θk D (fun c => (D.dis η).2 c) p := rfl

/-- **Two coordinate data with the same planes at a center** (D): both sums (7.3) are direct,
the `W` frames span the same space, and each scalar direction lies in the span of `W` and the
other scalar direction (no `Q` component); the `Q` frames agree (stated separately). -/
def FrameRel (D D' : I.CoordData dw dq) (p : I.G.Mt) : Prop :=
  D.Full p ∧ D'.Full p ∧
    (∀ w : Ew dw, ∃ w', D.Z p *ᵥ cW (dq := dq) w = D'.Z p *ᵥ cW w') ∧
    (∀ w : Ew dw, ∃ w', D'.Z p *ᵥ cW (dq := dq) w = D.Z p *ᵥ cW w') ∧
    (∃ (w' : Ew dw) (a : ℝ), D.Z p *ᵥ ce = D'.Z p *ᵥ (cW w' + a • ce)) ∧
    (∃ (w' : Ew dw) (a : ℝ), D'.Z p *ᵥ ce = D.Z p *ᵥ (cW w' + a • ce))

lemma range_le_of_frameRel {D D' : I.CoordData dw dq} {p : I.G.Mt} (hQ : D.ιQ = D'.ιQ)
    (hW : ∀ w : Ew dw, ∃ w', D.Z p *ᵥ cW (dq := dq) w = D'.Z p *ᵥ cW w')
    (he : ∃ (w' : Ew dw) (a : ℝ), D.Z p *ᵥ ce = D'.Z p *ᵥ (cW w' + a • ce)) (c : IZ dw dq → ℝ) :
    ∃ c', D.Z p *ᵥ c = D'.Z p *ᵥ c' := by
  obtain ⟨w', hw'⟩ := hW (convL dw dq c).1
  obtain ⟨n, a, hn⟩ := he
  refine ⟨cW w' + (convL dw dq c).2.1 • (cW n + a • ce) + cq (convL dw dq c).2.2, ?_⟩
  conv_lhs => rw [decomp c]
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, hw', hn, D.Z_cq, hQ, ← D'.Z_cq p]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul]

lemma qc_eq_of_frameRel {D D' : I.CoordData dw dq} {p : I.G.Mt} (hQ : D.ιQ = D'.ιQ)
    (h : FrameRel D D' p) : D.qc p = D'.qc p := by
  obtain ⟨hF, hF', hW, hW', he, he'⟩ := h
  have hM := Mm_eq_of_range D D' hF hF' (range_le_of_frameRel hQ hW he)
    (range_le_of_frameRel hQ.symm hW' he')
  simp only [CoordData.qc, hM]

/-- the change of coordinates `(w, (t, q)) ↦ (N₁ w + N₂ (t, q), (a t, q))` -/
noncomputable def skew (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw) (a : ℝ)
    (z : Ew dw × Tq dq) : Ew dw × Tq dq :=
  (N₁ z.1 + N₂ z.2, dilS a z.2)

lemma measurable_skew (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw) (a : ℝ) :
    Measurable (skew N₁ N₂ a) := by
  have h1 : Measurable (N₁ : Ew dw → Ew dw) :=
    (N₁ : Ew dw →ₗ[ℝ] Ew dw).continuous_of_finiteDimensional.measurable
  have h2 : Measurable (N₂ : Tq dq → Ew dw) := N₂.continuous_of_finiteDimensional.measurable
  exact ((h1.comp measurable_fst).add (h2.comp measurable_snd)).prodMk
    ((measurable_dilS a).comp measurable_snd)

/-- **The larger-coset leaves of two coordinate data with the same planes agree up to a
positive factor and a change of coordinates** (proof of Corollary 7.15, "equivariance of the
coordinates and of the disintegrations"; tex 2415: one version at each conditioning value), for
*any* two fiber disintegrations of the counting lift over the two larger-coset indices.  Proof:
the larger-coset indices agree where the planes agree (`qc_eq_of_frameRel`); the second
disintegration, restricted to that conull set, disintegrates over the first index
(`disint_restrict`); leaves of two disintegrations are proportional (`ae_eq_smul_pos`); on the
leaf the two coordinate maps differ by `skew` (`exists_coordChange`). -/
theorem ae_θk_rel (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (D D' : I.CoordData dw dq) (hQ : D.ιQ = D'.ιQ)
    {β β' : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ))}
    {κ κ' : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
    (h : IsFiberDisintegration (I.G.lift η) D.qc β κ)
    (h' : IsFiberDisintegration (I.G.lift η) D'.qc β' κ')
    (hfr : ∀ᵐ p ∂(I.G.lift η), FrameRel D D' p) :
    ∀ᵐ p ∂(I.G.lift η), ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧ ∃ (N₁ : Ew dw ≃ₗ[ℝ] Ew dw)
      (N₂ : Tq dq →ₗ[ℝ] Ew dw) (a : ℝ), a ≠ 0 ∧
        θk D' κ' p = r • (θk D κ p).map (skew N₁ N₂ a) := by
  have := I7.standardBorel
  have := measurableEq_index I7
  have := I.isLocallyFiniteMeasure_lift I7 η
  set G := {p | D.qc p = D'.qc p} with hGdef
  have hG : MeasurableSet G := measurableSet_eq_fun D.measurable_qc D'.measurable_qc
  have hGc : I.G.lift η Gᶜ = 0 := by
    have hae : ∀ᵐ p ∂(I.G.lift η), p ∈ G := hfr.mono fun p hp => qc_eq_of_frameRel hQ hp
    exact ae_iff.1 hae
  have h'' := disint_restrict h' hG hGc D.measurable_qc fun x hx => hx
  obtain ⟨gw, hgw0, hgwm, hgwlt⟩ := exists_pos_lintegral_lt_of_sigmaFinite (I.G.lift η)
    (one_ne_zero (α := ℝ≥0∞))
  have hsm := ae_eq_smul_pos h'' h (w := fun x => (gw x : ℝ≥0∞)) hgwm.coe_nnreal_ennreal
    (fun x => by simpa using (hgw0 x).ne') (fun _ => ENNReal.coe_ne_top)
    (hgwlt.trans ENNReal.one_lt_top).ne
  filter_upwards [hfr, hsm, ae_leaf_null h' hG.compl hGc] with p hp ⟨r, hr0, hrt, hr⟩ hn
  have hqc := qc_eq_of_frameRel hQ hp
  obtain ⟨hF, hF', hW, hW', he, he'⟩ := hp
  obtain ⟨N₁, N₂, a, ha, hch⟩ := exists_coordChange D D' hF hF' hW hW' he hQ
  have hM := Mm_eq_of_range D D' hF hF' (range_le_of_frameRel hQ hW he)
    (range_le_of_frameRel hQ.symm hW' he')
  -- the leaf at `p` for the second data is `r` times the leaf for the first
  have hκ : κ' (D'.qc p) = r • κ (D.qc p) := by
    have e1 : (κ' (D'.qc p)).restrict G = κ' (D'.qc p) :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hn)
    rw [← e1, ← hqc]
    exact hr
  refine ⟨r, hr0, hrt, N₁, N₂, a, ha, ?_⟩
  have hFm : Measurable fun p' => D.F (p, p') := D.measurable_F.comp measurable_prodMk_left
  unfold θk
  -- on the leaf the coordinate maps differ by `skew`
  have hae : (fun p' => D'.F (p, p')) =ᵐ[κ' (D'.qc p)]
      (skew N₁ N₂ a) ∘ fun p' => D.F (p, p') := by
    filter_upwards [ae_leaf_fiber h' p] with p' hp'
    have hc : I.G.comp p' = I.G.comp p := congrArg Prod.fst hp'
    have hm : D'.Mm p' *ᵥ (I.G.dev p').1 = D'.Mm p *ᵥ (I.G.dev p).1 := congrArg Prod.snd hp'
    rw [D'.Mm_eq_of_comp hc] at hm
    have hΔ : D.Mm p *ᵥ ((I.G.dev p').1 - (I.G.dev p).1) = 0 := by
      rw [hM, Matrix.mulVec_sub, hm, sub_self]
    have hZ := D.eq_Z_of_Mm hΔ
    simp only [CoordData.F, Function.comp_apply]
    conv_lhs => rw [hZ]
    rw [hch]
    rfl
  rw [Measure.map_congr hae, hκ,
    Measure.map_smul _ ((measurable_skew N₁ N₂ a).comp hFm).aemeasurable,
    ← Measure.map_map (measurable_skew N₁ N₂ a) hFm]

/-- **The chosen disintegration is immaterial**: the leaf read through *any* fiber
disintegration of the counting lift over the larger cosets is a positive finite multiple of the
leaf of the chosen one (`CoordData.dis`), at almost every center (`ae_eq_smul_pos`). -/
theorem ae_θk_eq_smul_θc (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] (D : I.CoordData dw dq) {β : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ))}
    {κ : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
    (h : IsFiberDisintegration (I.G.lift η) D.qc β κ) :
    ∀ᵐ p ∂(I.G.lift η), ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧ θk D κ p = r • D.θc η p := by
  have := I7.standardBorel
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨gw, hgw0, hgwm, hgwlt⟩ := exists_pos_lintegral_lt_of_sigmaFinite (I.G.lift η)
    (one_ne_zero (α := ℝ≥0∞))
  have hsm := ae_eq_smul_pos h (D.dis_spec η I7) (w := fun x => (gw x : ℝ≥0∞))
    hgwm.coe_nnreal_ennreal (fun x => by simpa using (hgw0 x).ne') (fun _ => ENNReal.coe_ne_top)
    (hgwlt.trans ENNReal.one_lt_top).ne
  filter_upwards [hsm] with p ⟨r, hr0, hrt, hr⟩
  refine ⟨r, hr0, hrt, ?_⟩
  have hFm : Measurable fun p' => D.F (p, p') := D.measurable_F.comp measurable_prodMk_left
  rw [θc_eq_θk, θk, θk, hr, Measure.map_smul _ hFm.aemeasurable]

end Theta

section Units

/-- **Two larger-coset leaves related by a change of coordinates have centered measures in the
same units** (proof of Corollary 7.15; Lemma 7.11: "Dividing out free volume contributes only a
scalar"), for a leaf with flat volume along `W` finite on balls.  (The computation of
`ae_sameUnits_deck`.) -/
theorem sameUnits_of_skew {θ : Measure (Ew dw × Tq dq)}
    (hinv : ∀ a : Ew dw, θ.map (fun z : Ew dw × Tq dq => (z.1 + a, z.2)) = θ)
    (hfin : ∀ k : ℕ, θ (Metric.closedBall (0 : Ew dw) k ×ˢ Metric.closedBall (0 : Tq dq) k) ≠ ∞)
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrt : r ≠ ∞) (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw)
    {c : ℝ} (hc : c ≠ 0) :
    SameUnits (normalize (quotMeas (volume : Measure (Ew dw)) θ))
      (normalize (quotMeas (volume : Measure (Ew dw)) (r • θ.map (skew N₁ N₂ c)))) := by
  have hN₂ : Measurable (N₂ : Tq dq → Ew dw) := N₂.continuous_of_finiteDimensional.measurable
  have hq := quotMeas_map_skew (volume : Measure (Ew dw)) θ hinv hfin N₁ hN₂ (measurable_dilS c)
  have hsm : quotMeas (volume : Measure (Ew dw)) (r • θ.map (skew N₁ N₂ c)) =
      r • quotMeas (volume : Measure (Ew dw)) (θ.map (skew N₁ N₂ c)) := by
    rw [quotMeas, withDensity_smul_measure, Measure.map_smul _ measurable_snd.aemeasurable,
      ← quotMeas]
  have hsk : (skew N₁ N₂ c : Ew dw × Tq dq → Ew dw × Tq dq) =
      fun z => (N₁ z.1 + N₂ z.2, dilS c z.2) := rfl
  rw [hsm, hsk, hq]
  set q0 := quotMeas (volume : Measure (Ew dw)) θ with hq0
  set k : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det (N₁ : Ew dw →ₗ[ℝ] Ew dw))⁻¹| with hk
  have hdet : LinearMap.det (N₁ : Ew dw →ₗ[ℝ] Ew dw) ≠ 0 := (LinearEquiv.isUnit_det' N₁).ne_zero
  have hk0 : k ≠ 0 := by
    rw [hk, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.2 (inv_ne_zero hdet)
  have hkt : k ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨a, ha0, hat, ha⟩ := normalize_eq q0
  obtain ⟨a', ha0', hat', ha'⟩ := normalize_eq (r • (k • q0.map (dilS c)))
  refine ⟨c, hc, a' * r * k * a⁻¹, ?_, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha0' hr0) hk0) (ENNReal.inv_ne_zero.2 hat)
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hat' hrt) hkt)
      (ENNReal.inv_ne_top.2 ha0)
  · rw [ha', ha, Measure.map_smul _ (measurable_dilS c).aemeasurable, smul_smul, smul_smul,
      smul_smul]
    congr 1
    rw [mul_assoc (a' * r * k), ENNReal.inv_mul_cancel ha0 hat, mul_one, mul_assoc]

/-- **The centered measures of two coordinate data with the same planes are in the same units**
at almost every center, when almost every center is good for both. -/
theorem ae_sameUnits_zetaU (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] (D D' : I.CoordData dw dq) (hQ : D.ιQ = D'.ιQ)
    (hfr : ∀ᵐ p ∂(I.G.lift η), FrameRel D D' p) (hg : ∀ᵐ p ∂(I.G.lift η), D.Good η p)
    (hg' : ∀ᵐ p ∂(I.G.lift η), D'.Good η p) :
    ∀ᵐ p ∂(I.G.lift η), SameUnits (D.zetaU η p) (D'.zetaU η p) := by
  filter_upwards [ae_θk_rel I7 η D D' hQ (D.dis_spec η I7) (D'.dis_spec η I7) hfr, hg,
    D.ae_zetaU_eq η hg, D'.ae_zetaU_eq η hg'] with p ⟨r, hr0, hrt, N₁, N₂, a, ha, hθ⟩ hgp hz hz'
  rw [hz, hz', θc_eq_θk, θc_eq_θk, hθ]
  have hinv : ∀ b : Ew dw, (D.θc η p).map (fun z : Ew dw × Tq dq => (z.1 + b, z.2)) =
      D.θc η p := fun b => by
    have e : (fun z : Ew dw × Tq dq => (z.1 + b, z.2)) = (· + (b, 0)) :=
      funext fun z => Prod.ext rfl (add_zero _).symm
    rw [e]; exact D.flat_all η hgp b
  have hfin : ∀ k : ℕ, D.θc η p (Metric.closedBall (0 : Ew dw) k ×ˢ
      Metric.closedBall (0 : Tq dq) k) ≠ ∞ := fun k => by
    rw [closedBall_prod_same, Prod.mk_zero_zero]; exact (hgp.2.1 k).ne
  exact sameUnits_of_skew hinv hfin hr0 hrt N₁ N₂ ha

/-- **The discrete case does not depend on the coordinate data** (nor on the chosen
disintegrations): for two coordinate data with the same planes at almost every center, good at
almost every center. -/
theorem caseAt_disc_iff (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] (D D' : I.CoordData dw dq) (hQ : D.ιQ = D'.ιQ)
    (hfr : ∀ᵐ p ∂(I.G.lift η), FrameRel D D' p) (hg : ∀ᵐ p ∂(I.G.lift η), D.Good η p)
    (hg' : ∀ᵐ p ∂(I.G.lift η), D'.Good η p) :
    I.CaseAt (I.DiscC (D.zetaU η)) η ↔ I.CaseAt (I.DiscC (D'.zetaU η)) η := by
  have hs := ae_sameUnits_zetaU I7 η D D' hQ hfr hg hg'
  constructor
  · intro h
    filter_upwards [h, hs] with p hp hsp hc
    exact hsp.disc (hp hc)
  · intro h
    filter_upwards [h, hs] with p hp hsp hc
    exact hsp.symm.disc (hp hc)

/-- **The mixed case does not depend on the coordinate data** (as `caseAt_disc_iff`). -/
theorem caseAt_mix_iff (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] (D D' : I.CoordData dw dq) (hQ : D.ιQ = D'.ιQ)
    (hfr : ∀ᵐ p ∂(I.G.lift η), FrameRel D D' p) (hg : ∀ᵐ p ∂(I.G.lift η), D.Good η p)
    (hg' : ∀ᵐ p ∂(I.G.lift η), D'.Good η p) :
    I.CaseAt (I.MixC (D.zetaU η)) η ↔ I.CaseAt (I.MixC (D'.zetaU η)) η := by
  have hs := ae_sameUnits_zetaU I7 η D D' hQ hfr hg hg'
  constructor
  · intro h
    filter_upwards [h, hs] with p hp hsp hc
    exact hsp.mix (hp hc)
  · intro h
    filter_upwards [h, hs] with p hp hsp hc
    exact hsp.symm.mix (hp hc)

end Units

section Stages

/-- the coordinate vector `ce` reads the scalar direction -/
lemma Z_ce (D : I.CoordData dw dq) (p : I.G.Mt) : D.Z p *ᵥ ce = D.e p := by
  rw [D.Z_mulVec]
  have h1 : (fun k => (ce : IZ dw dq → ℝ) (Sum.inl (Sum.inr k))) = 0 := funext fun _ => rfl
  have h2 : (fun k => (ce : IZ dw dq → ℝ) (Sum.inr (Sum.inr k))) = 0 := funext fun _ => rfl
  rw [h1, h2]
  simp [ce]

/-- the frame properties of `CoordProps` at one center -/
def Props (D : I.CoordData dw dq) (p : I.G.Mt) (W Wp : Submodule ℝ (Fin I.G.V.dV → ℝ)) : Prop :=
  (∀ v, D.A p *ᵥ v ∈ W) ∧ Function.Injective (D.A p).mulVec ∧
    (∀ v, (I.G.dev p).2 ⬝ᵥ (D.A p *ᵥ v) = 0) ∧ D.e p ∈ Wp ∧ D.e p ∉ W

private lemma frame_half (D D' : I.CoordData dw dq) {p : I.G.Mt}
    {W : Submodule ℝ (Fin I.G.V.dV → ℝ)} {Wpf : Matrix (Fin I.G.V.dV) (Fin (dw + 2)) ℝ}
    (hWp : 0 < gramDet Wpf) (hy : (I.G.dev p).2 ∈ W) (hn : W ≤ LinearMap.range Wpf.mulVecLin)
    (hD : Props D p W (LinearMap.range Wpf.mulVecLin))
    (hD' : Props D' p W (LinearMap.range Wpf.mulVecLin)) :
    (∀ w : Ew dw, ∃ w', D.Z p *ᵥ cW (dq := dq) w = D'.Z p *ᵥ cW w') ∧
      (∃ (w' : Ew dw) (a : ℝ), D.Z p *ᵥ ce = D'.Z p *ᵥ (cW w' + a • ce)) := by
  obtain ⟨hA1, -, -, he1, -⟩ := hD
  obtain ⟨hA1', hA2', hA3', he1', he2'⟩ := hD'
  have hco := RelPlanes.exists_coeffs_of_dim hWp (I.dev_snd_ne_zero p) hy hA1' hA2' hA3' he2' hn
    he1'
  have hZ' : ∀ (a : ℝ) (v : Fin dw → ℝ), D'.Z p *ᵥ cW (dq := dq) (Sum.elim (fun _ => a) v) =
      a • (I.G.dev p).2 + D'.A p *ᵥ v := fun a v => by
    rw [D'.Z_cW]
    rfl
  refine ⟨fun w => ?_, ?_⟩
  · have hxW : D.Z p *ᵥ cW (dq := dq) w ∈ W := by
      rw [D.Z_cW]
      exact W.add_mem (W.smul_mem _ hy) (hA1 _)
    obtain ⟨a, v, t, hx⟩ := hco _ (hn hxW)
    have ht : t = 0 := by
      by_contra ht
      apply he2'
      have : D'.e p = t⁻¹ • (D.Z p *ᵥ cW (dq := dq) w - a • (I.G.dev p).2 - D'.A p *ᵥ v) := by
        have e : a • (I.G.dev p).2 + D'.A p *ᵥ v + t • D'.e p - a • (I.G.dev p).2 -
            D'.A p *ᵥ v = t • D'.e p := by abel
        rw [hx, e, smul_smul, inv_mul_cancel₀ ht, one_smul]
      rw [this]
      exact W.smul_mem _ (W.sub_mem (W.sub_mem hxW (W.smul_mem _ hy)) (hA1' _))
    refine ⟨Sum.elim (fun _ => a) v, ?_⟩
    rw [hZ', hx, ht, zero_smul, add_zero]
  · obtain ⟨a, v, t, hx⟩ := hco _ he1
    refine ⟨Sum.elim (fun _ => a) v, t, ?_⟩
    rw [Z_ce, hx, Matrix.mulVec_add, hZ', Matrix.mulVec_smul, Z_ce]

/-- **The planes of two frames with the properties of `CoordProps` agree** (`FrameRel`), given
the stage frames at the center: `y ∈ W ⊂ W_{+}` with `W_{+}` of full rank, and both data
directed. -/
theorem frameRel_of_props (D D' : I.CoordData dw dq) {p : I.G.Mt}
    {W : Submodule ℝ (Fin I.G.V.dV → ℝ)} {Wpf : Matrix (Fin I.G.V.dV) (Fin (dw + 2)) ℝ}
    (hWp : 0 < gramDet Wpf) (hy : (I.G.dev p).2 ∈ W) (hn : W ≤ LinearMap.range Wpf.mulVecLin)
    (hD : Props D p W (LinearMap.range Wpf.mulVecLin))
    (hD' : Props D' p W (LinearMap.range Wpf.mulVecLin)) (hF : D.Full p) (hF' : D'.Full p) :
    FrameRel D D' p := by
  obtain ⟨h1, h2⟩ := frame_half D D' hWp hy hn hD hD'
  obtain ⟨h3, h4⟩ := frame_half D' D hWp hy hn hD' hD
  exact ⟨hF, hF', h1, h3, h2, h4⟩

variable (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-- **Two coordinate data of a positive stage have the same planes** at almost every center
(`PosData`: both frame `W_ℓ = span(y, S(η), Ê_ℓ)` and `e ∈ W_{ℓ+1} \ W_ℓ`, with the same `Q`
frame; Lemma 5.7 nesting and full rank at good nested base points). -/
theorem ae_frameRel_pos {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) {η : Measure (unitAreaLocus A)}
    (hs : Module.finrank ℝ (I.relStab η) = s) {D D' : I.CoordData (s + ℓ) (I.G.V.r - s)}
    (hD : I.PosData FI Kc Γm Γp Fl s ℓ η D) (hD' : I.PosData FI Kc Γm Γp Fl s ℓ η D')
    (hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p)) :
    ∀ᵐ p ∂(I.G.lift η), FrameRel D D' p := by
  filter_upwards [hD.2, hD'.2, hbase, I.ae_full_pos FI Fl Kc Γm Γp hℓ hs hD hbase,
    I.ae_full_pos FI Fl Kc Γm Γp hℓ hs hD' hbase] with p hp hp' hb hF hF'
  refine frameRel_of_props D D' (Wpf := I.WposF FI Fl η s (ℓ + 1) p)
    (I.gramDet_WposF_pos FI Fl hs (ℓ := ℓ + 1) (by omega) hb.1) ?_ ?_ hp.1 hp'.1 hF hF'
  · rw [I.range_WposF FI Fl hs ℓ p, StratumInputs.relPl, CD2.range_snocCol]
    exact Submodule.mem_sup_right (Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self _))
  · rw [I.range_WposF FI Fl hs ℓ p, I.range_WposF FI Fl hs (ℓ + 1) p]
    exact sup_le_sup_left (I.range_relPl_le FI Fl hb.2.1 hℓ) _

/-- **Two coordinate data of a negative stage have the same planes** at almost every center
(`NegData`: both frame `W_k^- = (ℝy + Ê_k)^{⊥_Ω}` and `e ∈ W_{k-1}^- \ W_k^-`; `Q = 0`). -/
theorem ae_frameRel_neg {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2)
    {η : Measure (unitAreaLocus A)} {D D' : I.CoordData (I.dwn k) 0}
    (hD : I.NegData FI Kc Γm Γp Fl k η D) (hD' : I.NegData FI Kc Γm Γp Fl k η D')
    (hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p)) :
    ∀ᵐ p ∂(I.G.lift η), FrameRel D D' p := by
  filter_upwards [hD, hD', hbase, I.ae_full_neg FI Fl Kc Γm Γp hk1 hkn hD hbase,
    I.ae_full_neg FI Fl Kc Γm Γp hk1 hkn hD' hbase] with p hp hp' hb hF hF'
  have hd := I.le_dV_of_neg hkn p
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have hk2 : k ≤ I.G.V.N - 2 := by omega
  have hk3 : k - 1 ≤ I.G.V.N - 2 := by omega
  have hm1 : I.dwn k + 1 + (k + 1) = I.G.V.dV := by unfold StratumInputs.dwn; omega
  have hm2 : I.dwn k + 2 + (k - 1 + 1) = I.G.V.dV := by unfold StratumInputs.dwn; omega
  have hW1 := I.WnegF_spec FI Fl hk2 hm1 hb.1
  have hW2 := I.WnegF_spec FI Fl hk3 hm2 hb.1
  refine frameRel_of_props D D' (Wpf := I.WnegF FI Fl (I.dwn k + 2) (k - 1) p) hW2.2 ?_ ?_
    hp.1 hp'.1 hF hF'
  · rw [hW1.1]
    exact I.dev_snd_mem_omegaPerp FI Fl k hb.1
  · rw [hW1.1, hW2.1]
    refine I.omegaPerp_anti ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact I.range_relPl_le FI Fl hb.2.1 (by omega)

end Stages

section Paper

variable (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-- **Step (i) of the route, positive stages: the cases do not depend on the choices.**  For a
label `η` (finite, reading predicate and Lemma 7.2 almost surely, `dim S(η) = s`) under the section
hypothesis of the stage `ℓ`, the discrete and the mixed case read with the constructed coordinate
data `Dpos` (a `Classical.choose`) hold iff they hold for *any* coordinate data `D'` of the paper
(`PosData`), each read through its own chosen disintegration.  Hypotheses: `I7`, `hR` (G); `hFl`
(D); `hgap` (Theorem 3.1); `hRd`, `hcompl` (as in `ae_good_pos`); `hs`, `hℓ` (D); `hD'` (D); `hsec`
(the section hypothesis). -/
theorem caseAt_pos_iff (I7 : Sec7Inputs I.G) (hFl : ∀ k hk, Measurable (Fl k hk))
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) {s ℓ : ℕ}
    (hs : Module.finrank ℝ (I.relStab η) = s) (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {D' : I.CoordData (s + ℓ) (I.G.V.r - s)} (hD' : I.PosData FI Kc Γm Γp Fl s ℓ η D')
    (hsec : I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η) :
    (I.CaseAt (I.DiscC ((I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU η)) η ↔
        I.CaseAt (I.DiscC (D'.zetaU η)) η) ∧
      (I.CaseAt (I.MixC ((I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU η)) η ↔
        I.CaseAt (I.MixC (D'.zetaU η)) η) := by
  have hD := I.Dpos_spec FI Kc Γm Γp (I.posData_exists I7 Fl hFl hR hgap η hRd hs hℓ)
  have hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p) :=
    I.ae_lift_of_ae η (hRd.mono fun x hx p hp => hp ▸ hx.1)
  have hQ : (I.Dpos FI Kc Γm Γp Fl s ℓ η).ιQ = D'.ιQ := hD.1.trans hD'.1.symm
  have hfr := ae_frameRel_pos FI Fl Kc Γm Γp hℓ hs hD hD' hbase
  have hg := I.ae_good_pos I7 FI Fl Kc Γm Γp hR hgap η hRd hcompl hs hℓ hD hsec
  have hg' := I.ae_good_pos I7 FI Fl Kc Γm Γp hR hgap η hRd hcompl hs hℓ hD' hsec
  exact ⟨caseAt_disc_iff I7 η _ _ hQ hfr hg hg', caseAt_mix_iff I7 η _ _ hQ hfr hg hg'⟩

/-- **Step (i), negative stages** (as `caseAt_pos_iff`; `Q = 0`, no condition on `dim S`). -/
theorem caseAt_neg_iff (I7 : Sec7Inputs I.G) (hFl : ∀ k hk, Measurable (Fl k hk))
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2)
    {D' : I.CoordData (I.dwn k) 0} (hD' : I.NegData FI Kc Γm Γp Fl k η D')
    (hsec : I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η) :
    I.CaseAt (I.DiscC ((I.Dneg FI Kc Γm Γp Fl k η).zetaU η)) η ↔
      I.CaseAt (I.DiscC (D'.zetaU η)) η := by
  have hD := I.Dneg_spec FI Kc Γm Γp (I.negData_exists I7 Fl hFl hR hgap η hRd hk1 hkn)
  have hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p) :=
    I.ae_lift_of_ae η (hRd.mono fun x hx p hp => hp ▸ hx.1)
  have hQ : (I.Dneg FI Kc Γm Γp Fl k η).ιQ = D'.ιQ := by
    ext i j
    exact j.elim0
  have hfr := ae_frameRel_neg FI Fl Kc Γm Γp hk1 hkn hD hD' hbase
  have hg := I.ae_good_neg I7 FI Fl Kc Γm Γp hR hgap η hRd hcompl hk1 hkn hD hsec
  have hg' := I.ae_good_neg I7 FI Fl Kc Γm Γp hR hgap η hRd hcompl hk1 hkn hD' hsec
  exact caseAt_disc_iff I7 η _ _ hQ hfr hg hg'

/-- **The case implication of a positive stage in choice-free form** (in the coordinate data):
for a label as in `caseAt_pos_iff`, `SecAt → CaseAt` for `Dpos` iff `SecAt →` the case holds for
every coordinate data of the paper. -/
theorem caseImp_pos_iff (I7 : Sec7Inputs I.G) (hFl : ∀ k hk, Measurable (Fl k hk))
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) {s ℓ : ℕ}
    (hs : Module.finrank ℝ (I.relStab η) = s) (hℓ : ℓ < (I.G.V.N - 2) / 2) :
    ((I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η →
        I.CaseAt (I.DiscC ((I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU η)) η) ↔
      (I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η →
        ∀ D, I.PosData FI Kc Γm Γp Fl s ℓ η D → I.CaseAt (I.DiscC (D.zetaU η)) η)) ∧
    ((I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η →
        I.CaseAt (I.MixC ((I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU η)) η) ↔
      (I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η →
        ∀ D, I.PosData FI Kc Γm Γp Fl s ℓ η D → I.CaseAt (I.MixC (D.zetaU η)) η)) := by
  have hD := I.Dpos_spec FI Kc Γm Γp (I.posData_exists I7 Fl hFl hR hgap η hRd hs hℓ)
  refine ⟨⟨fun h hsec D hD' => ?_, fun h hsec => h hsec _ hD⟩,
    ⟨fun h hsec D hD' => ?_, fun h hsec => h hsec _ hD⟩⟩
  · exact (caseAt_pos_iff FI Fl Kc Γm Γp I7 hFl hR hgap η hRd hcompl hs hℓ hD' hsec).1.1 (h hsec)
  · exact (caseAt_pos_iff FI Fl Kc Γm Γp I7 hFl hR hgap η hRd hcompl hs hℓ hD' hsec).2.1 (h hsec)

/-- **The case implication of a negative stage in choice-free form** (as `caseImp_pos_iff`). -/
theorem caseImp_neg_iff (I7 : Sec7Inputs I.G) (hFl : ∀ k hk, Measurable (Fl k hk))
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2) :
    (I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η →
        I.CaseAt (I.DiscC ((I.Dneg FI Kc Γm Γp Fl k η).zetaU η)) η) ↔
      (I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η →
        ∀ D, I.NegData FI Kc Γm Γp Fl k η D → I.CaseAt (I.DiscC (D.zetaU η)) η) := by
  have hD := I.Dneg_spec FI Kc Γm Γp (I.negData_exists I7 Fl hFl hR hgap η hRd hk1 hkn)
  refine ⟨fun h hsec D hD' => ?_, fun h hsec => h hsec _ hD⟩
  exact (caseAt_neg_iff FI Fl Kc Γm Γp I7 hFl hR hgap η hRd hcompl hk1 hkn hD' hsec).1 (h hsec)

end Paper

section WrongDim

/-- the point mass at `0` has a discrete ray stabilizer: `J = 0` -/
theorem lineal_rayStab_dirac :
    lineal (LabelMeas.rayStab (Tq dq) (Measure.dirac (0 : Tq dq))) = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  have h1 := mem_lineal.1 hv 1
  rw [one_smul] at h1
  obtain ⟨c, -, -, hc⟩ := LabelMeas.mem_rayStab_self.1 h1
  by_contra hv0
  have h2 : (Measure.dirac (0 : Tq dq)).map (fun x => x + v) {v} =
      (c • Measure.dirac (0 : Tq dq)) {v} := by rw [hc]
  rw [Measure.map_apply (measurable_add_const v) (measurableSet_singleton v),
    Measure.dirac_apply_of_mem (by simp)] at h2
  have h3 : Measure.dirac (0 : Tq dq) {v} = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton v)]
    exact indicator_of_notMem (fun h : (0 : Tq dq) ∈ ({v} : Set (Tq dq)) =>
      hv0 (mem_singleton_iff.1 h).symm) _
  rw [smul_apply, h3, smul_zero] at h2
  exact one_ne_zero h2

/-- a frame with a zero column is not direct -/
lemma not_full_of_col (D : I.CoordData dw dq) (p : I.G.Mt) (j : IZ dw dq)
    (hj : ∀ i, D.Z p i j = 0) : ¬ D.Full p := by
  intro h
  apply h
  refine Matrix.det_eq_zero_of_row_eq_zero j fun k => ?_
  simp [Matrix.mul_apply, hj]

lemma zetaU_eq_dirac_of_not_full (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (h : ∀ p, ¬ D.Full p) (p : I.G.Mt) : D.zetaU η p = Measure.dirac 0 :=
  D.zetaU_of_not_mem η fun hp => h p (D.GoodU_one η hp).1

/-- no injective frame of `s + ℓ ≥ ℓ + 1` vectors orthogonal to `y` fits in `ℝy + Ê_ℓ` -/
lemma false_of_frame {d s ℓ : ℕ} (hs : 1 ≤ s) {y : Fin d → ℝ} (hy : y ≠ 0)
    {Am : Matrix (Fin d) (Fin (s + ℓ)) ℝ} {R : Matrix (Fin d) (Fin (ℓ + 1)) ℝ}
    (hyR : y ∈ LinearMap.range R.mulVecLin) (hAR : ∀ v, Am *ᵥ v ∈ LinearMap.range R.mulVecLin)
    (hAinj : Function.Injective Am.mulVec) (hAy : ∀ v, y ⬝ᵥ (Am *ᵥ v) = 0) : False := by
  set RA := LinearMap.range Am.mulVecLin
  set Y := Submodule.span ℝ {y}
  set RR := LinearMap.range R.mulVecLin
  have h1 : Module.finrank ℝ RA = s + ℓ := by
    rw [LinearMap.finrank_range_of_inj (f := Am.mulVecLin) hAinj, Module.finrank_fin_fun]
  have h2 : Module.finrank ℝ Y = 1 := finrank_span_singleton hy
  have h3 : RA ⊓ Y = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨⟨u, rfl⟩, hv⟩
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hv
    have h0 : y ⬝ᵥ (t • y) = 0 := by rw [ht, Matrix.mulVecLin_apply]; exact hAy u
    rw [Submodule.mem_bot, ← ht]
    rw [dotProduct_smul, smul_eq_mul] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · rw [h, zero_smul]
    · exact absurd (dotProduct_self_eq_zero.1 h) hy
  have h4 : RA ⊔ Y ≤ RR := sup_le (by rintro _ ⟨v, rfl⟩; exact hAR v)
    ((Submodule.span_singleton_le_iff_mem _ _).2 hyR)
  have h5 : Module.finrank ℝ RR ≤ ℓ + 1 := by
    have := LinearMap.finrank_range_le R.mulVecLin
    rwa [Module.finrank_fin_fun] at this
  have h6 := Submodule.finrank_sup_add_finrank_inf_eq RA Y
  rw [h3, finrank_bot, h1, h2] at h6
  have h7 := Submodule.finrank_mono h4
  omega

variable (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-- **Labels of another dimension of `S`**: if `dim S(η) ≠ s`, the constructed data of the
positive stages are degenerate, so their centered measures are the point mass at every center
(or the counting lift vanishes): the frame of `Q` is `0` (`ιQmat` of the wrong dimension), or
`Q = 0` and then no data of the paper exist (`false_of_frame`) and the trivial data have
`e = 0`. -/
theorem Dpos_dirac_or_zero {s ℓ : ℕ} (η : Measure (unitAreaLocus A))
    (hs : Module.finrank ℝ (I.relStab η) ≠ s) :
    (∀ p, (I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU η p = Measure.dirac 0) ∨ I.G.lift η = 0 := by
  by_cases hrs : s < I.G.V.r
  · left
    refine zetaU_eq_dirac_of_not_full _ η fun p => ?_
    refine not_full_of_col _ p (Sum.inr (Sum.inr ⟨0, by omega⟩)) fun i => ?_
    simp only [CoordData.Z, Matrix.of_apply, Sum.elim_inr, I.Dpos_ιQ FI Kc Γm Γp Fl s ℓ η]
    simp [StratumInputs.ιQr, StratumInputs.ιQmat, hs]
  · have hS : Module.finrank ℝ (I.relStab η) ≤ I.G.V.r := by
      rw [← I.finrank_K]
      exact Submodule.finrank_mono (I.relStab_le_K η)
    have hs1 : 1 ≤ s := by omega
    unfold StratumInputs.Dpos
    split_ifs with h
    · right
      by_contra hne
      have : (ae (I.G.lift η)).NeBot := ae_neBot.2 hne
      obtain ⟨p, ⟨hA1, hA2, hA3, -, -⟩, -⟩ := h.choose_spec.2.exists
      have hSfr : I.Sfr η s = 0 := by
        unfold StratumInputs.Sfr
        simp [hs]
      refine false_of_frame hs1 (I.dev_snd_ne_zero p) (R := I.relPl FI Fl ℓ p) ?_ (fun v => ?_)
        hA2 hA3
      · rw [StratumInputs.relPl, CD2.range_snocCol]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · obtain ⟨c, hc⟩ := hA1 v
        rw [← hc, Matrix.mulVecLin_apply, I.WposF_mulVec, hSfr, Matrix.zero_mulVec, zero_add]
        exact ⟨_, rfl⟩
    · left
      refine zetaU_eq_dirac_of_not_full _ η fun p => ?_
      refine not_full_of_col _ p (Sum.inr (Sum.inl ())) fun i => ?_
      simp [CoordData.Z, StratumInputs.trivData]

/-- **The discrete case for labels of another dimension of `S`** holds trivially. -/
theorem caseAt_disc_of_ne {s ℓ : ℕ} (η : Measure (unitAreaLocus A))
    (hs : Module.finrank ℝ (I.relStab η) ≠ s) :
    I.CaseAt (I.DiscC ((I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU η)) η := by
  rcases Dpos_dirac_or_zero FI Fl Kc Γm Γp η hs with h | h
  · exact Eventually.of_forall fun p _ => by
      change lineal _ = ⊥
      rw [h p]
      exact lineal_rayStab_dirac
  · rw [StratumInputs.CaseAt, h, ae_zero]
    exact Filter.eventually_bot

/-- **The mixed case for labels of another dimension of `S`** holds iff almost no center is
complete. -/
theorem caseAt_mix_of_ne {s ℓ : ℕ} (η : Measure (unitAreaLocus A))
    (hs : Module.finrank ℝ (I.relStab η) ≠ s) :
    I.CaseAt (I.MixC ((I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU η)) η ↔
      I.G.lift η (I.G.comp ⁻¹' I.G.completeC) = 0 := by
  rcases Dpos_dirac_or_zero FI Fl Kc Γm Γp η hs with h | h
  · have hn : ∀ p, ¬ I.MixC ((I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU η) p := fun p => by
      rintro ⟨q, hq, hl⟩
      rw [h p, lineal_rayStab_dirac] at hl
      have : ((1 : ℝ), q) ∈ (⊥ : Submodule ℝ (Tq (I.G.V.r - s))) := by
        rw [hl]; exact Submodule.mem_span_singleton_self _
      rw [Submodule.mem_bot, Prod.ext_iff] at this
      exact one_ne_zero this.1
    rw [StratumInputs.CaseAt, ae_iff]
    simp only [hn, imp_false, not_not]
    rfl
  · rw [StratumInputs.CaseAt, h]
    simp

end WrongDim

section Labels

/-- **Null measurability from agreement with a null-measurable set on a measurable set of
labels of full mass** (`SecCaseMeas.nullMeasurableSet_of_agree` with a null-measurable `M`). -/
theorem nullMeasurableSet_of_agree' {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    {T M Gd : Set (Measure (unitAreaLocus A))} (hM : NullMeasurableSet M (ν.map lab))
    (hGd : MeasurableSet Gd) (hGd0 : ∀ᵐ z ∂ν, lab z ∈ Gd) (hTM : ∀ η ∈ Gd, (η ∈ T ↔ η ∈ M)) :
    NullMeasurableSet T (ν.map lab) := by
  have hae : ∀ᵐ η ∂(ν.map lab), η ∈ Gd := by
    rw [ae_iff]
    change (ν.map lab) Gdᶜ = 0
    rw [Measure.map_apply hlab hGd.compl]
    exact ae_iff.1 hGd0
  refine hM.congr ?_
  filter_upwards [hae] with η hη
  exact (hTM η hη).symm

/-- **The good labels**: a Giry-measurable set of finite measures carried by a property of
`ν`-almost every point, containing almost every label. -/
theorem exists_goodLabels {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    (hbind : ν = ν.bind lab) (hprob : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z))
    {Rp : unitAreaLocus A → Prop} (hRν : ∀ᵐ x ∂ν, Rp x) :
    ∃ Gd : Set (Measure (unitAreaLocus A)), MeasurableSet Gd ∧ (∀ᵐ z ∂ν, lab z ∈ Gd) ∧
      ∀ η ∈ Gd, IsFiniteMeasure η ∧ ∀ᵐ x ∂η, Rp x := by
  set Bad := toMeasurable ν {x | ¬ Rp x} with hBad
  have hBadm : MeasurableSet Bad := measurableSet_toMeasurable _ _
  have hBad0 : ν Bad = 0 := by rw [hBad, measure_toMeasurable]; exact ae_iff.1 hRν
  refine ⟨{η | η univ ≠ ∞ ∧ η Bad = 0}, ?_, ?_, fun η hη => ⟨⟨lt_top_iff_ne_top.2 hη.1⟩, ?_⟩⟩
  · exact ((Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton ∞).compl).inter
      ((Measure.measurable_coe hBadm) (measurableSet_singleton 0))
  · have h1 : ∫⁻ z, lab z Bad ∂ν = 0 := by
      rw [← Measure.bind_apply hBadm hlab.aemeasurable, ← hbind]; exact hBad0
    have h2 := (lintegral_eq_zero_iff ((Measure.measurable_coe hBadm).comp hlab)).1 h1
    filter_upwards [h2, hprob] with z hz hfin
    exact ⟨measure_ne_top _ _, hz⟩
  · rw [ae_iff]
    exact measure_mono_null (fun x hx => subset_toMeasurable ν {x | ¬ Rp x} hx) hη.2

variable (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-- **Reduction of `hcase` (positive stages, discrete case) to the choice-free case set.** The
case implication `{η | SecAt → CaseAt (DiscC (Dpos …).zetaU)}` is null measurable for the law of
the labels as soon as the set of labels with `dim S = s` at which the section hypothesis implies
the discrete case for *every* coordinate data of the paper is. (On the good labels of dimension `s`
the two agree, `caseImp_pos_iff`; on the labels of another dimension the case holds trivially,
`caseAt_disc_of_ne`.) Hypotheses: `I7`, `hR` (G); `hFl` (D); `hgap`; `hbind`, `hprob` (D: labels);
`hRν` (reading predicate `ν`-a.s.); `hcomplν` (Lemma 7.2 `ν`-a.s., `ae_complete_of_inputs`); `hLs`
(proved: `nullMeasurableSet_finrank_eq_lab`); `hCF` (**the remaining gap**). -/
theorem hcase_disc_pos_of_choiceFree (I7 : Sec7Inputs I.G) (hFl : ∀ k hk, Measurable (Fl k hk))
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (ν : Measure (unitAreaLocus A)) (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (hlab : Measurable lab) (hbind : ν = ν.bind lab) (hprob : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z))
    (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcomplν : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2)
    (hLs : NullMeasurableSet {η | Module.finrank ℝ (I.relStab η) = s} (ν.map lab))
    (hCF : NullMeasurableSet {η | Module.finrank ℝ (I.relStab η) = s ∧
      (I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η →
        ∀ D, I.PosData FI Kc Γm Γp Fl s ℓ η D → I.CaseAt (I.DiscC (D.zetaU η)) η)} (ν.map lab)) :
    NullMeasurableSet {η | I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η →
      I.CaseAt (I.DiscC ((I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU η)) η} (ν.map lab) := by
  obtain ⟨Gd, hGd, hGd0, hGdη⟩ := exists_goodLabels hlab hbind hprob (hRν.and hcomplν)
  refine nullMeasurableSet_of_agree' hlab (hCF.union hLs.compl) hGd hGd0 fun η hη => ?_
  obtain ⟨hfin, hRc⟩ := hGdη η hη
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
  by_cases hs : Module.finrank ℝ (I.relStab η) = s
  · rw [(caseImp_pos_iff FI Fl Kc Γm Γp I7 hFl hR hgap η (hRc.mono fun _ h => h.1)
      (hRc.mono fun _ h => h.2) hs hℓ).1]
    simp [hs]
  · simp only [hs, false_and, not_false_eq_true, or_true, iff_true]
    exact fun _ => caseAt_disc_of_ne FI Fl Kc Γm Γp η hs

/-- **Reduction of `hcase` (positive stages, mixed case) to the choice-free case set** (as
`hcase_disc_pos_of_choiceFree`; on the labels of another dimension the case holds iff almost no
center is complete, `caseAt_mix_of_ne`, a Giry-measurable condition by
`SecCaseMeas.measurable_lift_apply`, and the section set is null measurable by
`SecCaseMeas.nullMeasurableSet_secAt_gWpos`). -/
theorem hcase_mix_pos_of_choiceFree (I7 : Sec7Inputs I.G) (hFl : ∀ k hk, Measurable (Fl k hk))
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (ν : Measure (unitAreaLocus A)) (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (hlab : Measurable lab) (hbind : ν = ν.bind lab) (hprob : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z))
    (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcomplν : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2)
    (hLs : NullMeasurableSet {η | Module.finrank ℝ (I.relStab η) = s} (ν.map lab))
    (hCF : NullMeasurableSet {η | Module.finrank ℝ (I.relStab η) = s ∧
      (I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η →
        ∀ D, I.PosData FI Kc Γm Γp Fl s ℓ η D → I.CaseAt (I.MixC (D.zetaU η)) η)} (ν.map lab)) :
    NullMeasurableSet {η | I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η →
      I.CaseAt (I.MixC ((I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU η)) η} (ν.map lab) := by
  obtain ⟨Gd, hGd, hGd0, hGdη⟩ := exists_goodLabels hlab hbind hprob (hRν.and hcomplν)
  have hSec := SecCaseMeas.nullMeasurableSet_secAt_gWpos I FI Kc Γm Γp I7 Fl hFl hR hgap ν lab
    hlab hbind hprob hRν hℓ.le
  have hZ : MeasurableSet {η : Measure (unitAreaLocus A) |
      I.G.lift η (I.G.comp ⁻¹' I.G.completeC) = 0} :=
    (SecCaseMeas.measurable_lift_apply I I7 (I.G.measurable_comp I.G.measurableSet_completeC))
      (measurableSet_singleton 0)
  refine nullMeasurableSet_of_agree' hlab
    (hCF.union (hLs.compl.inter (hSec.compl.union hZ.nullMeasurableSet))) hGd hGd0
    fun η hη => ?_
  obtain ⟨hfin, hRc⟩ := hGdη η hη
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff]
  by_cases hs : Module.finrank ℝ (I.relStab η) = s
  · rw [(caseImp_pos_iff FI Fl Kc Γm Γp I7 hFl hR hgap η (hRc.mono fun _ h => h.1)
      (hRc.mono fun _ h => h.2) hs hℓ).2]
    simp [hs]
  · rw [caseAt_mix_of_ne FI Fl Kc Γm Γp η hs]
    simp only [hs, false_and, false_or, not_false_eq_true, true_and]
    tauto

/-- **Reduction of `hcase` (negative stages) to the choice-free case set** (`caseImp_neg_iff`;
no condition on `dim S`). -/
theorem hcase_neg_of_choiceFree (I7 : Sec7Inputs I.G) (hFl : ∀ k hk, Measurable (Fl k hk))
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (ν : Measure (unitAreaLocus A)) (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (hlab : Measurable lab) (hbind : ν = ν.bind lab) (hprob : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z))
    (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcomplν : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2)
    (hCF : NullMeasurableSet {η | I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η →
      ∀ D, I.NegData FI Kc Γm Γp Fl k η D → I.CaseAt (I.DiscC (D.zetaU η)) η} (ν.map lab)) :
    NullMeasurableSet {η | I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η →
      I.CaseAt (I.DiscC ((I.Dneg FI Kc Γm Γp Fl k η).zetaU η)) η} (ν.map lab) := by
  obtain ⟨Gd, hGd, hGd0, hGdη⟩ := exists_goodLabels hlab hbind hprob (hRν.and hcomplν)
  refine nullMeasurableSet_of_agree' hlab hCF hGd hGd0 fun η hη => ?_
  obtain ⟨hfin, hRc⟩ := hGdη η hη
  exact caseImp_neg_iff FI Fl Kc Γm Γp I7 hFl hR hgap η (hRc.mono fun _ h => h.1)
    (hRc.mono fun _ h => h.2) hk1 hkn

end Labels

end CaseMeas
end Thm18
end RationalBilliards
