/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.CaseSetsParametric

/-!
# The case of a label does not depend on the frame of `Q`

Two frames of `Q` give coordinates (7.3) that differ by
`(w, (t, q)) ↦ (N₁ w + N₂ (t, q), (a t, M q))` with `N₁`, `M` invertible and `a ≠ 0`
(`exists_coordChangeQ`), and the discrete and the mixed case are invariant under such a change
(`SameUnitsQ.disc`, `SameUnitsQ.mix`). So the case sets can be read with a measurable frame (tex
2530–2570).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Units2

open LabelMeas Centered

set_option linter.unusedSectionVars false

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- **Change of the scalar unit and of the frame of `Q`** on `W⁺/W ≅ ℝ ⊕ Q`:
`(t, q) ↦ (c t, M q)`. -/
def dilQ (c : ℝ) (M : Q ≃ₗ[ℝ] Q) : ℝ × Q →ₗ[ℝ] ℝ × Q :=
  LinearMap.prodMap (c • LinearMap.id) (M : Q →ₗ[ℝ] Q)

lemma dilQ_apply (c : ℝ) (M : Q ≃ₗ[ℝ] Q) (z : ℝ × Q) : dilQ c M z = (c * z.1, M z.2) := by
  simp [dilQ]

lemma dilQ_inv_dilQ {c : ℝ} (hc : c ≠ 0) (M : Q ≃ₗ[ℝ] Q) (z : ℝ × Q) :
    dilQ c⁻¹ M.symm (dilQ c M z) = z := by
  rw [dilQ_apply, dilQ_apply]
  ext
  · simp only; field_simp
  · simp

lemma dilQ_dilQ_inv {c : ℝ} (hc : c ≠ 0) (M : Q ≃ₗ[ℝ] Q) (z : ℝ × Q) :
    dilQ c M (dilQ c⁻¹ M.symm z) = z := by
  rw [dilQ_apply, dilQ_apply]
  ext
  · simp only; field_simp
  · simp

variable [MeasurableSpace Q] [BorelSpace Q]

lemma measurable_dilQ (c : ℝ) (M : Q ≃ₗ[ℝ] Q) : Measurable (dilQ c M) := by
  have e : (dilQ c M : ℝ × Q → ℝ × Q) = fun z => (c * z.1, M z.2) :=
    funext fun z => dilQ_apply c M z
  rw [e]
  exact (measurable_fst.const_mul c).prodMk
    ((M : Q →ₗ[ℝ] Q).continuous_of_finiteDimensional.measurable.comp measurable_snd)

/-- **Two centered measures in two choices of the scalar unit and of the frame of `Q`**: `ν` is a
positive finite multiple of the image of `μ` under `(t, q) ↦ (c t, M q)`. -/
def SameUnitsQ (μ ν : Measure (ℝ × Q)) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ ∃ M : Q ≃ₗ[ℝ] Q, ∃ a : ℝ≥0∞, a ≠ 0 ∧ a ≠ ∞ ∧ ν = a • μ.map (dilQ c M)

lemma SameUnitsQ.symm {μ ν : Measure (ℝ × Q)} (h : SameUnitsQ μ ν) : SameUnitsQ ν μ := by
  obtain ⟨c, hc, M, a, ha0, hat, rfl⟩ := h
  refine ⟨c⁻¹, inv_ne_zero hc, M.symm, a⁻¹, ENNReal.inv_ne_zero.2 hat,
    ENNReal.inv_ne_top.2 ha0, ?_⟩
  rw [Measure.map_smul _ (measurable_dilQ _ _).aemeasurable,
    Measure.map_map (measurable_dilQ _ _) (measurable_dilQ _ _)]
  have e : (dilQ c⁻¹ M.symm ∘ dilQ c M : ℝ × Q → ℝ × Q) = id :=
    funext fun z => dilQ_inv_dilQ hc M z
  rw [e, Measure.map_id, smul_smul, ENNReal.inv_mul_cancel ha0 hat, one_smul]

/-- the identity component of `J` after an invertible linear change of coordinates and a positive
finite factor -/
lemma lineal_smul_map {L L' : ℝ × Q →ₗ[ℝ] ℝ × Q} (hL : Measurable L) (hL' : Measurable L')
    (h1 : ∀ z, L' (L z) = z) (h2 : ∀ z, L (L' z) = z) {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ∞)
    (μ : Measure (ℝ × Q)) :
    lineal (rayStab (ℝ × Q) (a • μ.map L)) = (lineal (rayStab (ℝ × Q) μ)).comap L' := by
  ext v
  simp only [Submodule.mem_comap, mem_lineal]
  refine forall_congr' fun t => ?_
  rw [mem_rayStab, preservesRay_smul_iff ha0 hat (by fun_prop), ← mem_rayStab,
    mem_rayStab_map_iff hL hL' h1 h2 μ, map_smul]

lemma comap_span_singleton_of_inv {L L' : ℝ × Q →ₗ[ℝ] ℝ × Q} (h1 : ∀ z, L' (L z) = z)
    (h2 : ∀ z, L (L' z) = z) (x : ℝ × Q) :
    (Submodule.span ℝ {x}).comap L' = Submodule.span ℝ {L x} := by
  ext v
  simp only [Submodule.mem_comap, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, by rw [← map_smul, hs, h2]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, by rw [map_smul, h1]⟩

/-- **the discrete case does not depend on the unit nor on the frame of `Q`** -/
lemma SameUnitsQ.disc {μ ν : Measure (ℝ × Q)} (h : SameUnitsQ μ ν)
    (hμ : lineal (rayStab (ℝ × Q) μ) = ⊥) : lineal (rayStab (ℝ × Q) ν) = ⊥ := by
  obtain ⟨c, hc, M, a, ha0, hat, rfl⟩ := h
  rw [lineal_smul_map (measurable_dilQ c M) (measurable_dilQ c⁻¹ M.symm) (dilQ_inv_dilQ hc M)
    (dilQ_dilQ_inv hc M) ha0 hat, hμ, Submodule.comap_bot, LinearMap.ker_eq_bot]
  intro x y hxy
  rw [← dilQ_dilQ_inv hc M x, hxy, dilQ_dilQ_inv hc M]

/-- **the mixed case does not depend on the unit nor on the frame of `Q`**: the line
`ℝ (1, q)` becomes `ℝ (1, c⁻¹ M q)` -/
lemma SameUnitsQ.mix {μ ν : Measure (ℝ × Q)} (h : SameUnitsQ μ ν)
    (hμ : ∃ q : Q, q ≠ 0 ∧ lineal (rayStab (ℝ × Q) μ) = Submodule.span ℝ {((1 : ℝ), q)}) :
    ∃ q : Q, q ≠ 0 ∧ lineal (rayStab (ℝ × Q) ν) = Submodule.span ℝ {((1 : ℝ), q)} := by
  obtain ⟨c, hc, M, a, ha0, hat, rfl⟩ := h
  obtain ⟨q, hq, hμq⟩ := hμ
  refine ⟨c⁻¹ • M q, smul_ne_zero (inv_ne_zero hc) ((LinearEquiv.map_ne_zero_iff M).2 hq), ?_⟩
  rw [lineal_smul_map (measurable_dilQ c M) (measurable_dilQ c⁻¹ M.symm) (dilQ_inv_dilQ hc M)
    (dilQ_dilQ_inv hc M) ha0 hat, hμq,
    comap_span_singleton_of_inv (dilQ_inv_dilQ hc M) (dilQ_dilQ_inv hc M), dilQ_apply]
  have e : ((c * (1 : ℝ), M q) : ℝ × Q) = c • ((1 : ℝ), c⁻¹ • M q) := by
    ext
    · simp
    · simp [smul_smul, hc]
  rw [e, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc)]

end Units2

namespace Thm18
namespace CaseQFree

open Dynamics Moduli Centered Units2 StratumInputs StratumInputs.CoordData CaseMeas

set_option linter.unusedSectionVars false

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

section LinAlg

/-- `cq` as a linear map -/
def cqL : (Fin dq → ℝ) →ₗ[ℝ] (IZ dw dq → ℝ) where
  toFun q := CoordData.cq q
  map_add' q q' := by funext j; rcases j with i | (u | k) <;> simp [CoordData.cq]
  map_smul' a q := by funext j; rcases j with i | (u | k) <;> simp [CoordData.cq]

/-- **Each vector of the frame of `Q` of `D` lies in `W + ι_Q'(Q)` of `D'`** at the center `p`
(no scalar component): `ι_Q q = w' + ι_Q' q'` with `w'` in the `W` frame of `D'`. -/
def QRel (D D' : I.CoordData dw dq) (p : I.G.Mt) : Prop :=
  ∀ q : Fin dq → ℝ, ∃ (w' : Ew dw) (q' : Fin dq → ℝ),
    D.ιQ *ᵥ q = D'.Z p *ᵥ (cW (dq := dq) w' + CoordData.cq q')

/-- **Two coordinate data with the same planes and possibly different frames of `Q`** (D):
`FrameRel` (both sums (7.3) direct, the same `W`, scalar directions equal modulo `W`) and
`QRel` in both directions (the frames of `Q` frame complements of `W` in the same `W ⊕ ι_Q(Q)`,
modulo `W`). -/
def FrameRelQ (D D' : I.CoordData dw dq) (p : I.G.Mt) : Prop :=
  FrameRel D D' p ∧ QRel D D' p ∧ QRel D' D p

lemma range_le_Q {D D' : I.CoordData dw dq} {p : I.G.Mt} (hQ : QRel D D' p)
    (hW : ∀ w : Ew dw, ∃ w', D.Z p *ᵥ cW (dq := dq) w = D'.Z p *ᵥ cW w')
    (he : ∃ (w' : Ew dw) (a : ℝ), D.Z p *ᵥ ce = D'.Z p *ᵥ (cW w' + a • ce)) (c : IZ dw dq → ℝ) :
    ∃ c', D.Z p *ᵥ c = D'.Z p *ᵥ c' := by
  obtain ⟨w', hw'⟩ := hW (convL dw dq c).1
  obtain ⟨n, a, hn⟩ := he
  obtain ⟨w'', q', hq'⟩ := hQ (convL dw dq c).2.2
  refine ⟨cW w' + (convL dw dq c).2.1 • (cW n + a • ce) + (cW w'' + CoordData.cq q'), ?_⟩
  conv_lhs => rw [decomp c]
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, hw', hn, D.Z_cq, hq']
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul]

lemma Mm_eq_of_frameRelQ {D D' : I.CoordData dw dq} {p : I.G.Mt} (h : FrameRelQ D D' p) :
    D.Mm p = D'.Mm p := by
  obtain ⟨⟨hF, hF', hW, hW', he, he'⟩, hQ, hQ'⟩ := h
  exact Mm_eq_of_range D D' hF hF' (range_le_Q hQ hW he) (range_le_Q hQ' hW' he')

lemma qc_eq_of_frameRelQ {D D' : I.CoordData dw dq} {p : I.G.Mt} (h : FrameRelQ D D' p) :
    D.qc p = D'.qc p := by
  simp only [CoordData.qc, Mm_eq_of_frameRelQ h]

/-- **Change of coordinate data with the same `W` and another frame of `Q`** (the coordinates
(7.3) of two frames of `W⁺ = W ⊕ ℝe ⊕ Q = W ⊕ ℝe' ⊕ Q'`): the coordinates in the second frame of
a vector of `W⁺` are obtained from those in the first by
`(w, (t, q)) ↦ (N₁ w + N₂ (t, q), (a t, M q))`, `N₁` and `M` invertible, `a ≠ 0`
(generalizes `CaseMeas.exists_coordChange`, where `M = id`). -/
theorem exists_coordChangeQ (D D' : I.CoordData dw dq) {p : I.G.Mt} (hF : D.Full p)
    (hF' : D'.Full p) (hW : ∀ w : Ew dw, ∃ w', D.Z p *ᵥ cW (dq := dq) w = D'.Z p *ᵥ cW w')
    (hW' : ∀ w : Ew dw, ∃ w', D'.Z p *ᵥ cW (dq := dq) w = D.Z p *ᵥ cW w')
    (he : ∃ (w' : Ew dw) (a : ℝ), D.Z p *ᵥ ce = D'.Z p *ᵥ (cW w' + a • ce))
    (hQ : QRel D D' p) :
    ∃ (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw) (a : ℝ)
      (M : (Fin dq → ℝ) ≃ₗ[ℝ] (Fin dq → ℝ)), a ≠ 0 ∧
      ∀ c : IZ dw dq → ℝ, convL dw dq (D'.Lm p *ᵥ (D.Z p *ᵥ c)) =
        (N₁ (convL dw dq c).1 + N₂ (convL dw dq c).2, dilQ a M (convL dw dq c).2) := by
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
  set N₃ : (Fin dq → ℝ) →ₗ[ℝ] Ew dw :=
    LinearMap.fst ℝ _ _ ∘ₗ convL dw dq ∘ₗ T ∘ₗ cqL (dw := dw) with hN₃
  set ML : (Fin dq → ℝ) →ₗ[ℝ] (Fin dq → ℝ) :=
    LinearMap.snd ℝ ℝ (Fin dq → ℝ) ∘ₗ LinearMap.snd ℝ (Ew dw) (Tq dq) ∘ₗ convL dw dq ∘ₗ T ∘ₗ
      cqL (dw := dw) with hML
  have hTq0 : ∀ q, ∃ (w' : Ew dw) (q' : Fin dq → ℝ),
      T (CoordData.cq q) = cW w' + CoordData.cq q' ∧
        D.Z p *ᵥ CoordData.cq q = D'.Z p *ᵥ (cW w' + CoordData.cq q') := fun q => by
    obtain ⟨w', q', h⟩ := hQ q
    refine ⟨w', q', ?_, ?_⟩
    · rw [hTapp, D.Z_cq, h, D'.Lm_Z_mulVec hF']
    · rw [D.Z_cq, h]
  have hTq : ∀ q, T (CoordData.cq q) = cW (N₃ q) + CoordData.cq (ML q) := fun q => by
    obtain ⟨w', q', h, -⟩ := hTq0 q
    have h3 : N₃ q = w' := by
      change (convL dw dq (T (CoordData.cq q))).1 = w'
      rw [h, map_add, convL_cW, convL_cq]
      simp
    have h4 : ML q = q' := by
      change (convL dw dq (T (CoordData.cq q))).2.2 = q'
      rw [h, map_add, convL_cW, convL_cq]
      simp
    rw [h, h3, h4]
  have hMinj : Function.Injective ML := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    obtain ⟨w', q', h, hZ⟩ := hTq0 q
    have h4 : ML q = q' := by
      change (convL dw dq (T (CoordData.cq q))).2.2 = q'
      rw [h, map_add, convL_cW, convL_cq]
      simp
    rw [hq] at h4
    have hcq0 : (CoordData.cq (dw := dw) (0 : Fin dq → ℝ)) = 0 := map_zero (cqL (dw := dw))
    rw [← h4, hcq0, add_zero] at hZ
    obtain ⟨n', hn'⟩ := hW' w'
    rw [hn'] at hZ
    have h5 : (CoordData.cq q : IZ dw dq → ℝ) = cW n' := by
      rw [← D.Lm_Z_mulVec hF (CoordData.cq q), hZ, D.Lm_Z_mulVec hF]
    funext k
    have := congrFun h5 (Sum.inr (Sum.inr k))
    simpa [CoordData.cq, cW] using this
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hna
    obtain ⟨n', hn'⟩ := hW' n
    rw [hn'] at hna
    have : (ce : IZ dw dq → ℝ) = cW n' := by
      rw [← D.Lm_Z_mulVec hF ce, hna, D.Lm_Z_mulVec hF]
    have := congrFun this (Sum.inr (Sum.inl ()))
    simp [ce, cW] at this
  refine ⟨LinearEquiv.ofInjectiveEndo N₁L hinj,
    (LinearMap.fst ℝ ℝ (Fin dq → ℝ)).smulRight n + N₃ ∘ₗ LinearMap.snd ℝ ℝ (Fin dq → ℝ), a,
    LinearEquiv.ofInjectiveEndo ML hMinj, ha, fun c => ?_⟩
  rw [← hTapp]
  conv_lhs => rw [decomp c]
  rw [T.map_add, T.map_add, T.map_smul, hTW, hTe, hTq]
  simp only [map_add, map_smul, convL_cW, convL_ce, convL_cq, dilQ_apply,
    LinearEquiv.coe_ofInjectiveEndo, LinearMap.add_apply, LinearMap.smulRight_apply,
    LinearMap.fst_apply, LinearMap.comp_apply, LinearMap.snd_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.smul_fst, add_zero, smul_zero]
    abel
  · simp [mul_comm]
  · simp

end LinAlg

section Theta

/-- the change of coordinates `(w, (t, q)) ↦ (N₁ w + N₂ (t, q), (a t, M q))` -/
noncomputable def skewQ (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw) (a : ℝ)
    (M : (Fin dq → ℝ) ≃ₗ[ℝ] (Fin dq → ℝ)) (z : Ew dw × Tq dq) : Ew dw × Tq dq :=
  (N₁ z.1 + N₂ z.2, dilQ a M z.2)

lemma measurable_skewQ (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw) (a : ℝ)
    (M : (Fin dq → ℝ) ≃ₗ[ℝ] (Fin dq → ℝ)) : Measurable (skewQ N₁ N₂ a M) := by
  have h1 : Measurable (N₁ : Ew dw → Ew dw) :=
    (N₁ : Ew dw →ₗ[ℝ] Ew dw).continuous_of_finiteDimensional.measurable
  have h2 : Measurable (N₂ : Tq dq → Ew dw) := N₂.continuous_of_finiteDimensional.measurable
  exact ((h1.comp measurable_fst).add (h2.comp measurable_snd)).prodMk
    ((measurable_dilQ a M).comp measurable_snd)

/-- **The larger-coset leaves of two coordinate data with the same planes and possibly different
frames of `Q` agree up to a positive factor and a change of coordinates** (generalizes
`CaseMeas.ae_θk_rel`), for *any* two fiber disintegrations of the counting lift over the two
larger-coset indices (tex 2415: one version at each conditioning value).  Proof as there: the
larger cosets agree where the planes agree (`qc_eq_of_frameRelQ`), leaves of two disintegrations
are proportional, and on the leaf the coordinate maps differ by `skewQ`
(`exists_coordChangeQ`). -/
theorem ae_θk_relQ (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (D D' : I.CoordData dw dq) {β β' : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ))}
    {κ κ' : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
    (h : IsFiberDisintegration (I.G.lift η) D.qc β κ)
    (h' : IsFiberDisintegration (I.G.lift η) D'.qc β' κ')
    (hfr : ∀ᵐ p ∂(I.G.lift η), FrameRelQ D D' p) :
    ∀ᵐ p ∂(I.G.lift η), ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧ ∃ (N₁ : Ew dw ≃ₗ[ℝ] Ew dw)
      (N₂ : Tq dq →ₗ[ℝ] Ew dw) (a : ℝ) (M : (Fin dq → ℝ) ≃ₗ[ℝ] (Fin dq → ℝ)), a ≠ 0 ∧
        θk D' κ' p = r • (θk D κ p).map (skewQ N₁ N₂ a M) := by
  have := I7.standardBorel
  have := measurableEq_index I7
  have := I.isLocallyFiniteMeasure_lift I7 η
  set G := {p | D.qc p = D'.qc p} with hGdef
  have hG : MeasurableSet G := measurableSet_eq_fun D.measurable_qc D'.measurable_qc
  have hGc : I.G.lift η Gᶜ = 0 := by
    have hae : ∀ᵐ p ∂(I.G.lift η), p ∈ G := hfr.mono fun p hp => qc_eq_of_frameRelQ hp
    exact ae_iff.1 hae
  have h'' := disint_restrict h' hG hGc D.measurable_qc fun x hx => hx
  obtain ⟨gw, hgw0, hgwm, hgwlt⟩ := exists_pos_lintegral_lt_of_sigmaFinite (I.G.lift η)
    (one_ne_zero (α := ℝ≥0∞))
  have hsm := ae_eq_smul_pos h'' h (w := fun x => (gw x : ℝ≥0∞)) hgwm.coe_nnreal_ennreal
    (fun x => by simpa using (hgw0 x).ne') (fun _ => ENNReal.coe_ne_top)
    (hgwlt.trans ENNReal.one_lt_top).ne
  filter_upwards [hfr, hsm, ae_leaf_null h' hG.compl hGc] with p hp ⟨r, hr0, hrt, hr⟩ hn
  have hqc := qc_eq_of_frameRelQ hp
  have hM := Mm_eq_of_frameRelQ hp
  obtain ⟨⟨hF, hF', hW, hW', he, he'⟩, hQ, -⟩ := hp
  obtain ⟨N₁, N₂, a, M, ha, hch⟩ := exists_coordChangeQ D D' hF hF' hW hW' he hQ
  have hκ : κ' (D'.qc p) = r • κ (D.qc p) := by
    have e1 : (κ' (D'.qc p)).restrict G = κ' (D'.qc p) :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hn)
    rw [← e1, ← hqc]
    exact hr
  refine ⟨r, hr0, hrt, N₁, N₂, a, M, ha, ?_⟩
  have hFm : Measurable fun p' => D.F (p, p') := D.measurable_F.comp measurable_prodMk_left
  unfold θk
  have hae : (fun p' => D'.F (p, p')) =ᵐ[κ' (D'.qc p)]
      (skewQ N₁ N₂ a M) ∘ fun p' => D.F (p, p') := by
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
    Measure.map_smul _ ((measurable_skewQ N₁ N₂ a M).comp hFm).aemeasurable,
    ← Measure.map_map (measurable_skewQ N₁ N₂ a M) hFm]

end Theta

section Units

/-- **Two larger-coset leaves related by `skewQ` have centered measures in the same units up to
an automorphism of `Q`** (Lemma 7.11: "Dividing out free volume contributes only a scalar",
tex 2556; generalizes `CaseMeas.sameUnits_of_skew`), for a leaf with flat volume along `W` finite
on balls. -/
theorem sameUnitsQ_of_skew {θ : Measure (Ew dw × Tq dq)}
    (hinv : ∀ a : Ew dw, θ.map (fun z : Ew dw × Tq dq => (z.1 + a, z.2)) = θ)
    (hfin : ∀ k : ℕ, θ (Metric.closedBall (0 : Ew dw) k ×ˢ Metric.closedBall (0 : Tq dq) k) ≠ ∞)
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrt : r ≠ ∞) (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw)
    {c : ℝ} (hc : c ≠ 0) (M : (Fin dq → ℝ) ≃ₗ[ℝ] (Fin dq → ℝ)) :
    SameUnitsQ (normalize (quotMeas (volume : Measure (Ew dw)) θ))
      (normalize (quotMeas (volume : Measure (Ew dw)) (r • θ.map (skewQ N₁ N₂ c M)))) := by
  have hN₂ : Measurable (N₂ : Tq dq → Ew dw) := N₂.continuous_of_finiteDimensional.measurable
  have hq := quotMeas_map_skew (volume : Measure (Ew dw)) θ hinv hfin N₁ hN₂
    (measurable_dilQ c M)
  have hsm : quotMeas (volume : Measure (Ew dw)) (r • θ.map (skewQ N₁ N₂ c M)) =
      r • quotMeas (volume : Measure (Ew dw)) (θ.map (skewQ N₁ N₂ c M)) := by
    rw [quotMeas, withDensity_smul_measure, Measure.map_smul _ measurable_snd.aemeasurable,
      ← quotMeas]
  have hsk : (skewQ N₁ N₂ c M : Ew dw × Tq dq → Ew dw × Tq dq) =
      fun z => (N₁ z.1 + N₂ z.2, dilQ c M z.2) := rfl
  rw [hsm, hsk, hq]
  set q0 := quotMeas (volume : Measure (Ew dw)) θ with hq0
  set k : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det (N₁ : Ew dw →ₗ[ℝ] Ew dw))⁻¹| with hk
  have hdet : LinearMap.det (N₁ : Ew dw →ₗ[ℝ] Ew dw) ≠ 0 := (LinearEquiv.isUnit_det' N₁).ne_zero
  have hk0 : k ≠ 0 := by
    rw [hk, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.2 (inv_ne_zero hdet)
  have hkt : k ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨a, ha0, hat, ha⟩ := normalize_eq q0
  obtain ⟨a', ha0', hat', ha'⟩ := normalize_eq (r • (k • q0.map (dilQ c M)))
  refine ⟨c, hc, M, a' * r * k * a⁻¹, ?_, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha0' hr0) hk0) (ENNReal.inv_ne_zero.2 hat)
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hat' hrt) hkt)
      (ENNReal.inv_ne_top.2 ha0)
  · rw [ha', ha, Measure.map_smul _ (measurable_dilQ c M).aemeasurable, smul_smul, smul_smul,
      smul_smul]
    congr 1
    rw [mul_assoc (a' * r * k), ENNReal.inv_mul_cancel ha0 hat, mul_one, mul_assoc]

/-- **The centered measures of two coordinate data with the same planes (possibly different
frames of `Q`) are in the same units up to an automorphism of `Q`** at almost every center, when
almost every center is good for both. -/
theorem ae_sameUnitsQ_zetaU (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] (D D' : I.CoordData dw dq)
    (hfr : ∀ᵐ p ∂(I.G.lift η), FrameRelQ D D' p) (hg : ∀ᵐ p ∂(I.G.lift η), D.Good η p)
    (hg' : ∀ᵐ p ∂(I.G.lift η), D'.Good η p) :
    ∀ᵐ p ∂(I.G.lift η), SameUnitsQ (D.zetaU η p) (D'.zetaU η p) := by
  filter_upwards [ae_θk_relQ I7 η D D' (D.dis_spec η I7) (D'.dis_spec η I7) hfr, hg,
    D.ae_zetaU_eq η hg, D'.ae_zetaU_eq η hg'] with p ⟨r, hr0, hrt, N₁, N₂, a, M, ha, hθ⟩ hgp
    hz hz'
  rw [hz, hz', θc_eq_θk, θc_eq_θk, hθ]
  have hinv : ∀ b : Ew dw, (D.θc η p).map (fun z : Ew dw × Tq dq => (z.1 + b, z.2)) =
      D.θc η p := fun b => by
    have e : (fun z : Ew dw × Tq dq => (z.1 + b, z.2)) = (· + (b, 0)) :=
      funext fun z => Prod.ext rfl (add_zero _).symm
    rw [e]; exact D.flat_all η hgp b
  have hfin : ∀ k : ℕ, D.θc η p (Metric.closedBall (0 : Ew dw) k ×ˢ
      Metric.closedBall (0 : Tq dq) k) ≠ ∞ := fun k => by
    rw [closedBall_prod_same, Prod.mk_zero_zero]; exact (hgp.2.1 k).ne
  exact sameUnitsQ_of_skew hinv hfin hr0 hrt N₁ N₂ ha M

/-- **The discrete case does not depend on the coordinate data, including the frame of `Q`**:
for two coordinate data with the same planes at almost every center (`FrameRelQ`), good at almost
every center (generalizes `CaseMeas.caseAt_disc_iff`, which needs equal frames of `Q`). -/
theorem caseAt_disc_iffQ (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] (D D' : I.CoordData dw dq)
    (hfr : ∀ᵐ p ∂(I.G.lift η), FrameRelQ D D' p) (hg : ∀ᵐ p ∂(I.G.lift η), D.Good η p)
    (hg' : ∀ᵐ p ∂(I.G.lift η), D'.Good η p) :
    I.CaseAt (I.DiscC (D.zetaU η)) η ↔ I.CaseAt (I.DiscC (D'.zetaU η)) η := by
  have hs := ae_sameUnitsQ_zetaU I7 η D D' hfr hg hg'
  constructor
  · intro h
    filter_upwards [h, hs] with p hp hsp hc
    exact hsp.disc (hp hc)
  · intro h
    filter_upwards [h, hs] with p hp hsp hc
    exact hsp.symm.disc (hp hc)

/-- **The mixed case does not depend on the coordinate data, including the frame of `Q`** (as
`caseAt_disc_iffQ`). -/
theorem caseAt_mix_iffQ (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] (D D' : I.CoordData dw dq)
    (hfr : ∀ᵐ p ∂(I.G.lift η), FrameRelQ D D' p) (hg : ∀ᵐ p ∂(I.G.lift η), D.Good η p)
    (hg' : ∀ᵐ p ∂(I.G.lift η), D'.Good η p) :
    I.CaseAt (I.MixC (D.zetaU η)) η ↔ I.CaseAt (I.MixC (D'.zetaU η)) η := by
  have hs := ae_sameUnitsQ_zetaU I7 η D D' hfr hg hg'
  constructor
  · intro h
    filter_upwards [h, hs] with p hp hsp hc
    exact hsp.mix (hp hc)
  · intro h
    filter_upwards [h, hs] with p hp hsp hc
    exact hsp.symm.mix (hp hc)

end Units

section Stages

variable (I) in
/-- **A frame of a complement of `S(η)` in `K`** (D; Definition 7.4, tex 2298: "`Q = K ⊖ S`";
any complement and any frame of it): the columns lie in `K`, and no nonzero combination lies in
`S(η)` (with `r - s` columns and `dim S = s`, the range is a complement, `exists_decomp_K`). -/
def QFrame (η : Measure (unitAreaLocus A)) {d : ℕ} (ι : Matrix (Fin I.G.V.dV) (Fin d) ℝ) :
    Prop :=
  (∀ q, ι *ᵥ q ∈ I.G.V.K) ∧ ∀ q, ι *ᵥ q ∈ I.relStab η → q = 0

/-- the chosen frame `ιQr` is a `QFrame` -/
lemma qFrame_ιQr {η : Measure (unitAreaLocus A)} {s : ℕ}
    (hs : Module.finrank ℝ (I.relStab η) = s) : QFrame I η (I.ιQr η s) := by
  obtain ⟨hinj, hK, hS⟩ := I.ιQr_spec η hs
  refine ⟨hK, fun q hq => ?_⟩
  have h1 : I.ιQr η s *ᵥ q ∈ LinearMap.range (I.ιQr η s).mulVecLin ⊓ I.relStab η :=
    ⟨⟨q, rfl⟩, hq⟩
  rw [hS] at h1
  exact hinj (by
    change I.ιQr η s *ᵥ q = I.ιQr η s *ᵥ 0
    rw [Matrix.mulVec_zero]
    exact h1)

/-- **`K = S(η) ⊕ ι(ℝ^{r-s})` for a `QFrame` `ι`** (dimension count: `dim K = r`,
`dim S = s`, `ι` injective, `S ∩ ι(ℝ^{r-s}) = 0`). -/
lemma exists_decomp_K {η : Measure (unitAreaLocus A)} {s : ℕ}
    (hs : Module.finrank ℝ (I.relStab η) = s)
    {ι : Matrix (Fin I.G.V.dV) (Fin (I.G.V.r - s)) ℝ} (hι : QFrame I η ι)
    {x : Fin I.G.V.dV → ℝ} (hx : x ∈ I.G.V.K) :
    ∃ u ∈ I.relStab η, ∃ q, x = u + ι *ᵥ q := by
  set R := LinearMap.range ι.mulVecLin with hRdef
  have hinj : Function.Injective ι.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    refine hι.2 q ?_
    have : ι *ᵥ q = 0 := hq
    rw [this]
    exact Submodule.zero_mem _
  have hR : Module.finrank ℝ R = I.G.V.r - s := by
    rw [hRdef, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hSR : I.relStab η ⊓ R = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv, ⟨q, rfl⟩⟩
    have hq := hι.2 q hv
    rw [Submodule.mem_bot, hq, map_zero]
  have hle : I.relStab η ⊔ R ≤ I.G.V.K :=
    sup_le (I.relStab_le_K η) (by rintro _ ⟨q, rfl⟩; exact hι.1 q)
  have hsr : s ≤ I.G.V.r := by
    rw [← hs, ← I.finrank_K]
    exact Submodule.finrank_mono (I.relStab_le_K η)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (I.relStab η) R
  rw [hSR, finrank_bot, hs, hR] at hdim
  have heq : I.relStab η ⊔ R = I.G.V.K :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [I.finrank_K]; omega)
  rw [← heq] at hx
  obtain ⟨u, hu, v, ⟨q, rfl⟩, huv⟩ := Submodule.mem_sup.1 hx
  exact ⟨u, hu, q, huv.symm⟩

/-- **A vector of `W` is read in the `W` frame of data with the frame properties** (the
coefficients of `RelPlanes.exists_coeffs_of_dim`; the scalar coefficient vanishes since
`e ∉ W`). -/
lemma exists_cW_of_props (D' : I.CoordData dw dq) {p : I.G.Mt}
    {W : Submodule ℝ (Fin I.G.V.dV → ℝ)} {Wpf : Matrix (Fin I.G.V.dV) (Fin (dw + 2)) ℝ}
    (hWp : 0 < gramDet Wpf) (hy : (I.G.dev p).2 ∈ W) (hn : W ≤ LinearMap.range Wpf.mulVecLin)
    (hD' : Props D' p W (LinearMap.range Wpf.mulVecLin)) {u : Fin I.G.V.dV → ℝ} (hu : u ∈ W) :
    ∃ w' : Ew dw, u = D'.Z p *ᵥ cW (dq := dq) w' := by
  obtain ⟨hA1', hA2', hA3', he1', he2'⟩ := hD'
  obtain ⟨a, v, t, hx⟩ := RelPlanes.exists_coeffs_of_dim hWp (I.dev_snd_ne_zero p) hy hA1' hA2'
    hA3' he2' hn he1' u (hn hu)
  have ht : t = 0 := by
    by_contra ht
    apply he2'
    have : D'.e p = t⁻¹ • (u - a • (I.G.dev p).2 - D'.A p *ᵥ v) := by
      have e : a • (I.G.dev p).2 + D'.A p *ᵥ v + t • D'.e p - a • (I.G.dev p).2 -
          D'.A p *ᵥ v = t • D'.e p := by abel
      rw [hx, e, smul_smul, inv_mul_cancel₀ ht, one_smul]
    rw [this]
    exact W.smul_mem _ (W.sub_mem (W.sub_mem hu (W.smul_mem _ hy)) (hA1' _))
  refine ⟨Sum.elim (fun _ => a) v, ?_⟩
  rw [D'.Z_cW, hx, ht, zero_smul, add_zero]
  rfl

/-- the coordinate data with another frame of `Q` -/
def withQ (D : I.CoordData dw dq) (ι : Matrix (Fin I.G.V.dV) (Fin dq) ℝ) : I.CoordData dw dq :=
  { D with ιQ := ι }

/-- the frame of `Q` does not enter vectors with zero `Q` coordinates -/
lemma Z_mulVec_withQ (D : I.CoordData dw dq) (ι : Matrix (Fin I.G.V.dV) (Fin dq) ℝ)
    (p : I.G.Mt) {c : IZ dw dq → ℝ} (hc : ∀ k, c (Sum.inr (Sum.inr k)) = 0) :
    (withQ D ι).Z p *ᵥ c = D.Z p *ᵥ c := by
  rw [CoordData.Z_mulVec, CoordData.Z_mulVec]
  have h0 : (fun k => c (Sum.inr (Sum.inr k))) = 0 := funext hc
  rw [h0, Matrix.mulVec_zero, Matrix.mulVec_zero]
  rfl

lemma coordProps_withQ {D : I.CoordData dw dq} (ι : Matrix (Fin I.G.V.dV) (Fin dq) ℝ)
    {η : Measure (unitAreaLocus A)} {Wf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 1)) ℝ}
    {Wpf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 2)) ℝ}
    {esec : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ} (h : I.CoordProps D η Wf Wpf esec) :
    I.CoordProps (withQ D ι) η Wf Wpf esec := by
  filter_upwards [h] with p ⟨h1, h2⟩
  refine ⟨h1, fun hc => ?_⟩
  obtain ⟨c, hc0, hce⟩ := h2 hc
  exact ⟨c, hc0, hce.trans (Z_mulVec_withQ D ι p hc0).symm⟩

variable (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-- **Frame-free coordinate data of the positive stage `ℓ`** (D; tex 2401–2405, 2457–2482,
(7.3)): as `PosData`, except that the frame of `Q` is any frame of any complement of `S(η)` in
`K` (`QFrame`) instead of the per-label choice `ιQr η s`.  The paper fixes `Q = K ⊖ S` and some
frame of it; the case does not depend on these choices (`caseAt_posQ_iff`). -/
def PosDataQ (s ℓ : ℕ) (η : Measure (unitAreaLocus A)) (D : I.CoordData (s + ℓ) (I.G.V.r - s)) :
    Prop :=
  QFrame I η D.ιQ ∧ I.CoordProps D η (I.WposF FI Fl η s ℓ)
    (fun p => (I.WposF FI Fl η s (ℓ + 1) p : Matrix (Fin I.G.V.dV) (Fin (s + ℓ + 2)) ℝ))
    (I.gEpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η)

/-- every `PosData` is a `PosDataQ` -/
lemma posDataQ_of_posData {s ℓ : ℕ} {η : Measure (unitAreaLocus A)}
    (hs : Module.finrank ℝ (I.relStab η) = s) {D : I.CoordData (s + ℓ) (I.G.V.r - s)}
    (hD : I.PosData FI Kc Γm Γp Fl s ℓ η D) : PosDataQ FI Fl Kc Γm Γp s ℓ η D :=
  ⟨hD.1 ▸ qFrame_ιQr hs, hD.2⟩

open CD2 in
/-- **(7.3) is direct at almost every center for frame-free positive data** (as
`StratumInputs.ae_full_pos`; only `ι_Q(Q) ∩ S = 0` and `ι_Q(Q) ⊂ K` are used). -/
theorem ae_full_posQ {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) {η : Measure (unitAreaLocus A)}
    (hs : Module.finrank ℝ (I.relStab η) = s) {D : I.CoordData (s + ℓ) (I.G.V.r - s)}
    (hD : PosDataQ FI Fl Kc Γm Γp s ℓ η D)
    (hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p)) :
    ∀ᵐ p ∂(I.G.lift η), D.Full p := by
  obtain ⟨⟨hK, hS⟩, hprops⟩ := hD
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  filter_upwards [hprops, hbase] with p hp hpb
  obtain ⟨⟨hA1, hA2, hA3, he1, he2⟩, -⟩ := hp
  refine D.full_of_frame (LinearMap.range (I.WposF FI Fl η s ℓ p).mulVecLin)
    (LinearMap.range (I.WposF FI Fl η s (ℓ + 1) p).mulVecLin) (I.dev_snd_ne_zero p) ?_ hA1 hA2
    hA3 he2 ?_ he1 ?_
  · rw [I.range_WposF FI Fl hs, relPl, range_snocCol]
    exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · rw [I.range_WposF FI Fl hs, I.range_WposF FI Fl hs]
    exact sup_le_sup_left (I.range_relPl_le FI Fl hpb.2.1 hℓ) _
  · intro q hq
    rw [I.range_WposF FI Fl hs] at hq
    obtain ⟨u, hu, v, ⟨c, rfl⟩, huv⟩ := Submodule.mem_sup.1 hq
    have hvK : I.relPl FI Fl (ℓ + 1) p *ᵥ c ∈ I.G.V.K := by
      have e : I.relPl FI Fl (ℓ + 1) p *ᵥ c = D.ιQ *ᵥ q - u := by
        rw [← huv]; simp
      rw [e]
      exact I.G.V.K.sub_mem (hK q) (I.relStab_le_K η hu)
    have hc := I.relPl_absP_injective FI Fl (ℓ + 1) (by omega) hpb.1 c hvK
    have hqu : D.ιQ *ᵥ q = u := by
      rw [← huv]
      change u + I.relPl FI Fl (ℓ + 1) p *ᵥ c = u
      rw [hc, Matrix.mulVec_zero, add_zero]
    exact hS q (hqu ▸ hu)

open CD2 in
/-- **Two frame-free coordinate data of a positive stage have the same planes** at almost every
center (`FrameRelQ`): the `W` frames and scalar directions as in `CaseMeas.ae_frameRel_pos`; the
frames of `Q`: `ι_Q q ∈ K = S ⊕ ι_Q'(Q)` (`exists_decomp_K`) and `S ⊂ W_ℓ` is read in the `W`
frame of the other data (`exists_cW_of_props`). -/
theorem ae_frameRelQ_pos {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) {η : Measure (unitAreaLocus A)}
    (hs : Module.finrank ℝ (I.relStab η) = s) {D D' : I.CoordData (s + ℓ) (I.G.V.r - s)}
    (hD : PosDataQ FI Fl Kc Γm Γp s ℓ η D) (hD' : PosDataQ FI Fl Kc Γm Γp s ℓ η D')
    (hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p)) :
    ∀ᵐ p ∂(I.G.lift η), FrameRelQ D D' p := by
  filter_upwards [hD.2, hD'.2, hbase, ae_full_posQ FI Fl Kc Γm Γp hℓ hs hD hbase,
    ae_full_posQ FI Fl Kc Γm Γp hℓ hs hD' hbase] with p hp hp' hb hF hF'
  have hWp := I.gramDet_WposF_pos FI Fl hs (ℓ := ℓ + 1) (by omega) hb.1
  have hy : (I.G.dev p).2 ∈ LinearMap.range (I.WposF FI Fl η s ℓ p).mulVecLin := by
    rw [I.range_WposF FI Fl hs ℓ p, StratumInputs.relPl, CD2.range_snocCol]
    exact Submodule.mem_sup_right (Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self _))
  have hn : LinearMap.range (I.WposF FI Fl η s ℓ p).mulVecLin ≤
      LinearMap.range (I.WposF FI Fl η s (ℓ + 1) p).mulVecLin := by
    rw [I.range_WposF FI Fl hs ℓ p, I.range_WposF FI Fl hs (ℓ + 1) p]
    exact sup_le_sup_left (I.range_relPl_le FI Fl hb.2.1 hℓ) _
  have hSW : I.relStab η ≤ LinearMap.range (I.WposF FI Fl η s ℓ p).mulVecLin := by
    rw [I.range_WposF FI Fl hs ℓ p]
    exact le_sup_left
  have hq : ∀ {E E' : I.CoordData (s + ℓ) (I.G.V.r - s)}, PosDataQ FI Fl Kc Γm Γp s ℓ η E →
      PosDataQ FI Fl Kc Γm Γp s ℓ η E' →
      Props E' p (LinearMap.range (I.WposF FI Fl η s ℓ p).mulVecLin)
        (LinearMap.range (I.WposF FI Fl η s (ℓ + 1) p).mulVecLin) → QRel E E' p := by
    intro E E' hE hE' hP q
    obtain ⟨u, hu, q', hx⟩ := exists_decomp_K hs hE'.1 (hE.1.1 q)
    obtain ⟨w', hw'⟩ := exists_cW_of_props E' (Wpf := I.WposF FI Fl η s (ℓ + 1) p) hWp hy hn hP
      (hSW hu)
    exact ⟨w', q', by rw [hx, hw', Matrix.mulVec_add, E'.Z_cq]⟩
  exact ⟨frameRel_of_props D D' (Wpf := I.WposF FI Fl η s (ℓ + 1) p) hWp hy hn hp.1 hp'.1 hF hF',
    hq hD hD' hp'.1, hq hD' hD hp.1⟩

/-- **Good centers a.e. for frame-free positive data** under the section hypothesis (as
`StratumInputs.ae_good_pos`): directness (`ae_full_posQ`), the `W` directions in the stage subspace
(`StratumInputs.ae_linkW_pos`, applied to the same data with the frame `ιQr`: the `W` directions do
not involve the frame of `Q`), then `ae_good_of_secAt`.  Hypotheses: `I7`, `hR` (G); `hgap`
(Theorem 3.1); `hRd` (reading predicate a.s.); `hcompl` (Lemma 7.2 a.s.); `hs`, `hℓ`, `hD` (D);
`hsec` (the section hypothesis of the stage). -/
theorem ae_good_posQ (I7 : Sec7Inputs I.G)
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) {s ℓ : ℕ}
    (hs : Module.finrank ℝ (I.relStab η) = s) (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {D : I.CoordData (s + ℓ) (I.G.V.r - s)} (hD : PosDataQ FI Fl Kc Γm Γp s ℓ η D)
    (hsec : I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η) :
    ∀ᵐ p ∂(I.G.lift η), D.Good η p := by
  have hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p) :=
    I.ae_lift_of_ae η (hRd.mono fun x hx p hp => hp ▸ hx.1)
  have hD₀ : I.PosData FI Kc Γm Γp Fl s ℓ η (withQ D (I.ιQr η s)) :=
    ⟨rfl, coordProps_withQ _ hD.2⟩
  refine D.ae_good_of_secAt η I7 _ hsec (lift_incomplete_null (I := I) η hcompl) ?_
  filter_upwards [ae_full_posQ FI Fl Kc Γm Γp hℓ hs hD hbase,
    I.ae_linkW_pos I7 FI Fl Kc Γm Γp hR hgap η hRd hs hℓ hD₀] with p h1 h2 hc
  refine ⟨h1, fun w => ?_⟩
  obtain ⟨v, hv, hvz⟩ := h2 hc w
  exact ⟨v, hv, hvz.trans (Z_mulVec_withQ D _ p fun _ => rfl)⟩

end Stages

section Paper

variable (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-- **The case of a positive stage does not depend on the frame of `Q`** (tex 2570: `J_x` is
"independent of the recentering in common units"; tex 2415, 2298: the paper fixes `Q = K ⊖ S` and a
frame of it, and uses tacitly that the trichotomy does not depend on that choice).  For a label `η`
(finite, reading predicate and Lemma 7.2 a.s., `dim S(η) = s`) under the section hypothesis of the
stage `ℓ`, any two frame-free coordinate data (`PosDataQ`, frames of `Q` arbitrary frames of
arbitrary complements of `S(η)` in `K`), each read through its own chosen disintegration, have the
same discrete and the same mixed case.  Hypotheses: `I7`, `hR` (G); `hgap` (Theorem 3.1); `hRd`,
`hcompl` (as in `ae_good_pos`); `hs`, `hℓ`, `hD₁`, `hD₂` (D); `hsec` (the section hypothesis). -/
theorem caseAt_posQ_iff (I7 : Sec7Inputs I.G)
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) {s ℓ : ℕ}
    (hs : Module.finrank ℝ (I.relStab η) = s) (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {D₁ D₂ : I.CoordData (s + ℓ) (I.G.V.r - s)} (hD₁ : PosDataQ FI Fl Kc Γm Γp s ℓ η D₁)
    (hD₂ : PosDataQ FI Fl Kc Γm Γp s ℓ η D₂)
    (hsec : I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η) :
    (I.CaseAt (I.DiscC (D₁.zetaU η)) η ↔ I.CaseAt (I.DiscC (D₂.zetaU η)) η) ∧
      (I.CaseAt (I.MixC (D₁.zetaU η)) η ↔ I.CaseAt (I.MixC (D₂.zetaU η)) η) := by
  have hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p) :=
    I.ae_lift_of_ae η (hRd.mono fun x hx p hp => hp ▸ hx.1)
  have hfr := ae_frameRelQ_pos FI Fl Kc Γm Γp hℓ hs hD₁ hD₂ hbase
  have hg := ae_good_posQ FI Fl Kc Γm Γp I7 hR hgap η hRd hcompl hs hℓ hD₁ hsec
  have hg' := ae_good_posQ FI Fl Kc Γm Γp I7 hR hgap η hRd hcompl hs hℓ hD₂ hsec
  exact ⟨caseAt_disc_iffQ I7 η _ _ hfr hg hg', caseAt_mix_iffQ I7 η _ _ hfr hg hg'⟩

/-- **The choice-free case of a positive stage is the case of any one frame-free data**: for a
label as in `caseAt_posQ_iff`, the discrete (resp. mixed) case holds for *every* coordinate data
of the paper (`PosData`) iff it holds for one `PosDataQ` data `D₁` (the paper's data exist,
`posData_exists`, and are `PosDataQ`).  This is the third clause of `CaseParam`'s `hfam` with the
frame of `Q` of the family left free.  Hypotheses as in `caseAt_posQ_iff`, and `hFl` (D). -/
theorem caseAll_pos_iff (I7 : Sec7Inputs I.G) (hFl : ∀ k hk, Measurable (Fl k hk))
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) {s ℓ : ℕ}
    (hs : Module.finrank ℝ (I.relStab η) = s) (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {D₁ : I.CoordData (s + ℓ) (I.G.V.r - s)} (hD₁ : PosDataQ FI Fl Kc Γm Γp s ℓ η D₁)
    (hsec : I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η) :
    ((∀ D, I.PosData FI Kc Γm Γp Fl s ℓ η D → I.CaseAt (I.DiscC (D.zetaU η)) η) ↔
        I.CaseAt (I.DiscC (D₁.zetaU η)) η) ∧
      ((∀ D, I.PosData FI Kc Γm Γp Fl s ℓ η D → I.CaseAt (I.MixC (D.zetaU η)) η) ↔
        I.CaseAt (I.MixC (D₁.zetaU η)) η) := by
  obtain ⟨D₀, hD₀⟩ := I.posData_exists I7 Fl hFl hR hgap η hRd hs hℓ
  have hc := fun {D} (hD : I.PosData FI Kc Γm Γp Fl s ℓ η D) =>
    caseAt_posQ_iff FI Fl Kc Γm Γp I7 hR hgap η hRd hcompl hs hℓ hD₁
      (posDataQ_of_posData FI Fl Kc Γm Γp hs hD) hsec
  exact ⟨⟨fun h => (hc hD₀).1.2 (h D₀ hD₀), fun h D hD => (hc hD).1.1 h⟩,
    ⟨fun h => (hc hD₀).2.2 (h D₀ hD₀), fun h D hD => (hc hD).2.1 h⟩⟩

/-- **The choice-free case of a negative stage is the case of any one data** (`Q = 0`, so the
frames of `Q` agree; `CaseMeas.caseAt_disc_iff` with `ae_frameRel_neg`, `ae_good_neg`). -/
theorem caseAll_neg_iff (I7 : Sec7Inputs I.G) (hFl : ∀ k hk, Measurable (Fl k hk))
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2)
    {D₁ : I.CoordData (I.dwn k) 0} (hD₁ : I.NegData FI Kc Γm Γp Fl k η D₁)
    (hsec : I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η) :
    (∀ D, I.NegData FI Kc Γm Γp Fl k η D → I.CaseAt (I.DiscC (D.zetaU η)) η) ↔
      I.CaseAt (I.DiscC (D₁.zetaU η)) η := by
  have hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p) :=
    I.ae_lift_of_ae η (hRd.mono fun x hx p hp => hp ▸ hx.1)
  obtain ⟨D₀, hD₀⟩ := I.negData_exists I7 Fl hFl hR hgap η hRd hk1 hkn
  have hc := fun {D} (hD : I.NegData FI Kc Γm Γp Fl k η D) =>
    caseAt_disc_iff I7 η D₁ D (by ext i j; exact j.elim0)
      (ae_frameRel_neg FI Fl Kc Γm Γp hk1 hkn hD₁ hD hbase)
      (I.ae_good_neg I7 FI Fl Kc Γm Γp hR hgap η hRd hcompl hk1 hkn hD₁ hsec)
      (I.ae_good_neg I7 FI Fl Kc Γm Γp hR hgap η hRd hcompl hk1 hkn hD hsec)
  exact ⟨fun h => (hc hD₀).2 (h D₀ hD₀), fun h D hD => (hc hD).1 h⟩

end Paper

section Reduction

variable [PolishSpace (unitAreaLocus A)] [MeasurableSpace.CountablyGenerated I.G.Cmp]
  (I7 : Sec7Inputs I.G) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (hFl : ∀ k hk, Measurable (Fl k hk))
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
  (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
  (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
  (hbind : ν = ν.bind lab) (hprob : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z))
  (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
  (hcomplν : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
  {Λ : Type*} [MeasurableSpace Λ] [StandardBorelSpace Λ] {q : Λ → unitAreaLocus A}
  (hq : Measurable q) {Λ₀ : Set Λ} (hΛ₀ : MeasurableSet Λ₀)

include I7 hFl hR hgap hlab hbind hprob hRν hcomplν hq hΛ₀

/-- **`hCF` of `hcase_disc_pos_of_choiceFree` from a Borel family of frame-free coordinate data.**
As `CaseParam.hCF_disc_pos_of_family`, with `hfam` in frame-free form: for `ν`-a.e. `z` whose label
has `dim S = s` and satisfies the section hypothesis there is a parameter of `Λ₀` over `z`, and the
data at every such parameter are `PosDataQ` for the label (any frame of any complement of `S` in
`K` as frame of `Q`).  Good centers a.e. (`ae_good_posQ`) and the agreement with the case of every
`PosData` (`caseAll_pos_iff`) are proved here; the section set is null measurable by
`SecCaseMeas.nullMeasurableSet_secAt_gWpos`.  Hypotheses: `I7`, `hR` (G); `hFl` (D); `hgap`; `ν`,
`lab`, `hbind`, `hprob` (D: labels); `hRν`, `hcomplν` (as in `hcase_disc_pos_of_choiceFree`); `hLs`
(proved: `nullMeasurableSet_finrank_eq_lab`); `Λ`, `q`, `Λ₀`, `P` (D); **`hfam`** (the remaining
step: construct such a family). -/
theorem hCF_disc_pos_of_familyQ {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2)
    (P : CaseParam.PCoord I Λ (s + ℓ) (I.G.V.r - s))
    (hLs : NullMeasurableSet {η | Module.finrank ℝ (I.relStab η) = s} (ν.map lab))
    (hfam : ∀ᵐ z ∂ν, Module.finrank ℝ (I.relStab (lab z)) = s →
      I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (lab z)) (lab z) →
      (∃ l ∈ Λ₀, q l = z) ∧ ∀ l ∈ Λ₀, q l = z → PosDataQ FI Fl Kc Γm Γp s ℓ (lab z) (P.D l)) :
    NullMeasurableSet {η | Module.finrank ℝ (I.relStab η) = s ∧
      (I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η →
        ∀ D, I.PosData FI Kc Γm Γp Fl s ℓ η D → I.CaseAt (I.DiscC (D.zetaU η)) η)}
      (ν.map lab) := by
  obtain ⟨Gd, -, hGd0, hGdη⟩ := exists_goodLabels hlab hbind hprob (hRν.and hcomplν)
  have hSec := SecCaseMeas.nullMeasurableSet_secAt_gWpos I FI Kc Γm Γp I7 Fl hFl hR hgap ν lab
    hlab hbind hprob hRν hℓ.le
  refine CaseParam.hCF_disc_pos_of_family I7 FI Fl Kc Γm Γp hlab hprob hq hΛ₀ P hLs hSec ?_
  filter_upwards [hfam, hGd0] with z hz hzG hs hsec
  obtain ⟨hfin, hRc⟩ := hGdη _ hzG
  obtain ⟨hex, hall⟩ := hz hs hsec
  refine ⟨hex, fun l hl hlz => ?_⟩
  have hD := hall l hl hlz
  exact ⟨ae_good_posQ FI Fl Kc Γm Γp I7 hR hgap (lab z) (hRc.mono fun _ h => h.1)
      (hRc.mono fun _ h => h.2) hs hℓ hD hsec,
    (caseAll_pos_iff FI Fl Kc Γm Γp I7 hFl hR hgap (lab z) (hRc.mono fun _ h => h.1)
      (hRc.mono fun _ h => h.2) hs hℓ hD hsec).1.symm⟩

/-- **`hCF` of `hcase_mix_pos_of_choiceFree` from a Borel family of frame-free coordinate data**
(as `hCF_disc_pos_of_familyQ`, mixed case). -/
theorem hCF_mix_pos_of_familyQ {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2)
    (P : CaseParam.PCoord I Λ (s + ℓ) (I.G.V.r - s))
    (hLs : NullMeasurableSet {η | Module.finrank ℝ (I.relStab η) = s} (ν.map lab))
    (hfam : ∀ᵐ z ∂ν, Module.finrank ℝ (I.relStab (lab z)) = s →
      I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (lab z)) (lab z) →
      (∃ l ∈ Λ₀, q l = z) ∧ ∀ l ∈ Λ₀, q l = z → PosDataQ FI Fl Kc Γm Γp s ℓ (lab z) (P.D l)) :
    NullMeasurableSet {η | Module.finrank ℝ (I.relStab η) = s ∧
      (I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η →
        ∀ D, I.PosData FI Kc Γm Γp Fl s ℓ η D → I.CaseAt (I.MixC (D.zetaU η)) η)}
      (ν.map lab) := by
  obtain ⟨Gd, -, hGd0, hGdη⟩ := exists_goodLabels hlab hbind hprob (hRν.and hcomplν)
  have hSec := SecCaseMeas.nullMeasurableSet_secAt_gWpos I FI Kc Γm Γp I7 Fl hFl hR hgap ν lab
    hlab hbind hprob hRν hℓ.le
  refine CaseParam.hCF_mix_pos_of_family I7 FI Fl Kc Γm Γp hlab hprob hq hΛ₀ P hLs hSec ?_
  filter_upwards [hfam, hGd0] with z hz hzG hs hsec
  obtain ⟨hfin, hRc⟩ := hGdη _ hzG
  obtain ⟨hex, hall⟩ := hz hs hsec
  refine ⟨hex, fun l hl hlz => ?_⟩
  have hD := hall l hl hlz
  exact ⟨ae_good_posQ FI Fl Kc Γm Γp I7 hR hgap (lab z) (hRc.mono fun _ h => h.1)
      (hRc.mono fun _ h => h.2) hs hℓ hD hsec,
    (caseAll_pos_iff FI Fl Kc Γm Γp I7 hFl hR hgap (lab z) (hRc.mono fun _ h => h.1)
      (hRc.mono fun _ h => h.2) hs hℓ hD hsec).2.symm⟩

/-- **`hCF` of `hcase_neg_of_choiceFree` from a Borel family of coordinate data** (negative stage
`k`; `hfam` asks only that the data at the parameters over the label be `NegData`). -/
theorem hCF_neg_of_familyQ {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2)
    (P : CaseParam.PCoord I Λ (I.dwn k) 0)
    (hfam : ∀ᵐ z ∂ν, I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k (lab z)) (lab z) →
      (∃ l ∈ Λ₀, q l = z) ∧ ∀ l ∈ Λ₀, q l = z → I.NegData FI Kc Γm Γp Fl k (lab z) (P.D l)) :
    NullMeasurableSet {η | I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η →
      ∀ D, I.NegData FI Kc Γm Γp Fl k η D → I.CaseAt (I.DiscC (D.zetaU η)) η} (ν.map lab) := by
  obtain ⟨Gd, -, hGd0, hGdη⟩ := exists_goodLabels hlab hbind hprob (hRν.and hcomplν)
  have hSec := SecCaseMeas.nullMeasurableSet_secAt_gWneg I FI Kc Γm Γp I7 Fl hFl hR hgap ν lab
    hlab hbind hprob hRν hkn
  refine CaseParam.hCF_neg_of_family I7 FI Fl Kc Γm Γp hlab hprob hq hΛ₀ P hSec ?_
  filter_upwards [hfam, hGd0] with z hz hzG hsec
  obtain ⟨hfin, hRc⟩ := hGdη _ hzG
  obtain ⟨hex, hall⟩ := hz hsec
  refine ⟨hex, fun l hl hlz => ?_⟩
  have hD := hall l hl hlz
  exact ⟨I.ae_good_neg I7 FI Fl Kc Γm Γp hR hgap (lab z) (hRc.mono fun _ h => h.1)
      (hRc.mono fun _ h => h.2) hk1 hkn hD hsec,
    (caseAll_neg_iff FI Fl Kc Γm Γp I7 hFl hR hgap (lab z) (hRc.mono fun _ h => h.1)
      (hRc.mono fun _ h => h.2) hk1 hkn hD hsec).symm⟩

end Reduction

end CaseQFree
end Thm18
end RationalBilliards
