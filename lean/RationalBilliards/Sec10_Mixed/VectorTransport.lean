/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.EarlierLabels
import RationalBilliards.Sec10_Mixed.MeasurableLine

/-!
# The mixed vector is carried by the flow

Paper, tex 4111–4155, 4408–4416: "The projection of the line to `Q` is `U`-invariant, so we may
choose a unit vector `z₀` there"; "The first two scalings cancel, and the last vector maps to the
terminal mixed vector modulo `T Ê_ℓ`"; "At earlier integer times the same identity follows by the
linear push-forward on each coset" (tex 2609–2610).

`Sat10MixFlow` carries the *case* from a label `η` to `(a_t)_* η`.  Here the **vector** is carried.

* `lineal_of_skew`: the line of the centred measure after a change of the coordinates (7.3) with
  explicit scalar unit `c` and frame change `M` of `Q`: `ℝ(1, q)` becomes `ℝ(1, c⁻¹ M q)`;
* `ae_mixVec_same`: **for two coordinate data of one label, the vectors `e + ι_Q q` of the two lines
  agree up to a nonzero scalar, modulo `W`**;
* `ae_line_flowD`: the line for the data carried by `a_t` has the same vector `q`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix

namespace RationalBilliards
namespace Sat12Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Centered Units2 CaseQFree CaseMeas
  CoordData Sat10Mix GeomCoords MixedCoset

/-! ## 1. The line after an explicit change of coordinates -/

section Units

variable {dw dq : ℕ}

/-- **The line of the centred measure after `(w, (t, q)) ↦ (N₁ w + N₂ (t, q), (c t, M q))`** (Lemma
7.11: "Dividing out free volume contributes only a scalar", tex 2556): `sameUnitsQ_of_skew` with the
unit and the frame change named -/
theorem lineal_of_skew {θ : Measure (Ew dw × Tq dq)}
    (hinv : ∀ a : Ew dw, θ.map (fun z : Ew dw × Tq dq => (z.1 + a, z.2)) = θ)
    (hfin : ∀ k : ℕ, θ (Metric.closedBall (0 : Ew dw) k ×ˢ Metric.closedBall (0 : Tq dq) k) ≠ ∞)
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrt : r ≠ ∞) (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw)
    {c : ℝ} (hc : c ≠ 0) (M : (Fin dq → ℝ) ≃ₗ[ℝ] (Fin dq → ℝ)) {q : Fin dq → ℝ}
    (h : lineal (rayStab (ℝ × (Fin dq → ℝ)) (normalize (quotMeas (volume : Measure (Ew dw)) θ))) =
      Submodule.span ℝ {((1 : ℝ), q)}) :
    lineal (rayStab (ℝ × (Fin dq → ℝ)) (normalize (quotMeas (volume : Measure (Ew dw))
      (r • θ.map (skewQ N₁ N₂ c M))))) = Submodule.span ℝ {((1 : ℝ), c⁻¹ • M q)} := by
  have hN₂ : Measurable (N₂ : Tq dq → Ew dw) := N₂.continuous_of_finiteDimensional.measurable
  have hq := quotMeas_map_skew (volume : Measure (Ew dw)) θ hinv hfin N₁ hN₂
    (measurable_dilQ c M)
  have hsm : quotMeas (volume : Measure (Ew dw)) (r • θ.map (skewQ N₁ N₂ c M)) =
      r • quotMeas (volume : Measure (Ew dw)) (θ.map (skewQ N₁ N₂ c M)) := by
    rw [quotMeas, withDensity_smul_measure, Measure.map_smul _ measurable_snd.aemeasurable,
      ← quotMeas]
  have hsk : (skewQ N₁ N₂ c M : Ew dw × Tq dq → Ew dw × Tq dq) =
      fun z => (N₁ z.1 + N₂ z.2, dilQ c M z.2) := rfl
  set q0 := quotMeas (volume : Measure (Ew dw)) θ with hq0
  set k : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det (N₁ : Ew dw →ₗ[ℝ] Ew dw))⁻¹| with hk
  have hdet : LinearMap.det (N₁ : Ew dw →ₗ[ℝ] Ew dw) ≠ 0 := (LinearEquiv.isUnit_det' N₁).ne_zero
  have hk0 : k ≠ 0 := by
    rw [hk, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.2 (inv_ne_zero hdet)
  have hkt : k ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨a, ha0, hat, ha⟩ := normalize_eq q0
  obtain ⟨a', ha0', hat', ha'⟩ := normalize_eq (r • (k • q0.map (dilQ c M)))
  have key : normalize (quotMeas (volume : Measure (Ew dw)) (r • θ.map (skewQ N₁ N₂ c M))) =
      (a' * r * k * a⁻¹) • (normalize q0).map (dilQ c M) := by
    rw [hsm, hsk, hq, ha', ha, Measure.map_smul _ (measurable_dilQ c M).aemeasurable, smul_smul,
      smul_smul, smul_smul]
    congr 1
    rw [mul_assoc (a' * r * k), ENNReal.inv_mul_cancel ha0 hat, mul_one, mul_assoc]
  rw [key, lineal_smul_map (measurable_dilQ c M) (measurable_dilQ c⁻¹ M.symm) (dilQ_inv_dilQ hc M)
    (dilQ_dilQ_inv hc M)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ha0' hr0) hk0) (ENNReal.inv_ne_zero.2 hat))
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hat' hrt) hkt)
      (ENNReal.inv_ne_top.2 ha0)), h,
    comap_span_singleton_of_inv (dilQ_inv_dilQ hc M) (dilQ_dilQ_inv hc M), dilQ_apply]
  have e : ((c * (1 : ℝ), M q) : ℝ × (Fin dq → ℝ)) = c • ((1 : ℝ), c⁻¹ • M q) := by
    ext
    · simp
    · simp [smul_smul, hc]
  rw [e, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc)]

/-- the vector of a line `ℝ(1, q)` is unique -/
lemma line_inj {q q' : Fin dq → ℝ} (h : Submodule.span ℝ {((1 : ℝ), q)} =
    Submodule.span ℝ {((1 : ℝ), q')}) : q = q' := by
  have h1 : ((1 : ℝ), q) ∈ Submodule.span ℝ {((1 : ℝ), q')} := by
    rw [← h]; exact Submodule.mem_span_singleton_self _
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 h1
  rw [Prod.smul_mk, Prod.mk.injEq, smul_eq_mul, mul_one] at hs
  rw [← hs.2, hs.1, one_smul]

end Units

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-! ## 2. Two coordinate data of one label -/

section Same

/-- `ae_θk_relQ` with the change of coordinates tied to the two frames: the pair `(a, M)` is that of
the coordinates in the second frame of the vectors of the first one -/
theorem ae_θk_relQ_tied (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (D D' : I.CoordData dw dq) {β β' : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ))}
    {κ κ' : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
    (h : IsFiberDisintegration (I.G.lift η) D.qc β κ)
    (h' : IsFiberDisintegration (I.G.lift η) D'.qc β' κ')
    (hfr : ∀ᵐ p ∂(I.G.lift η), FrameRelQ D D' p) :
    ∀ᵐ p ∂(I.G.lift η), ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧ ∃ (N₁ : Ew dw ≃ₗ[ℝ] Ew dw)
      (N₂ : Tq dq →ₗ[ℝ] Ew dw) (a : ℝ) (M : (Fin dq → ℝ) ≃ₗ[ℝ] (Fin dq → ℝ)), a ≠ 0 ∧
        (∀ c : IZ dw dq → ℝ, convL dw dq (D'.Lm p *ᵥ (D.Z p *ᵥ c)) =
          (N₁ (convL dw dq c).1 + N₂ (convL dw dq c).2, dilQ a M (convL dw dq c).2)) ∧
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
  refine ⟨r, hr0, hrt, N₁, N₂, a, M, ha, hch, ?_⟩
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

/-- `W = span(y, A)` in the frame of (7.3) -/
lemma Z_cW_mem (D : I.CoordData dw dq) (p : I.G.Mt) (w : Ew dw) :
    D.Z p *ᵥ cW (dq := dq) w ∈ LinearMap.range (Mw D p).mulVecLin := by
  refine ⟨Fin.cons (w (Sum.inl ())) fun k => w (Sum.inr k), ?_⟩
  change Mw D p *ᵥ _ = _
  rw [Mw_mulVec, D.Z_cW]
  simp

/-- the vector `e + ι_Q q` in the frame of (7.3) -/
lemma Z_ce_cq (D : I.CoordData dw dq) (p : I.G.Mt) (q : Fin dq → ℝ) :
    D.Z p *ᵥ (ce + CoordData.cq q) = D.e p + D.ιQ *ᵥ q := by
  rw [Matrix.mulVec_add, D.Z_cq, CaseMeas.Z_ce]

/-- **The vectors `e + ι_Q q` of the lines of two coordinate data of one label** (tex 2592–2595:
"This line depends only on `b`"; 4113–4115: "independent modulo `D` of the choice of
representative"): at almost every centre they agree up to a nonzero scalar, modulo `W`. -/
theorem ae_mixVec_same (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (D D' : I.CoordData dw dq) (hfr : ∀ᵐ p ∂(I.G.lift η), FrameRelQ D D' p)
    (hg : ∀ᵐ p ∂(I.G.lift η), D.Good η p) (hg' : ∀ᵐ p ∂(I.G.lift η), D'.Good η p) :
    ∀ᵐ p ∂(I.G.lift η), ∀ q q' : Fin dq → ℝ,
      lineal (rayStab (ℝ × (Fin dq → ℝ)) (D.zetaU η p)) = Submodule.span ℝ {((1 : ℝ), q)} →
      lineal (rayStab (ℝ × (Fin dq → ℝ)) (D'.zetaU η p)) = Submodule.span ℝ {((1 : ℝ), q')} →
      ∃ a : ℝ, a ≠ 0 ∧ D.e p + D.ιQ *ᵥ q - a • (D'.e p + D'.ιQ *ᵥ q') ∈
        LinearMap.range (Mw D' p).mulVecLin := by
  filter_upwards [ae_θk_relQ_tied I7 η D D' (D.dis_spec η I7) (D'.dis_spec η I7) hfr, hg, hfr,
    D.ae_zetaU_eq η hg, D'.ae_zetaU_eq η hg'] with p ⟨r, hr0, hrt, N₁, N₂, a, M, ha, hch, hθ⟩ hgp
    hfp hz hz' q q' hq hq'
  have hinv : ∀ b : Ew dw, (D.θc η p).map (fun z : Ew dw × Tq dq => (z.1 + b, z.2)) =
      D.θc η p := fun b => by
    have e : (fun z : Ew dw × Tq dq => (z.1 + b, z.2)) = (· + (b, 0)) :=
      funext fun z => Prod.ext rfl (add_zero _).symm
    rw [e]; exact D.flat_all η hgp b
  have hfin : ∀ k : ℕ, D.θc η p (Metric.closedBall (0 : Ew dw) k ×ˢ
      Metric.closedBall (0 : Tq dq) k) ≠ ∞ := fun k => by
    rw [closedBall_prod_same, Prod.mk_zero_zero]; exact (hgp.2.1 k).ne
  rw [hz, θc_eq_θk] at hq
  rw [θc_eq_θk] at hinv hfin
  rw [hz', θc_eq_θk, hθ, lineal_of_skew hinv hfin hr0 hrt N₁ N₂ ha M hq] at hq'
  have h1 : M q = a • q' := by
    rw [← line_inj hq', smul_smul, mul_inv_cancel₀ ha, one_smul]
  obtain ⟨⟨hF, hF', hW, -, he, -⟩, hQ, -⟩ := hfp
  obtain ⟨c', hc'⟩ := range_le_Q hQ hW he (ce + CoordData.cq q)
  refine ⟨a, ha, ?_⟩
  have h2 := hch (ce + CoordData.cq q)
  rw [hc', D'.Lm_Z_mulVec hF', map_add, convL_ce, convL_cq] at h2
  rw [Z_ce_cq] at hc'
  have h3 : c' = cW (dq := dq) (convL dw dq c').1 + a • (ce + CoordData.cq q') := by
    conv_lhs => rw [CaseMeas.decomp c']
    have h4 : (convL dw dq c').2 = (a, M q) := by
      rw [h2]; simp [dilQ_apply]
    have h5 : (CoordData.cq (dw := dw) (a • q') : IZ dw dq → ℝ) = a • CoordData.cq q' :=
      map_smul (cqL (dw := dw)) a q'
    rw [h4, h1, smul_add, h5, add_assoc]
  rw [hc', h3, Matrix.mulVec_add, Matrix.mulVec_smul, Z_ce_cq, add_sub_cancel_right]
  exact Z_cW_mem D' p _

end Same

/-! ## 3. The data carried by the flow -/

section Flow

variable (D : I.CoordData dw dq) (t : ℝ)

/-- **The line of the data carried by `a_t` has the same vector** (tex 2609–2610) -/
theorem ae_line_flowD (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hg : ∀ᵐ q ∂(I.G.lift η), D.Good η q)
    (hg' : ∀ᵐ p ∂(I.G.lift (η.map fun y => SL2.aSL t • y)),
      (flowD D t).Good (η.map fun y => SL2.aSL t • y) p) :
    ∀ᵐ q ∂(I.G.lift η), ∀ l : Fin dq → ℝ,
      lineal (rayStab (ℝ × (Fin dq → ℝ)) (D.zetaU η q)) = Submodule.span ℝ {((1 : ℝ), l)} →
      lineal (rayStab (ℝ × (Fin dq → ℝ))
        ((flowD D t).zetaU (η.map fun y => SL2.aSL t • y) (SL2.aSL t • q))) =
        Submodule.span ℝ {((1 : ℝ), l)} := by
  have hfin' : IsFiniteMeasure (η.map fun y : unitAreaLocus A => SL2.aSL t • y) := inferInstance
  set η' := η.map fun y : unitAreaLocus A => SL2.aSL t • y with hη'
  have hdis : IsFiberDisintegration (I.G.lift η') (flowD D t).qc
      ((D.dis η).1.map (flowB I t))
      (fun c => ((D.dis η).2 ((flowB I t).symm c)).map fun q => SL2.aSL t • q) := by
    rw [hη', lift_map_aSL]
    exact disint_map (D.dis_spec η I7) (measurable_aSL_smul t) (flowB I t) (flowD D t).measurable_qc
      (flowD_qc D t)
  have h1 := ae_θk_eq_smul_θc I7 η' (flowD D t) hdis
  have h2 := (flowD D t).ae_zetaU_eq η' hg'
  rw [ae_lift_map_aSL_iff] at h1 h2
  filter_upwards [h1, h2, hg, D.ae_zetaU_eq η hg] with q ⟨r, hr0, hrt, hr⟩ hz' hgq hz l hl
  set M : (Fin dq → ℝ) ≃ₗ[ℝ] (Fin dq → ℝ) :=
    LinearEquiv.smulOfNeZero ℝ (Fin dq → ℝ) (Real.exp t) (Real.exp_pos t).ne' with hM
  have hFm : Measurable fun p' => D.F (q, p') := D.measurable_F.comp measurable_prodMk_left
  have hFm' : Measurable fun p' => (flowD D t).F (SL2.aSL t • q, p') :=
    (flowD D t).measurable_F.comp measurable_prodMk_left
  have h4 : (D.θc η q).map (skewQ (flowN dw t) 0 (Real.exp t) M) =
      r • (flowD D t).θc η' (SL2.aSL t • q) := by
    rw [← hr, θk, flowD_qc, MeasurableEquiv.symm_apply_apply, Measure.map_map hFm'
      (measurable_aSL_smul t),
      θc_eq_θk, θk, Measure.map_map (measurable_skewQ _ _ _ _) hFm]
    congr 1
    funext p'
    exact (flowD_F D t q p').symm
  have h5 : (flowD D t).θc η' (SL2.aSL t • q) =
      r⁻¹ • (D.θc η q).map (skewQ (flowN dw t) 0 (Real.exp t) M) := by
    rw [h4, smul_smul, ENNReal.inv_mul_cancel hr0 hrt, one_smul]
  have hinv : ∀ b : Ew dw, (D.θc η q).map (fun z : Ew dw × Tq dq => (z.1 + b, z.2)) =
      D.θc η q := fun b => by
    have e : (fun z : Ew dw × Tq dq => (z.1 + b, z.2)) = (· + (b, 0)) :=
      funext fun z => Prod.ext rfl (add_zero _).symm
    rw [e]; exact D.flat_all η hgq b
  have hfin : ∀ k : ℕ, D.θc η q (Metric.closedBall (0 : Ew dw) k ×ˢ
      Metric.closedBall (0 : Tq dq) k) ≠ ∞ := fun k => by
    rw [closedBall_prod_same, Prod.mk_zero_zero]; exact (hgq.2.1 k).ne
  rw [hz] at hl
  have h6 := lineal_of_skew hinv hfin (ENNReal.inv_ne_zero.2 hrt) (ENNReal.inv_ne_top.2 hr0)
    (flowN dw t) 0 (Real.exp_pos t).ne' M hl
  rw [hz', h5]
  refine h6.trans ?_
  have h7 : (Real.exp t)⁻¹ • M l = l := by
    rw [hM, LinearEquiv.smulOfNeZero_apply, smul_smul, inv_mul_cancel₀ (Real.exp_pos t).ne',
      one_smul]
  rw [h7]

/-- the plane `W` of the carried data -/
lemma range_Mw_flowD (q : I.G.Mt) :
    LinearMap.range (Mw (flowD D t) (SL2.aSL t • q)).mulVecLin =
      LinearMap.range (Mw D q).mulVecLin := by
  have hA : (flowD D t).A (SL2.aSL t • q) = D.A q := by simp only [flowD, aSL_neg_smul_smul]
  have hy : (I.G.dev (SL2.aSL t • q)).2 = Real.exp (-t) • (I.G.dev q).2 := by rw [I.G.dev_aSL]
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    refine ⟨Fin.cons (u 0 * Real.exp (-t)) fun k => u k.succ, ?_⟩
    change Mw D q *ᵥ _ = Mw (flowD D t) _ *ᵥ u
    rw [Mw_mulVec, Mw_mulVec, hA, hy, smul_smul]
    simp
  · rintro _ ⟨u, rfl⟩
    refine ⟨Fin.cons (u 0 * Real.exp t) fun k => u k.succ, ?_⟩
    change Mw (flowD D t) _ *ᵥ _ = Mw D q *ᵥ u
    rw [Mw_mulVec, Mw_mulVec, hA, hy, smul_smul]
    simp [mul_assoc, ← Real.exp_add]

end Flow

/-! ## 4. From an earlier point to the terminal point -/

section Visit

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) {s ℓ : ℕ}

/-- **What the almost sure statements at a label `η` give at a centre** (D, for the positive data
`D`): the frame (7.3) is direct and `S(η) ⊂ W` -/
structure CentreFacts (η : Measure (unitAreaLocus A)) (D : I.CoordData dw dq) (p : I.G.Mt) :
    Prop where
  full : D.Full p
  stab : I.relStab η ≤ LinearMap.range (Mw D p).mulVecLin

/-- the facts of `CentreFacts` hold at almost every centre, for the paper's positive data -/
theorem ae_centreFacts (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {η : Measure (unitAreaLocus A)} [IsFiniteMeasure η]
    (hRη : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hs : Module.finrank ℝ (I.relStab η) = s) {D : I.CoordData (s + ℓ) (I.G.V.r - s)}
    (hD : PosDataQ FI Fl Kc Γm Γp s ℓ η D) :
    ∀ᵐ p ∂(I.G.lift η), CentreFacts η D p := by
  have hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p) :=
    I.ae_lift_of_ae η (hRη.mono fun x hx p hp => hp ▸ hx.1)
  filter_upwards [hD.2, hbase, ae_full_posQ FI Fl Kc Γm Γp hℓ hs hD hbase] with p hp hb hF
  refine ⟨hF, fun u hu => ?_⟩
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
  obtain ⟨w', hw'⟩ := exists_cW_of_props D (Wpf := I.WposF FI Fl η s (ℓ + 1) p) hWp hy hn hp.1
    (hSW hu)
  rw [hw']
  exact Z_cW_mem D p w'

/-- **The transport of the mixed vector and of `W`, `W⁺` at one centre** (tex 4408–4412): `T` the
flat transport from `q` to `p`; `T W(q) ⊂ W(p)`, `T e_q ∈ W(p) + ℝ e_p`, and the vector `e + ι_Q lq`
at `q` goes to a nonzero multiple of that at `p`, modulo `W(p)` -/
structure VecTransport {D D' : I.CoordData dw dq} {dq' dq'' : ℕ} (Dq : CDQ.CoordDataQ D dq')
    (Dq' : CDQ.CoordDataQ D' dq'') (T : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ))
    (p q : I.G.Mt) : Prop where
  plane : ∀ u, T (Mw D' q *ᵥ u) ∈ LinearMap.range (Mw D p).mulVecLin
  dir : ∃ b : ℝ, T (D'.e q) - b • D.e p ∈ LinearMap.range (Mw D p).mulVecLin
  vec : ∃ c : ℝ, c ≠ 0 ∧ T (mixQ Dq' q) - c • mixQ Dq p ∈ LinearMap.range (Mw D p).mulVecLin

/-- **The mixed vector is carried from the label of the earlier point to that of the terminal
point** (tex 2609–2610, 4111–4117, 4408–4412): for almost every centre `p` of `η` and every deck
map `γ`, from `q = γ⁻¹ a_t p` for the label `(a_t)_* η` to `p` for the label `η`.  Hypotheses:
`I7, GD, hdeck, hRd` (G); `hgap` (Theorem 5.1); `hRη, hRη', hcη, hcη'` (reading predicate and Lemma
7.2 at the two labels); `hs, hℓ, hD, hD'` (D); `hsec, hmix, hmix'` (D: the stage set, at the two
labels; `Sat10Mix.mixedStage_map_aSL`). -/
theorem ae_vecTransport (hdeck : I.G.DeckPermutesComponents)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1)) (t : ℝ)
    (Pc : CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    (η η' : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hη' : η' = η.map fun y => SL2.aSL t • y)
    (hRη : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hRη' : ∀ᵐ x ∂η', I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcη : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hcη' : ∀ᵐ x ∂η', ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hℓ : ℓ < (I.G.V.N - 2) / 2) (hs : Module.finrank ℝ (I.relStab η) = s)
    (hD : PosDataQ FI Fl Kc Γm Γp s ℓ η (Pc.D η))
    (hD' : PosDataQ FI Fl Kc Γm Γp s ℓ η' (Pc.D η'))
    (hsec : I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η)
    (hmix : I.CaseAt (I.MixC ((Pc.D η).zetaU η)) η)
    (hmix' : I.CaseAt (I.MixC ((Pc.D η').zetaU η')) η') :
    ∀ᵐ p ∂(I.G.lift η), ∀ γ : I.G.Γ,
      VecTransport (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η)
        (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η') (I.G.ρ γ).toLinearMap p
        (γ⁻¹ • SL2.aSL t • p) := by
  subst hη'
  set η' := η.map fun y : unitAreaLocus A => SL2.aSL t • y with hη'
  have hfin' : IsFiniteMeasure η' := by rw [hη']; infer_instance
  have hR := FlagFlow.hR_of_hRd I hRd
  have hs' : Module.finrank ℝ (I.relStab η') = s := by
    rw [hη', FlagFlow.relStab_map_aSL I t η]; exact hs
  have hsec' : I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η') η' :=
    FlagFlow.secAt_gWpos_map_aSL I7 hRd hgap hℓ.le η t hRη hRη' hsec
  have hDt : PosDataQ FI Fl Kc Γm Γp s ℓ η' (flowD (Pc.D η) t) :=
    posDataQ_flowD t FI Fl Kc Γm Γp I7 hRd hgap η hRη hRη' hs hℓ hD
  have hbase' : ∀ᵐ p ∂(I.G.lift η'), I.BaseGood FI Fl (I.G.pr p) :=
    I.ae_lift_of_ae η' (hRη'.mono fun x hx p hp => hp ▸ hx.1)
  have hg := ae_good_posQ FI Fl Kc Γm Γp I7 hR hgap η hRη hcη hs hℓ hD hsec
  have hgt := ae_good_posQ FI Fl Kc Γm Γp I7 hR hgap η' hRη' hcη' hs' hℓ hDt hsec'
  have hg' := ae_good_posQ FI Fl Kc Γm Γp I7 hR hgap η' hRη' hcη' hs' hℓ hD' hsec'
  have hfr := ae_frameRelQ_pos FI Fl Kc Γm Γp hℓ hs' hDt hD' hbase'
  have hsame := ae_mixVec_same I7 η' (flowD (Pc.D η) t) (Pc.D η') hfr hgt hg'
  have hline := lineAt_lineJ Pc I7 GD Bq η hmix
  have hline' := lineAt_lineJ Pc I7 GD Bq η' hmix'
  have hcl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC := I.ae_lift_of_ae η hcη
  have hcl' : ∀ᵐ p ∂(I.G.lift η'), I.G.comp p ∈ I.G.completeC := I.ae_lift_of_ae η' hcη'
  have hD₀ : I.PosData FI Kc Γm Γp Fl s ℓ η' (withQ (Pc.D η') (I.ιQr η' s)) :=
    ⟨rfl, coordProps_withQ _ hD'.2⟩
  have hfd : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η'), ∃ lam : ℝ, lam ≠ 0 ∧
      ShortDirBoxes.FrameDeck (Pc.D η') p γ lam := fun γ =>
    Top34.ae_frameDeck_pos FI Fl Kc Γm Γp hℓ hs' hD₀ hbase' γ
  have hdk := ae_all_iff.2 fun γ : I.G.Γ => I.ae_deck_of_ae η' γ⁻¹
    (Sat9Leaves.ae_deckDataQ I7 GD hdeck
      (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η') η' hD'.1.1 hcl'
      (ae_full_posQ FI Fl Kc Γm Γp hℓ hs' hD' hbase') hfd hg' hline' γ)
  have hfdk := ae_all_iff.2 fun γ : I.G.Γ => I.ae_deck_of_ae η' γ⁻¹ (hfd γ)
  have hclk := ae_all_iff.2 fun γ : I.G.Γ => I.ae_deck_of_ae η' γ⁻¹ hcl'
  unfold StratumInputs.CaseAt at hline hline'
  have hall := (((hsame.and hfr).and hline').and (hdk.and (hfdk.and (hclk.and hcl'))))
  rw [hη', ae_lift_map_aSL_iff, ← hη'] at hall
  filter_upwards [hall, ae_line_flowD (Pc.D η) t I7 η hg hgt, hline, hcl] with p
    ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5, h6, h7⟩ h8 h9 hpc γ
  set q' := SL2.aSL t • p with hq'
  have hγ : γ • γ⁻¹ • q' = q' := smul_inv_smul γ q'
  have hW1 : LinearMap.range (Mw (flowD (Pc.D η) t) q').mulVecLin =
      LinearMap.range (Mw (Pc.D η) p).mulVecLin := range_Mw_flowD _ _ _
  -- the planes `W` of the two data at `a_t p` agree
  have hW2 : LinearMap.range (Mw (Pc.D η') q').mulVecLin ≤
      LinearMap.range (Mw (Pc.D η) p).mulVecLin := by
    rw [← hW1]
    rintro _ ⟨u, rfl⟩
    obtain ⟨w', hw'⟩ := h2.1.2.2.2.1 (Sum.elim (fun _ => u 0) fun k => u k.succ)
    have e : (Pc.D η').Z q' *ᵥ cW (dq := I.G.V.r - s) (Sum.elim (fun _ => u 0) fun k => u k.succ) =
        Mw (Pc.D η') q' *ᵥ u := by
      rw [CoordData.Z_cW, Mw_mulVec]; rfl
    change Mw (Pc.D η') q' *ᵥ u ∈ _
    rw [← e, hw']
    exact Z_cW_mem _ _ _
  have het : (flowD (Pc.D η) t).e q' = (Pc.D η).e p := by
    simp only [flowD, hq', aSL_neg_smul_smul]
  obtain ⟨lam, hlam, hFD, -⟩ := h4 γ (h6 γ) (by rw [hγ]; exact h7)
  obtain ⟨hdW, hdv⟩ := hFD
  rw [hγ] at hdW hdv
  refine ⟨fun u => hW2 (hdW u), ?_, ?_⟩
  · obtain ⟨lam', -, -, hde⟩ := h5 γ
    rw [hγ] at hde
    obtain ⟨w', b, hb⟩ := h2.1.2.2.2.2.2
    refine ⟨lam' * b, ?_⟩
    rw [CaseMeas.Z_ce, Matrix.mulVec_add, Matrix.mulVec_smul, CaseMeas.Z_ce, het] at hb
    have e : (I.G.ρ γ).toLinearMap ((Pc.D η').e (γ⁻¹ • q')) - (lam' * b) • (Pc.D η).e p =
        (I.G.ρ γ ((Pc.D η').e (γ⁻¹ • q')) - lam' • (Pc.D η').e q') +
          lam' • ((flowD (Pc.D η) t).Z q' *ᵥ cW (dq := I.G.V.r - s) w') := by
      rw [hb, smul_add, smul_smul]
      change I.G.ρ γ _ - _ = _
      abel
    rw [e]
    refine Submodule.add_mem _ (hW2 hde) (Submodule.smul_mem _ _ ?_)
    rw [← hW1]
    exact Z_cW_mem _ _ _
  · obtain ⟨a, ha, hav⟩ := h1 _ _ (h8 _ (h9 hpc)) (h3 h7)
    refine ⟨lam / a, div_ne_zero hlam ha, ?_⟩
    have hav' : mixQ (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η) p -
        a • mixQ (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η') q' ∈
          LinearMap.range (Mw (Pc.D η') q').mulVecLin := by
      rw [het] at hav; exact hav
    have e : (I.G.ρ γ).toLinearMap
          (mixQ (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η') (γ⁻¹ • q')) -
        (lam / a) • mixQ (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η) p =
        (I.G.ρ γ (mixQ (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η')
          (γ⁻¹ • q')) -
          lam • mixQ (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η') q') -
        (lam / a) • (mixQ (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η) p -
          a • mixQ (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η') q') := by
      rw [smul_sub, smul_smul, div_mul_cancel₀ _ ha]
      change I.G.ρ γ _ - _ = _
      abel
    rw [e]
    exact Submodule.sub_mem _ (hW2 hdv) (Submodule.smul_mem _ _ (hW2 hav'))

end Visit

/-! ## 5. The unit `|z₀| = 1` -/

section UnitVec

/-- **"Write `Q = K ⊖ S`"** (D, tex 4103): the frame of `Q` spans vectors orthogonal to `S(η)` -/
def OrthQ (I : StratumInputs 𝔐 μ) (η : Measure (unitAreaLocus A)) (D : I.CoordData dw dq) : Prop :=
  ∀ v ∈ I.relStab η, ∀ z : Fin dq → ℝ, v ⬝ᵥ (D.ιQ *ᵥ z) = 0

/-- **The vector `v̂ + z₀`, `|z₀| = 1`, is carried to `±(v̂ + z₀)` modulo `W`** (tex 4110–4115,
4284– 4295: "Normalizing its relative projection to `z₀` fixes `α` in this frame"; 4411): `T` fixes
`K`, so the `Q`-part `z₀` of the vector is kept; both are unit vectors of `Q = K ⊖ S`. -/
theorem VecTransport.unit {s ℓ dq' dq'' : ℕ} {η η' : Measure (unitAreaLocus A)}
    {D D' : I.CoordData (s + ℓ) (I.G.V.r - s)} {Dq : CDQ.CoordDataQ D dq'}
    {Dq' : CDQ.CoordDataQ D' dq''} {T : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)}
    {p q : I.G.Mt} (H : VecTransport Dq Dq' T p q) (hTK : ∀ v ∈ I.G.V.K, T v = v)
    (hs : Module.finrank ℝ (I.relStab η) = s) (hSS : I.relStab η' = I.relStab η)
    (hQ : QFrame I η D.ιQ) (hQ' : QFrame I η' D'.ιQ) (hO : OrthQ I η D) (hO' : OrthQ I η' D')
    (hF : CentreFacts η D p) (h0 : Sat11Mix.relQ Dq (D.qc p) ≠ 0)
    (h0' : Sat11Mix.relQ Dq' (D'.qc q) ≠ 0) :
    ∃ r : ℝ, |r| = 1 ∧ T (Sat11Mix.mixU Dq' q) - r • Sat11Mix.mixU Dq p ∈
      LinearMap.range (Mw D p).mulVecLin := by
  obtain ⟨c, hc, hv⟩ := H.vec
  obtain ⟨b, hb⟩ := H.dir
  set k := Sat11Mix.relQ Dq (D.qc p) with hk
  set k' := Sat11Mix.relQ Dq' (D'.qc q) with hk'
  have hkK : k ∈ I.G.V.K := hQ.1 _
  have hkK' : k' ∈ I.G.V.K := hQ'.1 _
  have hm : mixQ Dq p = D.e p + k := rfl
  have hm' : mixQ Dq' q = D'.e q + k' := rfl
  -- `k' = c k`
  have h1 : k' - c • k + (b - c) • D.e p ∈ LinearMap.range (Mw D p).mulVecLin := by
    have e : k' - c • k + (b - c) • D.e p =
        (T (mixQ Dq' q) - c • mixQ Dq p) - (T (D'.e q) - b • D.e p) := by
      rw [hm, hm', map_add, hTK k' hkK', smul_add, sub_smul]; abel
    rw [e]
    exact Submodule.sub_mem _ hv hb
  obtain ⟨u, hu, z, hz⟩ := exists_decomp_K hs hQ
    (I.G.V.K.sub_mem hkK' (I.G.V.K.smul_mem c hkK))
  have h2 : z = 0 := by
    obtain ⟨w, hw⟩ := (Submodule.sub_mem _ h1 (hF.stab hu) :
      k' - c • k + (b - c) • D.e p - u ∈ LinearMap.range (Mw D p).mulVecLin)
    have hw' : Mw D p *ᵥ w = k' - c • k + (b - c) • D.e p - u := hw
    have h3 : D.Z p *ᵥ cz (b - c) z 0 = D.Z p *ᵥ cz 0 0 w := by
      rw [Z_cz, Z_cz, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_smul, hw', hz]; abel
    have h4 := congrArg (D.Lm p *ᵥ ·) h3
    simp only [D.Lm_Z_mulVec hF.full] at h4
    exact (cz_injective h4).2.1
  have h3 : k' - c • k = u := by rw [hz, h2, Matrix.mulVec_zero, add_zero]
  have h4 : u ⬝ᵥ u = 0 := by
    conv_lhs => rw [← h3]
    rw [h3, ← h3, dotProduct_sub, dotProduct_smul]
    rw [h3]
    have e1 : u ⬝ᵥ k' = 0 := hO' u (hSS ▸ hu) _
    have e2 : u ⬝ᵥ k = 0 := hO u hu _
    rw [e1, e2, smul_zero, sub_zero]
  have h5 : k' = c • k := by
    rw [dotProduct_self_eq_zero.1 h4] at h3
    exact sub_eq_zero.1 h3
  -- the scalar
  have hs0 := Sat11Mix.unitS_pos k
  refine ⟨Sat11Mix.unitS k' * c / Sat11Mix.unitS k, ?_, ?_⟩
  · have e1 := Sat11Mix.eucl_unitS_smul h0'
    have e2 := Sat11Mix.eucl_unitS_smul h0
    have e0 : eucl k' = |c| * eucl k := by rw [h5, Sat11Mix.eucl_smul]
    rw [Sat11Mix.eucl_smul, abs_of_pos (Sat11Mix.unitS_pos _), e0] at e1
    rw [Sat11Mix.eucl_smul, abs_of_pos (Sat11Mix.unitS_pos _)] at e2
    rw [abs_div, abs_mul, abs_of_pos (Sat11Mix.unitS_pos _), abs_of_pos hs0,
      div_eq_one_iff_eq hs0.ne']
    have hek : eucl k ≠ 0 := Sat11Mix.eucl_ne_zero h0
    refine mul_right_cancel₀ hek ?_
    rw [mul_assoc, e1, e2]
  · have e : T (Sat11Mix.mixU Dq' q) - (Sat11Mix.unitS k' * c / Sat11Mix.unitS k) •
        Sat11Mix.mixU Dq p = Sat11Mix.unitS k' • (T (mixQ Dq' q) - c • mixQ Dq p) := by
      rw [Sat11Mix.mixU, Sat11Mix.mixU, map_smul, smul_smul, smul_sub, smul_smul,
        div_mul_cancel₀ _ hs0.ne']
    rw [e]
    exact Submodule.smul_mem _ _ hv

/-- **"`A` fixes `z₀`"** (tex 4452; 4110–4115): the unit `Q`-parts at the two ends agree up to sign;
`T` fixes `K` and both are vectors of `Q = K ⊖ S` -/
theorem VecTransport.unit_rel {s ℓ dq' dq'' : ℕ} {η η' : Measure (unitAreaLocus A)}
    {D D' : I.CoordData (s + ℓ) (I.G.V.r - s)} {Dq : CDQ.CoordDataQ D dq'}
    {Dq' : CDQ.CoordDataQ D' dq''} {T : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)}
    {p q : I.G.Mt} (H : VecTransport Dq Dq' T p q) (hTK : ∀ v ∈ I.G.V.K, T v = v)
    (hs : Module.finrank ℝ (I.relStab η) = s) (hSS : I.relStab η' = I.relStab η)
    (hQ : QFrame I η D.ιQ) (hQ' : QFrame I η' D'.ιQ) (hO : OrthQ I η D) (hO' : OrthQ I η' D')
    (hF : CentreFacts η D p) (h0 : Sat11Mix.relQ Dq (D.qc p) ≠ 0)
    (h0' : Sat11Mix.relQ Dq' (D'.qc q) ≠ 0) :
    ∃ r : ℝ, |r| = 1 ∧ Sat11Mix.unitS (Sat11Mix.relQ Dq' (D'.qc q)) • Sat11Mix.relQ Dq' (D'.qc q) =
      r • Sat11Mix.unitS (Sat11Mix.relQ Dq (D.qc p)) • Sat11Mix.relQ Dq (D.qc p) := by
  obtain ⟨c, hc, hv⟩ := H.vec
  obtain ⟨b, hb⟩ := H.dir
  set k := Sat11Mix.relQ Dq (D.qc p) with hk
  set k' := Sat11Mix.relQ Dq' (D'.qc q) with hk'
  have hkK : k ∈ I.G.V.K := hQ.1 _
  have hkK' : k' ∈ I.G.V.K := hQ'.1 _
  have hm : mixQ Dq p = D.e p + k := rfl
  have hm' : mixQ Dq' q = D'.e q + k' := rfl
  -- `k' = c k`
  have h1 : k' - c • k + (b - c) • D.e p ∈ LinearMap.range (Mw D p).mulVecLin := by
    have e : k' - c • k + (b - c) • D.e p =
        (T (mixQ Dq' q) - c • mixQ Dq p) - (T (D'.e q) - b • D.e p) := by
      rw [hm, hm', map_add, hTK k' hkK', smul_add, sub_smul]; abel
    rw [e]
    exact Submodule.sub_mem _ hv hb
  obtain ⟨u, hu, z, hz⟩ := exists_decomp_K hs hQ
    (I.G.V.K.sub_mem hkK' (I.G.V.K.smul_mem c hkK))
  have h2 : z = 0 := by
    obtain ⟨w, hw⟩ := (Submodule.sub_mem _ h1 (hF.stab hu) :
      k' - c • k + (b - c) • D.e p - u ∈ LinearMap.range (Mw D p).mulVecLin)
    have hw' : Mw D p *ᵥ w = k' - c • k + (b - c) • D.e p - u := hw
    have h3 : D.Z p *ᵥ cz (b - c) z 0 = D.Z p *ᵥ cz 0 0 w := by
      rw [Z_cz, Z_cz, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_smul, hw', hz]; abel
    have h4 := congrArg (D.Lm p *ᵥ ·) h3
    simp only [D.Lm_Z_mulVec hF.full] at h4
    exact (cz_injective h4).2.1
  have h3 : k' - c • k = u := by rw [hz, h2, Matrix.mulVec_zero, add_zero]
  have h4 : u ⬝ᵥ u = 0 := by
    conv_lhs => rw [← h3]
    rw [h3, ← h3, dotProduct_sub, dotProduct_smul]
    rw [h3]
    have e1 : u ⬝ᵥ k' = 0 := hO' u (hSS ▸ hu) _
    have e2 : u ⬝ᵥ k = 0 := hO u hu _
    rw [e1, e2, smul_zero, sub_zero]
  have h5 : k' = c • k := by
    rw [dotProduct_self_eq_zero.1 h4] at h3
    exact sub_eq_zero.1 h3
  -- the scalar
  have hs0 := Sat11Mix.unitS_pos k
  refine ⟨Sat11Mix.unitS k' * c / Sat11Mix.unitS k, ?_, ?_⟩
  · have e1 := Sat11Mix.eucl_unitS_smul h0'
    have e2 := Sat11Mix.eucl_unitS_smul h0
    have e0 : eucl k' = |c| * eucl k := by rw [h5, Sat11Mix.eucl_smul]
    rw [Sat11Mix.eucl_smul, abs_of_pos (Sat11Mix.unitS_pos _), e0] at e1
    rw [Sat11Mix.eucl_smul, abs_of_pos (Sat11Mix.unitS_pos _)] at e2
    rw [abs_div, abs_mul, abs_of_pos (Sat11Mix.unitS_pos _), abs_of_pos hs0,
      div_eq_one_iff_eq hs0.ne']
    have hek : eucl k ≠ 0 := Sat11Mix.eucl_ne_zero h0
    refine mul_right_cancel₀ hek ?_
    rw [mul_assoc, e1, e2]
  · rw [smul_smul, div_mul_cancel₀ _ hs0.ne', h5, smul_smul, ← h5]

end UnitVec

end Sat12Mix
end RationalBilliards
