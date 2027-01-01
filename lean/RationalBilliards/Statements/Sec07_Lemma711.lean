/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec07_Lemmas78_713_714_716
import RationalBilliards.Sec10_Mixed.EarlierLabels

/-!
# Lemma 7.11 (Transport rule), with (7.5), at the positive stages

* `absF`: the actual planes `F = F_{2n-ℓ}`, `G = F_{2n-ℓ-1}` of the stage in the flat absolute
  coordinates at a marked point (tex 2459–2465, 2510–2513), `F^⊥ = P = π span(x, W)`;
* `qnorm`: the quotient norm of `F/G` for the Hodge norm at a marked point;
* `centered`: the centered measure `θ_x` on `W⁺/W = ℝ ⊕ Q`, the scalar being the pairing with a
  given representative of `F/G` (tex 2482–2486, 2532–2541);
* `Setting.lemma_7_11` (tex 2543–2551): the transport rule from time `-j` to time zero.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups Pointwise

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10
open Centered Units2 Thm18.StratumInputs Thm18.StratumInputs.CoordData Thm18.CaseMeas
  Thm18.CaseQFree Sat10Mix

section Skew

variable {dw dq : ℕ}

/-- "Dividing out free volume contributes only a scalar" (tex 2557): `sameUnitsQ_of_skew` with the
change of the coordinates named -/
theorem normalize_skew {θ : Measure (Ew dw × Tq dq)}
    (hinv : ∀ a : Ew dw, θ.map (fun z : Ew dw × Tq dq => (z.1 + a, z.2)) = θ)
    (hfin : ∀ k : ℕ, θ (Metric.closedBall (0 : Ew dw) k ×ˢ Metric.closedBall (0 : Tq dq) k) ≠ ∞)
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrt : r ≠ ∞) (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw)
    (c : ℝ) (M : (Fin dq → ℝ) ≃ₗ[ℝ] (Fin dq → ℝ)) : ∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ∞ ∧
      normalize (quotMeas (volume : Measure (Ew dw)) (r • θ.map (skewQ N₁ N₂ c M))) =
        k • (normalize (quotMeas (volume : Measure (Ew dw)) θ)).map (dilQ c M) := by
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
  refine ⟨a' * r * k * a⁻¹, ?_, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha0' hr0) hk0) (ENNReal.inv_ne_zero.2 hat)
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hat' hrt) hkt)
      (ENNReal.inv_ne_top.2 ha0)
  · rw [ha', ha, Measure.map_smul _ (measurable_dilQ c M).aemeasurable, smul_smul, smul_smul,
      smul_smul]
    congr 1
    rw [mul_assoc (a' * r * k), ENNReal.inv_mul_cancel ha0 hat, mul_one, mul_assoc]

end Skew

section Frames

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- the scalar directions of two data with the same planes: `e = w' + a e'`, `w' ∈ W` -/
def ScalRel (D D' : I.CoordData dw dq) (a : ℝ) (p : I.G.Mt) : Prop :=
  ∃ (c : ℝ) (v : Fin dw → ℝ), D.e p = c • (I.G.dev p).2 + D'.A p *ᵥ v + a • D'.e p

/-- **two coordinate data at one label with the same planes and the same frame of `Q`**: the
centered measures agree up to a factor and the change of the scalar unit, `e = w' + a e'` -/
theorem ae_zetaU_change (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (D D' : I.CoordData dw dq) (hιQ : D.ιQ = D'.ιQ)
    (hfr : ∀ᵐ p ∂(I.G.lift η), FrameRelQ D D' p) (hg : ∀ᵐ p ∂(I.G.lift η), D.Good η p)
    (hg' : ∀ᵐ p ∂(I.G.lift η), D'.Good η p) :
    ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ScalRel D D' a p ∧ ∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ∞ ∧
      D'.zetaU η p = k • (D.zetaU η p).map (dilQ a (LinearEquiv.refl ℝ (Fin dq → ℝ))) := by
  have := I7.standardBorel
  have := measurableEq_index I7
  have := I.isLocallyFiniteMeasure_lift I7 η
  have h := D.dis_spec η I7
  have h' := D'.dis_spec η I7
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
  filter_upwards [hfr, hsm, ae_leaf_null h' hG.compl hGc, hg, D.ae_zetaU_eq η hg,
    D'.ae_zetaU_eq η hg'] with p hp ⟨r, hr0, hrt, hr⟩ hn hgp hz hz'
  have hqc := qc_eq_of_frameRelQ hp
  have hM := Mm_eq_of_frameRelQ hp
  obtain ⟨⟨hF, hF', hW, hW', he, he'⟩, hQ, -⟩ := hp
  obtain ⟨N₁, N₂, a, M, ha, hch⟩ := exists_coordChangeQ D D' hF hF' hW hW' he hQ
  -- the scalar and the frame of `Q`
  obtain ⟨w', a', hwa⟩ := he
  have haa : a = a' := by
    have h1 := congrArg (fun z => z.2.1) (hch ce)
    rw [hwa, D'.Lm_Z_mulVec hF', map_add, map_smul, convL_cW, convL_ce] at h1
    simpa [dilQ_apply] using h1.symm
  have hMid : M = LinearEquiv.refl ℝ (Fin dq → ℝ) := by
    ext1 q
    have h1 := congrArg (fun z => z.2.2) (hch (CoordData.cq q))
    rw [D.Z_cq, hιQ, ← D'.Z_cq p, D'.Lm_Z_mulVec hF', convL_cq] at h1
    simpa [dilQ_apply] using h1.symm
  subst haa hMid
  refine ⟨a, ha, ⟨w' (Sum.inl ()), fun k => w' (Sum.inr k), ?_⟩, ?_⟩
  · rw [D.Z_mulVec, D'.Z_mulVec] at hwa
    have e0 : (fun k => (cW (dq := dq) w' + a • ce : IZ dw dq → ℝ) (Sum.inr (Sum.inr k))) = 0 := by
      funext k; simp [cW, ce]
    have e1 : (fun k => (ce : IZ dw dq → ℝ) (Sum.inr (Sum.inr k))) = 0 := by
      funext k; simp [ce]
    have e2 : (fun k => (ce : IZ dw dq → ℝ) (Sum.inl (Sum.inr k))) = 0 := by
      funext k; simp [ce]
    rw [e0, e1, e2] at hwa
    simpa [cW, ce] using hwa
  have hκ : (D'.dis η).2 (D'.qc p) = r • (D.dis η).2 (D.qc p) := by
    have e1 : ((D'.dis η).2 (D'.qc p)).restrict G = (D'.dis η).2 (D'.qc p) :=
      Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hn)
    rw [← e1, ← hqc]
    exact hr
  have hFm : Measurable fun p' => D.F (p, p') := D.measurable_F.comp measurable_prodMk_left
  have hθ : D'.θc η p = r • (D.θc η p).map (skewQ N₁ N₂ a (LinearEquiv.refl ℝ _)) := by
    rw [θc_eq_θk, θc_eq_θk]
    unfold θk
    have hae : (fun p' => D'.F (p, p')) =ᵐ[(D'.dis η).2 (D'.qc p)]
        (skewQ N₁ N₂ a (LinearEquiv.refl ℝ _)) ∘ fun p' => D.F (p, p') := by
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
    rw [Measure.map_congr hae, hκ, Measure.map_smul _
      ((measurable_skewQ N₁ N₂ a _).comp hFm).aemeasurable,
      ← Measure.map_map (measurable_skewQ N₁ N₂ a _) hFm]
  have hinv : ∀ b : Ew dw, (D.θc η p).map (fun z : Ew dw × Tq dq => (z.1 + b, z.2)) =
      D.θc η p := fun b => by
    have e : (fun z : Ew dw × Tq dq => (z.1 + b, z.2)) = (· + (b, 0)) :=
      funext fun z => Prod.ext rfl (add_zero _).symm
    rw [e]; exact D.flat_all η hgp b
  have hfin : ∀ k : ℕ, D.θc η p (Metric.closedBall (0 : Ew dw) k ×ˢ
      Metric.closedBall (0 : Tq dq) k) ≠ ∞ := fun k => by
    rw [closedBall_prod_same, Prod.mk_zero_zero]; exact (hgp.2.1 k).ne
  rw [hz, hz', hθ]
  exact normalize_skew hinv hfin hr0 hrt N₁ N₂ a _

/-- **the diagonal flow** (tex 2556: "The first row receives the common factor `e^j`"): the centered
measure at `a_t q` in the frames of `q` is that at `q` with both coordinates multiplied by `e^t` -/
theorem ae_zetaU_flow (D : I.CoordData dw dq) (t : ℝ) (I7 : Sec7Inputs I.G)
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η] (hg : ∀ᵐ q ∂(I.G.lift η), D.Good η q)
    (hg' : ∀ᵐ p ∂(I.G.lift (η.map fun y => SL2.aSL t • y)),
      (flowD D t).Good (η.map fun y => SL2.aSL t • y) p) :
    ∀ᵐ q ∂(I.G.lift η), ∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ∞ ∧
      (flowD D t).zetaU (η.map fun y => SL2.aSL t • y) (SL2.aSL t • q) =
        k • (D.zetaU η q).map (dilQ (Real.exp t) (LinearEquiv.smulOfNeZero ℝ (Fin dq → ℝ)
          (Real.exp t) (Real.exp_pos t).ne')) := by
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
  filter_upwards [h1, h2, hg, D.ae_zetaU_eq η hg] with q ⟨r, hr0, hrt, hr⟩ hz' hgq hz
  set M : (Fin dq → ℝ) ≃ₗ[ℝ] (Fin dq → ℝ) :=
    LinearEquiv.smulOfNeZero ℝ (Fin dq → ℝ) (Real.exp t) (Real.exp_pos t).ne'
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
  rw [hz, hz', h5]
  exact normalize_skew hinv hfin (ENNReal.inv_ne_zero.2 hrt) (ENNReal.inv_ne_top.2 hr0) _ _ _ M

end Frames

section Planes

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} (I : StratumInputs 𝔐 μ)

/-- (D) the intersection pairing of a displacement `w` with a flat absolute vector `u` -/
noncomputable def pairA (w : Fin I.G.V.dV → ℝ) (u : Fin I.G.V.N → ℝ) : ℝ :=
  I.G.V.absP w ⬝ᵥ (I.G.V.J *ᵥ u)

variable {I}

lemma pairA_add_left (w w' : Fin I.G.V.dV → ℝ) (u : Fin I.G.V.N → ℝ) :
    pairA I (w + w') u = pairA I w u + pairA I w' u := by
  simp only [pairA, map_add, add_dotProduct]

lemma pairA_smul_left (c : ℝ) (w : Fin I.G.V.dV → ℝ) (u : Fin I.G.V.N → ℝ) :
    pairA I (c • w) u = c * pairA I w u := by
  simp only [pairA, map_smul, smul_dotProduct, smul_eq_mul]

lemma pairA_add_right (w : Fin I.G.V.dV → ℝ) (u u' : Fin I.G.V.N → ℝ) :
    pairA I w (u + u') = pairA I w u + pairA I w u' := by
  simp only [pairA, Matrix.mulVec_add, dotProduct_add]

lemma pairA_smul_right (c : ℝ) (w : Fin I.G.V.dV → ℝ) (u : Fin I.G.V.N → ℝ) :
    pairA I w (c • u) = c * pairA I w u := by
  simp only [pairA, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

variable (I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)

/-- (D) the plane `W = span(y, Ê_ℓ, S(η))` of (7.2) at the marked point `p` -/
noncomputable def planeW (η : Measure (unitAreaLocus A)) (ℓ : ℕ) (p : I.G.Mt) :
    Submodule ℝ (Fin I.G.V.dV → ℝ) :=
  I.relStab η ⊔ LinearMap.range (I.relPl FI Fl ℓ p).mulVecLin

/-- (D) **the actual plane `F = F_{2n-ℓ}` of the stage `ℓ`** in the flat absolute coordinates at the
marked point `p = (x, y)`: the annihilator of `P = π span(x, W)`, by `P = F^⊥` of (7.2).  The plane
`G = F_{2n-ℓ-1}` of the stage `ℓ` is the plane `F` of the stage `ℓ + 1`. -/
def absF (η : Measure (unitAreaLocus A)) (ℓ : ℕ) (p : I.G.Mt) :
    Submodule ℝ (Fin I.G.V.N → ℝ) where
  carrier := {u | pairA I (I.G.dev p).1 u = 0 ∧ ∀ w ∈ planeW I FI Fl η ℓ p, pairA I w u = 0}
  add_mem' := fun {u u'} h h' => ⟨by rw [pairA_add_right, h.1, h'.1, add_zero],
    fun w hw => by rw [pairA_add_right, h.2 w hw, h'.2 w hw, add_zero]⟩
  zero_mem' := ⟨by simp [pairA], fun w _ => by simp [pairA]⟩
  smul_mem' := fun c u h => ⟨by rw [pairA_smul_right, h.1, mul_zero],
    fun w hw => by rw [pairA_smul_right, h.2 w hw, mul_zero]⟩

/-- (D) **the quotient norm** of the class of `f` modulo `G`, for the Hodge norm at the marked point
`p`: `inf_{u ∈ G} ‖f + u‖` -/
noncomputable def qnorm (p : I.G.Mt) (G : Submodule ℝ (Fin I.G.V.N → ℝ)) (f : Fin I.G.V.N → ℝ) :
    ℝ :=
  sInf ((fun u => Real.sqrt ((f + u) ⬝ᵥ (I.G.hodgeG p *ᵥ (f + u)))) '' (G : Set _))

variable {I}

lemma qnorm_smul_add (p : I.G.Mt) (G : Submodule ℝ (Fin I.G.V.N → ℝ)) (f : Fin I.G.V.N → ℝ)
    {c : ℝ} (hc : c ≠ 0) {g : Fin I.G.V.N → ℝ} (hg : g ∈ G) :
    qnorm I p G (c • f + g) = |c| * qnorm I p G f := by
  have hq : ∀ v : Fin I.G.V.N → ℝ, Real.sqrt ((c • v) ⬝ᵥ (I.G.hodgeG p *ᵥ (c • v))) =
      |c| * Real.sqrt (v ⬝ᵥ (I.G.hodgeG p *ᵥ v)) := fun v => by
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← abs_mul_abs_self c, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (abs_nonneg _)]
  have e : (fun u => Real.sqrt ((c • f + g + u) ⬝ᵥ (I.G.hodgeG p *ᵥ (c • f + g + u)))) ''
      (G : Set _) = |c| • ((fun u => Real.sqrt ((f + u) ⬝ᵥ (I.G.hodgeG p *ᵥ (f + u)))) ''
        (G : Set _)) := by
    ext t
    simp only [Set.mem_smul_set, Set.mem_image, smul_eq_mul]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨_, ⟨c⁻¹ • (g + u), G.smul_mem _ (G.add_mem hg hu), rfl⟩, ?_⟩
      rw [← hq, smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul, add_assoc]
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨c • u - g, G.sub_mem (G.smul_mem _ hu) hg, ?_⟩
      have e1 : c • f + g + (c • u - g) = c • f + c • u := by abel
      show Real.sqrt ((c • f + g + (c • u - g)) ⬝ᵥ _) = _
      rw [← hq, smul_add, e1]
  rw [qnorm, e, Real.sInf_smul_of_nonneg (abs_nonneg c), smul_eq_mul, qnorm]

lemma qnorm_eq_zero (p : I.G.Mt) (G : Submodule ℝ (Fin I.G.V.N → ℝ)) {f : Fin I.G.V.N → ℝ}
    (hf : f ∈ G) : qnorm I p G f = 0 := by
  refine IsLeast.csInf_eq ⟨⟨-f, G.neg_mem hf, by simp⟩, ?_⟩
  rintro _ ⟨u, -, rfl⟩
  exact Real.sqrt_nonneg _

/-- (D) **the centered measure `θ_x`** on `W⁺/W ≃ ℝ ⊕ Q` (tex 2532–2541), for the coordinate data
`D` of the label `η`: the kernel coordinate is that of the frame of `Q`, "the scalar is given by
pairing the displacement with a … representative" `f` of `F/G` (tex 2482–2484).  The measure is
defined up to a positive factor, and `D.zetaU η p` is its normalized version, in the scalar unit
`D.e p`. -/
noncomputable def centered {dw dq : ℕ} (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (p : I.G.Mt) (f : Fin I.G.V.N → ℝ) : Measure (ℝ × (Fin dq → ℝ)) :=
  (D.zetaU η p).map fun x => (x.1 * pairA I (D.e p) f, x.2)

variable {FI Fl} {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}

/-- the quotient norm is positive off `G` -/
lemma qnorm_pos (p : I.G.Mt) (G : Submodule ℝ (Fin I.G.V.N → ℝ)) {f : Fin I.G.V.N → ℝ}
    (hf : f ∉ G) : 0 < qnorm I p G f := by
  set F := I.G.hframe p
  have hu : IsUnit F.det := I.G.isUnit_det_hframe p
  set T : (Fin I.G.V.N → ℝ) →ₗ[ℝ] (Fin I.G.V.N → ℝ) := (F⁻¹).mulVecLin with hT
  have hFT : ∀ v, F *ᵥ T v = v := fun v => by
    rw [hT, mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hquad : ∀ v, v ⬝ᵥ (I.G.hodgeG p *ᵥ v) = T v ⬝ᵥ T v := fun v => by
    have h1 : ∀ x, (F *ᵥ T v) ⬝ᵥ x = T v ⬝ᵥ (F.transpose *ᵥ x) := fun x => by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    conv_lhs => rw [← hFT v]
    rw [h1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, I.G.hframe_orth p, Matrix.one_mulVec]
  have hle : ∀ c : Fin I.G.V.N → ℝ, ‖c‖ ≤ Real.sqrt (c ⬝ᵥ c) := fun c => by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_mul_self_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => c i * c i)
      (fun i _ => mul_self_nonneg (c i)) (Finset.mem_univ i))
  have hcl : IsClosed (G.map T : Set (Fin I.G.V.N → ℝ)) := Submodule.isClosed_of_finiteDimensional _
  have hnot : T f ∉ (G.map T : Set (Fin I.G.V.N → ℝ)) := by
    rintro ⟨u, hu', hfu⟩
    refine hf ?_
    rw [← hFT f, ← hfu, hFT u]
    exact hu'
  have hd : 0 < Metric.infDist (T f) (G.map T : Set (Fin I.G.V.N → ℝ)) :=
    (hcl.notMem_iff_infDist_pos ⟨0, (G.map T).zero_mem⟩).1 hnot
  refine hd.trans_le (le_csInf ⟨_, 0, G.zero_mem, rfl⟩ ?_)
  rintro _ ⟨u, hu', rfl⟩
  have h2 := Metric.infDist_le_dist_of_mem (x := T f)
    (show T (-u) ∈ (G.map T : Set (Fin I.G.V.N → ℝ)) from ⟨-u, G.neg_mem hu', rfl⟩)
  rw [dist_eq_norm, ← map_sub, sub_neg_eq_add] at h2
  show _ ≤ Real.sqrt ((f + u) ⬝ᵥ (I.G.hodgeG p *ᵥ (f + u)))
  rw [hquad]
  exact h2.trans (hle _)

/-- `F ≠ G` at a good point (`E_ℓ ≠ E_{ℓ+1}` and `F/G` is dual to `E_{ℓ+1}/E_ℓ`, tex 2483) -/
lemma exists_mem_absF_notMem (η : Measure (unitAreaLocus A)) {ℓ : ℕ} (hℓ : ℓ + 1 ≤ I.G.V.N - 2)
    {q : I.G.Mt} (hq : I.G.pr q ∈ I.G.good) :
    ∃ f ∈ absF I FI Fl η ℓ q, f ∉ absF I FI Fl η (ℓ + 1) q := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  by_contra hcon
  push Not at hcon
  have hπS : ∀ v ∈ I.relStab η, I.G.V.absP v = 0 := fun v hv => I.relStab_le_K η hv
  -- the absolute planes would be equal
  have hsub : ∀ w ∈ LinearMap.range (I.relPl FI Fl (ℓ + 1) q).mulVecLin,
      I.G.V.absP w ∈ ((Submodule.span ℝ {(I.G.dev q).1}) ⊔
        LinearMap.range (I.relPl FI Fl ℓ q).mulVecLin).map I.G.V.absP := by
    intro w hw
    by_contra hnot
    obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
    set c : Fin I.G.V.N → ℝ := fun i => φ (Pi.single i 1) with hc
    have hφc : ∀ v, φ v = v ⬝ᵥ c := fun v => by
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (Pi.single i (v i) : Fin I.G.V.N → ℝ) = v i • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul]
    have hJJ : I.G.V.J * I.G.V.J.transpose = 1 := mul_eq_one_comm.1 I.G.V.J_orth
    have hpair : ∀ v, pairA I v (I.G.V.J.transpose *ᵥ c) = φ (I.G.V.absP v) := fun v => by
      rw [pairA, Matrix.mulVec_mulVec, hJJ, Matrix.one_mulVec, hφc]
    refine hφ ?_
    rw [← hpair]
    refine (hcon (I.G.V.J.transpose *ᵥ c) ⟨?_, fun v hv => ?_⟩).2 w (Submodule.mem_sup_right hw)
    · rw [hpair]
      exact hker ⟨_, Submodule.mem_sup_left (Submodule.mem_span_singleton_self _), rfl⟩
    · rw [hpair]
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
      rw [map_add, hπS a ha, zero_add]
      exact hker ⟨_, Submodule.mem_sup_right hb, rfl⟩
  have hsub' : LinearMap.range (I.G.V.absP ∘ₗ (I.relPl FI Fl (ℓ + 1) q).mulVecLin) ≤
      LinearMap.range (I.G.V.absP ∘ₗ (I.relPl FI Fl ℓ q).mulVecLin) := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨v, hv, hvc⟩ := hsub _ ⟨c, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
    have hy : ∀ j, ∀ w ∈ LinearMap.range (I.relPl FI Fl j q).mulVecLin,
        I.G.V.Ωf w (I.G.dev q).2 = 0 := fun j w hw =>
      CanonPlanes.omega_y_of_mem FI Fl hq j (Submodule.mem_sup_right hw)
    have h1 := hy _ _ ⟨c, rfl⟩
    rw [VModel.Ωf_apply, ← hvc, ← VModel.Ωf_apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, I.G.dev_area, hy ℓ b hb, add_zero, smul_eq_mul, mul_one] at h1
    obtain ⟨d, rfl⟩ := hb
    exact ⟨d, by rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hvc, h1, zero_smul, zero_add]⟩
  have hinj : Function.Injective (I.G.V.absP ∘ₗ (I.relPl FI Fl (ℓ + 1) q).mulVecLin) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun c hc => I.relPl_absP_injective FI Fl (ℓ + 1) hℓ hq c hc
  have h1 := Submodule.finrank_mono hsub'
  rw [LinearMap.finrank_range_of_inj hinj] at h1
  have h2 := LinearMap.finrank_range_le (I.G.V.absP ∘ₗ (I.relPl FI Fl ℓ q).mulVecLin)
  simp only [Module.finrank_fin_fun] at h1 h2
  omega

/-- a vector of `F` outside `G` gives a unit representative of `F/G` -/
lemma exists_unitRep (p : I.G.Mt) {F G : Submodule ℝ (Fin I.G.V.N → ℝ)}
    (h : ∃ f ∈ F, f ∉ G) : ∃ f ∈ F, qnorm I p G f = 1 := by
  obtain ⟨f, hf, hfG⟩ := h
  have hpos := qnorm_pos p G hfG
  refine ⟨(qnorm I p G f)⁻¹ • f, F.smul_mem _ hf, ?_⟩
  have := qnorm_smul_add p G f (inv_ne_zero hpos.ne') G.zero_mem
  rw [add_zero, abs_of_pos (inv_pos.2 hpos), inv_mul_cancel₀ hpos.ne'] at this
  exact this

/-- the assertion of Lemma 7.11 at one marked point `q` over the earlier label `ζ`, for the time
`t`: `p = a_t q`, `F, G` the planes at `q`, `f, f'` unit representatives at the two ends -/
theorem transport_rule (I7 : Sec7Inputs I.G) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1)) (t : ℝ)
    (ζ : Measure (unitAreaLocus A)) [IsFiniteMeasure ζ]
    (hRη : ∀ᵐ x ∂ζ, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hRη' : ∀ᵐ x ∂(ζ.map fun y => SL2.aSL t • y), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcη : ∀ᵐ x ∂ζ, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hcη' : ∀ᵐ x ∂(ζ.map fun y => SL2.aSL t • y), ∀ p : I.G.Mt, I.G.pr p = x →
      I.G.comp p ∈ I.G.completeC) {s ℓ : ℕ} (hs : Module.finrank ℝ (I.relStab ζ) = s)
    (hℓ : ℓ < (I.G.V.N - 2) / 2) {D₀ D₁ : I.CoordData (s + ℓ) (I.G.V.r - s)}
    (hD₀ : I.PosData FI Kc Γm Γp Fl s ℓ ζ D₀)
    (hD₁ : I.PosData FI Kc Γm Γp Fl s ℓ (ζ.map fun y => SL2.aSL t • y) D₁)
    (hsec : I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ ζ) ζ) :
    ∀ᵐ q ∂(I.G.lift ζ),
      (∀ i, i ≤ (I.G.V.N - 2) / 2 → absF I FI Fl (ζ.map fun y => SL2.aSL t • y) i (SL2.aSL t • q) =
        absF I FI Fl ζ i q) ∧
      (∃ f ∈ absF I FI Fl ζ ℓ q, f ∉ absF I FI Fl ζ (ℓ + 1) q) ∧
      ∀ f ∈ absF I FI Fl ζ ℓ q, ∀ f' ∈ absF I FI Fl ζ ℓ q,
        qnorm I q (absF I FI Fl ζ (ℓ + 1) q) f = 1 →
        qnorm I (SL2.aSL t • q) (absF I FI Fl ζ (ℓ + 1) q) f' = 1 →
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          f' - (σ * (qnorm I (SL2.aSL t • q) (absF I FI Fl ζ (ℓ + 1) q) f)⁻¹) • f ∈
            absF I FI Fl ζ (ℓ + 1) q ∧
          ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧
            centered D₁ (ζ.map fun y => SL2.aSL t • y) (SL2.aSL t • q) f' =
              r • (centered D₀ ζ q f).map fun x =>
                (σ * Real.exp t * (qnorm I (SL2.aSL t • q) (absF I FI Fl ζ (ℓ + 1) q) f)⁻¹ * x.1,
                  Real.exp t • x.2) := by
  have hfin' : IsFiniteMeasure (ζ.map fun y : unitAreaLocus A => SL2.aSL t • y) := inferInstance
  have hS' := FlagFlow.relStab_map_aSL I t ζ
  have hs' : Module.finrank ℝ (I.relStab (ζ.map fun y => SL2.aSL t • y)) = s := by
    rw [hS']; exact hs
  have hR := FlagFlow.hR_of_hRd I hRd
  have hQ₀ := posDataQ_of_posData FI Fl Kc Γm Γp hs hD₀
  have hQ₁ := posDataQ_of_posData FI Fl Kc Γm Γp hs' hD₁
  have hQt := posDataQ_flowD t FI Fl Kc Γm Γp I7 hRd hgap ζ hRη hRη' hs hℓ hQ₀
  have hsec' := FlagFlow.secAt_gWpos_map_aSL I7 hRd hgap hℓ.le ζ t hRη hRη' hsec
  have hg₀ := ae_good_posQ FI Fl Kc Γm Γp I7 hR hgap ζ hRη hcη hs hℓ hQ₀ hsec
  have hgt := ae_good_posQ FI Fl Kc Γm Γp I7 hR hgap _ hRη' hcη' hs' hℓ hQt hsec'
  have hg₁ := ae_good_posQ FI Fl Kc Γm Γp I7 hR hgap _ hRη' hcη' hs' hℓ hQ₁ hsec'
  have hbase : ∀ᵐ p ∂(I.G.lift (ζ.map fun y => SL2.aSL t • y)), I.BaseGood FI Fl (I.G.pr p) :=
    I.ae_lift_of_ae _ (hRη'.mono fun x hx p hp => hp ▸ hx.1)
  have hfr := ae_frameRelQ_pos FI Fl Kc Γm Γp hℓ hs' hQt hQ₁ hbase
  have hιQ : (flowD D₀ t).ιQ = D₁.ιQ := by
    show D₀.ιQ = D₁.ιQ
    rw [hD₀.1, hD₁.1]
    unfold StratumInputs.ιQr StratumInputs.ιQmat
    rw [dite_eq_left hs, dite_eq_left hs']
    congr 2
    funext M
    rw [hS']
  have hA := ae_zetaU_change I7 _ (flowD D₀ t) D₁ hιQ hfr hgt hg₁
  have hB := ae_zetaU_flow D₀ t I7 ζ hg₀ hgt
  have hG' : ∀ᵐ p ∂(I.G.lift (ζ.map fun y => SL2.aSL t • y)),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) (I.G.pr p) :=
    I.ae_lift_of_ae _ (hRη'.mono fun x hx p hp => hp ▸ hx)
  have hG : ∀ᵐ q ∂(I.G.lift ζ), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) (I.G.pr q) :=
    I.ae_lift_of_ae _ (hRη.mono fun x hx p hp => hp ▸ hx)
  have hP₁ := hQ₁.2
  unfold StratumInputs.CoordProps at hP₁
  rw [ae_lift_map_aSL_iff] at hA hG' hP₁
  filter_upwards [hA, hB, hG', hG, hQ₀.2, hP₁] with q ⟨a, ha, ⟨c₀, v₀, he⟩, k, hk0, hkt, hk⟩
    ⟨k', hk0', hkt', hk'⟩ hpg hqg ⟨⟨hA1, hA2, hA3, he1, he2⟩, _⟩ ⟨⟨hB1, _, _, _, _⟩, _⟩
  set p := SL2.aSL t • q with hp
  have hq5 : I.Good57 FI Fl Kc Γm Γp q := hqg.2 q rfl
  have hp5 : I.Good57 FI Fl Kc Γm Γp p := hpg.2 p rfl
  -- the planes do not move
  have hW : ∀ i, i ≤ (I.G.V.N - 2) / 2 →
      planeW I FI Fl (ζ.map fun y => SL2.aSL t • y) i p = planeW I FI Fl ζ i q := fun i hi => by
    rw [planeW, planeW, hS', FlagFlow.range_relPl_eq_of_diag I hRd hgap hi t hq5 hp5
      (by rw [hp, aSL_neg_smul_smul])]
  have hx : (I.G.dev p).1 = Real.exp t • (I.G.dev q).1 := by rw [hp, I.G.dev_aSL]
  have hFe : ∀ i, i ≤ (I.G.V.N - 2) / 2 →
      absF I FI Fl (ζ.map fun y => SL2.aSL t • y) i p = absF I FI Fl ζ i q := fun i hi => by
    ext u
    show (pairA I (I.G.dev p).1 u = 0 ∧ ∀ w ∈ planeW I FI Fl _ i p, _) ↔
      (pairA I (I.G.dev q).1 u = 0 ∧ ∀ w ∈ planeW I FI Fl _ i q, _)
    rw [hW i hi, hx, pairA_smul_left, mul_eq_zero, or_iff_right (Real.exp_pos t).ne']
  refine ⟨hFe, exists_mem_absF_notMem ζ (by omega) hqg.1.1, fun f hf f' hf' hn hn' => ?_⟩
  set G := absF I FI Fl ζ (ℓ + 1) q with hGd
  rw [I.range_WposF FI Fl hs] at hA1 he2
  rw [I.range_WposF FI Fl hs'] at hB1
  -- a vector of `F` that does not pair with `e` is in `G`
  have hker : ∀ u ∈ absF I FI Fl ζ ℓ q, pairA I (D₀.e q) u = 0 → u ∈ G := by
    intro u hu h0
    have hgW := I.gramDet_WposF_pos FI Fl hs (ℓ := ℓ + 1) (by omega) hqg.1.1
    have hy : (I.G.dev q).2 ∈ planeW I FI Fl ζ ℓ q := by
      rw [planeW, StratumInputs.relPl, CD2.range_snocCol]
      exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    have hle : planeW I FI Fl ζ ℓ q ≤
        LinearMap.range (I.WposF FI Fl ζ s (ℓ + 1) q).mulVecLin := by
      rw [I.range_WposF FI Fl hs]
      exact sup_le_sup_left (I.range_relPl_le FI Fl hqg.1.2.1 hℓ) _
    refine ⟨hu.1, fun w hw => ?_⟩
    obtain ⟨b, v, d, rfl⟩ := RelPlanes.exists_coeffs_of_dim hgW (I.dev_snd_ne_zero q) hy hA1 hA2
      hA3 he2 hle he1 w (by rw [I.range_WposF FI Fl hs]; exact hw)
    rw [pairA_add_left, pairA_add_left, pairA_smul_left, pairA_smul_left, hu.2 _ hy,
      hu.2 _ (hA1 v), h0, mul_zero, mul_zero, add_zero, add_zero]
  have hef : pairA I (D₀.e q) f ≠ 0 := fun h0 => by
    rw [qnorm_eq_zero q G (hker f hf h0)] at hn
    exact zero_ne_one hn
  set c := pairA I (D₀.e q) f' / pairA I (D₀.e q) f with hc
  have hcf : pairA I (D₀.e q) f' = c * pairA I (D₀.e q) f := by rw [hc]; field_simp
  have hgG : f' - c • f ∈ G := by
    refine hker _ (Submodule.sub_mem _ hf' (Submodule.smul_mem _ _ hf)) ?_
    rw [sub_eq_add_neg, ← neg_smul, pairA_add_right, pairA_smul_right, hcf]; ring
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul, sub_zero] at hgG
    rw [qnorm_eq_zero p G hgG] at hn'
    exact zero_ne_one hn'
  set b := qnorm I p G f with hb
  have hcb : |c| * b = 1 := by
    rw [← hn', hb, ← qnorm_smul_add p G f hc0 hgG]
    congr 1; abel
  have hb0 : b ≠ 0 := fun h0 => by rw [h0, mul_zero] at hcb; exact zero_ne_one hcb
  have hcb' : |c| = b⁻¹ := eq_inv_of_mul_eq_one_left hcb
  obtain ⟨σ, hσ, hcσ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ c = σ * b⁻¹ := by
    rcases abs_choice c with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul, ← hcb', h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [← hcb', h]; ring⟩
  refine ⟨σ, hσ, by rw [← hcσ]; exact hgG, k * k', mul_ne_zero hk0 hk0',
    ENNReal.mul_ne_top hkt hkt', ?_⟩
  -- the scalar units
  have hee : (flowD D₀ t).e p = D₀.e q := by simp only [flowD, hp, aSL_neg_smul_smul]
  have hf'p : f' ∈ absF I FI Fl (ζ.map fun y => SL2.aSL t • y) ℓ p := by rw [hFe ℓ hℓ.le]; exact hf'
  have hyp : (I.G.dev p).2 ∈ planeW I FI Fl (ζ.map fun y => SL2.aSL t • y) ℓ p := by
    rw [planeW, StratumInputs.relPl, CD2.range_snocCol]
    exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hae : pairA I (D₀.e q) f' = a * pairA I (D₁.e p) f' := by
    rw [← hee, he, pairA_add_left, pairA_add_left, pairA_smul_left, pairA_smul_left,
      hf'p.2 _ hyp, hf'p.2 _ (hB1 v₀), mul_zero, zero_add, zero_add]
  rw [centered, centered, hk, hk']
  have m1 : ∀ u : ℝ, Measurable fun x : ℝ × (Fin (I.G.V.r - s) → ℝ) => (x.1 * u, x.2) := fun u => by
    fun_prop
  have m2 : ∀ u w : ℝ, Measurable fun x : ℝ × (Fin (I.G.V.r - s) → ℝ) => (u * x.1, w • x.2) :=
    fun u w => by fun_prop
  rw [Measure.map_smul _ (measurable_dilQ _ _).aemeasurable, smul_smul,
    Measure.map_smul _ (m1 _).aemeasurable, Measure.map_map (measurable_dilQ _ _)
      (measurable_dilQ _ _), Measure.map_map (m1 _) ((measurable_dilQ _ _).comp
      (measurable_dilQ _ _)), Measure.map_map (m2 _ _) (m1 _)]
  congr 2
  funext x
  simp only [Function.comp_apply, dilQ_apply, LinearEquiv.refl_apply,
    LinearEquiv.smulOfNeZero_apply]
  refine Prod.ext ?_ rfl
  show a * (Real.exp t * x.1) * pairA I (D₁.e p) f' =
    σ * Real.exp t * b⁻¹ * (x.1 * pairA I (D₀.e q) f)
  calc _ = Real.exp t * x.1 * (a * pairA I (D₁.e p) f') := by ring
    _ = Real.exp t * x.1 * (c * pairA I (D₀.e q) f) := by rw [← hae, hcf]
    _ = _ := by rw [hcσ]; ring

end Planes

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {ν : Measure (unitAreaLocus S.P.A)}

namespace StageData

variable (D : S.StageData ν)

/-- (D) the plane `F = F_{2n-ℓ}` of the positive stage `ℓ` at the marked point `p`, in the flat
absolute coordinates (`absF`); `G` is `D.planeF (ℓ + 1) η p` -/
noncomputable def planeF (ℓ : ℕ) (η : Measure (unitAreaLocus S.P.A)) (p : S.I.G.Mt) :
    Submodule ℝ (Fin S.I.G.V.N → ℝ) := absF S.I S.FI D.Fl η ℓ p

/-- (D) "**a unit representative of `F/G`**" (tex 2482–2483) at the marked point `p` over the label
`η`: a vector of `F` whose class has Hodge quotient norm one -/
def IsUnitRep (ℓ : ℕ) (η : Measure (unitAreaLocus S.P.A)) (p : S.I.G.Mt)
    (f : Fin S.I.G.V.N → ℝ) : Prop :=
  f ∈ D.planeF ℓ η p ∧ qnorm S.I p (D.planeF (ℓ + 1) η p) f = 1

/-- (D) the centered measure at `p` of the label `η` at the positive stage `ℓ`, the scalar being the
pairing with `f` (`centered`); `s = dim S(η)` is written as a parameter, so that the measures of two
labels with one `s` are on the same space `ℝ × ℝ^{r-s}` -/
noncomputable def theta (s ℓ : ℕ) (η : Measure (unitAreaLocus S.P.A)) (p : S.I.G.Mt)
    (f : Fin S.I.G.V.N → ℝ) : Measure (ℝ × (Fin (S.I.G.V.r - s) → ℝ)) :=
  centered (S.I.Dpos S.FI Kc (Γm S.I) (Γp S.I) D.Fl s ℓ η) η p f

end StageData

/-- **Lemma 7.11 (Transport rule)** (tex 2543–2551), with **(7.5)**, at the positive stages: "A
transport from time `-j` to time zero changes the scalar and the kernel coordinates of (7.3)
respectively by `(t, z) ↦ (± e^j b_j⁻¹ t, e^j z)`, and the centered measures are transported
accordingly, up to a scalar. This holds also in charts whose norms on `F/G` depend on the actual
center."

For almost every label `η` of `ν`, every positive stage `0 ≤ ℓ < n` at which `η` has section volume
(without it there is no centered measure) and every `j`, let `η_j = (a_{-j})_* η` be the label at
the time `-j`.  For almost every marked point `q` over `η_j`, with `p = a_j q` the end of its lifted
path:

* the planes `F, G` at the two ends are the same (flat transport is the identity in the marked
  coordinates);
* `F/G` has unit representatives at both ends, and for all unit representatives `f` of `F/G` at `q`
  and `f'` at `p`, in the Hodge norms at `q` and `p`, with `b_j = ‖F_j/G_j → F_Y/G_Y‖ = ‖f‖_p`
  (written out as `qnorm`), there is a sign `σ` with `f' = σ b_j⁻¹ f` modulo `G` ("the terminal unit
  pulls back to a representative with quotient norm `b_j⁻¹`"), and `θ_p = r · (σ e^j b_j⁻¹ t, e^j
  z)_* θ_q`, `0 < r < ∞`, where the scalar coordinates of `θ_p`, `θ_q` are the pairings with `f'`,
  `f`.

Differences.  `F` and `G` are defined as the annihilators of `π span(x, W)`, by `P = F^⊥` in (7.2).
The two ends are the ends of one path in the marked cover; the change of the lift of the terminal
point by a deck map is `StageData.GoodLabel.sameUnits_pos`.  `b_j` is written out as a
quotient norm of `f`; it is the `b_j` of Lemma 8.3 (`StageData.b`) by `bT_mul_qnorm`.  This is the
part at the positive stages; the full lemma, with `StageData.b` and with the negative stages, where
`Q = 0` and only the scalar occurs, is `Setting.lemma_7_11_all`
(`Statements/Sec07_Lemma711_AllStages`). -/
theorem lemma_7_11 (h : S.Initial ν) (D : S.StageData ν) :
    ∀ᵐ z ∂ν, ∀ ℓ < D.n, D.SecPos ℓ (D.lab z) → ∀ j : ℕ,
      ∀ᵐ q ∂(S.I.G.lift ((D.lab z).map fun y => SL2.aSL (-(j : ℝ)) • y)),
        (∀ i ≤ D.n, D.planeF i (D.lab z) (SL2.aSL (j : ℝ) • q) =
          D.planeF i ((D.lab z).map fun y => SL2.aSL (-(j : ℝ)) • y) q) ∧
        (∃ f, D.IsUnitRep ℓ ((D.lab z).map fun y => SL2.aSL (-(j : ℝ)) • y) q f) ∧
        (∃ f', D.IsUnitRep ℓ (D.lab z) (SL2.aSL (j : ℝ) • q) f') ∧
        ∀ f f' : Fin S.I.G.V.N → ℝ,
          D.IsUnitRep ℓ ((D.lab z).map fun y => SL2.aSL (-(j : ℝ)) • y) q f →
          D.IsUnitRep ℓ (D.lab z) (SL2.aSL (j : ℝ) • q) f' →
          ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
            f' - (σ * (qnorm S.I (SL2.aSL (j : ℝ) • q)
              (D.planeF (ℓ + 1) (D.lab z) (SL2.aSL (j : ℝ) • q)) f)⁻¹) • f ∈
                D.planeF (ℓ + 1) (D.lab z) (SL2.aSL (j : ℝ) • q) ∧
            ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧
              D.theta (D.dimStab (D.lab z)) ℓ (D.lab z) (SL2.aSL (j : ℝ) • q) f' =
                r • (D.theta (D.dimStab (D.lab z)) ℓ
                  ((D.lab z).map fun y => SL2.aSL (-(j : ℝ)) • y) q f).map fun x =>
                    (σ * Real.exp j * (qnorm S.I (SL2.aSL (j : ℝ) • q)
                      (D.planeF (ℓ + 1) (D.lab z) (SL2.aSL (j : ℝ) • q)) f)⁻¹ * x.1,
                      Real.exp j • x.2) := by
  have := h.prob
  have := S.isProb
  have hbind := (labelData_of_isLabelling ν h.uInv D.lab D.isLab).bind
  have hrd : ∀ᵐ z ∂ν, ∀ j : ℕ, ∀ᵐ x ∂(D.lab z),
      S.I.RdGood S.FI D.Fl (S.I.Gd57 S.FI Kc (Γm S.I) (Γp S.I) D.Fl) (SL2.aSL (-(j : ℝ)) • x) :=
    ae_all_iff.2 fun j => ae_ae_of_bind ν D.lab D.isLab.1 hbind
      (ae_of_ae_map (continuous_const_smul _).measurable.aemeasurable (D.flag.2.2 j))
  filter_upwards [StageData.ae_goodLabel h D, hrd] with z H hz ℓ hℓ hsec j
  have := H.prob
  set η := D.lab z with hη
  set ζ := η.map fun y : unitAreaLocus S.P.A => SL2.aSL (-(j : ℝ)) • y with hζ
  have hfin : IsFiniteMeasure ζ := inferInstance
  have hme : MeasurableEmbedding fun y : unitAreaLocus S.P.A => SL2.aSL (-(j : ℝ)) • y :=
    (Homeomorph.smul (SL2.aSL (-(j : ℝ)))).measurableEmbedding
  have hback : (ζ.map fun y : unitAreaLocus S.P.A => SL2.aSL (j : ℝ) • y) = η := by
    rw [hζ, Measure.map_map (continuous_const_smul _).measurable
      (continuous_const_smul _).measurable]
    have e : ((fun y : unitAreaLocus S.P.A => SL2.aSL (j : ℝ) • y) ∘
        fun y => SL2.aSL (-(j : ℝ)) • y) = id := funext fun y => by
      simp only [Function.comp_apply, id, smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero,
        one_smul]
    rw [e, Measure.map_id]
  have hRζ : ∀ᵐ x ∂ζ, S.I.RdGood S.FI D.Fl (S.I.Gd57 S.FI Kc (Γm S.I) (Γp S.I) D.Fl) x :=
    hme.ae_map_iff.2 (hz j)
  have hcζ : ∀ᵐ x ∂ζ, ∀ p : S.I.G.Mt, S.I.G.pr p = x → S.I.G.comp p ∈ S.I.G.completeC := by
    refine hme.ae_map_iff.2 (H.compl.mono fun x hx p hp => ?_)
    have h1 := hx (SL2.aSL (j : ℝ) • p) (by
      rw [S.I.G.pr_smul, hp, smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul])
    have h2 := S.I.G.complete_τa (-(j : ℝ)) _ h1
    rwa [← S.I.G.comp_a, aSL_neg_smul_smul] at h2
  have hsζ : Module.finrank ℝ (S.I.relStab ζ) = D.dimStab η := by
    rw [hζ, FlagFlow.relStab_map_aSL]
  have hRη' := H.rd
  have hcη' := H.compl
  have hRd := Sat6.diagCharts S.I S.i7 S.FI S.deckPerm D.Fl Kc (Kc_spec (g := g) (κ := κ)).1
    (Kc_spec (g := g) (κ := κ)).2 (Γm S.I) (Γp S.I)
  have hsecζ : S.I.SecAt (S.I.gWpos S.FI D.Fl (S.I.Gd57 S.FI Kc (Γm S.I) (Γp S.I) D.Fl) ℓ ζ) ζ :=
    FlagFlow.secAt_gWpos_map_aSL S.i7 hRd (gap_Γ S.I) hℓ.le η (-(j : ℝ)) H.rd hRζ hsec
  have hD₀ := S.I.Dpos_spec S.FI Kc (Γm S.I) (Γp S.I) (S.I.posData_exists S.i7 D.Fl D.flag.1.1
    D.hR57 (gap_Γ S.I) ζ hRζ hsζ hℓ)
  have hD₁ := S.I.Dpos_spec S.FI Kc (Γm S.I) (Γp S.I) (H.posData hℓ)
  have key := transport_rule (I := S.I) (FI := S.FI) (Fl := D.Fl) S.i7 hRd (gap_Γ S.I) (j : ℝ) ζ hRζ
    (by rw [hback]; exact hRη') hcζ (by rw [hback]; exact hcη') hsζ hℓ hD₀
    (by rw [hback]; exact hD₁) hsecζ
  rw [hback] at key
  filter_upwards [key] with q ⟨hF, hne, hq⟩
  have e1 : D.planeF (ℓ + 1) η (SL2.aSL (j : ℝ) • q) = absF S.I S.FI D.Fl ζ (ℓ + 1) q :=
    hF (ℓ + 1) hℓ
  have e0 : D.planeF ℓ η (SL2.aSL (j : ℝ) • q) = absF S.I S.FI D.Fl ζ ℓ q := hF ℓ hℓ.le
  refine ⟨hF, exists_unitRep q hne, by
    unfold StageData.IsUnitRep; rw [e0, e1]; exact exists_unitRep _ hne, fun f f' hf hf' => ?_⟩
  obtain ⟨h1, h2⟩ := hf'
  rw [e0] at h1
  rw [e1] at h2 ⊢
  exact hq f hf.1 f' h1 hf.2 h2

end Setting

end Sat21
end RationalBilliards
