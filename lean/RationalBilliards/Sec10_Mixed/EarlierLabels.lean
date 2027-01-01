/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.CanonicalPlanesOfStages

/-!
# The mixed case at the earlier labels

"At earlier integer times the same identity follows by the linear push-forward on each coset" (tex
2609–2610). If a label is in the stage set of the mixed case, so is its image under `a_t`
(`Sat10Mix.mixedStage_map_aSL`); the coordinate data are carried by the flow (`flowD`,
`posDataQ_flowD`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix

namespace RationalBilliards
namespace Sat10Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Centered Units2 CaseQFree CaseMeas
  CoordData

section Disint

variable {Y B : Type*} [MeasurableSpace Y] [MeasurableSpace B] {m : Measure Y} {π π' : Y → B}
  {β : Measure B} {κ : B → Measure Y}

/-- the image of a disintegration under a map that carries the fibres of `π` to those of `π'` -/
theorem disint_map (h : IsFiberDisintegration m π β κ) {T : Y → Y} (hT : Measurable T) (φ : B ≃ᵐ B)
    (hπ' : Measurable π') (hTφ : ∀ x, π' (T x) = φ (π x)) :
    IsFiberDisintegration (m.map T) π' (β.map φ) (fun c => (κ (φ.symm c)).map T) := by
  refine ⟨hπ', fun E hE => ?_, fun E hE => ?_, fun c E hE hc => ?_⟩
  · simp_rw [Measure.map_apply hT hE]
    exact (h.measurable_leaf _ (hT hE)).comp φ.symm.measurable
  · rw [Measure.map_apply hT hE, h.measure_eq _ (hT hE), lintegral_map_equiv]
    simp_rw [Measure.map_apply hT hE, MeasurableEquiv.symm_apply_apply]
  · rw [Measure.map_apply hT (hπ' hE)]
    have e : T ⁻¹' (π' ⁻¹' E) = π ⁻¹' (φ ⁻¹' E) := by
      ext x; simp only [mem_preimage, hTφ]
    rw [e]
    refine h.fiber _ _ (φ.measurable hE) fun hc' => hc ?_
    rwa [mem_preimage, MeasurableEquiv.apply_symm_apply] at hc'

end Disint

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

lemma aSL_neg_smul_smul (t : ℝ) (q : I.G.Mt) : SL2.aSL (-t) • SL2.aSL t • q = q := by
  rw [← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]

lemma measurable_aSL_smul (t : ℝ) : Measurable fun q : I.G.Mt => SL2.aSL t • q :=
  I.G.act_cont.measurable.comp (measurable_const.prodMk measurable_id)

/-- **The coordinate data carried by the diagonal flow**: at `p` the frames of `a_{-t} p`.  Flat
transport is the identity in the marked cohomology, so only the second row in the frame changes (by
a scale). -/
noncomputable def flowD (D : I.CoordData dw dq) (t : ℝ) : I.CoordData dw dq where
  A p := D.A (SL2.aSL (-t) • p)
  e p := D.e (SL2.aSL (-t) • p)
  ιQ := D.ιQ
  measurable_A := D.measurable_A.comp (measurable_aSL_smul (-t))
  measurable_e := D.measurable_e.comp (measurable_aSL_smul (-t))
  const_A p p' h := D.const_A _ _ (by rw [I.G.comp_a, I.G.comp_a, h])
  const_e p p' h := D.const_e _ _ (by rw [I.G.comp_a, I.G.comp_a, h])

variable (D : I.CoordData dw dq) (t : ℝ)

/-- the change of the coordinates: the second row is scaled by `e^{-t}` -/
noncomputable def flowS (dw dq : ℕ) (t : ℝ) : Matrix (IZ dw dq) (IZ dw dq) ℝ :=
  Matrix.diagonal (Sum.elim (Sum.elim (fun _ => Real.exp (-t)) fun _ => 1) fun _ => 1)

lemma flowS_mul (t : ℝ) : flowS dw dq (-t) * flowS dw dq t = 1 := by
  rw [flowS, flowS, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rcases i with (u | k) | j
  · simp only [Sum.elim_inl, ← Real.exp_add]; simp
  · simp
  · simp

lemma isUnit_flowS : IsUnit (flowS dw dq t).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one_right _ (flowS_mul t))

lemma flowS_inv : (flowS dw dq t)⁻¹ = flowS dw dq (-t) :=
  Matrix.inv_eq_left_inv (flowS_mul t)

lemma flowS_transpose : (flowS dw dq t)ᵀ = flowS dw dq t := Matrix.diagonal_transpose _

lemma flowD_Z (q : I.G.Mt) : (flowD D t).Z (SL2.aSL t • q) = D.Z q * flowS dw dq t := by
  ext i j
  rw [flowS, Matrix.mul_diagonal]
  rcases j with (u | k) | (u | k)
  · simp only [CoordData.Z, Matrix.of_apply, Sum.elim_inl, I.G.dev_aSL, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [CoordData.Z, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, flowD, aSL_neg_smul_smul,
    mul_one]
  · simp only [CoordData.Z, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, flowD, aSL_neg_smul_smul,
    mul_one]
  · simp only [CoordData.Z, Matrix.of_apply, Sum.elim_inr, flowD, mul_one]

lemma flowD_Lm (q : I.G.Mt) : (flowD D t).Lm (SL2.aSL t • q) = flowS dw dq (-t) * D.Lm q := by
  have hS := isUnit_flowS (dw := dw) (dq := dq) t
  rw [CoordData.Lm, flowD_Z, CoordData.Lm, Matrix.transpose_mul, flowS_transpose]
  have e : flowS dw dq t * (D.Z q)ᵀ * (D.Z q * flowS dw dq t) =
      flowS dw dq t * ((D.Z q)ᵀ * D.Z q) * flowS dw dq t := by
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, flowS_inv]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (flowS dw dq (-t)) (flowS dw dq t), flowS_mul, Matrix.one_mul]

lemma flowD_Mm (q : I.G.Mt) : (flowD D t).Mm (SL2.aSL t • q) = D.Mm q := by
  have h : flowS dw dq t * flowS dw dq (-t) = 1 := by
    simpa using flowS_mul (dw := dw) (dq := dq) (-t)
  rw [CoordData.Mm, CoordData.Mm, flowD_Z, flowD_Lm, Matrix.mul_assoc, ← Matrix.mul_assoc
    (flowS dw dq t), h,
    Matrix.one_mul]

/-- the flow on the indices of the larger cosets -/
noncomputable def flowB (I : StratumInputs 𝔐 μ) (t : ℝ) :
    I.G.Cmp × (Fin I.G.V.dV → ℝ) ≃ᵐ I.G.Cmp × (Fin I.G.V.dV → ℝ) :=
  MeasurableEquiv.prodCongr (I.G.τa t) (MeasurableEquiv.smul₀ (Real.exp t) (Real.exp_pos t).ne')

lemma flowD_qc (q : I.G.Mt) : (flowD D t).qc (SL2.aSL t • q) = flowB I t (D.qc q) := by
  refine Prod.ext (I.G.comp_a t q) ?_
  change (flowD D t).Mm _ *ᵥ _ = Real.exp t • (D.Mm q *ᵥ _)
  rw [flowD_Mm, I.G.dev_aSL, Matrix.mulVec_smul]

/-- the change of the `W` coordinates under the flow -/
noncomputable def flowN (dw : ℕ) (t : ℝ) : Ew dw ≃ₗ[ℝ] Ew dw :=
  LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℝ ℝ
    (Sum.elim (fun _ => Real.exp t * Real.exp t) (fun _ => Real.exp t) i)
    (by rcases i with _ | _ <;> simp [Real.exp_ne_zero])

lemma flowD_F (q q' : I.G.Mt) : (flowD D t).F (SL2.aSL t • q, SL2.aSL t • q') =
    skewQ (flowN dw t) 0 (Real.exp t)
      (LinearEquiv.smulOfNeZero ℝ (Fin dq → ℝ) (Real.exp t) (Real.exp_pos t).ne')
        (D.F (q, q')) := by
  simp only [CoordData.F]
  rw [flowD_Lm, I.G.dev_aSL, I.G.dev_aSL, ← smul_sub, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
  set c := D.Lm q *ᵥ ((I.G.dev q').1 - (I.G.dev q).1)
  have hc : ∀ i, (flowS dw dq (-t) *ᵥ c) i =
      (Sum.elim (Sum.elim (fun _ => Real.exp t) fun _ => 1) (fun _ => 1) i) * c i := fun i => by
    rw [flowS, Matrix.mulVec_diagonal, neg_neg]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp only [convL_apply, skewQ, Pi.smul_apply, smul_eq_mul, hc, LinearMap.zero_apply, add_zero,
      flowN,
      LinearEquiv.piCongrRight_apply, LinearEquiv.smulOfNeZero_apply]
    rcases i with u | k
    · simp; ring
    · simp
  · simp only [convL_apply, skewQ, Pi.smul_apply, smul_eq_mul, hc, dilQ_apply]
    simp
  · funext i
    simp only [convL_apply, skewQ, Pi.smul_apply, smul_eq_mul, hc, dilQ_apply,
      LinearEquiv.smulOfNeZero_apply]
    simp

/-- the lift of the image of a label under the flow -/
lemma lift_map_aSL (η : Measure (unitAreaLocus A)) :
    I.G.lift (η.map fun y => SL2.aSL t • y) = (I.G.lift η).map fun q => SL2.aSL t • q :=
  I.G.lift_map_smul _ _

/-- an almost sure statement for the image label, at the points of the label -/
lemma ae_lift_map_aSL_iff (η : Measure (unitAreaLocus A)) {Pr : I.G.Mt → Prop} :
    (∀ᵐ p ∂(I.G.lift (η.map fun y => SL2.aSL t • y)), Pr p) ↔
      ∀ᵐ q ∂(I.G.lift η), Pr (SL2.aSL t • q) := by
  have hE : MeasurableEmbedding fun q : I.G.Mt => SL2.aSL t • q := by
    refine (MeasurableEquiv.mk (Equiv.mk (fun q : I.G.Mt => SL2.aSL t • q)
      (fun q => SL2.aSL (-t) • q) (aSL_neg_smul_smul t) (fun q => ?_)) (measurable_aSL_smul t)
      (measurable_aSL_smul (-t))).measurableEmbedding
    simpa using aSL_neg_smul_smul (-t) q
  rw [lift_map_aSL, hE.ae_map_iff]

/-- **The mixed case is carried by the diagonal flow** (tex 2609–2610, 2621–2626): the translation
group of the centred measure at `a_t q` is that at `q` read in the changed coordinates. -/
theorem caseAt_mixC_flowD (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hg : ∀ᵐ q ∂(I.G.lift η), D.Good η q)
    (hg' : ∀ᵐ p ∂(I.G.lift (η.map fun y => SL2.aSL t • y)),
      (flowD D t).Good (η.map fun y => SL2.aSL t • y) p)
    (hmix : I.CaseAt (I.MixC (D.zetaU η)) η) :
    I.CaseAt (I.MixC ((flowD D t).zetaU (η.map fun y => SL2.aSL t • y)))
      (η.map fun y => SL2.aSL t • y) := by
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
  unfold StratumInputs.CaseAt at hmix ⊢
  rw [ae_lift_map_aSL_iff] at h1 h2 ⊢
  filter_upwards [h1, h2, hg, D.ae_zetaU_eq η hg, hmix] with q ⟨r, hr0, hrt, hr⟩ hz' hgq hz hM hc
  have hcq : I.G.comp q ∈ I.G.completeC := by
    have h3 := I.G.complete_τa (-t) _ hc
    rwa [← I.G.comp_a, aSL_neg_smul_smul] at h3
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
  have h6 : SameUnitsQ (D.zetaU η q) ((flowD D t).zetaU η' (SL2.aSL t • q)) := by
    rw [hz, hz', h5]
    exact sameUnitsQ_of_skew hinv hfin (ENNReal.inv_ne_zero.2 hrt) (ENNReal.inv_ne_top.2 hr0) _ _
      (Real.exp_pos t).ne' M
  exact h6.mix (hM hcq)

section Pos

variable (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-- **The paper's positive data are carried by the flow** (Lemma 5.7, second sentence, tex
1886–1889; `S((a_t)_* η) = S(η)`): `flowD D t` is positive data at `(a_t)_* η` if `D` is at `η`.
Hypotheses: `I7`, `hRd` (G); `hgap` (Theorem 5.1); `hRη, hRη'` (the reading predicate at both
labels); `hs, hℓ, hD` (D). -/
theorem posDataQ_flowD (I7 : Sec7Inputs I.G) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRη : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hRη' : ∀ᵐ x ∂(η.map fun y => SL2.aSL t • y), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
      {s ℓ : ℕ}
    (hs : Module.finrank ℝ (I.relStab η) = s) (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {D : I.CoordData (s + ℓ) (I.G.V.r - s)} (hD : PosDataQ FI Fl Kc Γm Γp s ℓ η D) :
    PosDataQ FI Fl Kc Γm Γp s ℓ (η.map fun y => SL2.aSL t • y) (flowD D t) := by
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have hS' := FlagFlow.relStab_map_aSL I t η
  have hs' : Module.finrank ℝ (I.relStab (η.map fun y => SL2.aSL t • y)) = s := by rw [hS']; exact
    hs
  have hfin' : IsFiniteMeasure (η.map fun y : unitAreaLocus A => SL2.aSL t • y) := inferInstance
  have hE := CanonPlanes.ae_gEpos_mem FI Fl Kc Γm Γp I7 (FlagFlow.hR_of_hRd I hRd) hgap
    (η.map fun y => SL2.aSL t • y) hRη' hs' hℓ
  have hG' : ∀ᵐ p ∂(I.G.lift (η.map fun y => SL2.aSL t • y)),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) (I.G.pr p) :=
    I.ae_lift_of_ae _ (hRη'.mono fun x hx p hp => hp ▸ hx)
  have hG : ∀ᵐ q ∂(I.G.lift η), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) (I.G.pr q) :=
    I.ae_lift_of_ae _ (hRη.mono fun x hx p hp => hp ▸ hx)
  refine ⟨⟨hD.1.1, fun q hq => hD.1.2 q (hS' ▸ hq)⟩, ?_⟩
  unfold StratumInputs.CoordProps
  rw [ae_lift_map_aSL_iff] at hE hG' ⊢
  filter_upwards [hE, hG', hG, hD.2] with q hEq hpg hqg ⟨⟨hA1, hA2, hA3, he1, he2⟩, _⟩
  set p := SL2.aSL t • q with hp
  have hq5 : I.Good57 FI Fl Kc Γm Γp q := hqg.2 q rfl
  have hp5 : I.Good57 FI Fl Kc Γm Γp p := hpg.2 p rfl
  have hr : ∀ i, i ≤ (I.G.V.N - 2) / 2 →
      LinearMap.range (I.WposF FI Fl (η.map fun y => SL2.aSL t • y) s i p).mulVecLin =
        LinearMap.range (I.WposF FI Fl η s i q).mulVecLin := fun i hi => by
    rw [I.range_WposF FI Fl hs', I.range_WposF FI Fl hs, hS',
      FlagFlow.range_relPl_eq_of_diag I hRd hgap hi t hq5 hp5 (by rw [hp, aSL_neg_smul_smul])]
  have hAe : (flowD D t).A p = D.A q := by simp only [flowD, hp, aSL_neg_smul_smul]
  have hee : (flowD D t).e p = D.e q := by simp only [flowD, hp, aSL_neg_smul_smul]
  have hdev : (I.G.dev p).2 = Real.exp (-t) • (I.G.dev q).2 := by rw [hp, I.G.dev_aSL]
  have hA3' : ∀ v, (I.G.dev p).2 ⬝ᵥ ((flowD D t).A p *ᵥ v) = 0 := fun v => by
    rw [hAe, hdev, smul_dotProduct, hA3, smul_zero]
  have hA1' : ∀ v, (flowD D t).A p *ᵥ v ∈
      LinearMap.range (I.WposF FI Fl (η.map fun y => SL2.aSL t • y) s ℓ p).mulVecLin := fun v => by
    rw [hr ℓ hℓ.le, hAe]; exact hA1 v
  have hA2' : Function.Injective ((flowD D t).A p).mulVec := by rw [hAe]; exact hA2
  have he1' : (flowD D t).e p ∈
      LinearMap.range (I.WposF FI Fl (η.map fun y => SL2.aSL t • y) s (ℓ + 1) p).mulVecLin := by
    rw [hr (ℓ + 1) hℓ, hee]; exact he1
  have he2' : (flowD D t).e p ∉
      LinearMap.range (I.WposF FI Fl (η.map fun y => SL2.aSL t • y) s ℓ p).mulVecLin := by
    rw [hr ℓ hℓ.le, hee]; exact he2
  refine ⟨⟨hA1', hA2', hA3', he1', he2'⟩, fun hc => ?_⟩
  have hgW := I.gramDet_WposF_pos FI Fl hs' (ℓ := ℓ + 1) (by omega) hpg.1.1
  have hy : (I.G.dev p).2 ∈
      LinearMap.range (I.WposF FI Fl (η.map fun y => SL2.aSL t • y) s ℓ p).mulVecLin := by
    rw [I.range_WposF FI Fl hs', StratumInputs.relPl, CD2.range_snocCol]
    exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hn : LinearMap.range (I.WposF FI Fl (η.map fun y => SL2.aSL t • y) s ℓ p).mulVecLin ≤
      LinearMap.range (I.WposF FI Fl (η.map fun y => SL2.aSL t • y) s (ℓ + 1) p).mulVecLin := by
    rw [I.range_WposF FI Fl hs', I.range_WposF FI Fl hs']
    exact sup_le_sup_left (I.range_relPl_le FI Fl hpg.1.2.1 hℓ) _
  obtain ⟨a, v, c, hx⟩ := RelPlanes.exists_coeffs_of_dim hgW (I.dev_snd_ne_zero p) hy hA1' hA2' hA3'
    he2' hn
    he1' _ (hEq hc)
  refine ⟨Sum.elim (Sum.elim (fun _ => a) v) (Sum.elim (fun _ => c) 0), fun _ => rfl, ?_⟩
  rw [hx, (flowD D t).Z_mulVec]
  have h0 : ((flowD D t).ιQ *ᵥ fun _ => (0 : ℝ)) = 0 := Matrix.mulVec_zero _
  simp [h0]

/-- **The stage set of the mixed case is carried by the flow**: if `η` is exceptional with
`dim S(η) = s`, section volume along `W_ℓ` and the mixed alternative (for one choice of positive
data), so is `(a_t)_* η`, for every choice of positive data there.  Hypotheses: `I7`, `hRd` (G);
`hinv` (D: `μ` is `SL(2, ℝ)`-invariant); `hgap` (Theorem 5.1); `hRη, hRη', hcη, hcη'` (reading
predicate and Lemma 7.2 at the two labels). -/
theorem mixedStage_map_aSL (I7 : Sec7Inputs I.G) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hinv : ∀ h : SL(2, ℝ), μ.map (fun x => h • x) = μ)
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRη : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hRη' : ∀ᵐ x ∂(η.map fun y => SL2.aSL t • y), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcη : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hcη' : ∀ᵐ x ∂(η.map fun y => SL2.aSL t • y), ∀ p : I.G.Mt, I.G.pr p = x →
      I.G.comp p ∈ I.G.completeC) {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {D D' : I.CoordData (s + ℓ) (I.G.V.r - s)}
    (hD : Module.finrank ℝ (I.relStab η) = s → PosDataQ FI Fl Kc Γm Γp s ℓ η D)
    (hD' : Module.finrank ℝ (I.relStab (η.map fun y => SL2.aSL t • y)) = s →
      PosDataQ FI Fl Kc Γm Γp s ℓ (η.map fun y => SL2.aSL t • y) D')
    (h : (I.ExS s η ∧ I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η) ∧
      I.CaseAt (I.MixC (D.zetaU η)) η) :
    (I.ExS s (η.map fun y => SL2.aSL t • y) ∧
      I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (η.map fun y => SL2.aSL t • y))
        (η.map fun y => SL2.aSL t • y)) ∧
      I.CaseAt (I.MixC (D'.zetaU (η.map fun y => SL2.aSL t • y)))
        (η.map fun y => SL2.aSL t • y) := by
  obtain ⟨⟨⟨hex, hs⟩, hsec⟩, hmix⟩ := h
  have hfin' : IsFiniteMeasure (η.map fun y : unitAreaLocus A => SL2.aSL t • y) := inferInstance
  have hs' : Module.finrank ℝ (I.relStab (η.map fun y => SL2.aSL t • y)) = s := by
    rw [FlagFlow.relStab_map_aSL I t η]; exact hs
  have hsec' := FlagFlow.secAt_gWpos_map_aSL I7 hRd hgap hℓ.le η t hRη hRη' hsec
  have hR := FlagFlow.hR_of_hRd I hRd
  have hDt := posDataQ_flowD t FI Fl Kc Γm Γp I7 hRd hgap η hRη hRη' hs hℓ (hD hs)
  have hg := ae_good_posQ FI Fl Kc Γm Γp I7 hR hgap η hRη hcη hs hℓ (hD hs) hsec
  have hg' := ae_good_posQ FI Fl Kc Γm Γp I7 hR hgap _ hRη' hcη' hs' hℓ hDt hsec'
  refine ⟨⟨⟨fun h => hex ?_, hs'⟩, hsec'⟩, ?_⟩
  · rw [Measure.map_id] at h ⊢
    have h1 := congrArg (Measure.map fun y : unitAreaLocus A => SL2.aSL (-t) • y) h
    rw [hinv, Measure.map_map (continuous_const_smul _).measurable
      (continuous_const_smul _).measurable] at h1
    rw [← h1]
    have e : ((fun y : unitAreaLocus A => SL2.aSL (-t) • y) ∘ fun y => SL2.aSL t • y) = id :=
      funext fun y => by
        simp only [Function.comp_apply, id, ← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero,
          one_smul]
    rw [e, Measure.map_id]
  · exact (caseAt_posQ_iff FI Fl Kc Γm Γp I7 hR hgap _ hRη' hcη' hs' hℓ hDt (hD' hs') hsec').2.1
      (caseAt_mixC_flowD D t I7 η hg hg' hmix)

end Pos

end Sat10Mix
end RationalBilliards
