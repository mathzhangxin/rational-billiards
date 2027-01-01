/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.SlicingIdentity

/-!
# The global lift `P_L` of Lemma 7.17

The coordinates of a point in the chart (7.7) of its own larger coset are explicit (`coordsN`).
With them the lift `P_L` of (7.10) (tex 2763–2780): the formula for `ξ(P_L x)` for `r = 0`
(`xiCoord_PLglob`) and "The horizontal displacement" (`dev_PLglob_sub`, tex 2779–2780).
-/

open MeasureTheory Filter Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace SheetInputs

set_option linter.unusedSectionVars false

open Thm18 Thm18.StratumInputs Thm18.GeomCoords Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

section Chart

/-- the `W⁺`-coordinate vector of the normalized point -/
noncomputable def cOf (D : I.CoordData dw dq) (x : I.G.Mt) : StratumInputs.IZ dw dq → ℝ :=
  D.Lm (Z0 I x) *ᵥ (I.G.dev (Z0 I x)).1

/-- **the coordinates of a point in the chart (7.7) of its own enlarged coset** -/
noncomputable def coordsN (D : I.CoordData dw dq) (x : I.G.Mt) :
    (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) :=
  ((-nrm I x, cOf D x (Sum.inr (Sum.inl ())), fun k => cOf D x (Sum.inr (Sum.inr k))),
    Fin.cons (cOf D x (Sum.inl (Sum.inl ()))) fun k => cOf D x (Sum.inl (Sum.inr k)))

lemma cz_coordsN (D : I.CoordData dw dq) (x : I.G.Mt) :
    (cz (coordsN D x).1.2.1 (coordsN D x).1.2.2 (coordsN D x).2 :
      StratumInputs.IZ dw dq → ℝ) = cOf D x := by
  funext j
  rcases j with (u | k) | (u | k) <;> rfl

/-- **the chart inverse**: a point with the frame conditions is the image of its coordinates
`coordsN` under the chart (7.7) of its own coset -/
theorem PsiN_coordsN {D : I.CoordData dw dq} {x : I.G.Mt} (hx : NFrame D x) :
    PsiN D x (coordsN D x) = x := by
  have hsh : shift I (Zs D x) (D.Z (Zs D x) *ᵥ cz (coordsN D x).1.2.1 (coordsN D x).1.2.2
      (coordsN D x).2) = Z0 I x := by
    refine I.G.eq_of_dev_fst_eq hx.complete0 ?_ ?_
    · rw [comp_shift hx.complete_Zs, hx.comp_Zs]
    · rw [dev_shift hx.complete_Zs (hx.perp_Zs _), hx.Z_Zs, cz_coordsN, hx.dev_Zs, cOf,
        StratumInputs.CoordData.Mm, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
        sub_add_cancel]
  simp only [PsiN]
  rw [hsh, Z0, smul_smul, SL2.aSL_mul]
  simp only [coordsN, neg_add_cancel, SL2.aSL_zero, one_smul]

lemma measurable_cOf (D : I.CoordData dw dq) : Measurable (cOf D) :=
  StratumInputs.CoordData.measurable_mulVec_gen (D.measurable_Lm.comp measurable_Z0)
    (measurable_fst.comp (I.G.dev_cont.measurable.comp measurable_Z0))

lemma measurable_coordsN (D : I.CoordData dw dq) : Measurable (coordsN D) := by
  have hc := measurable_cOf D
  refine ((measurable_nrm.neg).prodMk ((measurable_pi_apply _).comp hc |>.prodMk
    (measurable_pi_iff.2 fun k => (measurable_pi_apply _).comp hc))).prodMk ?_
  refine measurable_pi_iff.2 fun k => ?_
  refine Fin.cases ?_ (fun k => ?_) k
  · exact (measurable_pi_apply (Sum.inl (Sum.inl ()))).comp hc
  · exact (measurable_pi_apply (Sum.inl (Sum.inr k))).comp hc

/-- the canonical origin `Z₀` is Borel in the point -/
lemma measurable_Zs (GD : GeomData I) (D : I.CoordData dw dq) : Measurable (Zs D) := by
  have h : Measurable fun x : I.G.Mt =>
      (Z0 I x, -(D.Z (Z0 I x) *ᵥ (D.Lm (Z0 I x) *ᵥ (I.G.dev (Z0 I x)).1))) :=
    measurable_Z0.prodMk (StratumInputs.CoordData.measurable_mulVec_gen
      (D.measurable_Z.comp measurable_Z0) (measurable_cOf D)).neg
  exact (measurable_shift GD).comp h

/-- the coordinates (7.7) are jointly measurable in the centre and the coordinates -/
lemma measurable_PsiN_uncurry (GD : GeomData I) (D : I.CoordData dw dq) :
    Measurable fun xy : I.G.Mt × ((ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) =>
      PsiN D xy.1 xy.2 := by
  have hcz : Measurable fun xy : I.G.Mt × ((ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) =>
      (cz xy.2.1.2.1 xy.2.1.2.2 xy.2.2 : StratumInputs.IZ dw dq → ℝ) := by
    refine measurable_pi_iff.2 fun j => ?_
    rcases j with (u | k) | (u | k)
    · exact (measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)
    · exact (measurable_pi_apply k.succ).comp (measurable_snd.comp measurable_snd)
    · exact measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
    · exact (measurable_pi_apply k).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  have hZs : Measurable fun xy : I.G.Mt × ((ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) =>
      Zs D xy.1 := (measurable_Zs GD D).comp measurable_fst
  have hT := StratumInputs.CoordData.measurable_mulVec_gen (D.measurable_Z.comp hZs) hcz
  have hs := (measurable_shift GD).comp (hZs.prodMk hT)
  exact I.G.act_cont.measurable.comp
    ((SL2.continuous_aSL.measurable.comp
      (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk hs)

end Chart

section Flow

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- additivity of `f_p(L) = ∫_0^L e^{pv} dv` -/
lemma fInt_add (p a b : ℝ) : fInt p (a + b) = fInt p a + Real.exp (p * a) * fInt p b := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [fInt_of_ne hp, fInt_of_ne hp, fInt_of_ne hp, mul_add, Real.exp_add]
    field_simp
    ring

/-- **the flow property** `g_{L + L'} = g_L ∘ g_{L'}` of the time maps of a field -/
theorem gAct_fieldFlow_add (F : ℝ × ℝ × ℝ × Q) (L L' : ℝ) (x : ℝ × ℝ × Q) :
    gAct (fieldFlow F (L + L')) x = gAct (fieldFlow F L) (gAct (fieldFlow F L') x) := by
  simp only [gAct_fieldFlow]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only; ring
  · simp only
    rw [fInt_add, mul_add, Real.exp_add]; ring
  · simp only
    rw [fInt_add, smul_add, smul_smul, smul_smul, add_smul, mul_comm (Real.exp _),
      ← Real.exp_add, mul_smul]
    rw [show -(F.1 * (L + L')) = -(F.1 * L') + -(F.1 * L) by ring, neg_mul,
      mul_comm (Real.exp (-(F.1 * L))) (fInt (-F.1) L'), mul_smul, add_comm (-(F.1 * L))]
    abel

/-- `g_{-L} ∘ g_L = id` -/
theorem gAct_fieldFlow_neg (F : ℝ × ℝ × ℝ × Q) (L : ℝ) (x : ℝ × ℝ × Q) :
    gAct (fieldFlow F (-L)) (gAct (fieldFlow F L) x) = x := by
  rw [← gAct_fieldFlow_add, neg_add_cancel, fieldFlow_zero, gAct_gOne]

end Flow

section Lift

open SlicePL Sheets717D

variable {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}

private lemma measurable_Ωf' : Measurable fun q : (Fin I.G.V.dV → ℝ) × (Fin I.G.V.dV → ℝ) =>
    I.G.V.Ωf q.1 q.2 := by
  simp only [VModel.Ωf_apply]
  have h1 : Continuous fun q : (Fin I.G.V.dV → ℝ) × (Fin I.G.V.dV → ℝ) => I.G.V.absP q.1 :=
    I.G.V.absP.continuous_of_finiteDimensional.comp continuous_fst
  have h2 : Continuous fun q : (Fin I.G.V.dV → ℝ) × (Fin I.G.V.dV → ℝ) =>
      I.G.V.J *ᵥ I.G.V.absP q.2 :=
    ((Matrix.mulVecLin I.G.V.J).continuous_of_finiteDimensional.comp
      I.G.V.absP.continuous_of_finiteDimensional).comp continuous_snd
  exact (h1.dotProduct h2).measurable

/-- the condition `W⁺ ⊂ y^⊥` is tested on the basis vectors -/
private lemma forall_perp_iff (M : Matrix (Fin I.G.V.dV) (StratumInputs.IZ dw dq) ℝ)
    (y : Fin I.G.V.dV → ℝ) :
    (∀ c, I.G.V.Ωf (M *ᵥ c) y = 0) ↔
      ∀ i, I.G.V.Ωf (M *ᵥ Pi.single i 1) y = 0 := by
  refine ⟨fun h i => h _, fun h c => ?_⟩
  have e : ((I.G.V.Ωf.flip y) ∘ₗ M.mulVecLin) = 0 :=
    (Pi.basisFun ℝ (StratumInputs.IZ dw dq)).ext fun i => by
      simpa [Pi.basisFun_apply] using h i
  simpa using LinearMap.congr_fun e c

/-- **the good locus is measurable** -/
lemma measurableSet_goodF (D : I.CoordData dw dq) (hPm : Measurable Pf) :
    MeasurableSet {x | GoodF D Pf x} := by
  have hZ := D.measurable_Z.comp (measurable_Z0 (I := I))
  have h1 : MeasurableSet {x : I.G.Mt | I.G.comp x ∈ I.G.completeC} :=
    I.G.measurable_comp I.G.measurableSet_completeC
  have h2 : MeasurableSet {x : I.G.Mt | D.Full (Z0 I x)} :=
    (measurableSet_singleton (0 : ℝ)).compl.preimage (measurable_matrix_det
      (measurable_matrix_mul (measurable_matrix_transpose hZ) hZ))
  have hf : ∀ i : StratumInputs.IZ dw dq, Measurable fun x : I.G.Mt =>
      I.G.V.Ωf (D.Z (Z0 I x) *ᵥ Pi.single i 1) (I.G.dev (Z0 I x)).2 := fun i => by
    have ha : Measurable fun x : I.G.Mt => D.Z (Z0 I x) *ᵥ Pi.single i 1 :=
      StratumInputs.CoordData.measurable_mulVec_gen hZ measurable_const
    have hb : Measurable fun x : I.G.Mt => (I.G.dev (Z0 I x)).2 :=
      measurable_snd.comp (I.G.dev_cont.measurable.comp measurable_Z0)
    have h := (measurable_Ωf' (I := I)).comp (ha.prodMk hb)
    simp only [Function.comp_def] at h
    exact h
  have e3 : {x : I.G.Mt | ∀ c, I.G.V.Ωf (D.Z (Z0 I x) *ᵥ c) (I.G.dev (Z0 I x)).2 = 0} =
      ⋂ i, {x : I.G.Mt | I.G.V.Ωf (D.Z (Z0 I x) *ᵥ Pi.single i 1) (I.G.dev (Z0 I x)).2 = 0} := by
    ext x
    simp only [mem_iInter]
    exact forall_perp_iff _ _
  have h3 : MeasurableSet {x : I.G.Mt | ∀ c, I.G.V.Ωf (D.Z (Z0 I x) *ᵥ c)
      (I.G.dev (Z0 I x)).2 = 0} := by
    rw [e3]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun (hf i) measurable_const
  have h4 : MeasurableSet {x : I.G.Mt | Pf (Z0 I x) = D.Mm (Z0 I x)} :=
    measurableSet_eq_fun (hPm.comp measurable_Z0) (D.measurable_Mm.comp measurable_Z0)
  have e : {x | GoodF D Pf x} = ({x : I.G.Mt | I.G.comp x ∈ I.G.completeC} ∩
      ({x : I.G.Mt | D.Full (Z0 I x)} ∩ {x : I.G.Mt | ∀ c, I.G.V.Ωf (D.Z (Z0 I x) *ᵥ c)
      (I.G.dev (Z0 I x)).2 = 0})) ∩ {x : I.G.Mt | Pf (Z0 I x) = D.Mm (Z0 I x)} := by
    ext x; exact Iff.rfl
  rw [e]
  exact (h1.inter (h2.inter h3)).inter h4

/-- **the lift in coordinates**: at a good point `P_L x = Ψ_x (G_L x (h,t,z), u)` with
`((h,t,z),u)` the coordinates of `x` in its own chart -/
theorem PLglob_eq {D : I.CoordData dw dq}
    (Gf : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) → (ℝ × ℝ × (Fin dq → ℝ))) {x : I.G.Mt}
    (hx : GoodF D Pf x) :
    PLglob D Pf Gf x = PsiN D x (Gf x (coordsN D x).1, (coordsN D x).2) := by
  classical
  unfold PLglob
  simp only [hx, ↓reduceIte]
  have h := chartConj_apply hx.1.injective_PsiN (Gf x) (coordsN D x).1 (coordsN D x).2
  rw [Prod.mk.eta, PsiN_coordsN hx.1] at h
  exact h

/-- the coordinates of the image: `(G_L x (h,t,z), u)` -/
theorem coordsN_PLglob {D : I.CoordData dw dq}
    (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    (Gf : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) → (ℝ × ℝ × (Fin dq → ℝ))) {x : I.G.Mt}
    (hx : GoodF D Pf x) :
    coordsN D (PLglob D Pf Gf x) = (Gf x (coordsN D x).1, (coordsN D x).2) := by
  have hq := qcP_PLglob (D := D) hPc Gf x
  have hg : GoodF D Pf (PLglob D Pf Gf x) := goodF_of_comp_Z0 hPc (Prod.ext_iff.1 hq).1 hx
  have h1 := PsiN_coordsN hg.1
  rw [PsiN_eq_of_qcP hPc hx hq] at h1
  apply hx.1.injective_PsiN
  rw [h1, PLglob_eq Gf hx]

/-- **`P_L` is measurable** when the map of coordinates depends measurably on the point -/
theorem measurable_PLglob (GD : GeomData I) (D : I.CoordData dw dq) (hPm : Measurable Pf)
    {Gf : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) → (ℝ × ℝ × (Fin dq → ℝ))}
    (hGm : Measurable fun xb : I.G.Mt × (ℝ × ℝ × (Fin dq → ℝ)) => Gf xb.1 xb.2) :
    Measurable (PLglob D Pf Gf) := by
  classical
  have e : PLglob D Pf Gf = fun x =>
      if GoodF D Pf x then PsiN D x (Gf x (coordsN D x).1, (coordsN D x).2) else x := by
    funext x
    by_cases hx : GoodF D Pf x
    · rw [PLglob_eq Gf hx]; simp only [hx, ↓reduceIte]
    · unfold PLglob; simp only [hx, ↓reduceIte]
  rw [e]
  have hc := measurable_coordsN D
  have hG : Measurable fun x : I.G.Mt => Gf x (coordsN D x).1 := by
    have h0 : Measurable fun x : I.G.Mt => (x, (coordsN D x).1) :=
      measurable_id.prodMk (measurable_fst.comp hc)
    have h := hGm.comp h0
    simp only [Function.comp_def] at h
    exact h
  have hT : Measurable fun x : I.G.Mt =>
      PsiN D x (Gf x (coordsN D x).1, (coordsN D x).2) := by
    have h0 : Measurable fun x : I.G.Mt => (x, (Gf x (coordsN D x).1, (coordsN D x).2)) :=
      measurable_id.prodMk (hG.prodMk (measurable_snd.comp hc))
    have h := (measurable_PsiN_uncurry GD D).comp h0
    simp only [Function.comp_def] at h
    exact h
  exact Measurable.ite (measurableSet_goodF D hPm) hT measurable_id

/-- **`P_L` is inverted by the lift of the inverse maps** -/
theorem PLglob_leftInverse {D : I.CoordData dw dq}
    (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    {Gf Gf' : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) → (ℝ × ℝ × (Fin dq → ℝ))}
    (hGf' : ∀ x y, qcP Pf x = qcP Pf y → Gf' x = Gf' y) (hinv : ∀ x b, Gf' x (Gf x b) = b)
    (x : I.G.Mt) : PLglob D Pf Gf' (PLglob D Pf Gf x) = x := by
  classical
  by_cases hx : GoodF D Pf x
  · have hq := qcP_PLglob (D := D) hPc Gf x
    have hg : GoodF D Pf (PLglob D Pf Gf x) := goodF_of_comp_Z0 hPc (Prod.ext_iff.1 hq).1 hx
    rw [PLglob_eq Gf' hg, coordsN_PLglob hPc Gf hx, PsiN_eq_of_qcP hPc hx hq,
      hGf' _ _ hq, hinv, Prod.mk.eta, PsiN_coordsN hx.1]
  · have hx' : ¬GoodF D Pf (PLglob D Pf Gf x) := by
      unfold PLglob; simp only [hx, ↓reduceIte, not_false_eq_true]
    unfold PLglob
    simp only [hx, ↓reduceIte]

/-- **images under `P_L` are measurable** (the field `hPE`): `P_L '' E = P_{L}^{-1} ⁻¹' E` with
the measurable inverse lift -/
theorem measurableSet_image_PLglob (GD : GeomData I) (D : I.CoordData dw dq)
    (hPm : Measurable Pf) (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    {Gf Gf' : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) → (ℝ × ℝ × (Fin dq → ℝ))}
    (hGf : ∀ x y, qcP Pf x = qcP Pf y → Gf x = Gf y)
    (hGf' : ∀ x y, qcP Pf x = qcP Pf y → Gf' x = Gf' y)
    (hGm' : Measurable fun xb : I.G.Mt × (ℝ × ℝ × (Fin dq → ℝ)) => Gf' xb.1 xb.2)
    (hinv : ∀ x b, Gf' x (Gf x b) = b) (hinv' : ∀ x b, Gf x (Gf' x b) = b)
    {E : Set I.G.Mt} (hE : MeasurableSet E) : MeasurableSet (PLglob D Pf Gf '' E) := by
  have e : PLglob D Pf Gf '' E = PLglob D Pf Gf' ⁻¹' E :=
    congrFun (image_eq_preimage_of_inverse (PLglob_leftInverse (D := D) hPc hGf' hinv)
      (PLglob_leftInverse (D := D) hPc hGf hinv')) E
  rw [e]
  exact measurable_PLglob GD D hPm hGm' hE

end Lift

section FlowLift

open SlicePL Sheets717D Meas77

variable {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}

/-- `p ↦ f_p(L)` is measurable -/
lemma measurable_fInt_left (L : ℝ) : Measurable fun p : ℝ => fInt p L := by
  classical
  have e : (fun p : ℝ => fInt p L) =
      fun p => if p = 0 then L else (Real.exp (p * L) - 1) / p := by
    funext p
    by_cases hp : p = 0
    · subst hp; simp
    · simp only [hp, ↓reduceIte, fInt_of_ne hp]
  rw [e]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (((Real.continuous_exp.comp (continuous_id.mul continuous_const)).measurable.sub
      measurable_const).div measurable_id)

lemma measurable_fieldFlow (L : ℝ) :
    Measurable fun F : ℝ × ℝ × ℝ × (Fin dq → ℝ) => fieldFlow F L := by
  unfold fieldFlow
  have h1 : Measurable fun F : ℝ × ℝ × ℝ × (Fin dq → ℝ) => F.2.1 :=
    measurable_fst.comp measurable_snd
  have h2 : Measurable fun F : ℝ × ℝ × ℝ × (Fin dq → ℝ) => F.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have h3 : Measurable fun F : ℝ × ℝ × ℝ × (Fin dq → ℝ) => F.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  refine (measurable_fst.mul measurable_const).prodMk
    ((Real.measurable_exp.comp (h1.mul measurable_const)).prodMk
      ((((measurable_fInt_left L).comp h1).mul h2).prodMk
        (((measurable_fInt_left L).comp measurable_fst.neg).smul h3)))

/-- **the time-`L` map of a field as a measurable equivalence of the coordinates `(h, t, z)`**
(the flow `g_L` of the proof of Lemma 7.17, `gAct_fieldFlow`) -/
noncomputable def flowE (F : ℝ × ℝ × ℝ × (Fin dq → ℝ)) (L : ℝ) :
    (ℝ × ℝ × (Fin dq → ℝ)) ≃ᵐ (ℝ × ℝ × (Fin dq → ℝ)) where
  toFun := gAct (fieldFlow F L)
  invFun := gAct (fieldFlow F (-L))
  left_inv x := gAct_fieldFlow_neg F L x
  right_inv x := by
    have h := gAct_fieldFlow_neg F (-L) x
    rwa [neg_neg] at h
  measurable_toFun := measurable_gAct _
  measurable_invFun := measurable_gAct _

lemma flowE_apply (F : ℝ × ℝ × ℝ × (Fin dq → ℝ)) (L : ℝ) (x : ℝ × ℝ × (Fin dq → ℝ)) :
    flowE F L x = gAct (fieldFlow F L) x := rfl

/-- **the maps `G_L` of the coordinates given by a field `F v` read at each point** -/
noncomputable def GfFlow (Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)) (L : ℤ) (x : I.G.Mt) :
    (ℝ × ℝ × (Fin dq → ℝ)) ≃ᵐ (ℝ × ℝ × (Fin dq → ℝ)) :=
  flowE (Fv x) (L : ℝ)

lemma measurable_GfFlow_uncurry {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} (hFv : Measurable Fv)
    (L : ℝ) : Measurable fun xb : I.G.Mt × (ℝ × ℝ × (Fin dq → ℝ)) =>
      gAct (fieldFlow (Fv xb.1) L) xb.2 := by
  have h0 : Measurable fun xb : I.G.Mt × (ℝ × ℝ × (Fin dq → ℝ)) =>
      (fieldFlow (Fv xb.1) L, xb.2) :=
    ((measurable_fieldFlow L).comp (hFv.comp measurable_fst)).prodMk measurable_snd
  have h := (continuous_gAct_uncurry (Q := Fin dq → ℝ)).measurable.comp h0
  simp only [Function.comp_def] at h
  exact h

/-- `G_L` commutes with time shifts (`g_L` adds `r L` to `h` and does not read `h`) -/
lemma GfFlow_shift (Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)) (L : ℤ) (x : I.G.Mt) (s : ℝ)
    (b : ℝ × ℝ × (Fin dq → ℝ)) :
    GfFlow Fv L x (b.1 + s, b.2) = ((GfFlow Fv L x b).1 + s, (GfFlow Fv L x b).2) := by
  simp only [GfFlow, flowE_apply, gAct_fieldFlow]
  refine Prod.ext ?_ rfl
  simp only; ring

/-- **`hPE` derived**: images of measurable sets under the lift `P_L` of the flow of a measurable
field, constant on the enlarged cosets, are measurable. -/
theorem hPE_flow (GD : GeomData I) (D : I.CoordData dw dq) (hPm : Measurable Pf)
    (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} (hFvm : Measurable Fv)
    (hFv : ∀ x y, qcP Pf x = qcP Pf y → Fv x = Fv y) (L : ℤ) (E : Set I.G.Mt)
    (hE : MeasurableSet E) :
    MeasurableSet (PLglob D Pf (fun x => GfFlow Fv L x) '' E) := by
  refine measurableSet_image_PLglob GD D hPm hPc (Gf' := fun x => GfFlow Fv (-L) x)
    (fun x y h => by simp only [GfFlow, hFv x y h])
    (fun x y h => by simp only [GfFlow, hFv x y h]) ?_ ?_ ?_ hE
  · have h := measurable_GfFlow_uncurry hFvm ((-L : ℤ) : ℝ)
    simpa only [GfFlow, flowE_apply] using h
  · intro x b
    simp only [GfFlow, flowE_apply, Int.cast_neg]
    exact gAct_fieldFlow_neg _ _ b
  · intro x b
    simp only [GfFlow, flowE_apply, Int.cast_neg]
    have h := gAct_fieldFlow_neg (Fv x) (-(L : ℝ)) b
    rwa [neg_neg] at h

end FlowLift

section Mult

open SlicePL Sheets717D Meas77

/-- **the multiplier at every integer parameter**: if `g_1` multiplies `Θ`-masses of images by
`e^{χ}`, then `g_L` multiplies them by `e^{χ L}` for every `L ∈ ℤ` (flow property). -/
theorem mult_int {Θ : Measure (ℝ × ℝ × (Fin dq → ℝ))} {F : ℝ × ℝ × ℝ × (Fin dq → ℝ)} {χ : ℝ}
    (h1 : ∀ S, MeasurableSet S → Θ (flowE F 1 '' S) = ENNReal.ofReal (Real.exp χ) * Θ S)
    (L : ℤ) : ∀ S, MeasurableSet S →
      Θ (flowE F (L : ℝ) '' S) = ENNReal.ofReal (Real.exp (χ * L)) * Θ S := by
  have hnat : ∀ n : ℕ, ∀ S, MeasurableSet S →
      Θ (flowE F (n : ℝ) '' S) = ENNReal.ofReal (Real.exp (χ * n)) * Θ S := by
    intro n
    induction n with
    | zero =>
      intro S _
      have : (flowE F ((0 : ℕ) : ℝ) : _ → _) = id := by
        funext x; simp [flowE_apply, fieldFlow_zero]
      rw [this, image_id]; simp
    | succ n ih =>
      intro S hS
      have himg : flowE F ((n + 1 : ℕ) : ℝ) '' S = flowE F 1 '' (flowE F (n : ℝ) '' S) := by
        rw [image_image]
        refine image_congr fun x _ => ?_
        simp only [flowE_apply]
        rw [← gAct_fieldFlow_add]
        congr 2
        push_cast; ring
      rw [himg, h1 _ ((flowE F (n : ℝ)).measurableSet_image.2 hS), ih S hS, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 3
      push_cast; ring
  intro S hS
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg L
  · exact_mod_cast hnat n S hS
  · have hm : MeasurableSet (flowE F (((-(n : ℤ)) : ℤ) : ℝ) '' S) :=
      (flowE F _).measurableSet_image.2 hS
    have hback : flowE F (n : ℝ) '' (flowE F (((-(n : ℤ)) : ℤ) : ℝ) '' S) = S := by
      rw [image_image]
      convert image_id S using 2 with x
      simp only [flowE_apply, Int.cast_neg, Int.cast_natCast, id]
      have h := gAct_fieldFlow_neg F (-(n : ℝ)) x
      rwa [neg_neg] at h
    have h2 := hnat n _ hm
    rw [hback] at h2
    have hk : ENNReal.ofReal (Real.exp (χ * (((-(n : ℤ)) : ℤ) : ℝ))) *
        ENNReal.ofReal (Real.exp (χ * n)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      push_cast
      rw [show χ * -(n : ℝ) + χ * n = 0 by ring, Real.exp_zero, ENNReal.ofReal_one]
    rw [h2, ← mul_assoc, hk, one_mul]

variable {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}

/-- **`hmult` derived** at the stage: if `χ` is the logarithmic image multiplier at parameter one
of the field on each fiber (`hχdef`, D: "Here `χ` is the logarithmic image multiplier at
parameter one on each fiber", tex 2771), then for every integer `L` the maps `G_L` multiply the
`Θ`-mass of images by `e^{χ L}`. -/
theorem hmult_flow {Θp : I.G.Mt → Measure (ℝ × ℝ × (Fin dq → ℝ))} (η : Measure I.G.Mt)
    {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} {χ : I.G.Mt → ℝ}
    (hχdef : ∀ᵐ p ∂η, ∀ S, MeasurableSet S →
      Θp p (GfFlow Fv 1 p '' S) = ENNReal.ofReal (Real.exp (χ p)) * Θp p S) (L : ℤ) :
    ∀ᵐ p ∂η, ∀ T, MeasurableSet T →
      Θp p (GfFlow Fv L p '' T) = ENNReal.ofReal (Real.exp (χ p * L)) * Θp p T := by
  filter_upwards [hχdef] with p hp
  have hp' : ∀ S, MeasurableSet S →
      Θp p (flowE (Fv p) 1 '' S) = ENNReal.ofReal (Real.exp (χ p)) * Θp p S := by
    intro S hS
    have := hp S hS
    simpa [GfFlow] using this
  exact mult_int hp' L

end Mult

section Xi

open SlicePL Sheets717 GeomIn717 Sheets717D Meas77

variable {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}

/-- **the spatial component of a field `(0, α, B, D)` at the moving origin, read in the chart
(7.7) of the enlarged coset**: `ξ = e^h (B + α t)` with `(h, t)` the coordinates of the point
("The two spatial components of the field at the moving origin are, by (7.8),
`ξ_j = e^h(B + αt)`", tex 2749–2751) -/
noncomputable def xiCoord (D : I.CoordData dw dq) (B : I.G.Mt → ℝ) (α : ℝ) (x : I.G.Mt) : ℝ :=
  Real.exp (coordsN D x).1.1 * (B x + α * (coordsN D x).1.2.1)

/-- **the second formula of (7.10), derived**, for `r = 0`: `ξ(P_L x) = e^{αL} ξ(x)` at every good
point ("The second formula follows by substitution, in the same chart at the restored row",
tex 2774).  `B` is read from the field of the enlarged coset (`hBc`, D). -/
theorem xiCoord_PLglob (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    {D : I.CoordData dw dq} {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} {α : ℝ}
    {B : I.G.Mt → ℝ} (hF0 : ∀ x, (Fv x).1 = 0) (hFα : ∀ x, (Fv x).2.1 = α)
    (hFB : ∀ x, (Fv x).2.2.1 = B x) (hBc : ∀ x y, qcP Pf x = qcP Pf y → B x = B y)
    (L : ℤ) {x : I.G.Mt} (hx : GoodF D Pf x) :
    xiCoord D B α (PLglob D Pf (fun y => GfFlow Fv L y) x) =
      Real.exp (α * L) * xiCoord D B α x := by
  unfold xiCoord
  rw [coordsN_PLglob hPc _ hx, hBc _ _ (qcP_PLglob (D := D) hPc _ x)]
  simp only [GfFlow, flowE_apply, gAct_fieldFlow, hF0, hFα, hFB, zero_mul, add_zero]
  have h1 := mul_fInt_add_one α (L : ℝ)
  linear_combination (Real.exp (coordsN D x).1.1 * B x) * h1

/-- **the horizontal displacement, derived** (tex 2779–2780: "The horizontal displacement is
`f_α(L) ξ_j v + f_{-r}(L) ζ_j`"), for `r = 0`: at a good point, `P_L` moves the developed first
row by `f_α(L) ξ e + f_0(L) e^h ι_Q d`, with `ξ = xiCoord`, `e` the scalar direction of the chart
and `e^h ι_Q d` the `Q`-component `ζ`. -/
theorem dev_PLglob_sub {D : I.CoordData dw dq} {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} {α : ℝ}
    {B : I.G.Mt → ℝ} (hF0 : ∀ x, (Fv x).1 = 0) (hFα : ∀ x, (Fv x).2.1 = α)
    (hFB : ∀ x, (Fv x).2.2.1 = B x) (L : ℤ) {x : I.G.Mt} (hx : GoodF D Pf x) :
    (I.G.dev (PLglob D Pf (fun y => GfFlow Fv L y) x)).1 - (I.G.dev x).1 =
      fInt α L • (xiCoord D B α x • D.e (Zs D x)) +
        fInt 0 L • (Real.exp (coordsN D x).1.1 • (D.ιQ *ᵥ (Fv x).2.2.2)) := by
  have h2 := (hx.1.psiN_apply (coordsN D x).1.1 (coordsN D x).1.2.1 (coordsN D x).1.2.2
    (coordsN D x).2).2
  simp only [Prod.mk.eta] at h2
  rw [PsiN_coordsN hx.1] at h2
  rw [PLglob_eq _ hx]
  set c := coordsN D x with hc
  have h1 := (hx.1.psiN_apply (GfFlow Fv L x c.1).1 (GfFlow Fv L x c.1).2.1
    (GfFlow Fv L x c.1).2.2 c.2).2
  simp only [Prod.mk.eta] at h1
  rw [h1, h2]
  simp only [GfFlow, flowE_apply, gAct_fieldFlow, hF0, hFα, hFB, zero_mul, add_zero, neg_zero,
    Real.exp_zero, one_smul, fInt_zero_left, xiCoord]
  have hf := mul_fInt_add_one α (L : ℝ)
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [← hf]
  simp only [smul_add, add_smul, smul_smul, mul_add, add_mul]
  module

end Xi

section Margin

open SlicePL Sheets717 GeomIn717 Sheets717D Meas77

variable {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}

/-- `P_L` stays on the component of the point (for `r = 0`: `g_L` fixes `h`) -/
lemma comp_PLglob {D : I.CoordData dw dq} {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)}
    (hF0 : ∀ x, (Fv x).1 = 0) (L : ℤ) {x : I.G.Mt} (hx : GoodF D Pf x) :
    I.G.comp (PLglob D Pf (fun y => GfFlow Fv L y) x) = I.G.comp x := by
  have h2 := (hx.1.psiN_apply (coordsN D x).1.1 (coordsN D x).1.2.1 (coordsN D x).1.2.2
    (coordsN D x).2).1
  simp only [Prod.mk.eta] at h2
  rw [PsiN_coordsN hx.1] at h2
  rw [PLglob_eq _ hx]
  have h1 := (hx.1.psiN_apply (GfFlow Fv L x (coordsN D x).1).1
    (GfFlow Fv L x (coordsN D x).1).2.1 (GfFlow Fv L x (coordsN D x).1).2.2
    (coordsN D x).2).1
  simp only [Prod.mk.eta] at h1
  rw [h1, h2]
  simp only [GfFlow, flowE_apply, gAct_fieldFlow, hF0, zero_mul, add_zero]

end Margin

section SheetMargin

open SlicePL Sheets717 GeomIn717 Sheets717D Meas77

variable {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}

/-- the coordinates of `a_s x`: the time coordinate is shifted by `s` -/
lemma coordsN_aSL (D : I.CoordData dw dq) (s : ℝ) (x : I.G.Mt) :
    coordsN D (SL2.aSL s • x) = (((coordsN D x).1.1 + s, (coordsN D x).1.2), (coordsN D x).2) := by
  have hc : cOf D (SL2.aSL s • x) = cOf D x := by simp only [cOf, Z0_aSL]
  simp only [coordsN, hc, nrm_aSL]
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  simp only; ring

/-- `ξ` transported along the diagonal flow: `ξ(a_s x) = e^s ξ(x)` -/
lemma xiCoord_aSL (D : I.CoordData dw dq) {B : I.G.Mt → ℝ}
    (hBc : ∀ x y, qcP Pf x = qcP Pf y → B x = B y) (α s : ℝ) (x : I.G.Mt) :
    xiCoord D B α (SL2.aSL s • x) = Real.exp s * xiCoord D B α x := by
  simp only [xiCoord, coordsN_aSL, hBc _ _ (qcP_aSL s x), Real.exp_add]
  ring

end SheetMargin

end SheetInputs
end RationalBilliards
