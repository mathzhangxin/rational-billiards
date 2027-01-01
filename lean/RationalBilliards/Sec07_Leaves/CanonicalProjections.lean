/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec12_Closing.ClosingArgument

/-!
# The canonical projections of a stage under the deck group

The components all of whose deck images are complete (`CmpD`); the plane `W⁺ = K + ℝy + Ê_{ℓ+1}` is
carried by the deck matrices (`map_range_WplusF_deck`), and so are the canonical projections, at
almost every centre (`ae_peq_canon`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

/-! ## 2. The deck action on the coset index of Lemma 7.17

The action is defined on the **deck-complete components** `CmpD` (complete components all of whose
deck images are complete), a measurable (countable deck group), deck-invariant
(`DeckPermutesComponents`) set which contains the component of almost every centre (Lemma 7.2
a.s. and the deck invariance of the counting lift). -/

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts PlaqueLabel StratumInputs

namespace Top36

section QcPDeckD

open GeomCoords Top35

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

variable (I) in
/-- the **deck-complete components**: complete components whose deck images are all complete
(read at the chart origin `Φ_b 0`) -/
def CmpD : Set I.G.Cmp :=
  I.G.completeC ∩ ⋂ γ : I.G.Γ, (fun b => I.G.comp (γ • I.G.Φ b 0)) ⁻¹' I.G.completeC

lemma mem_CmpD {b : I.G.Cmp} :
    b ∈ CmpD I ↔ b ∈ I.G.completeC ∧ ∀ γ : I.G.Γ, I.G.comp (γ • I.G.Φ b 0) ∈ I.G.completeC := by
  simp only [CmpD, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]

lemma measurableSet_CmpD (GD : GeomData I) : MeasurableSet (CmpD I) := by
  have := I.G.countΓ
  exact I.G.measurableSet_completeC.inter (MeasurableSet.iInter fun γ =>
    (I.G.measurable_comp.comp ((I.G.deck_cont γ).measurable.comp (measurable_Φ0 GD)))
      I.G.measurableSet_completeC)

/-- the component of a centre all of whose deck images have complete components is
deck-complete -/
lemma comp_mem_CmpD {p : I.G.Mt} (hp : ∀ γ : I.G.Γ, I.G.comp (γ • p) ∈ I.G.completeC)
    (hdeck : I.G.DeckPermutesComponents) : I.G.comp p ∈ CmpD I := by
  have h1 : I.G.comp p ∈ I.G.completeC := by simpa using hp 1
  refine mem_CmpD.2 ⟨h1, fun γ => ?_⟩
  rw [hdeck γ _ _ (I.G.comp_Φ _ h1 0)]
  exact hp γ

variable (I) in
/-- the normalized deck-complete components -/
def NCmpD : Set I.G.Cmp := {b | b ∈ CmpD I ∧ nrm I (I.G.Φ b 0) = 0}

lemma measurableSet_NCmpD (GD : GeomData I) : MeasurableSet (NCmpD I) :=
  (measurableSet_CmpD GD).inter
    (measurableSet_eq_fun (measurable_nrm.comp (measurable_Φ0 GD)) measurable_const)

open Classical in
/-- **The deck action on normalized deck-complete components**: `b ↦ comp (γ a_{rN} Φ_b 0)` on
`NCmpD`, the identity elsewhere. -/
noncomputable def cmpND (γ : I.G.Γ) (b : I.G.Cmp) : I.G.Cmp :=
  if b ∈ NCmpD I then I.G.comp (γ • SL2.aSL (rN γ b) • I.G.Φ b 0) else b

lemma measurable_cmpND (GD : GeomData I) (γ : I.G.Γ) : Measurable (cmpND (I := I) γ) := by
  classical
  have h1 : Measurable fun b : I.G.Cmp => (SL2.aSL (rN γ b), I.G.Φ b 0) :=
    (SL2.continuous_aSL.measurable.comp (measurable_rN GD γ)).prodMk (measurable_Φ0 GD)
  have h2 : Measurable fun b : I.G.Cmp => I.G.comp (γ • SL2.aSL (rN γ b) • I.G.Φ b 0) :=
    I.G.measurable_comp.comp ((I.G.deck_cont γ).measurable.comp (I.G.act_cont.measurable.comp h1))
  exact Measurable.ite (measurableSet_NCmpD GD) h2 measurable_id

/-- **`NCmpD` is deck invariant** (no input: `DeckPermutesComponents`, the action of `a_t` on
components and Lemma 7.7 `complete_τa`) -/
lemma cmpND_mem (hdeck : I.G.DeckPermutesComponents) (γ : I.G.Γ) {b : I.G.Cmp}
    (hb : b ∈ NCmpD I) : cmpND γ b ∈ NCmpD I := by
  classical
  simp only [cmpND, hb, ↓reduceIte]
  obtain ⟨hbc, hball⟩ := mem_CmpD.1 hb.1
  have hc : I.G.comp (γ • SL2.aSL (rN γ b) • I.G.Φ b 0) ∈ I.G.completeC := by
    rw [comp_deck_aSL]
    exact I.G.complete_τa _ _ (hball γ)
  refine ⟨mem_CmpD.2 ⟨hc, fun γ' => ?_⟩, ?_⟩
  · rw [hdeck γ' _ _ (I.G.comp_Φ _ hc 0), smul_smul, comp_deck_aSL]
    exact I.G.complete_τa _ _ (hball (γ' * γ))
  · rw [Top35.nrm_eq_of_comp (I.G.comp_Φ _ hc 0), I.G.deck_comm, nrm_aSL]
    simp [rN]

lemma cmpND_inv (hdeck : I.G.DeckPermutesComponents) (γ : I.G.Γ) (b : I.G.Cmp) :
    cmpND γ⁻¹ (cmpND γ b) = b := by
  classical
  by_cases hb : b ∈ NCmpD I
  · have hb' := cmpND_mem hdeck γ hb
    set x := I.G.Φ b 0
    set s := rN γ b
    have hb'' : I.G.comp (γ • SL2.aSL s • x) ∈ NCmpD I := by
      simpa only [cmpND, hb, ↓reduceIte] using hb'
    have e1 : cmpND γ b = I.G.comp (γ • SL2.aSL s • x) := by
      simp only [cmpND, hb, ↓reduceIte]
      exact rfl
    rw [e1]
    simp only [cmpND, hb'', ↓reduceIte]
    set b' := I.G.comp (γ • SL2.aSL s • x)
    have hc1 : I.G.comp (I.G.Φ b' 0) = I.G.comp (γ • SL2.aSL s • x) :=
      I.G.comp_Φ _ hb''.1.1 0
    have hc2 : I.G.comp (γ⁻¹ • I.G.Φ b' 0) = I.G.comp (SL2.aSL s • x) := by
      rw [hdeck γ⁻¹ _ _ hc1, inv_smul_smul]
    have hr : rN γ⁻¹ b' = -s := by
      change nrm I (γ⁻¹ • I.G.Φ b' 0) = -s
      rw [Top35.nrm_eq_of_comp hc2, nrm_aSL, hb.2, zero_sub]
    rw [hr, comp_deck_aSL, hc2, ← I.G.comp_a, smul_smul, SL2.aSL_mul, neg_add_cancel,
      SL2.aSL_zero, one_smul]
    exact I.G.comp_Φ b hb.1.1 0
  · have e : cmpND γ b = b := by simp only [cmpND, hb, ↓reduceIte]
    rw [e]
    simp only [cmpND, hb, ↓reduceIte]

variable (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)

/-- The matrix `Mq` for the deck-complete components -/
noncomputable def MqD (γ : I.G.Γ) (b : I.G.Cmp) : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  Real.exp (rN γ b) • (PB Pf (cmpND γ b) * ρM γ * PB Pf b +
    (1 - PB Pf (cmpND γ b)) * ρM γ * (1 - PB Pf b))

/-- `MqD` where it is invertible, `1` elsewhere -/
noncomputable def TmDD (γ : I.G.Γ) (b : I.G.Cmp) : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  haveI := Classical.dec ((MqD Pf γ b).det ≠ 0)
  if (MqD Pf γ b).det ≠ 0 then MqD Pf γ b else 1

lemma det_TmDD_ne_zero (γ : I.G.Γ) (b : I.G.Cmp) : (TmDD Pf γ b).det ≠ 0 := by
  unfold TmDD
  split_ifs with h
  · exact h
  · simp

lemma measurable_MqD (GD : GeomData I) (hPm : Measurable Pf) (γ : I.G.Γ) :
    Measurable (MqD Pf γ) := by
  have hP : Measurable (PB Pf) := hPm.comp (measurable_Φ0 GD)
  have hP' : Measurable fun b => PB Pf (cmpND γ b) := hP.comp (measurable_cmpND GD γ)
  have hN : Measurable fun b => PB Pf (cmpND γ b) * ρM γ * PB Pf b +
      (1 - PB Pf (cmpND γ b)) * ρM γ * (1 - PB Pf b) :=
    (measurable_matrix_mul (measurable_matrix_mul hP' measurable_const) hP).add
      (measurable_matrix_mul (measurable_matrix_mul (measurable_const.sub hP') measurable_const)
        (measurable_const.sub hP))
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [MqD, Matrix.smul_apply, smul_eq_mul]
  exact (Real.measurable_exp.comp (measurable_rN GD γ)).mul hN.eval_matrix

lemma measurable_TmDD (GD : GeomData I) (hPm : Measurable Pf) (γ : I.G.Γ) :
    Measurable (TmDD Pf γ) := by
  classical
  have hM := measurable_MqD Pf GD hPm γ
  have hS : MeasurableSet {b | (MqD Pf γ b).det ≠ 0} :=
    (measurable_matrix_det hM) (measurableSet_singleton 0).compl
  exact Measurable.ite hS hM measurable_const

/-- **The deck action on the enlarged coset index as a measurable equivalence, without `hcd`**:
`(b, v) ↦ (cmpND γ b, TmDD γ b · v)`. -/
noncomputable def τdD (GD : GeomData I) (hdeck : I.G.DeckPermutesComponents)
    (hPm : Measurable Pf) (γ : I.G.Γ) :
    (I.G.Cmp × (Fin I.G.V.dV → ℝ)) ≃ᵐ (I.G.Cmp × (Fin I.G.V.dV → ℝ)) where
  toFun x := (cmpND γ x.1, TmDD Pf γ x.1 *ᵥ x.2)
  invFun y := (cmpND γ⁻¹ y.1, (TmDD Pf γ (cmpND γ⁻¹ y.1))⁻¹ *ᵥ y.2)
  left_inv x := by
    simp only [cmpND_inv hdeck]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.2 (det_TmDD_ne_zero Pf γ x.1)), Matrix.one_mulVec]
  right_inv y := by
    have e : cmpND γ (cmpND γ⁻¹ y.1) = y.1 := by
      simpa only [inv_inv] using cmpND_inv hdeck γ⁻¹ y.1
    simp only [e]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.2 (det_TmDD_ne_zero Pf γ _)), Matrix.one_mulVec]
  measurable_toFun := ((measurable_cmpND GD γ).comp measurable_fst).prodMk
    (CoordData.measurable_mulVec_gen ((measurable_TmDD Pf GD hPm γ).comp measurable_fst)
      measurable_snd)
  measurable_invFun := by
    have hc : Measurable fun y : I.G.Cmp × (Fin I.G.V.dV → ℝ) => cmpND γ⁻¹ y.1 :=
      (measurable_cmpND GD γ⁻¹).comp measurable_fst
    exact hc.prodMk (CoordData.measurable_mulVec_gen
      (measurable_matrix_inv ((measurable_TmDD Pf GD hPm γ).comp hc)) measurable_snd)

/-- **`hτd` for the enlarged coset index of Lemma 7.17, without `hcd`**: the deck maps act on
`qcP Pf` through `τdD`, at almost every centre. Hypotheses: `GD, hdeck` (G, existing); `hPm, hPc`
(D, as in `Stage717.stageCF`); `hcompl` (Lemma 7.2 a.s.); `hPidem` (D: `Pf` is a projection at the
normalized centres, tex 2407–2409); `hPeq` (D: the kernel of the projection at the normalized
centre is carried by the deck matrices, tex 2674–2678).  For the canonical family
`pfOfCn (1 − PplusC)` the last two are proved (`pidem_canon`, `ae_peq_canon`, §3). -/
theorem ae_qcP_deckD (GD : GeomData I) (hdeck : I.G.DeckPermutesComponents) (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q') (η : Measure (unitAreaLocus A))
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hPidem : ∀ᵐ p ∂(I.G.lift η), Pf (Z0 I p) * Pf (Z0 I p) = Pf (Z0 I p))
    (hPeq : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ v, Pf (Z0 I p) *ᵥ v = 0 →
      Pf (Z0 I (γ • p)) *ᵥ I.G.ρ γ v = 0) (γ : I.G.Γ) :
    ∀ᵐ p ∂(I.G.lift η), qcP Pf (γ • p) = τdD Pf GD hdeck hPm γ (qcP Pf p) := by
  classical
  have := I.G.countΓ
  have hall : ∀ᵐ p ∂(I.G.lift η), ∀ γ' : I.G.Γ, I.G.comp (γ' • p) ∈ I.G.completeC :=
    ae_all_iff.2 fun γ' => I.ae_deck_of_ae η γ' hcompl
  filter_upwards [hall, hPidem, I.ae_deck_of_ae η γ hPidem, hPeq γ,
    I.ae_deck_of_ae η γ (hPeq γ⁻¹)] with p hp hi hi' he he'
  simp only [inv_smul_smul] at he'
  set b := I.G.comp (Z0 I p) with hbdef
  have hZp : Z0 I p = SL2.aSL (nrm I p) • p := rfl
  have hZall : ∀ γ' : I.G.Γ, I.G.comp (γ' • Z0 I p) ∈ I.G.completeC := fun γ' => by
    rw [hZp, comp_deck_aSL]; exact I.G.complete_τa _ _ (hp γ')
  have hb1 : b ∈ CmpD I := comp_mem_CmpD hZall hdeck
  have hb : b ∈ NCmpD I := by
    refine ⟨hb1, ?_⟩
    rw [Top35.nrm_eq_of_comp (I.G.comp_Φ b hb1.1 0), hZp, nrm_aSL, sub_self]
  have hcb : I.G.comp (I.G.Φ b 0) = I.G.comp (Z0 I p) := I.G.comp_Φ b hb1.1 0
  set s := rN γ b with hsdef
  have hs : s = nrm I (γ • p) - nrm I p := by
    rw [hsdef, rN, Top35.nrm_eq_of_comp (hdeck γ _ _ hcb), hZp, I.G.deck_comm, nrm_aSL]
  have hZ : Z0 I (γ • p) = γ • SL2.aSL s • Z0 I p := by
    rw [hZp, I.G.deck_comm, I.G.deck_comm, smul_smul, SL2.aSL_mul, hs, sub_add_cancel]
    rfl
  have hcN : cmpND γ b = I.G.comp (Z0 I (γ • p)) := by
    have e : cmpND γ b = I.G.comp (γ • SL2.aSL s • I.G.Φ b 0) := by
      simp only [cmpND, hb, ↓reduceIte]
      exact rfl
    rw [e, comp_deck_aSL, hdeck γ _ _ hcb, ← comp_deck_aSL, hZ]
  have hb' := cmpND_mem hdeck γ hb
  have hP : PB Pf b = Pf (Z0 I p) := hPc _ _ hcb
  have hP' : PB Pf (cmpND γ b) = Pf (Z0 I (γ • p)) :=
    hPc _ _ ((I.G.comp_Φ _ hb'.1.1 0).trans hcN)
  have hdev : (I.G.dev (Z0 I (γ • p))).1 = Real.exp s • I.G.ρ γ (I.G.dev (Z0 I p)).1 := by
    rw [hZ, I.G.dev_deck, I.G.dev_aSL, map_smul]
  have hk : ∀ v, Pf (Z0 I p) *ᵥ v = 0 → Pf (Z0 I (γ • p)) *ᵥ (ρM γ *ᵥ v) = 0 := fun v hv => by
    rw [ρM_mulVec]; exact he v hv
  have hk' : ∀ v, Pf (Z0 I (γ • p)) *ᵥ v = 0 → Pf (Z0 I p) *ᵥ (ρM γ⁻¹ *ᵥ v) = 0 :=
    fun v hv => by rw [ρM_mulVec]; exact he' v hv
  obtain ⟨hdet, hmap⟩ := Mq_facts (s := s) (ρM_inv_mul γ) hi hi' hk hk'
  have hMq : MqD Pf γ b = Real.exp s • (Pf (Z0 I (γ • p)) * ρM γ * Pf (Z0 I p) +
      (1 - Pf (Z0 I (γ • p))) * ρM γ * (1 - Pf (Z0 I p))) := by
    rw [MqD, hP, hP']
  have hT : TmDD Pf γ b = MqD Pf γ b := by
    unfold TmDD
    rw [hMq]
    simp only [hdet, ne_eq, not_false_eq_true, ↓reduceIte]
  change (I.G.comp (Z0 I (γ • p)), Pf (Z0 I (γ • p)) *ᵥ (I.G.dev (Z0 I (γ • p))).1) =
    (cmpND γ b, TmDD Pf γ b *ᵥ (Pf (Z0 I p) *ᵥ (I.G.dev (Z0 I p)).1))
  refine Prod.ext hcN.symm ?_
  change _ = TmDD Pf γ b *ᵥ (Pf (Z0 I p) *ᵥ (I.G.dev (Z0 I p)).1)
  rw [hT, hMq, hmap, hdev, Matrix.mulVec_smul, ρM_mulVec]

end QcPDeckD

end Top36
end Thm18
end RationalBilliards

/-! ## 3. `hPidem`, `hPeq` for the canonical projection family

For the canonical label-free family `Pf = pfOfCn (1 − PplusC)` of `CanonPlanes` (the projection
of `StageFrames`, `CanonPlanes.stageFrames_DposC`; `PplusC` is the canonical component projection
onto `W⁺ = K + ℝy + Ê_{ℓ+1}` through `cnProjν`), the two (D) facts asked by `ae_qcP_deckD` are
proved: `pidem_canon` (everywhere: `cnProjν` is an orthogonal projection) and `ae_peq_canon` (at
almost every centre of almost every label: `PplusC` reads the point field `ptWplus`
(`CanonPlanes.ae_PplusC_eq`, Lemma 5.7 on normalized components), whose range `K ⊕ (ℝy + Ê_{ℓ+1})`
is carried by the deck matrices: `ρ_K` and the deck equivariance of the lifted flag
`Top34.relPl_deck`). -/

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli StratumInputs GeomCoords

namespace Top36

section CanonPf

open CanonStage CanonData CanonStageData CanonPlanes FlatGr Top35

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}
  [PolishSpace (unitAreaLocus A)] (I7 : Sec7Inputs I.G) (GD : GeomData I)
  (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)

omit [PolishSpace (unitAreaLocus A)] in
/-- **`hPidem` for the canonical family** (D, proved): `pfOfCn (1 − PplusC)` is an idempotent at
every centre (`cnProjν` is an orthogonal projection, `isOrthProj_cnProjν`). -/
theorem pidem_canon (ν : Measure (unitAreaLocus A)) (ℓ : ℕ) (q : I.G.Mt) :
    pfOfCn (fun b => 1 - PplusC I7 GD FI Fl ν ℓ b) q *
      pfOfCn (fun b => 1 - PplusC I7 GD FI Fl ν ℓ b) q =
      pfOfCn (fun b => 1 - PplusC I7 GD FI Fl ν ℓ b) q :=
  (isOrthProj_cnProjν I7 GD ν _ (cn I q)).compl.idem

/-- a vector killed by `1 − projOf M` lies in the range of `M` -/
lemma mem_range_of_compl_projOf {n k : ℕ} {M : Matrix (Fin n) (Fin k) ℝ} {v : Fin n → ℝ}
    (hv : (1 - projOf M) *ᵥ v = 0) : v ∈ LinearMap.range M.mulVecLin := by
  refine ⟨((M.transpose * M)⁻¹ * M.transpose) *ᵥ v, ?_⟩
  have e : v = projOf M *ᵥ v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    exact hv
  change M *ᵥ (((M.transpose * M)⁻¹ * M.transpose) *ᵥ v) = v
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  exact e.symm

/-- `1 − projOf M` kills the range of `M` when `gramDet M > 0` -/
lemma compl_projOf_of_mem {n k : ℕ} {M : Matrix (Fin n) (Fin k) ℝ} (hM : 0 < gramDet M)
    {w : Fin n → ℝ} (hw : w ∈ LinearMap.range M.mulVecLin) : (1 - projOf M) *ᵥ w = 0 := by
  obtain ⟨u, rfl⟩ := hw
  change (1 - projOf M) *ᵥ (M *ᵥ u) = 0
  rw [Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, projOf_mul_self hM, sub_self,
    Matrix.zero_mulVec]

/-- **the plane `W⁺ = K + ℝy + Ê_{ℓ+1}` is carried by the deck matrices** over the good locus -/
lemma map_range_WplusF_deck (ℓ : ℕ) (γ : I.G.Γ) {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good)
    {v : Fin I.G.V.dV → ℝ} (hv : v ∈ LinearMap.range (WplusF FI Fl (ℓ + 1) p).mulVecLin) :
    I.G.ρ γ v ∈ LinearMap.range (WplusF FI Fl (ℓ + 1) (γ • p)).mulVecLin := by
  rw [range_WplusF] at hv ⊢
  obtain ⟨k, hk, w, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add, I.G.ρ_K γ k hk]
  refine Submodule.add_mem_sup hk ⟨c, ?_⟩
  change I.relPl FI Fl (ℓ + 1) (γ • p) *ᵥ c = I.G.ρ γ (I.relPl FI Fl (ℓ + 1) p *ᵥ c)
  exact Top34.relPl_deck FI Fl (ℓ + 1) γ hp c

/-- **`hPeq` for the canonical family** (D, proved): at almost every centre `p` of almost every
label, a vector killed by `Pf(Z₀ p)` (i.e. in `W⁺(p)`) is carried by `ρ_γ` into the kernel of
`Pf(Z₀(γ p))`.  Hypotheses: those of `CanonPlanes.ae_PplusC_eq` (`hRd` (G); `hgap`; `hlab`, `hbind`
(D: labels); `hRν`, `hcomplν`; `hℓ` (D)) and `hRl` (the reading predicate of Lemma 5.7 for almost
every point of almost every label, `top3`). -/
theorem ae_peq_canon (hFl : ∀ k hk, Measurable (Fl k hk)) (Kc : ℕ → Set (unitAreaLocus A))
    (Γm Γp : ℕ → ℝ) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    (hbind : ν = ν.bind lab) (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcomplν : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hRl : ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    {ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) :
    ∀ᵐ z ∂ν, ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift (lab z)), ∀ v,
      pfOfCn (fun b => 1 - PplusC I7 GD FI Fl ν ℓ b) (Z0 I p) *ᵥ v = 0 →
      pfOfCn (fun b => 1 - PplusC I7 GD FI Fl ν ℓ b) (Z0 I (γ • p)) *ᵥ I.G.ρ γ v = 0 := by
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  filter_upwards [ae_PplusC_eq I7 GD FI Fl hFl Kc Γm Γp hRd hgap hlab hbind hRν hcomplν hℓ, hRl]
    with z hz hzR γ
  have hgood : ∀ᵐ p ∂(I.G.lift (lab z)), I.G.pr p ∈ I.G.good :=
    I.ae_lift_of_ae (lab z) (hzR.mono fun x hx p hp => hp ▸ hx.1.1)
  filter_upwards [hz, I.ae_deck_of_ae (lab z) γ hz, hgood] with p hP hP' hg v hv
  have hg' : I.G.pr (γ • p) ∈ I.G.good := by rw [I.G.pr_deck]; exact hg
  simp only [pfOfCn, cn_Z0] at hv ⊢
  rw [hP, ptWplus] at hv
  rw [hP', ptWplus]
  exact compl_projOf_of_mem (gramDet_WplusF_pos FI Fl (by omega) hg')
    (map_range_WplusF_deck FI Fl ℓ γ hg (mem_range_of_compl_projOf hv))

end CanonPf

end Top36
end Thm18
end RationalBilliards

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction
