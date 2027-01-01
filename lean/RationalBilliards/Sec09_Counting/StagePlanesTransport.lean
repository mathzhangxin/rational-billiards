/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.VectorAtVisits
import RationalBilliards.Sec09_Counting.SuccessorMainTerm

/-!
# The stage planes of the visits are transported by the deck matrices

For the stage planes `W`, `D = span(x, W)` (tex 2457–2499) and the relative planes `ℝy + Ê_i` of
Lemma 5.7: the plane at a later visit of a source is the image of the plane at the earlier visit
under the return matrix, for almost every source (`range_relPl_visit`, `ae_planeMoves_of`; tex
3687–3689, 3719–3720).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat13Disc

open Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 StageCodingV3
  StageTestsV4 StageIncV3 GeomAtlas Sat10Inc StratumDisc2 StratumExp

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

section Label

variable {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure
    (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **The plaque plane at a visit is `span(x, W)`**, `W` the stage plane of the label of the visit
(tex 2457–2469, 2510–2512) -/
theorem range_labFrame (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) {j : ℕ} {ω : unitAreaLocus A}
    (hg : ω ∈ goodAt I.G j) (hd : Module.finrank ℝ
      (Wst (lab (I.G.pr (secAtJ I.G j ω))) (I.G.comp (secAtJ I.G j ω))) = p) :
    LinearMap.range (labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin =
      Submodule.span ℝ {(rows I.G j ω).1} ⊔
        (Wst (lab (I.G.pr (secAtJ I.G j ω))) (I.G.comp (secAtJ I.G j ω))).map (I.G.secι (I.G.comp
          (secAtJ I.G j ω))) := by
  classical
  set P := atl D Wf with hP
  set q := secAtJ I.G j ω with hq
  have hqc : I.G.comp q ∈ I.G.completeC := hg.2
  have h1 : (PlaqueAtlasT.earlyPt P j ω).1.2 = (D.rd q).1 := by
    show (P.earlyPt j ω).1 = _
    rw [PlaqueAtlas.earlyPt, ite_eq_left hg]; rfl
  set a := (PlaqueAtlasT.earlyPt P j ω).1 with ha
  have hcmp : P.cmp a.2 = I.G.comp q := by rw [h1]; exact (P.hrd_ev q hqc).1
  have hac : P.cmp a.2 ∈ I.G.completeC := hcmp ▸ hqc
  have hW : LinearMap.range (P.Lsec a.2) = Wst (lab (I.G.pr q)) (I.G.comp q) := by
    have h2 : D.lbl (D.rd q).1 = lab (I.G.pr q) := by
      rw [D.rd_of_complete hqc]; exact D.lbl_codeOf hqc
    have h3 : D.cmpOf (D.rd q).1 = I.G.comp q := by
      rw [D.rd_of_complete hqc]; exact D.cmpOf_codeOf q
    have h4 := D.toLabelAtlasL.hLrange (D.rd q).1 (by
      show Module.finrank ℝ (Wst (D.lbl (D.rd q).1) (D.cmpOf (D.rd q).1)) = p
      rw [h2, h3]; exact hd)
    rw [h1]
    refine h4.trans ?_
    show Wst (D.lbl (D.rd q).1) (D.cmpOf (D.rd q).1) = _
    rw [h2, h3]
  have hι : (cmpData I.G (P.cmp a.2)).2.2 = I.G.secι (I.G.comp q) := by
    rw [hcmp]; exact (cmpData_eq hqc).2
  have hco : ∀ c : Fin (p + 1) → ℝ, labFrame I.G P a *ᵥ c =
      c 0 • ((cmpData I.G (P.cmp a.2)).1 + (cmpData I.G (P.cmp a.2)).2.2 (P.w₀ a.2)) +
        I.G.secι (I.G.comp q) (P.Lsec a.2 fun i => c i.succ) := fun c => by
    rw [labFrame_mulVec I.G P hac, coneV_apply, hι]
    rfl
  have hr := (stratum_rows I.G P hg hac).1
  rw [← ha] at hr
  have h0 : srcCone I.G P j ω 0 = 1 := rfl
  rw [hco, h0, one_smul] at hr
  rw [← hW]
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨c, rfl⟩
    rw [Matrix.mulVecLin_apply, hco]
    have e : c 0 • ((cmpData I.G (P.cmp a.2)).1 + (cmpData I.G (P.cmp a.2)).2.2 (P.w₀ a.2)) +
        I.G.secι (I.G.comp q) (P.Lsec a.2 fun i => c i.succ) = c 0 • (rows I.G j ω).1 +
        I.G.secι (I.G.comp q) (P.Lsec a.2 ((fun i => c i.succ) -
          c 0 • fun i => srcCone I.G P j ω (Fin.succ i))) := by
      rw [← hr, map_sub, map_sub, map_smul, map_smul, smul_add (c 0) (_ + _)]; abel
    rw [e]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      ⟨_, ⟨_, rfl⟩, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨srcCone I.G P j ω, (stratum_rows I.G P hg hac).1⟩
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨Fin.cons 0 z, ?_⟩
    rw [Matrix.mulVecLin_apply, hco, Fin.cons_zero, zero_smul, zero_add]
    rfl

end Label

section Transport

variable {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}

/-- **The relative planes `ℝy + Ê_i` at two visits of one source** (Lemma 5.7, second sentence, and
the equivariance of the flag under the deck group) -/
theorem range_relPl_visit (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1)) {i : ℕ}
    (hi : i ≤ (I.G.V.N - 2) / 2) {j l : ℕ} {ω : unitAreaLocus A} (hs : ω ∈ μ.support)
    (hr : I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) (SL2.aSL (-(j : ℝ)) • ω))
    (hr' : I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) (SL2.aSL (-((j + l : ℕ) : ℝ)) • ω)) :
    LinearMap.range (I.relPl FI Fl i (secAtJ I.G (j + l) ω)).mulVecLin =
      (LinearMap.range (I.relPl FI Fl i (secAtJ I.G j ω)).mulVecLin).map
        (I.G.ρ (γint I.G j (j + l) ω)).toLinearMap := by
  set γ := γint I.G j (j + l) ω with hγ
  have hsj : ∀ k : ℕ, I.G.pr (secAtJ I.G k ω) = SL2.aSL (-(k : ℝ)) • ω := fun k =>
    I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 hs)
  have h1 := I.G.deckElt_spec (SL2.aSL (((j + l : ℕ) : ℝ) - j)) hr'.1.1
  have hx : SL2.aSL (((j + l : ℕ) : ℝ) - j) • SL2.aSL (-((j + l : ℕ) : ℝ)) • ω =
      SL2.aSL (-(j : ℝ)) • ω := by
    rw [smul_aSL_aSL]; congr 2; ring
  rw [hx] at h1
  have h2 : γ • secAtJ I.G j ω = SL2.aSL (((j + l : ℕ) : ℝ) - j) • secAtJ I.G (j + l) ω := h1
  have hg1 : I.G.pr (secAtJ I.G j ω) ∈ I.G.good := by rw [hsj]; exact hr.1.1
  rw [Top34.map_range_of_deck γ _ _ (Top34.relPl_deck FI Fl i γ hg1)]
  have hp : I.Good57 FI Fl Kc Γm Γp (γ • secAtJ I.G j ω) :=
    hr.2 _ (by rw [I.G.pr_deck, hsj])
  have hp' : I.Good57 FI Fl Kc Γm Γp (secAtJ I.G (j + l) ω) := hr'.2 _ (hsj _)
  refine FlagFlow.range_relPl_eq_of_diag I hRd hgap hi (-(((j + l : ℕ) : ℝ) - j)) hp hp' ?_
  rw [neg_neg, h2]

variable {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

lemma measurableSet_planeMoves {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (P : PlaqueAtlas I.G Wf p) (j l : ℕ) :
    MeasurableSet {ω | LinearMap.range (labFrame I.G P
        (PlaqueAtlasT.earlyPt P (j + l) ω).1).mulVecLin =
      (LinearMap.range (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin).map
        (I.G.ρ (γint I.G j (j + l) ω)).toLinearMap} := by
  have hM : ∀ k : ℕ, Measurable fun ω => labFrame I.G P (PlaqueAtlasT.earlyPt P k ω).1 := fun k =>
    (measurable_labFrame I.G P).comp (PlaqueAtlasT.measurable_earlyPt P k).fst
  have hγ : Measurable fun ω => (flatOf I.G (γint I.G j (j + l) ω)).mat :=
    (measurable_from_top (f := fun t : FlatT I.G => t.mat)).comp
      (measurable_flat_deck I.G (SL2.aSL (((j + l : ℕ) : ℝ) - j)) (SL2.aSL (-((j + l : ℕ) : ℝ)))
        fun γ => flatOf I.G γ)
  have hN : Measurable fun ω => (flatOf I.G (γint I.G j (j + l) ω)).mat *
      labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 := Sat10Len.meas_mul hγ (hM j)
  have hcol : ∀ {f : unitAreaLocus A → Matrix (Fin I.G.V.dV) (Fin (p + 1)) ℝ}, Measurable f →
      ∀ k, Measurable fun ω => (f ω).col k := fun hf k =>
    measurable_pi_iff.2 fun i => hf.eval_matrix
  have hr : ∀ {M : Matrix (Fin I.G.V.dV) (Fin (p + 1)) ℝ}
      {E : Submodule ℝ (Fin I.G.V.dV → ℝ)}, (∀ k, M.col k ∈ E) → LinearMap.range M.mulVecLin ≤ E :=
    fun {M E} h => by
      rintro _ ⟨u, rfl⟩
      have e2 : M *ᵥ u = ∑ k, u k • M.col k := by
        ext i
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [Matrix.mulVecLin_apply, e2]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h k)
  have e : {ω | LinearMap.range (labFrame I.G P (PlaqueAtlasT.earlyPt P (j + l) ω).1).mulVecLin =
      (LinearMap.range (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin).map
        (I.G.ρ (γint I.G j (j + l) ω)).toLinearMap} =
      (⋂ k : Fin (p + 1), {ω | (labFrame I.G P (PlaqueAtlasT.earlyPt P (j + l) ω).1).col k ∈
        LinearMap.range ((flatOf I.G (γint I.G j (j + l) ω)).mat *
          labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin}) ∩
      ⋂ k : Fin (p + 1), {ω | ((flatOf I.G (γint I.G j (j + l) ω)).mat *
          labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).col k ∈
        LinearMap.range (labFrame I.G P (PlaqueAtlasT.earlyPt P (j + l) ω).1).mulVecLin} := by
    ext ω
    rw [mem_ofPred_eq, Top34.map_range_of_deck (γint I.G j (j + l) ω) _
      ((flatOf I.G (γint I.G j (j + l) ω)).mat * labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1)
      (fun c => by rw [← mulVec_mulVec, flatOf_mat, flatHom_mulVec])]
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨fun k => ?_, fun k => ?_⟩
      · rw [← h]; exact ⟨Pi.single k 1, by
          rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]⟩
      · rw [h]; exact ⟨Pi.single k 1, by
          rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]⟩
    · rintro ⟨h1, h2⟩
      exact le_antisymm (hr h1) (hr h2)
  rw [e]
  exact (MeasurableSet.iInter fun k => Sat12Mix.measurableSet_mem_range.preimage
    ((hcol (hM (j + l)) k).prodMk hN)).inter
    (MeasurableSet.iInter fun k => Sat12Mix.measurableSet_mem_range.preimage
      ((hcol hN k).prodMk (hM (j + l))))

/-- **The planes of almost every source of the stage are transported**, for a family of planes that
is read at almost every marked point as `V₀ S(η) (ℝy + Ê_i)`, `V₀` compatible with the deck group -/
theorem ae_planeMoves_of (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) {i : ℕ} (hi : i ≤ (I.G.V.N - 2) / 2)
    (V₀ : Submodule ℝ (Fin I.G.V.dV → ℝ) → Submodule ℝ (Fin I.G.V.dV → ℝ) →
      Submodule ℝ (Fin I.G.V.dV → ℝ))
    (hV : ∀ (γ : I.G.Γ) (T R : Submodule ℝ (Fin I.G.V.dV → ℝ)), T ≤ I.G.V.K →
      V₀ T (R.map (I.G.ρ γ).toLinearMap) = (V₀ T R).map (I.G.ρ γ).toLinearMap)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hpl : ∀ᵐ z ∂ν, lab z ∈ S → ∀ j : ℕ, ∀ᵐ q ∂(I.G.lift (bwd j (lab z))),
      I.G.comp q ∈ I.G.completeC →
        Module.finrank ℝ (Wst (bwd j (lab z)) (I.G.comp q)) = p ∧
        (Wst (bwd j (lab z)) (I.G.comp q)).map (I.G.secι (I.G.comp q)) =
          V₀ (I.relStab (bwd j (lab z))) (LinearMap.range (I.relPl FI Fl i q).mulVecLin)) :
    ∀ᵐ ω ∂ν, lab ω ∈ S → ω ∈ PlaneMoves I.G (atl D Wf) := by
  have hL := labelData_of_isLabelling ν hU lab h₀
  have hsup : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y), x ∈ μ.support := fun j => by
    rw [ae_map_iff (p := fun x => x ∈ μ.support) (measurable_aSL j).aemeasurable
      (Measure.isClosed_support (μ := μ)).measurableSet]
    exact (ae_iff.2 hνM).mono fun x hx => (I.G.smul_mem_support_iff _ _).2 hx
  have hvs := ae_visit_of_ae hU h₀ hE hsup
  have hvc := ae_visit_of_ae hU h₀ hE (Sat8Rel.ae_complete_earlier ν hνC)
  have hvr := ae_visit_of_ae hU h₀ hE hRν
  have hself := ae_self_visit hU h₀ hE
  suffices h : ∀ j l : ℕ, ∀ᵐ ω ∂ν, lab ω ∈ S → LinearMap.range (labFrame I.G (atl D Wf)
        (PlaqueAtlasT.earlyPt (atl D Wf) (j + l) ω).1).mulVecLin =
      (LinearMap.range (labFrame I.G (atl D Wf)
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin).map
        (I.G.ρ (γint I.G j (j + l) ω)).toLinearMap by
    filter_upwards [ae_all_iff.2 fun j => ae_all_iff.2 (h j)] with ω h1 h2 j l using h1 j l h2
  intro j l
  set B : Set (unitAreaLocus A) := {ω | lab ω ∈ S → LinearMap.range (labFrame I.G (atl D Wf)
        (PlaqueAtlasT.earlyPt (atl D Wf) (j + l) ω).1).mulVecLin =
      (LinearMap.range (labFrame I.G (atl D Wf)
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin).map
        (I.G.ρ (γint I.G j (j + l) ω)).toLinearMap} with hB
  have hBm : MeasurableSet B := by
    have h1 := (hL.meas hSm).compl.union (measurableSet_planeMoves (atl D Wf) j l)
    refine (congrArg MeasurableSet ?_).mp h1
    ext ω
    simp only [hB, mem_union, mem_compl_iff, mem_preimage, mem_ofPred_eq]
    tauto
  suffices hz : ∀ᵐ z ∂ν, ∀ᵐ ω ∂(lab z), ω ∈ B by
    have h1 : ν.bind lab Bᶜ = 0 := by
      rw [Measure.bind_apply hBm.compl hL.meas.aemeasurable]
      exact (lintegral_congr_ae (hz.mono fun z h => ae_iff.1 h)).trans lintegral_zero
    rw [← hL.bind] at h1
    exact ae_iff.2 h1
  filter_upwards [hpl, hvs, hvc, hvr, hself, hL.atom] with z h1 h2 h3 h4 h5 h6
  by_cases hzS : lab z ∈ S
  swap
  · filter_upwards [h6] with x hx hxS
    exact absurd (hx ▸ hxS) hzS
  -- the facts at one visit, at almost every point of the label
  have hvis : ∀ k : ℕ, ∀ᵐ ω ∂(lab z), SL2.aSL (-(k : ℝ)) • ω ∈ μ.support ∧
      I.G.comp (secAtJ I.G k ω) ∈ I.G.completeC ∧
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) (SL2.aSL (-(k : ℝ)) • ω) ∧
      Module.finrank ℝ (Wst (lab (I.G.pr (secAtJ I.G k ω))) (I.G.comp (secAtJ I.G k ω))) = p ∧
      (Wst (lab (I.G.pr (secAtJ I.G k ω))) (I.G.comp (secAtJ I.G k ω))).map
        (I.G.secι (I.G.comp (secAtJ I.G k ω))) = V₀ (I.relStab (lab z))
          (LinearMap.range (I.relPl FI Fl i (secAtJ I.G k ω)).mulVecLin) := fun k => by
    have e1 := Sat12Mix.ae_sec_of_ae_lift (bwd k (lab z)) (h2 k) (h3 k) (h1 hzS k)
    have e2 : ∀ᵐ x ∂(bwd k (lab z)), x ∈ μ.support ∧ I.G.comp (I.G.sec x) ∈ I.G.completeC ∧
        I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x ∧
        Module.finrank ℝ (Wst (lab (I.G.pr (I.G.sec x))) (I.G.comp (I.G.sec x))) = p ∧
        (Wst (lab (I.G.pr (I.G.sec x))) (I.G.comp (I.G.sec x))).map
          (I.G.secι (I.G.comp (I.G.sec x))) = V₀ (I.relStab (lab z))
            (LinearMap.range (I.relPl FI Fl i (I.G.sec x)).mulVecLin) := by
      filter_upwards [e1, h2 k, h3 k, h4 k, (h5 k).2] with x a1 a2 a3 a4 a5
      have a6 := I.G.pr_sec x a2
      have a7 := a3 _ a6
      obtain ⟨b1, b2⟩ := a1 a7
      refine ⟨a2, a7, a4, ?_, ?_⟩
      · rw [a6, a5]; exact b1
      · rw [a6, a5, b2, bwd, FlagFlow.relStab_map_aSL]
    exact ae_of_ae_map (measurable_aSL k).aemeasurable e2
  filter_upwards [hvis j, hvis (j + l)] with ω h7 h8 _
  obtain ⟨a1, a2, a3, a4, a5⟩ := h7
  obtain ⟨b1, b2, b3, b4, b5⟩ := h8
  have hs : ω ∈ μ.support := (I.G.smul_mem_support_iff _ _).1 a1
  have hg : ω ∈ I.G.good := (I.G.smul_mem_good_iff _ _).1 a3.1.1
  rw [range_labFrame D Wf ⟨hs, a2⟩ a4, range_labFrame D Wf ⟨hs, b2⟩ b4, a5, b5,
    range_relPl_visit hRd hgap hi hs a3 b3, hV _ _ _ (I.relStab_le_K _), Submodule.map_sup]
  congr 1
  rw [(rows_transport I.G j (j + l) hg).2, Submodule.span_singleton_smul_eq
    (IsUnit.mk0 _ (Real.exp_pos _).ne'), Submodule.map_span, image_singleton]
  rfl

end Transport

end Sat13Disc
end RationalBilliards
