/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.ChartInterface
import RationalBilliards.Sec07_Leaves.LabelsGeneric

/-!
# Corollary 5.9 for the splitting at a stage

`StratumInputs.qnPin` is the size `θ_j = ‖q_j‖` of the paper's terminal right inverse of
`F_{r+1}/F_r`, read at a point; `StratumInputs.tightSeq_qnPin_stage`: it is tight on the stage
measures, from the hypotheses of Theorem 1.10 (Corollary 5.9); for `k = 1` it is bounded by `1`
(`tightSeq_qnPin_zero`). Paper: tex 2614–2626, 4111–4116, 2065–2080, 3364.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards

namespace Thm18

open Dynamics Moduli Cor59Alg MixedCase Cover Cover.FlatBundle StageChartsV2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

namespace StratumInputs

variable (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)

/-- **The terminal representative of `F/G`** ("Take a terminal right inverse `σ_*`"; "On compact
terminal hits the chosen representative gives a splitting", tex 2003, 2066): for the flag planes
`G_Y = Fg Y ⊂ F_Y = Fk Y`, the first nonzero residual of a column of the frame of `F_Y` modulo
`G_Y` (`Cor59Alg.termRep`).  A specific object, no free choice. -/
noncomputable def wCan {r : ℕ} (Fg : FlatBundle FI 0 → bSub FI r)
    (Fk : FlatBundle FI 0 → bSub FI (r + 1)) : FlatBundle FI 0 → Fin (I.G.V.N - 2) → ℝ :=
  fun ω => termRep (frS FI r (Fg ω).1) (frS FI (r + 1) (Fk ω).1)

theorem measurable_wCan {r : ℕ} {Fg : FlatBundle FI 0 → bSub FI r} (hFg : Measurable Fg)
    {Fk : FlatBundle FI 0 → bSub FI (r + 1)} (hFk : Measurable Fk) :
    Measurable (I.wCan FI Fg Fk) := by
  classical
  have hPg : Measurable fun ω => frS FI r (Fg ω).1 :=
    (measurable_frS FI r).comp (measurable_subtypeVal.comp hFg)
  have hPk : Measurable fun ω => frS FI (r + 1) (Fk ω).1 :=
    (measurable_frS FI (r + 1)).comp (measurable_subtypeVal.comp hFk)
  have hcol : ∀ i, Measurable fun ω => colRes (frS FI r (Fg ω).1) (frS FI (r + 1) (Fk ω).1) i :=
    fun i => measurable_res hPg (measurable_mulVec' hPk measurable_const)
  change Measurable fun ω => termRep (frS FI r (Fg ω).1) (frS FI (r + 1) (Fk ω).1)
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ (hcol i) measurable_const
  have h2 : MeasurableSet {a | colRes (frS FI r (Fg a).1) (frS FI (r + 1) (Fk a).1) i ≠ 0} :=
    (measurableSet_eq_fun (hcol i) measurable_const).compl
  have h1 : MeasurableSet
      {a | ∀ i' < i, colRes (frS FI r (Fg a).1) (frS FI (r + 1) (Fk a).1) i' = 0} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i' => ?_
    by_cases h : i' < i
    · simp only [h, true_implies]
      exact measurableSet_eq_fun (hcol i') measurable_const
    · simp only [h, false_implies, Set.ofPred_true, MeasurableSet.univ]
  exact h1.inter h2

/-- **The paper's `θ_j = ‖q_j‖` read at a point of `M`**: `q_j` is the pull-back by `A(a_{-j})` of
the terminal representative `wCan` of `F/G = F_{r+1}/F_r` of the canonical flag `Fl`, divided by
the quotient length (`Cor59Alg.theta`), at the base point `τB x` of the flat bundle. -/
noncomputable def qnPin
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {r : ℕ}
    (hr1 : r + 1 ≤ I.G.V.N - 2) (j : ℕ) (x : unitAreaLocus A) : ℝ :=
  theta (Abw FI) (fun ω => frS FI r (Fl r (Nat.le_of_succ_le hr1) ω).1)
    (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1)) j (τB FI x)

theorem measurable_qnPin
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} (hm : ∀ k hk, Measurable (Fl k hk))
    {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2) (j : ℕ) : Measurable (I.qnPin FI Fl hr1 j) :=
  (measurable_theta (measurable_Abw FI)
    ((measurable_frS FI r).comp (measurable_subtypeVal.comp (hm _ _)))
    (I.measurable_wCan FI (hm _ _) (hm _ _)) j).comp (measurable_τB FI)

/-- **Corollary 5.9 on the stage measure, from the hypotheses of Theorem 1.10**: `θ_j` (`qnPin`,
the paper's `‖q_j‖` for `G = F_r ⊂ F = F_{r+1}` of the canonical flag, with the terminal
representative `wCan`) is tight for every stage measure `stageMeas ν lab S`.

Every hypothesis of `tightSeq_qj_stratum` is proved from the setting of Theorem 1.10:
* `hdec` — `ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular` (proved);
* the heights on `ρ = ν.map τB`: `F a = 𝔐.height … a` (regular, `isRegularHeight_height`), the
  bounds `Cb` from `hheight` along `a_{-s}` (statement of Theorem 1.10, (4.4)), transported by
  `proj ∘ τB = id` on the good locus (`ae_good_of_heights` from `hmb`, `hheight`);
* `U`-invariance of `ν.map τB`: `map_τB_uSL` from `hU`;
* the gap `Λ(r-1) + Λ(r+1) < 2Λ(r)`: `StratumInputs.Λ_gap` (Theorem 3.1/1.11);
* the flags `Fg = Fl r`, `Fk = Fl (r+1)`: measurable sections with `U`-invariant laws
  (`IsCanonFlag`, Proposition 5.3);
* `w = wCan` with `hw0` (`termRep_orth`) and `hwF` (`termRep_frame`, the nesting `F_r ⊂ F_{r+1}`
  almost surely from `ae_nested_stratum` and the uniqueness of the lifts in `IsCanonFlag`).
  Domination of the stage measure by `ν(lab⁻¹S)⁻¹ ν`: `tightSeq_stage`. -/
theorem tightSeq_qnPin_stage (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (hFl : I.IsCanonFlag FI ν Fl)
    {r : ℕ} (hr : 0 < r) (hr1 : r + 1 ≤ I.G.V.N - 2)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    (h0 : ν (lab ⁻¹' S) ≠ 0) :
    TightSeq (StratumDisc2.stageMeas ν lab S) (I.qnPin FI Fl hr1) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  have hgoodν := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  let F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun a => 𝔐.height hg hκ a.1
  have hF : ∀ a : 𝔐.excludedLoci x₀, IsRegularHeight a.1 (F a) := fun a =>
    𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  choose Cb hCb hH using fun a : 𝔐.excludedLoci x₀ => hheight a.1 a.2
  set ρB : Measure (FlatBundle FI 0) := ν.map (τB FI) with hρB
  have hρ : ∀ t : ℝ, ρB.map (fun x => SL2.uSL t • x) = ρB := map_τB_uSL FI ν hU hgoodν
  have hX : ∀ h : SL(2, ℝ), Measurable fun x : unitAreaLocus A => h • x := fun h =>
    (continuous_const_smul h).measurable
  have hZ : ∀ h : SL(2, ℝ), Measurable fun z : FlatBundle FI 0 => h • z := fun h =>
    (continuous_const_smul h).measurable
  have hHB : ∀ (s : ℕ) (a : 𝔐.excludedLoci x₀),
      ∫⁻ x, F a (proj FI 0 x) ∂(ρB.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a := by
    intro s a
    have hFm : Measurable (F a) := (hF a).lsc.measurable
    have hfπ : Measurable fun z : FlatBundle FI 0 => F a (proj FI 0 z) :=
      hFm.comp (continuous_proj FI 0).measurable
    rw [hρB, Measure.map_map (hZ _) (measurable_τB FI),
      lintegral_map hfπ ((hZ _).comp (measurable_τB FI))]
    calc ∫⁻ x, F a (proj FI 0 (((fun z => SL2.aSL (-(s : ℝ)) • z) ∘ τB FI) x)) ∂ν
        = ∫⁻ x, F a (SL2.aSL (-(s : ℝ)) • x) ∂ν := by
          refine lintegral_congr_ae (hgoodν.mono fun x hx => ?_)
          simp only [Function.comp_apply]
          rw [proj_smul, proj_τB FI hx]
      _ = ∫⁻ y, F a y ∂(ν.map fun y => SL2.aSL (-(s : ℝ)) • y) :=
          (lintegral_map hFm (hX _)).symm
      _ ≤ Cb a := hH a s
  have hgap := I.Λ_gap (I.G.V.N - 2 - r) (by omega) (by omega)
  have e : I.G.V.N - 2 - (I.G.V.N - 2 - r) = r := by omega
  rw [e] at hgap
  obtain ⟨hm, hπ, hFU, -, hun, -⟩ := hFl
  have hr' : r ≤ I.G.V.N - 2 := Nat.le_of_succ_le hr1
  have hnest := Cover.FlatBundle.ae_nested_stratum FI r (fun a : 𝔐.excludedLoci x₀ => a.1) F hF
    ⟨∅, Or.inl rfl⟩ hr1 Cb hCb ρB hρ hHB (hm r hr') (hπ r hr') (hun r hr') (hm (r + 1) hr1)
    (hπ (r + 1) hr1) (hun (r + 1) hr1)
  have hw0 : ∀ ω, (frS FI r (Fl r hr' ω).1).transpose *ᵥ
      I.wCan FI (Fl r hr') (Fl (r + 1) hr1) ω = 0 := fun ω =>
    termRep_orth (frS_pos FI r (Fl r hr' ω)) _
  have hwF : ∀ᵐ ω ∂ρB, ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (frS FI r (Fl r hr' ω).1) (I.wCan FI (Fl r hr') (Fl (r + 1) hr1) ω) =
        frS FI (r + 1) (Fl (r + 1) hr1 ω).1 * E := by
    filter_upwards [hnest] with ω ⟨c, hc⟩
    exact termRep_frame (frS_pos FI r (Fl r hr' ω)) (frS_pos FI (r + 1) (Fl (r + 1) hr1 ω)) hc
  have htight : TightSeq ρB (theta (Abw FI) (fun ω => frS FI r (Fl r hr' ω).1)
      (I.wCan FI (Fl r hr') (Fl (r + 1) hr1))) :=
    StageChartsV2.tightSeq_qj_stratum I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF
      ⟨∅, Or.inl rfl⟩ O Cb hCb ρB hρ hHB hr hr1 hgap (hm r hr') (hπ r hr') (hFU r hr')
      (hm (r + 1) hr1) (hπ (r + 1) hr1) (hFU (r + 1) hr1)
      (I.measurable_wCan FI (hm r hr') (hm (r + 1) hr1)) hw0 hwF
  exact StageChartsV2.tightSeq_stage I FI h0
    (fun j => measurable_theta (measurable_Abw FI)
      ((measurable_frS FI r).comp (measurable_subtypeVal.comp (hm _ _)))
      (I.measurable_wCan FI (hm _ _) (hm _ _)) j) htight

/-- **`k = 1` (`G = F_0 = 0`): the splitting is unique and `θ_j ≤ 1`** ("For `k=1` the splitting is
unique", Corollary 5.9): with an empty frame the quotient length is `|A_j w|` itself. -/
theorem theta_le_one_of_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (A' : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (P : Ω → Matrix (Fin d) (Fin 0) ℝ)
    (w : Ω → Fin d → ℝ) (j : ℕ) (ω : Ω) : theta A' P w j ω ≤ 1 := by
  have h : DqΩ A' P w j ω = eucl (A' j ω *ᵥ w ω) := by
    change eucl (res (A' j ω * P ω) (A' j ω *ᵥ w ω)) = _
    congr 1
    ext i
    simp [res, Matrix.mulVec, dotProduct]
  rw [theta, h]
  exact div_self_le_one _

/-- **Corollary 5.9 for `r = 0`** (`k = 1`): `qnPin` is bounded by `1`, hence tight for every
measure (no hypothesis). -/
theorem tightSeq_qnPin_zero (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k)
    (hr1 : 0 + 1 ≤ I.G.V.N - 2) (ρ : Measure (unitAreaLocus A)) :
    TightSeq ρ (I.qnPin FI Fl hr1) := by
  intro η _
  refine ⟨1, fun j => ?_⟩
  have e : {ω | (1 : ℝ) < I.qnPin FI Fl hr1 j ω} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact theta_le_one_of_zero _ _ _ j _
  rw [e, measure_empty]
  exact zero_le

end StratumInputs

end Thm18

end RationalBilliards
