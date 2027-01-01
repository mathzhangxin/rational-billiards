/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.FlagDataOfLabels
import RationalBilliards.Sec09_Counting.DiscreteLateVisits
import RationalBilliards.Sec08_Matching.DepthTerminalNorm

/-!
# Eq:FYGY at the late visits of a discrete stage

Paper, Corollary 5.9, tex 2073–2077: "on restrictions of arbitrarily high probability,
`b_j ‖T_a^{-1}|_{G_Y}‖ = o(1)`"; used in Lemma 8.4 (tex 3159, 3207–3210) at the retained late
visits.

* `flVec`, `flVec_eq`, `flatTr_flVec`: a vector of `B` over the terminal point, in the flat
  coordinates
  of the visit `j`, is the frame of `B` at the visit applied to the cocycle;
* `exists_late_G`: the exceptional sources of the visit `j` have mass at most `η` for `j ≥ j₁`;
* `exists_GYset`: a Borel set of plaque data, of loss `< ε` at every visit, on which from `j₁` on
  `Sat8Depth.GYSmall` holds: `b_j ‖g‖_j ≤ γ ‖T_{j,0} g‖_0` for all `g ∈ G_j`.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat14Disc

open Dynamics Moduli StratumCharts StageChartsV2 StratumDisc2 Thm18 Thm18.StratumInputs
open FlatGr Cor59Alg MixedCase Thm18.Cover Thm18.Cover.FlatBundle Sat8Depth Sat13Disc Sat13Com
  Sat11Com Sat10Inc

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G} {r : ℕ}

/-- the vector of `B` over the terminal point `x` with Hodge coordinates `b`, transported to the
visit
`j`, in the flat coordinates at the marked lift of `a_{-j} x` -/
noncomputable def flVec (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) (j : ℕ)
    (x : unitAreaLocus A) (b : Fin (I.G.V.N - 2) → ℝ) : Fin I.G.V.N → ℝ :=
  I.G.ρabs (I.G.deckElt (SL2.aSL (-(j : ℝ))) x)⁻¹ *ᵥ (I.G.ρabs (dkB FI (I.G.sec x))⁻¹ *ᵥ
    (I.G.bframe (secB FI (τB FI x)) *ᵥ b))

/-- it is the frame of `B` at the visit applied to the cocycle -/
theorem flVec_eq {j : ℕ} {x : unitAreaLocus A} (hx : x ∈ I.G.good) (b : Fin (I.G.V.N - 2) → ℝ) :
    flVec I FI j x b = VisitFlag.frM I FI (SL2.aSL (-(j : ℝ)) • x) *ᵥ (Abw FI j (τB FI x) *ᵥ b) :=
        by
  set h := SL2.aSL (-(j : ℝ)) with hh
  set p := I.G.sec (h • x) with hp
  set γ := I.G.deckElt h x with hγ
  have hb : toBase FI p = h • τB FI x := Sat10Len.toBase_sec hx h
  have hdk : dkB FI p = (deckB FI h (τB FI x))⁻¹ * dkB FI (I.G.sec x) * γ := by
    have h1 := dkB_deck FI γ p
    rw [hγ, hp, I.G.deckElt_spec h hx, dkB_smul] at h1
    rw [hp, hγ, eq_comm, ← eq_mul_inv_iff_mul_eq]
    exact h1
  have hinv : ∀ δ : I.G.Γ, I.G.ρabs δ⁻¹ * I.G.ρabs δ = 1 := fun δ => by
    rw [← I.G.ρabs_mul, inv_mul_cancel, I.G.ρabs_one]
  have h1 := bframe_mul_orthB FI (h • x)
  have h2 : I.G.ρabs (dkB FI p) * VisitFlag.frM I FI (h • x) =
      I.G.bframe (secB FI (τB FI (h • x))) := by
    rw [VisitFlag.frM, ← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, orthB_mul_transpose,
      Matrix.mul_one]
  have h3 : VisitFlag.frM I FI (h • x) = I.G.ρabs (dkB FI p)⁻¹ *
      I.G.bframe (secB FI (h • τB FI x)) := by
    have h4 : τB FI (h • x) = h • τB FI x := hb
    rw [← h4, ← h2, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  rw [h3, Abw, ← hh, mulVec_mulVec, Matrix.mul_assoc, bframe_mul_cocB,
    ← Matrix.mul_assoc, ← I.G.ρabs_mul, hdk]
  rw [flVec, mulVec_mulVec, mulVec_mulVec, ← I.G.ρabs_mul]
  congr 3
  rw [hγ, hh]
  group

/-- the flat transport of the visits composes on these vectors -/
theorem flatTr_flVec {J j : ℕ} {x : unitAreaLocus A} (hx : x ∈ I.G.good)
    (b : Fin (I.G.V.N - 2) → ℝ) :
    flVec I FI j x b = flatTr I.G J j x *ᵥ flVec I FI J x b := by
  have h1 : SL2.aSL (-(j : ℝ)) = SL2.aSL ((J : ℝ) - j) * SL2.aSL (-(J : ℝ)) := by
    rw [SL2.aSL_mul]; congr 1; ring
  have h2 : I.G.ρabs (I.G.deckElt (SL2.aSL (-(j : ℝ))) x)⁻¹ =
      flatTr I.G J j x * I.G.ρabs (I.G.deckElt (SL2.aSL (-(J : ℝ))) x)⁻¹ := by
    rw [flatTr, ← I.G.ρabs_mul, h1, I.G.deckElt_mul _ _ hx, _root_.mul_inv_rev]
  rw [flVec, flVec, h2, ← mulVec_mulVec]

/-- the frame of `B` at a section point is orthonormal for the Hodge form -/
lemma frM_quad (y : unitAreaLocus A) (b : Fin (I.G.V.N - 2) → ℝ) :
    b ⬝ᵥ b = (VisitFlag.frM I FI y *ᵥ b) ⬝ᵥ
      (I.G.hodgeG (I.G.sec y) *ᵥ (VisitFlag.frM I FI y *ᵥ b)) := by
  have h2 := orthB_mul_transpose FI y
  rw [VisitFlag.frM, ← mulVec_mulVec, dot_conj_mulVec, I.G.bframe_orth, one_mulVec,
      dotProduct_mulVec,
    ← mulVec_transpose, transpose_transpose, mulVec_mulVec, h2, one_mulVec]

/-- the Hodge norm at the visit of a vector of `B` -/
lemma nHod_frM (j : ℕ) (ω : unitAreaLocus A) (b : Fin (I.G.V.N - 2) → ℝ) :
    nHod I.G j ω (VisitFlag.frM I FI (SL2.aSL (-(j : ℝ)) • ω) *ᵥ b) = eucl b := by
  rw [nHod, ← frM_quad]; rfl

/-- **eq:FYGY for `G_Y` under a stage measure, at every late visit** (tex 2073–2077; Hodge norms):
off mass `η`, `b_j ‖A_j v‖ ≤ δ ‖v‖` on `G_Y`, `b_j = ‖w‖ / D_j` -/
theorem exists_late_G [𝔐.CoverFacts] (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM₀ : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (hFl : I.IsCanonFlag FI ν Fl)
    {r : ℕ} (hr : 0 < r) (hr1 : r + 1 ≤ I.G.V.N - 2)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    (h0 : ν (lab ⁻¹' S) ≠ 0) {δ : ℝ} (hδ : 0 < δ) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ j₁ : ℕ, ∀ j, j₁ ≤ j → stageMeas ν lab S
      {x | ¬ ∀ v : Fin r → ℝ,
        eucl (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI x)) /
          DqΩ (Abw FI) (fun ω => frS FI r (Fl r (Nat.le_of_succ_le hr1) ω).1)
            (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1)) j (τB FI x) *
          eucl (Abw FI j (τB FI x) *ᵥ (frS FI r (Fl r (Nat.le_of_succ_le hr1) (τB FI x)).1 *ᵥ v)) ≤
        δ * eucl (frS FI r (Fl r (Nat.le_of_succ_le hr1) (τB FI x)).1 *ᵥ v)} ≤ η := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  have hgoodν := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM₀ hheight
  obtain ⟨F, hF, Cb, hCb, hρp, hρ, hHB⟩ :=
    Sat10Mix.flat_heights hg hκ x₀ I FI ν hgoodν hU hheight
  have hgap := I.Λ_gap (I.G.V.N - 2 - r) (by omega) (by omega)
  have e : I.G.V.N - 2 - (I.G.V.N - 2 - r) = r := by omega
  rw [e] at hgap
  obtain ⟨hm, hπ, hFU, -, hun, -⟩ := hFl
  have hr' : r ≤ I.G.V.N - 2 := Nat.le_of_succ_le hr1
  have hnest := ae_nested_stratum FI r (fun a : 𝔐.excludedLoci x₀ => a.1) F hF
    ⟨∅, Or.inl rfl⟩ hr1 Cb hCb (ν.map (τB FI)) hρ hHB (hm _ hr') (hπ _ hr') (hun _ hr')
    (hm _ hr1) (hπ _ hr1) (hun _ hr1)
  set w := I.wCan FI (Fl r hr') (Fl (r + 1) hr1) with hw
  have hw0 : ∀ ω, (frS FI r (Fl r hr' ω).1).transpose *ᵥ w ω = 0 := fun ω =>
    termRep_orth (frS_pos FI r (Fl r hr' ω)) _
  have hwF : ∀ᵐ ω ∂(ν.map (τB FI)), ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (frS FI r (Fl r hr' ω).1) (w ω) = frS FI (r + 1) (Fl (r + 1) hr1 ω).1 * E := by
    filter_upwards [hnest] with ω ⟨c, hc⟩
    exact termRep_frame (frS_pos FI r (Fl r hr' ω)) (frS_pos FI (r + 1) (Fl (r + 1) hr1 ω)) hc
  obtain ⟨C, c, hc, hG⟩ := lastQuotient_G_stratum I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF
    ⟨∅, Or.inl rfl⟩ O Cb hCb (ν.map (τB FI)) hρ hHB hr hr1 hgap (hm _ hr') (hπ _ hr') (hFU _ hr')
    (hm _ hr1) (hπ _ hr1) (hFU _ hr1) hw0 hwF
  have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal (C * Real.exp (-c * j))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul C)
    rw [mul_zero] at h
    have h' := ENNReal.tendsto_ofReal h
    rwa [ENNReal.ofReal_zero] at h'
  have hmass : ν (lab ⁻¹' S) ≠ ∞ := measure_ne_top _ _
  have hη' : 0 < η * ν (lab ⁻¹' S) := ENNReal.mul_pos hη h0
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 ((hG δ hδ).and (hlim.eventually (ge_mem_nhds hη')))
  refine ⟨j₁, fun j hj => ?_⟩
  have h1 := (Measure.le_map_apply (μ := ν) (measurable_τB FI).aemeasurable _).trans
    ((hj₁ j hj).1.trans (hj₁ j hj).2)
  have hae : ∀ᵐ x ∂ν, 0 < DqΩ (Abw FI) (fun ω => frS FI r (Fl r hr' ω).1) w j (τB FI x) := by
    filter_upwards [ae_of_ae_map (measurable_τB FI).aemeasurable hwF] with x hx
    exact DqΩ_pos FI hx j
  refine (stageMeas_le ν _).trans ?_
  refine le_trans (mul_le_mul_right ((measure_mono_ae ?_).trans h1) _) (le_of_eq ?_)
  · filter_upwards [hae] with x hD hx
    obtain ⟨v, hv⟩ := not_forall.1 hx
    refine ⟨v, ?_⟩
    rw [not_le] at hv
    have h2 := pow_lt_pow_left₀ hv (mul_nonneg hδ.le (eucl_nonneg _)) two_ne_zero
    rw [mul_pow, mul_pow, eucl_sq (frS FI r _ *ᵥ v), eucl_sq (Abw FI j _ *ᵥ _)] at h2
    exact h2
  · rw [mul_comm η, ← mul_assoc, ENNReal.inv_mul_cancel h0 hmass, one_mul]

/-! ## The flat form at the retained visits -/

/-- the frame of `B` at a section point, through the section of the base `M̃/Γ` -/
lemma frM_eq (x : unitAreaLocus A) (b : Fin (I.G.V.N - 2) → ℝ) :
    VisitFlag.frM I FI x *ᵥ b = I.G.ρabs (dkB FI (I.G.sec x))⁻¹ *ᵥ
      (I.G.bframe (secB FI (τB FI x)) *ᵥ b) := by
  have h1 := bframe_mul_orthB FI x
  have h2 : I.G.ρabs (dkB FI (I.G.sec x)) * VisitFlag.frM I FI x = I.G.bframe (secB FI (τB FI x)) :=
      by
    rw [VisitFlag.frM, ← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, orthB_mul_transpose,
      Matrix.mul_one]
  rw [← h2, mulVec_mulVec, ← Matrix.mul_assoc, ← I.G.ρabs_mul, inv_mul_cancel, I.G.ρabs_one,
    Matrix.one_mul]

variable {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
  {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}

/-- the form in the flat coordinates of the visits from the form in the Hodge frames -/
theorem gySmall_of_frames {hr1 : r + 1 ≤ I.G.V.N - 2}
    (T : FlagLabelIn I FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) P Kr)
    (hπ : ∀ k hk ω, piB FI k (Fl k hk ω).1 = ω) {j : ℕ} {ω : unitAreaLocus A} {δ : ℝ}
    (hv : ∀ v : Fin r → ℝ,
        eucl (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI ω)) /
          DqΩ (Abw FI) (fun ω => frS FI r (Fl r (Nat.le_of_succ_le hr1) ω).1)
            (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1)) j (τB FI ω) *
          eucl (Abw FI j (τB FI ω) *ᵥ (frS FI r (Fl r (Nat.le_of_succ_le hr1) (τB FI ω)).1 *ᵥ v)) ≤
        δ * eucl (frS FI r (Fl r (Nat.le_of_succ_le hr1) (τB FI ω)).1 *ᵥ v)) :
    GYSmall T δ j ω := by
  intro hH u hu
  have hg := T.hHg j hH
  have hU := flatPlaneAt_UB I FI Fl hπ (Nat.le_of_succ_le hr1) ω
  have h3 := T.hGp j ω hH
  rw [T.heqg j ω hH] at h3
  rw [FlagLabelIn.plane_transport hg hU h3] at hu
  obtain ⟨u₀, hu₀, rfl⟩ := hu
  obtain ⟨c, rfl⟩ := (VisitFlag.mem_UB_frM (Nat.le_of_succ_le hr1)).1 hu₀
  set b := frS FI r (Fl r (Nat.le_of_succ_le hr1) (τB FI ω)).1 *ᵥ c with hbd
  have e1 : (I.G.ρabs (I.G.deckElt (SL2.aSL (-(j : ℝ))) ω)⁻¹).mulVecLin
      (VisitFlag.frM I FI ω *ᵥ b) = flVec I FI j ω b := by
    rw [mulVecLin_apply, frM_eq]; rfl
  have e2 : flatTr I.G j 0 ω *ᵥ flVec I FI j ω b =
      VisitFlag.frM I FI (SL2.aSL (-((0 : ℕ) : ℝ)) • ω) *ᵥ b := by
    rw [← flatTr_flVec hg, flVec_eq hg, Abw_zero, one_mulVec]
  obtain ⟨h6, h7⟩ := T.hpos j ω hH
  rw [e1, e2, nHod_frM, flVec_eq hg, nHod_frM, hodLog, Real.exp_sub, Real.exp_log h6, Real.exp_log
      h7]
  exact hv c

/-- **the retained visits with eq:FYGY** (tex 2073–2077, 3207–3210): for every `γ₀ > 0` and every
share
`ε` there are a first visit and a Borel set of plaque data of loss `< ε` at every visit, on which
`GYSmall` holds at every later visit over `Kr` -/
theorem exists_GYset [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM₀ : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hFl : I.IsCanonFlag FI ν Fl) {hr1 : r + 1 ≤ I.G.V.N - 2}
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    (h0 : ν (lab ⁻¹' S) ≠ 0)
    (T : FlagLabelIn I FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) P Kr)
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) :
    ∃ (j₁ : ℕ) (Rm : Set ((ℕ × P.𝒜) × (Fin p → ℝ))), MeasurableSet Rm ∧
      (∀ j, stageMeas ν lab S (PlaqueAtlasT.earlyPt P j ⁻¹' Rmᶜ) < ε) ∧
      ∀ j ω, j₁ ≤ j → PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
        PlaqueAtlasT.earlyPt P j ω ∈ Rm → GYSmall T γ₀ j ω := by
  obtain ⟨η, hη0, hηε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hε)
  set B : ℕ → Set (unitAreaLocus A) := fun j => {x | ¬ ∀ v : Fin r → ℝ,
        eucl (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI x)) /
          DqΩ (Abw FI) (fun ω => frS FI r (Fl r (Nat.le_of_succ_le hr1) ω).1)
            (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1)) j (τB FI x) *
          eucl (Abw FI j (τB FI x) *ᵥ (frS FI r (Fl r (Nat.le_of_succ_le hr1) (τB FI x)).1 *ᵥ v)) ≤
        γ₀ * eucl (frS FI r (Fl r (Nat.le_of_succ_le hr1) (τB FI x)).1 *ᵥ v)} with hB
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : ℕ, ∀ j, j₁ ≤ j → stageMeas ν lab S (B j) ≤ η := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      refine ⟨0, fun j _ => ?_⟩
      have e : B j = ∅ := eq_empty_of_forall_notMem fun x hx => hx fun v => by
        have h1 : frS FI 0 (Fl 0 (Nat.le_of_succ_le hr1) (τB FI x)).1 *ᵥ v = 0 := by
          ext i; simp [mulVec, dotProduct]
        have h2 : ∀ n : ℕ, eucl (0 : Fin n → ℝ) = 0 := fun n => by simp [eucl]
        rw [h1, mulVec_zero, h2, mul_zero, mul_zero]
      rw [e, measure_empty]; exact zero_le
    · exact exists_late_G I FI hg hκ x₀ hμ herg hsupp hdich huniq O hmb ν hνM₀ hU hheight Fl hFl h
        hr1 lab S h0 hγ₀ hη0.ne'
  set Sm : ℕ → Set (unitAreaLocus A) := fun j => (toMeasurable (stageMeas ν lab S) (B j))ᶜ with hSm
  have hSmm : ∀ j, MeasurableSet (Sm j) := fun j => (measurableSet_toMeasurable _ _).compl
  refine ⟨j₁, srcRm P Sm (j₁), measurableSet_srcRm P hSmm _, fun j =>
    (srcRm_loss _ (fun j hj => ?_) j).trans_lt hηε, fun j ω hj hh hR => ?_⟩
  · rw [hSm, compl_compl, measure_toMeasurable]
    exact hj₁ j hj
  · have h1 : ω ∈ Sm j := mem_of_srcRm hj hh hR
    have h2 : ω ∉ B j := fun h => h1 (subset_toMeasurable _ _ h)
    exact gySmall_of_frames T hFl.2.1 (not_not.1 h2)

/-- the estimate with the terminal norm `tF` of the depth in place of the Hodge norm -/
theorem GYSmall.with_term {Fg : FlatBundle FI 0 → bSub FI r} {Fk : FlatBundle FI 0 → bSub FI (r +
    1)}
    {T : FlagLabelIn I FI Fg Fk P Kr} {γ₀ : ℝ} {j : ℕ} {ω : unitAreaLocus A} (h : GYSmall T γ₀ j ω)
    (hH : ω ∈ T.H j) {u : Fin I.G.V.N → ℝ} (hu : u ∈ T.Gp (PlaqueAtlasT.earlyPt P j ω).1) :
    Real.exp (T.tF ω - T.Ct - hodLog I FI Fg Fk j ω) * nHod I.G j ω u ≤
      γ₀ * nHod I.G 0 ω (flatTr I.G j 0 ω *ᵥ u) := by
  refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (nHod_nonneg _ _ _ _))
    (h hH u hu)
  linarith [(abs_le.1 (T.hCt ω)).2]

/-- the first visit of the supplied chart record is that of the choice -/
lemma j₀_of_isRec {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas G Wf p}
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ}
    {Ch : Sat7DiscChart.ChartChoice P ρ} {qn : ℕ → unitAreaLocus A → ℝ} {Cq : ℝ} {η : ℝ≥0∞}
    {CI : ChartRestStage.ChartRestIn P ρ W Ch.Bst Ch.C} (h : Ch.IsRec qn Cq η CI) :
    CI.j₀ = Ch.j₀ := by
  obtain ⟨K₀, -, -, -, h, -⟩ := h
  exact h

/-- the pinned norm of the chart record -/
lemma qn_of_isRec {P : PlaqueAtlas I.G Wf p} {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ]
    {W : ℕ → unitAreaLocus A → ℝ}
    {Ch : Sat7DiscChart.ChartChoice P ρ} {qn : ℕ → unitAreaLocus A → ℝ} {Cq : ℝ} {η : ℝ≥0∞}
    {CI : ChartRestStage.ChartRestIn P ρ W Ch.Bst Ch.C} (h : Ch.IsRec qn Cq η CI) :
    CI.qn = qn := by
  obtain ⟨K₀, -, h, -⟩ := h
  exact h

/-- **the late visits of a stage, with eq:FYGY** (tex 2073–2077, 3080–3081, 4066–4070): one first
visit
and one set of plaque data for `Sat13Disc.LateSet` and for `GYSmall` -/
theorem exists_lateSet_gy [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM₀ : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hFl : I.IsCanonFlag FI ν Fl) {hr1 : r + 1 ≤ I.G.V.N - 2}
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    (h0 : ν (lab ⁻¹' S) ≠ 0) (hKr : MeasurableSet Kr)
    (T : FlagLabelIn I FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) P Kr)
    {W : ℕ → unitAreaLocus A → ℝ} (hW : ∀ j, Measurable (W j))
    (hcmp : Sat6Depth.DepthCmp P Kr W (Disc38Mesh.stageDepthP I FI (Fl r (Nat.le_of_succ_le hr1))
      (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1))))
    {q : Bool} (hq : q = true → I.Λ (r + 1) - I.Λ r < 0)
    (h : ℕ) (c : ℝ) {cr : ℝ} (hcr : 0 < cr) (Wl : ℝ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) {εL : ℝ≥0∞}
    (hε : 0 < εL) :
    ∃ (jL : ℕ) (RmL : Set ((ℕ × P.𝒜) × (Fin p → ℝ))),
      LateSet P (stageMeas ν lab S) Kr W h q c cr Wl εL jL RmL ∧
      ∀ j ω, jL ≤ j → PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
        PlaqueAtlasT.earlyPt P j ω ∈ RmL → GYSmall T γ₀ j ω := by
  have h2 : 0 < εL / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨j₁, R₁, h3⟩ := exists_lateSet I FI hg hκ x₀ hμ herg hsupp hdich huniq O hmb ν hνM₀ hU
    hheight Fl hFl hr1 lab S h0 P hKr hW hcmp hq h c hcr Wl h2
  obtain ⟨j₂, R₂, h4, h5, h6⟩ := exists_GYset hg hκ x₀ hμ herg hsupp hdich huniq O hmb ν hνM₀ hU
    hheight hFl lab S h0 T hγ₀ h2.ne'
  refine ⟨max j₁ j₂, R₁ ∩ R₂, ⟨h3.meas.inter h4, fun j => ?_, fun j ω hj hh hK hR =>
    h3.late j ω ((le_max_left _ _).trans hj) hh hK hR.1, fun hqt j ω hj hh hK hR =>
    h3.ratio hqt j ω ((le_max_left _ _).trans hj) hh hK hR.1⟩, fun j ω hj hh hR =>
    h6 j ω ((le_max_right _ _).trans hj) hh hR.2⟩
  rw [compl_inter, preimage_union]
  refine (measure_union_le _ _).trans_lt ?_
  exact (ENNReal.add_lt_add (h3.loss j) (h5 j)).trans_eq (ENNReal.add_halves _)

end Sat14Disc
end RationalBilliards
