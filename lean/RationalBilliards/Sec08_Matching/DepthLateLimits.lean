/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.TerminalVector

/-!
# The depth at the late visits of a discrete stage

"`log b_j = λ_k j + o_ℙ(j)` on compact hits, and both `D_j` and `d/b_j` tend to zero" (tex
1955–1959), "When `Q ≠ 0` we have `b_j → 0`" (tex 3080–3081). From the rate of `b_j` the set where
one of these fails has small mass at every late visit, hence small mean loss (`sum_le_of_late`,
`exists_lateRm`, tex 4066–4070).
-/

open MeasureTheory Set Filter Matrix Topology
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat13Com

/-! ## 1. From late visits to averages -/

/-- **a loss that is small at every late visit is small on average** (tex 4066–4070: "losing the
visits `j < j₀`, `o(1)` in the average") -/
theorem sum_le_of_late {f : ℕ → ℝ≥0∞} (hf : ∀ j, f j ≤ 1) {ε : ℝ≥0∞} (hε : ε ≠ 0) {j₁ : ℕ}
    (h : ∀ j, j₁ ≤ j → f j ≤ ε) : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, f j ≤ N * (2 * ε) := by
  have h1 : ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, f j ≤ j₁ + N * ε := fun N => by
    calc ∑ j ∈ Finset.Icc 1 N, f j
        ≤ ∑ j ∈ Finset.Icc 1 N, ((if j < j₁ then 1 else 0) + ε) :=
          Finset.sum_le_sum fun j _ => by
            split_ifs with hj
            · exact (hf j).trans le_self_add
            · exact (h j (not_lt.1 hj)).trans le_add_self
      _ = ((Finset.Icc 1 N).filter (· < j₁)).card + N * ε := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Nat.card_Icc,
            nsmul_eq_mul, Nat.add_sub_cancel]
      _ ≤ _ := by
          gcongr
          refine (Finset.card_le_card (t := Finset.range j₁) fun j hj => ?_).trans_eq
            (Finset.card_range _)
          exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
  rcases eq_or_ne ε ⊤ with rfl | ht
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have : ((N : ℝ≥0∞) * (2 * ⊤)) = ⊤ := by
      rw [ENNReal.mul_top two_ne_zero, ENNReal.mul_top (by exact_mod_cast hN.ne')]
    rw [this]; exact le_top
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε (ENNReal.natCast_ne_top j₁)
  filter_upwards [eventually_ge_atTop n] with N hN
  refine (h1 N).trans ?_
  have h2 : (j₁ : ℝ≥0∞) ≤ N * ε := hn.le.trans (by gcongr)
  calc _ ≤ (N : ℝ≥0∞) * ε + N * ε := by gcongr
    _ = _ := by ring

open Dynamics Moduli StratumCharts StageChartsV2 StratumDisc2 Thm18 Thm18.StratumInputs
open FlatGr Cor59Alg MixedCase Thm18.Cover Thm18.Cover.FlatBundle Disc38Mesh

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-! ## 2. The rate at a stage -/

/-- **`λ_k < 1`** for `1 ≤ k ≤ 2n`: the exponents of `B` decrease (Theorem 3.1) and `λ_1 < 1` -/
theorem Λ_succ_sub_lt_one (I : StratumInputs 𝔐 μ) [IsProbabilityMeasure μ] {r : ℕ}
    (hr : r + 1 ≤ I.G.V.N - 2) : I.Λ (r + 1) - I.Λ r < 1 := by
  induction r with
  | zero =>
    have h1 := I.Λ_one_lt
    have h2 := I.Λ_zero
    rw [zero_add, h2]; linarith
  | succ r ih =>
    have h1 := ih (by omega)
    have h2 := I.Λ_gap (I.G.V.N - 2 - (r + 1)) (by omega) (by omega)
    have e1 : I.G.V.N - 2 - (I.G.V.N - 2 - (r + 1)) - 1 = r := by omega
    have e2 : I.G.V.N - 2 - (I.G.V.N - 2 - (r + 1)) + 1 = r + 1 + 1 := by omega
    have e3 : I.G.V.N - 2 - (I.G.V.N - 2 - (r + 1)) = r + 1 := by omega
    rw [e1, e2, e3] at h2
    linarith

/-- **the rate of the depth under a stage measure, at every late visit** (tex 1958–1959): the
depth `W⁰_j = j - log b_j` in the Hodge norms is at least `j - λ' j` off mass `η`, for every
`λ' > λ_k`, `k = r + 1`. Hypotheses: those of Theorem 1.10 and the canonical flag; for every
quotient of the flag -/
theorem exists_late_rate [𝔐.CoverFacts] (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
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
    {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    (h0 : ν (lab ⁻¹' S) ≠ 0) {lam : ℝ} (hlam : I.Λ (r + 1) - I.Λ r < lam) {η : ℝ≥0∞}
    (hη : η ≠ 0) :
    ∃ j₁ : ℕ, ∀ j, j₁ ≤ j → stageMeas ν lab S
      {x | stageDepthP I FI (Fl r (Nat.le_of_succ_le hr1)) (I.wCan FI
        (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1)) j x < j + -lam * j} ≤ η := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  have hgoodν := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM₀ hheight
  obtain ⟨F, hF, Cb, hCb, hρp, hρ, hHB⟩ :=
    Sat10Mix.flat_heights hg hκ x₀ I FI ν hgoodν hU hheight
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
  have hb := hb_tendsto_stratum I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF
    ⟨∅, Or.inl rfl⟩ O Cb hCb (ν.map (τB FI)) hHB hr1 (hm _ hr') (hπ _ hr') (hFU _ hr')
    (hm _ hr1) (hπ _ hr1) (hFU _ hr1) hw0 hwF _ (sub_pos.2 hlam)
  have hpos : ∀ j, ν.map (τB FI) {ω | eucl (w ω) /
      DqΩ (Abw FI) (fun ω => frS FI r (Fl r hr' ω).1) w j ω ≤ 0} = 0 := by
    intro j
    refine measure_mono_null ?_ (ae_iff.1 hwF)
    intro ω hω hE
    have h1 := DqΩ_pos FI hE j
    have h0 := DqΩ_pos FI hE 0
    rw [DqΩ_zero FI hw0 ω] at h0
    exact absurd hω (not_le.2 (div_pos h0 h1))
  have hlim := tendsto_measure_paperDepth_lt (fun _ => univ) hpos hb
  have hmass : ν (lab ⁻¹' S) ≠ ∞ := measure_ne_top _ _
  have hη' : 0 < η * ν (lab ⁻¹' S) := ENNReal.mul_pos hη h0
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds hη'))
  refine ⟨j₁, fun j hj => ?_⟩
  have h1 := (Measure.le_map_apply (μ := ν) (measurable_τB FI).aemeasurable _).trans (hj₁ j hj)
  rw [add_sub_cancel] at h1
  refine (stageMeas_le ν _).trans ?_
  calc (ν (lab ⁻¹' S))⁻¹ * ν {x | stageDepthP I FI (Fl r hr') w j x < j + -lam * j}
      ≤ (ν (lab ⁻¹' S))⁻¹ * (η * ν (lab ⁻¹' S)) := by
        gcongr
        refine (measure_mono fun x hx => ?_).trans h1
        exact ⟨mem_univ _, hx⟩
    _ = η := by
        rw [mul_comm η, ← mul_assoc, ENNReal.inv_mul_cancel h0 hmass, one_mul]

/-- **the depth of the stage at every late visit** (tex 1955–1959, 3080–3081, 3887–3888, 4066–4070):
for every level `Wl` and factor `a` there is a visit `j₁` such that at every visit `j ≥ j₁` the
sources with earlier point in the compact restriction at which

* `W_j < Wl`, or
* (if `λ_k < 0`, the positive stages, where `Q ≠ 0` occurs) `a e^{-W_j} > e^{-j}`,

have mass at most `η`.  `W` is any depth at bounded distance from the Hodge depth on `Kr`
(`hcmp`, the field `cmp` of `Sat8Depth.DepthData.IsDepth`) -/
theorem exists_late_depth [𝔐.CoverFacts] (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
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
    {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    (h0 : ν (lab ⁻¹' S) ≠ 0)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} {W : ℕ → unitAreaLocus A → ℝ}
    (hcmp : Sat6Depth.DepthCmp P Kr W (stageDepthP I FI (Fl r (Nat.le_of_succ_le hr1))
      (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1))))
    (Wl a : ℝ) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ j₁ : ℕ, ∀ j, j₁ ≤ j → stageMeas ν lab S {x | PlaqueAtlasT.earlyPt P j x ∈ Kr ∧
      ¬ (Wl ≤ W j x ∧ (I.Λ (r + 1) - I.Λ r < 0 →
        a * Real.exp (-W j x) ≤ Real.exp (-(j : ℝ))))} ≤ η := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨C, hC⟩ := hcmp
  set l := I.Λ (r + 1) - I.Λ r with hl
  have hl1 : l < 1 := Λ_succ_sub_lt_one I hr1
  -- the rate `λ'` between `λ_k` and `1`, and below `0` if `λ_k < 0`
  obtain ⟨lam, h1, h2, h3⟩ : ∃ lam : ℝ, l < lam ∧ lam < 1 ∧ (l < 0 → lam < 0) := by
    rcases lt_or_ge l 0 with h | h
    · exact ⟨l / 2, by linarith, by linarith, fun _ => by linarith⟩
    · exact ⟨(l + 1) / 2, by linarith, by linarith, fun h' => absurd h' (not_lt.2 h)⟩
  obtain ⟨j₁, hj₁⟩ := exists_late_rate I FI hg hκ x₀ hμ herg hsupp hdich huniq O hmb ν hνM₀ hU
    hheight Fl hFl hr1 lab S h0 h1 hη
  have hlin : ∀ c : ℝ, 0 < c → ∀ B : ℝ, ∀ᶠ j : ℕ in atTop, B ≤ c * j := fun c hc B =>
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually_ge_atTop B
  obtain ⟨j₂, hj₂⟩ := eventually_atTop.1 (hlin (1 - lam) (by linarith) (Wl + C))
  obtain ⟨j₃, hj₃⟩ : ∃ j₃ : ℕ, ∀ j : ℕ, j₃ ≤ j → l < 0 → |a| + C ≤ -lam * j := by
    by_cases h : l < 0
    · obtain ⟨j₃, h4⟩ := eventually_atTop.1 (hlin (-lam) (by linarith [h3 h]) (|a| + C))
      exact ⟨j₃, fun j hj _ => h4 j hj⟩
    · exact ⟨0, fun _ _ h' => absurd h' h⟩
  refine ⟨max j₁ (max j₂ j₃), fun j hj => (measure_mono ?_).trans
    (hj₁ j ((le_max_left _ _).trans hj))⟩
  rintro x ⟨hx, hn⟩
  by_contra hcon
  have h4 : (j : ℝ) + -lam * j ≤ stageDepthP I FI (Fl r (Nat.le_of_succ_le hr1))
    (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1)) j x := not_lt.1 hcon
  have h5 := (abs_le.1 (hC j x hx)).1
  have h6 := hj₂ j ((le_max_left _ _).trans ((le_max_right _ _).trans hj))
  refine hn ⟨by nlinarith, fun hneg => ?_⟩
  have h7 := hj₃ j ((le_max_right _ _).trans ((le_max_right _ _).trans hj)) hneg
  have h8 : (j : ℝ) + |a| ≤ W j x := by linarith
  calc a * Real.exp (-W j x) ≤ Real.exp |a| * Real.exp (-W j x) := by
        gcongr
        linarith [le_abs_self a, Real.add_one_le_exp |a|]
    _ = Real.exp (|a| + -W j x) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(j : ℝ)) := Real.exp_le_exp.2 (by linarith)

/-! ## 3. A condition on the source as a set of plaque data -/

section Src

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
  {p : ℕ} (P : PlaqueAtlas G Wf p)

/-- **the condition `Sm j` on the source at the visits `j ≥ j₁`, as a set of timed plaque data**
(tex 2905–2906: "At a source `ω = (a, x)` the trajectory … is determined by transport to time
zero"; in the form for the plaque data) -/
def srcRm (Sm : ℕ → Set (unitAreaLocus A)) (j₁ : ℕ) : Set ((ℕ × P.𝒜) × (Fin p → ℝ)) :=
  {y | y ∈ PlaqueAtlasT.hitReg P y.1.1 → j₁ ≤ y.1.1 → PlaqueAtlasT.toZero P y.1.1 y ∈ Sm y.1.1}

lemma measurableSet_srcRm {Sm : ℕ → Set (unitAreaLocus A)} (hSm : ∀ j, MeasurableSet (Sm j))
    (j₁ : ℕ) : MeasurableSet (srcRm P Sm j₁) := by
  have h : (srcRm P Sm j₁)ᶜ = ⋃ j : ℕ, {y | y.1.1 = j} ∩ (PlaqueAtlasT.hitReg P j ∩
      ({_y | j₁ ≤ j} ∩ PlaqueAtlasT.toZero P j ⁻¹' (Sm j)ᶜ)) := by
    ext y
    constructor
    · intro hy
      by_contra hn
      exact hy fun h1 h2 => by_contra fun h3 => hn (mem_iUnion.2 ⟨y.1.1, rfl, h1, h2, h3⟩)
    · intro hy
      obtain ⟨j, hj, h1, h2, h3⟩ := mem_iUnion.1 hy
      obtain rfl : y.1.1 = j := hj
      exact fun h => h3 (h h1 h2)
  refine MeasurableSet.of_compl ?_
  rw [h]
  exact MeasurableSet.iUnion fun j =>
    ((measurable_fst.comp measurable_fst) (measurableSet_singleton j)).inter
      ((PlaqueAtlasT.measurableSet_hitReg P j).inter ((MeasurableSet.const _).inter
        (PlaqueAtlasT.measurable_toZero P j (hSm j).compl)))

variable {P}

/-- at a hit of a late visit with earlier point in the set the source satisfies the condition -/
lemma mem_of_srcRm {Sm : ℕ → Set (unitAreaLocus A)} {j₁ j : ℕ} {ω : unitAreaLocus A}
    (hj : j₁ ≤ j) (h : PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j)
    (h' : PlaqueAtlasT.earlyPt P j ω ∈ srcRm P Sm j₁) : ω ∈ Sm j := by
  have h1 : PlaqueAtlasT.toZero P j (PlaqueAtlasT.earlyPt P j ω) ∈ Sm j := h' h hj
  rwa [PlaqueAtlasT.toZero_earlyPt P j ω h] at h1

/-- **the loss of the set at every visit**: zero at the early visits and off the hits, the mass of
the violators at the late visits -/
lemma srcRm_loss (ρ : Measure (unitAreaLocus A)) {Sm : ℕ → Set (unitAreaLocus A)} {j₁ : ℕ}
    {ε : ℝ≥0∞} (hε : ∀ j, j₁ ≤ j → ρ (Sm j)ᶜ ≤ ε) (j : ℕ) :
    ρ (PlaqueAtlasT.earlyPt P j ⁻¹' (srcRm P Sm j₁)ᶜ) ≤ ε := by
  by_cases hj : j₁ ≤ j
  · refine (measure_mono fun ω hω => ?_).trans (hε j hj)
    refine fun hS => hω fun h1 _ => ?_
    show PlaqueAtlasT.toZero P j (PlaqueAtlasT.earlyPt P j ω) ∈ Sm j
    rwa [PlaqueAtlasT.toZero_earlyPt P j ω h1]
  · have e : PlaqueAtlasT.earlyPt P j ⁻¹' (srcRm P Sm j₁)ᶜ = ∅ :=
      eq_empty_of_forall_notMem fun ω hω => hω fun _ h2 => absurd h2 hj
    rw [e, measure_empty]
    exact zero_le

end Src

/-- **the set `Rm` for the two depth facts of a discrete stage** (the fields `hWlate` and `hWr` of
`DiscreteBuilder24.StageRestGB24F`, at the sources with earlier point in the compact restriction):
Borel, with loss `< ε` at **every** visit, as `Sat7DiscChart.ChartChoice.hRm_lt` asks.  Order: `Kr`,
the depth `W`, then the block length, the widths (`a = e^{h+2} c / c_r`) and `Wl`, then `Rm, j₁`. -/
theorem exists_lateRm [𝔐.CoverFacts] (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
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
    {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    (h0 : ν (lab ⁻¹' S) ≠ 0)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKr : MeasurableSet Kr)
    {W : ℕ → unitAreaLocus A → ℝ} (hW : ∀ j, Measurable (W j))
    (hcmp : Sat6Depth.DepthCmp P Kr W (stageDepthP I FI (Fl r (Nat.le_of_succ_le hr1))
      (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1))))
    (Wl a : ℝ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (j₁ : ℕ) (Rm : Set ((ℕ × P.𝒜) × (Fin p → ℝ))), MeasurableSet Rm ∧
      (∀ j, stageMeas ν lab S (PlaqueAtlasT.earlyPt P j ⁻¹' Rmᶜ) < ε) ∧
      ∀ j ω, j₁ ≤ j → PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
        PlaqueAtlasT.earlyPt P j ω ∈ Kr → PlaqueAtlasT.earlyPt P j ω ∈ Rm →
          Wl ≤ W j ω ∧ (I.Λ (r + 1) - I.Λ r < 0 → a * Real.exp (-W j ω) ≤ Real.exp (-(j : ℝ))) := by
  obtain ⟨η, hη0, hηε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hε)
  obtain ⟨j₁, hj₁⟩ := exists_late_depth I FI hg hκ x₀ hμ herg hsupp hdich huniq O hmb ν hνM₀ hU
    hheight Fl hFl hr1 lab S h0 P hcmp Wl a hη0.ne'
  set Sm : ℕ → Set (unitAreaLocus A) := fun j => {x | PlaqueAtlasT.earlyPt P j x ∈ Kr ∧
      ¬ (Wl ≤ W j x ∧ (I.Λ (r + 1) - I.Λ r < 0 →
        a * Real.exp (-W j x) ≤ Real.exp (-(j : ℝ))))}ᶜ with hSm
  have hSmm : ∀ j, MeasurableSet (Sm j) := fun j => by
    have h1 : MeasurableSet {x | I.Λ (r + 1) - I.Λ r < 0 →
        a * Real.exp (-W j x) ≤ Real.exp (-(j : ℝ))} := by
      by_cases h : I.Λ (r + 1) - I.Λ r < 0
      · simp only [h, true_imp_iff]
        exact measurableSet_le ((hW j).neg.exp.const_mul a) measurable_const
      · simp only [h, false_imp_iff]; exact MeasurableSet.univ
    have h2 : MeasurableSet {x | Wl ≤ W j x} := measurableSet_le measurable_const (hW j)
    exact MeasurableSet.compl (MeasurableSet.inter (PlaqueAtlasT.measurable_earlyPt P j hKr)
      (MeasurableSet.compl (h2.inter h1)))
  refine ⟨j₁, srcRm P Sm j₁, measurableSet_srcRm P hSmm j₁, fun j =>
    (srcRm_loss _ (fun j hj => ?_) j).trans_lt hηε, fun j ω hj hh hK hR => ?_⟩
  · rw [hSm, compl_compl]; exact hj₁ j hj
  · by_contra hn
    exact mem_of_srcRm hj hh hR ⟨hK, hn⟩

end Sat13Com
end RationalBilliards
