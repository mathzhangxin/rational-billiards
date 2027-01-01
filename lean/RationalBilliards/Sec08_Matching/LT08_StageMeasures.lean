/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.LT09_Covectors
import RationalBilliards.Sec05_Flags.SplittingAtStage

/-!
# The length test of Lemmas 8.8 and 10.2, VIII: good rows for the measures of the stage

For the measures of a stage and any orbit closure almost every row is good, outside mass
`C e^{-cu}` uniform in the visit (`exists_goodRow_stage`, tex 3501–3505); the exponents of tex
3495–3501 can be chosen for every `k ≥ 2` (`exists_exponents`); `length_test_stage` is the length
test for the objects of the stage in both cases.
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Thm18.Sat9Len

open Sat9Orth MixedCase Dynamics Moduli FlatGr Cor59Alg Thm18.Cover Thm18.Cover.FlatBundle Sat8HH

section Stage

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)

open StageChartsV2

/-- the exponents `λ_{i+1} = Λ_{i+1} - Λ_i` decrease -/
lemma exponent_anti [IsProbabilityMeasure μ] {i : ℕ} (hi : 0 < i) (hi' : i < I.G.V.N - 2) :
    I.Λ (i + 1) - I.Λ i < I.Λ i - I.Λ (i - 1) := by
  have h := I.Λ_gap (I.G.V.N - 2 - i) (by omega) (by omega)
  have e : I.G.V.N - 2 - (I.G.V.N - 2 - i) = i := by omega
  rw [e] at h
  linarith

/-- **The choices of tex 3495–3501 are possible** for every `k = r + 1`, `1 ≤ r ≤ 2n - 1`: "take
`λ_1 - λ_k < D_1 < 2`, then an integer `L ≥ 2` with `L(λ_{k-1} - λ_k) > D_1 + 2`, and choose the
slacks … with `2εL < 1/2`" (from `λ_1 < 1`, the simplicity and the symmetry of the spectrum) -/
theorem exists_exponents [IsProbabilityMeasure μ] {r : ℕ} (hr : 0 < r)
    (hr1 : r + 1 ≤ I.G.V.N - 2) :
    ∃ (Dl ε : ℝ) (L : ℕ), I.Λ 1 - (I.Λ (r + 1) - I.Λ r) < Dl ∧ Dl < 2 ∧ 0 < Dl ∧ 2 ≤ L ∧ 0 < ε ∧
      Dl + 2 < L * ((I.Λ r - I.Λ (r - 1)) - (I.Λ (r + 1) - I.Λ r)) ∧ 2 * ε * L < 1 / 2 := by
  have h1 := I.Λ_one_lt
  -- the last exponent is `-λ_1`
  have hlast : I.Λ (I.G.V.N - 2) - I.Λ (I.G.V.N - 2 - 1) = -I.Λ 1 := by
    have e1 := I.Λ_symm (l := 0) (Nat.zero_le _)
    have e2 := I.Λ_symm (l := 1) (by omega)
    rw [Nat.sub_zero, I.Λ_zero] at e1
    rw [e1, e2]; ring
  -- every exponent is at least the last one
  have hge : ∀ n i, i + 1 + n = I.G.V.N - 2 → -I.Λ 1 ≤ I.Λ (i + 1) - I.Λ i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have e : I.G.V.N - 2 - 1 = i := by omega
      rw [e, ← hi, Nat.add_zero] at hlast
      exact hlast.ge
    | succ n ih =>
      intro i hi
      have h2 := ih (i + 1) (by omega)
      have h3 := exponent_anti I (i := i + 1) (Nat.succ_pos _) (by omega)
      rw [Nat.add_sub_cancel] at h3
      linarith
  have h4 := hge (I.G.V.N - 2 - (r + 1)) r (by omega)
  have hg := exponent_anti I hr (by omega : r < I.G.V.N - 2)
  set γ := I.Λ 1 - (I.Λ (r + 1) - I.Λ r) with hγ
  set gp := (I.Λ r - I.Λ (r - 1)) - (I.Λ (r + 1) - I.Λ r) with hgp
  have hgp0 : 0 < gp := by linarith
  have hγ2 : γ < 2 := by linarith
  obtain ⟨Dl, hD1, hD2⟩ := exists_between (max_lt hγ2 (by norm_num : (0 : ℝ) < 2))
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt ((Dl + 2) / gp)
  set L := max L₀ 2 with hL
  have hLL : (L₀ : ℝ) ≤ L := Nat.cast_le.2 (le_max_left _ _)
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  refine ⟨Dl, 1 / (8 * L), L, (le_max_left _ _).trans_lt hD1, hD2,
    (le_max_right _ _).trans_lt hD1, le_max_right _ _, by positivity, ?_, ?_⟩
  · rw [div_lt_iff₀ hgp0] at hL₀
    exact hL₀.trans_le (mul_le_mul_of_nonneg_right hLL hgp0.le)
  · have : 2 * (1 / (8 * (L : ℝ))) * L = 1 / 4 := by field_simp; norm_num
    rw [this]; norm_num

/-- **Good centres for the measures of the stage** (tex 3501–3505). `ν`, the heights and the
canonical flag `Fl` as at the top level; `k = r + 1 ≥ 2`; `D₁` between `λ_1 - λ_k` and `2` (tex
3495). For `j ≥ R = L u`, off a set of `ν`-mass `C e^{-cu}`, and of mass `ν(lab⁻¹S)⁻¹ C e^{-cu}`
for the stage measure, the row `a_{-j} x` is good (`GoodRow`), with length `C e^{-cu}`. -/
theorem exists_goodRow_stage (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) [𝔐.CoverFacts]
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
    {Dl : ℝ} (hD1 : I.Λ 1 - (I.Λ (r + 1) - I.Λ r) < Dl) (hD2 : Dl < 2) (L : ℕ) (hL : 2 ≤ L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ u j : ℕ, L * u ≤ j →
      ∃ Bad : Set (unitAreaLocus A), MeasurableSet Bad ∧
        ν Bad ≤ ENNReal.ofReal (C * Real.exp (-c * u)) ∧
        (∀ (lab : unitAreaLocus A → Measure (unitAreaLocus A))
          (S : Set (Measure (unitAreaLocus A))),
          StratumDisc2.stageMeas ν lab S Bad ≤
            (ν (lab ⁻¹' S))⁻¹ * ENNReal.ofReal (C * Real.exp (-c * u))) ∧
        ∀ x, x ∉ Bad → GoodRow I FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1)
          (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1)) j ((L * u : ℕ) : ℝ) (Dl * u)
          ε (C * Real.exp (-c * u)) (τB FI x) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  have hgoodν := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  let F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun a => 𝔐.height hg hκ a.1
  have hF : ∀ a : 𝔐.excludedLoci x₀, IsRegularHeight a.1 (F a) := fun a =>
    𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  choose Cb hCb hH using fun a : 𝔐.excludedLoci x₀ => hheight a.1 a.2
  set ρB : Measure (FlatBundle FI 0) := ν.map (τB FI) with hρB
  have hρBp : IsProbabilityMeasure ρB :=
    (Measure.isProbabilityMeasure_map_iff (measurable_τB FI).aemeasurable).2 inferInstance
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
  obtain ⟨C, c, hc, H⟩ := exists_goodRow I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF
    ⟨∅, Or.inl rfl⟩ O Cb hCb ρB hρ hHB hr hr1 hgap (hm r hr') (hπ r hr') (hFU r hr')
    (hm (r + 1) hr1) (hπ (r + 1) hr1) (hFU (r + 1) hr1)
    (I.measurable_wCan FI (hm r hr') (hm (r + 1) hr1)) hw0 hwF hD1 hD2 L hL hε
  refine ⟨C, c, hc, fun u j hj => ?_⟩
  obtain ⟨Bad, hB, hgood⟩ := H u j hj
  have h1 : ν (τB FI ⁻¹' Bad) ≤ ENNReal.ofReal (C * Real.exp (-c * u)) :=
    (Measure.le_map_apply (measurable_τB FI).aemeasurable Bad).trans hB
  have h2 : ν (toMeasurable ν (τB FI ⁻¹' Bad)) ≤ ENNReal.ofReal (C * Real.exp (-c * u)) := by
    rw [measure_toMeasurable]; exact h1
  refine ⟨toMeasurable ν (τB FI ⁻¹' Bad), measurableSet_toMeasurable _ _, h2, fun lab S => ?_,
    fun x hx => hgood _ fun h => hx (subset_toMeasurable ν _ h)⟩
  refine (StratumDisc2.stageMeas_le ν _).trans ?_
  rw [smul_apply, smul_eq_mul]
  exact mul_le_mul_right h2 _

/-- **The length test for the objects of the stage, both cases** (tex 3494–3562, 4377–4404), in the
paper's order of choices. `k = l + 2`; `ν` and the canonical flag as at the top level; given the
compact chart data `K, Ψ, KE`, the bound `C_c` of the covectors and the comparison constant `c_κ`:
`D₁, L, ε` (tex 3495–3501), then `C, c, c_θ, c_θ'`, then every large `u`: (1) for every visit `j ≥
L u` the rows are good off a set of `ν`-mass `C e^{-cu}`, with length `δ = C e^{-cu}`; (2) for
every `ζ ≤ e^{-(D₁+2)u}`: `CellTest` at some mesh `ρ_m > 0` (discrete case); for every `ζ` with
`C_q ζ ≤ e^{-(D₁+2)u}`: `ChordTest` (mixed case, no mesh). -/
theorem length_test_stage (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) [𝔐.CoverFacts]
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
    {𝒴 : Type*} [PseudoMetricSpace 𝒴] {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2)
    {K : Set 𝒴} (hK : IsCompact K) {Ψ : 𝒴 → I.G.Mt} (hΨ : ContinuousOn Ψ K)
    {KE : Set (Fin I.G.V.N → Fin (l + 2) → ℝ)} (hKE : IsCompact KE)
    (hinj : ∀ E ∈ KE, Function.Injective (Matrix.of E).mulVec) {Cc Cq cκ : ℝ} (hCc : 0 ≤ Cc)
    (hCq : 0 ≤ Cq) (hcκ : 0 < cκ) :
    ∃ (D₁ ε : ℝ) (L : ℕ) (C c cθ' cθ : ℝ) (hcθ : 0 < cθ), 0 < D₁ ∧ D₁ < 2 ∧ 2 ≤ L ∧ 0 < ε ∧
      0 < c ∧ 0 < cθ' ∧
      ∀ᶠ u : ℕ in atTop, ∃ hθ : cθ * Real.exp (-(D₁ * u)) ≤ 1 / 4,
        (∀ j : ℕ, L * u ≤ j → ∃ Bad : Set (unitAreaLocus A),
          MeasurableSet Bad ∧ ν Bad ≤ ENNReal.ofReal (C * Real.exp (-c * u)) ∧
          ∀ x, x ∉ Bad → GoodRow I FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl)
            (I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl)) j
            ((L * u : ℕ) : ℝ) (D₁ * u) ε (C * Real.exp (-c * u)) (τB FI x)) ∧
        ∀ ζ : ℝ, 0 ≤ ζ → (ζ ≤ Real.exp (-((D₁ + 2) * u)) →
          ∃ ρm : ℝ, 0 < ρm ∧ CellTest I FI K Ψ KE Cc D₁ ε L cθ hcθ u hθ ζ ρm) ∧
          (Cq * ζ ≤ Real.exp (-((D₁ + 2) * u)) →
            ChordTest I FI K Ψ KE Cc Cq cκ D₁ ε L cθ' u ζ) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨D₁, ε, L, h1, h2, h3, h4, h5, h6, h7⟩ := exists_exponents I (r := l + 1)
    (Nat.succ_pos _) hl
  obtain ⟨C, c, hc, H⟩ := exists_goodRow_stage I FI hg hκ x₀ hμ herg hsupp hdich huniq O hmb ν hνM
    hU hheight Fl hFl (r := l + 1) (Nat.succ_pos _) hl h1 h2 L h4 h5
  obtain ⟨cθ, hcθ, hd⟩ := discrete_volTest I FI hl hK hΨ hKE hinj hCc h3 h6 h7
  obtain ⟨cθ', hcθ', hm⟩ := mixed_htest I FI hl hK hΨ hKE hinj hCc hCq hcκ h3 h6 h7
  refine ⟨D₁, ε, L, C, c, cθ', cθ, hcθ, h3, h2, h4, h5, hc, hcθ', ?_⟩
  filter_upwards [hd, hm] with u ⟨hθ, hd'⟩ hm'
  refine ⟨hθ, fun j hj => ?_, fun ζ h0 => ⟨hd' ζ h0, hm' ζ h0⟩⟩
  obtain ⟨Bad, hBm, hB, -, hgood⟩ := H u j hj
  exact ⟨Bad, hBm, hB, hgood⟩

end Stage

end Thm18.Sat9Len
end RationalBilliards
