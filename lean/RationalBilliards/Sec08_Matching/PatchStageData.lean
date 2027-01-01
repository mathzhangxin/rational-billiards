/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.QuotientNormComparison
import RationalBilliards.Sec08_Matching.PartnerRetainedSource

/-!
# What the patches use of a discrete stage

`StageKind`: the exponents and planes of a positive or a negative discrete stage in one form; the
depth at a hit over the compact set of the patches is bounded (`exp_depth_le`, tex 1633,
1940–1968), with a margin of the exponents from a late visit on.
-/

open MeasureTheory Set Filter Topology Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat16Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 Sat10Len Sat13Disc Sat15Disc DiscreteAssembly StageDiscV7
open StageIncV3 Disc38AbsTest Sat12Disc Sat15Com Sat11Depth Sat10Inc Sat7DiscMsg StratumDisc2
open Thm18.Cover Thm18.Cover.FlatBundle Sat9Sec ChartRestStage Sat12Rel Sat9Box StratumDisc
  StratumSkel PatchCharts DiscreteBuilder24 Sat8Depth

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **what the patches use of the kind of a discrete stage**; a theorem for the positive stages and
the stages with `S = K`.  `low`: the lifts are bounded off a small set of visits (tex 1735–1754,
3081–3083); `sup`: the partner (tex 3055–3150); `pln`: the plane of the label of almost every visit
(tex 2465, 2497); `bdd`: the factor `b_j` is at most `1` at the late visits (tex 3080–3081) -/
structure StageKind (FI : FlatInputs I.G) (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k)
    {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2) (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
    (S : Set (Measure (unitAreaLocus A))) [Fact (ν (lab ⁻¹' S) ≠ 0)] (Rl : Prop)
    (Pln : Submodule ℝ (Fin I.G.V.dV → ℝ) → I.G.Mt → Prop) (Cq δy : ℝ) : Prop where
  low : ∀ {Kr' : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}, RetReg (atl D Wf) Kr' →
    ∀ {ε : ℝ≥0∞}, ε ≠ 0 → ∃ κ₂ : ℝ, 1 ≤ κ₂ ∧ ∃ RL : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)),
      MeasurableSet RL ∧
      (∀ j, stageMeas ν lab S (PlaqueAtlasT.earlyPt (atl D Wf) j ⁻¹' RLᶜ) ≤ ε) ∧
      ∀ j ω, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
        PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ RL → PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kr' →
          LowBd I.G.V (labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) κ₂
  sup : ∀ {K L : Set I.G.Mt}, IsCompact K → IsCompact L → ∀ {κ₂ : ℝ}, 0 ≤ κ₂ → ∀ {ε : ℝ≥0∞}, ε ≠ 0 →
    ∃ (Cp Cσ : ℝ) (j₀ : ℕ) (Bad : ℕ → Set (unitAreaLocus A)), 0 ≤ Cp ∧ 0 ≤ Cσ ∧
      (∀ j, j₀ ≤ j → ν (Bad j) ≤ ε) ∧ ∃ r₀ > 0, ∃ θ > 0,
        PartSupply I FI Fl hr1 Rl Pln K L Cq κ₂ Bad Cp Cσ δy r₀ θ
  pln : ∀ᵐ ω ∂(stageMeas ν lab S), ∀ j, Pln (LinearMap.range (labFrame I.G (atl D Wf)
    (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin) (secAtJ I.G j ω)
  bdd : Rl → ∀ {ε : ℝ≥0∞}, ε ≠ 0 → ∃ jb : ℕ, ∀ j, jb ≤ j → ν {ω | 1 < bT I FI Fl hr1 j ω} ≤ ε

/-- a small margin -/
lemma exists_margin (p : ℕ) {δ₀ : ℝ} (hδ : 0 < δ₀) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ η, 0 < η ∧ η ≤ δ₀ ∧ ENNReal.ofReal (2 * p * η) ≤ ε := by
  obtain ⟨y, hy0, hy⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hε)
  have hy0' : (0 : ℝ) < y := by exact_mod_cast hy0
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine ⟨min δ₀ (y / (2 * p + 1)), lt_min hδ (by positivity), min_le_left _ _, ?_⟩
  refine le_trans ?_ hy.le
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : min δ₀ (y / (2 * p + 1)) ≤ (y : ℝ) / (2 * p + 1) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h1
  have h2 : 0 < min δ₀ ((y : ℝ) / (2 * p + 1)) := lt_min hδ (by positivity)
  nlinarith

/-- an exponential tail times a constant is late below every positive number -/
lemma exists_late_exp {δ : ℝ} (hδ : 0 < δ) (C : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → Real.exp (-(δ * j)) * C ≤ t := by
  have h1 : Tendsto (fun j : ℕ => Real.exp (-(δ * j)) * C) atTop (𝓝 (0 * C)) := by
    refine Tendsto.mul_const C (Real.tendsto_exp_atBot.comp ?_)
    exact tendsto_neg_atBot_iff.2 (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)
  rw [zero_mul] at h1
  exact eventually_atTop.1 (h1.eventually_le_const ht)

section Main

variable {FI : FlatInputs I.G} {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
  {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2} {D : AtlasData I.G lab Wst p}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {Rl : Prop} {Pln : Submodule ℝ (Fin I.G.V.dV → ℝ) → I.G.Mt → Prop}

/-- **the depth at a hit over the compact set of the patches** (tex 1633, 1942–1957):
`e^{-W_j} ≤ C e^{-j} b_j` -/
theorem exp_depth_le (hFl : I.IsCanonFlag FI ν Fl) {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    (DL : FlagLabelIn I FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (atl D Wf) Kr)
    {C₀ : Set (unitAreaLocus A)} {CN : ℝ≥0} (hN : NormBd DL C₀ CN) {W : ℕ → unitAreaLocus A → ℝ}
    (hWD : (DL.depth hFl).IsDepth W) {j : ℕ} (hj : 1 ≤ j) {ω : unitAreaLocus A} (hω : ω ∈ DL.H j)
    (h0 : SL2.aSL (-(j : ℝ)) • ω ∈ C₀) :
    Real.exp (-W j ω) ≤ Real.exp (DL.Ct + CN) * (Real.exp (-(j : ℝ)) * bT I FI Fl hr1 j ω) := by
  have h1 := hWD.term j hj ω hω
  have h2 := (hN j ω hω h0).1
  have h3 := DL.hCt ω
  obtain ⟨p1, p2⟩ := DL.hpos j ω hω
  have hb : 0 < bT I FI Fl hr1 j ω := div_pos p1 p2
  rw [← Real.exp_log hb, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h4 : Real.log (bT I FI Fl hr1 j ω) = Real.log (eucl (I.wCan FI
      (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI ω))) -
        hodLog I FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) j ω :=
    Real.log_div p1.ne' p2.ne'
  have h5 := (abs_le.1 h2).1
  have h6 := (abs_le.1 h3).2
  have h7 : W j ω = (j : ℝ) - DL.tF ω + Real.log |DL.ln (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 ⬝ᵥ
    flatRep I FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) j ω| := h1
  rw [h7, h4]
  linarith

end Main

end Sat16Com
end RationalBilliards
