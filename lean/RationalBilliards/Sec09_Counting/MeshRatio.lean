/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.SecondRowOnStratum
import RationalBilliards.Sec05_Flags.SplittingIndex

/-!
# The mesh ratio at late visits from the rate of the depth (discrete case)

"After `h` is fixed, imposing the required mesh ratios at late indices costs arbitrarily little
mean mass, by the strict exponent gaps" (tex 4066–4068): for a depth `D_j = d / b_j` of the paper's
form (`paperDepth`, tex 1633, 1955–1959) the ratio of the meshes tends to zero in measure along the
stage (`tendsto_measure_paperDepth_lt`), since the rate of `b_j` is negative at a positive stage
(`Λ_rkP_succ_sub_neg`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Disc38Mesh

open StageTestsV4

/-! ## A. The mesh ratio at late visits from a rate of the depth -/

section Generic

variable {Z : Type}

/-- for a depth of the paper's form `W_j = j - log b_j` ((eq:bj), tex 1956, 2862), the failure
of `W_j ≥ j + κ j` is the event `e^{-κ j} < b_j` -/
lemma depth_lt_iff {κ b : ℝ} (hb : 0 < b) (j : ℕ) :
    (j : ℝ) - Real.log b < (j : ℝ) + κ * j ↔ Real.exp (-(κ * j)) < b := by
  rw [← Real.lt_log_iff_exp_lt hb]
  constructor <;> intro h <;> linarith

variable [MeasurableSpace Z]

/-- **The rate of the mesh ratio for a depth of the paper's form `W_j = j - log b_j`, from the
first half of the rate of `b_j`** ((eq:bj), tex 1956–1958), stated as in the conclusion of
`Thm18.Cover.FlatBundle.hb_tendsto_stratum`: if `ρ{e^{λ' j} < b_j} → 0` and `b_j > 0` almost
surely, then the mass of `{j - log b_j < j + (-λ') j}` tends to zero (on any sets `Hk j`). -/
theorem tendsto_measure_paperDepth_lt {ρ : Measure Z} {b : ℕ → Z → ℝ} {lam : ℝ}
    (Hk : ℕ → Set Z) (hpos : ∀ j, ρ {ω | b j ω ≤ 0} = 0)
    (hb : Tendsto (fun j : ℕ => ρ {ω | Real.exp (lam * j) < b j ω}) atTop (𝓝 0)) :
    Tendsto (fun j : ℕ => ρ (Hk j ∩
      {ω | (j : ℝ) - Real.log (b j ω) < (j : ℝ) + -lam * j})) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun j => zero_le)
    fun j => ?_
  calc ρ (Hk j ∩ {ω | (j : ℝ) - Real.log (b j ω) < (j : ℝ) + -lam * j})
      ≤ ρ ({ω | Real.exp (lam * j) < b j ω} ∪ {ω | b j ω ≤ 0}) := measure_mono ?_
    _ ≤ ρ {ω | Real.exp (lam * j) < b j ω} + ρ {ω | b j ω ≤ 0} := measure_union_le _ _
    _ = ρ {ω | Real.exp (lam * j) < b j ω} := by rw [hpos j, add_zero]
  rintro ω ⟨-, hω⟩
  by_cases h0 : 0 < b j ω
  · left
    have h1 : Real.exp (-(-lam * (j : ℝ))) < b j ω := (depth_lt_iff (κ := -lam) h0 j).1 hω
    have e : -(-lam * (j : ℝ)) = lam * j := by ring
    rwa [e] at h1
  · right
    exact not_lt.1 h0

end Generic

/-! ## B, on the stratum: the depth -/

section Stratum

open Dynamics Moduli Thm18 Thm18.Cover Thm18.Cover.FlatBundle Cor59Alg MixedCase

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} (FI : FlatInputs G)

/-- **At a positive discrete stage the rate of `b_j` is negative**: with `r = rkP ℓ`
(`k = r + 1 = 2n - ℓ`, tex 2459–2461), `λ_k = Λ_{r+1} - Λ_r = Λ_ℓ - Λ_{ℓ+1} < 0`. So the first half
of `hb_stratum` holds there with `λ' = λ_k + ε' < 0 < 1`, and `0 < κ < -λ_k` exists. -/
theorem Λ_rkP_succ_sub_neg {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ)
    [IsProbabilityMeasure μ] {ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) :
    I.Λ (I.rkP ℓ + 1) - I.Λ (I.rkP ℓ) < 0 := by
  obtain ⟨n, hn⟩ := I.even_dimB
  have h1 : I.rkP ℓ + 1 ≤ I.G.V.N - 2 := I.rkP_succ_le hℓ
  have e1 : I.G.V.N - 2 - (I.rkP ℓ + 1) = ℓ := by unfold StratumInputs.rkP; omega
  have e2 : I.G.V.N - 2 - I.rkP ℓ = ℓ + 1 := by unfold StratumInputs.rkP; omega
  rw [L57R.Λ_eq_compl I h1, L57R.Λ_eq_compl I (I.rkP_le ℓ), e1, e2]
  have := L57R.Λ_lt_succ I (l := ℓ) (by omega)
  linarith

end Stratum

/-! ## B, with the rate of `b_j` proved on the flat bundle (`hb_tendsto_stratum`) -/

section StratumRate

open Dynamics Moduli FlatGr Cor59Alg MixedCase Thm18 Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

variable {𝔐 : SurfaceModel g κ A} (SI : StratumInputs 𝔐 μ) (FI : FlatInputs SI.G) (hg : 2 ≤ g)
  (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
  (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
  (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
  (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
  (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
  (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
  (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
  (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
  (hF : ∀ a, IsRegularHeight a.1 (F a)) (a₀ : 𝔐.excludedLoci x₀)
  (O : ∀ b, 2 * b ≤ SI.G.V.N - 2 → OseledetsInput SI b)
  (Cb : 𝔐.excludedLoci x₀ → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) (ρ : Measure (FlatBundle FI 0))
  [IsProbabilityMeasure ρ]
  (hH : ∀ (s : ℕ) (a : 𝔐.excludedLoci x₀),
    ∫⁻ x, F a (proj FI 0 x) ∂(ρ.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a)

/-- **A depth of the paper's form on the flat bundle** (D; tex 1633, 1955–1956, 2862):
`W_j = -log(d b_j) = j - log b_j`, `d = e^{-j}`, with `b_j = |w| / DqΩ_j` the norm of the forward
transport of the quotient line `F_j/G_j → F_Y/G_Y` for the Hodge-orthogonal terminal representative
`w` (the `b_j` of `hb_stratum`).  Read at the section point `τB x` it is the depth given to the
discrete stage by `backward_moment_criterion_top38` (`stageDepthP`, section `StageDepth` below). -/
noncomputable def paperDepth {G : Cover (g := g) (κ := κ) μ} (FI : FlatInputs G) {r : ℕ}
    (Fg : FlatBundle FI 0 → bSub FI r) (w : FlatBundle FI 0 → Fin (G.V.N - 2) → ℝ) (j : ℕ)
    (ω : FlatBundle FI 0) : ℝ :=
  (j : ℝ) - Real.log (eucl (w ω) / DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w j ω)

end StratumRate

/-! ## The stage depth of the paper's form (the depth given to the discrete builder) -/

section StageDepth

open Dynamics Moduli StratumDisc2 Thm18 Thm18.StratumInputs
open FlatGr Cor59Alg MixedCase Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- the depth of the paper's form is measurable -/
lemma measurable_paperDepth {G : Cover (g := g) (κ := κ) μ} (FI : FlatInputs G) {r : ℕ}
    {Fg : FlatBundle FI 0 → bSub FI r} (hFg : Measurable Fg)
    {w : FlatBundle FI 0 → Fin (G.V.N - 2) → ℝ} (hw : Measurable w) (j : ℕ) :
    Measurable (paperDepth FI Fg w j) :=
  measurable_const.sub ((measurable_eucl' hw).div (measurable_DqΩ (measurable_Abw FI)
    ((measurable_frS FI r).comp (measurable_subtypeVal.comp hFg)) hw j)).log

/-- **The depth `W_j` of a source of the unit-area locus, in the paper's form** (D; Section 8.1,
"Let `W_j = -log D_j`, with `D_j` as in (5.8)", tex 2862; `D_j = d b_j`, `d = e^{-j}`, tex 1633,
1955–1956): the depth `paperDepth` (`W_j = j - log b_j`, `b_j = |w| / DqΩ_j` the norm of the
transport of the quotient line `F_j/G_j → F_Y/G_Y`, `G = F_r`, `F = F_{r+1}`, for the terminal
orthogonal representative `w`) read at the section point `τB x` of the flat bundle. This is the
depth given to the discrete stage by `backward_moment_criterion_top38` at the positive stages
(`r = rkP ℓ`, `w = wrepP`) and at the negative stages (`r = rknP k`, `w = wrepnP`): the same
formula (eq:bj) with the quotient of the stage. It is not the quotient length of Corollary 5.9
(`-log DqΩ_j = log b_j - log|w|`), which is not the `D_j` of (5.8). -/
noncomputable def stageDepthP (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) {r : ℕ}
    (Fg : FlatBundle FI 0 → bSub FI r) (w : FlatBundle FI 0 → Fin (I.G.V.N - 2) → ℝ) (j : ℕ)
    (x : unitAreaLocus A) : ℝ :=
  paperDepth FI Fg w j (τB FI x)

lemma measurable_stageDepthP (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) {r : ℕ}
    {Fg : FlatBundle FI 0 → bSub FI r} (hFg : Measurable Fg)
    {w : FlatBundle FI 0 → Fin (I.G.V.N - 2) → ℝ} (hw : Measurable w) (j : ℕ) :
    Measurable (stageDepthP I FI Fg w j) :=
  (measurable_paperDepth FI hFg hw j).comp (measurable_τB FI)

end StageDepth

end Disc38Mesh
end RationalBilliards
