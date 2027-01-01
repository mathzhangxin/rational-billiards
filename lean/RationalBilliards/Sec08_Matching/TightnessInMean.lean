/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.ChartInterface
import RationalBilliards.Sec07_Leaves.CenteredOnStratum

/-!
# Tightness in the mean and the order of the choices `u`, `ζ`

`CesaroTight`: tightness, in the mean over the visits, of the earlier points of a stage;
`exists_pkg_small_z`: the inputs of Lemma 8.8 in the paper's order, `u` first and then every
sufficiently small `ζ` ("Set `ζ = e^{-(D_1+2)u}`", tex 3499; "For `k = 1` take `ζ = e^{-u}`", tex
3574).
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace DiscreteRepair

open Dynamics Moduli StratumCharts StageChartsV2 Thm18 StratumSkel StratumDisc

/-! ## (a') The domination field `hdom'` is empty on the timed plaque data -/

section Dom

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **Tightness in the mean of the earlier points**: one compact set of plaque data `𝒜 × ℝ^p`,
without the time, retains the earlier points of all visits up to a loss that is small on average.
In the timed data the retained set is `untime⁻¹' K₀`, which is compact in each time slice. -/
def CesaroTight (P : PlaqueAtlas G Wf p) (ν : Measure (unitAreaLocus A)) : Prop :=
  ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ K₀ : Set (P.𝒜 × (Fin p → ℝ)), IsCompact K₀ ∧ ∀ N : ℕ,
    ∑ j ∈ Finset.Icc 1 N,
      ν.map (fun ω => PlaqueAtlasT.untime P (PlaqueAtlasT.earlyPt P j ω)) K₀ᶜ ≤ N * ε

end Dom

/-! ## (b) The packages for every sufficiently small `ζ` -/

section Small

/-- **The inputs of Lemma 8.8 in the paper's order of choices** (`u`, then every sufficiently
small `ζ`, then `N₀`; tex 3499, 3574). -/
theorem exists_pkg_small_z {Pk : Type*} (σ κg δg hg sR : Pk → ℝ) (mg : Pk → ℕ)
    (good : Pk → Prop) {Cp σ₀ M c Cs : ℝ} (hCp0 : 0 ≤ Cp) (hσ₀ : 0 < σ₀) (hc : 0 < c)
    (hσpos : ∀ pk, 0 < σ pk)
    (inp : ∀ᶠ u : ℕ in atTop, ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ᶠ N₀ : ℕ in atTop, ∃ pk : Pk, good pk ∧
      σ₀ ≤ σ pk ∧ κg pk ≤ Real.exp (-(u : ℝ)) ∧ 0 ≤ δg pk ∧
      (mg pk : ℝ) * hg pk * δg pk ≤ M * Real.exp (-(c * u)) ∧
      0 ≤ sR pk ∧ sR pk ≤ Cs * (ζ + 1 / ((N₀ : ℝ) + 1))) :
    ∀ ε : ℝ, 0 < ε → ∃ pk : Pk, good pk ∧ 0 ≤ δg pk ∧ 0 ≤ sR pk ∧
      Cp * κg pk / σ pk + mg pk * hg pk * δg pk + sR pk ≤ ε := by
  intro ε hε
  have hu1 : Tendsto (fun u : ℕ => Cp * Real.exp (-(u : ℝ)) / σ₀ + M * Real.exp (-(c * u)))
      atTop (𝓝 (Cp * 0 / σ₀ + M * 0)) := by
    have he : Tendsto (fun u : ℕ => Real.exp (-(u : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
    have he' : Tendsto (fun u : ℕ => Real.exp (-(c * u))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
      exact Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
    exact ((he.const_mul Cp).div_const σ₀).add (he'.const_mul M)
  simp only [mul_zero, zero_div, add_zero] at hu1
  have hu2 := hu1.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨u, hu, hgraph⟩ := (inp.and hu2).exists
  have hCs1 : 0 < |Cs| + 1 := by positivity
  have hζpos : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), 0 < ζ := self_mem_nhdsWithin
  have hζb : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), 0 < ζ ∧ ζ < ε / (4 * (|Cs| + 1)) :=
    hζpos.and (nhdsWithin_le_nhds (gt_mem_nhds (div_pos hε (by positivity))))
  obtain ⟨ζ, hζN, hζ0, hζlt⟩ := (hu.and hζb).exists
  have hN1 : Tendsto (fun N₀ : ℕ => 1 / ((N₀ : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hN2 := hN1.eventually (gt_mem_nhds hζ0)
  obtain ⟨N₀, hN, hNζ⟩ := (hζN.and hN2).exists
  obtain ⟨pk, hgd, hσ, hκ, hδ0, hδ, hsR0, hsR⟩ := hN
  refine ⟨pk, hgd, hδ0, hsR0, ?_⟩
  have h1 : Cp * κg pk / σ pk ≤ Cp * Real.exp (-(u : ℝ)) / σ₀ := by
    rw [div_le_div_iff₀ (hσpos pk) hσ₀]
    have : Cp * κg pk * σ₀ ≤ Cp * Real.exp (-(u : ℝ)) * σ₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ hCp0) hσ₀.le
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_left hσ (mul_nonneg hCp0 (Real.exp_pos _).le)
  have h3 : sR pk ≤ ε / 2 := by
    refine hsR.trans ?_
    have h0 : 0 ≤ 1 / ((N₀ : ℝ) + 1) := by positivity
    have hle : Cs * (ζ + 1 / ((N₀ : ℝ) + 1)) ≤ |Cs| * (2 * ζ) :=
      calc Cs * (ζ + 1 / ((N₀ : ℝ) + 1)) ≤ |Cs| * (ζ + 1 / ((N₀ : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (le_abs_self Cs) (by linarith)
        _ ≤ |Cs| * (2 * ζ) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    refine hle.trans ?_
    have hlt : |Cs| * (2 * ζ) ≤ |Cs| * (2 * (ε / (4 * (|Cs| + 1)))) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    refine hlt.trans ?_
    rw [show |Cs| * (2 * (ε / (4 * (|Cs| + 1)))) = ε / 2 * (|Cs| / (|Cs| + 1)) by
      field_simp; ring]
    have : |Cs| / (|Cs| + 1) ≤ 1 := (div_le_one hCs1).2 (by linarith)
    nlinarith
  linarith

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p)
  {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ}
  {Bst : ℝ} (hρM : ρ (μ.support)ᶜ = 0)
  (hρC : ∀ᵐ x ∂ρ, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC) (R : ChartRestV2 P ρ W Bst)
  (Rf : FirstRowData (chartsROfAtlas P ρ hρM hρC R).frame) {gq : ℕ}
  (Cg : ℕ × P.𝒜 → Matrix (Fin G.V.dV) (Fin gq) ℝ) (hCg : Measurable Cg)

variable {G P hρM hρC R Rf Cg hCg}

end Small

end DiscreteRepair
end RationalBilliards
