/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.MessageKeys

/-!
# The numbers of the row frames of the relative stage

The second rows of the plaque data of a compact restriction are bounded (`CptRet.exists_row_bound`,
tex 4902); the inequalities between the constants hold for all large `h` (`eventually_rowNum`, tex
4902–4905), and "take `cd ≤ e^{-6h}` at late visits" (`exists_late_row`).
-/

open Filter Topology

namespace RationalBilliards
namespace Sat14Rel

open DiscreteAssembly StageRelV6

/-- the constant `c_l` of the row frames, from `C₀` and the bound of the second rows (C) -/
noncomputable def clR (K : DiscreteConstants) (Crad : ℝ) : ℝ := K.C₀ / (4 * (2 * Crad + 1))

/-- (C) the inequalities between the tolerance `τ = e^{-12h}`, the constants and `h` -/
def RowNum (K : DiscreteConstants) (Crad : ℝ) (h : ℕ) : Prop :=
  2 * tauRel h + clR K Crad * K.ρb * Real.exp (-(4 * h)) * (2 * Crad + tauRel h) <
      K.C₀ * K.ρb * Real.exp (-(4 * h)) ∧
    clR K Crad * K.ρb * Real.exp (-(4 * h)) ≤ 1 / 2 ∧
    2 * K.C ^ 2 * clR K Crad * K.ρb * Real.exp (-(2 * h)) ≤ 1

lemma tendsto_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun h : ℕ => Real.exp (-(a * h))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha))

/-- **the inequalities hold for all large `h`** (tex 4902–4905) -/
theorem eventually_rowNum {K : DiscreteConstants} (hC : 0 < K.C₀) {Crad : ℝ} (hCr : 0 ≤ Crad) :
    ∀ᶠ h : ℕ in atTop, RowNum K Crad h := by
  have hρ := K.hρb
  have hcl : 0 < clR K Crad := by unfold clR; positivity
  have h1 : ∀ᶠ h : ℕ in atTop, Real.exp (-(8 * h)) < K.C₀ * K.ρb / 4 :=
    (tendsto_exp_neg_mul (a := 8) (by norm_num)).eventually (gt_mem_nhds (by positivity))
  have h2 : ∀ᶠ h : ℕ in atTop, clR K Crad * K.ρb * Real.exp (-(4 * h)) < 1 / 2 := by
    have := (tendsto_exp_neg_mul (a := 4) (by norm_num)).const_mul (clR K Crad * K.ρb)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  have h3 : ∀ᶠ h : ℕ in atTop, 2 * K.C ^ 2 * clR K Crad * K.ρb * Real.exp (-(2 * h)) < 1 := by
    have := (tendsto_exp_neg_mul (a := 2) (by norm_num)).const_mul
      (2 * K.C ^ 2 * clR K Crad * K.ρb)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h1, h2, h3] with h h1 h2 h3
  refine ⟨?_, h2.le, h3.le⟩
  have e4 := Real.exp_pos (-(4 * (h : ℝ)))
  have hτ : tauRel h = Real.exp (-(8 * (h : ℝ))) * Real.exp (-(4 * (h : ℝ))) := by
    rw [tauRel, ← Real.exp_add]; congr 1; ring
  have hτ1 : tauRel h ≤ 1 := by
    rw [tauRel]; exact Real.exp_le_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) h; linarith)
  have h5 : clR K Crad * (2 * Crad + 1) = K.C₀ / 4 := by unfold clR; field_simp
  have h6 : clR K Crad * K.ρb * Real.exp (-(4 * h)) * (2 * Crad + tauRel h) ≤
      K.C₀ / 4 * K.ρb * Real.exp (-(4 * h)) := by
    calc _ ≤ clR K Crad * K.ρb * Real.exp (-(4 * h)) * (2 * Crad + 1) := by gcongr
      _ = (clR K Crad * (2 * Crad + 1)) * K.ρb * Real.exp (-(4 * h)) := by ring
      _ = _ := by rw [h5]
  have h7 : 2 * tauRel h < K.C₀ * K.ρb / 2 * Real.exp (-(4 * h)) := by
    rw [hτ]
    nlinarith
  have h8 : 0 < K.C₀ * K.ρb * Real.exp (-(4 * h)) := by positivity
  nlinarith

/-- **late visits** ("take `cd ≤ e^{-6h}` at late visits", tex 4904–4905) -/
theorem exists_late_row (K : DiscreteConstants) (hC : 0 < K.C₀) {Crad : ℝ} (hCr : 0 ≤ Crad)
    (h : ℕ) (a cW : ℝ) : ∃ jl₀ : ℕ, ∀ j : ℕ, jl₀ ≤ j →
      a * (K.d * K.d * Sat13Rel.side cW j) ≤ clR K Crad * K.ρb * Real.exp (-(4 * h)) := by
  have hρ := K.hρb
  have hcl : 0 < clR K Crad := by unfold clR; positivity
  have h1 := (tendsto_exp_neg_mul (a := 1) (by norm_num)).const_mul (a * (K.d * K.d * cW))
  rw [mul_zero] at h1
  obtain ⟨n, hn⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds
    (show 0 < clR K Crad * K.ρb * Real.exp (-(4 * h)) by positivity)))
  refine ⟨n, fun j hj => le_trans (le_of_eq ?_) (hn j hj).le⟩
  rw [Sat13Rel.side, one_mul]
  ring

section Bound

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageDiscV7 StageTestsV4
  MixedCase MeasureTheory
open scoped MatrixGroups

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}

/-- the second rows of the plaque data of a compact restriction are bounded (tex 4056, 4784) -/
theorem CptRet.exists_row_bound {P : PlaqueAtlas G Wf p} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    {L : Set G.Mt} (h : Sat10Rel.CptRet P Kr L) :
    ∃ Cy : ℝ, 0 ≤ Cy ∧ ∀ (K : DiscreteConstants) (hd : K.d = G.V.dV), ∀ y ∈ Kr,
      eucl (rowCast G hd (labRow G P y.1)) ≤ Cy := by
  have h1 : Continuous fun q : G.Mt => eucl (G.dev q).2 := by
    have h2 : Continuous fun q : G.Mt => (G.dev q).2 := continuous_snd.comp G.dev_cont
    simp only [eucl]
    exact Real.continuous_sqrt.comp (h2.dotProduct h2)
  obtain ⟨C, hC⟩ := h.cpt.bddAbove_image h1.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun K hd y hy => le_max_of_le_left ?_⟩
  rw [eucl_rowCast7, ← labRow_eq G P (h.hit y hy) y.2]
  exact hC ⟨_, h.mem y hy, rfl⟩

end Bound

end Sat14Rel
end RationalBilliards
