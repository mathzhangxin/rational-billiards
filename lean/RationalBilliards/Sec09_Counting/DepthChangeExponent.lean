/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.DepthChange
import RationalBilliards.Sec09_Counting.ReturnMatrixContinuation
import RationalBilliards.Sec08_Matching.FlatLineData

/-!
# The change of the depth with the exponent of the paper

Paper, tex 3881–3883, 3929–3937.  `exists_depth_step2`: `|W_{j+l} - W_j| ≤ 2 l + c`.  It gives
the
mesh ratio `e^{2l}` of the fine cells, and with it the bound `R e^{4l}` of the occupied successor
cells
across a gap (`Sat12Disc.PlaneCode.near_gap`).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat12Disc

open Dynamics Moduli Thm18 Sat9Box StageCodingV3 StratumCharts StageChartsV2 Sat10Inc GeomAtlas
  Sat8Depth Thm18.StratumInputs FlatGr Thm18.Cover Thm18.Cover.FlatBundle Sat11Com

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **the change of the depth with the exponent of the paper**: `|W_{j+l} - W_j| ≤ 2 l + c`
between two complete visits `1 ≤ j`, `j + l` with earlier points in an admissible set:
`D_j / D_{j+l} = e^l a`, and "`a ≪ e^h`, the next width is at least a compact constant times
`e^{-2h}` times the old one" (tex 3881–3883); "a fine mesh at the next visit is at least a compact
multiple of `e^{-2l}` times its present value" (tex 3929–3930). The loss `c (1 + l)` is split with
the exponent of the paper -/
theorem exists_depth_step2 {I : StratumInputs 𝔐 μ} (GD : GeomData I) (hlb : SysLB 𝔐 μ)
    {FI : FlatInputs I.G} {r : ℕ} {Fg : FlatBundle FI 0 → bSub FI r}
    {Fk : FlatBundle FI 0 → bSub FI (r + 1)}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKr : RetBase P Kr)
    (T : FlagLabelIn I FI Fg Fk P Kr) (hFg : Measurable Fg) (hFk : Measurable Fk)
    (hbg : ∀ ω, piB FI r (Fg ω).1 = ω) (hbk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω)
    {W : ℕ → unitAreaLocus A → ℝ} (hWD : (T.toDepthData hFg hFk hbg hbk).IsDepth W) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (j l : ℕ) (ω : unitAreaLocus A), ω ∈ T.H j → ω ∈ T.H (j + l) →
      PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j → PlaqueAtlasT.earlyPt P j ω ∈ Kr →
      PlaqueAtlasT.earlyPt P (j + l) ω ∈ PlaqueAtlasT.hitReg P (j + l) →
      PlaqueAtlasT.earlyPt P (j + l) ω ∈ Kr → |W (j + l) ω - W j ω| ≤ c * (1 + l) ∧
        (1 ≤ j → |W (j + l) ω - W j ω| ≤ 2 * l + c) := by
  obtain ⟨L₀, L, C, hsec, hT, hb⟩ := exists_gridNorm GD hlb hKr
  obtain ⟨Pa, hPa, hPb⟩ := exists_ρabs_bound I.G
  set DD := T.toDepthData hFg hFk hbg hbk with hDD
  obtain ⟨c₀, C', hc₀, hC', hr⟩ := hWD.flat.hrange
    (fun j => T.H j ∩ {x | PlaqueAtlasT.earlyPt P j x ∈ Kr}) DD.Ce (fun j x hx => hx.1)
    fun j x hx => DD.hCe j x hx.1 hx.2
  set B₀ := (I.G.V.N : ℝ) * (Pa * (C + 1)) with hB₀
  have hC0 := hT.1
  refine ⟨2 + |Real.log B₀| + c₀ + C', by positivity, fun j l ω h h' h1 h2 h3 h4 => ?_⟩
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine ⟨?_, fun h => absurd h (by norm_num)⟩
    have h5 := hr (0 + l) ω ⟨h', h4⟩
    rw [hWD.flat.hW0, sub_zero]
    refine h5.trans ?_
    have h6 : (((0 + l : ℕ)) : ℝ) = l := by simp
    rw [h6]
    have h7 := abs_nonneg (Real.log B₀)
    nlinarith [mul_nonneg h7 hl0, mul_nonneg hC' hl0]
  have hg : ω ∈ I.G.good := T.hHg j h
  have hz1 := hsec ⟨_, hb j ω h1 h2, rfl⟩
  have hz2 := hsec ⟨_, hb (j + l) ω h3 h4, rfl⟩
  set γ := γint I.G j (j + l) ω with hγ
  have hbd := gint_bound hT hg hz1 hz2
  set B := (C + 1) * Real.exp l with hB
  have hB0 : 0 ≤ B := by positivity
  have hγ1 : ∀ v, ‖I.G.ρ γ v‖ ≤ B * ‖v‖ := fun v => by
    have h5 := (hbd v).1
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h5
    exact h5.trans (le_of_eq (by rw [hB]; ring))
  have hγ2 : ∀ v, ‖I.G.ρ γ⁻¹ v‖ ≤ B * ‖v‖ := fun v => by
    have h5 := (hbd (I.G.ρ γ⁻¹ v)).2
    have h6 : I.G.ρ γ (I.G.ρ γ⁻¹ v) = v := by
      show (I.G.ρ γ * I.G.ρ γ⁻¹) v = v
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [h6] at h5
    exact h5.trans (le_of_eq (by rw [hB]; ring))
  have hTm : DD.L.Tm (j + l) j ω = I.G.ρabs γ⁻¹ := rfl
  have hQ : I.G.ρabs γ * DD.L.Tm (j + l) j ω = 1 := by
    rw [hTm, ← I.G.ρabs_mul, mul_inv_cancel, I.G.ρabs_one]
  -- the plane `G` of the later point goes back
  have hQG : ∀ u ∈ DD.L.Gp (DD.L.lbl j ω), I.G.ρabs γ *ᵥ u ∈
      DD.L.Gp (DD.L.lbl (j + l) ω) := by
    intro u hu
    obtain ⟨U, hU⟩ := exists_flatPlaneAt (p := I.G.sec ω) (hbg (τB FI ω))
    have e1 := T.hGp j ω h
    have e2 := T.hGp (j + l) ω h'
    rw [T.heqg j ω h] at e1
    rw [T.heqg (j + l) ω h'] at e2
    have e3 := FlagLabelIn.plane_transport hg hU e1
    have e4 := FlagLabelIn.plane_transport hg hU e2
    have hu' : u ∈ T.Gp (PlaqueAtlasT.earlyPt P j ω).1 := hu
    show _ ∈ T.Gp (PlaqueAtlasT.earlyPt P (j + l) ω).1
    rw [e3] at hu'
    rw [e4]
    obtain ⟨w, hw, rfl⟩ := hu'
    refine ⟨w, hw, ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec, ← I.G.ρabs_mul]
    congr 2
    have e5 : SL2.aSL (-(j : ℝ)) =
        SL2.aSL (((j + l : ℕ) : ℝ) - j) * SL2.aSL (-((j + l : ℕ) : ℝ)) := by
      rw [SL2.aSL_mul]; congr 1; ring
    rw [e5, I.G.deckElt_mul _ _ hg, _root_.mul_inv_rev, hγ, γint, mul_inv_cancel_left]
  have hrat := ratLog_le DD.L (Nat.le_add_right j l) (ω := ω) h h' hQ hQG (B := Pa * B)
    (fun a => by rw [hTm]; exact hPb _ B hB0 hγ2 a) (hPb _ B hB0 hγ1)
  have hsub := hWD.flat.hsub (j + l) j hj (Nat.le_add_right j l) ω h h'
  have hN : 0 < (I.G.V.N : ℝ) := by
    rcases Nat.eq_zero_or_pos I.G.V.N with h0 | h0
    · exfalso
      have h5 := DD.L.hln1 j ω h
      have h6 : IsEmpty (Fin I.G.V.N) := by rw [h0]; infer_instance
      simp [dotProduct] at h5
    · exact_mod_cast h0
  have hlog : Real.log ((I.G.V.N : ℝ) * (Pa * B)) = Real.log B₀ + l := by
    have h5 : (I.G.V.N : ℝ) * (Pa * B) = B₀ * Real.exp l := by rw [hB₀, hB]; ring
    rw [h5, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  rw [hlog] at hrat
  have h7 := abs_le.1 hrat
  have h8 := le_abs_self (Real.log B₀)
  have h9 := abs_nonneg (Real.log B₀)
  push_cast at hsub
  have h10 : |W (j + l) ω - W j ω| ≤ 2 * l + |Real.log B₀| := by
    rw [abs_le]; constructor <;> linarith [h7.1, h7.2]
  refine ⟨h10.trans ?_, fun _ => h10.trans (by linarith)⟩
  nlinarith [mul_nonneg h9 hl0, mul_nonneg hC' hl0, mul_nonneg hc₀ hl0]

end Sat12Disc
end RationalBilliards
