/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.DiscreteIncidence
import RationalBilliards.Sec08_Matching.RetainedRegularPoints
import RationalBilliards.Sec11_Relative.FirstMatrices
import RationalBilliards.Sec09_Counting.DiscreteInitialCells
import RationalBilliards.Sec08_Matching.FlatLineData

/-!
# The size of the depth and the number of first matrices

The backward transport has Hodge norm at most `e^j`, by [Fo02] (`eucl_Abw_le`), so
`|W_j| ≤ c (1 + j)` at the visits in the compact restriction (`exists_depth_le`); hence the count
of the initial outcomes of Section 9.3 (`initBd`). Paper: tex 3943–3947.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat14Disc

open Dynamics Moduli FlatGr MixedCase Cor59Alg Thm18 Thm18.StratumInputs StratumCharts StageChartsV2
  StageCodingV3 Sat8Depth Sat9Box Sat11Com Sat12Disc
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **the backward transport on `B` has Hodge norm at most `e^j`** ([Fo02]) -/
theorem eucl_Abw_le {G : Cover (g := g) (κ := κ) μ} (FI : FlatInputs G) (j : ℕ)
    (ω : FlatBundle FI 0) (v : Fin (G.V.N - 2) → ℝ) :
    eucl (Abw FI j ω *ᵥ v) ≤ Real.exp j * eucl v := by
  refine eucl_le_of_sq (Real.exp_pos _).le ?_
  refine (quad_cocB_le FI (hodge_aSL_le (-(j : ℝ))) ω v).trans (le_of_eq ?_)
  rw [abs_neg, Nat.abs_cast, ← Real.exp_natCast_mul]
  norm_num

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G} {r : ℕ}
  {Fg : FlatBundle FI 0 → bSub FI r} {Fk : FlatBundle FI 0 → bSub FI (r + 1)}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
  {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}

/-- **the size of the depth at the visits in the restriction**: `W_j = j - log b(ω) + log b_j` with
`b_j ≪ e^j b(ω)`, so `W_j ≤ 2 j + c` -/
theorem exists_depth_le (T : FlagLabelIn I FI Fg Fk P Kr) (hFg : Measurable Fg)
    (hFk : Measurable Fk)
    (hbg : ∀ ω, piB FI r (Fg ω).1 = ω) (hbk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω)
    {W : ℕ → unitAreaLocus A → ℝ} (hWD : (T.toDepthData hFg hFk hbg hbk).IsDepth W) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (l : ℕ) (ω : unitAreaLocus A), ω ∈ T.H l →
      PlaqueAtlasT.earlyPt P l ω ∈ Kr → |W l ω| ≤ c * (1 + l) ∧ W l ω ≤ 2 * l + c := by
  set DD := T.toDepthData hFg hFk hbg hbk with hDD
  obtain ⟨c₀, C', hc₀, hC', hr⟩ := hWD.flat.hrange
    (fun j => T.H j ∩ {x | PlaqueAtlasT.earlyPt P j x ∈ Kr}) DD.Ce (fun j x hx => hx.1)
    fun j x hx => DD.hCe j x hx.1 hx.2
  refine ⟨c₀ + C' + |T.Ct| + |T.Ce|, by positivity, fun l ω h h' => ⟨?_, ?_⟩⟩
  · refine (hr l ω ⟨h, h'⟩).trans ?_
    have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have h1 := abs_nonneg T.Ct
    have h2 := abs_nonneg T.Ce
    nlinarith [mul_nonneg hC' hl, mul_nonneg h1 hl, mul_nonneg h2 hl]
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [hWD.flat.hW0]; positivity
    have h1 := hWD.term l hl ω h
    have h2 := (abs_le.1 (DD.hCe l ω h h')).2
    have h3 := (abs_le.1 (T.hCt ω)).1
    obtain ⟨h4, h5⟩ := T.hpos l ω h
    have h6 : hodLog I FI Fg Fk l ω ≤ l + Real.log (eucl (I.wCan FI Fg Fk (τB FI ω))) := by
      rw [← Real.log_exp (l : ℝ), ← Real.log_mul (Real.exp_pos _).ne' h4.ne']
      refine Real.log_le_log h5 ?_
      exact (Dq_le_eucl (fun n => Abw FI n (τB FI ω)) (frS FI r (Fg (τB FI ω)).1)
        (I.wCan FI Fg Fk (τB FI ω)) (gramDet_Abw_pos FI l _ (Fg (τB FI ω)))).trans
          (eucl_Abw_le FI l _ _)
    have h7 := le_abs_self T.Ct
    have h8 := le_abs_self T.Ce
    have h9 : W l ω = (l : ℝ) - T.tF ω + DD.L.flatLog l ω := h1
    have h10 : DD.L.flatLog l ω - hodLog I FI Fg Fk l ω ≤ T.Ce := h2
    rw [h9]
    linarith

/-- **the premise of the count of the initial outcomes at a stage** (tex 3943–3947) -/
theorem initBd (GD : GeomData I) (hlb : SysLB 𝔐 μ) (hKr : RetReg P Kr)
    (T : FlagLabelIn I FI Fg Fk P Kr) (hFg : Measurable Fg) (hFk : Measurable Fk)
    (hbg : ∀ ω, piB FI r (Fg ω).1 = ω) (hbk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω)
    {W : ℕ → unitAreaLocus A → ℝ} (hWD : (T.toDepthData hFg hFk hbg hbk).IsDepth W)
    {Ct : Set (unitAreaLocus A)} (hCt : IsCompact Ct) (hCg : Ct ⊆ I.G.good)
    {Rg : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hRg : Rg ⊆ termSet P Ct) :
    InitBd P Kr T.H Rg W := by
  classical
  obtain ⟨cU, hcU, hU⟩ := exists_depth_le T hFg hFk hbg hbk hWD
  obtain ⟨L₁, hL₁, hsL₁⟩ := GD.sec_bdd Ct hCt
  obtain ⟨C₁, hC₁, hL₂, hLf, hb⟩ := hKr.base
  obtain ⟨Cm, hCm, hcard⟩ := Sat13Rel.exists_card_first hlb I.G I.shear hL₁ hL₂ hLf
  refine ⟨cU, Cm, hcU, hCm, hU, fun l T' hT => ?_⟩
  refine le_trans (le_of_eq ?_) (hcard l T' fun ω hω => ?_)
  · refine congrArg (fun n : ℕ => (n : ℝ)) (congrArg Finset.card ?_)
    ext t
    exact Finset.mem_image.trans Finset.mem_image.symm
  · obtain ⟨h1, h2, h3⟩ := hT ω hω
    have h4 : ω ∈ Ct := mem_of_termSet h1 (hRg h3)
    exact ⟨hCg h4, hsL₁ ω h4 ((P.earlyPt_mem_iff l ω).1 h1.2).1, ⟨_, hb l ω h1 h2, rfl⟩⟩

end Sat14Disc
end RationalBilliards
