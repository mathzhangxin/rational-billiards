/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.PartnerBranches
import RationalBilliards.Sec11_Relative.PairGeometry

/-!
# The bounds of a matched row from the bounds of the patches

Paper, tex 2937–2950, 4783–4787.

`rowBd_of_lab`: for a matched pair of labels of a small patch (`Sat13Rel.LabBd`) and a retained
source of the plaque with bounded first row, the base row and the frame of the plaque are a basis of
its plane with bounded coordinates, and the rows are bounded (`Sat14Rel.RowBd`), with a constant
that depends on the bounds of the patches only (`bdC`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 DiscreteAssembly StratumDisc StratumDisc2
  StageRelV6 StageGraphObjs StageGoodBlocks StageTestsV4 StageDiscV7 Sat7Rel Sat10Rel Sat11Rel
  Sat13Rel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the bound of the base row of a plaque with a retained source -/
noncomputable def bdX {ω₀ : ℝ} (B : Bd85 ω₀) : ℝ := B.Cx + 2 * |B.ηp| + B.C₂

/-- the constant of `rowBd_of_lab` -/
noncomputable def bdC {ω₀ : ℝ} (B : Bd85 ω₀) (p : ℕ) : ℝ :=
  |ω₀| * B.Cy + p * ((1 + |ω₀| * B.Cy * bdX B) / B.c₁) + B.Cx + B.Cy + |B.ηp| +
    (B.Cy / B.c₁ + |ω₀| * B.Cx * (2 * |B.ηp| + B.C₂))

lemma _root_.RationalBilliards.Sat15Rel.Cx_le_bdC {ω₀ : ℝ} (B : Bd85 ω₀) (p : ℕ) :
    B.Cx ≤ bdC B p := by
  obtain ⟨-, -, hCx, hCy, hc₁, hC₂⟩ := B.pos
  have h1 : 0 ≤ bdX B := by unfold bdX; positivity
  have h2 : 0 ≤ |ω₀| * B.Cy + p * ((1 + |ω₀| * B.Cy * bdX B) / B.c₁) := by positivity
  have h3 : 0 ≤ B.Cy / B.c₁ + |ω₀| * B.Cx * (2 * |B.ηp| + B.C₂) := by positivity
  have h4 := abs_nonneg B.ηp
  unfold bdC
  linarith

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ : ℕ}
  {P : PlaqueAtlas G Wf p₁} {K : DiscreteConstants} {hd : K.d = G.V.dV} {ω₀ : ℝ} {B : Bd85 ω₀}

/-- **the bounds of a matched row**, see the module docstring -/
theorem rowBd_of_lab {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) (hL : LabBd P hd B a a')
    (hω : ω₀ = ‖Sat6RelRankOne.formCLM (omK G hd)‖) {x₀ : Fin G.V.dV → ℝ}
    {w : Fin p₁ → Fin G.V.dV → ℝ}
    (hlin : ∀ z : Fin p₁ → ℝ, (G.dev (P.plaqueEv (a.2, z))).1 = x₀ + ∑ k, z k • w k)
    (hfst : ∀ k : Fin p₁, k.1 = 0 → ∃ r : ℝ, 0 < r ∧ w k = r • labRow G P a)
    {z₀ : Fin p₁ → ℝ} (hz₀ : z₀ ∈ Icc (0 : Fin p₁ → ℝ) 1) (hx : ‖rowE P hd a z₀‖ ≤ B.Cx) :
    RowBd G P hd (bdC B p₁) a a' (cst G hd x₀) (fun k => cst G hd (w k)) (rowE P hd a z₀) := by
  obtain ⟨hM, hβ, hCx, hCy, hc₁, hC₂⟩ := B.pos
  have hω0 : |ω₀| = ω₀ := abs_of_nonneg (by rw [hω]; positivity)
  have hω0' : 0 ≤ ω₀ := by rw [hω]; positivity
  have hη := abs_nonneg B.ηp
  have hX0 : 0 ≤ bdX B := by unfold bdX; positivity
  have hQ : 0 ≤ (1 + |ω₀| * B.Cy * bdX B) / B.c₁ := by positivity
  have hpQ : 0 ≤ (p₁ : ℝ) * ((1 + |ω₀| * B.Cy * bdX B) / B.c₁) := by positivity
  have hωy : 0 ≤ |ω₀| * B.Cy := by positivity
  have hE0 : 0 ≤ B.Cy / B.c₁ := by positivity
  have hE1 : 0 ≤ |ω₀| * B.Cx * (2 * |B.ηp| + B.C₂) := by positivity
  have hE : 0 ≤ B.Cy / B.c₁ + |ω₀| * B.Cx * (2 * |B.ηp| + B.C₂) := by positivity
  have e0 : rowE P hd a 0 = cst G hd x₀ := by
    rw [rowE, hlin]; simp
  -- the base row
  have hb : ‖cst G hd x₀‖ ≤ bdX B := by
    have h0 : (0 : Fin p₁ → ℝ) ∈ Icc (0 : Fin p₁ → ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 := hL.near 0 h0
    have h2 := hL.near z₀ hz₀
    have h3 := hL.up' 0 z₀
    have h4 : dist (0 : Fin p₁ → ℝ) z₀ ≤ 1 := by
      rw [dist_pi_le_iff zero_le_one]
      intro k
      rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, abs_of_nonneg (hz₀.1 k)]
      exact hz₀.2 k
    have h5 : B.C₂ * dist (0 : Fin p₁ → ℝ) z₀ ≤ B.C₂ := mul_le_of_le_one_right hC₂ h4
    have e : cst G hd x₀ = rowE P hd a z₀ + (rowE P hd a' z₀ - rowE P hd a z₀) +
        (rowE P hd a' 0 - rowE P hd a' z₀) - (rowE P hd a' 0 - rowE P hd a 0) := by
      rw [e0]; abel
    rw [e, bdX]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
      le_rfl).trans ?_
    linarith [le_abs_self B.ηp]
  refine ⟨fun v hv => ?_, hx.trans ?_, ?_, hL.yn.trans ?_, fun k hk => ?_⟩
  · obtain ⟨c, hc⟩ := mem_colSp.1 hv
    rw [coneMatK_eq_labFrame G P hd ha] at hc
    have hcv : v = cst G hd (labFrame G P a *ᵥ c) := by
      rw [cst_apply, ← hc]
    have hcd : c = Fin.cons 1 (Fin.tail c) + (c 0 - 1) • Fin.cons 1 (0 : Fin p₁ → ℝ) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simp [Fin.tail]
    have hu : labFrame G P a *ᵥ c = c 0 • x₀ + ∑ k, Fin.tail c k • w k := by
      conv_lhs => rw [hcd]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, labFrame_cons G P ha, labFrame_cons G P ha, hlin,
        hlin]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, sub_smul, one_smul]
      abel
    have hy : ∀ z, G.V.Ωf (G.dev (P.plaqueEv (a.2, z))).1 (labRow G P a) = 1 := fun z => by
      rw [← labRow_eq G P ha z]; exact G.dev_area _
    have hc0 : G.V.Ωf (labFrame G P a *ᵥ c) (labRow G P a) = c 0 := by
      conv_lhs => rw [hcd]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, labFrame_cons G P ha, labFrame_cons G P ha,
        map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hy, hy, smul_eq_mul]
      ring
    have h1 : |c 0| ≤ |ω₀| * B.Cy * ‖v‖ := by
      have h := abs_Ωf_le hd (labFrame G P a *ᵥ c) (labRow G P a)
      rw [hc0, ← hω, ← hcv] at h
      refine h.trans ?_
      rw [hω0]
      calc ω₀ * ‖v‖ * _ ≤ ω₀ * ‖v‖ * B.Cy := mul_le_mul_of_nonneg_left hL.yn (by positivity)
        _ = _ := by ring
    have hs : v = c 0 • cst G hd x₀ + ∑ k, Fin.tail c k • cst G hd (w k) := by
      rw [hcv, hu, map_add, map_smul, map_sum]
      simp only [map_smul]
    have h2 : ‖∑ k, Fin.tail c k • cst G hd (w k)‖ ≤ (1 + |ω₀| * B.Cy * bdX B) * ‖v‖ := by
      have e : ∑ k, Fin.tail c k • cst G hd (w k) = v - c 0 • cst G hd x₀ := by
        rw [eq_sub_iff_add_eq, add_comm]; exact hs.symm
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have := mul_le_mul h1 hb (norm_nonneg _) (by positivity)
      linarith
    have h3 : B.c₁ * dist (Fin.tail c) 0 ≤ (1 + |ω₀| * B.Cy * bdX B) * ‖v‖ := by
      refine (hL.lo (Fin.tail c) 0).trans (le_trans (le_of_eq ?_) h2)
      rw [e0, rowE, hlin, map_add, map_sum, add_sub_cancel_left]
      simp only [map_smul]
    have h4 : dist (Fin.tail c) 0 ≤ (1 + |ω₀| * B.Cy * bdX B) / B.c₁ * ‖v‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]; linarith
    have h5 : ∑ k, |Fin.tail c k| ≤ p₁ * ((1 + |ω₀| * B.Cy * bdX B) / B.c₁ * ‖v‖) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_).trans (le_of_eq (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      have h := (dist_le_pi_dist (Fin.tail c) 0 k).trans h4
      rwa [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs] at h
    refine ⟨c 0, Fin.tail c, hs, ?_⟩
    have h6 : 0 ≤ (B.Cx + B.Cy + |B.ηp| +
        (B.Cy / B.c₁ + |ω₀| * B.Cx * (2 * |B.ηp| + B.C₂))) * ‖v‖ := by positivity
    rw [bdC]
    nlinarith [h1, h5, h6]
  · rw [bdC]; linarith
  · have h := hL.nearY
    have h1 := norm_add_le (cst G hd (labRow G P a')  - cst G hd (labRow G P a))
      (cst G hd (labRow G P a))
    rw [sub_add_cancel] at h1
    refine h1.trans ?_
    rw [bdC]
    linarith [hL.yn, le_abs_self B.ηp]
  · rw [bdC]; linarith
  · obtain ⟨r, hr, hw⟩ := hfst k hk
    set y := cst G hd (labRow G P a) with hyd
    have hey : rowE P hd a (Pi.single k 1) - rowE P hd a 0 = r • y := by
      rw [e0, rowE, hlin, map_add, add_sub_cancel_left, hyd, ← map_smul, ← hw]
      refine congrArg _ ((Finset.sum_eq_single k (fun i _ hi => ?_) fun h =>
        absurd (Finset.mem_univ k) h).trans ?_)
      · rw [Pi.single_eq_of_ne hi, zero_smul]
      · rw [Pi.single_eq_same, one_smul]
    have hn : ‖r • y‖ = r * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hs1 : Pi.single k 1 ∈ Icc (0 : Fin p₁ → ℝ) 1 := by
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> by_cases h : i = k <;> simp [h, Pi.single_apply]
    have hd1 : dist (Pi.single k 1 : Fin p₁ → ℝ) 0 ≤ 1 := by
      rw [dist_pi_le_iff zero_le_one]
      intro i
      rw [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (hs1.1 i)]
      exact hs1.2 i
    have hd2 : 1 ≤ dist (Pi.single k 1 : Fin p₁ → ℝ) 0 := by
      have h := dist_le_pi_dist (Pi.single k 1 : Fin p₁ → ℝ) 0 k
      rwa [Pi.zero_apply, dist_zero_right, Pi.single_eq_same, norm_one] at h
    have hlow : B.c₁ ≤ r * B.Cy := by
      have h1 := hL.lo (Pi.single k 1) 0
      rw [hey, hn] at h1
      have h2 : r * ‖y‖ ≤ r * B.Cy := mul_le_mul_of_nonneg_left hL.yn hr.le
      have h3 : B.c₁ ≤ B.c₁ * dist (Pi.single k 1 : Fin p₁ → ℝ) 0 :=
        le_mul_of_one_le_right hc₁.le hd2
      linarith
    have hup : r * ‖y‖ ≤ 2 * |B.ηp| + B.C₂ := by
      have h1 := hL.near _ hs1
      have h2 := hL.near 0 ⟨le_rfl, zero_le_one⟩
      have h3 := hL.up' (Pi.single k 1) 0
      have h4 : B.C₂ * dist (Pi.single k 1 : Fin p₁ → ℝ) 0 ≤ B.C₂ := mul_le_of_le_one_right hC₂ hd1
      have e : r • y = (rowE P hd a' (Pi.single k 1) - rowE P hd a' 0) +
          (rowE P hd a' 0 - rowE P hd a 0) -
            (rowE P hd a' (Pi.single k 1) - rowE P hd a (Pi.single k 1)) := by
        rw [← hey]; abel
      rw [← hn, e]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      linarith [le_abs_self B.ηp]
    have hone : 1 ≤ |ω₀| * B.Cx * ‖y‖ := by
      have h1 := abs_Ωf_le hd (G.dev (P.plaqueEv (a.2, z₀))).1 (labRow G P a)
      rw [← labRow_eq G P ha z₀, G.dev_area, abs_one, ← hω, labRow_eq G P ha z₀] at h1
      rw [hω0]
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hω0')
        (norm_nonneg _))
    refine ⟨r⁻¹, inv_pos.2 hr, ?_, ?_, ?_⟩
    · have h1 : r⁻¹ ≤ B.Cy / B.c₁ := by
        rw [inv_le_iff_one_le_mul₀ hr, div_mul_eq_mul_div, le_div_iff₀ hc₁]; linarith
      rw [bdC]; linarith
    · have h1 : r ≤ |ω₀| * B.Cx * (2 * |B.ηp| + B.C₂) := by
        have h2 := mul_le_mul_of_nonneg_left hone hr.le
        have h3 := mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ |ω₀| * B.Cx)
        nlinarith [h2, h3]
      rw [← div_eq_mul_inv, le_div_iff₀ hr, one_mul, bdC]; linarith
    · rw [inv_inv, hw, map_smul]; rfl

end Sat14Rel
end RationalBilliards
