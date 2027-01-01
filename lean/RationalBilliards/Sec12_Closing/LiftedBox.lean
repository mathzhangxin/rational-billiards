/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec12_Closing.ProductBoxRegular

/-!
# The lifted box

"Take a lift away from distinct branch intersections … The counting lift restricts there to the
given local measure. … Write `dL_y(p)` for normalized section volume.  Its density in `p` is
proportional to `Ω(p, y)^{-dim V}`, by the radial Jacobian."

`BoxChart.isBoxLift`: all five fields of `SectionToBox.IsBoxLift` for the box `BoxChart.box` and the
lifted box `BoxChart.Wt`.  The radial Jacobian between the section `y^⊥` of a complete component and
the hyperplane `y₀^⊥` is proved by integrating over the truncated cone `{X : 0 < Ω(X, y) < 1}` in
the two projective coordinates (`lintegral_radial`).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace RationalBilliards
namespace Sat9Box

open Dynamics Moduli Thm18 SectionToBox

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the truncated radial integral -/
lemma lintegral_Ioo_pow (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ s in Ioo 0 a, ENNReal.ofReal (s ^ n) = ENNReal.ofReal (a ^ (n + 1) / (n + 1)) := by
  have hi : IntegrableOn (fun s : ℝ => s ^ n) (Ioo 0 a) :=
    (continuous_pow n).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le, integral_pow]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact pow_nonneg hs.1.le n

namespace BoxChart

variable {G : Cover (g := g) (κ := κ) μ} (b : BoxChart G)

/-- **The radial Jacobian** (tex 5009–5012) -/
theorem flat_slice (hG : Sat7.ProperMod G) (e : G.Cmp) (he : e ∈ G.completeC)
    {y : Fin G.V.dV → ℝ} (hy : y ∈ Metric.ball b.y₀ b.ρ)
    (hz : ∀ z ∈ b.Wt, b.yc (G.pr z) = y → G.comp z = e) :
    ∃ D : ℝ≥0∞, ((G.toSectionData.flatVol e).restrict b.Wt).map G.pr = D • b.box.L y := by
  obtain ⟨xb, yb, ιb, hιb, hxy, hιby, hd⟩ := G.dev_Φ e he
  have hQ : ∀ u ∈ Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ, (u, y) ∈ b.Q := fun u hu => ⟨hu, hy⟩
  -- the points of the lifted slice lie in the component
  have hslice : ∀ u ∈ Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ, G.comp (b.Zt (u, y)) = e :=
    fun u hu => hz _ ⟨_, hQ u hu, rfl⟩ (by
      rw [b.yc_pr hG ⟨_, hQ u hu, rfl⟩, b.dev_Zt' (b.Q_subset (hQ u hu))])
  have hyb : yb = y := by
    have h0 : (0 : Fin (G.V.dV - 1) → ℝ) ∈ Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ :=
      Metric.mem_ball_self b.hρ
    have h1 := G.comp_fiber (b.Zt (0, y)) (G.Φ e 0) (by rw [hslice 0 h0, G.comp_Φ e he])
    rw [hd, b.dev_Zt' (b.Q_subset (hQ 0 h0))] at h1
    first | exact h1 | exact h1.symm
  subst hyb
  have hιi : Function.Injective b.ι := fun u u' h => by rw [← b.hlι u, h, b.hlι]
  obtain ⟨κ₁, h₁0, h₁t, h₁⟩ := lintegral_radial (l := G.V.Ωf.flip b.y₀) b.dim_eq hιi b.hx₀ b.hιy
  obtain ⟨κ₂, h₂0, h₂t, h₂⟩ := lintegral_radial (l := G.V.Ωf.flip yb) b.dim_eq hιb hxy hιby
  set c : ℝ≥0∞ := ENNReal.ofReal (1 / (((G.V.dV - 1 : ℕ) : ℝ) + 1)) with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hpm : Measurable fun s : ℝ => ENNReal.ofReal (s ^ (G.V.dV - 1)) := by fun_prop
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  -- the first coordinate of a vector
  let U : (Fin G.V.dV → ℝ) → (Fin (G.V.dV - 1) → ℝ) := fun X => b.l ((G.V.Ωf X b.y₀)⁻¹ • X - b.x₀)
  have hl₀ : Measurable fun X => G.V.Ωf X b.y₀ :=
    (G.V.Ωf.flip b.y₀).continuous_of_finiteDimensional.measurable
  have hl₁ : Measurable fun X => G.V.Ωf X yb :=
    (G.V.Ωf.flip yb).continuous_of_finiteDimensional.measurable
  have hUm : Measurable U := b.l.continuous_of_finiteDimensional.measurable.comp
    ((hl₀.inv.smul measurable_id).sub_const _)
  let P : Set (Fin G.V.dV → ℝ) := {X | 0 < G.V.Ωf X b.y₀} ∩ U ⁻¹' Metric.ball 0 b.ρ
  have hPm : MeasurableSet P :=
    (measurableSet_lt measurable_const hl₀).inter (hUm measurableSet_ball)
  let T : Set (Fin G.V.dV → ℝ) := {X | 0 < G.V.Ωf X yb} ∩ {X | G.V.Ωf X yb < 1}
  have hTm : MeasurableSet T :=
    (measurableSet_lt measurable_const hl₁).inter (measurableSet_lt hl₁ measurable_const)
  -- the comparison of the two integrals
  have key : ∀ H : (Fin (G.V.dV - 1) → ℝ) → ℝ≥0∞, Measurable H →
      κ₂ * (c * ∫⁻ w, P.indicator (fun X => H (U X)) (xb + ιb w)) =
        κ₁ * (c * ∫⁻ u in Metric.ball 0 b.ρ, ENNReal.ofReal (b.w (u, yb)) * H u) := by
    intro H hH
    set φ : (Fin G.V.dV → ℝ) → ℝ≥0∞ := T.indicator (P.indicator fun X => H (U X)) with hφ
    have hφm : Measurable φ := ((hH.comp hUm).indicator hPm).indicator hTm
    have e₁ := h₁ φ hφm fun X hX => (mem_of_indicator_ne_zero
      (by have := mem_of_indicator_ne_zero hX
          rwa [hφ, indicator_of_mem this] at hX : P.indicator (fun X => H (U X)) X ≠ 0)).1
    have e₂ := h₂ φ hφm fun X hX => (mem_of_indicator_ne_zero hX).1
    rw [e₁] at e₂
    have a₂ : ∀ w, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (G.V.dV - 1)) * φ (s • (xb + ιb w)) =
        c * P.indicator (fun X => H (U X)) (xb + ιb w) := by
      intro w
      have hX : G.V.Ωf (xb + ιb w) yb = 1 := by rw [LinearMap.map_add₂, hxy, hιby, add_zero]
      have h3 : ∀ s ∈ Ioi (0 : ℝ), ENNReal.ofReal (s ^ (G.V.dV - 1)) * φ (s • (xb + ιb w)) =
          (Ioo (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal (s ^ (G.V.dV - 1))) s *
            P.indicator (fun X => H (U X)) (xb + ιb w) := by
        intro s hs
        have hs' : 0 < s := hs
        have hT : s • (xb + ιb w) ∈ T ↔ s ∈ Ioo (0 : ℝ) 1 := by
          show (0 < G.V.Ωf (s • (xb + ιb w)) yb ∧ G.V.Ωf (s • (xb + ιb w)) yb < 1) ↔ _
          rw [LinearMap.map_smul₂, hX, smul_eq_mul, mul_one]; rfl
        have hU : U (s • (xb + ιb w)) = U (xb + ιb w) := by
          show b.l _ = b.l _
          rw [LinearMap.map_smul₂, smul_eq_mul, mul_inv, smul_smul, mul_right_comm,
            inv_mul_cancel₀ hs'.ne', one_mul]
        have hP : s • (xb + ιb w) ∈ P ↔ xb + ιb w ∈ P := by
          show (0 < G.V.Ωf (s • (xb + ιb w)) b.y₀ ∧
            U (s • (xb + ιb w)) ∈ Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ) ↔
            (0 < G.V.Ωf (xb + ιb w) b.y₀ ∧
              U (xb + ιb w) ∈ Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ)
          rw [hU, LinearMap.map_smul₂, smul_eq_mul, mul_pos_iff_of_pos_left hs']
        by_cases h1 : s ∈ Ioo (0 : ℝ) 1
        · rw [hφ, indicator_of_mem (hT.2 h1), indicator_of_mem h1]
          congr 1
          by_cases h2 : xb + ιb w ∈ P
          · rw [indicator_of_mem h2, indicator_of_mem (hP.2 h2), hU]
          · rw [indicator_of_notMem h2, indicator_of_notMem (fun h => h2 (hP.1 h))]
        · rw [hφ, indicator_of_notMem (fun h => h1 (hT.1 h)), indicator_of_notMem h1, zero_mul,
            mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi h3, lintegral_mul_const'' _
        ((hpm.indicator measurableSet_Ioo).aemeasurable)]
      congr 1
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.2 Ioo_subset_Ioi_self, lintegral_Ioo_pow (G.V.dV - 1) one_pos, one_pow]
    have a₁ : ∀ u, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (G.V.dV - 1)) * φ (s • (b.x₀ + b.ι u)) =
        c * (Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ).indicator
          (fun u => ENNReal.ofReal (b.w (u, yb)) * H u) u := by
      intro u
      have hU : ∀ s : ℝ, 0 < s → U (s • (b.x₀ + b.ι u)) = u := fun s hs => by
        show b.l _ = u
        rw [LinearMap.map_smul₂, b.Ω_p, smul_eq_mul, mul_one, inv_smul_smul₀ hs.ne',
          add_sub_cancel_left, b.hlι]
      have hP : ∀ s : ℝ, 0 < s → (s • (b.x₀ + b.ι u) ∈ P ↔
          u ∈ Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ) :=
        fun s hs => by
          show (0 < G.V.Ωf (s • (b.x₀ + b.ι u)) b.y₀ ∧
            U (s • (b.x₀ + b.ι u)) ∈ Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ) ↔ _
          rw [hU s hs, LinearMap.map_smul₂, b.Ω_p, smul_eq_mul, mul_one]
          exact and_iff_right hs
      by_cases hu : u ∈ Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ
      · have hD : 0 < b.D (u, yb) := b.D_pos (b.Q_subset (hQ u hu))
        have h3 : ∀ s ∈ Ioi (0 : ℝ), ENNReal.ofReal (s ^ (G.V.dV - 1)) * φ (s • (b.x₀ + b.ι u)) =
            (Ioo (0 : ℝ) (b.D (u, yb))⁻¹).indicator
              (fun s => ENNReal.ofReal (s ^ (G.V.dV - 1))) s * H u := by
          intro s hs
          have hs' : 0 < s := hs
          have hT : s • (b.x₀ + b.ι u) ∈ T ↔ s ∈ Ioo (0 : ℝ) (b.D (u, yb))⁻¹ := by
            show 0 < G.V.Ωf (s • (b.x₀ + b.ι u)) yb ∧ G.V.Ωf (s • (b.x₀ + b.ι u)) yb < 1 ↔ _
            rw [LinearMap.map_smul₂, smul_eq_mul]
            show 0 < s * b.D (u, yb) ∧ s * b.D (u, yb) < 1 ↔ 0 < s ∧ s < (b.D (u, yb))⁻¹
            rw [mul_pos_iff_of_pos_right hD, lt_inv_comm₀ hs' hD, ← one_div, lt_div_iff₀ hs',
              mul_comm (b.D (u, yb))]
          by_cases h1 : s ∈ Ioo (0 : ℝ) (b.D (u, yb))⁻¹
          · rw [hφ, indicator_of_mem (hT.2 h1), indicator_of_mem h1,
              indicator_of_mem ((hP s hs').2 hu), hU s hs']
          · rw [hφ, indicator_of_notMem (fun h => h1 (hT.1 h)), indicator_of_notMem h1, zero_mul,
              mul_zero]
        rw [setLIntegral_congr_fun measurableSet_Ioi h3, lintegral_mul_const'' _
          ((hpm.indicator measurableSet_Ioo).aemeasurable),
          lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.2 Ioo_subset_Ioi_self, lintegral_Ioo_pow (G.V.dV - 1) (inv_pos.2 hD),
          indicator_of_mem hu, ← mul_assoc, hc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        show _ = 1 / (((G.V.dV - 1 : ℕ) : ℝ) + 1) * (b.D (u, yb) ^ (G.V.dV - 1 + 1))⁻¹
        rw [inv_pow]; ring
      · rw [indicator_of_notMem hu, mul_zero]
        refine (setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_).trans lintegral_zero
        have h4 : s • (b.x₀ + b.ι u) ∉ P := fun h => hu ((hP s hs).1 h)
        have h5 : φ (s • (b.x₀ + b.ι u)) = 0 := by
          rw [hφ, indicator_apply]
          split_ifs
          · exact indicator_of_notMem h4 _
          · rfl
        simp only [h5, mul_zero]
    simp only [a₁, a₂] at e₂
    rw [lintegral_const_mul' _ _ hct, lintegral_const_mul' _ _ hct,
      lintegral_indicator measurableSet_ball] at e₂
    exact e₂.symm
  -- the constant
  refine ⟨κ₂⁻¹ * κ₁ * ENNReal.ofReal (b.Nr yb), ?_⟩
  have hWm := b.isOpen_Wt.measurableSet
  have hΦm : Measurable (G.Φ e) := G.measurable_Φ e
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  set H : (Fin (G.V.dV - 1) → ℝ) → ℝ≥0∞ := fun u => F (G.pr (b.Zm (u, yb))) with hH
  have hHm : Measurable H :=
    hF.comp (b.measurable_Z.comp (measurable_id.prodMk measurable_const))
  have hFp : Measurable fun q : G.Mt => F (G.pr q) := hF.comp G.pr_cont.measurable
  have hL : ∫⁻ x, F x ∂((G.toSectionData.flatVol e).restrict b.Wt).map G.pr =
      ∫⁻ w, P.indicator (fun X => H (U X)) (xb + ιb w) := by
    show ∫⁻ x, F x ∂((((volume : Measure (Fin (G.V.dV - 1) → ℝ)).map (G.Φ e)).restrict b.Wt).map
      G.pr) = _
    rw [lintegral_map hF G.pr_cont.measurable, ← lintegral_indicator hWm]
    show ∫⁻ q, b.Wt.indicator (fun q => F (G.pr q)) q
      ∂((volume : Measure (Fin (G.V.dV - 1) → ℝ)).map (G.Φ e)) = _
    rw [lintegral_map (hFp.indicator hWm) hΦm]
    refine lintegral_congr fun w => ?_
    have hX : G.V.Ωf (xb + ιb w) yb = 1 := by rw [LinearMap.map_add₂, hxy, hιby, add_zero]
    have hcd : b.cd (G.Φ e w) = (U (xb + ιb w), yb) := by rw [cd, hd]
    by_cases hw : G.Φ e w ∈ b.Wt
    · obtain ⟨-, h2, h3⟩ := b.mem_Wt.1 hw
      rw [hd] at h2
      rw [hcd] at h3
      have hP : xb + ιb w ∈ P := ⟨h2, h3.1⟩
      rw [indicator_of_mem hw, indicator_of_mem hP]
      show _ = F (G.pr (b.Zm (U (xb + ιb w), yb)))
      rw [b.Zm_eq h3, ← hcd, b.Zt_cd hw]
    · rw [indicator_of_notMem hw, indicator_of_notMem]
      rintro ⟨h2, h3⟩
      refine hw ?_
      set u := U (xb + ιb w) with hu
      have h2' : 0 < G.V.Ωf (xb + ιb w) b.y₀ := h2
      have h4 : G.Φ e w = b.Zt (u, yb) := by
        refine G.eq_of_dev_fst_eq (p := b.Zt (u, yb)) (by rw [hslice u h3]; exact he)
          (by rw [hslice u h3, G.comp_Φ e he]) ?_
        rw [hd, b.dev_Zt' (b.Q_subset (hQ u h3))]
        set a := G.V.Ωf (xb + ιb w) b.y₀ with ha
        have h5 : b.ι u = a⁻¹ • (xb + ιb w) - b.x₀ := by
          refine b.hιl _ ?_
          rw [map_sub, LinearMap.sub_apply, LinearMap.map_smul₂, b.hx₀, ← ha, smul_eq_mul,
            inv_mul_cancel₀ h2'.ne', sub_self]
        have h6 : b.x₀ + b.ι u = a⁻¹ • (xb + ιb w) := by rw [h5]; abel
        have h7 : b.D (u, yb) = a⁻¹ := by
          rw [D, h6, LinearMap.map_smul₂, hX, smul_eq_mul, mul_one]
        show xb + ιb w = (b.D (u, yb))⁻¹ • (b.x₀ + b.ι u)
        rw [h7, h6, inv_inv, smul_inv_smul₀ h2'.ne']
      rw [h4]; exact ⟨_, hQ u h3, rfl⟩
  rw [hL, lintegral_smul_measure, b.lintegral_L hF yb, smul_eq_mul]
  have h5 : κ₂ * ∫⁻ w, P.indicator (fun X => H (U X)) (xb + ιb w) =
      κ₁ * ∫⁻ u in Metric.ball 0 b.ρ, ENNReal.ofReal (b.w (u, yb)) * H u := by
    have h6 := key H hHm
    rw [mul_left_comm, mul_left_comm κ₁] at h6
    exact (ENNReal.mul_right_inj hc0 hct).1 h6
  have h6 : ∫⁻ u in Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ, ENNReal.ofReal (b.w (u, yb)) * H u =
      ENNReal.ofReal (b.Nr yb) * ∫⁻ u in Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ,
        (b.dens u yb : ℝ≥0∞) * F (G.pr (b.Zm (u, yb))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_ball fun u hu => ?_
    show _ * F (G.pr (b.Zm (u, yb))) = _
    rw [← b.dens_eq' (hQ u hu), mul_assoc]
  calc ∫⁻ w, P.indicator (fun X => H (U X)) (xb + ιb w)
      = κ₂⁻¹ * (κ₂ * ∫⁻ w, P.indicator (fun X => H (U X)) (xb + ιb w)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h₂0 h₂t, one_mul]
    _ = _ := by rw [h5, h6, ← mul_assoc, ← mul_assoc]

/-- **The lifted box** (tex 4997–5012): all fields of `SectionToBox.IsBoxLift` -/
theorem isBoxLift (hG : Sat7.ProperMod G) : IsBoxLift G.toSectionData b.box b.Wt where
  measurableSet := b.isOpen_Wt.measurableSet
  pr_mem q hq := b.pr_mem_amb hG isOpen_univ hq trivial
  lift_restrict ρ hρ := by
    have hWm := b.isOpen_Wt.measurableSet
    have hW : MeasurableSet (b.amb univ) := (b.isOpen_amb _).measurableSet
    refine Measure.ext fun E hE => ?_
    show ((G.lift ρ).restrict b.Wt).map G.pr E = ρ.restrict (b.amb univ) E
    have hEp : MeasurableSet (G.pr ⁻¹' E) := G.pr_cont.measurable hE
    rw [Measure.map_apply G.pr_cont.measurable hE, Measure.restrict_apply hEp,
      Measure.restrict_apply hE, G.lift_apply _ _ (hEp.inter hWm),
      ← lintegral_indicator_one (hE.inter hW)]
    refine lintegral_congr_ae ?_
    filter_upwards [hρ] with x hx
    obtain ⟨p, rfl⟩ := hx
    by_cases h : G.pr p ∈ E ∩ b.amb univ
    · obtain ⟨q, hq, -, hqp⟩ := b.exists_of_mem_amb h.2 (G.pr_mem p)
      have e : G.pr ⁻¹' {G.pr p} ∩ (G.pr ⁻¹' E ∩ b.Wt) = {q} := by
        ext r
        constructor
        · rintro ⟨h1, -, h2⟩
          exact b.inj_pr (b.Wt_subset h2) (b.Wt_subset hq) (Eq.trans h1 hqp.symm)
        · rintro rfl
          exact ⟨hqp, by rw [mem_preimage, hqp]; exact h.1, hq⟩
      show ((G.pr ⁻¹' {G.pr p} ∩ (G.pr ⁻¹' E ∩ b.Wt)).encard : ℝ≥0∞) =
        (E ∩ b.amb univ).indicator (1 : unitAreaLocus A → ℝ≥0∞) (G.pr p)
      rw [e, encard_singleton, indicator_of_mem h]; simp
    · have e : G.pr ⁻¹' {G.pr p} ∩ (G.pr ⁻¹' E ∩ b.Wt) = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro r ⟨h1, h2, h3⟩
        have h1' : G.pr r = G.pr p := h1
        exact h ⟨h1' ▸ h2, h1' ▸ b.pr_mem_amb hG isOpen_univ h3 trivial⟩
      show ((G.pr ⁻¹' {G.pr p} ∩ (G.pr ⁻¹' E ∩ b.Wt)).encard : ℝ≥0∞) =
        (E ∩ b.amb univ).indicator (1 : unitAreaLocus A → ℝ≥0∞) (G.pr p)
      rw [e, encard_empty, indicator_of_notMem h]; simp
  slice := by
    intro z hz _ z' hz' hyy
    have h1 : (G.dev z').2 = (G.dev z).2 := by
      rw [← b.yc_pr hG hz, ← b.yc_pr hG hz']; exact hyy
    set y := (G.dev z).2 with hy
    have hyI : y ∈ Metric.ball b.y₀ b.ρ := (b.mem_Wt.1 hz).2.2.2
    set S : Set G.Mt := (fun u => b.Zt (u, y)) '' Metric.ball 0 b.ρ with hSd
    have hS : IsPreconnected S := by
      refine (convex_ball _ _).isPreconnected.image _ (b.Zt_cont.comp
        (continuous_id.prodMk continuous_const).continuousOn fun u hu => b.Q_subset ⟨hu, hyI⟩)
    have hmem : ∀ q ∈ b.Wt, (G.dev q).2 = y → q ∈ S := fun q hq hqy => by
      refine ⟨(b.cd q).1, (b.mem_Wt.1 hq).2.2.1, ?_⟩
      have : ((b.cd q).1, y) = b.cd q := Prod.ext rfl hqy.symm
      show b.Zt ((b.cd q).1, y) = q
      rw [this, b.Zt_cd hq]
    refine G.comp_eq_of_isPreconnected hS (hmem z hz rfl) (hmem z' hz' h1) ?_
    rintro _ ⟨u, hu, rfl⟩
    show (G.dev (b.Zt (u, y))).2 = _
    rw [b.dev_Zt' (b.Q_subset ⟨hu, hyI⟩)]
  flat_slice e he y hy hz := b.flat_slice hG e he hy hz

end BoxChart

end Sat9Box
end RationalBilliards
