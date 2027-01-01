/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C05_NearStructures

/-!
# Construction of a stratum, 8: integral closed forms from functions to the circle

For a `C¹` function `u : S₀ → ℂ` without zeros, the form `du / (2 π i u)` is closed, and its
integral along a path `δ` with `u (δ 0) = u (δ 1)` is an integer (`lg`, `isCl_lg`, `int_lg`).  If `u
= exp (2 π i q)` along the path, the integral is `q (δ 1) - q (δ 0)` (`fP_lg`).

`same_of_homotopy`: homotopic `C¹` paths with the same ends have the same period for every
structure.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat13

set_option linter.unusedSectionVars false

section Lg

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- (D) the form `du / (2 π i u)` -/
noncomputable def lg (u : S → ℂ) : FF S := fun x =>
  ((2 * Real.pi * Complex.I)⁻¹ * (u x)⁻¹ : ℂ) • dm u x

/-- the form is closed: a local primitive is a branch of `log u / (2 π i)` -/
theorem isCl_lg {u : S → ℂ} (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 u) (h0 : ∀ x, u x ≠ 0) :
    IsCl (lg u) := fun x => by
  let P : ℂ → ℂ := fun z => (2 * Real.pi * Complex.I)⁻¹ * Complex.log ((u x)⁻¹ * z)
  have h1 : ∀ᶠ y in 𝓝 x, (u x)⁻¹ * u y ∈ Complex.slitPlane := by
    have h2 : ContinuousAt (fun y => (u x)⁻¹ * u y) x :=
      continuousAt_const.mul hu.continuous.continuousAt
    refine h2.eventually (Complex.isOpen_slitPlane.mem_nhds ?_)
    change (u x)⁻¹ * u x ∈ _
    rw [inv_mul_cancel₀ (h0 x)]; exact Complex.one_mem_slitPlane
  have hP : ∀ y, (u x)⁻¹ * u y ∈ Complex.slitPlane →
      HasDerivAt P ((2 * Real.pi * Complex.I)⁻¹ * (u y)⁻¹) (u y) := fun y hy => by
    have h2 : HasDerivAt (fun z => (u x)⁻¹ * z) (u x)⁻¹ (u y) := by
      simpa using (hasDerivAt_id (u y)).const_mul (u x)⁻¹
    have h3 := (h2.clog hy).const_mul (2 * Real.pi * Complex.I : ℂ)⁻¹
    refine h3.congr_deriv ?_
    have := h0 x
    have := h0 y
    field_simp
  refine ⟨fun y => P (u y), ?_, ?_⟩
  · have h2 := h1.self_of_nhds
    have h3 : ContDiffAt ℝ 1 P (u x) := by
      have h4 : ContDiffAt ℂ 1 P (u x) :=
        contDiffAt_const.mul (((Complex.contDiffAt_log h2).of_le le_top).comp (u x)
          (contDiffAt_const.mul contDiffAt_id))
      exact h4.restrict_scalars ℝ
    exact h3.contMDiffAt.comp x (hu x)
  · filter_upwards [h1] with y hy
    have h2 := (HD.of_contMDiffAt (hu y)).outer
      ((hP y hy).hasFDerivAt.restrictScalars ℝ)
    convert h2 using 1
    ext v
    simp only [lg, ContinuousLinearMap.comp_apply]
    change ((2 * Real.pi * Complex.I)⁻¹ * (u y)⁻¹ : ℂ) * dm u y v = _
    simp [mul_comm]

/-- the velocity of a path measured by the form -/
lemma fv_lg {u : S → ℂ} (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 u) {δ : ℝ → S} {t : ℝ}
    (hδ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) δ t) :
    HasDerivAt (fun t => u (δ t)) (2 * Real.pi * Complex.I * u (δ t) * fv (lg u) δ t) t ∨
      u (δ t) = 0 := by
  by_cases h0 : u (δ t) = 0
  · exact Or.inr h0
  · refine Or.inl ((hasDerivAt_fv (HD.of_contMDiffAt (hu (δ t))) hδ).congr_deriv ?_)
    have h1 : fv (lg u) δ t = (2 * Real.pi * Complex.I)⁻¹ * (u (δ t))⁻¹ * fv (dm u) δ t := rfl
    rw [h1]
    have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    field_simp

/-- **the integral is an integer** along a path on whose ends `u` agrees -/
theorem int_lg {u : S → ℂ} (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 u) (h0 : ∀ x, u x ≠ 0) {δ : ℝ → S}
    (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) (h1 : u (δ 0) = u (δ 1)) : ∃ n : ℤ, fP (lg u) δ = n := by
  have hc := (isCl_lg hu h0).continuous_fv hδ
  let I : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, fv (lg u) δ s
  have hI : ∀ t, HasDerivAt I (fv (lg u) δ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  let G : ℝ → ℂ := fun t => u (δ t) * Complex.exp (-(2 * Real.pi * Complex.I * I t))
  have hG : ∀ t, HasDerivAt G 0 t := fun t => by
    have h2 := (fv_lg hu (hδ.mdifferentiable one_ne_zero t)).resolve_right (h0 _)
    have h3 := ((hI t).const_mul (2 * Real.pi * Complex.I : ℂ)).neg.cexp
    exact (h2.mul h3).congr_deriv (by ring)
  have h4 : G 1 = G 0 := is_const_of_deriv_eq_zero (fun t => (hG t).differentiableAt)
    (fun t => (hG t).deriv) 1 0
  have h5 : I 0 = 0 := intervalIntegral.integral_same
  simp only [G, h5, mul_zero, neg_zero, Complex.exp_zero, mul_one, h1] at h4
  have h6 : Complex.exp (-(2 * Real.pi * Complex.I * I 1)) = 1 :=
    mul_left_cancel₀ (h0 (δ 1)) (h4.trans (mul_one _).symm)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h6
  refine ⟨-n, ?_⟩
  change I 1 = _
  have h7 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have h8 : (2 * Real.pi * Complex.I : ℂ) * (I 1 + n) = 0 := by linear_combination -hn
  have h9 := (mul_eq_zero.1 h8).resolve_left h7
  push_cast
  linear_combination h9

/-- the integral along a path on which `u = exp (2 π i q)` -/
theorem fP_lg {u : S → ℂ} (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 u) (h0 : ∀ x, u x ≠ 0) {δ : ℝ → S}
    (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) {q : ℝ → ℂ} (hq : Differentiable ℝ q)
    (h : ∀ t, u (δ t) = Complex.exp (2 * Real.pi * Complex.I * q t)) :
    fP (lg u) δ = q 1 - q 0 := by
  have hc := (isCl_lg hu h0).continuous_fv hδ
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ?_) (hc.intervalIntegrable _ _)
  have h2 := (fv_lg hu (hδ.mdifferentiable one_ne_zero t)).resolve_right (h0 _)
  have h3 : HasDerivAt (fun t => u (δ t))
      (Complex.exp (2 * Real.pi * Complex.I * q t) * (2 * Real.pi * Complex.I * deriv q t)) t := by
    have := ((hq t).hasDerivAt.const_mul (2 * Real.pi * Complex.I : ℂ)).cexp
    exact this.congr_of_eventuallyEq (Eventually.of_forall h)
  have h4 := h2.unique h3
  rw [← h] at h4
  have h5 : (2 * Real.pi * Complex.I * u (δ t) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.two_pi_I_ne_zero (h0 _)
  have h6 : fv (lg u) δ t = deriv q t := mul_left_cancel₀ h5 (by linear_combination h4)
  rw [h6]
  exact (hq t).hasDerivAt

end Lg

section Homotopy

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- **homotopic `C¹` paths have the same period** for every structure -/
theorem same_of_homotopy {G : unitInterval × ℝ → S₀} (hG : Continuous G)
    (hs : ∀ s, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 fun t => G (s, t)) (h0 : ∀ s, G (s, 0) = G (0, 0))
    (h1 : ∀ s, G (s, 1) = G (0, 1)) :
    SameP p₀ κ (fun t => G (1, t)) fun t => G (0, t) := by
  classical
  have key : ∀ t, ∀ᶠ s in 𝓝 t, SameP p₀ κ (fun u => G (s, u)) fun u => G (t, u) := by
    intro t
    by_contra hcon
    obtain ⟨s, hsl, hsn⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
    simp only [SameP, not_forall] at hsn
    choose c hc using hsn
    have h2 := period_close (a := c) (l := atTop) (δ := fun n u => G (s n, u))
      (δ₀ := fun u => G (t, u)) (fun n => hs _) (hs _)
      (fun u => (hG.tendsto (t, u)).comp ((hsl.comp tendsto_fst).prodMk_nhds tendsto_snd))
      (fun n => by simp only [h0 (s n), h0 t]) (fun n => by simp only [h1 (s n), h1 t])
    obtain ⟨n, hn⟩ := h2.exists
    exact hc n hn
  exact chain (P := fun s t => SameP p₀ κ (fun u => G (s, u)) fun u => G (t, u))
    (fun _ _ => rfl) (fun _ _ h c => (h c).symm) (fun _ _ _ h h' c => (h c).trans (h' c)) key 1 0

end Homotopy

end Sat19
end RationalBilliards
