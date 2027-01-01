/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.NearbyPoints

/-!
# Construction of a stratum, 1: closed forms with zero relative periods are exact

Period coordinates (tex 753–772) say that the integrals of `ω` along paths between marked points
determine the surface near a given one.  First step, for a surface with a translation structure:

* `fP_comp`, `exists_concat_fP`, `fP_rev`: the integral of a closed form along reparametrized,
  concatenated and reversed `C¹` paths;
* **`exists_exact'`**, **`exists_exact`**: a closed form that has zero integral along every relative
  path is `dh`, with `h` of class `C¹` and zero at the marked points, and zero near them if the form
  is.

Nothing here uses the class of strata.  No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com

set_option linter.unusedSectionVars false

section Paths

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- the velocity of a reparametrized path -/
lemma fv_comp {η : FF S} {γ : ℝ → S} {σ : ℝ → ℝ} {t s' : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ (σ t)) (hσ : HasDerivAt σ s' t) :
    fv η (γ ∘ σ) t = s' • fv η γ (σ t) := by
  let D : ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ (σ t)
  have h1 := (HasMFDerivAt.comp t hγ.hasMFDerivAt hσ.hasFDerivAt.hasMFDerivAt).mfderiv
  have h2 : (show ℝ →L[ℝ] ℂ from mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (γ ∘ σ) t) 1 = D s' := by
    refine (congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h1).trans ?_
    change D ((ContinuousLinearMap.toSpanSingleton ℝ s') 1) = D s'
    simp
  have h3 : D s' = s' • D 1 := by rw [← map_smul]; simp
  unfold fv
  rw [h2, h3]
  exact (η (γ (σ t))).map_smul s' (D 1)

lemma fv_congr {η : FF S} {γ γ' : ℝ → S} {t : ℝ} (h : γ =ᶠ[𝓝 t] γ') : fv η γ t = fv η γ' t := by
  have h1 := h.self_of_nhds
  have h2 := h.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℂ))
  change η (γ t) ((show ℝ →L[ℝ] ℂ from mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t) 1) =
    η (γ' t) ((show ℝ →L[ℝ] ℂ from mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ' t) 1)
  rw [h1]
  exact congrArg (fun L : ℝ →L[ℝ] ℂ => η (γ' t) (L 1)) h2

/-- the integral along a reparametrized path -/
lemma fP_comp {η : FF S} (hη : IsCl η) {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) (a b : ℝ) :
    ∫ t in a..b, fv η (γ ∘ σ) t = ∫ t in σ a..σ b, fv η γ t := by
  have hd : ∀ t, HasDerivAt σ (deriv σ t) t := fun t =>
    (hσ.differentiable one_ne_zero t).hasDerivAt
  have h1 := intervalIntegral.integral_deriv_smul_comp (a := a) (b := b)
    (f := σ) (f' := deriv σ) (g := fv η γ) (fun t _ => hd t)
    (hσ.continuous_deriv le_rfl).continuousOn (hη.continuous_fv hγ)
  rw [← h1]
  exact intervalIntegral.integral_congr fun t _ =>
    fv_comp (hγ.mdifferentiable one_ne_zero _) (hd t)

/-- the integral along the reversed path -/
lemma fP_rev {η : FF S} (hη : IsCl η) {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) :
    fP η (γ ∘ fun t => 1 - t) = -fP η γ := by
  have h1 := fP_comp hη hγ (σ := fun t => 1 - t) (by fun_prop) 0 1
  rw [fP, h1, sub_zero, sub_self, intervalIntegral.integral_symm]; rfl

/-- **smooth concatenation**, with the integrals of all closed forms -/
theorem exists_concat_fP {y y' y'' : S} {γ₁ γ₂ : ℝ → S} (h₁ : IsC1Path y y' γ₁)
    (h₂ : IsC1Path y' y'' γ₂) : ∃ γ, IsC1Path y y'' γ ∧
      ∀ η : FF S, IsCl η → fP η γ = fP η γ₁ + fP η γ₂ := by
  classical
  let σ₁ : ℝ → ℝ := fun t => Real.smoothTransition (4 * t)
  let σ₂ : ℝ → ℝ := fun t => Real.smoothTransition (4 * t - 2)
  have hc₁ : ContDiff ℝ 1 σ₁ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hc₂ : ContDiff ℝ 1 σ₂ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have a1 : ∀ t : ℝ, 1 / 4 ≤ t → σ₁ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have a2 : ∀ t : ℝ, t ≤ 1 / 2 → σ₂ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have b1 : σ₁ 0 = 0 := by simp [σ₁]
  have b2 : σ₂ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  let γ : ℝ → S := fun t => if t ≤ 3 / 8 then γ₁ (σ₁ t) else γ₂ (σ₂ t)
  have e1 : ∀ t < 1 / 2, γ =ᶠ[𝓝 t] γ₁ ∘ σ₁ := fun t ht => by
    filter_upwards [Iio_mem_nhds ht] with s hs
    have hs' : s < 1 / 2 := hs
    by_cases h : s ≤ 3 / 8
    · simp only [γ, h, ↓reduceIte, Function.comp_apply]
    · simp only [γ, h, ↓reduceIte, Function.comp_apply]
      rw [a2 s hs'.le, a1 s (by linarith), h₁.right, h₂.left]
  have e2 : ∀ t > 1 / 4, γ =ᶠ[𝓝 t] γ₂ ∘ σ₂ := fun t ht => by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs' : 1 / 4 < s := hs
    by_cases h : s ≤ 3 / 8
    · simp only [γ, h, ↓reduceIte, Function.comp_apply]
      rw [a1 s hs'.le, a2 s (by linarith), h₁.right, h₂.left]
    · simp only [γ, h, ↓reduceIte, Function.comp_apply]
  have hs₁ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ₁ ∘ σ₁) := h₁.smooth.comp hc₁.contMDiff
  have hs₂ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ₂ ∘ σ₂) := h₂.smooth.comp hc₂.contMDiff
  have hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ := fun t => by
    by_cases ht : t < 1 / 2
    · exact (hs₁ t).congr_of_eventuallyEq (e1 t ht)
    · exact (hs₂ t).congr_of_eventuallyEq (e2 t (by linarith [not_lt.1 ht]))
  refine ⟨γ, ⟨hγ, ?_, ?_⟩, fun η hη => ?_⟩
  · have : (0 : ℝ) ≤ 3 / 8 := by norm_num
    simp only [γ, this, ↓reduceIte, b1, h₁.left]
  · have : ¬ (1 : ℝ) ≤ 3 / 8 := by norm_num
    simp only [γ, this, ↓reduceIte, b2, h₂.right]
  · have hi : ∀ a b, IntervalIntegrable (fv η γ) volume a b := fun a b =>
      (hη.continuous_fv hγ).intervalIntegrable a b
    have c1 : ∫ t in (0 : ℝ)..3 / 8, fv η γ t = fP η γ₁ := by
      have h3 := fP_comp hη h₁.smooth hc₁ 0 (3 / 8)
      rw [b1, a1 (3 / 8) (by norm_num)] at h3
      rw [fP, ← h3]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by norm_num)] at ht
      exact fv_congr (e1 t (by linarith [ht.2]))
    have c2 : ∫ t in (3 / 8 : ℝ)..1, fv η γ t = fP η γ₂ := by
      have h3 := fP_comp hη h₂.smooth hc₂ (3 / 8) 1
      rw [b2, a2 (3 / 8) (by norm_num)] at h3
      rw [fP, ← h3]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by norm_num)] at ht
      exact fv_congr (e2 t (by linarith [ht.1]))
    rw [← c1, ← c2]
    exact (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)).symm

/-- the integral along a path on which there is a primitive -/
lemma fP_of_prim {η : FF S} (hη : IsCl η) {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    {f : S → ℂ} (hf : ∀ t ∈ Icc (0 : ℝ) 1, HD f (η (γ t)) (γ t)) :
    fP η γ = f (γ 1) - f (γ 0) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (γ t)) (fun t ht => ?_)
    ((hη.continuous_fv hγ).intervalIntegrable _ _)
  rw [uIcc_of_le zero_le_one] at ht
  exact hasDerivAt_fv (hf t ht) (hγ.mdifferentiable one_ne_zero t)

end Paths

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- near a point there are short paths to all near points, in a given neighbourhood -/
lemma exists_short (x : S₀) {O : Set S₀} (hO : O ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∃ γ, IsC1Path x y γ ∧ ∀ t, γ t ∈ O := by
  set c := chartAt ℂ x with hcd
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ _
  have hx : x ∈ c.source := mem_chart_source ℂ _
  have hsy : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := (c.continuousAt_symm (c.map_source hx)).tendsto
    rwa [c.left_inv hx] at this
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((c.open_target.eventually_mem (c.map_source hx)).and (hsy.eventually hO))
  filter_upwards [(c.isOpen_inter_preimage isOpen_ball).mem_nhds
    ⟨hx, mem_ball_self (x := c x) hr⟩] with y hy
  let q : ℝ → ℂ := fun t => c x + ((Real.smoothTransition t : ℝ) : ℂ) * (c y - c x)
  have hq : ContDiff ℝ 1 q := by
    have h1 : ContDiff ℝ 1 fun t : ℝ => ((Real.smoothTransition t : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff
    exact contDiff_const.add (h1.mul contDiff_const)
  have hqb : ∀ t, q t ∈ ball (c x) r := fun t => by
    have h1 := Real.smoothTransition.nonneg t
    have h2 := Real.smoothTransition.le_one t
    have h3 : ‖c y - c x‖ < r := by rw [← dist_eq_norm]; exact hy.2
    rw [mem_ball, dist_eq_norm, show q t - c x = ((Real.smoothTransition t : ℝ) : ℂ) * (c y - c x)
      from add_sub_cancel_left _ _, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1]
    exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans_lt h3
  refine ⟨fun t => c.symm (q t), ⟨fun t => ?_, ?_, ?_⟩, fun t => (hb _ (hqb t)).2⟩
  · exact (contMDiffAt_cs hc (hb _ (hqb t)).1).comp t hq.contMDiff.contMDiffAt
  · simp [q, c.left_inv hx]
  · simp [q, c.left_inv hy.1]

lemma exists_path (a : TranslationStructure S₀ p₀ κ) (y y' : S₀) : ∃ γ, IsC1Path y y' γ := by
  obtain ⟨γ, hγ, -⟩ := exists_path_of_lt a (lt_top_iff_ne_top.2 (flatDist_ne_top a y y'))
  exact ⟨γ, hγ⟩

/-- **a closed form with zero relative periods is exact**, with a primitive that vanishes at the
marked points -/
theorem exists_exact' (hm : 0 < m) (a : TranslationStructure S₀ p₀ κ) {ξ : FF S₀} (hξ : IsCl ξ)
    (h0 : ∀ δ, Adm p₀ δ → fP ξ δ = 0) : ∃ h : S₀ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h ∧ dm h = ξ ∧
      ∀ i, h (p₀ i) = 0 := by
  let p : S₀ := p₀ ⟨0, hm⟩
  choose γ hγ using fun x => exists_path a p x
  let h : S₀ → ℂ := fun x => fP ξ (γ x)
  -- the integral does not depend on the path
  have huni : ∀ x δ, IsC1Path p x δ → fP ξ δ = h x := fun x δ hδ => by
    have hr : IsC1Path x p (γ x ∘ fun t => 1 - t) := by
      refine ⟨(hγ x).smooth.comp (by fun_prop : ContDiff ℝ 1 fun t : ℝ => 1 - t).contMDiff, ?_, ?_⟩
      · simp [(hγ x).right]
      · simp [(hγ x).left]
    obtain ⟨ζ, hζ, hP⟩ := exists_concat_fP hδ hr
    have h1 := h0 ζ ⟨hζ.smooth, ⟨⟨0, hm⟩, hζ.left.symm⟩, ⟨⟨0, hm⟩, hζ.right.symm⟩⟩
    rw [hP ξ hξ, fP_rev hξ (hγ x).smooth] at h1
    exact add_neg_eq_zero.1 h1
  -- `h` is a primitive
  have hloc : ∀ x, ∀ f : S₀ → ℂ, (∀ᶠ y in 𝓝 x, HD f (ξ y) y) →
      ∀ᶠ y in 𝓝 x, h y = f y + (h x - f x) := fun x f hf => by
    filter_upwards [exists_short x hf] with y ⟨δ, hδ, hδf⟩
    obtain ⟨ζ, hζ, hP⟩ := exists_concat_fP (hγ x) hδ
    rw [← huni y ζ hζ, hP ξ hξ, fP_of_prim hξ hδ.smooth fun t _ => hδf t, hδ.left, hδ.right]
    ring
  have hC : ∀ x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h x ∧ HD h (ξ x) x := fun x => by
    obtain ⟨f, hf, hfd⟩ := hξ x
    have h1 := hloc x f hfd
    refine ⟨(hf.add contMDiffAt_const).congr_of_eventuallyEq h1, ?_⟩
    have h2 := hfd.self_of_nhds.add (HD.const (h x - f x) x)
    rw [add_zero] at h2
    exact h2.congr h1
  refine ⟨h, fun x => (hC x).1, funext fun x => (hC x).2.dm_eq, fun i => ?_⟩
  rw [← huni _ _ (hγ (p₀ i))]
  exact h0 _ ⟨(hγ _).smooth, ⟨⟨0, hm⟩, (hγ _).left.symm⟩, ⟨i, (hγ _).right.symm⟩⟩

/-- the same for a form that vanishes near the marked points: the primitive vanishes near them -/
theorem exists_exact (hm : 0 < m) (a : TranslationStructure S₀ p₀ κ) {ξ : FF S₀} (hξ : ξ ∈ VF p₀)
    (h0 : ∀ δ, Adm p₀ δ → fP ξ δ = 0) : ∃ h : S₀ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h ∧ dm h = ξ ∧
      ∀ i, ∀ᶠ y in 𝓝 (p₀ i), h y = 0 := by
  obtain ⟨h, h1, h2, h3⟩ := exists_exact' hm a hξ.1 h0
  refine ⟨h, h1, h2, fun i => ?_⟩
  have h4 := const_of_hd (f := h) (g := fun _ => 0) (x := p₀ i) (η := ξ)
    (Eventually.of_forall fun y => h2 ▸ HD.of_contMDiffAt (h1 y)) (by
      filter_upwards [hξ.2 i] with y hy
      rw [hy]; exact HD.const 0 y)
  filter_upwards [h4] with y hy
  simpa [h3] using hy

end Surface

end Sat19
end RationalBilliards
