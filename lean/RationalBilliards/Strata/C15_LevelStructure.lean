/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C14_MovedStructures
import RationalBilliards.Strata.C08_IntegralForms

/-!
# Construction of a stratum, 15: the level structure for homeomorphisms

An affine homeomorphism need not be `C¹` at the zeros.  For the action of `SL(2, ℝ)` the condition
"trivial on `H₁(S₀, Σ; ℤ/3)`" is needed for such maps.  `LevT f`: for every `C¹` function `U` to the
circle, up to homotopy, that is `1` at the marked points, `U ∘ f = U V³` with `V` continuous and `1`
at the marked points.

* `LevT.comp`, `LevT.symm`; `LevT.lev`, `lev_levT`: for `C¹` isomorphisms this is `Lev`;
* **`levT_of_homotopy`**: maps homotopic to the identity, relative to the marked points, satisfy it.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat13

set_option linter.unusedSectionVars false

/-- along a path the function is the exponential of the integral of its form -/
lemma lift_lg {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {u : S → ℂ}
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 u) (h0 : ∀ x, u x ≠ 0) {δ : ℝ → S}
    (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) (t : ℝ) :
    u (δ t) = u (δ 0) *
      Complex.exp (2 * Real.pi * Complex.I * ∫ s in (0 : ℝ)..t, fv (lg u) δ s) := by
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
  have h4 : G t = G 0 := is_const_of_deriv_eq_zero (fun t => (hG t).differentiableAt)
    (fun t => (hG t).deriv) t 0
  have h5 : I 0 = 0 := intervalIntegral.integral_same
  simp only [G, h5, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h4
  rw [← h4, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a b : TranslationStructure S₀ p₀ κ}

/-- (D) the functions to the circle, up to homotopy -/
structure Cir (p₀ : Fin m → S₀) (U : S₀ → ℂ) : Prop where
  c1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 U
  ne : ∀ x, U x ≠ 0
  one : ∀ i, U (p₀ i) = 1
  mem : lg U ∈ VF p₀

lemma Cir.intg {U : S₀ → ℂ} (h : Cir p₀ U) : Intg p₀ (lg U) := by
  refine ⟨h.mem, fun δ hδ => int_lg h.c1 h.ne hδ.1 ?_⟩
  obtain ⟨-, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hδ
  rw [← hi, ← hj, h.one, h.one]

/-- **every integral class is the class of a function to the circle** -/
theorem exists_cir (hm : 0 < m) (a : TranslationStructure S₀ p₀ κ) {ξ : FF S₀} (hξ : Intg p₀ ξ) :
    ∃ U, Cir p₀ U ∧ lg U = ξ := by
  let p : S₀ := p₀ ⟨0, hm⟩
  choose γ hγ using fun x => exists_path a p x
  let h : S₀ → ℂ := fun x => fP ξ (γ x)
  let U : S₀ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * h x)
  have hloc : ∀ x, ∀ f : S₀ → ℂ, (∀ᶠ y in 𝓝 x, HD f (ξ y) y) → ∀ᶠ y in 𝓝 x,
      U y = Complex.exp (2 * Real.pi * Complex.I * (f y + (h x - f x))) := fun x f hf => by
    filter_upwards [exists_short x hf] with y ⟨δ, hδ, hδf⟩
    obtain ⟨ζ, hζ, hP⟩ := exists_concat_fP (hγ x) hδ
    have hr : IsC1Path y p (γ y ∘ fun t => 1 - t) := by
      refine ⟨(hγ y).smooth.comp (by fun_prop : ContDiff ℝ 1 fun t : ℝ => 1 - t).contMDiff, ?_, ?_⟩
      · simp [(hγ y).right]
      · simp [(hγ y).left]
    obtain ⟨ζ', hζ', hP'⟩ := exists_concat_fP hζ hr
    obtain ⟨n, hn⟩ := hξ.2 ζ' ⟨hζ'.smooth, ⟨⟨0, hm⟩, hζ'.left.symm⟩, ⟨⟨0, hm⟩, hζ'.right.symm⟩⟩
    rw [hP' ξ hξ.1.1, hP ξ hξ.1.1, fP_rev hξ.1.1 (hγ y).smooth,
      fP_of_prim hξ.1.1 hδ.smooth fun t _ => hδf t, hδ.left, hδ.right] at hn
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩
    change 2 * Real.pi * Complex.I * h y = _
    push_cast
    have h1 : h y = f y + (h x - f x) - n := by
      change fP ξ (γ y) = f y + (fP ξ (γ x) - f x) - n
      linear_combination -hn
    rw [h1]; ring
  have hE : ContDiff ℝ 1 fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * z) :=
    ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp (contDiff_const.mul contDiff_id)
  have hc1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 U := fun x => by
    obtain ⟨f, hf, hfd⟩ := hξ.1.1 x
    exact (hE.contMDiff.contMDiffAt.comp x (hf.add contMDiffAt_const)).congr_of_eventuallyEq
      (hloc x f hfd)
  have hlg : lg U = ξ := funext fun x => by
    obtain ⟨f, hf, hfd⟩ := hξ.1.1 x
    have h1 := hfd.self_of_nhds.add (HD.const (h x - f x) x)
    rw [add_zero] at h1
    have h2 : HasFDerivAt (fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * z))
        ((2 * Real.pi * Complex.I * U x) • ContinuousLinearMap.id ℝ ℂ) (f x + (h x - f x)) := by
      have h3 : HasDerivAt (fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * z))
          (2 * Real.pi * Complex.I * U x) (f x + (h x - f x)) := by
        have h4 := ((hasDerivAt_id (f x + (h x - f x))).const_mul (2 * Real.pi * Complex.I)).cexp
        refine h4.congr_deriv ?_
        simp only [id, mul_one, U, add_sub_cancel]
        ring
      refine (h3.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
      ext v; simp [mul_comm]
    have h3 : dm U x = ((2 * Real.pi * Complex.I * U x) • ContinuousLinearMap.id ℝ ℂ).comp (ξ x) :=
      ((HD.outer (f := fun y => f y + (h x - f x)) h2 h1).congr (hloc x f hfd)).dm_eq
    ext v
    change (2 * Real.pi * Complex.I)⁻¹ * (U x)⁻¹ * dm U x v = ξ x v
    rw [h3]
    change (2 * Real.pi * Complex.I)⁻¹ * (U x)⁻¹ * (2 * Real.pi * Complex.I * U x * ξ x v) = _
    have h4 : U x ≠ 0 := Complex.exp_ne_zero _
    have h5 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    field_simp
  refine ⟨U, ⟨hc1, fun x => Complex.exp_ne_zero _, fun i => ?_, hlg ▸ hξ.1⟩, hlg⟩
  obtain ⟨n, hn⟩ := hξ.2 (γ (p₀ i))
    ⟨(hγ _).smooth, ⟨⟨0, hm⟩, (hγ _).left.symm⟩, ⟨i, (hγ _).right.symm⟩⟩
  exact Complex.exp_eq_one_iff.2 ⟨n, by change _ * fP ξ (γ (p₀ i)) = _; rw [hn]; ring⟩

/-- (D) **the level condition for homeomorphisms** -/
def LevT (p₀ : Fin m → S₀) (f : S₀ → S₀) : Prop :=
  ∀ U, Cir p₀ U → ∃ V : S₀ → ℂ, Continuous V ∧ (∀ x, V x ≠ 0) ∧ (∀ i, V (p₀ i) = 1) ∧
    ∀ x, U (f x) = U x * V x ^ 3

lemma LevT.id : LevT p₀ fun x => x :=
  fun U _ => ⟨fun _ => 1, continuous_const, fun _ => one_ne_zero, fun _ => rfl, fun x => by simp⟩

lemma LevT.comp {f g : S₀ → S₀} (hf : LevT p₀ f) (hg : LevT p₀ g) (hgc : Continuous g)
    (hgp : ∀ i, g (p₀ i) = p₀ i) : LevT p₀ fun x => f (g x) := fun U hU => by
  obtain ⟨V, v1, v2, v3, v4⟩ := hf U hU
  obtain ⟨W, w1, w2, w3, w4⟩ := hg U hU
  refine ⟨fun x => W x * V (g x), w1.mul (v1.comp hgc), fun x => mul_ne_zero (w2 x) (v2 _),
    fun i => ?_, fun x => ?_⟩
  · change W (p₀ i) * V (g (p₀ i)) = 1
    rw [hgp, w3, v3, one_mul]
  · rw [v4, w4]; ring

lemma LevT.symm {f : S₀ ≃ₜ S₀} (hf : LevT p₀ f) (hp : ∀ i, f (p₀ i) = p₀ i) :
    LevT p₀ f.symm := fun U hU => by
  obtain ⟨V, v1, v2, v3, v4⟩ := hf U hU
  refine ⟨fun x => (V (f.symm x))⁻¹, (v1.comp f.symm.continuous).inv₀ fun x => v2 _,
    fun x => inv_ne_zero (v2 _), fun i => ?_, fun x => ?_⟩
  · change (V (f.symm (p₀ i)))⁻¹ = 1
    rw [show f.symm (p₀ i) = p₀ i by rw [Homeomorph.symm_apply_eq, hp], v3, inv_one]
  · have h1 := v4 (f.symm x)
    rw [f.apply_symm_apply] at h1
    have h2 := v2 (f.symm x)
    rw [h1]; field_simp

/-- a continuous function on the line whose cube is `1` is constant -/
lemma const_of_cube {W : ℝ → ℂ} (hW : Continuous W) (h : ∀ t, W t ^ 3 = 1) (s t : ℝ) :
    W s = W t := by
  by_contra hne
  have h1 : (range W).Infinite := (isPreconnected_range hW).infinite_of_nontrivial
    ⟨_, mem_range_self s, _, mem_range_self t, hne⟩
  refine h1 (((Polynomial.nthRoots 3 (1 : ℂ)).toFinset.finite_toSet).subset ?_)
  rintro _ ⟨t, rfl⟩
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_nthRoots (by norm_num)).2 (h t)

/-- for `C¹` maps the condition gives the one of `Strata/C07_Space.lean` -/
theorem LevT.lev (hm : 0 < m) (a : TranslationStructure S₀ p₀ κ) {f : S₀ → S₀} (h : LevT p₀ f)
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f) (hp : ∀ i, f (p₀ i) = p₀ i) : Lev p₀ f := by
  intro ξ hξ δ hδ
  obtain ⟨U, hU, rfl⟩ := exists_cir hm a hξ
  obtain ⟨V, v1, v2, v3, v4⟩ := h U hU
  have hfδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 fun t => f (δ t) := hf.comp hδ.1
  have e0 : U (δ 0) = 1 := by obtain ⟨-, ⟨i, hi⟩, -⟩ := hδ; rw [← hi, hU.one]
  have e0' : U (f (δ 0)) = 1 := by obtain ⟨-, ⟨i, hi⟩, -⟩ := hδ; rw [← hi, hp, hU.one]
  have k0 : V (δ 0) = 1 := by obtain ⟨-, ⟨i, hi⟩, -⟩ := hδ; rw [← hi, v3]
  have k1 : V (δ 1) = 1 := by obtain ⟨-, -, ⟨i, hi⟩⟩ := hδ; rw [← hi, v3]
  let F : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, fv (lg U) δ s
  let G : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, fv (lg U) (fun t => f (δ t)) s
  have hFc : Continuous F := intervalIntegral.continuous_primitive
    (fun a b => (hξ.1.1.continuous_fv hδ.1).intervalIntegrable a b) 0
  have hGc : Continuous G := intervalIntegral.continuous_primitive
    (fun a b => (hξ.1.1.continuous_fv hfδ).intervalIntegrable a b) 0
  let W : ℝ → ℂ := fun t => V (δ t) * Complex.exp (-(2 * Real.pi * Complex.I * ((G t - F t) / 3)))
  have hW : Continuous W := (v1.comp hδ.1.continuous).mul
    (Complex.continuous_exp.comp (continuous_const.mul ((hGc.sub hFc).div_const 3)).neg)
  have hW3 : ∀ t, W t ^ 3 = 1 := fun t => by
    have h1 := lift_lg hU.c1 hU.ne hδ.1 t
    have h2 := lift_lg hU.c1 hU.ne hfδ t
    rw [e0, one_mul] at h1
    rw [show U (f (δ 0)) = 1 from e0', one_mul] at h2
    have h3 := v4 (δ t)
    rw [h2, h1] at h3
    change (V (δ t) * Complex.exp _) ^ 3 = 1
    rw [mul_pow, ← Complex.exp_natCast_mul]
    have h4 : V (δ t) ^ 3 = Complex.exp (2 * Real.pi * Complex.I * G t) *
        Complex.exp (-(2 * Real.pi * Complex.I * F t)) := by
      change Complex.exp (2 * Real.pi * Complex.I * G t) =
        Complex.exp (2 * Real.pi * Complex.I * F t) * V (δ t) ^ 3 at h3
      rw [h3, mul_right_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    rw [h4, ← Complex.exp_add, ← Complex.exp_add]
    refine Complex.exp_eq_one_iff.2 ⟨0, ?_⟩
    push_cast; ring
  have h1 := const_of_cube hW hW3 1 0
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  simp only [W, k0, k1, one_mul, hF0, hG0, sub_self, zero_div, mul_zero, neg_zero,
    Complex.exp_zero] at h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  refine ⟨-n, ?_⟩
  change G 1 = F 1 + _
  have h5 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have h6 : (2 * Real.pi * Complex.I : ℂ) * ((G 1 - F 1) / 3 + n) = 0 := by
    linear_combination -hn
  have h7 := (mul_eq_zero.1 h6).resolve_left h5
  push_cast
  linear_combination 3 * h7

/-- isomorphisms with the condition of `Strata/C07_Space.lean` satisfy the one here -/
theorem lev_levT (hm : 0 < m) {f : S₀ ≃ₜ S₀} (hf : IsAffineHomeo a b 1 f) (h : Lev p₀ f) :
    LevT p₀ f := by
  intro U hU
  have hfc := (aff_c1 hf).1
  set ξ := lg U with hξd
  have hξ := hU.intg
  let ζ : FF S₀ := (3 : ℂ)⁻¹ • (pul f ξ + (-1 : ℂ) • ξ)
  have hζP : ∀ δ : ℝ → S₀, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ →
      fP ζ δ = 3⁻¹ * (fP ξ (fun t => f (δ t)) - fP ξ δ) := fun δ hδ => by
    rw [fP_smul, fP_add (hξ.1.1.pul hfc) (hξ.1.1.smul _) hδ, fP_smul, fP_pul hfc hδ]; ring
  have hζ : Intg p₀ ζ := by
    refine ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ (pul_mem hf hξ.1)
      (Submodule.smul_mem _ _ hξ.1)), fun δ hδ => ?_⟩
    obtain ⟨n, hn⟩ := h ξ hξ δ hδ
    exact ⟨n, by rw [hζP δ hδ.1, hn]; ring⟩
  obtain ⟨V, hV, hVζ⟩ := exists_cir hm a hζ
  refine ⟨V, hV.c1.continuous, hV.ne, hV.one, fun x => ?_⟩
  obtain ⟨γ, hγ⟩ := exists_path a (p₀ ⟨0, hm⟩) x
  have h1 := lift_lg hU.c1 hU.ne hγ.smooth 1
  have h2 := lift_lg hU.c1 hU.ne (hfc.comp hγ.smooth) 1
  have h3 := lift_lg hV.c1 hV.ne hγ.smooth 1
  have h4 := hζP γ hγ.smooth
  simp only [Function.comp_apply, hγ.left, hγ.right, hf.map_marked, hU.one, hV.one, one_mul]
    at h1 h2 h3
  rw [hVζ] at h3
  change U x = Complex.exp (2 * Real.pi * Complex.I * fP ξ γ) at h1
  change U (f x) = Complex.exp (2 * Real.pi * Complex.I * fP ξ fun t => f (γ t)) at h2
  change V x = Complex.exp (2 * Real.pi * Complex.I * fP ζ γ) at h3
  rw [h1, h2, h3, h4, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  push_cast; ring

/-- **maps homotopic to the identity relative to the marked points** satisfy the condition -/
theorem levT_of_homotopy {G : unitInterval × S₀ → S₀} (hG : Continuous G)
    (h0 : ∀ x, G (0, x) = x) (hp : ∀ s i, G (s, p₀ i) = p₀ i) : LevT p₀ fun x => G (1, x) := by
  intro U hU
  have key := chain (P := fun s t => ∃ V : S₀ → ℂ, Continuous V ∧ (∀ x, V x ≠ 0) ∧
      (∀ i, V (p₀ i) = 1) ∧ ∀ x, U (G (s, x)) = U (G (t, x)) * V x ^ 3)
    (fun t => ⟨fun _ => 1, continuous_const, fun _ => one_ne_zero, fun _ => rfl,
      fun x => by simp⟩)
    (fun s t ⟨V, v1, v2, v3, v4⟩ => ⟨fun x => (V x)⁻¹, v1.inv₀ v2, fun x => inv_ne_zero (v2 x),
      fun i => by simp only [v3, inv_one], fun x => by
        have := v2 x
        rw [v4 x]; field_simp⟩)
    (fun s t u ⟨V, v1, v2, v3, v4⟩ ⟨W, w1, w2, w3, w4⟩ => ⟨fun x => V x * W x, v1.mul w1,
      fun x => mul_ne_zero (v2 x) (w2 x), fun i => by simp only [v3, w3, one_mul], fun x => by
        rw [v4 x, w4 x]; ring⟩)
    (fun t => by
      have h1 : ∀ᶠ s in 𝓝 t, ∀ x ∈ (univ : Set S₀),
          U (G (s, x)) / U (G (t, x)) ∈ Complex.slitPlane := by
        refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
        have h2 : Continuous fun q : unitInterval × S₀ => U (G (q.1, q.2)) / U (G (t, q.2)) :=
          (hU.c1.continuous.comp hG).div (hU.c1.continuous.comp
            (hG.comp (continuous_const.prodMk continuous_snd))) fun q => hU.ne _
        refine h2.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds ?_)
        simp only
        rw [div_self (hU.ne _)]; exact Complex.one_mem_slitPlane
      filter_upwards [h1] with s hs
      refine ⟨fun x => Complex.exp (Complex.log (U (G (s, x)) / U (G (t, x))) / 3), ?_,
        fun x => Complex.exp_ne_zero _, fun i => ?_, fun x => ?_⟩
      · have h2 : Continuous fun x : S₀ => U (G (s, x)) / U (G (t, x)) :=
          (hU.c1.continuous.comp (hG.comp (continuous_const.prodMk continuous_id))).div
            (hU.c1.continuous.comp (hG.comp (continuous_const.prodMk continuous_id)))
              fun x => hU.ne _
        exact Complex.continuous_exp.comp ((h2.clog fun x => hs x (mem_univ x)).div_const 3)
      · simp only [hp, hU.one, div_one, Complex.log_one, zero_div, Complex.exp_zero]
      · have h3 : U (G (s, x)) / U (G (t, x)) ≠ 0 := div_ne_zero (hU.ne _) (hU.ne _)
        rw [← Complex.exp_natCast_mul]
        have h4 : ((3 : ℕ) : ℂ) * (Complex.log (U (G (s, x)) / U (G (t, x))) / 3) =
            Complex.log (U (G (s, x)) / U (G (t, x))) := by push_cast; ring
        rw [h4, Complex.exp_log h3, mul_div_cancel₀ _ (hU.ne _)])
    1 0
  obtain ⟨V, v1, v2, v3, v4⟩ := key
  exact ⟨V, v1, v2, v3, fun x => by rw [v4 x, h0]⟩

end Sat19
end RationalBilliards
