/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.SecondVariationZero

/-!
# The Hodge star along an orbit of the diagonal flow

At a marked point `p` where `K 𝒱_a ⊆ 𝒱_a` and `∗ K 𝒱_a ⊆ 𝒱_a` hold at almost every time of the orbit
`a_t p` (`Hodge/SecondVariationZero.lean`):

* `hd_inner`: the derivative of `⟨u, v⟩` along the flow is `-2 ⟨K u, v⟩`;
* `const_ort`: `⟨u, v⟩` is constant for `v ∈ 𝒱_a` and `u` in the `Ω`-orthogonal of `𝒱_a`, so the
  space `U = {v ∈ 𝒱_a : ∗v ∈ 𝒱_a}` does not depend on the time;
* `const_N`: the Hodge norm is constant on the `Ω`-orthogonal of `U` in `𝒱_a`;
* **`star_at`**: if no nonzero class of `𝒱_a` has constant Hodge norm, then `∗ 𝒱_a = 𝒱_a` at `p`.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat19St

open Dynamics Moduli Thm18 Sat11Top Sec13 Sat13 Cx TauCeti.RiemannSurface Sat19Com Sat17

/-- a quadratic estimate gives the derivative -/
lemma hd_of_sq {f : ℝ → ℝ} {t d K : ℝ}
    (h : ∀ s, |s| ≤ 1 / 2 → |f (t + s) - f t - s * d| ≤ K * s ^ 2) : HasDerivAt f d t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun s => f (t + s) - f t - s • d) =O[𝓝 0] fun s : ℝ => s ^ 2 := by
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    have := h s hs.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s), smul_eq_mul]
    exact this
  refine h1.trans_isLittleO ?_
  exact (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2))

/-- a function with derivative zero almost everywhere and locally bounded is constant -/
lemma const_of_ae {f d b : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (d t) t) (hb : Continuous b)
    (hdb : ∀ t, |d t| ≤ b t) (h0 : ∀ᵐ t, d t = 0) (T : ℝ) : f T = f 0 := by
  have hd : d = deriv f := funext fun t => (hf t).deriv.symm
  have hi : IntervalIntegrable d volume 0 T := by
    refine (hb.intervalIntegrable 0 T).mono_fun' ?_ (Eventually.of_forall fun t => ?_)
    · rw [hd]; exact (measurable_deriv f).aestronglyMeasurable
    · exact (Real.norm_eq_abs _).le.trans (hdb t)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t) hi
  rw [intervalIntegral.integral_zero_ae (h0.mono fun t ht _ => ht)] at h1
  linarith

section Pol

variable {L W : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [AddCommGroup W] [Module ℝ W]

lemma pol1 (f : W →ₗ[ℝ] L) (u v : W) :
    inner ℝ (f u) (f v) = 1 / 4 * (‖f (u + v)‖ ^ 2 - ‖f (u - v)‖ ^ 2) := by
  rw [map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]; ring

lemma pol2 (f : W →ₗ[ℝ] L) (c : L →ₗ[ℝ] L) (hc : ∀ x y, inner ℝ (c x) y = inner ℝ x (c y))
    (u v : W) : -(2 * inner ℝ (c (f u)) (f v)) =
      1 / 4 * (-(2 * inner ℝ (c (f (u + v))) (f (u + v))) -
        -(2 * inner ℝ (c (f (u - v))) (f (u - v)))) := by
  have hs : inner ℝ (c (f v)) (f u) = inner ℝ (c (f u)) (f v) := by rw [hc, real_inner_comm]
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, hs]
  ring

end Pol

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}

variable {μ : Measure (unitAreaLocus A)} (C : CovDat (mkData 𝔐) μ)

/-- `⟨c u, w⟩ = ⟨K u, w⟩` for classes -/
lemma cL_Kk (p : C.mc.Mt) (u w : Wd g m) :
    inner ℝ (cL (nu C p) (FL C p u)) (FL C p w) = inner ℝ (Kk C p u) (FL C p w) := by
  have h1 := FL_perp C p w _ (pE_mem (exF (nu_spec C p)) (cL (nu C p) (FL C p u)))
  have h2 := FL_perp C p w _ (pE_mem (exF (nu_spec C p)) (iL (nu C p) (cL (nu C p) (FL C p u))))
  have h1a := (real_inner_comm _ _).trans h1.1
  have h2a := (real_inner_comm _ _).trans h2.2
  rw [Kk, inner_add_left, inner_sub_left, h1a, iL_apply (pE _ _), h2a]
  ring

lemma FL_eqp {q q' : C.mc.Mt} (h : q = q') (w : Wd g m) : ‖FL C q w‖ = ‖FL C q' w‖ := by
  subst h; rfl

lemma inner_eqp {q q' : C.mc.Mt} (h : q = q') (u v : Wd g m) :
    inner ℝ (FL C q u) (FL C q v) = inner ℝ (FL C q' u) (FL C q' v) := by
  subst h; rfl

/-- the first variation of the Hodge norm along the diagonal flow -/
theorem hd_norm (p : C.mc.Mt) (w : Wd g m) (t : ℝ) :
    HasDerivAt (fun t => ‖FL C (SL2.aSL t • p) w‖ ^ 2)
      (-(2 * inner ℝ (cL _ (FL C (SL2.aSL t • p) w)) (FL C (SL2.aSL t • p) w))) t := by
  have h0 : ∀ s, SL2.aSL s • SL2.aSL t • p = SL2.aSL (t + s) • p := fun s => by
    rw [smul_smul, SL2.aSL_mul, add_comm s t]
  have h1 := fun (s : ℝ) (hs : |s| ≤ 1 / 2) => first1 C hs (SL2.aSL t • p) w
  simp only [fun s => FL_eqp C (h0 s) w] at h1
  generalize inner ℝ (cL _ (FL C (SL2.aSL t • p) w)) (FL C (SL2.aSL t • p) w) = d at h1 ⊢
  refine hd_of_sq (K := 68 * ‖FL C (SL2.aSL t • p) w‖ ^ 2) fun s hs => ?_
  refine (le_of_eq ?_).trans ((h1 s hs).trans (le_of_eq (by ring)))
  congr 1; ring

/-- **the first variation of the Hodge inner product** along the diagonal flow -/
theorem hd_inner (p : C.mc.Mt) (u v : Wd g m) (t : ℝ) :
    HasDerivAt (fun t => inner ℝ (FL C (SL2.aSL t • p) u) (FL C (SL2.aSL t • p) v))
      (-(2 * inner ℝ (Kk C (SL2.aSL t • p) u) (FL C (SL2.aSL t • p) v))) t := by
  have h1 := fun w => hd_norm C p w t
  have h2 := ((h1 (u + v)).sub (h1 (u - v))).const_mul (1 / 4)
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  · rw [← cL_Kk]
    exact (pol2 (FL C (SL2.aSL t • p)) (cL _) (fun x y => cj.cs x y) u v).symm
  · exact pol1 (FL C (SL2.aSL t • p)) u v

lemma Kk_le (p : C.mc.Mt) (u v : Wd g m) :
    |-(2 * inner ℝ (Kk C p u) (FL C p v))| ≤ ‖FL C p u‖ ^ 2 + ‖FL C p v‖ ^ 2 := by
  rw [abs_neg, abs_mul, abs_two, ← cL_Kk]
  have h1 := abs_real_inner_le_norm (cL (nu C p) (FL C p u)) (FL C p v)
  have h2 : ‖cL (nu C p) (FL C p u)‖ = ‖FL C p u‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (cj.norm_c _)
  rw [h2] at h1
  nlinarith [sq_nonneg (‖FL C p u‖ - ‖FL C p v‖)]

/-- constant along the flow if the derivative vanishes almost everywhere -/
theorem const_flow (p : C.mc.Mt) (u v : Wd g m)
    (h : ∀ᵐ t : ℝ, inner ℝ (Kk C (SL2.aSL t • p) u) (FL C (SL2.aSL t • p) v) = 0) (t : ℝ) :
    inner ℝ (FL C (SL2.aSL t • p) u) (FL C (SL2.aSL t • p) v) =
      inner ℝ (FL C p u) (FL C p v) := by
  have hc : ∀ w, Continuous fun t : ℝ => ‖FL C (SL2.aSL t • p) w‖ ^ 2 := fun w =>
    continuous_iff_continuousAt.2 fun t => (hd_norm C p w t).continuousAt
  have h1 := const_of_ae (hd_inner C p u v) ((hc u).add (hc v)) (fun t => Kk_le C _ u v)
    (h.mono fun t ht => by rw [ht]; simp) t
  exact h1.trans (inner_eqp C (by rw [SL2.aSL_zero, one_smul]) u v)

/-- `u` is `Ω`-orthogonal to `𝒱_a` -/
def Ort (u : Wd g m) : Prop := ∀ b, Om (hS := hS) u (Va C b) = 0

/-- the classes of `𝒱_a` with star in `𝒱_a` -/
def US (p : C.mc.Mt) (a : Fin C.mc.V₀.N → ℝ) : Prop :=
  ∀ u, Ort C u → inner ℝ (FL C p u) (FL C p (Va C a)) = 0

lemma II (p : C.mc.Mt) (x : Lp ℂ 2 (nu C p)) : Complex.I • Complex.I • x = -x := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

lemma inner_II (p : C.mc.Mt) (x y : Lp ℂ 2 (nu C p)) :
    inner ℝ (Complex.I • x) (Complex.I • y) = inner ℝ x y := (cj (ν := nu C p)).inner_JJ x y

/-- the star of a harmonic form is harmonic -/
lemma ex_I (p : C.mc.Mt) (w : Wd g m) : ∃ w', FL C p w' = Complex.I • FL C p w :=
  ⟨-st C w p, by rw [map_neg, FL_st, neg_smul, neg_neg]⟩

lemma US_of_star (p : C.mc.Mt) {a b : Fin C.mc.V₀.N → ℝ}
    (h : Complex.I • FL C p (Va C a) = FL C p (Va C b)) : US C p a := fun u hu => by
  have h1 := hu b
  rw [FL_om C p, ← h, II, inner_neg_right, neg_eq_zero] at h1
  exact h1

lemma star_of_US (p : C.mc.Mt) {a : Fin C.mc.V₀.N → ℝ} (h : US C p a) :
    ∃ b, Complex.I • FL C p (Va C a) = FL C p (Va C b) := by
  let R := LinearMap.range (FL C p ∘ₗ Va C)
  obtain ⟨w, hw⟩ := ex_I C p (Va C a)
  obtain ⟨b, hb⟩ : R.starProjection (FL C p w) ∈ R := R.starProjection_apply_mem _
  have hb' : FL C p (Va C b) = R.starProjection (FL C p w) := hb
  have hz : ∀ c, inner ℝ (FL C p (w - Va C b)) (FL C p (Va C c)) = 0 := fun c => by
    have h1 := (Submodule.mem_orthogonal R _).1
      (R.sub_starProjection_mem_orthogonal (FL C p w)) _ ⟨c, rfl⟩
    rw [map_sub, hb', real_inner_comm]; exact h1
  obtain ⟨u, hu⟩ := ex_I C p (w - Va C b)
  have hO : Ort C u := fun c => by rw [FL_om C p, hu, inner_II]; exact hz c
  have h2 := h u hO
  have h3 : FL C p (Va C a) = -(Complex.I • FL C p w) := by rw [hw, II, neg_neg]
  rw [hu, h3, inner_neg_right, inner_II, neg_eq_zero] at h2
  have h4 : ‖FL C p (w - Va C b)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [map_sub, inner_sub_right, ← map_sub]
    rw [h2, hz, sub_zero]
  refine ⟨b, ?_⟩
  rw [← hw, ← sub_eq_zero, ← map_sub]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)

/-- `⟨u, v⟩` is constant along the flow for `v ∈ 𝒱_a`, `u ⊥ 𝒱_a` -/
theorem const_ort {p : C.mc.Mt} (h : ∀ᵐ t : ℝ, Flt C (SL2.aSL t • p)) {u : Wd g m} (hu : Ort C u)
    (a : Fin C.mc.V₀.N → ℝ) (t : ℝ) :
    inner ℝ (FL C (SL2.aSL t • p) u) (FL C (SL2.aSL t • p) (Va C a)) =
      inner ℝ (FL C p u) (FL C p (Va C a)) := by
  rw [real_inner_comm, real_inner_comm (FL C p (Va C a))]
  refine const_flow C p _ _ (h.mono fun t ht => ?_) t
  obtain ⟨b, hb⟩ := (ht a).2
  have h1 := hu b
  rw [FL_om C (SL2.aSL t • p), ← hb, iL_apply, II, inner_neg_right, neg_eq_zero] at h1
  rw [real_inner_comm]; exact h1

lemma US_const {p : C.mc.Mt} (h : ∀ᵐ t : ℝ, Flt C (SL2.aSL t • p)) (t : ℝ)
    (a : Fin C.mc.V₀.N → ℝ) : US C (SL2.aSL t • p) a ↔ US C p a :=
  forall₂_congr fun u hu => by rw [const_ort C h hu a t]

/-- the Hodge norm is constant on the `Ω`-orthogonal of `U` in `𝒱_a` -/
theorem const_N {p : C.mc.Mt} (h : ∀ᵐ t : ℝ, Flt C (SL2.aSL t • p)) {a : Fin C.mc.V₀.N → ℝ}
    (ha : ∀ b, US C p b → Om (hS := hS) (Va C a) (Va C b) = 0) (t : ℝ) :
    ‖FL C (SL2.aSL t • p) (Va C a)‖ = ‖FL C p (Va C a)‖ := by
  have h1 := const_flow C p (Va C a) (Va C a) (h.mono fun t ht => ?_) t
  · rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  · obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := ht a
    rw [hb, iL_apply] at hb'
    have h2 : Complex.I • FL C (SL2.aSL t • p) (Va C b') =
        FL C (SL2.aSL t • p) (Va C (-b)) := by rw [← hb', II, map_neg, map_neg]
    have h3 := ha b' ((US_const C h t b').1 (US_of_star C _ h2))
    rw [FL_om C (SL2.aSL t • p), h2, map_neg, map_neg, inner_neg_right, neg_eq_zero] at h3
    rw [hb, real_inner_comm]; exact h3

/-- **`∗ 𝒱_a = 𝒱_a` at `p`**, when no nonzero class has constant Hodge norm along the flow -/
theorem star_at {p : C.mc.Mt} (h : ∀ᵐ t : ℝ, Flt C (SL2.aSL t • p))
    (hN : ∀ a, (∀ t : ℝ, ‖FL C (SL2.aSL t • p) (Va C a)‖ = ‖FL C p (Va C a)‖) → a = 0)
    (a : Fin C.mc.V₀.N → ℝ) : ∃ b, Complex.I • FL C p (Va C a) = FL C p (Va C b) := by
  let Us : Submodule ℝ (Fin C.mc.V₀.N → ℝ) :=
    { carrier := {a | US C p a}
      add_mem' := fun {x y} hx hy u hu => by
        rw [map_add, map_add, inner_add_right, hx u hu, hy u hu, add_zero]
      zero_mem' := fun u _ => by rw [map_zero, map_zero, inner_zero_right]
      smul_mem' := fun r x hx u hu => by
        rw [map_smul, map_smul, real_inner_smul_right, hx u hu, mul_zero] }
  refine star_of_US C p (a := a) ?_
  let R := Us.map (FL C p ∘ₗ Va C)
  obtain ⟨b, hbU, hb⟩ : R.starProjection (FL C p (Va C a)) ∈ R := R.starProjection_apply_mem _
  have hb' : FL C p (Va C b) = R.starProjection (FL C p (Va C a)) := hb
  have hz : ∀ c, US C p c → inner ℝ (FL C p (Va C (a - b))) (FL C p (Va C c)) = 0 := fun c hc => by
    have h1 := (Submodule.mem_orthogonal R _).1
      (R.sub_starProjection_mem_orthogonal (FL C p (Va C a))) _ ⟨c, hc, rfl⟩
    rw [map_sub, map_sub, hb', real_inner_comm]; exact h1
  have h2 : a - b = 0 := hN _ (const_N C h fun c hc => by
    obtain ⟨c', hc'⟩ := star_of_US C p hc
    rw [FL_om C p, hc']
    refine hz c' (US_of_star C p (b := -c) ?_)
    rw [← hc', II, map_neg, map_neg])
  rw [sub_eq_zero.1 h2]
  exact hbU

end Sat19St
end RationalBilliards
