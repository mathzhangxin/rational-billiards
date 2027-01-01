/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.QuotientProper

/-!
# Section 13: a function with prescribed winding numbers

"Such a cover exists: for the punctured surface send … the puncture loops to `1, -1` in pairs, with
one triple `1, 1, 1` if `|Σ|` is odd" (tex 5097–5100).  A homomorphism to `ℤ/3` of this kind is
given by a continuous function `f` on the surface that vanishes exactly at the obstacles and has
winding number prime to three at each of them; the cover is `z³ = f`.  Here `f` is constructed.

* `Dv c h e`: near every point `x` the function `h` is `c_x ^ (e x)` times a continuous function
  without zeros, `c_x` a complex coordinate centred at `x`;
* `exists_pair`: on a connected surface, for two points `a`, `b` there is such an `h` with
  exponents `1` at `a`, `-1` at `b` and `0` elsewhere: in one disk it is `(z - a) / (z - b)`,
  modified near the boundary by a cut-off of its logarithm, and one goes from `a` to `b` in steps;
* **`exists_fun`**: the function `f`.
-/

open Set Filter Topology Metric
open scoped Manifold

namespace RationalBilliards
namespace Sec13

section Abstract

variable {S : Type} [TopologicalSpace S] [T2Space S]

/-- (D) coordinates centred at the points, with nonvanishing quotients -/
structure Coords (c : S → OpenPartialHomeomorph S ℂ) : Prop where
  mem : ∀ x, x ∈ (c x).source
  zero : ∀ x, c x x = 0
  trans : ∀ a b, b ∈ (c a).source → ∃ k : S → ℂ, (∀ᶠ y in 𝓝 b, ContinuousAt k y) ∧ k b ≠ 0 ∧
    ∀ᶠ y in 𝓝 b, c a y - c a b = c b y * k y

variable {c : S → OpenPartialHomeomorph S ℂ}

/-- (D) `h` has the exponent `e x` at every point `x` -/
def Dv (c : S → OpenPartialHomeomorph S ℂ) (h : S → ℂ) (e : S → ℤ) : Prop :=
  ∀ x, ∃ v : S → ℂ, (∀ᶠ y in 𝓝 x, ContinuousAt v y) ∧ v x ≠ 0 ∧
    ∀ᶠ y in 𝓝[≠] x, h y = c x y ^ e x * v y

lemma Coords.ne_zero (hc : Coords c) (x : S) : ∀ᶠ y in 𝓝[≠] x, c x y ≠ 0 := by
  filter_upwards [nhdsWithin_le_nhds ((c x).open_source.mem_nhds (hc.mem x)),
    self_mem_nhdsWithin] with y hy hne h
  exact hne ((c x).injOn hy (hc.mem x) (h.trans (hc.zero x).symm))

lemma Dv.one : Dv c (fun _ => 1) 0 := fun x =>
  ⟨fun _ => 1, Eventually.of_forall fun _ => continuousAt_const, one_ne_zero,
    Eventually.of_forall fun y => by simp⟩

lemma Dv.mul (hc : Coords c) {h h' : S → ℂ} {e e' : S → ℤ} (H : Dv c h e) (H' : Dv c h' e') :
    Dv c (fun y => h y * h' y) (e + e') := fun x => by
  obtain ⟨v, v1, v2, v3⟩ := H x
  obtain ⟨w, w1, w2, w3⟩ := H' x
  refine ⟨fun y => v y * w y, by filter_upwards [v1, w1] with y a b using a.mul b,
    mul_ne_zero v2 w2, ?_⟩
  filter_upwards [v3, w3, hc.ne_zero x] with y a b d
  rw [a, b, Pi.add_apply, zpow_add₀ d]; ring

lemma Dv.inv {h : S → ℂ} {e : S → ℤ} (H : Dv c h e) : Dv c (fun y => (h y)⁻¹) (-e) := fun x => by
  obtain ⟨v, v1, v2, v3⟩ := H x
  have h1 : ∀ᶠ y in 𝓝 x, v y ≠ 0 := v1.self_of_nhds.eventually_ne v2
  refine ⟨fun y => (v y)⁻¹, by filter_upwards [v1, h1] with y a b using a.inv₀ b,
    inv_ne_zero v2, ?_⟩
  filter_upwards [v3] with y a
  rw [a, Pi.neg_apply, zpow_neg, mul_inv]

lemma Dv.pow (hc : Coords c) {h : S → ℂ} {e : S → ℤ} (H : Dv c h e) (n : ℕ) :
    Dv c (fun y => h y ^ n) (n • e) := by
  induction n with
  | zero => simpa using Dv.one
  | succ n ih => simpa only [pow_succ, succ_nsmul] using ih.mul hc H

open Classical in
/-- the exponents `1` at `a` and `-1` at `b` -/
noncomputable def pr2 (a b : S) : S → ℤ := fun x =>
  (if x = a then 1 else 0) - (if x = b then 1 else 0)

/-- a continuous function without zeros near `x` -/
lemma dv_reg {h v : S → ℂ} {x : S} {e : S → ℤ} (he : e x = 0) (hv : ∀ᶠ y in 𝓝 x, ContinuousAt v y)
    (h0 : v x ≠ 0) (hh : ∀ᶠ y in 𝓝 x, h y = v y) :
    ∃ v : S → ℂ, (∀ᶠ y in 𝓝 x, ContinuousAt v y) ∧ v x ≠ 0 ∧
      ∀ᶠ y in 𝓝[≠] x, h y = c x y ^ e x * v y :=
  ⟨v, hv, h0, nhdsWithin_le_nhds (hh.mono fun y hy => by rw [he, zpow_zero, one_mul, hy])⟩

/-- **two near points** -/
theorem near_pair (hc : Coords c) (a : S) : ∀ᶠ b in 𝓝 a, ∃ h, Dv c h (pr2 a b) := by
  classical
  have ha := hc.mem a
  have h0t : (0 : ℂ) ∈ (c a).target := by rw [← hc.zero a]; exact (c a).map_source ha
  obtain ⟨ρ, hρ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((c a).open_target.mem_nhds h0t)
  have hnear : ∀ᶠ b in 𝓝 a, b ∈ (c a).source ∧ ‖c a b‖ < ρ / 4 := by
    refine ((c a).open_source.eventually_mem ha).and (((c a).continuousAt
        ha).norm.eventually_lt_const ?_)
    change ‖c a a‖ < _
    rw [hc.zero a, norm_zero]; positivity
  filter_upwards [hnear] with b ⟨hbs, hbρ⟩
  by_cases hab : b = a
  · subst hab
    refine ⟨fun _ => 1, ?_⟩
    have : pr2 b b = 0 := by funext x; simp [pr2]
    rw [this]; exact Dv.one
  set β := c a b with hβ
  have hβ0 : β ≠ 0 := fun h => hab ((c a).injOn hbs ha (h.trans (hc.zero a).symm))
  let χ : ℝ → ℝ := fun t => max 0 (min 1 (3 - 4 * t / ρ))
  have hχc : Continuous χ := by simp only [χ]; fun_prop
  have hχ1 : ∀ t, t ≤ ρ / 2 → χ t = 1 := fun t ht => by
    have h1 : 4 * t / ρ ≤ 2 := by rw [div_le_iff₀ hρ]; linarith
    simp only [χ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hχ0 : ∀ t, 3 * ρ / 4 ≤ t → χ t = 0 := fun t ht => by
    have h1 : 3 ≤ 4 * t / ρ := by rw [le_div_iff₀ hρ]; linarith
    simp only [χ]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  let r : S → ℂ := fun y => c a y / (c a y - β)
  let E : S → ℂ := fun y => Complex.exp ((χ ‖c a y‖ : ℂ) * Complex.log (r y))
  let h : S → ℂ := fun y => if y ∈ (c a).source ∧ ‖c a y‖ < ρ then
    (if ‖c a y‖ < ρ / 2 then r y else E y) else 1
  have hslit : ∀ y, 2 * ‖β‖ < ‖c a y‖ → r y ∈ Complex.slitPlane := fun y hy => by
    have hz : c a y ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (by positivity) hy)
    have h1 : ‖β / c a y‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 hz)]
      linarith [norm_nonneg β]
    have h2 : (1 - β / c a y) ∈ Complex.slitPlane := by
      refine Or.inl ?_
      have := (Complex.abs_re_le_norm (β / c a y)).trans_lt h1
      rw [Complex.sub_re, Complex.one_re]
      linarith [(abs_lt.1 this).2]
    have h3 : r y = (1 - β / c a y)⁻¹ := by
      simp only [r]
      have h4 : c a y - β ≠ 0 := fun h => by
        have : β / c a y = 1 := by rw [← sub_eq_zero.1 h]; exact div_self hz
        rw [this, norm_one] at h1; exact lt_irrefl _ h1
      have h5 : 1 - β / c a y ≠ 0 := Complex.slitPlane_ne_zero h2
      field_simp
    rw [h3, Complex.mem_slitPlane_iff]
    have h6 := Complex.normSq_pos.2 (Complex.slitPlane_ne_zero h2)
    rcases h2 with h2 | h2
    · exact Or.inl (by rw [Complex.inv_re]; exact div_pos h2 h6)
    · exact Or.inr (by rw [Complex.inv_im]; exact div_ne_zero (neg_ne_zero.2 h2) h6.ne')
  -- the three regions
  have hA : ∀ y, y ∈ (c a).source → ‖c a y‖ < ρ / 2 → h y = r y := fun y h1 h2 => by
    simp only [h, h1, h2, show ‖c a y‖ < ρ by linarith, and_self, ↓reduceIte]
  have hB : ∀ y, y ∈ (c a).source → ‖c a y‖ < ρ → 2 * ‖β‖ < ‖c a y‖ → h y = E y :=
    fun y h1 h2 h3 => by
      by_cases h4 : ‖c a y‖ < ρ / 2
      · rw [hA y h1 h4]
        simp only [E]
        rw [hχ1 _ h4.le, Complex.ofReal_one, one_mul,
          Complex.exp_log (Complex.slitPlane_ne_zero (hslit y h3))]
      · simp only [h, h1, h2, h4, and_self, ↓reduceIte]
  let F : Set S := (c a).symm '' closedBall 0 (3 * ρ / 4)
  have hFt : closedBall (0 : ℂ) (3 * ρ / 4) ⊆ (c a).target :=
    (closedBall_subset_closedBall (by linarith)).trans hb
  have hF : IsClosed F :=
    ((isCompact_closedBall _ _).image_of_continuousOn ((c a).continuousOn_symm.mono hFt)).isClosed
  have hC : ∀ y ∉ F, h y = 1 := fun y hy => by
    by_cases h1 : y ∈ (c a).source ∧ ‖c a y‖ < ρ
    · have h2 : 3 * ρ / 4 < ‖c a y‖ := by
        by_contra h3
        exact hy ⟨c a y, mem_closedBall_zero_iff.2 (not_lt.1 h3), (c a).left_inv h1.1⟩
      have h3 : ¬ ‖c a y‖ < ρ / 2 := by linarith
      simp only [h, h1, h3, and_self, ↓reduceIte, E]
      rw [hχ0 _ h2.le]; simp
    · simp only [h, h1, ↓reduceIte]
  have hzc : ∀ y ∈ (c a).source, ContinuousAt (c a) y := fun y hy => (c a).continuousAt hy
  refine ⟨h, fun x => ?_⟩
  by_cases hxA : x ∈ (c a).source ∧ ‖c a x‖ < ρ / 2
  · -- the inner disk
    have hAev : ∀ᶠ y in 𝓝 x, y ∈ (c a).source ∧ h y = r y := by
      filter_upwards [(c a).open_source.mem_nhds hxA.1,
        (hzc x hxA.1).norm.eventually_lt_const hxA.2] with y h1 h2 using ⟨h1, hA y h1 h2⟩
    by_cases hxa : x = a
    · subst hxa
      have he : pr2 x b x = 1 := by simp [pr2, Ne.symm hab]
      have h1 : c x x - β ≠ 0 := by rw [hc.zero, zero_sub]; exact neg_ne_zero.2 hβ0
      refine ⟨fun y => (c x y - β)⁻¹, ?_, inv_ne_zero h1, ?_⟩
      · filter_upwards [(c x).open_source.mem_nhds hxA.1,
          ((hzc x hxA.1).sub continuousAt_const).eventually_ne h1] with y h2 h3
          using ((hzc y h2).sub continuousAt_const).inv₀ h3
      · filter_upwards [nhdsWithin_le_nhds hAev] with y hy
        rw [he, zpow_one, hy.2]; exact div_eq_mul_inv _ _
    by_cases hxb : x = b
    · subst hxb
      have he : pr2 a x x = -1 := by simp [pr2, hxa]
      obtain ⟨k, k1, k2, k3⟩ := hc.trans a x hbs
      have hk : ∀ᶠ y in 𝓝 x, k y ≠ 0 := k1.self_of_nhds.eventually_ne k2
      refine ⟨fun y => c a y * (k y)⁻¹, ?_, mul_ne_zero hβ0 (inv_ne_zero k2), ?_⟩
      · filter_upwards [(c a).open_source.mem_nhds hxA.1, k1, hk] with y h2 h3 h4
          using (hzc y h2).mul (h3.inv₀ h4)
      · filter_upwards [nhdsWithin_le_nhds hAev, nhdsWithin_le_nhds k3] with y hy h3
        rw [he, zpow_neg_one, hy.2]
        change c a y / (c a y - c a x) = _
        rw [h3, div_eq_mul_inv, mul_inv]; ring
    · have he : pr2 a b x = 0 := by simp [pr2, hxa, hxb]
      have h1 : c a x - β ≠ 0 := fun h => hxb ((c a).injOn hxA.1 hbs (sub_eq_zero.1 h))
      have h2 : c a x ≠ 0 := fun h => hxa ((c a).injOn hxA.1 ha (h.trans (hc.zero a).symm))
      refine dv_reg (v := r) he ?_ (div_ne_zero h2 h1) (hAev.mono fun _ h => h.2)
      filter_upwards [(c a).open_source.mem_nhds hxA.1,
        ((hzc x hxA.1).sub continuousAt_const).eventually_ne h1] with y h3 h4
        using (hzc y h3).div ((hzc y h3).sub continuousAt_const) h4
  have hxa : x ≠ a := by
    rintro rfl; exact hxA ⟨ha, by rw [hc.zero, norm_zero]; positivity⟩
  have hxb : x ≠ b := by
    rintro rfl; exact hxA ⟨hbs, by linarith⟩
  have he : pr2 a b x = 0 := by simp [pr2, hxa, hxb]
  by_cases hxB : x ∈ (c a).source ∧ ‖c a x‖ < ρ
  · have h1 : 2 * ‖β‖ < ‖c a x‖ := by
      have : ¬ ‖c a x‖ < ρ / 2 := fun h => hxA ⟨hxB.1, h⟩
      linarith
    have hev : ∀ᶠ y in 𝓝 x, y ∈ (c a).source ∧ ‖c a y‖ < ρ ∧ 2 * ‖β‖ < ‖c a y‖ :=
      ((c a).open_source.eventually_mem hxB.1).and
        (((hzc x hxB.1).norm.eventually_lt_const hxB.2).and
          ((hzc x hxB.1).norm.eventually_const_lt h1))
    refine dv_reg (v := E) he ?_ (Complex.exp_ne_zero _)
      (hev.mono fun y hy => hB y hy.1 hy.2.1 hy.2.2)
    filter_upwards [hev] with y hy
    have h2 := hslit y hy.2.2
    have h3 : c a y - β ≠ 0 := fun h => by
      have h4 : r y = 0 := by simp only [r]; rw [h, div_zero]
      exact Complex.slitPlane_ne_zero h2 h4
    have h4 : ContinuousAt r y := (hzc y hy.1).div ((hzc y hy.1).sub continuousAt_const) h3
    exact ((Complex.continuous_ofReal.continuousAt.comp
      (hχc.continuousAt.comp (hzc y hy.1).norm)).mul (h4.clog h2)).cexp
  · refine dv_reg (v := fun _ => 1) he (Eventually.of_forall fun _ => continuousAt_const)
      one_ne_zero ?_
    have hxF : x ∉ F := by
      rintro ⟨z, hz, rfl⟩
      refine hxB ⟨(c a).map_target (hFt hz), ?_⟩
      rw [(c a).right_inv (hFt hz)]
      have := mem_closedBall_zero_iff.1 hz
      linarith
    filter_upwards [hF.isOpen_compl.mem_nhds hxF] with y hy using hC y hy

/-- **any two points of a connected surface** -/
theorem exists_pair [ConnectedSpace S] (hc : Coords c) (a b : S) : ∃ h, Dv c h (pr2 a b) := by
  have htr : ∀ {x y z : S}, (∃ h, Dv c h (pr2 x y)) → (∃ h, Dv c h (pr2 y z)) →
      ∃ h, Dv c h (pr2 x z) := by
    rintro x y z ⟨h, H⟩ ⟨h', H'⟩
    refine ⟨_, (?_ : pr2 x y + pr2 y z = pr2 x z) ▸ H.mul hc H'⟩
    funext w; simp [pr2]
  have hsy : ∀ {x y : S}, (∃ h, Dv c h (pr2 x y)) → ∃ h, Dv c h (pr2 y x) := by
    rintro x y ⟨h, H⟩
    refine ⟨_, (?_ : - pr2 x y = pr2 y x) ▸ H.inv⟩
    funext w; simp [pr2]
  let U : Set S := {y | ∃ h, Dv c h (pr2 a y)}
  have hU : IsClopen U := by
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro y hy
      filter_upwards [near_pair hc y] with z hz hza
      exact hy (htr hza (hsy hz))
    · rw [isOpen_iff_mem_nhds]
      intro y hy
      filter_upwards [near_pair hc y] with z hz using htr hy hz
  have h1 : U = univ := hU.eq_univ ⟨a, (near_pair hc a).self_of_nhds⟩
  exact (h1 ▸ mem_univ b : b ∈ U)

end Abstract

/-! ## The function -/

/-- a local cube root -/
lemma exists_cbrt {S : Type} [TopologicalSpace S] {f : S → ℂ} {x : S}
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) {z : ℂ} (hz : z ^ 3 = f x) (h0 : f x ≠ 0) :
    ∃ r : S → ℂ, r x = z ∧ ∀ᶠ y in 𝓝 x, ContinuousAt r y ∧ r y ^ 3 = f y ∧ r y ≠ 0 := by
  have hz0 : z ≠ 0 := fun h => h0 (by rw [← hz, h]; norm_num)
  have hc := hf.self_of_nhds
  have h1 : ∀ᶠ y in 𝓝 x, f y / f x ∈ Complex.slitPlane :=
    (hc.div_const (f x)).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by
      rw [div_self h0]; exact Complex.one_mem_slitPlane))
  refine ⟨fun y => z * Complex.exp (Complex.log (f y / f x) / 3), by
    simp only [div_self h0, Complex.log_one, zero_div, Complex.exp_zero, mul_one], ?_⟩
  filter_upwards [hf, h1] with y h2 h3
  refine ⟨continuousAt_const.mul (((h2.div_const _).clog h3).div_const _).cexp, ?_,
    mul_ne_zero hz0 (Complex.exp_ne_zero _)⟩
  rw [mul_pow, ← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (Complex.log (f y / f x) / 3) =
    Complex.log (f y / f x) by push_cast; ring, Complex.exp_log (Complex.slitPlane_ne_zero h3), hz]
  field_simp

/-- **a continuous function that vanishes exactly at the points `p i`, with exponent `1` or `2`
modulo cubes there** -/
theorem exists_fun {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [TopologicalSpace.MetrizableSpace S] {c : S → OpenPartialHomeomorph S ℂ} (hc : Coords c) {m : ℕ}
    {p : Fin m → S} (hinj : Function.Injective p) (hm : 2 ≤ m) :
    ∃ f : S → ℂ, Continuous f ∧ (∀ s, f s = 0 ↔ s ∈ range p) ∧
      ∀ i, ∃ e : ℕ, (e = 1 ∨ e = 2) ∧ ∃ u : S → ℂ, ∀ᶠ y in 𝓝[≠] (p i),
        ContinuousAt u y ∧ u y ≠ 0 ∧ f y = c (p i) y ^ e * u y ^ 3 := by
  classical
  let _ : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  -- the exponents
  obtain ⟨n, hn0, hns⟩ := exists_monodromy hm
  let i₀ : Fin m := ⟨0, by omega⟩
  choose H hH using fun i => exists_pair hc (p i) (p i₀)
  have hprod : ∀ s : Finset (Fin m), Dv c (fun y => ∏ i ∈ s, H i y ^ (n i).val)
      (∑ i ∈ s, (n i).val • pr2 (p i) (p i₀)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (Dv.one : Dv c (fun _ => 1) 0)
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi, Finset.prod_insert hi]
      exact ((hH i).pow hc _).mul hc ih
  set h : S → ℂ := fun y => ∏ i, H i y ^ (n i).val with hh
  set e : S → ℤ := ∑ i, (n i).val • pr2 (p i) (p i₀) with he
  have hD : Dv c h e := hprod Finset.univ
  have hev : ∀ x, e x = ∑ i, ((n i).val : ℤ) * pr2 (p i) (p i₀) x := fun x => by
    rw [he, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => by simp
  have he0 : ∀ x, x ∉ range p → e x = 0 := fun x hx => by
    rw [hev]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : x ≠ p i := fun h => hx ⟨i, h.symm⟩
    have h2 : x ≠ p i₀ := fun h => hx ⟨i₀, h.symm⟩
    simp [pr2, h1, h2]
  have he3 : ∀ i, ((e (p i) : ℤ) : ZMod 3) ≠ 0 := fun j => by
    have h1 : ((e (p j) : ℤ) : ZMod 3) = n j := by
      rw [hev]
      push_cast
      have h2 : ∀ i, ((n i).val : ZMod 3) * ((pr2 (p i) (p i₀) (p j) : ℤ) : ZMod 3) =
          (if j = i then n i else 0) - n i * (if j = i₀ then 1 else 0) := fun i => by
        rw [ZMod.natCast_val, ZMod.cast_id]
        simp only [pr2, hinj.eq_iff]
        push_cast
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_sub_distrib, ← Finset.sum_mul, hns]
      simp
    rw [h1]; exact hn0 j
  -- the regularized function
  let g : S → ℂ := fun x => limUnder (𝓝[≠] x) h
  have hne : ∀ x : S, (𝓝[≠] x).NeBot := fun x => by
    have h1 := hc.mem x
    refine (mem_closure_iff_nhdsWithin_neBot (s := {x}ᶜ)).1 (mem_closure_iff_nhds.2 fun O hO => ?_)
    have h2 := (c x).map_source h1
    have h3 : (c x).symm ⁻¹' O ∈ 𝓝 (c x x) := by
      have := (c x).continuousAt_symm h2
      rw [ContinuousAt, (c x).left_inv h1] at this
      exact this hO
    have h5 : ∀ᶠ z in 𝓝[≠] (c x x), z ∈ (c x).symm ⁻¹' O ∩ (c x).target :=
      mem_nhdsWithin_of_mem_nhds (inter_mem h3 ((c x).open_target.mem_nhds h2))
    obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := (h5.and self_mem_nhdsWithin).exists
    refine ⟨(c x).symm z, hz1, fun h4 => hz3 ?_⟩
    exact ((c x).right_inv hz2).symm.trans (congrArg (c x) h4)
  have hg : ∀ x, ∃ v : S → ℂ, (∀ᶠ y in 𝓝 x, ContinuousAt v y) ∧ v x ≠ 0 ∧
      (∀ᶠ y in 𝓝[≠] x, g y = c x y ^ e x * v y) ∧ (e x = 0 → g x = v x) := by
    intro x
    obtain ⟨v, v1, v2, v3⟩ := hD x
    have hlim : ∀ y k, ContinuousAt k y → (∀ᶠ y' in 𝓝[≠] y, h y' = k y') → g y = k y := by
      intro y k hk hhk
      have := hne y
      exact ((hk.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hhk.mono fun _ h => h.symm)).limUnder_eq
    refine ⟨v, v1, v2, ?_, fun h0 => hlim x v v1.self_of_nhds (v3.mono fun y hy => by
      rw [hy, h0, zpow_zero, one_mul])⟩
    filter_upwards [eventually_eventually_nhdsWithin.2 v3, nhdsWithin_le_nhds v1, hc.ne_zero x,
      nhdsWithin_le_nhds ((c x).open_source.mem_nhds (hc.mem x)), self_mem_nhdsWithin]
      with y a1 a2 a3 a4 a5
    refine hlim y (fun y => c x y ^ e x * v y)
      ((((c x).continuousAt a4).zpow₀ _ (Or.inl a3)).mul a2) ?_
    have h2 : ∀ᶠ y' in 𝓝 y, h y' = c x y' ^ e x * v y' := by
      rwa [isOpen_compl_singleton.nhdsWithin_eq a5] at a1
    exact nhdsWithin_le_nhds h2
  have hgreg : ∀ x, x ∉ range p → ContinuousAt g x ∧ g x ≠ 0 := fun x hx => by
    obtain ⟨v, v1, v2, v3, v4⟩ := hg x
    have h1 := v4 (he0 x hx)
    refine ⟨?_, by rw [h1]; exact v2⟩
    refine v1.self_of_nhds.congr ?_
    rw [Filter.EventuallyEq, ← nhdsNE_sup_pure, Filter.eventually_sup]
    exact ⟨v3.mono fun y hy => by rw [hy, he0 x hx, zpow_zero, one_mul], h1.symm⟩
  -- the distance to the obstacles
  let d : S → ℝ := fun x => infDist x (range p)
  have hdc : Continuous d := continuous_infDist_pt _
  have hrne : (range p).Nonempty := ⟨_, mem_range_self i₀⟩
  have hd0 : ∀ x, d x = 0 ↔ x ∈ range p := fun x =>
    ((finite_range p).isClosed.mem_iff_infDist_zero hrne).symm
  have hdp : ∀ x, x ∉ range p → 0 < d x := fun x hx =>
    lt_of_le_of_ne infDist_nonneg fun h => hx ((hd0 x).1 h.symm)
  let f : S → ℂ := fun x => g x * ((d x / ‖g x‖ : ℝ) : ℂ)
  have hfn : ∀ x, ‖f x‖ ≤ d x := fun x => by
    simp only [f]
    rw [norm_mul, Complex.norm_real, norm_div, norm_norm,
      Real.norm_of_nonneg (infDist_nonneg : 0 ≤ d x)]
    rcases eq_or_ne ‖g x‖ 0 with h0 | h0
    · rw [h0, zero_mul]; exact infDist_nonneg
    · rw [mul_div_cancel₀ _ h0]
  have hfz : ∀ x, x ∈ range p → f x = 0 := fun x hx => by
    have := hfn x
    rw [(hd0 x).2 hx] at this
    exact norm_le_zero_iff.1 this
  have hfreg : ∀ x, x ∉ range p → f x ≠ 0 := fun x hx =>
    mul_ne_zero (hgreg x hx).2 (Complex.ofReal_ne_zero.2
      (div_pos (hdp x hx) (norm_pos_iff.2 (hgreg x hx).2)).ne')
  refine ⟨f, continuous_iff_continuousAt.2 fun x => ?_, fun x => ⟨fun h => by
    by_contra hx; exact hfreg x hx h, hfz x⟩, fun i => ?_⟩
  · by_cases hx : x ∈ range p
    · rw [ContinuousAt, hfz x hx]
      refine squeeze_zero_norm hfn ?_
      have := hdc.tendsto x
      rwa [(hd0 x).2 hx] at this
    · obtain ⟨h1, h2⟩ := hgreg x hx
      exact h1.mul (Complex.continuous_ofReal.continuousAt.comp
        (hdc.continuousAt.div h1.norm (norm_ne_zero_iff.2 h2)))
  · obtain ⟨v, v1, v2, v3, -⟩ := hg (p i)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (v (p i)) (n := 3) (by norm_num)
    obtain ⟨r, -, hr⟩ := exists_cbrt v1 hz v2
    -- the exponent modulo three
    set E := e (p i) with hE
    have hmod := Int.emod_add_mul_ediv E 3
    have hE0 : E % 3 ≠ 0 := fun h0 => he3 i
      ((ZMod.intCast_zmod_eq_zero_iff_dvd E 3).2 (Int.dvd_of_emod_eq_zero h0))
    have hr1 := Int.emod_nonneg E (show (3 : ℤ) ≠ 0 by norm_num)
    have hr2 := Int.emod_lt_of_pos E (show (0 : ℤ) < 3 by norm_num)
    have hs3 : ∀ᶠ y in 𝓝[≠] (p i), y ∉ range p := by
      have h1 : (range p \ {p i})ᶜ ∈ 𝓝 (p i) :=
        ((finite_range p).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y a b hy using a ⟨hy, b⟩
    refine ⟨(E % 3).toNat, by omega, fun y => c (p i) y ^ (E / 3) * r y *
      (((d y / ‖g y‖) ^ (1 / 3 : ℝ) : ℝ) : ℂ), ?_⟩
    filter_upwards [v3, nhdsWithin_le_nhds hr, hc.ne_zero (p i),
      nhdsWithin_le_nhds ((c (p i)).open_source.mem_nhds (hc.mem _)), hs3]
      with y a1 ⟨a2, a3, a3'⟩ a4 a5 a6
    have hq : 0 < d y / ‖g y‖ := div_pos (hdp y a6) (norm_pos_iff.2 (hgreg y a6).2)
    refine ⟨((((c (p i)).continuousAt a5).zpow₀ _ (Or.inl a4)).mul a2).mul
      (Complex.continuous_ofReal.continuousAt.comp ((hdc.continuousAt.div (hgreg y a6).1.norm
        (norm_ne_zero_iff.2 (hgreg y a6).2)).rpow_const (Or.inl hq.ne'))),
      mul_ne_zero (mul_ne_zero (zpow_ne_zero _ a4) a3')
        (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hq _).ne'), ?_⟩
    have h1 : (((d y / ‖g y‖) ^ (1 / 3 : ℝ) : ℝ) : ℂ) ^ 3 = ((d y / ‖g y‖ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num
    have h2 : c (p i) y ^ E = c (p i) y ^ (E % 3).toNat * (c (p i) y ^ (E / 3)) ^ 3 := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ a4]
      congr 1
      push_cast
      rw [Int.toNat_of_nonneg hr1]; omega
    calc g y * ((d y / ‖g y‖ : ℝ) : ℂ)
        = c (p i) y ^ E * v y * ((d y / ‖g y‖ : ℝ) : ℂ) := by rw [← a1]
      _ = _ := by rw [h2, mul_pow, mul_pow, h1, a3]; ring

end Sec13
end RationalBilliards
