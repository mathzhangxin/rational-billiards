/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.NearbyForms

/-!
# Persistence of strips

Paper, Proposition 14.1, step "Continuity" (tex 5376–5383): "For a regular simple closed
geodesic, a compact inner annulus with some extra width on both sides persists under small changes
of periods.  … The gluing at the ends is by the new core period.  Straight segments from nearby
points to their translates by this period still lie in the continued strip with its extra margin."

`Conv.persist_strip`: if `a n → a₀` and `E` is a strip of closed geodesics of `a₀` with period `v`
over `|im z| < h`, then for `h' < h`, `ε > 0` and large `n` there is a strip `F` of `a n` over
`|im z| < h'` with period within `ε` of `v`, and `F = E ∘ ψ` with `ψ` within `ε` of the identity.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open Sat11Top Sat12Com Sat13 Sec13 TauCeti.RiemannSurface

set_option linter.unusedSectionVars false

section Flat

variable {S : Type*} [TopologicalSpace S] {Z : Set S} {𝓛 : FlatLoc S Z}

lemma Str.per_int {v : ℂ} {E : ℂ → S} {a b : ℝ} (h : Str 𝓛 v E a b) (n : ℤ) :
    ∀ z : ℂ, a < z.im → z.im < b → E (z + n) = E z := by
  induction n using Int.induction_on with
  | zero => intro z _ _; simp
  | succ n ih =>
    intro z h1 h2
    have e : z + ((n + 1 : ℤ) : ℂ) = z + (n : ℤ) + 1 := by push_cast; ring
    rw [e, h.per _ (by simpa using h1) (by simpa using h2)]
    exact ih z h1 h2
  | pred n ih =>
    intro z h1 h2
    have e : z + ((-n : ℤ) : ℂ) = z + ((-n - 1 : ℤ) : ℂ) + 1 := by push_cast; ring
    have := ih z h1 h2
    rw [e, h.per _ (by simpa using h1) (by simpa using h2)] at this
    exact this

/-- translation of a strip -/
lemma Str.translate {v : ℂ} {E : ℂ → S} {a b : ℝ} (h : Str 𝓛 v E a b) (c : ℂ) :
    Str 𝓛 v (fun z => E (z + c)) (a - c.im) (b - c.im) := by
  refine ⟨fun z h1 h2 => Sol.shift (h.sol (z + c) ?_ ?_), fun z h1 h2 => ?_⟩
  · rw [Complex.add_im]; linarith
  · rw [Complex.add_im]; linarith
  · show E (z + 1 + c) = E (z + c)
    rw [show z + 1 + c = z + c + 1 by ring]
    exact h.per _ (by rw [Complex.add_im]; linarith) (by rw [Complex.add_im]; linarith)

/-- the reversed strip -/
lemma Str.reverse {v : ℂ} {E : ℂ → S} {a b : ℝ} (h : Str 𝓛 v E a b) :
    Str 𝓛 (-v) (fun z => E (-z)) (-b) (-a) := by
  refine ⟨fun z h1 h2 => ?_, fun z h1 h2 => ?_⟩
  · have h3 := Sol.comp (g := fun z : ℂ => -z) (t' := z)
      (h.sol (-z) (by rw [Complex.neg_im]; linarith) (by rw [Complex.neg_im]; linarith))
      (by fun_prop)
    exact h3.congr_coord 0 (Eventually.of_forall fun s => by
      simp only [Function.comp_apply]; ring)
  · show E (-(z + 1)) = E (-z)
    have := h.per (-z - 1) (by simp; linarith) (by simp; linarith)
    rw [sub_add_cancel] at this
    rw [this]; congr 1; ring

end Flat

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {a : ℕ → TranslationStructure S₀ p₀ κ} {a₀ : TranslationStructure S₀ p₀ κ}
  {𝓛 : ℕ → FlatLoc S₀ (range p₀)} {𝓛₀ : FlatLoc S₀ (range p₀)}

/-- an ellipse that contains a neighbourhood of `[-1, 2] × [-h', h']` and lies in the strip -/
lemma exists_ell {h' h ρ₀ : ℝ} (h0 : 0 < h') (hh : h' < h) (hρ₀ : 0 < ρ₀) :
    ∃ W d ρ : ℝ, 0 < W ∧ 0 < d ∧ d < h ∧ 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∀ w : ℂ, -1 ≤ w.re → w.re ≤ 2 →
      |w.im| ≤ h' → closedBall w ρ ⊆ Ell W d := by
  set d := (h' + h) / 2 with hd
  have hd0 : 0 < d := by linarith
  set h₁ := (h' + d) / 2 with hh₁
  have h10 : 0 < h₁ := by linarith
  have h1d : h₁ < d := by linarith
  set θ := 1 - (h₁ / d) ^ 2 with hθ
  have hr : h₁ / d < 1 := (div_lt_one hd0).2 h1d
  have hr0 : 0 < h₁ / d := div_pos h10 hd0
  have hθ0 : 0 < θ := by rw [hθ]; nlinarith
  have hθ1 : θ ≤ 1 := by rw [hθ]; nlinarith
  refine ⟨4 / θ, d, min ρ₀ (min (1 / 2) (h₁ - h')), by positivity, hd0, by linarith,
    lt_min hρ₀ (lt_min (by norm_num) (by linarith)), min_le_left _ _, fun w h1 h2 h3 z hz => ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hz
  have hz1 := (Complex.abs_re_le_norm (z - w)).trans hz
  have hz2 := (Complex.abs_im_le_norm (z - w)).trans hz
  have hz1' := hz1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hz2' := hz2.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [Complex.sub_re, abs_le] at hz1'
  rw [Complex.sub_im, abs_le] at hz2'
  rw [abs_le] at h3
  have hre : |z.re| ≤ 5 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have him : |z.im| ≤ h₁ := abs_le.2 ⟨by linarith, by linarith⟩
  rw [mem_ell]
  have e1 : ((4 / θ)⁻¹ * z.re) ^ 2 ≤ (5 / 8 * θ) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> rw [inv_div] <;> rw [abs_le] at hre
    · nlinarith
    · nlinarith
  have e2 : (d⁻¹ * z.im) ^ 2 ≤ (h₁ / d) ^ 2 := by
    rw [← sq_abs, abs_mul, abs_of_pos (inv_pos.2 hd0), inv_mul_eq_div]
    gcongr
  have e3 : (5 / 8 * θ) ^ 2 < θ := by nlinarith
  have : (h₁ / d) ^ 2 = 1 - θ := by rw [hθ]; ring
  linarith

/-- (D) `ψ` is a homeomorphism of the strip `|im z| < h'` onto a neighbourhood of the smaller strip,
within `ε` of the identity and commuting with `z ↦ z + 1` -/
structure Close (ψ : ℂ → ℂ) (h' ε : ℝ) : Prop where
  near : ∀ w : ℂ, -h' < w.im → w.im < h' → ‖ψ w - w‖ < ε
  add_one : ∀ w, ψ (w + 1) = ψ w + 1
  inj : ∀ w w' : ℂ, -h' < w.im → w.im < h' → -h' < w'.im → w'.im < h' → ψ w = ψ w' → w = w'
  surj : ∀ u : ℂ, ε - h' < u.im → u.im < h' - ε → ∃ w : ℂ, -h' < w.im ∧ w.im < h' ∧ ψ w = u ∧
    ‖w - u‖ < ε

/-- **Strips persist** (tex 5376–5383) -/
theorem _root_.RationalBilliards.Sec13.Conv.persist_strip (h : Conv a a₀) (h𝓛₀ : IsNatural a₀ 𝓛₀)
    (h𝓛 : ∀ n, IsNatural (a n) (𝓛 n)) {v : ℂ} (hv : v ≠ 0) {E : ℂ → S₀} {h₀ h' : ℝ}
    (hE : Str 𝓛₀ v E (-h₀) h₀) (h0 : 0 < h') (hh : h' < h₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ (v' : ℂ) (F : ℂ → S₀) (ψ : ℂ → ℂ), Str (𝓛 n) v' F (-h') h' ∧ ‖v' - v‖ < ε ∧
      (∀ w, F w = E (ψ w)) ∧ Close ψ h' ε := by
  have hvn := norm_pos_iff.2 hv
  obtain ⟨W, d, ρ, hW, hd, hdh, hρ, hρε', hell⟩ := exists_ell h0 hh (half_pos (lt_min hε one_pos))
  have hρε : ρ ≤ ε / 2 := hρε'.trans (by linarith [min_le_left ε 1])
  have hρ1 : ρ ≤ 1 / 2 := hρε'.trans (by linarith [min_le_right ε 1])
  -- the smallness
  set M := 3 + h' with hM
  have hM0 : 0 < M := by linarith
  set c := min (1 / 2) (min (ρ / (8 * M)) (ε / (2 * ‖v‖))) with hc
  have hc0 : 0 < c := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hc1 : c ≤ 1 / 2 := min_le_left _ _
  have hc2 : c * (8 * M) ≤ ρ := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c * ‖v‖ < ε := by
    have : c ≤ ε / (2 * ‖v‖) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hKs : ∀ z ∈ ellMap W d '' closedBall 0 1, -h₀ < z.im ∧ z.im < h₀ := by
    rintro _ ⟨z, hz, rfl⟩
    rw [ellMap_apply]
    have h1 := (Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz)
    rw [abs_le] at h1
    simp only
    constructor <;> nlinarith
  have hEllK : ∀ z ∈ Ell W d, -h₀ < z.im ∧ z.im < h₀ := fun z hz =>
    hKs z ⟨_, ball_subset_closedBall hz, ellMap_inv hW.ne' hd.ne' z⟩
  filter_upwards [h.pullback h𝓛₀ hv hW hd (fun z hz => hE.sol z (hKs z hz).1 (hKs z hz).2)
    (ε := c * ‖v‖) (by positivity)] with n ⟨G, hG, hGl⟩
  have hGs := hG (𝓛 n) (h𝓛 n)
  -- the normalized coordinate
  let g : ℂ → ℂ := fun z => (G z - G 0) / v
  have hgl : ∀ z ∈ Ell W d, ∀ z' ∈ Ell W d, ‖(g z - z) - (g z' - z')‖ ≤ c * ‖z - z'‖ := by
    intro z hz z' hz'
    have h1 := hGl z hz z' hz'
    have h2 : (g z - z) - (g z' - z') = ((G z - z * v) - (G z' - z' * v)) / v := by
      simp only [g]; field_simp; ring
    rw [h2, norm_div, div_le_iff₀ hvn]
    linarith
  have hwE : ∀ w : ℂ, -1 ≤ w.re → w.re ≤ 2 → |w.im| ≤ h' → w ∈ Ell W d := fun w h1 h2 h3 =>
    hell w h1 h2 h3 (mem_closedBall_self hρ.le)
  have h0E : (0 : ℂ) ∈ Ell W d := hwE 0 (by simp) (by simp) (by simpa using h0.le)
  have h1E : (1 : ℂ) ∈ Ell W d := hwE 1 (by norm_num) (by norm_num) (by simpa using h0.le)
  have hg0 : g 0 = 0 := by simp [g]
  have hginj : InjOn g (Ell W d) := by
    intro z hz z' hz' he
    have h1 := hgl z hz z' hz'
    have h2 : (g z - z) - (g z' - z') = -(z - z') := by rw [he]; ring
    rw [h2, norm_neg] at h1
    have h3 : ‖z - z'‖ = 0 := by nlinarith [norm_nonneg (z - z')]
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  set v' := G 1 - G 0 with hv'
  -- the new period
  have hper : ∀ z ∈ Ell W d, z + 1 ∈ Ell W d → G (z + 1) = G z + v' := by
    set U := Ell W d ∩ (fun z => z + 1) ⁻¹' Ell W d with hU
    have hUo : IsOpen U := (isOpen_ell W d).inter ((isOpen_ell W d).preimage (by fun_prop))
    have hUc : Convex ℝ U := by
      refine (convex_ell W d).inter ?_
      have := (convex_ell W d).translate_preimage_left (1 : ℂ)
      exact this
    have hd0 : ∀ z ∈ U, HasFDerivAt (fun z => G (z + 1) - G z) (0 : ℂ →L[ℝ] ℂ) z := by
      intro z hz
      have h1 := (hGs z hz.1).dev
      have h2 := ((hGs (z + 1) hz.2).comp (g := fun z => z + 1) (t' := z) (by fun_prop)).dev
      obtain ⟨h3, h4⟩ := hEllK z hz.1
      have h5 : ∀ᶠ w in 𝓝 z, G (w + 1) - G w = G (z + 1) - G z := by
        filter_upwards [h1, h2, (isOpen_ell W d).mem_nhds hz.1] with w h6 h7 h8
        obtain ⟨h9, h10⟩ := hEllK w h8
        simp only [Function.comp_apply] at h7
        rw [hE.per z h3 h4, hE.per w h9 h10, h6] at h7
        linear_combination -h7
      exact (hasFDerivAt_const (G (z + 1) - G z) z).congr_of_eventuallyEq h5
    intro z hz hz1
    have h1 := hUo.is_const_of_fderiv_eq_zero hUc.isPreconnected
      (fun z hz => (hd0 z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd0 z hz).fderiv) (show z ∈ U from ⟨hz, hz1⟩)
      (show (0 : ℂ) ∈ U from ⟨h0E, by simpa using h1E⟩)
    simp only [zero_add] at h1
    linear_combination h1
  set r := v' / v with hr
  have hr1 : ‖r - 1‖ ≤ c := by
    have h1 := hgl 1 h1E 0 h0E
    have h2 : (g 1 - 1) - (g 0 - 0) = r - 1 := by
      rw [hg0]; simp only [g, hr, hv']; ring
    rwa [h2, sub_zero, norm_one, mul_one] at h1
  have hvv : ‖v' - v‖ < ε := by
    have : v' - v = (r - 1) * v := by rw [hr]; field_simp
    rw [this, norm_mul]
    exact (mul_le_mul_of_nonneg_right hr1 hvn.le).trans_lt hc3
  -- the inverse of `g`
  let R : Set ℂ := {w | -1 < w.re ∧ w.re < 2 ∧ -h' < w.im ∧ w.im < h'}
  have hRo : IsOpen R := by
    show IsOpen ({w : ℂ | (-1 : ℝ) < w.re} ∩ ({w : ℂ | w.re < (2 : ℝ)} ∩
      ({w : ℂ | -h' < w.im} ∩ {w : ℂ | w.im < h'})))
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hRb : ∀ w ∈ R, closedBall w ρ ⊆ Ell W d := fun w hw =>
    hell w hw.1.le hw.2.1.le (abs_le.2 ⟨hw.2.2.1.le, hw.2.2.2.le⟩)
  have hRn : ∀ w ∈ R, ‖w‖ ≤ M := fun w hw => by
    have h1 := Complex.norm_le_abs_re_add_abs_im w
    have h2 : |w.re| ≤ 2 := abs_le.2 ⟨by linarith [hw.1], hw.2.1.le⟩
    have h3 : |w.im| ≤ h' := abs_le.2 ⟨hw.2.2.1.le, hw.2.2.2.le⟩
    linarith
  have hsurj : ∀ w ∈ R, ∃ z ∈ closedBall w ρ, g z = w * r := by
    intro w hw
    have hap : ApproximatesLinearOn g ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
        (Ell W d) ⟨c, hc0.le⟩ := by
      intro z hz z' hz'
      have := hgl z hz z' hz'
      have e : g z - g z' - ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (z - z') =
          (g z - z) - (g z' - z') := by simp; ring
      rw [e]; exact this
    have h1 := hap.surjOn_closedBall_of_nonlinearRightInverse
      (ContinuousLinearEquiv.refl ℝ ℂ).toNonlinearRightInverse hρ.le (hRb w hw)
    have h2 : ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ).toNonlinearRightInverse.nnNorm : ℝ) ≤
        1 := ContinuousLinearMap.norm_id_le
    have h2' : 0 < ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ).toNonlinearRightInverse.nnNorm :
        ℝ) := by
      have : ‖ContinuousLinearMap.id ℝ ℂ‖ = 1 := ContinuousLinearMap.norm_id
      show 0 < ‖ContinuousLinearMap.id ℝ ℂ‖
      rw [this]; exact one_pos
    have h3 : w * r ∈ closedBall (g w)
        (((((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ).toNonlinearRightInverse.nnNorm : ℝ))⁻¹ -
          (⟨c, hc0.le⟩ : NNReal)) * ρ) := by
      rw [mem_closedBall, dist_eq_norm]
      have h4 : ‖w * r - w‖ ≤ M * c := by
        rw [show w * r - w = w * (r - 1) by ring, norm_mul]
        exact mul_le_mul (hRn w hw) hr1 (norm_nonneg _) hM0.le
      have h5 : ‖g w - w‖ ≤ c * M := by
        have := hgl w (hRb w hw (mem_closedBall_self hρ.le)) 0 h0E
        rw [hg0, sub_zero, sub_zero, sub_zero] at this
        exact this.trans (mul_le_mul_of_nonneg_left (hRn w hw) hc0.le)
      have h6 : ‖w * r - g w‖ ≤ M * c + c * M := by
        rw [show w * r - g w = (w * r - w) - (g w - w) by ring]
        exact (norm_sub_le _ _).trans (add_le_add h4 h5)
      have h7 : 1 ≤ ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ).toNonlinearRightInverse.nnNorm :
          ℝ)⁻¹ := (one_le_inv₀ h2').2 h2
      refine h6.trans ?_
      show M * c + c * M ≤ (_ - c) * ρ
      nlinarith
    obtain ⟨z, hz, hz2⟩ := h1 h3
    exact ⟨z, hz, hz2⟩
  choose! ψ₀ hψb hψ using hsurj
  have hψE : ∀ w ∈ R, ψ₀ w ∈ Ell W d := fun w hw => hRb w hw (hψb w hw)
  have hGψ : ∀ w ∈ R, G (ψ₀ w) = w * v' + G 0 := fun w hw => by
    have := hψ w hw
    simp only [g, hr] at this
    field_simp at this
    linear_combination this
  have hψ1 : ∀ w ∈ R, w + 1 ∈ R → ψ₀ (w + 1) = ψ₀ w + 1 := by
    intro w hw hw1
    have h1 : ψ₀ w + 1 ∈ Ell W d := by
      refine hRb _ hw1 ?_
      have := hψb w hw
      rw [mem_closedBall, dist_eq_norm] at this ⊢
      rwa [add_sub_add_right_eq_sub]
    refine hginj (hψE _ hw1) h1 ?_
    have h2 := hGψ _ hw1
    have h3 := hper _ (hψE w hw) h1
    simp only [g]
    rw [h2, h3, hGψ w hw]; ring
  have hψc : ∀ w ∈ R, ContinuousAt ψ₀ w := by
    intro w hw
    have hlip : ∀ w' ∈ R, ‖ψ₀ w' - ψ₀ w‖ ≤ 2 * ‖r‖ * ‖w' - w‖ := by
      intro w' hw'
      have h1 := hgl _ (hψE w' hw') _ (hψE w hw)
      rw [hψ w' hw', hψ w hw] at h1
      have h2 : ψ₀ w' - ψ₀ w = (w' - w) * r - ((w' * r - ψ₀ w') - (w * r - ψ₀ w)) := by ring
      have h3 := norm_sub_le ((w' - w) * r) ((w' * r - ψ₀ w') - (w * r - ψ₀ w))
      rw [← h2, norm_mul] at h3
      nlinarith [norm_nonneg (ψ₀ w' - ψ₀ w)]
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h4 : Tendsto (fun w' => 2 * ‖r‖ * ‖w' - w‖) (𝓝 w) (𝓝 0) := by
      have : ContinuousAt (fun w' : ℂ => 2 * ‖r‖ * ‖w' - w‖) w := by fun_prop
      simpa [ContinuousAt] using this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h4
    filter_upwards [hRo.mem_nhds hw] with w' hw' using hlip w' hw'
  have hψs : ∀ w ∈ R, Sol (𝓛 n) (fun w => E (ψ₀ w)) (fun w => w * v') w := by
    intro w hw
    have h1 := Sol.comp (g := ψ₀) (t' := w) (hGs _ (hψE w hw)) (hψc w hw)
    refine h1.congr_coord (-G 0) ?_
    filter_upwards [hRo.mem_nhds hw] with w' hw'
    rw [Function.comp_apply, hGψ w' hw']; ring
  -- the whole strip
  let ψ : ℂ → ℂ := fun w => ψ₀ (w - (⌊w.re⌋ : ℤ)) + (⌊w.re⌋ : ℤ)
  have hRfl : ∀ w : ℂ, -h' < w.im → w.im < h' → w - (⌊w.re⌋ : ℤ) ∈ R := fun w h1 h2 => by
    have h3 := Int.floor_le w.re
    have h4 := Int.lt_floor_add_one w.re
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Complex.sub_re, Complex.intCast_re, Complex.sub_im,
      Complex.intCast_im] <;> linarith
  have hloc : ∀ w : ℂ, -h' < w.im → w.im < h' → ∀ᶠ w' in 𝓝 w,
      ψ w' = ψ₀ (w' - (⌊w.re⌋ : ℤ)) + (⌊w.re⌋ : ℤ) := by
    intro w h1 h2
    set k := ⌊w.re⌋ with hk
    have h3 := Int.floor_le w.re
    have h4 := Int.lt_floor_add_one w.re
    have h5 : IsOpen {w' : ℂ | ((k : ℝ) - 1 < w'.re ∧ w'.re < k + 1) ∧ -h' < w'.im ∧
        w'.im < h'} := by
      show IsOpen (({w : ℂ | (k : ℝ) - 1 < w.re} ∩ {w : ℂ | w.re < (k : ℝ) + 1}) ∩
        ({w : ℂ | -h' < w.im} ∩ {w : ℂ | w.im < h'}))
      exact ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
    filter_upwards [h5.mem_nhds ⟨⟨by rw [hk]; linarith, h4⟩, h1, h2⟩] with w' ⟨⟨h6, h7⟩, h8, h9⟩
    rcases lt_or_ge w'.re k with h10 | h10
    · have hfl : ⌊w'.re⌋ = k - 1 := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have h11 : w' - (k : ℤ) ∈ R := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Complex.sub_re, Complex.intCast_re, Complex.sub_im,
          Complex.intCast_im] <;>
          linarith
      have h12 : w' - (k : ℤ) + 1 ∈ R := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Complex.sub_re, Complex.intCast_re, Complex.sub_im,
          Complex.intCast_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im] <;>
          linarith
      simp only [ψ, hfl]
      rw [show w' - ((k - 1 : ℤ) : ℂ) = w' - (k : ℤ) + 1 by push_cast; ring, hψ1 _ h11 h12]
      push_cast; ring
    · have hfl : ⌊w'.re⌋ = k := by
        rw [Int.floor_eq_iff]; constructor <;> linarith
      simp only [ψ, hfl]
  have hψn : ∀ w : ℂ, -h' < w.im → w.im < h' → ‖ψ w - w‖ < ε := fun w h1 h2 => by
    have h3 := hψb _ (hRfl w h1 h2)
    rw [mem_closedBall, dist_eq_norm] at h3
    have : ψ w - w = ψ₀ (w - (⌊w.re⌋ : ℤ)) - (w - (⌊w.re⌋ : ℤ)) := by simp only [ψ]; ring
    rw [this]; linarith
  have hEψ : ∀ w ∈ R, ∀ k : ℤ, E (ψ₀ w + k) = E (ψ₀ w) := fun w hw k =>
    hE.per_int k _ (hEllK _ (hψE w hw)).1 (hEllK _ (hψE w hw)).2
  have hr0 : r ≠ 0 := fun h => by
    rw [h, zero_sub, norm_neg, norm_one] at hr1; linarith
  have hψ₀inj : InjOn ψ₀ R := fun w hw w' hw' he => by
    have h1 := hψ w hw
    rw [he, hψ w' hw'] at h1
    exact (mul_right_cancel₀ hr0 h1).symm
  have hψadd : ∀ w, ψ (w + 1) = ψ w + 1 := fun w => by
    simp only [ψ, Complex.add_re, Complex.one_re, Int.floor_add_one]
    push_cast
    rw [show w + 1 - ((⌊w.re⌋ : ℂ) + 1) = w - (⌊w.re⌋ : ℂ) by ring]; ring
  have hψint : ∀ (k : ℤ) w, ψ (w + k) = ψ w + k := fun k w => by
    simp only [ψ, Complex.add_re, Complex.intCast_re, Int.floor_add_intCast]
    push_cast
    rw [show w + (k : ℂ) - ((⌊w.re⌋ : ℂ) + k) = w - (⌊w.re⌋ : ℂ) by ring]; ring
  -- on `R` the map `ψ` is `ψ₀`
  have hψR : ∀ w ∈ R, ψ w = ψ₀ w := by
    intro w hw
    have hw' := hRfl w hw.2.2.1 hw.2.2.2
    have h3 := Int.floor_le w.re
    have h4 := Int.lt_floor_add_one w.re
    have h5 : ⌊w.re⌋ = -1 ∨ ⌊w.re⌋ = 0 ∨ ⌊w.re⌋ = 1 := by
      have h6 : (-2 : ℝ) < ⌊w.re⌋ := by linarith [hw.1]
      have h7 : (⌊w.re⌋ : ℝ) < 2 := by linarith [hw.2.1]
      have h6' : (-2 : ℤ) < ⌊w.re⌋ := by exact_mod_cast h6
      have h7' : ⌊w.re⌋ < (2 : ℤ) := by exact_mod_cast h7
      omega
    simp only [ψ]
    rcases h5 with h5 | h5 | h5 <;> rw [h5] at hw' ⊢
    · have h6 : w - ((-1 : ℤ) : ℂ) = w + 1 := by push_cast; ring
      rw [h6] at hw' ⊢
      rw [hψ1 w hw hw']; push_cast; ring
    · simp
    · have h6 := hψ1 _ hw' (by rwa [show w - ((1 : ℤ) : ℂ) + 1 = w by push_cast; ring])
      rw [show w - ((1 : ℤ) : ℂ) + 1 = w by push_cast; ring] at h6
      rw [h6]; push_cast; ring
  have hclose : Close ψ h' ε := by
    refine ⟨hψn, hψadd, fun w w' h1 h2 h3 h4 he => ?_, fun u h1 h2 => ?_⟩
    · -- injectivity
      set k := ⌊w.re⌋ with hk
      set k' := ⌊w'.re⌋ with hk'
      have b1 : w - (k : ℤ) ∈ R := hRfl w h1 h2
      have b2 : w' - (k' : ℤ) ∈ R := hRfl w' h3 h4
      have e1 : ψ₀ (w - (k : ℤ)) + (k : ℤ) = ψ₀ (w' - (k' : ℤ)) + (k' : ℤ) := he
      have c1 := hψb _ b1
      have c2 := hψb _ b2
      rw [mem_closedBall, dist_eq_norm] at c1 c2
      have c1' := (Complex.abs_re_le_norm _).trans c1
      have c2' := (Complex.abs_re_le_norm _).trans c2
      have e2 := congrArg Complex.re e1
      simp only [Complex.add_re, Complex.sub_re, Complex.intCast_re] at e2 c1' c2'
      rw [abs_le] at c1' c2'
      have f1 := Int.floor_le w.re
      have f2 := Int.lt_floor_add_one w.re
      have f3 := Int.floor_le w'.re
      have f4 := Int.lt_floor_add_one w'.re
      rw [← hk] at f1 f2
      rw [← hk'] at f3 f4
      have g1 : ((k' - k : ℤ) : ℝ) < 2 := by push_cast; linarith
      have g2 : (-2 : ℝ) < ((k' - k : ℤ) : ℝ) := by push_cast; linarith
      have g1' : k' - k < 2 := by exact_mod_cast g1
      have g2' : -2 < k' - k := by exact_mod_cast g2
      have g3 : k' = k - 1 ∨ k' = k ∨ k' = k + 1 := by omega
      rcases g3 with g3 | g3 | g3
      · rw [g3] at e1 b2
        have b3 : w - (k : ℤ) + 1 ∈ R := by
          refine ⟨?_, ?_, b1.2.2.1.trans_eq (by simp), (by simp : _ = _).trans_lt b1.2.2.2⟩ <;>
            simp only [Complex.add_re, Complex.sub_re, Complex.intCast_re, Complex.one_re] <;>
            linarith
        have := hψ₀inj b3 b2 (by rw [hψ1 _ b1 b3]; push_cast at e1 ⊢; linear_combination e1)
        push_cast at this; linear_combination this
      · rw [g3] at e1 b2
        have := hψ₀inj b1 b2 (by linear_combination e1)
        linear_combination this
      · rw [g3] at e1 b2
        have b3 : w' - ((k + 1 : ℤ) : ℂ) + 1 ∈ R := by
          refine ⟨?_, ?_, b2.2.2.1.trans_eq (by simp), (by simp : _ = _).trans_lt b2.2.2.2⟩ <;>
            simp only [Complex.add_re, Complex.sub_re, Complex.intCast_re, Complex.one_re] <;>
            push_cast <;> rw [g3] at f3 f4 <;> push_cast at f3 f4 <;> linarith
        have := hψ₀inj b1 b3 (by rw [hψ1 _ b2 b3]; push_cast at e1 ⊢; linear_combination e1)
        push_cast at this; linear_combination this
    · -- surjectivity
      set k := ⌊u.re⌋ with hk
      have hu1 : -h' < u.im := by linarith
      have hu2 : u.im < h' := by linarith
      have b1 : u - (k : ℤ) ∈ R := hRfl u hu1 hu2
      set u' := u - (k : ℤ) with hu'
      set w := g u' / r with hw
      have d0 := hgl u' (hRb _ b1 (mem_closedBall_self hρ.le)) 0 h0E
      rw [hg0, sub_zero, sub_zero, sub_zero] at d0
      have d1 := hRn _ b1
      have hrn : 1 / 2 ≤ ‖r‖ := by
        have := norm_sub_norm_le (1 : ℂ) r
        rw [norm_one, norm_sub_rev] at this
        linarith
      have d2 : ‖w - u'‖ ≤ ρ / 2 := by
        have e1 : w - u' = ((g u' - u') - (r - 1) * u') / r := by rw [hw]; field_simp; ring
        rw [e1, norm_div, div_le_iff₀ (by linarith)]
        have e2 := norm_sub_le (g u' - u') ((r - 1) * u')
        rw [norm_mul] at e2
        have e3 : ‖r - 1‖ * ‖u'‖ ≤ c * M := by gcongr
        have e4 : c * ‖u'‖ ≤ c * M := by gcongr
        nlinarith
      have d3 := (Complex.abs_re_le_norm _).trans d2
      have d4 := (Complex.abs_im_le_norm _).trans d2
      rw [Complex.sub_re, abs_le] at d3
      rw [Complex.sub_im, abs_le] at d4
      have f1 := Int.floor_le u.re
      have f2 := Int.lt_floor_add_one u.re
      rw [← hk] at f1 f2
      have f3 : u'.re = u.re - k := by simp [hu']
      have f4 : u'.im = u.im := by simp [hu']
      have b2 : w ∈ R := ⟨by linarith, by linarith, by linarith, by linarith⟩
      have b3 : ψ₀ w = u' := hginj (hψE _ b2) (hRb _ b1 (mem_closedBall_self hρ.le)) (by
        rw [hψ _ b2, hw, div_mul_cancel₀ _ hr0])
      refine ⟨w + k, ?_, ?_, ?_, ?_⟩
      · simpa using b2.2.2.1
      · simpa using b2.2.2.2
      · rw [hψint, hψR _ b2, b3, hu']; ring
      · rw [show w + k - u = w - u' by rw [hu']; ring]; linarith
  refine ⟨v', fun w => E (ψ w), ψ, ⟨fun w h1 h2 => ?_, fun w h1 h2 => ?_⟩, hvv,
    fun w => rfl, hclose⟩
  · have h3 : Sol (𝓛 n) (fun w' => E (ψ₀ (w' + -((⌊w.re⌋ : ℤ) : ℂ)))) (fun w => w * v') w :=
      Sol.shift (E := fun w => E (ψ₀ w)) (by
        have := hψs _ (hRfl w h1 h2)
        rwa [sub_eq_add_neg] at this)
    refine h3.congr ?_
    have hcont : ContinuousAt (fun w' : ℂ => w' - ((⌊w.re⌋ : ℤ) : ℂ)) w := by fun_prop
    filter_upwards [hloc w h1 h2, hcont.eventually (hRo.mem_nhds (hRfl w h1 h2))] with w' h4 h5
    rw [h4, hEψ _ h5, sub_eq_add_neg]
  · have h3 := hψadd w
    simp only [h3]
    have h4 : -h₀ < (ψ w).im ∧ (ψ w).im < h₀ := by
      have := hEllK _ (hψE _ (hRfl w h1 h2))
      simpa [ψ] using this
    exact hE.per _ h4.1 h4.2

end Sat18Cnt
end RationalBilliards
