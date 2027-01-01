/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.TerminalPointsFlat
import Mathlib.Algebra.Order.Star.Real

/-!
# The inverse of the projective section map: linear algebra

Paper, tex 3224–3246, 4783–4801.

For fixed labels and a fixed matrix the corrected partner of a source `X ∈ D` is the point
`X + w ∈ D'`, `w ∈ C ⊕ Q`, divided by its pairing with `y'`, where `D'` is the graph of a small `H`
over `D`.  Here, in a normed space:

* `Transv D C Q M`: "Choose compact transverse bounds" (tex 4784–4785): `V = D + C + Q`, and
  the parts along `C` and `Q` are bounded;
* `match_unique'`: for `H` small the correction exists, is unique and small;
* `dist_le_of_match`: two sources whose complements `C₁, C₂` differ by the shear
  `c ↦ c - b(X₁ - X₂, c) y` along `y ∈ D` (the representatives `v ↦ v - Ω(x, v) y` of one flat
  class, tex 1938–1940) satisfy `‖X₁ - X₂‖ ≤ 6 ‖(X₁ + w₁) - (X₂ + w₂)‖`;
* `dist_le_of_radial`: the radial change of sections `V ↦ V / Ω(V, y')` has a bounded inverse
  ("The radial change of sections has bounded inverse Jacobian", tex 4798).
-/

namespace RationalBilliards
namespace Sat13Rel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Transversality with a bound** (tex 4784–4787).

Classes: `sum, bd` -/
structure Transv (D C Q : Submodule ℝ E) (M : ℝ) : Prop where
  sum : D ⊔ (C ⊔ Q) = ⊤
  bd : ∀ v ∈ D, ∀ c ∈ C, ∀ q ∈ Q, ‖c‖ ≤ M * ‖v + c + q‖ ∧ ‖q‖ ≤ M * ‖v + c + q‖

namespace Transv

variable {D C Q : Submodule ℝ E} {M : ℝ}

/-- the part in `D` -/
lemma bdD (T : Transv D C Q M) {v c q : E} (hv : v ∈ D) (hc : c ∈ C) (hq : q ∈ Q) :
    ‖v‖ ≤ (1 + 2 * M) * ‖v + c + q‖ := by
  obtain ⟨h1, h2⟩ := T.bd v hv c hc q hq
  have h3 : v = (v + c + q) - c - q := by abel
  calc ‖v‖ = ‖(v + c + q) - c - q‖ := by rw [← h3]
    _ ≤ ‖v + c + q‖ + ‖c‖ + ‖q‖ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := by linarith

/-- the base of a matched point: `u` is close to the source -/
lemma base_le (T : Transv D C Q M) {H : E →ₗ[ℝ] E} {β : ℝ}
    (hβ : ∀ v ∈ D, ‖H v‖ ≤ β * ‖v‖) (hM : 0 ≤ M) (hs : (1 + 2 * M) * β ≤ 1 / 2) {x w u : E}
    (hx : x ∈ D) (hw : w ∈ C ⊔ Q) (hu : u ∈ D) (he : x + w = u + H u) : ‖u‖ ≤ 2 * ‖x‖ := by
  obtain ⟨c, hc, q, hq, rfl⟩ := Submodule.mem_sup.1 hw
  have h1 := T.bdD (D.sub_mem hx hu) hc hq
  have h2 : x - u + c + q = H u := by
    have : x - u + c + q = x + (c + q) - u := by abel
    rw [this, he]; abel
  rw [h2] at h1
  have h3 : ‖x - u‖ ≤ 1 / 2 * ‖u‖ := by
    calc _ ≤ (1 + 2 * M) * (β * ‖u‖) := h1.trans
          (mul_le_mul_of_nonneg_left (hβ u hu) (by linarith))
      _ = (1 + 2 * M) * β * ‖u‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  have h4 : ‖u‖ ≤ ‖x‖ + ‖x - u‖ := by
    have : u = x - (x - u) := by abel
    calc ‖u‖ = ‖x - (x - u)‖ := by rw [← this]
      _ ≤ _ := norm_sub_le _ _
  linarith

end Transv

/-- **the correction exists, is unique and small** (tex 4786–4795) -/
theorem match_unique' [FiniteDimensional ℝ E] {D C Q : Submodule ℝ E} {M : ℝ}
    (T : Transv D C Q M) (hM : 0 ≤ M) {H : E →L[ℝ] E} {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ v ∈ D, ‖H v‖ ≤ β * ‖v‖) (hs : (1 + 2 * M) * β ≤ 1 / 2) {x : E} (hx : x ∈ D) :
    ∃ w ∈ C ⊔ Q, (∃ u ∈ D, x + w = u + H u) ∧ ‖w‖ ≤ 4 * (1 + M) * β * ‖x‖ ∧
      ∀ w' ∈ C ⊔ Q, (∃ u ∈ D, x + w' = u + H u) → w' = w := by
  have hcomp : IsCompl D (C ⊔ Q) := by
    refine IsCompl.of_eq (Submodule.eq_bot_iff _ |>.2 fun v hv => ?_) T.sum
    obtain ⟨c, hc, q, hq, he⟩ := Submodule.mem_sup.1 hv.2
    have h := T.bdD (D.neg_mem hv.1) hc hq
    have h0 : -v + c + q = 0 := by rw [← he]; abel
    rw [h0, norm_zero, mul_zero, norm_neg] at h
    exact norm_eq_zero.1 (le_antisymm h (norm_nonneg _))
  set PD : E →L[ℝ] E := LinearMap.toContinuousLinearMap (D.projection _ hcomp)
    with hPD
  have hPm : ∀ v, PD v ∈ D := fun v => Submodule.projection_apply_mem hcomp v
  have hP1 : ∀ v ∈ D, PD v = v := fun v hv =>
    Submodule.projection_apply_of_mem_left hcomp hv
  have hPW : ∀ v, PD v = 0 → v ∈ C ⊔ Q := fun v hv =>
    (Submodule.projection_apply_eq_zero_iff hcomp).1 hv
  have hPn : ‖PD‖ ≤ 1 + 2 * M := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v => ?_
    have h1 : v - PD v ∈ C ⊔ Q := hPW _ (by rw [map_sub, hP1 _ (hPm v), sub_self])
    obtain ⟨c, hc, q, hq, he⟩ := Submodule.mem_sup.1 h1
    have h2 := T.bdD (hPm v) hc hq
    rwa [add_assoc, he, add_sub_cancel] at h2
  obtain ⟨w, hw, hu, hn, -⟩ := Sat9Rel.exists_match (D := D) (W := C ⊔ Q) (PD := PD) (H := H)
    (Γ := 0) hPm hP1 hPW hPn hβ0 hβ hs (fun _ _ => rfl) (CΓ := 0) (by simp) hx
  refine ⟨w, hw, hu, hn.trans (le_of_eq (by ring)), fun w' hw' ⟨u', hu', he'⟩ => ?_⟩
  obtain ⟨u, huD, he⟩ := hu
  have h1 : (0 : E) + (w' - w) = (u' - u) + H (u' - u) := by
    rw [map_sub, zero_add]
    have : w' - w = (x + w') - (x + w) := by abel
    rw [this, he, he']; abel
  have h2 := T.base_le (H := H.toLinearMap) hβ hM hs D.zero_mem
    (Submodule.sub_mem _ hw' hw) (D.sub_mem hu' huD) h1
  rw [norm_zero, mul_zero] at h2
  have h5 : u' - u = 0 := norm_eq_zero.1 (le_antisymm h2 (norm_nonneg _))
  rw [h5, map_zero, add_zero, zero_add] at h1
  exact sub_eq_zero.1 h1

/-- **The section map before the division expands** (tex 4796–4798: "For fixed labels and matrix
the projection is linear and differs from inclusion by `O(cd)`"), with the complements sheared
along `y ∈ D` -/
theorem dist_le_of_match {D C₁ C₂ Q : Submodule ℝ E} {M : ℝ} (hM : 0 ≤ M)
    (T₁ : Transv D C₁ Q M) (T₂ : Transv D C₂ Q M) {H : E →ₗ[ℝ] E} {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ v ∈ D, ‖H v‖ ≤ β * ‖v‖) (hs : (1 + 2 * M) * β ≤ 1 / 2)
    {y : E} (hy : y ∈ D) {b : E → E → ℝ} {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hb : ∀ u v, |b u v| ≤ Cb * ‖u‖ * ‖v‖)
    {X₁ X₂ w₁ w₂ u₁ u₂ : E} (hX₁ : X₁ ∈ D) (hX₂ : X₂ ∈ D)
    (hsh : ∀ c ∈ C₁, ∃ c' ∈ C₂, c = c' - b (X₁ - X₂) c' • y)
    (hw₁ : w₁ ∈ C₁ ⊔ Q) (hw₂ : w₂ ∈ C₂ ⊔ Q) (hu₁ : u₁ ∈ D) (hu₂ : u₂ ∈ D)
    (h₁ : X₁ + w₁ = u₁ + H u₁) (h₂ : X₂ + w₂ = u₂ + H u₂)
    (hsm : Cb * (M * (β * (2 * ‖X₁‖))) * ‖y‖ ≤ 1 / 2) :
    ‖X₁ - X₂‖ ≤ 6 * ‖(X₁ + w₁) - (X₂ + w₂)‖ := by
  have hun := T₁.base_le hβ hM hs hX₁ hw₁ hu₁ h₁
  obtain ⟨c₁, hc₁, q₁, hq₁, rfl⟩ := Submodule.mem_sup.1 hw₁
  obtain ⟨c₂, hc₂, q₂, hq₂, rfl⟩ := Submodule.mem_sup.1 hw₂
  obtain ⟨c', hc', rfl⟩ := hsh c₁ hc₁
  set t := b (X₁ - X₂) c' with ht
  set d := u₁ - u₂ with hd
  have hdD : d ∈ D := D.sub_mem hu₁ hu₂
  have hV : (X₁ + (c' - t • y + q₁)) - (X₂ + (c₂ + q₂)) = d + H d := by
    rw [h₁, h₂, hd, map_sub]; abel
  -- the part along `C`
  have hc : ‖c'‖ ≤ M * (β * (2 * ‖X₁‖)) := by
    have h3 := (T₂.bd (X₁ - t • y - u₁) (D.sub_mem (D.sub_mem hX₁ (D.smul_mem _ hy)) hu₁) c' hc'
      q₁ hq₁).1
    have h4 : X₁ - t • y - u₁ + c' + q₁ = H u₁ := by
      have : X₁ - t • y - u₁ + c' + q₁ = (X₁ + (c' - t • y + q₁)) - u₁ := by abel
      rw [this, h₁]; abel
    rw [h4] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left ((hβ _ hu₁).trans
      (mul_le_mul_of_nonneg_left hun hβ0)) hM)
  have hty : ‖t • y‖ ≤ 1 / 2 * ‖X₁ - X₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |t| * ‖y‖ ≤ (Cb * ‖X₁ - X₂‖ * (M * (β * (2 * ‖X₁‖)))) * ‖y‖ := by
          refine mul_le_mul_of_nonneg_right ((hb _ _).trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hc (mul_nonneg hCb (norm_nonneg _))
      _ = Cb * (M * (β * (2 * ‖X₁‖))) * ‖y‖ * ‖X₁ - X₂‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsm (norm_nonneg _)
  -- the difference
  have h5 := T₂.bdD (v := X₁ - X₂ - t • y - d) (D.sub_mem (D.sub_mem (D.sub_mem hX₁ hX₂)
    (D.smul_mem _ hy)) hdD) (C₂.sub_mem hc' hc₂) (Q.sub_mem hq₁ hq₂)
  have h6 : X₁ - X₂ - t • y - d + (c' - c₂) + (q₁ - q₂) = H d := by
    have : X₁ - X₂ - t • y - d + (c' - c₂) + (q₁ - q₂) =
      ((X₁ + (c' - t • y + q₁)) - (X₂ + (c₂ + q₂))) - d := by abel
    rw [this, hV]; abel
  rw [h6] at h5
  have h7 : ‖X₁ - X₂ - t • y - d‖ ≤ 1 / 2 * ‖d‖ := by
    calc _ ≤ (1 + 2 * M) * (β * ‖d‖) := h5.trans
          (mul_le_mul_of_nonneg_left (hβ d hdD) (by linarith))
      _ = (1 + 2 * M) * β * ‖d‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  have h8 : ‖X₁ - X₂‖ ≤ ‖X₁ - X₂ - t • y - d‖ + ‖t • y‖ + ‖d‖ := by
    have : X₁ - X₂ = (X₁ - X₂ - t • y - d) + t • y + d := by abel
    calc ‖X₁ - X₂‖ = ‖(X₁ - X₂ - t • y - d) + t • y + d‖ := by rw [← this]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hβ2 : β ≤ 1 / 2 := by nlinarith
  have h9 : ‖d‖ ≤ 2 * ‖d + H d‖ := by
    have h10 : ‖d‖ ≤ ‖d + H d‖ + ‖H d‖ := by
      have : d = (d + H d) - H d := by abel
      calc ‖d‖ = ‖(d + H d) - H d‖ := by rw [← this]
        _ ≤ _ := norm_sub_le _ _
    have h11 : ‖H d‖ ≤ 1 / 2 * ‖d‖ := (hβ d hdD).trans
      (mul_le_mul_of_nonneg_right hβ2 (norm_nonneg _))
    linarith
  rw [hV]
  linarith

/-- **The radial change of sections has a bounded inverse** (tex 4798): on the section `φ = 1` -/
theorem dist_le_of_radial {φ : E →ₗ[ℝ] ℝ} {Cφ : ℝ} (hφ : ∀ v, |φ v| ≤ Cφ * ‖v‖) {V₁ V₂ : E}
    (h₁ : φ V₁ = 1) (h₂ : φ V₂ = 1) {ω₁ ω₂ : ℝ} (ho₁ : 0 < ω₁) (_ho₂ : 0 < ω₂) :
    ‖V₁ - V₂‖ ≤ ω₁ * (1 + Cφ * ‖V₂‖) * ‖ω₁⁻¹ • V₁ - ω₂⁻¹ • V₂‖ := by
  set R := ω₁⁻¹ • V₁ - ω₂⁻¹ • V₂ with hR
  have h3 : φ R = ω₁⁻¹ - ω₂⁻¹ := by
    rw [hR, map_sub, map_smul, map_smul, h₁, h₂, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  have h4 : V₁ - V₂ = ω₁ • R - (ω₁ * φ R) • V₂ := by
    rw [h3, hR, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ ho₁.ne', mul_sub,
      mul_inv_cancel₀ ho₁.ne', one_smul, sub_smul, one_smul]
    abel
  calc ‖V₁ - V₂‖ ≤ ‖ω₁ • R‖ + ‖(ω₁ * φ R) • V₂‖ := by
        conv_lhs => rw [h4]
        exact norm_sub_le _ _
    _ = ω₁ * ‖R‖ + ω₁ * |φ R| * ‖V₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos ho₁]
    _ ≤ ω₁ * ‖R‖ + ω₁ * (Cφ * ‖R‖) * ‖V₂‖ := by
        gcongr
        exact hφ R
    _ = _ := by ring

end Sat13Rel
end RationalBilliards
