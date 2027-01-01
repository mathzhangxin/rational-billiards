/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.CommonDepth
import RationalBilliards.Sec08_Matching.ChartInterface

/-!
# The configuration of Lemma 8.4 from the flags at the two ends

Tex 1940–1968 and 3152–3211 (Lemma 8.4, "Depth comparison"): the planes at the two ends are
`G ⊂ F = G ⊕ ℝ l` and `G' ⊂ F' = G' ⊕ ℝ l'` with unit vectors `l ⟂ G`, `l' ⟂ G'` ("the orthogonal
representative in `F`", tex 1946–1947), and `b = dist(T q, T G + L)`, `b' = dist(T q', T G' + L')`
for unit representatives of the quotients; from bounds on these planes the hypotheses of Lemma 8.4
follow.
-/

open Metric Matrix MeasureTheory Set
open scoped Pointwise ENNReal

namespace RationalBilliards
namespace Sat11Depth

open StageChartsV2

section Abstract

variable {E₀ : Type} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- the class of a vector of `F = G ⊕ ℝ l` in `F/G`, by the orthogonal representative -/
lemma sub_mem_of_line {G : Submodule ℝ E₀} {l : E₀} (hl : ‖l‖ = 1) (hlG : ∀ g ∈ G, ⟪l, g⟫ = 0)
    {u : E₀} (hu : u ∈ G ⊔ Submodule.span ℝ {l}) : u - ⟪l, u⟫ • l ∈ G := by
  obtain ⟨g, hg, w, hw, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  rw [inner_add_right, hlG g hg, inner_smul_right, real_inner_self_eq_norm_sq, hl]
  simpa using hg

/-- the distance to `G` on `F` -/
lemma infDist_line {G : Submodule ℝ E₀} {l : E₀} (hl : ‖l‖ = 1) (hlG : ∀ g ∈ G, ⟪l, g⟫ = 0)
    {u : E₀} (hu : u ∈ G ⊔ Submodule.span ℝ {l}) : infDist u (G : Set E₀) = |⟪l, u⟫| := by
  apply le_antisymm
  · refine (infDist_le_dist_of_mem (sub_mem_of_line hl hlG hu)).trans ?_
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, hl, mul_one, Real.norm_eq_abs]
  · refine (le_infDist ⟨0, G.zero_mem⟩).2 fun g hg => ?_
    have h1 : ⟪l, u⟫ = ⟪l, u - g⟫ := by rw [inner_sub_right, hlG g hg, sub_zero]
    rw [h1, dist_eq_norm]
    calc |⟪l, u - g⟫| ≤ ‖l‖ * ‖u - g‖ := abs_real_inner_le_norm _ _
      _ = ‖u - g‖ := by rw [hl, one_mul]

/-- the distance to a subspace scales, modulo the subspace -/
lemma infDist_smul_add {A : Submodule ℝ E} {a : E} (ha : a ∈ A) (c : ℝ) (v : E) :
    infDist (a + c • v) (A : Set E) = |c| * infDist v (A : Set E) := by
  have h0 : infDist (a + c • v) (A : Set E) = infDist (c • v) (A : Set E) := by
    have key : ∀ (b w : E), b ∈ A → infDist (b + w) (A : Set E) ≤ infDist w (A : Set E) := by
      intro b w hb
      refine (le_infDist ⟨0, A.zero_mem⟩).2 fun x hx => ?_
      refine (infDist_le_dist_of_mem (A.add_mem hb hx)).trans_eq ?_
      rw [dist_add_left]
    refine le_antisymm (key a _ ha) ?_
    have := key (-a) (a + c • v) (A.neg_mem ha)
    rwa [neg_add_cancel_left] at this
  rw [h0]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, abs_zero, zero_mul]
    exact infDist_zero_of_mem A.zero_mem
  · have h1 := infDist_smul₀ c (A : Set E) v
    have h2 : c • (A : Set E) = (A : Set E) := by
      ext x
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc]
      exact ⟨fun h => by simpa [smul_smul, hc] using A.smul_mem c h, fun h => A.smul_mem _ h⟩
    rwa [h2, Real.norm_eq_abs] at h1

/-- the quotient depth `b = dist(T q, T G + L)` ((eq:bj), tex 1948–1957) -/
noncomputable def bq (T : E₀ →L[ℝ] E) (G : Submodule ℝ E₀) (L : Submodule ℝ E) (q : E₀) : ℝ :=
  infDist (T q) ((G.map (T : E₀ →ₗ[ℝ] E) ⊔ L : Submodule ℝ E) : Set E)

/-- **The bounds used in the depth comparison** (tex 3154–3170), for the planes `G ⊂ F = G ⊕ ℝ l`,
`G' ⊂ F' = G' ⊕ ℝ l'` at the two ends, the transport `T`, the unit quotient `q` and the terminal
lines `L, L'`. -/
structure DepthLow (T : E₀ →L[ℝ] E) (G G' : Submodule ℝ E₀) (l l' : E₀) (L L' : Submodule ℝ E)
    (q : E₀) (Cq : ℝ) where
  /-- (D) the correction `H_*` (tex 3155–3156) -/
  H : E₀ →L[ℝ] E₀
  δ : ℝ
  γ : ℝ
  Cp : ℝ
  ε : ℝ
  κ : ℝ
  /-- (D) "`F' = (I + H_*) F` for the graph over `F`" (tex 3155) -/
  hFH : G' ⊔ Submodule.span ℝ {l'} =
    (G ⊔ Submodule.span ℝ {l}).map ((ContinuousLinearMap.id ℝ E₀ + H : E₀ →L[ℝ] E₀) : E₀ →ₗ[ℝ] E₀)
  /-- (G) `‖H_*‖ ≪ c d b_j` (tex 3156) -/
  hH : ‖H‖ ≤ δ
  /-- (G) the initial `G` patches are small (tex 3180) -/
  hG₀ : SubspaceNear G G' δ
  hG₀' : SubspaceNear G' G δ
  /-- (G) the second rows of the two ends are in a small common row patch (tex 3176, 3207–3209) -/
  hL : SubspaceNear L L' δ
  hL' : SubspaceNear L' L δ
  /-- (G) `γ = b_j ‖T⁻¹|_{G_Y}‖` (tex 3159; eq:FYGY) -/
  hγ0 : 0 ≤ γ
  hγ : ∀ g ∈ G, bq T G L q * ‖g‖ ≤ γ * ‖T g‖
  /-- (G) `‖p‖` is bounded on retained sources, `p = T q_j/b_j` (tex 3162–3163) -/
  hTq : ‖T q‖ ≤ Cp * bq T G L q
  /-- (G) `‖T‖ ≪ d⁻¹` and `‖H_*‖ ≪ c d b_j` (tex 3156, 3188) -/
  hTH : ‖T‖ * ‖H‖ ≤ Cp * bq T G L q
  /-- (G) `e = T H_* q_j/b_j` has distance `O(cσ)` to `L` (tex 3192–3195) -/
  hε : infDist (T (H q)) (L : Set E) ≤ ε * bq T G L q
  /-- (G) the angle of `G_Y` with `L` (tex 3163–3165) -/
  hκ0 : 0 ≤ κ
  hangle : ∀ u ∈ G.map (T : E₀ →ₗ[ℝ] E), ∀ w ∈ L, ‖u‖ + ‖w‖ ≤ κ * ‖u + w‖
  /-- (C) the patches are small relative to `C_q, C_p, κ`, and the visit is late (tex 3180,
  3207–3211) -/
  hsm : 6 * Cq * δ + 2 * ε +
    8 * (κ + 1) * (Cp * (1 + Cq)) * (2 * (γ * (Cp * (5 + 4 * Cq))) + δ) ≤ 1 / 2

/-- **The configuration of Lemma 8.4** from the flags and the bounds: every field of `DepthPre` -/
theorem exists_depthPre {T : E₀ →L[ℝ] E} {G G' : Submodule ℝ E₀} {l l' : E₀} {L L' : Submodule ℝ E}
    {q q' : E₀} {Cq : ℝ} (D : DepthLow T G G' l l' L L' q Cq)
    (hl : ‖l‖ = 1) (hlG : ∀ g ∈ G, ⟪l, g⟫ = 0) (hl' : ‖l'‖ = 1) (hlG' : ∀ g ∈ G', ⟪l', g⟫ = 0)
    (hq : q ∈ G ⊔ Submodule.span ℝ {l}) (hq1 : ⟪l, q⟫ = 1)
    (hq' : q' ∈ G' ⊔ Submodule.span ℝ {l'}) (hq1' : ⟪l', q'⟫ = 1)
    (hCq : ‖q‖ ≤ Cq) (hb : 0 < bq T G L q) :
    ∃ c : DepthPre E₀ E, c.Cq = Cq ∧ c.q = q ∧ c.b = bq T G L q ∧ c.b' = bq T G' L' q' := by
  set b := bq T G L q with hbdef
  set R : E₀ →L[ℝ] E₀ := ContinuousLinearMap.id ℝ E₀ + D.H with hR
  have hRa : ∀ u, R u = u + D.H u := fun u => rfl
  -- signs
  have hdq : infDist q (G : Set E₀) = 1 := by rw [infDist_line hl hlG hq, hq1, abs_one]
  have hCq1 : 1 ≤ Cq := by
    refine le_trans ?_ hCq
    calc (1 : ℝ) = |⟪l, q⟫| := by rw [hq1, abs_one]
      _ ≤ ‖l‖ * ‖q‖ := abs_real_inner_le_norm _ _
      _ = ‖q‖ := by rw [hl, one_mul]
  have hδ0 : 0 ≤ D.δ := (norm_nonneg _).trans D.hH
  have hCp1 : 1 ≤ D.Cp := by
    have h1 : b ≤ ‖T q‖ := by
      rw [hbdef, bq]
      refine (infDist_le_dist_of_mem (Submodule.zero_mem _)).trans_eq ?_
      rw [dist_zero_right]
    have h2 := h1.trans D.hTq
    by_contra h3
    push Not at h3
    nlinarith
  have hε0 : 0 ≤ D.ε := by
    have h1 := infDist_nonneg.trans D.hε
    by_contra h3
    push Not at h3
    nlinarith
  set η := D.γ * (D.Cp * (5 + 4 * Cq)) with hη
  have hη0 : 0 ≤ η := by have := D.hγ0; positivity
  have hsm := D.hsm
  rw [← hη] at hsm
  have hP1 : 1 ≤ D.Cp * (1 + Cq) := by nlinarith
  have hκ0 := D.hκ0
  have hX : 0 ≤ (D.κ + 1) * (2 * η + D.δ) := by positivity
  have hX2 : (D.κ + 1) * (2 * η + D.δ) ≤
      (D.κ + 1) * (D.Cp * (1 + Cq)) * (2 * η + D.δ) := by nlinarith
  have hCδ : 0 ≤ Cq * D.δ := by positivity
  have hX3 : (D.κ + 1) * (2 * η + D.δ) ≤ 1 / 16 := by nlinarith
  have hη1 : 2 * η + D.δ ≤ 1 / 16 := by nlinarith
  have hη2 : η ≤ 1 / 32 := by linarith
  have hη3 : η / (1 - η) ≤ 2 * η := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hCδ2 : 12 * (Cq * D.δ) ≤ 1 := by nlinarith
  -- the partner quotient
  have hRq : R q ∈ G' ⊔ Submodule.span ℝ {l'} := by
    rw [D.hFH]; exact Submodule.mem_map_of_mem hq
  have hHq : ‖D.H q‖ ≤ Cq * D.δ :=
    (D.H.le_opNorm q).trans (by
      rw [mul_comm]; exact mul_le_mul hCq D.hH (norm_nonneg _) (by linarith))
  have hRqn : ‖R q‖ ≤ 2 * Cq := by
    rw [hRa]; exact (norm_add_le _ _).trans (by linarith)
  have hs : 1 / 2 ≤ |⟪l', R q⟫| := by
    rw [← infDist_line hl' hlG' hRq]
    refine (le_infDist ⟨0, G'.zero_mem⟩).2 fun g' hg' => ?_
    obtain ⟨g, hg, hgg⟩ := D.hG₀' g' hg'
    have h1 : (1 : ℝ) ≤ ‖q - g‖ := by
      rw [← hdq, ← dist_eq_norm]; exact infDist_le_dist_of_mem hg
    have h2 : q - g = (R q - g') - D.H q + (g' - g) := by rw [hRa]; abel
    have h3 : ‖q - g‖ ≤ ‖R q - g'‖ + ‖D.H q‖ + ‖g' - g‖ := by
      rw [h2]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have h4 : ‖g'‖ ≤ ‖R q - g'‖ + ‖R q‖ := by
      have : g' = R q - (R q - g') := by abel
      calc ‖g'‖ = ‖R q - (R q - g')‖ := by rw [← this]
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
    rw [dist_eq_norm]
    have h5 := mul_le_mul_of_nonneg_left h4 hδ0
    have h6 := mul_le_mul_of_nonneg_left hRqn hδ0
    have h7 : D.δ ≤ 1 / 12 := by nlinarith
    nlinarith [norm_nonneg (R q - g')]
  set s := ⟪l', R q⟫ with hsdef
  have hs0 : s ≠ 0 := by intro h; rw [h, abs_zero] at hs; linarith
  -- the functional `ℓ`
  let lam : E₀ →L[ℝ] ℝ := (-s⁻¹) • ((innerSL ℝ l').comp R)
  have hlam : ∀ u, lam u = -s⁻¹ * ⟪l', R u⟫ := fun u => rfl
  have hR2 : ‖R‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖ContinuousLinearMap.id ℝ E₀‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have := D.hH
    linarith
  have hlamn : ‖lam‖ ≤ 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
    rw [hlam, norm_mul, norm_neg, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |⟪l', R u⟫| ≤ 2 * ‖u‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hl', one_mul]
      exact (R.le_opNorm u).trans (mul_le_mul_of_nonneg_right hR2 (norm_nonneg _))
    have h2 : |s|⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc |s|⁻¹ * |⟪l', R u⟫| ≤ 2 * (2 * ‖u‖) :=
          mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
      _ = 4 * ‖u‖ := by ring
  have hzero : ∀ x ∈ G' ⊔ Submodule.span ℝ {l'}, ⟪l', x⟫ = 0 → x ∈ G' := fun x hx h0 => by
    have := sub_mem_of_line hl' hlG' hx
    rwa [h0, zero_smul, sub_zero] at this
  -- the norm of `T (I + H) q`
  have hTRq : ‖T (R q)‖ ≤ D.Cp * (1 + Cq) * b := by
    have h1 : ‖T (D.H q)‖ ≤ D.Cp * b * Cq := by
      calc ‖T (D.H q)‖ ≤ ‖T‖ * (‖D.H‖ * ‖q‖) :=
            (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (D.H.le_opNorm q) (norm_nonneg _))
        _ = ‖T‖ * ‖D.H‖ * ‖q‖ := by ring
        _ ≤ _ := mul_le_mul D.hTH hCq (norm_nonneg _) (by positivity)
    rw [hRa, map_add]
    refine (norm_add_le _ _).trans ((add_le_add D.hTq h1).trans_eq (by ring))
  refine ⟨{ T := T, H := D.H, lam := lam, q := q, G := G, G' := G', LL := L, LL' := L'
            b := b, b' := bq T G' L' q', hbpos := hb, hq := hdq, hb := rfl
            hb' := ?_, hG' := ?_, γ := D.γ, η := η, hγ := D.hγ, hη := ?_, hη0 := hη0
            hη1 := by linarith
            Cq := Cq, Cp := D.Cp * (1 + Cq), g₀ := D.δ, gL := D.δ, ε := D.ε, κ := D.κ
            hg₀ := hδ0, hgL := hδ0, hκ0 := D.hκ0, hCp := hTRq, hε := D.hε
            hG₀ := D.hG₀, hG₀' := D.hG₀', hL := D.hL, hL' := D.hL', hangle := D.hangle
            hsmall₁ := ?_, hsmall₂ := ?_, hsmall := ?_ }, rfl, rfl, rfl, rfl⟩
  · -- the exact ratio
    change infDist (T (R q)) _ = _ * infDist (R q) _
    rw [infDist_line hl' hlG' hRq]
    have h1 := sub_mem_of_line hl' hlG' hRq
    have h2 := sub_mem_of_line hl' hlG' hq'
    rw [hq1', one_smul] at h2
    have h3 : R q - s • q' ∈ G' := by
      have := G'.sub_mem h1 (G'.smul_mem s h2)
      have e : R q - ⟪l', R q⟫ • l' - s • (q' - l') = R q - s • q' := by
        rw [smul_sub, ← hsdef]; abel
      rwa [e] at this
    have h4 : T (R q) = T (R q - s • q') + s • T q' := by
      rw [map_sub, map_smul]; abel
    have h5 : T (R q - s • q') ∈ G'.map (T : E₀ →ₗ[ℝ] E) ⊔ L' :=
      Submodule.mem_sup_left (Submodule.mem_map.2 ⟨_, h3, rfl⟩)
    rw [h4, infDist_smul_add h5, mul_comm]
    rfl
  · intro x
    constructor
    · intro hx
      have h1 : x ∈ (G ⊔ Submodule.span ℝ {l}).map (R : E₀ →ₗ[ℝ] E₀) := by
        rw [← D.hFH]; exact Submodule.mem_sup_left hx
      obtain ⟨u, hu, hux⟩ := Submodule.mem_map.1 h1
      have hux' : R u = x := hux
      -- `u = g + c q`
      have h2 := sub_mem_of_line hl hlG hu
      have h3 := sub_mem_of_line hl hlG hq
      rw [hq1, one_smul] at h3
      set c := ⟪l, u⟫ with hc
      have h4 : u - c • q ∈ G := by
        have := G.sub_mem h2 (G.smul_mem c h3)
        have e : u - c • l - c • (q - l) = u - c • q := by rw [smul_sub]; abel
        rwa [e] at this
      have h5 : lam (u - c • q) = c := by
        rw [hlam, map_sub, map_smul, hux', inner_sub_right, hlG' x hx, inner_smul_right, ← hsdef]
        field_simp
        ring
      refine ⟨u - c • q, h4, ?_⟩
      rw [h5, sub_add_cancel, ← hRa, hux']
    · rintro ⟨g, hg, rfl⟩
      rw [← hRa]
      refine hzero _ ?_ ?_
      · rw [D.hFH]
        exact Submodule.mem_map_of_mem (Submodule.add_mem _ (Submodule.mem_sup_left hg)
          (Submodule.smul_mem _ _ hq))
      · rw [map_add, map_smul, inner_add_right, inner_smul_right, ← hsdef, hlam]
        field_simp
        ring
  · rw [div_le_iff₀ hb]
    have h1 : ‖lam‖ * ‖T (q + D.H q)‖ ≤ 4 * (D.Cp * (1 + Cq) * b) :=
      mul_le_mul hlamn hTRq (norm_nonneg _) (by norm_num)
    calc _ ≤ D.γ * (D.Cp * b + 4 * (D.Cp * (1 + Cq) * b)) :=
          mul_le_mul_of_nonneg_left (add_le_add D.hTH h1) D.hγ0
      _ = η * b := by rw [hη]; ring
  · have : (D.κ + 1) * (η / (1 - η) + D.δ) ≤ (D.κ + 1) * (2 * η + D.δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  · have := D.hH
    have h1 : Cq * (‖D.H‖ + 2 * D.δ) ≤ Cq * (3 * D.δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  · have h0 := D.hH
    have h1 : Cq * (2 * D.δ + ‖D.H‖) ≤ Cq * (3 * D.δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : 4 * D.κ * (D.Cp * (1 + Cq)) * (η / (1 - η) + D.δ) ≤
        4 * (D.κ + 1) * (D.Cp * (1 + Cq)) * (2 * η + D.δ) := by
      refine mul_le_mul ?_ (by linarith) ?_ (by positivity)
      · exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      · have : 0 ≤ η / (1 - η) := div_nonneg hη0 (by linarith)
        linarith
    linarith

/-- the configuration at the visit `0`, where the depth is `0` at both ends -/
theorem exists_depthPre_zero {G : Submodule ℝ E₀} {l : E₀} (hl : ‖l‖ = 1)
    (hlG : ∀ g ∈ G, ⟪l, g⟫ = 0) :
    ∃ c : DepthPre E₀ E₀, ‖c.q‖ ≤ c.Cq ∧ c.b = 1 ∧ c.b' = 1 := by
  have h1 : infDist l (G : Set E₀) = 1 := by
    rw [infDist_line hl hlG (Submodule.mem_sup_right (Submodule.mem_span_singleton_self l)),
      real_inner_self_eq_norm_sq, hl]
    norm_num
  have h2 : G.map ((ContinuousLinearMap.id ℝ E₀ : E₀ →L[ℝ] E₀) : E₀ →ₗ[ℝ] E₀) ⊔ ⊥ = G := by
    rw [sup_bot_eq]; exact Submodule.map_id G
  have h3 : SubspaceNear G G 0 := fun a ha => ⟨a, ha, by simp⟩
  have h4 : SubspaceNear (⊥ : Submodule ℝ E₀) ⊥ 0 := subspaceNear_bot _ _
  refine ⟨{ T := ContinuousLinearMap.id ℝ E₀, H := 0, lam := 0, q := l, G := G, G' := G
            LL := ⊥, LL' := ⊥, b := 1, b' := 1, hbpos := one_pos, hq := h1
            hb := by rw [h2]; exact h1
            hb' := by simp only [h2]; simp
            hG' := fun x => ⟨fun hx => ⟨x, hx, by simp⟩, by rintro ⟨g, hg, rfl⟩; simpa using hg⟩
            γ := 1, η := 0, hγ := fun g _ => by simp
            hη := by simp
            hη0 := le_rfl, hη1 := one_pos, Cq := 1, Cp := 1, g₀ := 0, gL := 0, ε := 0, κ := 1
            hg₀ := le_rfl, hgL := le_rfl, hκ0 := zero_le_one
            hCp := by simp [hl]
            hε := by simp
            hG₀ := h3, hG₀' := h3, hL := h4, hL' := h4
            hangle := fun u _ w hw => by rw [(Submodule.mem_bot ℝ).1 hw]; simp
            hsmall₁ := by norm_num, hsmall₂ := by norm_num, hsmall := by norm_num },
    hl.le, rfl, rfl⟩

end Abstract

/-! ## The configuration on a patch from the flat line data of the stage -/

section Patch

open Sat8Depth StratumDisc StratumSkel DiscreteLoss ProbabilityTheory

variable {X 𝒜g : Type} [MeasurableSpace X] [MeasurableSpace 𝒜g] {n : ℕ}

/-- the coordinate space with its Euclidean norm ("choose a flat Euclidean norm on `F/G` by the
orthogonal representative in `F`", tex 1945–1947) -/
abbrev EN (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- a matrix as an operator of the Euclidean spaces -/
noncomputable def TE (M : Matrix (Fin n) (Fin n) ℝ) : EN n →L[ℝ] EN n :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

/-- a subspace of coordinate vectors in the Euclidean space -/
noncomputable def SE (U : Submodule ℝ (Fin n → ℝ)) : Submodule ℝ (EN n) :=
  U.map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap

lemma mem_SE {U : Submodule ℝ (Fin n → ℝ)} {u : Fin n → ℝ} (hu : u ∈ U) :
    (WithLp.toLp 2 u : EN n) ∈ SE U := Submodule.mem_map.2 ⟨u, hu, rfl⟩

lemma inner_toLp (u w : Fin n → ℝ) :
    inner ℝ (WithLp.toLp 2 u : EN n) (WithLp.toLp 2 w) = u ⬝ᵥ w := by
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

variable (L : FlatLineIn X 𝒜g n)

/-- **the earlier unit quotient `q_j`**: "the multiple of the pullback of the chosen terminal
orthogonal representative whose earlier quotient is `v_j`" (tex 1962–1965): the transported
representative `L.v`, divided by its component along the unit vector of `F_j ∩ G_j^⊥` -/
noncomputable def qE (j : ℕ) (ω : X) : EN n :=
  WithLp.toLp 2 ((L.ln (L.lbl j ω) ⬝ᵥ L.v j ω)⁻¹ • L.v j ω)

/-- the terminal line `L = ℝ πY₂` (tex 3154) -/
noncomputable def LE (y : Fin n → ℝ) : Submodule ℝ (EN n) := Submodule.span ℝ {WithLp.toLp 2 y}

/-- `G_j`, for the label at the visit -/
noncomputable def GE (j : ℕ) (ω : X) : Submodule ℝ (EN n) := SE (L.Gp (L.lbl j ω))

/-- the unit vector of `F_j ∩ G_j^⊥` -/
noncomputable def lE (j : ℕ) (ω : X) : EN n := WithLp.toLp 2 (L.ln (L.lbl j ω))

variable {L}

lemma norm_lE {j : ℕ} {ω : X} (h : ω ∈ L.H j) : ‖lE L j ω‖ = 1 := by
  have h1 : ‖lE L j ω‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, lE, inner_toLp, L.hln1 j ω h]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

lemma lE_GE {j : ℕ} {ω : X} (h : ω ∈ L.H j) : ∀ g ∈ GE L j ω, inner ℝ (lE L j ω) g = 0 := by
  rintro _ ⟨u, hu, rfl⟩
  exact (inner_toLp _ _).trans (L.hlnG j ω h u hu)

lemma qE_mem {j : ℕ} {ω : X} (h : ω ∈ L.H j) :
    qE L j ω ∈ GE L j ω ⊔ Submodule.span ℝ {lE L j ω} := by
  obtain ⟨u, hu, w, hw, e⟩ := Submodule.mem_sup.1 (L.hlnF j ω h (L.hvF j ω h))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have h1 : (WithLp.toLp 2 (L.v j ω) : EN n) ∈ GE L j ω ⊔ Submodule.span ℝ {lE L j ω} := by
    rw [← e]
    exact Submodule.add_mem_sup (mem_SE hu) (Submodule.mem_span_singleton.2 ⟨c, rfl⟩)
  exact Submodule.smul_mem _ (L.ln (L.lbl j ω) ⬝ᵥ L.v j ω)⁻¹ h1

lemma lE_qE {j : ℕ} {ω : X} (h : ω ∈ L.H j) : inner ℝ (lE L j ω) (qE L j ω) = 1 := by
  rw [lE, qE, inner_toLp, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (L.dot_ne_zero h)]

end Patch

end Sat11Depth
end RationalBilliards
