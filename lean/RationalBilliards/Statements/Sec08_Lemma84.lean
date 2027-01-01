/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.DepthComparison
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Lemma 8.4 (Depth comparison) in one statement

`lemma_8_4` (tex 3157–3211): the comparison of the depths `b_j` and `b_j'` of a source and its
partner, for the planes, rows and the matrix of Section 8.4, with the bounds of a retained source as
the only hypotheses.  The auxiliary facts of the proof (the functional `ℓ` with
`(I + H_*)⁻¹ G' = {g + ℓ(g) q_j}`, the bound of `e`, and `gap(T_a G', G_Y) ≪ γ`) are derived.

No `sorry`, no axiom.
-/

open Metric Set
open scoped Pointwise

namespace RationalBilliards
namespace Sat21

section Depth84

variable {E₀ E : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- (D) `b = ‖T : F/G → (T F + L)/(T G + L)‖` for a line `F/G`, with the Euclidean quotient norms
(tex 1941–1968): the ratio of the quotient norms of `T v` and `v`, the same for all `v ∈ F`.  At the
terminal end the quotient is that of `F̄/Ḡ` in `(πY₂)^⊥/ℝπY₂`, `L = ℝπY₂`. -/
def IsDepth (T : E₀ →L[ℝ] E) (F G : Submodule ℝ E₀) (L : Submodule ℝ E) (b : ℝ) : Prop :=
  ∀ v ∈ F, infDist (T v) ((G.map (T : E₀ →ₗ[ℝ] E) ⊔ L : Submodule ℝ E) : Set E) =
    b * infDist v (G : Set E₀)

omit [FiniteDimensional ℝ E₀] in
/-- the distance to a subspace is homogeneous -/
lemma infDist_smul_sub (G : Submodule ℝ E₀) (t : ℝ) (v : E₀) :
    infDist (t • v) (G : Set E₀) = |t| * infDist v (G : Set E₀) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zero_smul, abs_zero, zero_mul]; exact infDist_zero_of_mem G.zero_mem
  · have h := infDist_smul₀ t (G : Set E₀) v
    have e : t • (G : Set E₀) = G := by
      ext x
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht]
      exact ⟨fun h => by simpa [smul_smul, ht] using G.smul_mem t h, fun h => G.smul_mem _ h⟩
    rwa [e, Real.norm_eq_abs] at h

/-- **"`(I + H_*)⁻¹ G'` consists of the vectors `g + ℓ(g) q_j` for `g ∈ G`, with `ℓ` a bounded
linear functional, by uniform transversality"** (tex 3178–3180) -/
theorem exists_functional {G G' F : Submodule ℝ E₀} {q : E₀} (H : E₀ →L[ℝ] E₀)
    (hF : ∀ v ∈ F, ∃ g ∈ G, ∃ t : ℝ, v = g + t • q)
    (hq : infDist q (G : Set E₀) = 1)
    (hG' : ∀ v ∈ G', ∃ u ∈ F, v = u + H u) (hdim : Module.finrank ℝ G' = Module.finrank ℝ G)
    {M g₀ : ℝ} (hM : 1 ≤ M) (hqM : ‖q‖ ≤ M) (hg₀ : 0 ≤ g₀) (hnear : SubspaceNear G' G g₀)
    (hsmall : ‖H‖ + g₀ * (1 + ‖H‖) ≤ 1 / (4 * M)) :
    ∃ lam : E₀ →L[ℝ] ℝ, ‖lam‖ ≤ 1 ∧
      ∀ x, x ∈ G' ↔ ∃ g ∈ G, x = (g + lam g • q) + H (g + lam g • q) := by
  have hM0 : 0 < M := by linarith
  have hH0 : 0 ≤ ‖H‖ := norm_nonneg H
  set κ := ‖H‖ + g₀ * (1 + ‖H‖) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκM : κ * M ≤ 1 / 4 := by
    calc κ * M ≤ 1 / (4 * M) * M := mul_le_mul_of_nonneg_right hsmall hM0.le
      _ = 1 / 4 := by field_simp
  have hκ1 : κ ≤ 1 / 4 := by nlinarith
  -- the coefficient of `q` is small
  have key : ∀ g ∈ G, ∀ t : ℝ, (g + t • q) + H (g + t • q) ∈ G' → |t| ≤ 1 / 2 * ‖g‖ := by
    intro g hg t hv
    set v := g + t • q with hvdef
    have h1 : infDist v (G : Set E₀) = |t| := by
      have h2 := abs_infDist_add_sub_le G (t • q) g
      rw [infDist_zero_of_mem hg] at h2
      have h3 := abs_nonpos_iff.1 h2
      rw [hvdef, add_comm, sub_eq_zero.1 h3, infDist_smul_sub, hq, mul_one]
    obtain ⟨a, ha, hva⟩ := hnear _ hv
    have h4 : infDist (v + H v) (G : Set E₀) ≤ g₀ * ‖v + H v‖ := by
      refine (infDist_le_dist_of_mem ha).trans ?_
      rwa [dist_eq_norm]
    have h5 := abs_le.1 (abs_infDist_add_sub_le G v (H v))
    have h6 : infDist (H v) (G : Set E₀) ≤ ‖H‖ * ‖v‖ := by
      refine (infDist_le_dist_of_mem G.zero_mem).trans ?_
      rw [dist_zero_right]; exact H.le_opNorm v
    have h7 : ‖v + H v‖ ≤ (1 + ‖H‖) * ‖v‖ := by
      refine (norm_add_le _ _).trans ?_
      linarith [H.le_opNorm v]
    have h8 : |t| ≤ κ * ‖v‖ := by
      have := mul_le_mul_of_nonneg_left h7 hg₀
      rw [← h1, hκ]; nlinarith [h5.1]
    have h9 : ‖v‖ ≤ ‖g‖ + |t| * M := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
    have h10 : |t| ≤ κ * ‖g‖ + κ * M * |t| := by nlinarith
    have := abs_nonneg t
    nlinarith [norm_nonneg g]
  -- the map `G' → G`
  have hq0 : ∀ g ∈ G, ∀ t : ℝ, g + t • q = 0 → t = 0 := by
    intro g hg t h0
    have h1 : t • q = -g := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
    have h2 := infDist_smul_sub G t q
    rw [h1, infDist_zero_of_mem (G.neg_mem hg), hq, mul_one] at h2
    exact abs_eq_zero.1 h2.symm
  have hinj : ∀ v : E₀, v + H v = 0 → v = 0 := by
    intro v hv
    have h1 : ‖v‖ ≤ ‖H‖ * ‖v‖ := by
      have : v = -H v := eq_neg_of_add_eq_zero_left hv
      calc ‖v‖ = ‖H v‖ := by conv_lhs => rw [this, norm_neg]
        _ ≤ _ := H.le_opNorm v
    have h2 : ‖H‖ ≤ 1 / 4 := by nlinarith [mul_nonneg hg₀ (by positivity : 0 ≤ 1 + ‖H‖)]
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v])
  -- the graph as a linear map on `G × ℝ`
  let Ψ : (G × ℝ) →ₗ[ℝ] E₀ :=
    (LinearMap.id + (H : E₀ →ₗ[ℝ] E₀)) ∘ₗ (G.subtype.coprod (LinearMap.toSpanSingleton ℝ E₀ q))
  have hΨ : ∀ g t, Ψ (g, t) = ((g : E₀) + t • q) + H ((g : E₀) + t • q) := fun g t => rfl
  have hΨi : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨g, t⟩ h0
    have h1 := hinj _ ((hΨ g t).symm.trans h0)
    have h2 := hq0 g g.2 t h1
    rw [h2, zero_smul, add_zero] at h1
    exact Prod.ext (Subtype.ext h1) h2
  let R : Submodule ℝ (G × ℝ) := G'.comap Ψ
  have hRmap : R.map Ψ = G' := by
    refine Submodule.map_comap_eq_self fun v hv => ?_
    obtain ⟨u, hu, rfl⟩ := hG' v hv
    obtain ⟨g, hg, t, rfl⟩ := hF u hu
    exact ⟨(⟨g, hg⟩, t), hΨ _ _⟩
  have hRdim : Module.finrank ℝ R = Module.finrank ℝ G := by
    rw [← hdim, ← hRmap]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Ψ hΨi R))
  let pr : R →ₗ[ℝ] G := (LinearMap.fst ℝ G ℝ) ∘ₗ R.subtype
  have hpri : Function.Injective pr := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨g, t⟩, hr⟩ h0
    have hg0 : g = 0 := h0
    have h1 := key g g.2 t ((hΨ g t) ▸ hr)
    rw [hg0, Submodule.coe_zero, norm_zero, mul_zero] at h1
    have h2 : t = 0 := abs_nonpos_iff.1 h1
    exact Subtype.ext (Prod.ext hg0 h2)
  have hprs : Function.Surjective pr :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hRdim).1 hpri
  let ep : R ≃ₗ[ℝ] G := LinearEquiv.ofBijective pr ⟨hpri, hprs⟩
  let l0 : G →ₗ[ℝ] ℝ := (LinearMap.snd ℝ G ℝ) ∘ₗ R.subtype ∘ₗ ep.symm.toLinearMap
  have hl0 : ∀ g : G, Ψ (g, l0 g) ∈ G' := by
    intro g
    have h1 : ((ep.symm g : R) : G × ℝ) = (g, l0 g) :=
      Prod.ext (ep.apply_symm_apply g) rfl
    exact h1 ▸ (ep.symm g).2
  let l1 : G →L[ℝ] ℝ := l0.toContinuousLinearMap
  have hl1 : ‖l1‖ ≤ 1 := by
    refine l1.opNorm_le_bound zero_le_one fun g => ?_
    have h1 := key g g.2 (l0 g) (hΨ g (l0 g) ▸ hl0 g)
    change |l0 g| ≤ 1 * ‖(g : E₀)‖
    linarith [norm_nonneg (g : E₀)]
  refine ⟨l1.comp G.orthogonalProjectionOnto, ?_, fun x => ?_⟩
  · refine (l1.opNorm_comp_le _).trans ?_
    calc _ ≤ 1 * 1 := mul_le_mul hl1 (Submodule.orthogonalProjectionOnto_norm_le G)
          (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · have e : ∀ g : G, (l1.comp G.orthogonalProjectionOnto) (g : E₀) = l0 g := fun g => by
      rw [ContinuousLinearMap.comp_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      rfl
    constructor
    · intro hx
      obtain ⟨u, hu, rfl⟩ := hG' x hx
      obtain ⟨g, hg, t, rfl⟩ := hF u hu
      refine ⟨g, hg, ?_⟩
      have h1 : (⟨(⟨g, hg⟩, t), hx⟩ : R) = ep.symm ⟨g, hg⟩ := by
        rw [LinearEquiv.eq_symm_apply]; rfl
      have h2 : t = l0 ⟨g, hg⟩ := congrArg (fun r : R => (r : G × ℝ).2) h1
      rw [e ⟨g, hg⟩, ← h2]
    · rintro ⟨g, hg, rfl⟩
      rw [e ⟨g, hg⟩]
      exact hl0 ⟨g, hg⟩

/-- `gap(A, B)`, "the norm of the difference of orthogonal projections" (tex 3166–3167) -/
noncomputable def projGap (A B : Submodule ℝ E) : ℝ := ‖A.starProjection - B.starProjection‖

lemma projGap_nonneg (A B : Submodule ℝ E) : 0 ≤ projGap A B := norm_nonneg _

lemma projGap_comm (A B : Submodule ℝ E) : projGap A B = projGap B A := norm_sub_rev _ _

lemma subspaceNear_of_projGap (A B : Submodule ℝ E) : SubspaceNear A B (projGap A B) := fun a ha =>
  ⟨B.starProjection a, Submodule.starProjection_apply_mem B a, by
    have h := (A.starProjection - B.starProjection).le_opNorm a
    change ‖A.starProjection a - B.starProjection a‖ ≤ _ at h
    rwa [Submodule.starProjection_eq_self_iff.2 ha] at h⟩

set_option maxHeartbeats 600000 in
/-- the estimate of Lemma 8.4 with explicit constants -/
theorem depth_bound {M : ℝ} (hM : 1 ≤ M) (T : E₀ →L[ℝ] E) (H : E₀ →L[ℝ] E₀) (x y q : E₀)
    (B F G G' : Submodule ℝ E₀) (L L' : Submodule ℝ E) (d b b' γ c τ Kη : ℝ)
    (hKη : Kη = 2 * M + M ^ 2)
    (hd : 0 < d) (hb : 0 < b) (hγ0 : 0 ≤ γ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hτ : 0 ≤ τ)
    (hsplit : ∀ v, ∃ s t : ℝ, ∃ w ∈ B, v = s • x + t • y + w ∧ |s| ≤ M * ‖v‖ ∧ ‖w‖ ≤ M * ‖v‖)
    (hTx : ‖T x‖ ≤ M * d) (hTy : T y ∈ L) (hTB : ∀ w ∈ B, ‖T w‖ ≤ τ * ‖w‖) (hT : ‖T‖ ≤ M / d)
    (hqF : q ∈ F) (hF : ∀ v ∈ F, ∃ g ∈ G, ∃ t : ℝ, v = g + t • q)
    (hq : infDist q (G : Set E₀) = 1) (hdep : IsDepth T F G L b) (hqM : ‖q‖ ≤ M)
    (hp : ‖T q‖ ≤ M * b) (hγ : ∀ g ∈ G, b * ‖g‖ ≤ γ * ‖T g‖)
    (hangle : ∀ u ∈ G.map (T : E₀ →ₗ[ℝ] E), ∀ l ∈ L, ‖u‖ + ‖l‖ ≤ M * ‖u + l‖)
    (hH : ‖H‖ ≤ c * d * b) (hG'F : G' ≤ F.map (LinearMap.id + (H : E₀ →ₗ[ℝ] E₀)))
    (hdim : Module.finrank ℝ G' = Module.finrank ℝ G)
    (hdep' : IsDepth T (F.map (LinearMap.id + (H : E₀ →ₗ[ℝ] E₀))) G' L' b')
    (d1 : (projGap G' G + ‖H‖ + γ + projGap L' L) * (8 * M) ≤ 1)
    (d2 : (projGap G' G + ‖H‖ + γ + projGap L' L) * (2 * Kη) ≤ 1)
    (d3 : (projGap G' G + ‖H‖ + γ + projGap L' L) * (2 * ((M + 1) * (2 * Kη + 1))) ≤ 1) :
    |b' / b - 1| ≤ 2 * (M * (2 * projGap G' G + ‖H‖) + M ^ 2 * (M + 1) * (c * (d ^ 2 + d * τ)) +
      4 * M * (M + M ^ 2) * (2 * Kη * γ + projGap L' L)) := by
  have hM0 : 0 < M := by linarith
  have hKη0 : 0 < Kη := by rw [hKη]; positivity
  set g₀ := projGap G' G with hg₀
  set gL := projGap L' L with hgL
  set σ := d ^ 2 + d * τ with hσ
  have hg0 : 0 ≤ g₀ := projGap_nonneg _ _
  have hgL0 : 0 ≤ gL := projGap_nonneg _ _
  have hH0 : 0 ≤ ‖H‖ := norm_nonneg H
  have hσ0 : 0 ≤ σ := by positivity
  have hHq : ‖H q‖ ≤ c * d * b * M := (H.le_opNorm q).trans (by gcongr)
  -- the functional `ℓ`
  have hsm : ‖H‖ + g₀ * (1 + ‖H‖) ≤ 1 / (4 * M) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : ‖H‖ ≤ 1 := by nlinarith
    have h2 : g₀ * (1 + ‖H‖) ≤ 2 * g₀ := by nlinarith
    nlinarith
  obtain ⟨lam, hlam, hG'⟩ := exists_functional H hF hq
    (fun v hv => by
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 (hG'F hv)
      exact ⟨u, hu, rfl⟩) hdim hM hqM hg0 (subspaceNear_of_projGap G' G) hsm
  -- the vector `e`
  have he : infDist (T (H q)) (L : Set _) ≤ M ^ 2 * (M + 1) * (c * σ) * b := by
    obtain ⟨s, t, w, hw, hv, hs, hwn⟩ := hsplit (H q)
    have h1 : T (H q) - t • T y = s • T x + T w := by
      rw [hv]; simp only [map_add, map_smul]; abel
    refine (infDist_le_dist_of_mem (L.smul_mem t hTy)).trans ?_
    rw [dist_eq_norm, h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h2 : |s| * ‖T x‖ ≤ (M * (c * d * b * M)) * (M * d) := by
      refine mul_le_mul (hs.trans (by gcongr)) hTx (norm_nonneg _) (by positivity)
    have h3 : ‖T w‖ ≤ τ * (M * (c * d * b * M)) :=
      (hTB w hw).trans (mul_le_mul_of_nonneg_left (hwn.trans (by gcongr)) hτ)
    refine (add_le_add h2 h3).trans ?_
    have h4 : 0 ≤ M ^ 2 * c * b * (d ^ 2 + M * (d * τ)) := by positivity
    have h5 : M ^ 2 * (M + 1) * (c * σ) * b - ((M * (c * d * b * M)) * (M * d) +
        τ * (M * (c * d * b * M))) = M ^ 2 * c * b * (d ^ 2 + M * (d * τ)) := by rw [hσ]; ring
    linarith
  have hTHq : ‖T (H q)‖ ≤ M ^ 2 * b := by
    calc ‖T (H q)‖ ≤ ‖T‖ * ‖H q‖ := T.le_opNorm _
      _ ≤ M / d * (c * d * b * M) := by gcongr
      _ = c * (M ^ 2 * b) := by field_simp
      _ ≤ 1 * (M ^ 2 * b) := by gcongr
      _ = _ := one_mul _
  have hCp : ‖T (q + H q)‖ ≤ (M + M ^ 2) * b := by
    rw [map_add]
    refine (norm_add_le _ _).trans ?_
    linarith
  -- `gap(T G', G_Y) ≪ γ`
  have hη : γ * (‖T‖ * ‖H‖ + ‖lam‖ * ‖T (q + H q)‖) / b ≤ Kη * γ := by
    rw [div_le_iff₀ hb]
    have h1 : ‖T‖ * ‖H‖ ≤ M * b := by
      calc ‖T‖ * ‖H‖ ≤ M / d * (c * d * b) := by gcongr
        _ = c * (M * b) := by field_simp
        _ ≤ 1 * (M * b) := by gcongr
        _ = _ := one_mul _
    have h2 : ‖lam‖ * ‖T (q + H q)‖ ≤ 1 * ((M + M ^ 2) * b) :=
      mul_le_mul hlam hCp (norm_nonneg _) zero_le_one
    calc _ ≤ γ * (M * b + 1 * ((M + M ^ 2) * b)) := by gcongr
      _ = _ := by rw [hKη]; ring
  obtain ⟨n1, n2⟩ := subspaceNear_map_of_graph T H lam q G G' hG' hb hγ hη
  have hη2 : Kη * γ ≤ 1 / 2 := by nlinarith
  have hη0 : 0 ≤ Kη * γ := by positivity
  have n2' := (n2 (by linarith)).mono (g' := 2 * Kη * γ) (by
      have h1 : 0 < 1 - Kη * γ := by linarith
      rw [div_le_iff₀ h1]
      nlinarith [mul_nonneg hη0 (sub_nonneg.2 hη2)])
  have hs1 : (M + 1) * (2 * Kη * γ + gL) ≤ 1 / 2 := by
    have h1 : 2 * Kη * γ + gL ≤ (2 * Kη + 1) * (g₀ + ‖H‖ + γ + gL) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ M + 1)
    linarith
  have hs2 : M * (‖H‖ + 2 * g₀) ≤ 1 / 2 := by nlinarith
  have hqF' : q + H q ∈ F.map (LinearMap.id + (H : E₀ →ₗ[ℝ] E₀)) := ⟨q, hqF, rfl⟩
  have m1 : infDist (T q) ((G.map (T : E₀ →ₗ[ℝ] E) ⊔ L : Submodule ℝ E) : Set E) = b := by
    rw [hdep q hqF, hq, mul_one]
  have m2 := hdep' _ hqF'
  have m3 : SubspaceNear G G' g₀ := by rw [hg₀, projGap_comm]; exact subspaceNear_of_projGap G G'
  have m4 : SubspaceNear L L' gL := by rw [hgL, projGap_comm]; exact subspaceNear_of_projGap L L'
  have m5 : SubspaceNear (G.map (T : E₀ →ₗ[ℝ] E)) (G'.map (T : E₀ →ₗ[ℝ] E)) (2 * Kη * γ) :=
    n1.mono (by linarith)
  have m6 : 0 ≤ 2 * Kη * γ := by positivity
  exact depth_ratio_sub_one_le (T : E₀ →ₗ[ℝ] E) H G G' (G.map (T : E₀ →ₗ[ℝ] E))
    (G'.map (T : E₀ →ₗ[ℝ] E)) L L' q hb hq m1 m2 hg0 m6 hgL0 hM0.le hqM hCp he m3
    (subspaceNear_of_projGap G' G) m5 n2' m4 (subspaceNear_of_projGap L' L) hangle hs1 hs2

/-- the choice of the constants in Lemma 8.4 -/
private lemma depth_arith {M Kη K g₀ h₀ γ e₀ gL β : ℝ} (hM0 : 0 < M) (hKη0 : 0 < Kη)
    (hK : K = 2 * (2 * M + M ^ 2 * (M + 1) + 4 * M * (M + M ^ 2) * (2 * Kη + 1))) (hK0 : 0 < K)
    (hg0 : 0 ≤ g₀) (hH0 : 0 ≤ h₀) (hγ0 : 0 ≤ γ) (he : 0 ≤ e₀) (hgL0 : 0 ≤ gL)
    (h1 : g₀ + h₀ + γ + e₀ + gL ≤ min (1 / (8 * M)) (1 / (2 * Kη)))
    (h2 : g₀ + h₀ + γ + e₀ + gL ≤ min (1 / (2 * ((M + 1) * (2 * Kη + 1)))) (1 / (2 * K)))
    (key : (g₀ + h₀ + γ + gL) * (8 * M) ≤ 1 → (g₀ + h₀ + γ + gL) * (2 * Kη) ≤ 1 →
      (g₀ + h₀ + γ + gL) * (2 * ((M + 1) * (2 * Kη + 1))) ≤ 1 →
      β ≤ 2 * (M * (2 * g₀ + h₀) + M ^ 2 * (M + 1) * e₀ +
        4 * M * (M + M ^ 2) * (2 * Kη * γ + gL))) :
    β ≤ K * (g₀ + h₀ + γ + e₀ + gL) ∧ β ≤ 1 / 2 := by
  set t := g₀ + h₀ + γ + e₀ + gL with ht
  have hle : g₀ + h₀ + γ + gL ≤ t := by linarith
  have d1 := h1.trans (min_le_left _ _)
  have d2 := h1.trans (min_le_right _ _)
  have d3 := h2.trans (min_le_left _ _)
  have d4 := h2.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at d1 d2 d3 d4
  have key' := key ((mul_le_mul_of_nonneg_right hle (by positivity)).trans d1)
    ((mul_le_mul_of_nonneg_right hle (by positivity)).trans d2)
    ((mul_le_mul_of_nonneg_right hle (by positivity)).trans d3)
  have hfin : β ≤ K * t := by
    refine key'.trans ?_
    have q1 : M * (2 * g₀ + h₀) ≤ M * (2 * t) := mul_le_mul_of_nonneg_left (by linarith) hM0.le
    have q2 : M ^ 2 * (M + 1) * e₀ ≤ M ^ 2 * (M + 1) * t :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have q4 : 2 * Kη * γ ≤ 2 * Kη * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have q3 : 4 * M * (M + M ^ 2) * (2 * Kη * γ + gL) ≤
        4 * M * (M + M ^ 2) * ((2 * Kη + 1) * t) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hK]
    linarith
  exact ⟨hfin, hfin.trans (by linarith)⟩

/-- **Lemma 8.4 (Depth comparison)** (tex 3150–3188): "On the retained sources,
`|b_j'/b_j - 1| ≪ gap(G', G) + ‖H_*‖ + γ + cσ + gap(L', L)` […] In particular `b_j' ≍ b_j` on a
fixed small common row patch at late visits."

`E₀`, `E` are the flat charts of `V_a` at the earlier and the terminal end, `T = T_a`, `d = e^{-j}`.

* `x`, `y`, `B`: the rows and the balanced space at the source.  `hsplit`: the splitting
  `V_a = ℝx + ℝy + B` has bounded projections; `hTx`, `hTy`, `hTB`: `T x = d X` with `X` bounded,
  `T y ∈ L = ℝπY₂`, and `τ = ‖T_a|_B‖`; `hT`: "`‖T_a‖ ≪ d⁻¹`" (tex 3185).
* `G ⊂ F = G + ℝq` are the planes at the source, `q = q_j` with `dist(q_j, G) = 1`, `b = b_j`, and
  "`‖p‖ + ‖q_j‖` is bounded on retained sources", `p = T_a q_j / b_j` (`hqM`, `hp`);
* `γ = b_j ‖T_a⁻¹|_{G_Y}‖` (`hγ`), and the angle of `G_Y = T_a G` with `L` is bounded away from zero
  (`hangle`);
* `F' = (I + H_*) F`, `‖H_*‖ ≤ c d b_j`, `c ≤ 1`; `G' ⊂ F'` is a hyperplane, `L' = ℝπY₂'`, and
  `b' = b_j'` is the depth of the partner.

There are `K` and `δ₀ > 0` that depend only on the bound `M` such that the estimate holds with the
constant `K` as soon as the sum on its right side is at most `δ₀`; and then `|b_j'/b_j - 1| ≤ 1/2`.
For `k = 1` one has `G = G' = 0`, and `gap(G', G) = 0`, `γ = 0` are allowed: "with zero for the
terms involving the zero plane". -/
theorem lemma_8_4 {M : ℝ} (hM : 1 ≤ M) : ∃ K δ₀ : ℝ, 0 < K ∧ 0 < δ₀ ∧
    ∀ {n₀ n : ℕ} (T : EuclideanSpace ℝ (Fin n₀) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (H : EuclideanSpace ℝ (Fin n₀) →L[ℝ] EuclideanSpace ℝ (Fin n₀))
      (x y q : EuclideanSpace ℝ (Fin n₀)) (B F G G' : Submodule ℝ (EuclideanSpace ℝ (Fin n₀)))
      (L L' : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (d b b' γ c τ : ℝ),
      0 < d → 0 < b → 0 ≤ γ → 0 ≤ c → c ≤ 1 → 0 ≤ τ →
      -- the rows and the balanced space
      (∀ v, ∃ s t : ℝ, ∃ w ∈ B, v = s • x + t • y + w ∧ |s| ≤ M * ‖v‖ ∧ ‖w‖ ≤ M * ‖v‖) →
      ‖T x‖ ≤ M * d → T y ∈ L → (∀ w ∈ B, ‖T w‖ ≤ τ * ‖w‖) → ‖T‖ ≤ M / d →
      -- the source
      G ≤ F → q ∈ F → (∀ v ∈ F, ∃ g ∈ G, ∃ t : ℝ, v = g + t • q) → infDist q (G : Set _) = 1 →
      IsDepth T F G L b → ‖q‖ ≤ M → ‖T q‖ ≤ M * b → (∀ g ∈ G, b * ‖g‖ ≤ γ * ‖T g‖) →
      (∀ u ∈ G.map (T : EuclideanSpace ℝ (Fin n₀) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)), ∀ l ∈ L,
        ‖u‖ + ‖l‖ ≤ M * ‖u + l‖) →
      -- the partner
      ‖H‖ ≤ c * d * b →
      G' ≤ F.map (LinearMap.id + (H : EuclideanSpace ℝ (Fin n₀) →ₗ[ℝ] EuclideanSpace ℝ (Fin n₀))) →
      Module.finrank ℝ G' = Module.finrank ℝ G →
      IsDepth T (F.map (LinearMap.id +
        (H : EuclideanSpace ℝ (Fin n₀) →ₗ[ℝ] EuclideanSpace ℝ (Fin n₀)))) G' L' b' →
      projGap G' G + ‖H‖ + γ + c * (d ^ 2 + d * τ) + projGap L' L ≤ δ₀ →
      |b' / b - 1| ≤ K * (projGap G' G + ‖H‖ + γ + c * (d ^ 2 + d * τ) + projGap L' L) ∧
        |b' / b - 1| ≤ 1 / 2 := by
  have hM0 : 0 < M := by linarith
  set Kη := 2 * M + M ^ 2 with hKη
  have hKη0 : 0 < Kη := by positivity
  set K := 2 * (2 * M + M ^ 2 * (M + 1) + 4 * M * (M + M ^ 2) * (2 * Kη + 1)) with hK
  have hK0 : 0 < K := by positivity
  set δ₀ := min (min (1 / (8 * M)) (1 / (2 * Kη))) (min (1 / (2 * ((M + 1) * (2 * Kη + 1))))
    (1 / (2 * K))) with hδ₀
  refine ⟨K, δ₀, hK0, by positivity, ?_⟩
  intro n₀ n T H x y q B F G G' L L' d b b' γ c τ hd hb hγ0 hc0 hc1 hτ hsplit hTx hTy hTB hT _ hqF
    hF hq hdep hqM hp hγ hangle hH hG'F hdim hdep' hsum
  have key := depth_bound hM T H x y q B F G G' L L' d b b' γ c τ Kη hKη hd hb hγ0 hc0 hc1 hτ hsplit
    hTx hTy hTB hT hqF hF hq hdep hqM hp hγ hangle hH hG'F hdim hdep'
  have hg0 : 0 ≤ projGap G' G := projGap_nonneg _ _
  have hgL0 : 0 ≤ projGap L' L := projGap_nonneg _ _
  have hH0 : 0 ≤ ‖H‖ := norm_nonneg H
  have hcσ : 0 ≤ c * (d ^ 2 + d * τ) := by positivity
  generalize projGap G' G = g₀ at *
  generalize projGap L' L = gL at *
  generalize ‖H‖ = h₀ at *
  generalize c * (d ^ 2 + d * τ) = e₀ at *
  generalize |b' / b - 1| = β at *
  exact depth_arith hM0 hKη0 hK hK0 hg0 hH0 hγ0 hcσ hgL0 (hsum.trans (min_le_left _ _))
    (hsum.trans (min_le_right _ _)) key

end Depth84

end Sat21
end RationalBilliards
