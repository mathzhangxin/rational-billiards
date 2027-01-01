/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.LinearCorrectionRel
import RationalBilliards.Sec05_Flags.PrefixRelativeRow
import RationalBilliards.Sec09_Counting.TransportedVolumes

/-!
# Lemma 8.3 at a visit of a positive discrete stage

Paper, tex 3093–3117, eq:PYT.

* `pyt_core`: the estimate `b ‖P_Y T w‖ ≤ C ‖w‖` from the frames of `Ê_ℓ, Ê_{ℓ+1}` at the two ends,
  one terminal representative `f_Y` of `F_Y/G_Y`, the volume of the transport on `Ê_{ℓ+1}` and the
  exterior bound on `π⁻¹B` (`rel_PYT` with its orthonormal frame and its vector `p̂` constructed).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Com

open MixedCase Cor59Alg Sat14Com RelPrefix58

section Core

variable {d ℓ : ℕ}

/-- the frame of the lower lifted plane is the kernel of the pairing with the terminal
representative inside the next one (tex 3112–3114: `F_Y/G_Y` is dual to `Ê_{ℓ+1}/Ê_ℓ`) -/
lemma mem_lower (Jm : Matrix (Fin d) (Fin d) ℝ) (E₀ : Matrix (Fin d) (Fin ℓ) ℝ)
    (E₁ : Matrix (Fin d) (Fin (ℓ + 1)) ℝ) (h₀ : 0 < gramDet E₀) (h₁ : 0 < gramDet E₁)
    (hsub : ∀ a, ∃ b, E₀ *ᵥ a = E₁ *ᵥ b) {f : Fin d → ℝ} (hf₀ : ∀ a, form Jm (E₀ *ᵥ a) f = 0)
    {e : Fin (ℓ + 1) → ℝ} (he : form Jm (E₁ *ᵥ e) f = 1) {z : Fin (ℓ + 1) → ℝ}
    (hz : form Jm (E₁ *ᵥ z) f = 0) : ∃ a, E₁ *ᵥ z = E₀ *ᵥ a := by
  have i₀ := (gramDet_pos_iff _).1 h₀
  have i₁ := (gramDet_pos_iff _).1 h₁
  let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => form Jm v f
      map_add' := fun u v => form_add_left Jm u v f
      map_smul' := fun c v => form_smul_left Jm c v f }
  set R₀ := LinearMap.range E₀.mulVecLin with hR₀
  set R₁ := LinearMap.range E₁.mulVecLin with hR₁
  have hle : R₀ ≤ R₁ ⊓ LinearMap.ker φ := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := hsub a
    exact ⟨⟨b, hb.symm⟩, hf₀ a⟩
  have d₀ : Module.finrank ℝ R₀ = ℓ := by
    rw [LinearMap.finrank_range_of_inj (f := E₀.mulVecLin) i₀, Module.finrank_fin_fun]
  have d₁ : Module.finrank ℝ R₁ = ℓ + 1 := by
    rw [LinearMap.finrank_range_of_inj (f := E₁.mulVecLin) i₁, Module.finrank_fin_fun]
  have hlt : R₁ ⊓ LinearMap.ker φ < R₁ := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    have : E₁ *ᵥ e ∈ R₁ ⊓ LinearMap.ker φ := by rw [h]; exact ⟨e, rfl⟩
    have h2 : form Jm (E₁ *ᵥ e) f = 0 := this.2
    rw [he] at h2; exact one_ne_zero h2
  have h3 := Submodule.finrank_lt_finrank_of_lt hlt
  have h4 : R₀ = R₁ ⊓ LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  have h5 : E₁ *ᵥ z ∈ R₀ := by rw [h4]; exact ⟨⟨z, rfl⟩, hz⟩
  obtain ⟨a, ha⟩ := h5
  exact ⟨a, ha.symm⟩

/-- **Lemma 8.3 from the frames at the two ends** (tex 3104–3117).  `T` the transport from the visit
to the terminal point; `E₀, E₁` frames of `Ê_ℓ, Ê_{ℓ+1}` at the visit, `E₀', E₁'` at the terminal
point; `f` the terminal representative of `F_Y/G_Y`; `W = π⁻¹B` at the visit; `D` the source
plane. -/
theorem pyt_core (T T' Jm P : Matrix (Fin d) (Fin d) ℝ) (hT : T.transpose * Jm * T = Jm)
    (hT' : T' * T = 1) (D W : Submodule ℝ (Fin d → ℝ)) (x y : Fin d → ℝ) (hx : x ∈ D) (hy : y ∈ D)
    (hPker : ∀ v ∈ D, P *ᵥ (T *ᵥ v) = 0)
    {E₀ E₀' : Matrix (Fin d) (Fin ℓ) ℝ} {E₁ E₁' : Matrix (Fin d) (Fin (ℓ + 1)) ℝ}
    {C₀ : Matrix (Fin ℓ) (Fin ℓ) ℝ} {C₁ : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ}
    (hE₀D : ∀ a, E₀ *ᵥ a ∈ D) (hE₁W : ∀ a, E₁ *ᵥ a ∈ W) (ht₀ : T * E₀ = E₀' * C₀)
    (hC₀ : IsUnit C₀.det) (ht₁ : T * E₁ = E₁' * C₁) (h₀' : 0 < gramDet E₀')
    (hsub : ∀ a, ∃ b, E₀' *ᵥ a = E₁' *ᵥ b) {f : Fin d → ℝ}
    (hf₀ : ∀ a, form Jm (E₀' *ᵥ a) f = 0) {e : Fin (ℓ + 1) → ℝ} (he : form Jm (E₁' *ᵥ e) f = 1)
    {CP Cg Cf Ce Cs N bj g₀ g₁ c : ℝ} (hCP : 0 ≤ CP) (hCg : 0 ≤ Cg) (hCf : 0 ≤ Cf) (hCe : 0 ≤ Ce)
    (hN : 0 ≤ N) (hbj : 0 ≤ bj) (hg₀ : 0 < g₀) (hc : 0 < c)
    (hP : ∀ v, eucl (P *ᵥ v) ≤ CP * eucl v) (hee : eucl (E₁' *ᵥ e) ≤ Ce)
    (hfT : ∀ v, |form Jm (T *ᵥ v) f| ≤ Cg * eucl v) (hf : ∀ v, |form Jm v f| ≤ Cf * eucl v)
    (hsplit : ∀ w, ∃ s t : ℝ, ∃ b ∈ W, w = s • x + t • y + b ∧ eucl b ≤ Cs * eucl w)
    (hwedge : ∀ M : Matrix (Fin d) (Fin (ℓ + 1 + 1)) ℝ, (∀ a, M *ᵥ a ∈ W) →
      gramDet (T * M) ≤ N ^ 2 * gramDet M)
    (hE₁p : 0 < gramDet E₁) (hE₁ : gramDet E₁ ≤ g₁) (hE₁' : g₀ ≤ gramDet E₁')
    (hdet : c ^ 2 ≤ C₁.det ^ 2) (w : Fin d → ℝ) :
    bj * eucl (P *ᵥ (T *ᵥ w)) ≤ CP * Cs * (Ce * (bj * Cg) +
      (Ce * Cf + 1) * (bj * N / (c * Real.sqrt (g₀ / g₁)))) * eucl w := by
  have hTT : T * T' = 1 := mul_eq_one_comm.1 hT'
  have hinj : Function.Injective T.mulVec := fun u v h => by
    have := congrArg (T' *ᵥ ·) h
    simpa only [mulVec_mulVec, hT', one_mulVec] using this
  have hgT : T *ᵥ (T' *ᵥ f) = f := by rw [mulVec_mulVec, hTT, one_mulVec]
  have hfm : ∀ v, form Jm v (T' *ᵥ f) = form Jm (T *ᵥ v) f := fun v => by
    rw [← form_mulVec Jm T hT, hgT]
  have hg₁ : 0 < g₁ := hE₁p.trans_le hE₁
  have ho := onz_spec hE₁p
  set F := E₁ * onz (E₁.transpose * E₁) with hF
  have hFo : F.transpose * F = 1 := by
    rw [hF, transpose_mul]
    calc _ = (onz (E₁.transpose * E₁)).transpose * (E₁.transpose * E₁) *
          onz (E₁.transpose * E₁) := by simp only [Matrix.mul_assoc]
      _ = 1 := ho
  have hJ : 0 < c * Real.sqrt (g₀ / g₁) := mul_pos hc (Real.sqrt_pos.2 (div_pos hg₀ hg₁))
  have h₁' : 0 < gramDet E₁' := hg₀.trans_le hE₁'
  refine rel_PYT T Jm P hT D (LinearMap.range E₀.mulVecLin) W x y (T' *ᵥ (E₁' *ᵥ e)) (T' *ᵥ f)
    ?_ hx hy hPker ?_ ?_ F hFo ?_ ?_ hCP hCg hCf hCe hN hJ hbj hP ?_ ?_ ?_ hsplit hwedge ?_ w
  · rintro _ ⟨a, rfl⟩; exact hE₀D a
  · rintro _ ⟨a, rfl⟩
    rw [hfm, mulVecLin_apply, mulVec_mulVec, ht₀, ← mulVec_mulVec]
    exact hf₀ _
  · rw [hfm, mulVec_mulVec, hTT, one_mulVec, he]
  · intro a
    set v := C₁ *ᵥ (onz (E₁.transpose * E₁) *ᵥ a) with hv
    have h1 : T *ᵥ (F *ᵥ a) = E₁' *ᵥ v := by
      rw [hF, ← mulVec_mulVec, mulVec_mulVec, ht₁, ← mulVec_mulVec]
    set t := form Jm (E₁' *ᵥ v) f with ht
    have h2 : form Jm (E₁' *ᵥ (v - t • e)) f = 0 := by
      rw [mulVec_sub, mulVec_smul, sub_eq_add_neg, ← neg_smul, form_add_left, form_smul_left, he]
      ring
    obtain ⟨u, hu⟩ := mem_lower Jm E₀' E₁' h₀' h₁' hsub hf₀ he h2
    refine ⟨_, ⟨C₀⁻¹ *ᵥ u, rfl⟩, t, hinj ?_⟩
    show T *ᵥ (F *ᵥ a) = T *ᵥ _
    have h3 : T *ᵥ (E₀ *ᵥ (C₀⁻¹ *ᵥ u)) = E₀' *ᵥ u := by
      rw [mulVec_mulVec, ht₀, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hC₀,
        Matrix.mul_one]
    have h4 : T *ᵥ (T' *ᵥ (E₁' *ᵥ e)) = E₁' *ᵥ e := by rw [mulVec_mulVec, hTT, one_mulVec]
    rw [h1, mulVec_add, mulVec_smul, mulVecLin_apply, h3, h4, ← hu, mulVec_sub, mulVec_smul]
    abel
  · intro a
    rw [hF, ← mulVec_mulVec]; exact hE₁W _
  · rwa [mulVec_mulVec, hTT, one_mulVec]
  · intro v; rw [hfm]; exact hfT v
  · intro v; rw [hgT]; exact hf v
  · have h1 : gramDet (T * F) = (onz (E₁.transpose * E₁)).det ^ 2 * (C₁.det ^ 2 * gramDet E₁') := by
      rw [hF, ← Matrix.mul_assoc, ht₁]
      rw [← gd_fin, gd_mul, gd_mul, gd_fin]
    have h2 : (onz (E₁.transpose * E₁)).det ^ 2 * gramDet E₁ = 1 := by
      rw [← gd_fin E₁, ← gd_mul, ← hF, gd, hFo, det_one]
    have h3 : 1 / g₁ ≤ (onz (E₁.transpose * E₁)).det ^ 2 := by
      rw [div_le_iff₀ hg₁, ← h2]
      exact mul_le_mul_of_nonneg_left hE₁ (sq_nonneg _)
    rw [h1, mul_pow, Real.sq_sqrt (div_pos hg₀ hg₁).le]
    calc c ^ 2 * (g₀ / g₁) = 1 / g₁ * (c ^ 2 * g₀) := by ring
      _ ≤ _ := mul_le_mul h3 (mul_le_mul hdet hE₁' hg₀.le (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) hg₀.le) (sq_nonneg _)

end Core

end Sat15Com
end RationalBilliards
