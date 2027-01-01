/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec11_Lemma115
import RationalBilliards.Statements.Sec10_Displacement
import RationalBilliards.Sec08_Matching.CorrectionPositiveStage

/-!
# The Jacobian (9.1) for the points of a stratum

`Setting.eq_9_1`, `Setting.eq_9_1_neg` (tex 3627–3655, 4943–4948): the Jacobian of `d⁻¹ T` on the
section `D ∩ y^⊥` is `e^{D_* j} Jac(T|_D)`, and `Jac(T|_D) ≫ e^{(Λ - ε) j}` outside an event of
exponentially small mass, for the planes `D` of the positive stages (all subspaces `S` of `K`
simultaneously) and of the negative stages.

* `blkF`, `gramDet_blkF`: frames of `𝓑 = B ⊕ K` in block form, and their volumes;
* `jac_section`: the exact identity, for a plane `D = ℝx + ℝy + W`, `W ⊂ 𝓑`.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle MixedCase
open FlatGr StageRelV7 Pencils115 StageMixedV6

section Block

variable {d r l k q : ℕ}

/-- the frame `[[P, 0], [L, N]]` of a subspace of `B ⊕ K` -/
def blkF (P : Matrix (Fin d) (Fin l) ℝ) (L : Matrix (Fin r) (Fin l) ℝ)
    (N : Matrix (Fin r) (Fin k) ℝ) : Matrix (Fin (d + r)) (Fin (l + k)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P 0 L N)

lemma blkF_mulVec (P : Matrix (Fin d) (Fin l) ℝ) (L : Matrix (Fin r) (Fin l) ℝ)
    (N : Matrix (Fin r) (Fin k) ℝ) (a : Fin l → ℝ) (b : Fin k → ℝ) :
    blkF P L N *ᵥ Fin.append a b = Fin.append (P *ᵥ a) (L *ᵥ a + N *ᵥ b) := by
  ext p
  induction p using Fin.addCases with
  | left p => simp [blkF, Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  | right p => simp [blkF, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

lemma extMat_mul_blkF (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin r) (Fin d) ℝ)
    (P : Matrix (Fin d) (Fin l) ℝ) (L : Matrix (Fin r) (Fin l) ℝ) (N : Matrix (Fin r) (Fin k) ℝ) :
    extMat A C * blkF P L N = blkF (A * P) (C * P + L) N := by
  rw [extMat, blkF, blkF, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

lemma gramDet_blkF (P : Matrix (Fin d) (Fin l) ℝ) (N : Matrix (Fin r) (Fin k) ℝ) :
    gramDet (blkF P 0 N) = gramDet P * gramDet N := by
  rw [gramDet, blkF, Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.det_submatrix_equiv_self, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp [gramDet]

/-- with the whole kernel the lift does not matter -/
lemma gramDet_blkF_one (P : Matrix (Fin d) (Fin l) ℝ) (L : Matrix (Fin r) (Fin l) ℝ) :
    gramDet (blkF P L (1 : Matrix (Fin r) (Fin r) ℝ)) = gramDet P := by
  have h : blkF P L (1 : Matrix (Fin r) (Fin r) ℝ) =
      blkF P 0 1 * extMat (1 : Matrix (Fin l) (Fin l) ℝ) L := by
    refine mat_ext_mulVec fun v => ?_
    obtain ⟨a, b, rfl⟩ : ∃ a b, v = Fin.append a b :=
      ⟨fun i => v (Fin.castAdd _ i), fun i => v (Fin.natAdd _ i), by
        funext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp⟩
    rw [← Matrix.mulVec_mulVec, extMat_mulVec, blkF_mulVec, blkF_mulVec]
    simp
  have hdet : (extMat (1 : Matrix (Fin l) (Fin l) ℝ) L).det = 1 := by
    rw [extMat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]; simp
  have h1 : gramDet (1 : Matrix (Fin r) (Fin r) ℝ) = 1 := by simp [gramDet]
  rw [h, gramDet_mul_right, hdet, one_pow, one_mul, gramDet_blkF, h1, mul_one]

lemma eucl_append_bounds (x : Fin d → ℝ) (z : Fin r → ℝ) :
    eucl x ≤ eucl (Fin.append x z) ∧ eucl z ≤ eucl (Fin.append x z) := by
  have h := Sat15Com.eucl_append_sq x z
  constructor <;> refine le_of_sq_le_sq ?_ (eucl_nonneg _) <;> rw [h] <;>
    nlinarith [sq_nonneg (eucl x), sq_nonneg (eucl z)]

/-- the volume of `[[P, 0], [L, N]]` against the product, both ways, for `|L a| ≤ s |P a|` -/
lemma gramDet_blkF_compare {P : Matrix (Fin d) (Fin l) ℝ} {L : Matrix (Fin r) (Fin l) ℝ}
    {N : Matrix (Fin r) (Fin k) ℝ} (hP : 0 < gramDet P) (hN : 0 < gramDet N) {s : ℝ} (hs : 0 ≤ s)
    (hL : ∀ a, eucl (L *ᵥ a) ≤ s * eucl (P *ᵥ a)) :
    0 < gramDet (blkF P L N) ∧
    gramDet (blkF P L N) ≤ (2 + s) ^ (2 * (l + k)) * (gramDet P * gramDet N) ∧
    gramDet P * gramDet N ≤ (2 + s) ^ (2 * (l + k)) * gramDet (blkF P L N) := by
  have hpos : 0 < gramDet (blkF P L N) := by
    refine (gramDet_pos_iff _).2 fun v w hvw => ?_
    obtain ⟨a, b, hab⟩ : ∃ a b, v - w = Fin.append a b :=
      ⟨fun i => (v - w) (Fin.castAdd _ i), fun i => (v - w) (Fin.natAdd _ i), by
        funext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp⟩
    have h0 : blkF P L N *ᵥ (v - w) = 0 := by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 hvw
    rw [hab, blkF_mulVec] at h0
    have ha : a = 0 := (gramDet_pos_iff P).1 hP (by
      rw [Matrix.mulVec_zero]; funext i
      have := congrFun h0 (Fin.castAdd _ i); simpa using this)
    have hb : b = 0 := (gramDet_pos_iff N).1 hN (by
      rw [Matrix.mulVec_zero]; funext i
      have := congrFun h0 (Fin.natAdd _ i); simpa [ha] using this)
    rw [← sub_eq_zero, hab, ha, hb]
    funext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp
  have hpos0 : 0 < gramDet (blkF P 0 N) := by rw [gramDet_blkF]; positivity
  refine ⟨hpos, ?_, ?_⟩
  · rw [← gramDet_blkF]
    refine gramDet_le_of_eucl _ hpos0 (by positivity) fun v => ?_
    obtain ⟨a, b, rfl⟩ : ∃ a b, v = Fin.append a b :=
      ⟨fun i => v (Fin.castAdd _ i), fun i => v (Fin.natAdd _ i), by
        funext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp⟩
    rw [blkF_mulVec, blkF_mulVec, Matrix.zero_mulVec, zero_add]
    obtain ⟨h1, h2⟩ := eucl_append_bounds (P *ᵥ a) (N *ᵥ b)
    have h3 := RelPrefix58.eucl_append_le (P *ᵥ a) (L *ᵥ a + N *ᵥ b)
    have h4 := eucl_add_le (L *ᵥ a) (N *ᵥ b)
    have h5 := mul_le_mul_of_nonneg_left h1 hs
    linarith [hL a]
  · rw [← gramDet_blkF]
    refine gramDet_le_of_eucl _ hpos (by positivity) fun v => ?_
    obtain ⟨a, b, rfl⟩ : ∃ a b, v = Fin.append a b :=
      ⟨fun i => v (Fin.castAdd _ i), fun i => v (Fin.natAdd _ i), by
        funext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp⟩
    rw [blkF_mulVec, blkF_mulVec, Matrix.zero_mulVec, zero_add]
    obtain ⟨h1, h2⟩ := eucl_append_bounds (P *ᵥ a) (L *ᵥ a + N *ᵥ b)
    have h3 := RelPrefix58.eucl_append_le (P *ᵥ a) (N *ᵥ b)
    have h4 := eucl_add_le (L *ᵥ a + N *ᵥ b) ((-1 : ℝ) • (L *ᵥ a))
    rw [eucl_smul, abs_neg, abs_one, one_mul, neg_one_smul, add_neg_cancel_comm] at h4
    have h5 := mul_le_mul_of_nonneg_left h1 hs
    linarith [hL a]

/-- every subspace has a frame -/
lemma exists_frame_of (U : Submodule ℝ (Fin d → ℝ)) :
    ∃ N : Matrix (Fin d) (Fin (Module.finrank ℝ U)) ℝ, 0 < gramDet N ∧ colSpan N = U := by
  set b := Module.finBasis ℝ U
  have hN : ∀ v : Fin (Module.finrank ℝ U) → ℝ,
      (Matrix.of fun i c => (b c : Fin d → ℝ) i) *ᵥ v = ((∑ c, v c • b c : U) : Fin d → ℝ) := by
    intro v
    funext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨Matrix.of fun i c => (b c : Fin d → ℝ) i, (gramDet_pos_iff _).2 fun v w hvw => ?_, ?_⟩
  · have h1 : (∑ c, v c • b c : U) = ∑ c, w c • b c := Subtype.ext (by rw [← hN, ← hN]; exact hvw)
    rw [← b.repr_sum_self v, ← b.repr_sum_self w, h1]
  · ext x
    rw [mem_colSpan_iff]
    constructor
    · rintro ⟨v, rfl⟩; rw [hN]; exact Submodule.coe_mem _
    · intro hx
      refine ⟨b.repr ⟨x, hx⟩, ?_⟩
      rw [hN, Module.Basis.sum_repr]

/-- two frames of one subspace -/
lemma frame_change {X : Matrix (Fin d) (Fin q) ℝ} {X₁ : Matrix (Fin d) (Fin k) ℝ}
    (hX : 0 < gramDet X) (hX₁ : 0 < gramDet X₁) (h : colSpan X = colSpan X₁) :
    ∃ e : q = k, ∃ c : Matrix (Fin k) (Fin q) ℝ, X = X₁ * c ∧
      (c.submatrix id (Fin.cast e.symm)).det ≠ 0 := by
  have hr : ∀ {q : ℕ} {X : Matrix (Fin d) (Fin q) ℝ}, 0 < gramDet X →
      Module.finrank ℝ (colSpan X) = q := by
    intro q X hX
    rw [colSpan_eq_range, LinearMap.finrank_range_of_inj]
    · simp
    · exact (gramDet_pos_iff X).1 hX
  have e : q = k := by rw [← hr hX, h, hr hX₁]
  subst e
  have hc : ∀ j, ∃ c, X₁ *ᵥ c = fun i => X i j := fun j => by
    rw [← mem_colSpan_iff, ← h]
    exact Submodule.subset_span ⟨j, rfl⟩
  choose c hc using hc
  have e1 : X = X₁ * Matrix.of fun i j => c j i := by
    ext i j
    exact (congrFun (hc j) i).symm
  refine ⟨rfl, _, e1, fun h0 => ?_⟩
  have h1 : (Matrix.of fun i j => c j i).det = 0 := by simpa using h0
  rw [e1, gramDet_mul_right, h1] at hX
  simp at hX

end Block

section Section

variable {d r q k : ℕ}

/-- (D) the image `T X` of a frame of a subspace of `V` -/
noncomputable def imF (T : VC d r →L[ℝ] VC d r) (X : Matrix (Fin (d + r + 2)) (Fin q) ℝ) :
    Matrix (Fin (d + r + 2)) (Fin q) ℝ :=
  Matrix.of fun i c => T (WithLp.toLp 2 fun a => X a c) i

/-- (D) `Jac(T|_E)`, `E` the span of the columns of `X`, for the `J` norm on `V` (the coordinates of
`VC` are orthonormal for it) -/
noncomputable def jacV (T : VC d r →L[ℝ] VC d r) (X : Matrix (Fin (d + r + 2)) (Fin q) ℝ) : ℝ :=
  Real.sqrt (gramDet (imF T X) / gramDet X)

lemma imF_mulVec (T : VC d r →L[ℝ] VC d r) (X : Matrix (Fin (d + r + 2)) (Fin q) ℝ)
    (v : Fin q → ℝ) : imF T X *ᵥ v = WithLp.ofLp (T (WithLp.toLp 2 (X *ᵥ v))) := by
  have e : (WithLp.toLp 2 (X *ᵥ v) : VC d r) = ∑ c, v c • WithLp.toLp 2 fun a => X a c := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [e, map_sum]
  funext i
  simp [imF, Matrix.mulVec, dotProduct, mul_comm]

lemma imF_mul (T : VC d r →L[ℝ] VC d r) (X : Matrix (Fin (d + r + 2)) (Fin k) ℝ)
    (c : Matrix (Fin k) (Fin q) ℝ) : imF T (X * c) = imF T X * c := by
  refine mat_ext_mulVec fun v => ?_
  rw [imF_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, imF_mulVec]

lemma imF_snocCol (T : VC d r →L[ℝ] VC d r) (X : Matrix (Fin (d + r + 2)) (Fin k) ℝ)
    (u : VC d r) : imF T (snocCol X (WithLp.ofLp u)) = snocCol (imF T X) (WithLp.ofLp (T u)) := by
  refine mat_ext_mulVec fun v => ?_
  rw [imF_mulVec, CD2.snocCol_mulVec, CD2.snocCol_mulVec, imF_mulVec]
  have e : (WithLp.toLp 2 (X *ᵥ (fun k => v k.castSucc) + v (Fin.last k) • WithLp.ofLp u) :
      VC d r) = WithLp.toLp 2 (X *ᵥ fun k => v k.castSucc) + v (Fin.last k) • u := rfl
  rw [e, map_add, map_smul]
  rfl

lemma imF_smul (s : ℝ) (T : VC d r →L[ℝ] VC d r) (X : Matrix (Fin (d + r + 2)) (Fin k) ℝ) :
    imF (s • T) X = s • imF T X := rfl

/-- the Jacobian does not depend on the frame -/
lemma jacV_congr (T : VC d r →L[ℝ] VC d r) {X : Matrix (Fin (d + r + 2)) (Fin q) ℝ}
    {X₁ : Matrix (Fin (d + r + 2)) (Fin k) ℝ} (hX : 0 < gramDet X) (hX₁ : 0 < gramDet X₁)
    (h : colSpan X = colSpan X₁) : q = k ∧ jacV T X = jacV T X₁ := by
  obtain ⟨e, c, hc, hdet⟩ := frame_change hX hX₁ h
  subst e
  have hdet' : c.det ≠ 0 := by simpa using hdet
  refine ⟨rfl, ?_⟩
  rw [jacV, jacV, hc, imF_mul, gramDet_mul_right, gramDet_mul_right,
    mul_div_mul_left _ _ (pow_ne_zero 2 hdet')]

/-- a frame of `W ⊂ 𝓑` as a frame in `V` -/
def embF (F : Matrix (Fin (d + r)) (Fin k) ℝ) : Matrix (Fin (d + r + 2)) (Fin k) ℝ :=
  Matrix.of fun i c => Fin.append (fun a => F a c) (0 : Fin 2 → ℝ) i

lemma embF_mulVec (F : Matrix (Fin (d + r)) (Fin k) ℝ) (v : Fin k → ℝ) :
    embF F *ᵥ v = WithLp.ofLp (mkV (F *ᵥ v, 0) : VC d r) := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    simp [embF, mkV, Matrix.mulVec, dotProduct]

lemma gramDet_embF (F : Matrix (Fin (d + r)) (Fin k) ℝ) : gramDet (embF F) = gramDet F := by
  rw [gramDet, gramDet]
  congr 1
  ext a b
  have h1 : ∀ i c, embF F (Fin.castAdd 2 i) c = F i c := fun i c => by simp [embF]
  have h2 : ∀ i c, embF F (Fin.natAdd (d + r) i) c = 0 := fun i c => by simp [embF]
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add]
  simp only [Matrix.transpose_apply, h1, h2, mul_zero, Finset.sum_const_zero, add_zero]

/-- the rows `x`, `y` are orthogonal to `𝓑`, for the `J` norm -/
lemma embF_orth (F : Matrix (Fin (d + r)) (Fin k) ℝ) (t : Fin 2 → ℝ) :
    (embF F).transpose *ᵥ WithLp.ofLp (mkV (0, t) : VC d r) = 0 := by
  funext a
  simp [embF, mkV, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

/-- the volume of the frame `[F | t y | s x]` -/
lemma gramDet_rows (F : Matrix (Fin (d + r)) (Fin k) ℝ) (s t : ℝ) :
    gramDet (snocCol (embF F) (WithLp.ofLp (mkV (0, ![0, t]) : VC d r))) = gramDet F * t ^ 2 ∧
    gramDet (snocCol (snocCol (embF F) (WithLp.ofLp (mkV (0, ![0, t]) : VC d r)))
      (WithLp.ofLp (mkV (0, ![s, 0]) : VC d r))) = gramDet F * t ^ 2 * s ^ 2 := by
  have h2 : ∀ u : Fin 2 → ℝ, WithLp.ofLp (mkV (0, u) : VC d r) ⬝ᵥ
      WithLp.ofLp (mkV (0, u) : VC d r) = u ⬝ᵥ u := fun u => by
    simp [mkV, dotProduct, Fin.sum_univ_add]
  have h1 : gramDet (snocCol (embF F) (WithLp.ofLp (mkV (0, ![0, t]) : VC d r))) =
      gramDet F * t ^ 2 := by
    rw [gramDet_snocCol_of_orth _ _ (embF_orth F _), gramDet_embF, h2]
    simp [dotProduct, sq]
  refine ⟨h1, ?_⟩
  rw [gramDet_snocCol_of_orth, h1, h2]
  · simp [dotProduct, sq]
  · funext a
    refine Fin.lastCases ?_ (fun a => ?_) a
    · simp [Matrix.mulVec, dotProduct, mkV, Fin.sum_univ_add]
    · have := congrFun (embF_orth F ![s, 0]) a
      simpa [Matrix.mulVec, dotProduct] using this

/-- **(9.1), the exact identity** (tex 3630–3650): for `D = ℝx + ℝy + W`, `W ⊂ 𝓑`, of dimension
`D_* = q + 2`, and `T = trV A s`, `s = d`: `Jac(d⁻¹ T|_{D ∩ y^⊥}) = d^{-D_*} Jac(T|_D)`, and
`Jac(T|_D) = Jac(A|_W)`.  (The factor `‖n_Y‖/‖n_y‖` of the paper is one for the `J` norms.)
`X` is a frame of `D`, `X'` one of `D ∩ y^⊥` and `F` one of `W`. -/
theorem jac_section (A : Matrix (Fin (d + r)) (Fin (d + r)) ℝ) {s : ℝ} (hs : 0 < s)
    (W : Submodule ℝ (Fin (d + r) → ℝ)) {F : Matrix (Fin (d + r)) (Fin k) ℝ} (hF : 0 < gramDet F)
    (hFW : colSpan F = W) {q' : ℕ} {X : Matrix (Fin (d + r + 2)) (Fin q) ℝ}
    {X' : Matrix (Fin (d + r + 2)) (Fin q') ℝ} (hX : 0 < gramDet X) (hX' : 0 < gramDet X')
    (hXD : ∀ v : VC d r, WithLp.ofLp v ∈ colSpan X ↔ bPart v ∈ W)
    (hXD' : ∀ v : VC d r, WithLp.ofLp v ∈ colSpan X' ↔ bPart v ∈ W ∧ tPart v 0 = 0) :
    q = k + 2 ∧ jacV (s⁻¹ • trV A s) X' = (s⁻¹) ^ q * jacV (trV A s) X ∧
      jacV (trV A s) X = Real.sqrt (gramDet (A * F) / gramDet F) := by
  set X₀ := snocCol (embF F) (WithLp.ofLp (mkV (0, ![0, 1]) : VC d r)) with hX₀
  set X₁ := snocCol X₀ (WithLp.ofLp (mkV (0, ![1, 0]) : VC d r)) with hX₁
  obtain ⟨g0, g1⟩ := gramDet_rows F 1 1
  rw [one_pow, mul_one] at g0
  rw [one_pow, mul_one, mul_one] at g1
  have hmem0 : ∀ v : VC d r, WithLp.ofLp v ∈ colSpan X₀ ↔ bPart v ∈ W ∧ tPart v 0 = 0 := by
    intro v
    rw [mem_colSpan_iff, ← hFW, mem_colSpan_iff]
    constructor
    · rintro ⟨w, hw⟩
      rw [hX₀, CD2.snocCol_mulVec, embF_mulVec] at hw
      have hv : v = mkV (F *ᵥ (fun k => w k.castSucc), 0) + w (Fin.last k) • mkV (0, ![0, 1]) :=
        WithLp.ofLp_injective 2 hw.symm
      rw [hv]
      simp only [map_add, map_smul, bPart_mkV, tPart_mkV]
      exact ⟨⟨_, by rw [smul_zero, add_zero]⟩, by simp⟩
    · rintro ⟨⟨w, hw⟩, ht⟩
      refine ⟨Fin.snoc (α := fun _ => ℝ) w (tPart v 1), ?_⟩
      rw [hX₀, CD2.snocCol_mulVec, embF_mulVec]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hw]
      have hv : mkV (bPart v, 0) + tPart v 1 • mkV (0, ![0, 1]) = v := by
        conv_rhs => rw [← mkV_parts v]
        rw [← map_smul, ← map_add]
        congr 1
        refine Prod.ext (by simp) ?_
        funext i; fin_cases i <;> simp [ht]
      exact congrArg WithLp.ofLp hv
  have hmem1 : ∀ v : VC d r, WithLp.ofLp v ∈ colSpan X₁ ↔ bPart v ∈ W := by
    intro v
    rw [mem_colSpan_iff]
    constructor
    · rintro ⟨w, hw⟩
      rw [hX₁, CD2.snocCol_mulVec] at hw
      have hv : v = WithLp.toLp 2 (X₀ *ᵥ (fun k => w k.castSucc)) +
          w (Fin.last _) • mkV (0, ![1, 0]) := WithLp.ofLp_injective 2 hw.symm
      have h3 := ((hmem0 (WithLp.toLp 2 (X₀ *ᵥ fun k => w k.castSucc))).1
        (mem_colSpan_iff.2 ⟨_, rfl⟩)).1
      rw [hv, map_add, map_smul, bPart_mkV, smul_zero, add_zero]
      exact h3
    · intro hv
      obtain ⟨w, hw⟩ := mem_colSpan_iff.1 ((hmem0 (v - tPart v 0 • mkV (0, ![1, 0]))).2
        ⟨by simpa using hv, by simp⟩)
      refine ⟨Fin.snoc (α := fun _ => ℝ) w (tPart v 0), ?_⟩
      rw [hX₁, CD2.snocCol_mulVec]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hw]
      exact congrArg WithLp.ofLp (sub_add_cancel v (tPart v 0 • mkV (0, ![1, 0])))
  have hs1 : colSpan X = colSpan X₁ := by
    ext v; exact (hXD (WithLp.toLp 2 v)).trans (hmem1 (WithLp.toLp 2 v)).symm
  have hs0 : colSpan X' = colSpan X₀ := by
    ext v; exact (hXD' (WithLp.toLp 2 v)).trans (hmem0 (WithLp.toLp 2 v)).symm
  obtain ⟨hq, hj⟩ := jacV_congr (trV A s) hX (by rw [g1]; exact hF) hs1
  obtain ⟨hq', hj'⟩ := jacV_congr (s⁻¹ • trV A s) hX' (by rw [g0]; exact hF) hs0
  -- the images of the frames
  have i1 : imF (trV A s) (embF F) = embF (A * F) := by
    refine mat_ext_mulVec fun v => ?_
    rw [imF_mulVec, embF_mulVec, embF_mulVec, WithLp.toLp_ofLp, trV_apply, bPart_mkV, tPart_mkV,
      Matrix.mulVec_mulVec, Matrix.mulVec_zero]
  have i2 : trV A s (mkV (0, ![0, 1])) = mkV (0, ![0, s⁻¹]) := by
    rw [trV_apply, bPart_mkV, tPart_mkV, Matrix.mulVec_zero]
    congr 2; funext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have i3 : trV A s (mkV (0, ![1, 0])) = mkV (0, ![s, 0]) := by
    rw [trV_apply, bPart_mkV, tPart_mkV, Matrix.mulVec_zero]
    congr 2; funext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have i4 : imF (trV A s) X₀ =
      snocCol (embF (A * F)) (WithLp.ofLp (mkV (0, ![0, s⁻¹]) : VC d r)) := by
    rw [hX₀, imF_snocCol, i1, i2]
  have i5 : imF (trV A s) X₁ = snocCol (snocCol (embF (A * F))
      (WithLp.ofLp (mkV (0, ![0, s⁻¹]) : VC d r))) (WithLp.ofLp (mkV (0, ![s, 0]) : VC d r)) := by
    rw [hX₁, imF_snocCol, i4, i3]
  obtain ⟨k0, k1⟩ := gramDet_rows (A * F) s s⁻¹
  have hJ : jacV (trV A s) X₁ = Real.sqrt (gramDet (A * F) / gramDet F) := by
    rw [jacV, i5, k1, g1]
    congr 2
    field_simp
  refine ⟨hq, ?_, hj.trans hJ⟩
  rw [hj', hj, hJ, jacV, imF_smul, gramDet_smul, i4, k0, g0, hq]
  have e : (s⁻¹ ^ 2) ^ (k + 1) * (gramDet (A * F) * s⁻¹ ^ 2) / gramDet F =
      (s⁻¹ ^ (k + 2)) ^ 2 * (gramDet (A * F) / gramDet F) := by ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end Section

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- the statement of (9.1) at one time `j` for the plane `D = ℝx + ℝy + W` at `Z`, `W ⊂ 𝓑`, with the
rate `Λ` and the constant `c₀`: for every frame `X` of `D` and `X'` of `D ∩ y^⊥`, with `q = D_*`,
`Jac(d⁻¹ T|_{D ∩ y^⊥}) = e^{D_* j} Jac(T|_D)` and `Jac(T|_D) ≥ c₀ e^{Λ j}` -/
def SectionJac (j : ℕ) (Z : unitAreaLocus S.P.A) (W : Submodule ℝ S.VB) (c₀ Λ : ℝ) : Prop :=
  ∀ (q q' : ℕ) (X : Matrix (Fin (S.I.G.V.N - 2 + S.I.G.V.r + 2)) (Fin q) ℝ)
    (X' : Matrix (Fin (S.I.G.V.N - 2 + S.I.G.V.r + 2)) (Fin q') ℝ),
    0 < gramDet X → 0 < gramDet X' →
    (∀ v : S.Vc, WithLp.ofLp v ∈ colSpan X ↔ bPart v ∈ W) →
    (∀ v : S.Vc, WithLp.ofLp v ∈ colSpan X' ↔ bPart v ∈ W ∧ S.Om v S.rowY = 0) →
    jacV (Real.exp j • S.Tj j Z) X' = Real.exp (q * j) * jacV (S.Tj j Z) X ∧
      c₀ * Real.exp (Λ * j) ≤ jacV (S.Tj j Z) X

/-- `SectionJac` from the volume of one frame of `W` -/
theorem sectionJac_of {j : ℕ} {Z : unitAreaLocus S.P.A} {W : Submodule ℝ S.VB} {c₀ Λ : ℝ}
    {k : ℕ} {F : Matrix (Fin (S.I.G.V.N - 2 + S.I.G.V.r)) (Fin k) ℝ}
    (hF : 0 < gramDet F) (hFW : colSpan F = W)
    (h : (c₀ * Real.exp (Λ * j)) ^ 2 * gramDet F ≤
      gramDet (S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) Z * F)) : S.SectionJac j Z W c₀ Λ := by
  intro q q' X X' hX hX' hXD hXD'
  have e : ∀ v : S.Vc, S.Om v S.rowY = tPart v 0 := fun v => by
    rw [Om, omV_apply, rowY, bPart_mkV, tPart_mkV]; simp
  obtain ⟨-, h1, h2⟩ := jac_section (S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) Z)
    (Real.exp_pos (-(j : ℝ))) W hF hFW hX hX' hXD (fun v => by rw [hXD', e])
  have e1 : (Real.exp (-(j : ℝ)))⁻¹ = Real.exp j := by rw [Real.exp_neg, inv_inv]
  rw [e1] at h1
  refine ⟨?_, ?_⟩
  · rw [Tj, h1, ← Real.exp_natCast_mul]
  · rw [Tj, h2]
    refine Real.le_sqrt_of_sq_le ?_
    rwa [le_div_iff₀ hF]

/-- **(9.1) at the positive stages** (tex 3627–3655): `D = span(x, y, Ê_ℓ, S)`, `0 ≤ ℓ ≤ n`, `S` a
subspace of `K`, `D_* = dim D`, `Λ = Λ_ℓ`: "`Jac(d⁻¹ T|_{D ∩ y^⊥}) ≍ e^{D_* j} Jac(T|_D) ≫
exp((D_* + Λ - ε) j)` on retained hits, by Lemma 4.2."  For `ℓ = n` this is the volume growth on
`D` used for the incidence rate `2 + n + s + Λ_n` of Section 11 (tex 4943–4948).

`ν` satisfies the hypotheses of Theorem 1.10, `Y ∼ ν`, `Z = a_{-j} Y`, `T = A(a_j, Z)`, `d =
e^{-j}`, and the norms on `V` are the `J` norms, for which the first relation is an equality.  For
`ε > 0` there are `C`, `c > 0` and `c₀ > 0` such that outside `ν`-mass `C e^{-cj}` the assertion
`SectionJac` holds for **all** subspaces `S` of `K` simultaneously. -/
theorem eq_9_1 {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k}
    (hFl : ∀ j : ℕ, S.I.IsCanonFlag S.FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl) {l : ℕ}
    (hl : l ≤ S.nB) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c c₀ : ℝ, 0 < c ∧ 0 < c₀ ∧ ∀ j : ℕ, ν {Y | ¬ ∀ S₀ ≤ S.Ksub,
      S.SectionJac j (SL2.aSL (-(j : ℝ)) • Y)
        (colSpan (S.Hk Fl l (SL2.aSL (-(j : ℝ)) • Y)) ⊔ S₀) c₀ (S.Λ l - ε)} ≤
      ENNReal.ofReal (C * Real.exp (-c * j)) := by
  have := S.isProb
  have := S.coverFacts
  have := h.prob
  have hl0 : l ≤ S.dimB := hl.trans (Nat.div_le_self _ _)
  have hl2 : 2 * l ≤ S.dimB := (Nat.mul_le_mul_left 2 hl).trans (Nat.mul_div_le _ _)
  set D : ℕ := l + S.I.G.V.r with hD
  set ξ := ε / (4 * (D + 1)) with hξ
  have hξ0 : 0 < ξ := by positivity
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := h.flag_vol hFl hl0 (half_pos hε)
  obtain ⟨C₄, c₄, hc₄, h₄⟩ := Sat8Rel.liftTail_stratum S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic
    S.hμ.support S.hdich S.huniq (Sat6.hlen S.P.𝔐) S.I S.FI S.osel ν h.uInv h.sys h.height h.ae_good
    Fl hFl l hl ξ hξ0
  set s₁ := 2 + |C₄| with hs₁
  have hs1 : 1 ≤ s₁ := by have := abs_nonneg C₄; linarith
  refine ⟨|C₁| + |C₄| + |C₄| + 0, min (min c₁ c₄) (min c₄ 1), (s₁ ^ (2 * D))⁻¹,
    lt_min (lt_min hc₁ hc₄) (lt_min hc₄ one_pos), by positivity, fun j => ?_⟩
  have hX : ∀ i : ℕ, Measurable fun x : unitAreaLocus S.P.A => SL2.aSL (-(i : ℝ)) • x := fun i =>
    (continuous_const_smul _).measurable
  -- the case of no exception
  have hadd : ENNReal.ofReal (C₁ * Real.exp (-c₁ * j)) + (ENNReal.ofReal (C₄ * Real.exp (-c₄ * j)) +
      ENNReal.ofReal (C₄ * Real.exp (-c₄ * j))) ≤ ENNReal.ofReal ((|C₁| + |C₄| + |C₄| + 0) *
        Real.exp (-min (min c₁ c₄) (min c₄ 1) * j)) := by
    have h := Sat15Mix.exp_add4 (C₁ := C₁) (C₂ := C₄) (C₃ := C₄) (C₄ := 0) (c₁ := c₁) (c₂ := c₄)
      (c₃ := c₄) (c₄ := 1) j
    rwa [zero_mul, ENNReal.ofReal_zero, add_zero, abs_zero] at h
  refine le_trans ?_ hadd
  have h40 := h₄ j 0
  have h4j := h₄ j j
  refine le_trans ?_ (add_le_add (h₁ j) (add_le_add
    ((Measure.le_map_apply (hX 0).aemeasurable _).trans h40)
    ((Measure.le_map_apply (hX j).aemeasurable _).trans h4j)))
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add le_rfl
    (measure_union_le _ _)))
  filter_upwards [h.ae_Pk_transport hFl hl0 j, h.ae_Hk_transport hFl hl2 j] with Y ht1 ht2 hbad
  by_contra hcon
  rw [Set.mem_union, Set.mem_union, not_or, not_or] at hcon
  obtain ⟨g1, g2, g3⟩ := hcon
  replace g1 := (not_not.1 g1).2
  have hY0 : SL2.aSL (-((0 : ℕ) : ℝ)) • Y = Y := by
    rw [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul]
  simp only [Set.mem_preimage, hY0, Set.mem_ofPred_eq, not_exists, not_lt] at g2 g3
  refine hbad ?_
  obtain ⟨⟨c₀, hc₀, hPt⟩, -⟩ := ht1
  obtain ⟨cH, hcH, hHt⟩ := ht2
  set Z : unitAreaLocus S.P.A := SL2.aSL (-(j : ℝ)) • Y with hZ
  set A₁ := S.I.G.relCocycle.A (SL2.aSL (j : ℝ)) Z with hA₁
  have hj0 : SL2.aSL (j : ℝ) * SL2.aSL (-(j : ℝ)) = 1 := by
    rw [SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero]
  have hTT : S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) Z *
      S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Y = 1 := by
    rw [← S.I.G.relCocycle.M_mul, hj0]; exact S.I.G.relCocycle.M_one _
  have hTH : S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) Z * S.Hk Fl l Z = S.Hk Fl l Y * cH := by
    rw [hHt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTT, Matrix.one_mul]
  have hAu : IsUnit A₁.det :=
    isUnit_det_of_symp S.I.G.relCocycle.J_orth (S.I.G.relCocycle.A_symp _ _)
  have hP := S.Pk_pos Fl hl0 Z
  have hAP := gramDet_mul_left_pos hAu ((gramDet_pos_iff _).1 hP)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  -- the slopes at `Z` and at `Y`
  set s := |C₄| * Real.exp (ξ * j) with hs
  have hs0 : 0 ≤ s := by positivity
  have hCs : C₄ * Real.exp (ξ * j) ≤ s :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  have hLZ : ∀ a, eucl (S.I.G.relCocycle.lift Z (S.Pk Fl l Z) *ᵥ a) ≤
      s * eucl (S.Pk Fl l Z *ᵥ a) := fun a =>
    (g3 a).trans (mul_le_mul_of_nonneg_right hCs (eucl_nonneg _))
  have hLY : ∀ a, eucl (S.I.G.relCocycle.lift Y (S.Pk Fl l Y) *ᵥ a) ≤
      s * eucl (S.Pk Fl l Y *ᵥ a) := fun a =>
    (g2 a).trans (mul_le_mul_of_nonneg_right hCs (eucl_nonneg _))
  have hLT : ∀ a, eucl ((S.I.G.relCocycle.C (SL2.aSL (j : ℝ)) Z * S.Pk Fl l Z +
      S.I.G.relCocycle.lift Z (S.Pk Fl l Z)) *ᵥ a) ≤ s * eucl ((A₁ * S.Pk Fl l Z) *ᵥ a) := by
    intro a
    have e := congrArg (· *ᵥ a) hTH
    simp only [← Matrix.mulVec_mulVec] at e
    rw [hatFrame_mulVec, hatFrame_mulVec, RelCocycle.M, extMat_mulVec] at e
    have e1 : A₁ *ᵥ (S.Pk Fl l Z *ᵥ a) = S.Pk Fl l Y *ᵥ (cH *ᵥ a) := by
      funext i
      have := congrFun e (Fin.castAdd _ i)
      rwa [Fin.append_left, Fin.append_left] at this
    have e2 : S.I.G.relCocycle.C (SL2.aSL (j : ℝ)) Z *ᵥ (S.Pk Fl l Z *ᵥ a) +
        S.I.G.relCocycle.lift Z (S.Pk Fl l Z) *ᵥ a =
          S.I.G.relCocycle.lift Y (S.Pk Fl l Y) *ᵥ (cH *ᵥ a) := by
      funext i; have := congrFun e (Fin.natAdd _ i); simpa using this
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1, e2]
    exact hLY _
  intro S₀ hS₀
  -- a frame of `S₀`
  obtain ⟨k, hkr, N, hN, hNS⟩ : ∃ k ≤ S.I.G.V.r, ∃ N : Matrix (Fin S.I.G.V.r) (Fin k) ℝ,
      0 < gramDet N ∧ colSpan N = S₀.map (LinearMap.funLeft ℝ ℝ
        (Fin.natAdd (S.I.G.V.N - 2) : Fin S.I.G.V.r → Fin (S.I.G.V.N - 2 + S.I.G.V.r))) :=
    ⟨_, (Submodule.finrank_le _).trans (by simp), exists_frame_of _⟩
  have hS₀e : ∀ v ∈ S₀, v = Fin.append 0 fun i => v (Fin.natAdd (S.I.G.V.N - 2) i) := by
    intro v hv
    have h0 := hS₀ hv
    funext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · rw [Fin.append_left]; exact congrFun h0 a
    · rw [Fin.append_right]
  obtain ⟨p1, p2, -⟩ := gramDet_blkF_compare hP hN hs0 hLZ
  obtain ⟨-, -, p3⟩ := gramDet_blkF_compare hAP hN hs0 hLT
  refine S.sectionJac_of 
    (F := blkF (S.Pk Fl l Z) (S.I.G.relCocycle.lift Z (S.Pk Fl l Z)) N) p1 ?_ ?_
  · ext v
    rw [mem_colSpan_iff, Submodule.mem_sup]
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨a, b, rfl⟩ : ∃ a b, w = Fin.append a b :=
        ⟨fun i => w (Fin.castAdd _ i), fun i => w (Fin.natAdd _ i), by
          funext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp⟩
      obtain ⟨u, hu, hub⟩ := Submodule.mem_map.1 (hNS ▸ mem_colSpan_iff.2 ⟨b, rfl⟩ :
        N *ᵥ b ∈ S₀.map _)
      refine ⟨S.Hk Fl l Z *ᵥ a, mem_colSpan_iff.2 ⟨a, rfl⟩, u, hu, ?_⟩
      rw [hatFrame_mulVec, blkF_mulVec, hS₀e u hu]
      funext i
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i
      · simp
      · have := congrFun hub a
        simp only [LinearMap.funLeft_apply] at this
        simp [this]
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨a, rfl⟩ := mem_colSpan_iff.1 hy
      obtain ⟨b, hb⟩ := mem_colSpan_iff.1 (hNS.symm ▸ Submodule.mem_map_of_mem hz :
        LinearMap.funLeft ℝ ℝ (Fin.natAdd (S.I.G.V.N - 2)) z ∈ colSpan N)
      refine ⟨Fin.append a b, ?_⟩
      rw [hatFrame_mulVec, blkF_mulVec, hb, hS₀e z hz]
      funext i
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp [LinearMap.funLeft_apply]
  · rw [RelCocycle.M, extMat_mul_blkF]
    -- the loss of the slopes
    have hD1 : 2 * (l + k) ≤ 2 * D := by omega
    have hsD : (2 + s) ^ (2 * (l + k)) ≤ s₁ ^ (2 * D) * Real.exp (ε / 2 * j) := by
      have hE : 1 ≤ Real.exp (ξ * j) := Real.one_le_exp (by positivity)
      have q1 : 2 + s ≤ s₁ * Real.exp (ξ * j) := by rw [hs, hs₁]; nlinarith
      calc (2 + s) ^ (2 * (l + k)) ≤ (2 + s) ^ (2 * D) :=
            pow_le_pow_right₀ (by linarith) hD1
        _ ≤ (s₁ * Real.exp (ξ * j)) ^ (2 * D) := pow_le_pow_left₀ (by positivity) q1 _
        _ = s₁ ^ (2 * D) * Real.exp (((2 * D : ℕ) : ℝ) * (ξ * j)) := by
            rw [mul_pow, ← Real.exp_natCast_mul]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ hj
            rw [hξ, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
            push_cast
            nlinarith
    set K := (2 + s) ^ (2 * (l + k)) with hK
    have hK0 : 0 < K := by positivity
    set gT := gramDet (blkF (A₁ * S.Pk Fl l Z) (S.I.G.relCocycle.C (SL2.aSL (j : ℝ)) Z *
      S.Pk Fl l Z + S.I.G.relCocycle.lift Z (S.Pk Fl l Z)) N)
    set gF := gramDet (blkF (S.Pk Fl l Z) (S.I.G.relCocycle.lift Z (S.Pk Fl l Z)) N)
    have q2 : Real.exp (2 * ((S.Λ l - ε / 2) * j)) * gF ≤ K ^ 2 * gT := by
      calc _ ≤ Real.exp (2 * ((S.Λ l - ε / 2) * j)) * (K * (gramDet (S.Pk Fl l Z) * gramDet N)) :=
            mul_le_mul_of_nonneg_left p2 (Real.exp_pos _).le
        _ = K * ((Real.exp (2 * ((S.Λ l - ε / 2) * j)) * gramDet (S.Pk Fl l Z)) * gramDet N) := by
            ring
        _ ≤ K * (gramDet (A₁ * S.Pk Fl l Z) * gramDet N) := by gcongr
        _ ≤ K * (K * gT) := by gcongr
        _ = _ := by ring
    have hgT : 0 ≤ gT := gramDet_nonneg _
    have q3 : K ^ 2 ≤ (s₁ ^ (2 * D) * Real.exp (ε / 2 * j)) ^ 2 := pow_le_pow_left₀ hK0.le hsD 2
    have q4 := q2.trans (mul_le_mul_of_nonneg_right q3 hgT)
    have e3 : Real.exp (2 * ((S.Λ l - ε / 2) * j)) =
        Real.exp ((S.Λ l - ε) * j) ^ 2 * Real.exp (ε / 2 * j) ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [e3, mul_pow] at q4
    have hE2 : 0 < Real.exp (ε / 2 * j) ^ 2 := by positivity
    have q5 : Real.exp ((S.Λ l - ε) * j) ^ 2 * gF ≤ (s₁ ^ (2 * D)) ^ 2 * gT := by
      refine le_of_mul_le_mul_left ?_ hE2
      linarith
    rw [mul_pow, inv_pow, mul_assoc, inv_mul_le_iff₀ (by positivity)]
    exact q5

/-- **(9.1) at the negative stages** (tex 3627–3655): `D = π⁻¹(span(πx, πy) + E_m)`, `E_m = F_m(Z)`,
`m = 2n - k`, which contains `K`; `Λ = Λ_m = Λ_k`.  Same conventions as in `eq_9_1`; here the
constant is one, since `D ⊇ K` and the lift of `E_m` does not matter. -/
theorem eq_9_1_neg {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k}
    (hFl : ∀ j : ℕ, S.I.IsCanonFlag S.FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl) {m : ℕ}
    (hm : m ≤ S.dimB) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ j : ℕ, ν {Y | ¬ S.SectionJac j (SL2.aSL (-(j : ℝ)) • Y)
        ((colSpan (S.Pk Fl m (SL2.aSL (-(j : ℝ)) • Y))).comap Sat9Rel.bP) 1 (S.Λ m - ε)} ≤
      ENNReal.ofReal (C * Real.exp (-c * j)) := by
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := h.flag_vol hFl hm hε
  refine ⟨C₁, c₁, hc₁, fun j => (measure_mono fun Y hbad => ?_).trans (h₁ j)⟩
  intro hcon
  refine hbad ?_
  replace hcon := hcon.2
  set Z : unitAreaLocus S.P.A := SL2.aSL (-(j : ℝ)) • Y with hZ
  have hP := S.Pk_pos Fl hm Z
  refine S.sectionJac_of (F := blkF (S.Pk Fl m Z) (0 : Matrix (Fin S.I.G.V.r) (Fin m) ℝ)
    (1 : Matrix (Fin S.I.G.V.r) (Fin S.I.G.V.r) ℝ)) (by rwa [gramDet_blkF_one]) ?_ ?_
  · ext v
    rw [mem_colSpan_iff, Submodule.mem_comap, mem_colSpan_iff]
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨a, b, rfl⟩ : ∃ a b, w = Fin.append a b :=
        ⟨fun i => w (Fin.castAdd _ i), fun i => w (Fin.natAdd _ i), by
          funext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp⟩
      exact ⟨a, by rw [blkF_mulVec, Sat9Rel.bP_append]⟩
    · rintro ⟨a, ha⟩
      refine ⟨Fin.append a fun i => v (Fin.natAdd _ i), ?_⟩
      rw [blkF_mulVec, ha, Matrix.zero_mulVec, zero_add, Matrix.one_mulVec]
      funext i
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i
      · rw [Fin.append_left]; rfl
      · rw [Fin.append_right]
  · rw [RelCocycle.M, extMat_mul_blkF, gramDet_blkF_one, gramDet_blkF_one, one_mul,
      ← Real.exp_natCast_mul]
    push_cast
    exact hcon

end Setting

end Sat21
end RationalBilliards
