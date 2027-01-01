/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec11_Lemmas112_114
import RationalBilliards.Statements.Sec05_Proposition53_Lemma56
import RationalBilliards.Sec10_Mixed.WedgeBound
import RationalBilliards.Sec10_Mixed.GrowthAtVisits
import RationalBilliards.Sec11_Relative.FlagAtCentres

/-!
# Lemma 10.1 for the points of a stratum

`Setting.lemma_10_1` (tex 4200–4249): the operator `α P_Y T` of the mixed case, with an exponential
rate outside an event of exponentially small mass, for every measure with the hypotheses of Theorem
1.10 and for all choices of the vectors `v̂`, `z₀`, `p̂`, `q_j` within given bounds.

* `gramDet_le_of_eucl`, `residual_bound`, `alpha_sq_le`, `mixed_core`: linear algebra;
* `hat_transport`: `A(a_{-j}, Y) Ê(Y) = Ê(a_{-j} Y)`, from the uniqueness of the decaying lift.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle MixedCase
open FlatGr StageRelV7 Pencils115

section Alg

variable {d e i l : ℕ}

/-- comparison of the volumes of two frames with the same coordinates -/
theorem gramDet_le_of_eucl (X : Matrix (Fin e) (Fin i) ℝ) {Y : Matrix (Fin d) (Fin i) ℝ}
    (hY : 0 < gramDet Y) {c : ℝ} (hc : 0 ≤ c) (h : ∀ v, eucl (X *ᵥ v) ≤ c * eucl (Y *ᵥ v)) :
    gramDet X ≤ c ^ (2 * i) * gramDet Y := by
  have hdet : IsUnit (Y.transpose * Y).det := isUnit_iff_ne_zero.2 hY.ne'
  set Z : Matrix (Fin e) (Fin d) ℝ := X * ((Y.transpose * Y)⁻¹ * Y.transpose) with hZ
  have e1 : X = Z * Y := by
    rw [hZ, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  rw [e1]
  refine gramDet_mul_le_of_opNorm Z Y hc fun w => ?_
  obtain ⟨a, ha⟩ := exists_orth_residual Y hY w
  have h1 : Y.transpose *ᵥ w = Y.transpose *ᵥ (Y *ᵥ a) := by
    rw [← sub_eq_zero, ← Matrix.mulVec_sub]; exact ha
  have h2 : Z *ᵥ w = X *ᵥ a := by
    have h0 : Z *ᵥ w = Z *ᵥ (Y *ᵥ a) := by
      rw [hZ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h0, Matrix.mulVec_mulVec, ← e1]
  have h3 : (Y *ᵥ a) ⬝ᵥ (Y *ᵥ a) ≤ w ⬝ᵥ w := by
    set r := w - Y *ᵥ a with hr
    have h4 : r ⬝ᵥ (Y *ᵥ a) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ha, zero_dotProduct]
    have h5 : w = r + Y *ᵥ a := by rw [hr]; abel
    rw [h5, add_dotProduct, dotProduct_add, dotProduct_add, h4,
      dotProduct_comm (Y *ᵥ a) r, h4]
    have := dotProduct_self_star_nonneg r
    simp only [star_trivial] at this
    linarith
  rw [h2, ← eucl_sq, ← eucl_sq]
  calc eucl (X *ᵥ a) ^ 2 ≤ (c * eucl (Y *ᵥ a)) ^ 2 := pow_le_pow_left₀ (eucl_nonneg _) (h a) 2
    _ = c ^ 2 * eucl (Y *ᵥ a) ^ 2 := by ring
    _ ≤ c ^ 2 * eucl w ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [eucl_sq, eucl_sq]; exact h3

/-- the squared volume of `[X | b]` is at most that of `X` times `|b - X c|²` -/
theorem gramDet_snoc_le {X : Matrix (Fin d) (Fin i) ℝ} (hX : 0 < gramDet X) (b : Fin d → ℝ)
    (c : Fin i → ℝ) : gramDet (snocCol X b) ≤ gramDet X * eucl (b - X *ᵥ c) ^ 2 := by
  rw [← gramDet_snocCol_sub X b c]
  set b' := b - X *ᵥ c
  obtain ⟨a, ha⟩ := exists_orth_residual X hX b'
  rw [← gramDet_snocCol_sub X b' a, gramDet_snocCol_of_orth _ _ ha, eucl_sq]
  refine mul_le_mul_of_nonneg_left ?_ hX.le
  set r := b' - X *ᵥ a with hr
  have h4 : r ⬝ᵥ (X *ᵥ a) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ha, zero_dotProduct]
  have h5 : b' = r + X *ᵥ a := by rw [hr]; abel
  rw [h5, add_dotProduct, dotProduct_add, dotProduct_add, h4,
    dotProduct_comm (X *ᵥ a) r, h4]
  have := dotProduct_self_star_nonneg (X *ᵥ a)
  simp only [star_trivial] at this
  linarith

/-- **the distance of `T b` to `T X`** (tex 4237–4240): "Dividing the transported wedge norm by the
transported `i`-volume gives the distance of the image to `T Ê_i`" -/
theorem residual_bound (T : Matrix (Fin d) (Fin d) ℝ) {X : Matrix (Fin d) (Fin i) ℝ}
    (hX : 0 < gramDet X) (hTX : 0 < gramDet (T * X)) {N : ℝ} (hN : 0 ≤ N)
    (hw : ∀ G : Matrix (Fin d) (Fin (i + 1)) ℝ, gramDet (T * G) ≤ N * gramDet G)
    (b : Fin d → ℝ) : ∃ c : Fin i → ℝ,
      gramDet (T * X) * eucl (T *ᵥ b - (T * X) *ᵥ c) ^ 2 ≤ N * (gramDet X * eucl b ^ 2) := by
  obtain ⟨c, hc⟩ := exists_orth_residual (T * X) hTX (T *ᵥ b)
  refine ⟨c, ?_⟩
  have h1 := hw (snocCol X b)
  rw [mul_snocCol, ← gramDet_snocCol_sub (T * X) (T *ᵥ b) c, gramDet_snocCol_of_orth _ _ hc,
    ← eucl_sq] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hN)
  have h2 := gramDet_snoc_le hX b 0
  rwa [Matrix.mulVec_zero, sub_zero] at h2

/-- **the size of `α`** (tex 4143–4149): `|α| ≪ ‖T_a : F_Y/G_Y ← F/G‖`, here written with the
volumes of the flag planes `E_ℓ = span P`, `E_{ℓ+1} = span Q`.  `p ∈ E_{ℓ+1}` is at
distance at least `1/M` from `E_ℓ`, and `α A p` is `v` modulo `A E_ℓ`, `|v| ≤ M`. -/
theorem alpha_sq_le (A : Matrix (Fin d) (Fin d) ℝ) {P : Matrix (Fin d) (Fin l) ℝ}
    {Q : Matrix (Fin d) (Fin (l + 1)) ℝ} (hP : 0 < gramDet P) (hQ : 0 < gramDet Q)
    (hAP : 0 < gramDet (A * P)) {c : Matrix (Fin (l + 1)) (Fin l) ℝ} (hc : P = Q * c)
    {a : Fin (l + 1) → ℝ} {α M : ℝ} {v : Fin d → ℝ} {b : Fin l → ℝ}
    (hp : ∀ a', 1 ≤ M * eucl (Q *ᵥ a - P *ᵥ a')) (hα : α ≠ 0)
    (hv : α • (A *ᵥ (Q *ᵥ a)) = v + (A * P) *ᵥ b) (hvM : eucl v ≤ M) :
    α ^ 2 * (gramDet P * gramDet (A * Q)) ≤ M ^ 4 * (gramDet (A * P) * gramDet Q) := by
  have hM : 0 ≤ M := (eucl_nonneg _).trans hvM
  set p := Q *ᵥ a with hpdef
  -- `[P | p] = Q C`
  set C : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ := snocCol c a with hC
  have hQC : snocCol P p = Q * C := by
    rw [hC, CD2.mul_snocCol', ← hc]
  have h1 : gramDet (snocCol P p) = C.det ^ 2 * gramDet Q := by rw [hQC, gramDet_mul_right]
  have h2 : gramDet (snocCol (A * P) (A *ᵥ p)) = C.det ^ 2 * gramDet (A * Q) := by
    rw [← mul_snocCol, hQC, ← Matrix.mul_assoc, gramDet_mul_right]
  -- the lower bound at the source
  obtain ⟨a', ha'⟩ := exists_orth_residual P hP p
  have h3 : gramDet P ≤ M ^ 2 * gramDet (snocCol P p) := by
    rw [← gramDet_snocCol_sub P p a', gramDet_snocCol_of_orth _ _ ha', ← eucl_sq]
    have h := pow_le_pow_left₀ zero_le_one (hp a') 2
    rw [one_pow, mul_pow] at h
    nlinarith
  -- the upper bound at the image
  have h4 : α ^ 2 * gramDet (snocCol (A * P) (A *ᵥ p)) ≤ gramDet (A * P) * M ^ 2 := by
    have h := gramDet_snoc_le hAP (A *ᵥ p) (α⁻¹ • b)
    have e1 : α • (A *ᵥ p - (A * P) *ᵥ (α⁻¹ • b)) = v := by
      rw [smul_sub, hv, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hα, one_smul]; abel
    have e2 : α ^ 2 * eucl (A *ᵥ p - (A * P) *ᵥ (α⁻¹ • b)) ^ 2 = eucl v ^ 2 := by
      rw [← e1, eucl_smul, mul_pow, sq_abs]
    calc α ^ 2 * gramDet (snocCol (A * P) (A *ᵥ p))
        ≤ α ^ 2 * (gramDet (A * P) * eucl (A *ᵥ p - (A * P) *ᵥ (α⁻¹ • b)) ^ 2) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = gramDet (A * P) * eucl v ^ 2 := by rw [← e2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (eucl_nonneg _) hvM 2) hAP.le
  have hAQ : 0 ≤ gramDet (A * Q) := gramDet_nonneg _
  calc α ^ 2 * (gramDet P * gramDet (A * Q))
      ≤ α ^ 2 * (M ^ 2 * gramDet (snocCol P p) * gramDet (A * Q)) := by gcongr
    _ = M ^ 2 * (α ^ 2 * gramDet (snocCol (A * P) (A *ᵥ p))) * gramDet Q := by rw [h1, h2]; ring
    _ ≤ M ^ 2 * (gramDet (A * P) * M ^ 2) * gramDet Q := by gcongr
    _ = _ := by ring

/-- **The core of Lemma 10.1** (tex 4210–4249), deterministic.  `T = [[A, 0], [*, 1]]` on
`𝓑 = B ⊕ K`, `π` the projection to `B`, `ω` the form of `B`.  `Hl, Hi` are frames of `Ê_ℓ`,
`Ê_{ℓ+1}` at the earlier point with absolute parts `P, Q`.  `Pc v = P_Y v + Ω(πv, u)/Ω(πv̂, u) ζ`
kills `T Ê_{ℓ+1}`, so `α P_Y T w + ζ Ω(πw, q)/Ω(πp̂, q) = α Pc (T w - T e)` for every
`e ∈ Ê_{ℓ+1}`, and the distance of `T w` to `T Ê_{ℓ+1}` is bounded by the volumes. -/
theorem mixed_core {r e : ℕ} (T : Matrix (Fin (d + r)) (Fin (d + r)) ℝ)
    (A J : Matrix (Fin d) (Fin d) ℝ) (hJ : A.transpose * J * A = J)
    (hTA : ∀ v, Sat9Rel.bP (T *ᵥ v) = A *ᵥ Sat9Rel.bP v)
    {Hl : Matrix (Fin (d + r)) (Fin l) ℝ} {Hi : Matrix (Fin (d + r)) (Fin (l + 1)) ℝ}
    {P : Matrix (Fin d) (Fin l) ℝ} {Q : Matrix (Fin d) (Fin (l + 1)) ℝ}
    (hHl : ∀ a, Sat9Rel.bP (Hl *ᵥ a) = P *ᵥ a) (hHi : ∀ a, Sat9Rel.bP (Hi *ᵥ a) = Q *ᵥ a)
    (hP : 0 < gramDet P) (hQ : 0 < gramDet Q) (hAP : 0 < gramDet (A * P))
    (hAQ : 0 < gramDet (A * Q)) {c : Matrix (Fin (l + 1)) (Fin l) ℝ} (hc : Hl = Hi * c)
    {N s : ℝ} (hN : 0 ≤ N) (hs : 0 ≤ s)
    (hw : ∀ G : Matrix (Fin (d + r)) (Fin (l + 1 + 1)) ℝ, gramDet (T * G) ≤ N * gramDet G)
    (hsl : ∀ a, eucl (Hi *ᵥ a) ≤ s * eucl (Q *ᵥ a))
    {M α : ℝ} (Py : Matrix (Fin e) (Fin (d + r)) ℝ) {vh z₀ : Fin (d + r) → ℝ} {u q : Fin d → ℝ}
    {a : Fin (l + 1) → ℝ} {b : Fin l → ℝ} {lq : ℝ}
    (hPyE : ∀ a, Py *ᵥ (T *ᵥ (Hl *ᵥ a)) = 0) (hPyv : Py *ᵥ (vh + z₀) = 0)
    (huE : ∀ a, (A *ᵥ (P *ᵥ a)) ⬝ᵥ (J *ᵥ u) = 0) (hvu : Sat9Rel.bP vh ⬝ᵥ (J *ᵥ u) ≠ 0)
    (hM1 : ∀ v, eucl (Py *ᵥ v) ≤ M * eucl v) (hM2 : eucl (Py *ᵥ z₀) ≤ M)
    (hM3 : eucl (Sat9Rel.bP vh) ≤ M)
    (hM4 : ∀ w, |w ⬝ᵥ (J *ᵥ u)| ≤ M * |Sat9Rel.bP vh ⬝ᵥ (J *ᵥ u)| * eucl w)
    (hα : α ≠ 0) (hp : ∀ a', 1 ≤ M * eucl (Q *ᵥ a - P *ᵥ a'))
    (hv : α • (T *ᵥ (Hi *ᵥ a)) = vh + T *ᵥ (Hl *ᵥ b)) (hlq : lq ≠ 0) (hq : A *ᵥ q = lq • u)
    (w : Fin (d + r) → ℝ) :
    eucl (α • (Py *ᵥ (T *ᵥ w)) + ((Sat9Rel.bP w ⬝ᵥ (J *ᵥ q)) /
        (Sat9Rel.bP (Hi *ᵥ a) ⬝ᵥ (J *ᵥ q))) • (Py *ᵥ z₀)) ^ 2 *
      (gramDet P * gramDet (A * Q) ^ 2) ≤
      M ^ 4 * (M + M ^ 2) ^ 2 * (N * s ^ (2 * (l + 1))) *
        (gramDet (A * P) * gramDet Q ^ 2) * eucl w ^ 2 := by
  have hM : 0 ≤ M := (eucl_nonneg _).trans hM2
  -- the pairing is transported
  have hform : ∀ x y : Fin d → ℝ, (A *ᵥ x) ⬝ᵥ (J *ᵥ (A *ᵥ y)) = x ⬝ᵥ (J *ᵥ y) := by
    intro x y
    conv_rhs => rw [← hJ]
    rw [Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hpq : ∀ x : Fin d → ℝ, x ⬝ᵥ (J *ᵥ q) = lq * ((A *ᵥ x) ⬝ᵥ (J *ᵥ u)) := by
    intro x
    rw [← hform x q, hq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hPQ : P = Q * c := by
    refine FlatGr.mat_ext_mulVec fun x => ?_
    rw [← hHl, hc, ← Matrix.mulVec_mulVec, hHi, Matrix.mulVec_mulVec]
  set ω₀ := Sat9Rel.bP vh ⬝ᵥ (J *ᵥ u) with hω₀
  -- `α A p = π v̂` modulo `A E_ℓ`
  have hv' : α • (A *ᵥ (Q *ᵥ a)) = Sat9Rel.bP vh + (A * P) *ᵥ b := by
    have h := congrArg Sat9Rel.bP hv
    rwa [map_smul, map_add, hTA, hTA, hHi, hHl, Matrix.mulVec_mulVec _ A P] at h
  have hαp : α * ((A *ᵥ (Q *ᵥ a)) ⬝ᵥ (J *ᵥ u)) = ω₀ := by
    have h := congrArg (· ⬝ᵥ (J *ᵥ u)) hv'
    simp only [smul_dotProduct, smul_eq_mul, add_dotProduct] at h
    rwa [← Matrix.mulVec_mulVec, huE, add_zero] at h
  -- the corrected projection
  let Pc : (Fin (d + r) → ℝ) → (Fin e → ℝ) := fun v =>
    Py *ᵥ v + ((Sat9Rel.bP v ⬝ᵥ (J *ᵥ u)) / ω₀) • (Py *ᵥ z₀)
  have hPcs : ∀ x y, Pc (x - y) = Pc x - Pc y := by
    intro x y
    simp only [Pc, map_sub, Matrix.mulVec_sub, sub_dotProduct, sub_div, sub_smul]
    abel
  have hPcn : ∀ v, eucl (Pc v) ≤ (M + M ^ 2) * eucl v := by
    intro v
    refine (eucl_add_le _ _).trans ?_
    have h1 := hM4 (Sat9Rel.bP v)
    have h2 : |(Sat9Rel.bP v ⬝ᵥ (J *ᵥ u)) / ω₀| ≤ M * eucl v := by
      rw [abs_div, div_le_iff₀ (abs_pos.2 hvu)]
      calc _ ≤ M * |ω₀| * eucl (Sat9Rel.bP v) := h1
        _ ≤ M * |ω₀| * eucl v :=
          mul_le_mul_of_nonneg_left (Sat9Rel.eucl_bP_le v) (by positivity)
        _ = _ := by ring
    rw [eucl_smul]
    have h3 := mul_le_mul h2 hM2 (eucl_nonneg _) (mul_nonneg hM (eucl_nonneg v))
    nlinarith [hM1 v]
  -- it kills `T Ê_{ℓ+1}`
  have hk1 : ∀ x, Pc (T *ᵥ (Hl *ᵥ x)) = 0 := by
    intro x
    simp only [Pc]
    rw [hPyE, hTA, hHl, huE, zero_div, zero_smul, add_zero]
  have hk2 : Pc vh = 0 := by
    simp only [Pc]
    rw [← hω₀, div_self hvu, one_smul, ← Matrix.mulVec_add, hPyv]
  have hk3 : Pc (T *ᵥ (Hi *ᵥ a)) = 0 := by
    have e1 : T *ᵥ (Hi *ᵥ a) = α⁻¹ • vh + T *ᵥ (Hl *ᵥ (α⁻¹ • b)) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add, ← hv, smul_smul,
        inv_mul_cancel₀ hα, one_smul]
    have e2 : Pc (α⁻¹ • vh + T *ᵥ (Hl *ᵥ (α⁻¹ • b))) =
        α⁻¹ • Pc vh + Pc (T *ᵥ (Hl *ᵥ (α⁻¹ • b))) := by
      simp only [Pc, map_add, map_smul, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
        smul_dotProduct, smul_eq_mul, add_div, add_smul, smul_add, smul_smul, mul_div_assoc]
      abel
    rw [e1, e2, hk1, hk2, smul_zero, add_zero]
  -- `Ê_{ℓ+1} = Ê_ℓ + ℝ p̂`
  have hCdet : IsUnit (snocCol c a).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    rw [CD2.snocCol_mulVec] at hx
    set t := x (Fin.last l)
    have h1 : P *ᵥ (fun k => x k.castSucc) + t • (Q *ᵥ a) = 0 := by
      rw [hPQ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_add, hx,
        Matrix.mulVec_zero]
    have ht : t = 0 := by
      have h2 := congrArg (fun y => (A *ᵥ y) ⬝ᵥ (J *ᵥ u)) h1
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, huE, zero_add,
        smul_dotProduct, smul_eq_mul, Matrix.mulVec_zero, zero_dotProduct] at h2
      refine (mul_eq_zero.1 h2).resolve_right fun h3 => hvu ?_
      rw [← hαp, h3, mul_zero]
    rw [ht, zero_smul, add_zero] at h1
    have h3 : (fun k => x (Fin.castSucc k)) = 0 :=
      (gramDet_pos_iff P).1 hP (by rw [h1, Matrix.mulVec_zero])
    refine hx0 (funext fun k => ?_)
    refine Fin.lastCases ht (fun k => ?_) k
    exact congrFun h3 k
  have hk4 : ∀ x, Pc (T *ᵥ (Hi *ᵥ x)) = 0 := by
    intro x
    obtain ⟨y, rfl⟩ : ∃ y, snocCol c a *ᵥ y = x :=
      ⟨(snocCol c a)⁻¹ *ᵥ x, by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hCdet, Matrix.one_mulVec]⟩
    have e1 : T *ᵥ (Hi *ᵥ (snocCol c a *ᵥ y)) =
        T *ᵥ (Hl *ᵥ fun k => y k.castSucc) - (-y (Fin.last l)) • (T *ᵥ (Hi *ᵥ a)) := by
      rw [CD2.snocCol_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← hc, Matrix.mulVec_smul,
        Matrix.mulVec_add, Matrix.mulVec_smul, neg_smul, sub_neg_eq_add]
    have e2 : ∀ (t : ℝ) v, Pc (t • v) = t • Pc v := by
      intro t v
      simp only [Pc, map_smul, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul, smul_add,
        smul_smul, mul_div_assoc]
    rw [e1, hPcs, hk1, e2, hk3, smul_zero, sub_zero]
  -- the volumes
  have hTHi : ∀ x, Sat9Rel.bP ((T * Hi) *ᵥ x) = (A * Q) *ᵥ x := by
    intro x
    rw [← Matrix.mulVec_mulVec, hTA, hHi, Matrix.mulVec_mulVec]
  have hTX : gramDet (A * Q) ≤ gramDet (T * Hi) := by
    by_cases h0 : 0 < gramDet (T * Hi)
    · have h := gramDet_le_of_eucl (A * Q) h0 zero_le_one fun v => by
        rw [one_mul, ← hTHi]; exact Sat9Rel.eucl_bP_le _
      rwa [one_pow, one_mul] at h
    · refine absurd ((gramDet_pos_iff _).2 fun x y hxy => ?_) h0
      refine (gramDet_pos_iff _).1 hAQ ?_
      rw [← hTHi, ← hTHi]; exact congrArg _ hxy
  have hXp : 0 < gramDet Hi := by
    refine (gramDet_pos_iff _).2 fun x y hxy => (gramDet_pos_iff _).1 hQ ?_
    rw [← hHi, ← hHi]; exact congrArg _ hxy
  have hX : gramDet Hi ≤ s ^ (2 * (l + 1)) * gramDet Q := gramDet_le_of_eucl Hi hQ hs hsl
  obtain ⟨x, hx⟩ := residual_bound T hXp (hAQ.trans_le hTX) hN hw w
  -- the operator
  have hop : α • (Py *ᵥ (T *ᵥ w)) + ((Sat9Rel.bP w ⬝ᵥ (J *ᵥ q)) /
      (Sat9Rel.bP (Hi *ᵥ a) ⬝ᵥ (J *ᵥ q))) • (Py *ᵥ z₀) =
        α • Pc (T *ᵥ w - (T * Hi) *ᵥ x) := by
    rw [hPcs, ← Matrix.mulVec_mulVec, hk4, sub_zero]
    simp only [Pc, smul_add, smul_smul]
    congr 2
    rw [hpq, hpq, hHi, hTA, mul_div_mul_left _ _ hlq, ← hαp]
    rw [← hαp] at hvu
    have h1 := left_ne_zero_of_mul hvu
    have h2 := right_ne_zero_of_mul hvu
    field_simp
  rw [hop, eucl_smul, mul_pow, sq_abs]
  set ρ := T *ᵥ w - (T * Hi) *ᵥ x
  have hal := alpha_sq_le A hP hQ hAP hPQ hp hα hv' hM3
  have hPcρ : eucl (Pc ρ) ^ 2 ≤ (M + M ^ 2) ^ 2 * eucl ρ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (eucl_nonneg _) (hPcn ρ) 2
  have hρ2 : gramDet (A * Q) * eucl ρ ^ 2 ≤
      N * (s ^ (2 * (l + 1)) * gramDet Q * eucl w ^ 2) :=
    (mul_le_mul_of_nonneg_right hTX (sq_nonneg _)).trans (hx.trans (by gcongr))
  have hK : 0 ≤ (M + M ^ 2) ^ 2 := sq_nonneg _
  calc α ^ 2 * eucl (Pc ρ) ^ 2 * (gramDet P * gramDet (A * Q) ^ 2)
      ≤ α ^ 2 * ((M + M ^ 2) ^ 2 * eucl ρ ^ 2) * (gramDet P * gramDet (A * Q) ^ 2) := by gcongr
    _ = (M + M ^ 2) ^ 2 * (α ^ 2 * (gramDet P * gramDet (A * Q))) *
          (gramDet (A * Q) * eucl ρ ^ 2) := by ring
    _ ≤ (M + M ^ 2) ^ 2 * (M ^ 4 * (gramDet (A * P) * gramDet Q)) *
          (N * (s ^ (2 * (l + 1)) * gramDet Q * eucl w ^ 2)) := by gcongr
    _ = _ := by ring

end Alg

section Lift

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {d r n : ℕ}

lemma hatFrame_mulVec (R : RelCocycle Ω d r) (x : Ω) (P : Matrix (Fin d) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    RelPins.hatFrame R x P *ᵥ v = Fin.append (P *ᵥ v) (R.lift x P *ᵥ v) := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    simp [RelPins.hatFrame, Matrix.mulVec, dotProduct]

/-- the kernel coordinate after `L` backward steps, with the shear of `a_{-L}` -/
lemma kerCoord_eq_C (R : RelCocycle Ω d r) (x : Ω) (P : Matrix (Fin d) (Fin n) ℝ) (L : ℕ)
    (v : Fin n → ℝ) (z : Fin r → ℝ) :
    kerCoord (R.stepA x) (R.stepC x) P L v z =
      z + R.C (SL2.aSL (-(L : ℝ))) x *ᵥ (P *ᵥ v) := by
  rw [kerCoord, L57R.RelCocycle.C_aSL_neg_nat, Matrix.sum_mulVec]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **`A(a_{-j}, Y) Ê(Y) = Ê(a_{-j} Y)`** (tex 1740–1745): the backward transport of the decaying
lift over a plane is the decaying lift over the transported plane, by uniqueness -/
theorem hat_transport (R : RelCocycle Ω d r) (x : Ω) (j : ℕ) {P Q : Matrix (Fin d) (Fin n) ℝ}
    {c : Matrix (Fin n) (Fin n) ℝ} (hQ : Q = R.A (SL2.aSL (-(j : ℝ))) x * P * c)
    (huniq : ∀ (v : Fin n → ℝ) (z : Fin r → ℝ), Tendsto (fun L : ℕ =>
      kerCoord (R.stepA x) (R.stepC x) P L v z) atTop (𝓝 0) → z = R.lift x P *ᵥ v)
    (hdec : ∀ v : Fin n → ℝ, Tendsto (fun L : ℕ => kerCoord (R.stepA (SL2.aSL (-(j : ℝ)) • x))
      (R.stepC (SL2.aSL (-(j : ℝ)) • x)) Q L v (R.lift (SL2.aSL (-(j : ℝ)) • x) Q *ᵥ v))
        atTop (𝓝 0)) :
    RelPins.hatFrame R (SL2.aSL (-(j : ℝ)) • x) Q =
      R.M (SL2.aSL (-(j : ℝ))) x * RelPins.hatFrame R x P * c := by
  set y := SL2.aSL (-(j : ℝ)) • x with hy
  refine FlatGr.mat_ext_mulVec fun v => ?_
  have hQv : Q *ᵥ v = R.A (SL2.aSL (-(j : ℝ))) x *ᵥ (P *ᵥ (c *ᵥ v)) := by
    rw [hQ]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have key := huniq (c *ᵥ v)
    (R.lift y Q *ᵥ v - R.C (SL2.aSL (-(j : ℝ))) x *ᵥ (P *ᵥ (c *ᵥ v))) (by
      refine (tendsto_add_atTop_iff_nat j).1 ((hdec v).congr fun L => ?_)
      rw [kerCoord_eq_C, kerCoord_eq_C, add_comm L j, SL2.aSL_neg_nat_add j L, R.C_mul,
        Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hQv]
      abel)
  rw [hatFrame_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hatFrame_mulVec,
    RelCocycle.M, extMat_mulVec, hQv, ← key, add_sub_cancel]

end Lift

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- (D) a frame of `E_k(x) = F_k(x) ⊂ B`, in Hodge-orthonormal coordinates of `B` -/
noncomputable abbrev Pk (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) (k : ℕ)
    (x : unitAreaLocus S.P.A) : Matrix (Fin (S.I.G.V.N - 2)) (Fin k) ℝ :=
  S.I.canonFrames S.FI Fl k x

/-- (D) a frame of `Ê_k(x) ⊂ 𝓑 = B ⊕ K`, the decaying lift of `E_k(x)` (the series (5.2)) -/
noncomputable abbrev Hk (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) (k : ℕ)
    (x : unitAreaLocus S.P.A) : Matrix (Fin (S.I.G.V.N - 2 + S.I.G.V.r)) (Fin k) ℝ :=
  RelPins.hatFrame S.I.G.relCocycle x (S.Pk Fl k x)

theorem Pk_eq (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) {k : ℕ} (hk : k ≤ S.dimB)
    (x : unitAreaLocus S.P.A) : S.Pk Fl k x = relFrame S.FI k (Fl k hk) x := by
  have hk' : k ≤ S.I.G.V.N - 2 := hk
  simp only [StratumInputs.canonFrames, hk', ↓reduceDIte]

theorem Pk_pos (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) {k : ℕ} (hk : k ≤ S.dimB)
    (x : unitAreaLocus S.P.A) : 0 < gramDet (S.Pk Fl k x) :=
  (gramDet_pos_iff _).2 (S.I.canonFrames_injective S.FI Fl hk x)

variable {S} in
/-- the frames of the flag are transported (Proposition 5.3 (i): the flag is equivariant) -/
theorem Initial.ae_Pk_transport {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k}
    (hFl : ∀ j : ℕ, S.I.IsCanonFlag S.FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl) {k : ℕ}
    (hk : k ≤ S.dimB) (j : ℕ) :
    ∀ᵐ Y ∂ν, (∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧
      S.Pk Fl k (SL2.aSL (-(j : ℝ)) • Y) =
        S.I.G.relCocycle.A (SL2.aSL (-(j : ℝ))) Y * S.Pk Fl k Y * c) ∧
      gramDet (S.I.G.relCocycle.A (SL2.aSL (-(j : ℝ))) Y * S.Pk Fl k Y) =
        Real.exp (2 * S.logJacB (SL2.aSL (-(j : ℝ))) (Fl k hk (τB S.FI Y))) *
          gramDet (S.Pk Fl k Y) := by
  have := h.prob
  have hFl0 : S.I.IsCanonFlag S.FI ν Fl := by
    have h0 := hFl 0
    simpa only [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul, Measure.map_id'] using h0
  have h1 := ae_of_ae_map (measurable_τB S.FI).aemeasurable
    (FlagFlow.canonFlag_map_aSL S.I S.FI ν h.ae_good hFl0 (-(j : ℝ)) (hFl j) k hk)
  filter_upwards [h1, h.ae_good] with Y hfl hY
  have hπ : piB S.FI k (Fl k hk (τB S.FI Y)).1 = τB S.FI Y := hFl0.2.1 k hk _
  have e1 : S.I.G.relCocycle.A (SL2.aSL (-(j : ℝ))) Y * S.Pk Fl k Y =
      (orthB S.FI (SL2.aSL (-(j : ℝ)) • Y)).transpose *
        (cocB S.FI (SL2.aSL (-(j : ℝ))) (τB S.FI Y) * frS S.FI k (Fl k hk (τB S.FI Y)).1) := by
    rw [S.Pk_eq Fl hk]
    exact balCocycle_mul_relFrame S.FI k _ hY _
  have hO : ∀ x, (orthB S.FI x).transpose.transpose * (orthB S.FI x).transpose = 1 := fun x => by
    rw [Matrix.transpose_transpose]; exact orthB_mul_transpose S.FI x
  constructor
  · obtain ⟨c, hcu, hfr⟩ := frS_smul_bSub S.FI (SL2.aSL (-(j : ℝ))) (Fl k hk (τB S.FI Y))
    refine ⟨c, hcu, ?_⟩
    rw [e1, S.Pk_eq Fl hk, relFrame, τB_smul S.FI _ hY, hfl, hfr, hπ]
    simp only [Matrix.mul_assoc]
  · rw [e1, gramDet_orthogonal_mul (hO _), S.Pk_eq Fl hk, relFrame, gramDet_orthogonal_mul (hO _)]
    have h2 : S.logJacB (SL2.aSL (-(j : ℝ))) (Fl k hk (τB S.FI Y)) =
        logJac (cocB S.FI (SL2.aSL (-(j : ℝ))) (τB S.FI Y))
          (frS S.FI k (Fl k hk (τB S.FI Y)).1) := by
      have h3 := (stratumPlaneBundle S.FI k (fun a : S.Loci => a.1) S.ht S.ht_reg S.loc₀ hk).c_eq
        (SL2.aSL (-(j : ℝ))) (Fl k hk (τB S.FI Y))
      change _ = logJac (cocB S.FI (SL2.aSL (-(j : ℝ))) (piB S.FI k _)) _ at h3
      rw [hπ] at h3
      exact h3
    have hp1 : 0 < gramDet (frS S.FI k (Fl k hk (τB S.FI Y)).1) :=
      (stratumPlaneBundle S.FI k (fun a : S.Loci => a.1) S.ht S.ht_reg S.loc₀ hk).frame_pos _
    have hp2 : 0 < gramDet (cocB S.FI (SL2.aSL (-(j : ℝ))) (τB S.FI Y) *
        frS S.FI k (Fl k hk (τB S.FI Y)).1) := gramDet_Abw_pos S.FI j (τB S.FI Y) _
    rw [h2, logJac, mul_div_cancel₀ _ two_ne_zero, Real.exp_sub, Real.exp_log hp2,
      Real.exp_log hp1, div_mul_cancel₀ _ hp1.ne']

variable {S} in
/-- **the volumes of the flag planes along the orbit** (Proposition 5.3 (ii)), read forward from the
earlier point `Z = a_{-j} Y`: `Jac(T_a|_{E_k(Z)}) = e^{(Λ_k ± ε) j}` outside mass `C e^{-cj}` -/
theorem Initial.flag_vol {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k}
    (hFl : ∀ j : ℕ, S.I.IsCanonFlag S.FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl) {k : ℕ}
    (hk : k ≤ S.dimB) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ j : ℕ, ν {Y | ¬ (
      gramDet (S.I.G.relCocycle.A (SL2.aSL (j : ℝ)) (SL2.aSL (-(j : ℝ)) • Y) *
        S.Pk Fl k (SL2.aSL (-(j : ℝ)) • Y)) ≤
          Real.exp (2 * ((S.Λ k + ε) * j)) * gramDet (S.Pk Fl k (SL2.aSL (-(j : ℝ)) • Y)) ∧
      Real.exp (2 * ((S.Λ k - ε) * j)) * gramDet (S.Pk Fl k (SL2.aSL (-(j : ℝ)) • Y)) ≤
        gramDet (S.I.G.relCocycle.A (SL2.aSL (j : ℝ)) (SL2.aSL (-(j : ℝ)) • Y) *
          S.Pk Fl k (SL2.aSL (-(j : ℝ)) • Y)))} ≤ ENNReal.ofReal (C * Real.exp (-c * j)) := by
  have := h.prob
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨0, 1, one_pos, fun j => ?_⟩
    have e0 : ∀ X : Matrix (Fin (S.I.G.V.N - 2)) (Fin 0) ℝ, gramDet X = 1 := fun X => by
      rw [gramDet]; exact Matrix.det_isEmpty
    have hΛ0 : S.Λ 0 = 0 := S.I.Λ_zero
    have hempty : ∀ Y : unitAreaLocus S.P.A, (
      gramDet (S.I.G.relCocycle.A (SL2.aSL (j : ℝ)) (SL2.aSL (-(j : ℝ)) • Y) *
        S.Pk Fl 0 (SL2.aSL (-(j : ℝ)) • Y)) ≤
          Real.exp (2 * ((S.Λ 0 + ε) * j)) * gramDet (S.Pk Fl 0 (SL2.aSL (-(j : ℝ)) • Y)) ∧
      Real.exp (2 * ((S.Λ 0 - ε) * j)) * gramDet (S.Pk Fl 0 (SL2.aSL (-(j : ℝ)) • Y)) ≤
        gramDet (S.I.G.relCocycle.A (SL2.aSL (j : ℝ)) (SL2.aSL (-(j : ℝ)) • Y) *
          S.Pk Fl 0 (SL2.aSL (-(j : ℝ)) • Y))) := fun Y => by
      rw [e0, e0, hΛ0, mul_one, mul_one]
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      exact ⟨Real.one_le_exp (by positivity), Real.exp_le_one_iff.2 (by nlinarith)⟩
    refine (measure_mono_null (fun Y hY => ?_) measure_empty).le.trans zero_le
    exact hY (hempty Y)
  obtain ⟨C, c, hc, H⟩ := (S.prop_5_3_ii h Fl hFl hk0 hk).2 ε hε
  refine ⟨C, c, hc, fun j => ?_⟩
  have h0 := (H 0 j).1
  have e0 : S.lawAt ν 0 = ν := by
    simp only [lawAt, Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul, Measure.map_id']
  rw [e0] at h0
  have hp : IsProbabilityMeasure (ν.map (τB S.FI)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_τB S.FI).aemeasurable).2 inferInstance
  set Bad : Set S.Base :=
    {Y | ε * j < |S.logJacB (SL2.aSL (-(j : ℝ))) (Fl k hk Y) + j * S.Λ k|} with hBad
  have h2 : (ν.map (τB S.FI)) Bad ≤ ENNReal.ofReal (C * Real.exp (-c * j)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ Bad)]
    exact ENNReal.ofReal_le_ofReal h0
  refine le_trans ?_ ((Measure.le_map_apply (measurable_τB S.FI).aemeasurable Bad).trans h2)
  refine measure_mono_ae ?_
  filter_upwards [h.ae_Pk_transport hFl hk j] with Y hY hbad
  obtain ⟨⟨b, hbu, hb⟩, hvol⟩ := hY
  by_contra hno
  have hno' : |S.logJacB (SL2.aSL (-(j : ℝ))) (Fl k hk (τB S.FI Y)) + j * S.Λ k| ≤ ε * j :=
    not_lt.1 hno
  refine hbad ?_
  rw [hb]
  set A₁ := S.I.G.relCocycle.A (SL2.aSL (-(j : ℝ))) Y with hA₁
  have hAA : S.I.G.relCocycle.A (SL2.aSL (j : ℝ)) (SL2.aSL (-(j : ℝ)) • Y) * A₁ = 1 := by
    rw [hA₁, ← S.I.G.relCocycle.A_mul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero,
      S.I.G.relCocycle.A_one]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hAA, Matrix.one_mul, gramDet_mul_right,
    gramDet_mul_right, hvol]
  set t := S.logJacB (SL2.aSL (-(j : ℝ))) (Fl k hk (τB S.FI Y))
  have hG := (S.Pk_pos Fl hk Y).le
  obtain ⟨h3, h4⟩ := abs_le.1 hno'
  have hD : 0 ≤ b.det ^ 2 * gramDet (S.Pk Fl k Y) := mul_nonneg (sq_nonneg _) hG
  constructor
  · calc b.det ^ 2 * gramDet (S.Pk Fl k Y) = 1 * (b.det ^ 2 * gramDet (S.Pk Fl k Y)) :=
          (one_mul _).symm
      _ ≤ (Real.exp (2 * ((S.Λ k + ε) * j)) * Real.exp (2 * t)) *
            (b.det ^ 2 * gramDet (S.Pk Fl k Y)) := by
          refine mul_le_mul_of_nonneg_right ?_ hD
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith)
      _ = _ := by ring
  · calc _ = (Real.exp (2 * ((S.Λ k - ε) * j)) * Real.exp (2 * t)) *
            (b.det ^ 2 * gramDet (S.Pk Fl k Y)) := by ring
      _ ≤ 1 * (b.det ^ 2 * gramDet (S.Pk Fl k Y)) := by
          refine mul_le_mul_of_nonneg_right ?_ hD
          rw [← Real.exp_add]
          exact Real.exp_le_one_iff.2 (by linarith)
      _ = _ := one_mul _

variable {S} in
/-- **`T Ê_k(Z) = Ê_k(Y)`** for the lifted flag, `k ≤ n` -/
theorem Initial.ae_Hk_transport {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k}
    (hFl : ∀ j : ℕ, S.I.IsCanonFlag S.FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl) {k : ℕ}
    (hk : 2 * k ≤ S.dimB) (j : ℕ) :
    ∀ᵐ Y ∂ν, ∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧
      S.Hk Fl k (SL2.aSL (-(j : ℝ)) • Y) =
        S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Y * S.Hk Fl k Y * c := by
  have hk1 : k ≤ S.dimB := by omega
  have hX : Measurable fun x : unitAreaLocus S.P.A => SL2.aSL (-(j : ℝ)) • x :=
    (continuous_const_smul _).measurable
  have hFl0 : S.I.IsCanonFlag S.FI ν Fl := by
    have h0 := hFl 0
    simpa only [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul, Measure.map_id'] using h0
  filter_upwards [h.ae_Pk_transport hFl hk1 j, hFl0.2.2.2.2.2,
    ae_of_ae_map hX.aemeasurable (hFl j).2.2.2.2.2] with Y h1 h2 h3
  obtain ⟨⟨c, hc, hP⟩, -⟩ := h1
  refine ⟨c, hc, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · ext i a; exact a.elim0
  obtain ⟨-, -, huniq⟩ := h2.1 k hk0 hk
  obtain ⟨hlam, hdec, -⟩ := h3.1 k hk0 hk
  rw [← S.Pk_eq Fl hk1] at huniq
  rw [← S.Pk_eq Fl hk1] at hdec
  refine hat_transport S.I.G.relCocycle Y j hP huniq fun v => ?_
  set δ := S.I.Λ k - S.I.Λ (k - 1) with hδ
  have hδ0 : 0 < δ := sub_pos.2 hlam
  have h4 : Tendsto (fun L : ℕ => Real.exp (-(δ - δ / 2) * L) * ‖v‖) atTop (𝓝 0) := by
    have h5 : Tendsto (fun L : ℕ => Real.exp (-(δ - δ / 2) * L)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (by linarith))
    simpa using h5.mul_const ‖v‖
  refine squeeze_zero_norm' ?_ h4
  filter_upwards [hdec (δ / 2) (by positivity)] with L hL using hL v

/-- **Lemma 10.1, (10.2)** (tex 4200–4249), the mixed case `0 ≤ ℓ < n`, `i = ℓ + 1`: "Let `q_j` be
the pulled-back representative of `F/G` normalized in the earlier chart […].  For any bounded row
`w`, on restrictions of arbitrarily high averaged probability,
`α P_Y T w = -z₀ Ω(w, q_j)/Ω(p, q_j) + o(1)`."

`ν` is a measure with the hypotheses of Theorem 1.10, `F_•` a canonical flag of all `(a_{-j})_* ν`,
`Y ∼ ν`, `Z = a_{-j} Y`, `T = A(a_j, Z)` on `𝓑 = B ⊕ K`, `T_a` its part on `B`, `π` the projection
to `B` (`bP`).  Proved with the rate of the paper's proof: for every `η > 0` there are `C`, `c > 0`,
and for every bound `M` a constant `K_M`, such that for every `j`, outside an event of `ν`-mass
`C e^{-cj}`, the error is at most `K_M e^{-(δ_i - η) j} |w|`, `δ_i = λ_i - max(λ_{i+1}, 0) > 0`,
**for all** data
* at `Y`: `v̂`; `z₀`; a vector `u ∈ B` with `Ω(E_ℓ(Y), u) = 0` (that is `u ∈ F_Y = F_{2n-ℓ}(Y)`) and
  `Ω(πv̂, u) ≠ 0` (`u ∉ G_Y`), a representative of `F_Y/G_Y`; `P_Y`, the restriction to `𝓑` of a
  linear map that kills `Ê_ℓ(Y)` and `v̂ + z₀`, in orthonormal coordinates of its target.  (`P_Y z₀`
  is `z₀`, since `P_Y` fixes `Q`; the hypothesis `P_Y (v̂ + z₀) = 0` is the "exact definition of
  `P_Y`".  On the tautological plane both sides of (10.2) vanish, so `w ∈ 𝓑` is no restriction.)
* at `Z`: `α ≠ 0`; `p̂ ∈ Ê_{ℓ+1}(Z)` with `α T p̂ = v̂` modulo `Ê_ℓ(Y)`; `q` with `T_a q` a nonzero
  multiple of `u` (any normalization of `q_j`);
* the bounds of the terminal and earlier truncations: `‖P_Y‖ ≤ M`, `|P_Y z₀| ≤ M`, `|πv̂| ≤ M`,
  `|Ω(w, u)| ≤ M |Ω(πv̂, u)| |w|` ("its absolute quotient norm away from zero") and
  `dist(πp̂, E_ℓ(Z)) ≥ 1/M` ("`p = πp̂` bounded away from `E_ℓ`").
That the lifted slopes at `Z` are bounded is not asked: they are at most `C e^{ξj}` off an event of
exponentially small mass.  `S.lam` is the list of exponents `λ_1 > λ_2 > …`. -/
theorem lemma_10_1 {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k}
    (hFl : ∀ j : ℕ, S.I.IsCanonFlag S.FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl) {l : ℕ}
    (hl : l < S.dimB / 2) :
    0 < S.lam (l + 1) - max (S.lam (l + 1 + 1)) 0 ∧
    ∀ η : ℝ, 0 < η → ∃ C c : ℝ, 0 < c ∧ ∀ M : ℝ, ∃ K : ℝ, ∀ j : ℕ,
      ν {Y | ¬ ∀ (e : ℕ) (Py : Matrix (Fin e) (Fin (S.I.G.V.N - 2 + S.I.G.V.r)) ℝ)
        (vh z₀ ph : Fin (S.I.G.V.N - 2 + S.I.G.V.r) → ℝ) (u q : Fin (S.I.G.V.N - 2) → ℝ) (α : ℝ),
        -- the terminal data
        (∀ v ∈ colSpan (S.Hk Fl l Y), Py *ᵥ v = 0) → Py *ᵥ (vh + z₀) = 0 →
        (∀ v ∈ colSpan (S.Pk Fl l Y), v ⬝ᵥ (S.I.G.V.Jb *ᵥ u) = 0) →
        Sat9Rel.bP vh ⬝ᵥ (S.I.G.V.Jb *ᵥ u) ≠ 0 →
        -- the data at the earlier point
        α ≠ 0 → ph ∈ colSpan (S.Hk Fl (l + 1) (SL2.aSL (-(j : ℝ)) • Y)) →
        α • (S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) (SL2.aSL (-(j : ℝ)) • Y) *ᵥ ph) - vh ∈
          colSpan (S.Hk Fl l Y) →
        (∃ t : ℝ, t ≠ 0 ∧
          S.I.G.relCocycle.A (SL2.aSL (j : ℝ)) (SL2.aSL (-(j : ℝ)) • Y) *ᵥ q = t • u) →
        -- the bounds
        (∀ v, eucl (Py *ᵥ v) ≤ M * eucl v) → eucl (Py *ᵥ z₀) ≤ M → eucl (Sat9Rel.bP vh) ≤ M →
        (∀ w, |w ⬝ᵥ (S.I.G.V.Jb *ᵥ u)| ≤
          M * |Sat9Rel.bP vh ⬝ᵥ (S.I.G.V.Jb *ᵥ u)| * eucl w) →
        (∀ v ∈ colSpan (S.Pk Fl l (SL2.aSL (-(j : ℝ)) • Y)),
          1 ≤ M * eucl (Sat9Rel.bP ph - v)) →
        ∀ w, eucl (α • (Py *ᵥ
            (S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) (SL2.aSL (-(j : ℝ)) • Y) *ᵥ w)) +
          ((Sat9Rel.bP w ⬝ᵥ (S.I.G.V.Jb *ᵥ q)) / (Sat9Rel.bP ph ⬝ᵥ (S.I.G.V.Jb *ᵥ q))) •
            (Py *ᵥ z₀)) ≤
          K * Real.exp (-((S.lam (l + 1) - max (S.lam (l + 1 + 1)) 0 - η) * j)) * eucl w} ≤
        ENNReal.ofReal (C * Real.exp (-c * j)) := by
  have := S.isProb
  have := S.coverFacts
  have := h.prob
  have hd : S.dimB = S.I.G.V.N - 2 := rfl
  have h2 : 2 * (l + 1) ≤ S.I.G.V.N - 2 := by omega
  have hl1 : l + 1 ≤ S.dimB := by omega
  have hl0 : l ≤ S.dimB := by omega
  have hlam1 : S.lam (l + 1) = S.I.Λ (l + 1) - S.I.Λ l := rfl
  have hlam2 : S.lam (l + 1 + 1) = S.I.Λ (l + 1 + 1) - S.I.Λ (l + 1) := rfl
  set μr := max (S.lam (l + 1 + 1)) 0 with hμr
  have hgap : 0 < S.lam (l + 1) - μr := by
    have h1 := S.I.Λ_gap (S.I.G.V.N - 2 - (l + 1)) (by omega) (by omega)
    rw [show S.I.G.V.N - 2 - (S.I.G.V.N - 2 - (l + 1)) = l + 1 by omega, Nat.add_sub_cancel] at h1
    have h3 := L57R.Λ_lt_succ S.I (l := l) h2
    rw [hμr, hlam1, hlam2]
    rcases max_cases (S.I.Λ (l + 1 + 1) - S.I.Λ (l + 1)) 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      linarith
  refine ⟨hgap, fun η hη => ?_⟩
  set ε := η / 5 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := h.flag_vol hFl hl0 hε0
  obtain ⟨C₂, c₂, hc₂, h₂⟩ := h.flag_vol hFl hl1 hε0
  obtain ⟨C₃, c₃, hc₃, h₃⟩ := Sat10Mix.wedge_mass S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic
    S.hμ.support S.hdich S.huniq (Sat6.hlen S.P.𝔐) S.I S.FI S.osel ν h.uInv h.sys h.height h.ae_good
    (i := l + 1) h2 (by omega) hε0
  obtain ⟨C₄, c₄, hc₄, h₄⟩ := Sat8Rel.liftTail_stratum S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic
    S.hμ.support S.hdich S.huniq (Sat6.hlen S.P.𝔐) S.I S.FI S.osel ν h.uInv h.sys h.height h.ae_good
    Fl hFl (l + 1) (by omega) (ε / (l + 1)) (by positivity)
  refine ⟨|C₁| + |C₂| + |C₃| + |C₄|, min (min c₁ c₂) (min c₃ c₄),
    lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄), fun M => ⟨M ^ 2 * (M + M ^ 2) * (1 + |C₄|) ^ (l + 1),
      fun j => ?_⟩⟩
  have hX : Measurable fun x : unitAreaLocus S.P.A => SL2.aSL (-(j : ℝ)) • x :=
    (continuous_const_smul _).measurable
  refine le_trans ?_ (Sat15Mix.exp_add4 j)
  refine le_trans ?_ (add_le_add (h₁ j) (add_le_add (h₂ j) (add_le_add (h₃ j)
    ((Measure.le_map_apply hX.aemeasurable _).trans (h₄ j j)))))
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add le_rfl
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))))
  filter_upwards [h.ae_Pk_transport hFl hl0 j, h.ae_Hk_transport hFl (k := l) (by omega) j,
    ae_of_ae_map hX.aemeasurable (hFl j).2.2.2.2.2] with Y ht1 ht2 ht3 hbad
  by_contra hcon
  rw [Set.mem_union, Set.mem_union, Set.mem_union, not_or, not_or, not_or] at hcon
  obtain ⟨g1, g2, g3, g4⟩ := hcon
  replace g1 := (not_not.1 g1).1
  replace g2 := (not_not.1 g2).2
  replace g3 := not_not.1 g3
  refine hbad ?_
  obtain ⟨⟨c₀, hc₀, hPt⟩, -⟩ := ht1
  obtain ⟨cH, hcH, hHt⟩ := ht2
  obtain ⟨cn, hcn1, hcn2⟩ := ht3.2 l h2
  set Z : unitAreaLocus S.P.A := SL2.aSL (-(j : ℝ)) • Y with hZ
  set T := S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) Z with hT
  set A₁ := S.I.G.relCocycle.A (SL2.aSL (j : ℝ)) Z with hA₁
  have hj0 : SL2.aSL (j : ℝ) * SL2.aSL (-(j : ℝ)) = 1 := by
    rw [SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero]
  have hAA : A₁ * S.I.G.relCocycle.A (SL2.aSL (-(j : ℝ))) Y = 1 := by
    rw [hA₁, ← S.I.G.relCocycle.A_mul, hj0, S.I.G.relCocycle.A_one]
  have hTT : T * S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Y = 1 := by
    rw [hT, ← S.I.G.relCocycle.M_mul, hj0]; exact S.I.G.relCocycle.M_one _
  have hAP : A₁ * S.Pk Fl l Z = S.Pk Fl l Y * c₀ := by
    rw [hPt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAA, Matrix.one_mul]
  have hTH : T * S.Hk Fl l Z = S.Hk Fl l Y * cH := by
    rw [hHt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTT, Matrix.one_mul]
  have hTHv : ∀ x, T *ᵥ (S.Hk Fl l Z *ᵥ x) = S.Hk Fl l Y *ᵥ (cH *ᵥ x) := fun x => by
    rw [Matrix.mulVec_mulVec, hTH, ← Matrix.mulVec_mulVec]
  have hAu : IsUnit A₁.det :=
    isUnit_det_of_symp S.I.G.relCocycle.J_orth (S.I.G.relCocycle.A_symp _ _)
  have hgP := S.Pk_pos Fl hl0 Z
  have hgQ := S.Pk_pos Fl hl1 Z
  have hgAP := gramDet_mul_left_pos hAu ((gramDet_pos_iff _).1 hgP)
  have hgAQ := gramDet_mul_left_pos hAu ((gramDet_pos_iff _).1 hgQ)
  have hTA : ∀ v, Sat9Rel.bP (T *ᵥ v) = A₁ *ᵥ Sat9Rel.bP v := by
    intro v
    obtain ⟨x, z, rfl⟩ : ∃ x z, v = Fin.append x z :=
      ⟨fun i => v (Fin.castAdd _ i), fun i => v (Fin.natAdd _ i), by
        funext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp⟩
    rw [hT, RelCocycle.M, extMat_mulVec, Sat9Rel.bP_append, Sat9Rel.bP_append]
  have hcn : S.Hk Fl l Z = S.Hk Fl (l + 1) Z * cn := by
    rw [← S.Pk_eq Fl hl0, ← S.Pk_eq Fl hl1] at hcn1 hcn2
    refine mat_ext_mulVec fun v => ?_
    rw [← Matrix.mulVec_mulVec, hatFrame_mulVec, hatFrame_mulVec, hcn2, hcn1,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  -- the slope at `Z`
  set ξ := ε / (l + 1) with hξ
  set s₀ := (1 + |C₄|) * Real.exp (ξ * j) with hs₀
  have hs0 : 0 ≤ s₀ := by positivity
  have hsl : ∀ a, eucl (S.Hk Fl (l + 1) Z *ᵥ a) ≤ s₀ * eucl (S.Pk Fl (l + 1) Z *ᵥ a) := by
    intro a
    have h5 : eucl (S.I.G.relCocycle.lift Z (S.Pk Fl (l + 1) Z) *ᵥ a) ≤
        C₄ * Real.exp (ξ * j) * eucl (S.Pk Fl (l + 1) Z *ᵥ a) :=
      not_lt.1 fun h5 => g4 ⟨a, h5⟩
    rw [hatFrame_mulVec]
    refine (RelPrefix58.eucl_append_le _ _).trans ?_
    have h6 : 1 ≤ Real.exp (ξ * j) := Real.one_le_exp (by positivity)
    have h7 := eucl_nonneg (S.Pk Fl (l + 1) Z *ᵥ a)
    have h8 : C₄ * Real.exp (ξ * j) ≤ |C₄| * Real.exp (ξ * j) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    calc _ ≤ 1 * eucl (S.Pk Fl (l + 1) Z *ᵥ a) +
          C₄ * Real.exp (ξ * j) * eucl (S.Pk Fl (l + 1) Z *ᵥ a) := by linarith
      _ ≤ Real.exp (ξ * j) * eucl (S.Pk Fl (l + 1) Z *ᵥ a) +
          |C₄| * Real.exp (ξ * j) * eucl (S.Pk Fl (l + 1) Z *ᵥ a) := by gcongr
      _ = _ := by rw [hs₀]; ring
  intro e Py vh z₀ ph u q α hPE hPv huE hvu hα hph hTph hq hM1 hM2 hM3 hM4 hdist w
  have hM : 0 ≤ M := (eucl_nonneg _).trans hM2
  rw [colSpan_eq_range] at hph hTph
  obtain ⟨a, rfl⟩ := hph
  obtain ⟨b, hb⟩ := hTph
  obtain ⟨lq, hlq, hq⟩ := hq
  rw [Matrix.mulVecLin_apply] at hb
  simp only [Matrix.mulVecLin_apply] at hdist hb ⊢
  have key := mixed_core T A₁ S.I.G.V.Jb (S.I.G.relCocycle.A_symp _ _) hTA
    (Sat9Rel.bP_hat _ _ _) (Sat9Rel.bP_hat _ _ _) hgP hgQ hgAP hgAQ hcn (sq_nonneg _) hs0
    (fun G => (gramDet_mul_le_extNormSq T G).trans
      (mul_le_mul_of_nonneg_right g3 (gramDet_nonneg _))) hsl Py (vh := vh) (z₀ := z₀) (u := u)
    (q := q) (a := a) (b := cH⁻¹ *ᵥ b) (lq := lq)
    (fun x => by
      rw [hTHv]
      exact hPE _ (by rw [colSpan_eq_range]; exact ⟨_, rfl⟩)) hPv
    (fun x => by
      rw [Matrix.mulVec_mulVec _ A₁, hAP, ← Matrix.mulVec_mulVec]
      exact huE _ (by rw [colSpan_eq_range]; exact ⟨_, rfl⟩)) hvu hM1 hM2 hM3 hM4 hα
    (fun a' => by
      have h5 := hdist (S.Pk Fl l Z *ᵥ a') (by rw [colSpan_eq_range]; exact ⟨_, rfl⟩)
      rwa [Sat9Rel.bP_hat] at h5)
    (by
      rw [hTHv, Matrix.mulVec_mulVec _ cH, Matrix.mul_nonsing_inv _ hcH, Matrix.one_mulVec, hb]
      abel) hlq hq w
  set E := eucl (α • (Py *ᵥ (T *ᵥ w)) + ((Sat9Rel.bP w ⬝ᵥ (S.I.G.V.Jb *ᵥ q)) /
    (Sat9Rel.bP (S.Hk Fl (l + 1) Z *ᵥ a) ⬝ᵥ (S.I.G.V.Jb *ᵥ q))) • (Py *ᵥ z₀)) with hE
  set gP := gramDet (S.Pk Fl l Z)
  set gQ := gramDet (S.Pk Fl (l + 1) Z)
  set gAP := gramDet (A₁ * S.Pk Fl l Z)
  set gAQ := gramDet (A₁ * S.Pk Fl (l + 1) Z)
  set δ₀ := S.lam (l + 1) - μr with hδ₀
  set W := eucl w
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  -- the exponents
  set e₂ := Real.exp (2 * ((S.Λ (l + 1) - ε) * j)) with he₂
  have he2 : 0 < e₂ := Real.exp_pos _
  have hexp : Real.exp ((S.I.Λ (l + 1) + max (S.I.Λ (l + 1 + 1) - S.I.Λ (l + 1)) 0 + ε) * j) ^ 2 *
      s₀ ^ (2 * (l + 1)) * Real.exp (2 * ((S.Λ l + ε) * j)) =
      ((1 + |C₄|) ^ (l + 1) * Real.exp (-((δ₀ - η) * j))) ^ 2 * e₂ ^ 2 := by
    have e1 : Real.exp (ξ * j) ^ (2 * (l + 1)) = Real.exp (2 * (ε * j)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      rw [hξ]; push_cast; field_simp
    rw [hs₀, mul_pow, e1, mul_pow, pow_mul' (1 + |C₄|) 2 (l + 1), he₂, ← Real.exp_natCast_mul,
      ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    have e2 : ∀ x y z t K : ℝ, Real.exp x * (K * Real.exp y) * Real.exp z = K * Real.exp t *
        Real.exp (x + y + z - t) := fun x y z t K => by
      rw [mul_assoc K, ← Real.exp_add]
      calc _ = K * (Real.exp x * Real.exp y * Real.exp z) := by ring
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    rw [e2 _ _ _ (((2 : ℕ) : ℝ) * -((δ₀ - η) * j))]
    congr 2
    rw [hδ₀, hμr, hlam1, hlam2, hε]
    push_cast
    ring
  have h9 : E ^ 2 * (gP * gAQ ^ 2) ≤
      (M ^ 2 * (M + M ^ 2) * (1 + |C₄|) ^ (l + 1) * Real.exp (-((δ₀ - η) * j)) * W) ^ 2 *
        (gP * gAQ ^ 2) := by
    have h10 : (e₂ * gQ) ^ 2 ≤ gAQ ^ 2 := pow_le_pow_left₀ (by positivity) g2 2
    refine key.trans ?_
    set N₀ := Real.exp ((S.I.Λ (l + 1) + max (S.I.Λ (l + 1 + 1) - S.I.Λ (l + 1)) 0 + ε) * j) ^ 2
    calc M ^ 4 * (M + M ^ 2) ^ 2 * (N₀ * s₀ ^ (2 * (l + 1))) * (gAP * gQ ^ 2) * W ^ 2
        ≤ M ^ 4 * (M + M ^ 2) ^ 2 * (N₀ * s₀ ^ (2 * (l + 1))) *
            ((Real.exp (2 * ((S.Λ l + ε) * j)) * gP) * gQ ^ 2) * W ^ 2 := by gcongr
      _ = M ^ 4 * (M + M ^ 2) ^ 2 * (N₀ * s₀ ^ (2 * (l + 1)) *
            Real.exp (2 * ((S.Λ l + ε) * j))) * (gP * gQ ^ 2) * W ^ 2 := by ring
      _ = (M ^ 2 * (M + M ^ 2) * (1 + |C₄|) ^ (l + 1) * Real.exp (-((δ₀ - η) * j)) * W) ^ 2 *
            (gP * (e₂ * gQ) ^ 2) := by rw [hexp]; ring
      _ ≤ _ := by gcongr
  have h11 := le_of_mul_le_mul_right h9 (by positivity)
  have hW : 0 ≤ W := eucl_nonneg w
  exact le_of_sq_le_sq h11 (by positivity)

end Setting

end Sat21
end RationalBilliards
