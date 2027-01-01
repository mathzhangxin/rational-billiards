/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.LinearCorrection
import RationalBilliards.Sec09_Counting.RowPacking

/-!
# The mixed case, I: Lemma 10.1 and the terminal displacement (Section 10.3 of the paper)

Section 10 of the paper treats the mixed alternative of Corollary 7.15: the last scalar and a
relative translation occur together, and the enlarged plane is `D̃ = span(D, α p̂ + z₀)`.  This
file proves, in abstract form (flat geometry as explicit hypotheses):

* **Base times height for Gram determinants** (`gramDet_snocCol_of_orth`, `gramDet_snocCol_sub`,
  `exists_orth_residual`): the squared volume of `[M | u]` is `gramDet M` times the squared
  length of the residual of `u` orthogonal to the columns of `M`.
* **Lemma 10.1, the operator estimate** (`eucl_killer_le`, `mixed_PYT`, `mixed_PYT_rate`): the
  corrected projection `𝒫_Y = P_Y + z₀ ⊗ Ω(·, T q_j / α)` kills `T Ê_i` and the rows, so
  `α P_Y T + z₀ ⊗ Ω(·, q_j) = α 𝒫_Y T` has norm `≪ |α| ‖∧^{i+1}(T|_{π⁻¹B_Z})‖ / Jac(T|_{Ê_i})`,
  i.e. `≪ e^{-(δ_i - 3ε) j}` on the retained growth bounds.
* **Section 10.3, projection and terminal displacement** (`norm_PYT_graphMap_le`,
  `mixed_displacement`, `mixed_correction`): with the Section 8.3 correction
  (`correction_linear`), `‖R_T h₀ π_D‖ ≤ β B ‖π_D‖`, the correction `v₀ = o(1)` puts `x + v₀` in the
  partner plane, and `d⁻¹ T v₀ = -z₀ Ω(H₀ x, q_j) + Δ₀ x + o(1)` (the displacement formula).

Vectors of `V` are `Fin d → ℝ` with the Euclidean length `eucl` in the matrix statements (as in
`Sec09_Counting/PlaneGap.lean`), and a general normed space in Section 10.3.
-/

open Matrix

namespace RationalBilliards

namespace MixedCase

variable {d i : ℕ}

/-- the frame `[M | u]`: the columns of `M` followed by `u` -/
def snocCol (M : Matrix (Fin d) (Fin i) ℝ) (u : Fin d → ℝ) : Matrix (Fin d) (Fin (i + 1)) ℝ :=
  Matrix.of fun a k => Fin.snoc (α := fun _ => ℝ) (M a) (u a) k

/-- the first columns of `[M | u]` -/
@[simp] lemma snocCol_castSucc (M : Matrix (Fin d) (Fin i) ℝ) (u : Fin d → ℝ) (a : Fin d)
    (k : Fin i) : snocCol M u a k.castSucc = M a k := by
  simp [snocCol]

/-- the last column of `[M | u]` -/
@[simp] lemma snocCol_last (M : Matrix (Fin d) (Fin i) ℝ) (u : Fin d → ℝ) (a : Fin d) :
    snocCol M u a (Fin.last i) = u a := by
  simp [snocCol]

/-- `T [M | u] = [T M | T u]` -/
lemma mul_snocCol (T : Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin i) ℝ)
    (u : Fin d → ℝ) : T * snocCol M u = snocCol (T * M) (T *ᵥ u) := by
  ext a k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply]

/-- **base times height**: if `u` is orthogonal to the columns of `M`, the squared volume of
`[M | u]` is that of `M` times `|u|²` -/
theorem gramDet_snocCol_of_orth (M : Matrix (Fin d) (Fin i) ℝ) (u : Fin d → ℝ)
    (hu : M.transpose *ᵥ u = 0) : gramDet (snocCol M u) = gramDet M * (u ⬝ᵥ u) := by
  have hcol : ∀ k : Fin i, ((snocCol M u).transpose * snocCol M u) k.castSucc (Fin.last i) = 0 := by
    intro k
    have h := congrFun hu k
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  have hll : ((snocCol M u).transpose * snocCol M u) (Fin.last i) (Fin.last i) = u ⬝ᵥ u := by
    simp [Matrix.mul_apply, dotProduct]
  have hsub : ((snocCol M u).transpose * snocCol M u).submatrix (Fin.last i).succAbove
      (Fin.last i).succAbove = M.transpose * M := by
    ext k l
    simp [Matrix.mul_apply, Fin.succAbove_last]
  rw [gramDet, Matrix.det_succ_column _ (Fin.last i), Fin.sum_univ_castSucc]
  simp only [hcol, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, hll, hsub]
  rw [gramDet, ← two_mul, pow_mul]
  simp
  ring

/-- column operations: subtracting a combination of the columns of `M` from `u` does not
change the volume of `[M | u]` -/
theorem gramDet_snocCol_sub (M : Matrix (Fin d) (Fin i) ℝ) (u : Fin d → ℝ) (c : Fin i → ℝ) :
    gramDet (snocCol M (u - M *ᵥ c)) = gramDet (snocCol M u) := by
  set U : Matrix (Fin (i + 1)) (Fin (i + 1)) ℝ :=
    1 - Matrix.of fun k l => if l = Fin.last i then Fin.snoc (α := fun _ => ℝ) c 0 k else 0
    with hU
  have hmul : snocCol M (u - M *ᵥ c) = snocCol M u * U := by
    ext a l
    refine Fin.lastCases ?_ (fun l => ?_) l
    · simp [hU, Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.mulVec, dotProduct]
      ring
    · simp [hU, Matrix.mul_apply, Matrix.one_apply]
  have hdet : U.det = 1 := by
    have htri : U.IsUpperTriangular := by
      intro k l hkl
      have hne : k ≠ l := fun h => (lt_irrefl _ (h ▸ hkl))
      have hl : l ≠ Fin.last i := fun h => by
        rw [h] at hkl
        exact absurd (Fin.le_last k) (not_le.2 hkl)
      simp [hU, hne, hl]
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun k _ => ?_
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp [hU]
    · simp [hU, Fin.castSucc_ne_last]
  rw [hmul, gramDet_mul_right, hdet]
  ring

/-- the orthogonal residual of `u` with respect to a nondegenerate frame `M` -/
theorem exists_orth_residual (M : Matrix (Fin d) (Fin i) ℝ) (hM : 0 < gramDet M)
    (u : Fin d → ℝ) : ∃ c : Fin i → ℝ, M.transpose *ᵥ (u - M *ᵥ c) = 0 := by
  have hdet : IsUnit (M.transpose * M).det := isUnit_iff_ne_zero.2 hM.ne'
  refine ⟨(M.transpose * M)⁻¹ *ᵥ (M.transpose *ᵥ u), ?_⟩
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, sub_self]

/-! ### Euclidean helpers -/

/-- the squared length -/
lemma eucl_sq (v : Fin d → ℝ) : eucl v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (dotProduct_self_nonneg' v)

/-- homogeneity of the length -/
lemma eucl_smul (c : ℝ) (v : Fin d → ℝ) : eucl (c • v) = |c| * eucl v := by
  rw [eucl, eucl, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]

/-- `|u|² = |Pu|² + |u - Pu|²` for the orthogonal projection `u ↦ F Fᵀ u` onto the range of an
orthonormal frame `F` -/
lemma orth_split {F : Matrix (Fin d) (Fin i) ℝ} (hF : F.transpose * F = 1) (u : Fin d → ℝ) :
    F.transpose *ᵥ (u - F *ᵥ (F.transpose *ᵥ u)) = 0 ∧
      (u - F *ᵥ (F.transpose *ᵥ u)) ⬝ᵥ (u - F *ᵥ (F.transpose *ᵥ u)) ≤ u ⬝ᵥ u := by
  have h0 : F.transpose *ᵥ (u - F *ᵥ (F.transpose *ᵥ u)) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hF, Matrix.one_mulVec, sub_self]
  refine ⟨h0, ?_⟩
  set r := u - F *ᵥ (F.transpose *ᵥ u) with hr
  have hu : u = r + F *ᵥ (F.transpose *ᵥ u) := by rw [hr]; abel
  have hcross : r ⬝ᵥ (F *ᵥ (F.transpose *ᵥ u)) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h0, zero_dotProduct]
  have hpos := dotProduct_self_nonneg' (F *ᵥ (F.transpose *ᵥ u))
  conv_rhs => rw [hu]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, hcross,
    dotProduct_comm (F *ᵥ (F.transpose *ᵥ u)) r, hcross]
  linarith

/-! ### The core estimate of Lemma 10.1 -/

/-- **The operator estimate in the proof of Lemma 10.1, linear-algebra core.**
`F` is an orthonormal frame (`i` columns) of a plane `E` contained in a subspace `W`;
`Pc` kills `T E` and has norm `≤ c`.  If the exterior norm of `T` on `W` in degree `i + 1` is at
most `N` (volumes of `(i+1)`-frames in `W` grow at most by `N`) and the Jacobian of `T` on `E` is
at least `J > 0`, then on `W`
`J ‖Pc T b‖ ≤ c N ‖b‖`.
Paper: "To see this, adjoin each unit input to an orthonormal basis of `Ê_i`.  Dividing the
transported wedge norm by the transported `i`-volume gives the distance of the image to `T Ê_i`,
which `Pc_Y` kills.  The estimate therefore holds simultaneously for all inputs." -/
theorem eucl_killer_le {e : ℕ} (T : Matrix (Fin d) (Fin d) ℝ) (F : Matrix (Fin d) (Fin i) ℝ)
    (hF : F.transpose * F = 1) (W : Submodule ℝ (Fin d → ℝ)) (hFW : ∀ a, F *ᵥ a ∈ W)
    (Pc : Matrix (Fin e) (Fin d) ℝ) {c N J : ℝ} (hc : 0 ≤ c) (hN : 0 ≤ N) (hJ : 0 < J)
    (hPc : ∀ v, eucl (Pc *ᵥ v) ≤ c * eucl v)
    (hker : ∀ a, Pc *ᵥ (T *ᵥ (F *ᵥ a)) = 0)
    (hwedge : ∀ G : Matrix (Fin d) (Fin (i + 1)) ℝ, (∀ a, G *ᵥ a ∈ W) →
      gramDet (T * G) ≤ N ^ 2 * gramDet G)
    (hjac : J ^ 2 ≤ gramDet (T * F)) :
    ∀ b ∈ W, J * eucl (Pc *ᵥ (T *ᵥ b)) ≤ c * N * eucl b := by
  intro b hb
  obtain ⟨h0, hle⟩ := orth_split hF b
  set b' := b - F *ᵥ (F.transpose *ᵥ b) with hb'
  have hb'W : b' ∈ W := W.sub_mem hb (hFW _)
  -- the frame `[F | b']` lies in `W` and has squared volume `|b'|²`
  have hGW : ∀ a, snocCol F b' *ᵥ a ∈ W := by
    intro a
    have : snocCol F b' *ᵥ a = F *ᵥ (fun k => a k.castSucc) + a (Fin.last i) • b' := by
      ext x
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm]
    rw [this]
    exact W.add_mem (hFW _) (W.smul_mem _ hb'W)
  have hFdet : gramDet F = 1 := by simp [gramDet, hF]
  have hG := hwedge _ hGW
  rw [gramDet_snocCol_of_orth F b' h0, hFdet, one_mul, mul_snocCol] at hG
  -- the residual of `T b'` with respect to `T F`
  have hMpos : 0 < gramDet (T * F) := lt_of_lt_of_le (pow_pos hJ 2) hjac
  obtain ⟨c', hc'⟩ := exists_orth_residual (T * F) hMpos (T *ᵥ b')
  set r := T *ᵥ b' - (T * F) *ᵥ c' with hr
  rw [← gramDet_snocCol_sub (T * F) (T *ᵥ b') c', gramDet_snocCol_of_orth _ _ hc'] at hG
  -- `Pc T b = Pc r`
  have hPb : Pc *ᵥ (T *ᵥ b) = Pc *ᵥ r := by
    have hb2 : b = b' + F *ᵥ (F.transpose *ᵥ b) := by rw [hb']; abel
    have h1 : Pc *ᵥ (T *ᵥ b) = Pc *ᵥ (T *ᵥ b') := by
      conv_lhs => rw [hb2]
      rw [Matrix.mulVec_add, Matrix.mulVec_add, hker, add_zero]
    have h2 : Pc *ᵥ r = Pc *ᵥ (T *ᵥ b') - Pc *ᵥ (T *ᵥ (F *ᵥ c')) := by
      rw [hr, Matrix.mulVec_sub Pc, Matrix.mulVec_mulVec c' T F]
    rw [h1, h2, hker, sub_zero]
  -- assemble
  rw [hPb]
  have hr0 := dotProduct_self_nonneg' r
  have hP := hPc r
  have hsq : (J * eucl (Pc *ᵥ r)) ^ 2 ≤ (c * N * eucl b) ^ 2 := by
    have h1 : (J * eucl (Pc *ᵥ r)) ^ 2 ≤ J ^ 2 * (c ^ 2 * (r ⬝ᵥ r)) := by
      rw [mul_pow, ← eucl_sq r]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg J)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (eucl_nonneg _) hP 2
    have h2 : J ^ 2 * (r ⬝ᵥ r) ≤ N ^ 2 * (b ⬝ᵥ b) :=
      (mul_le_mul_of_nonneg_right hjac hr0).trans
        (hG.trans (mul_le_mul_of_nonneg_left hle (sq_nonneg N)))
    calc (J * eucl (Pc *ᵥ r)) ^ 2 ≤ J ^ 2 * (c ^ 2 * (r ⬝ᵥ r)) := h1
      _ = c ^ 2 * (J ^ 2 * (r ⬝ᵥ r)) := by ring
      _ ≤ c ^ 2 * (N ^ 2 * (b ⬝ᵥ b)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg c)
      _ = (c * N * eucl b) ^ 2 := by rw [mul_pow, mul_pow, eucl_sq]; ring
  exact (pow_le_pow_iff_left₀ (mul_nonneg hJ.le (eucl_nonneg _))
    (mul_nonneg (mul_nonneg hc hN) (eucl_nonneg _)) two_ne_zero).1 hsq

/-! ### Lemma 10.1 -/

/-- the intersection form `Ω(u, v) = u ⬝ J v` -/
def form (Jm : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) : ℝ := u ⬝ᵥ (Jm *ᵥ v)

/-- additivity of the form in the first slot -/
lemma form_add_left (Jm : Matrix (Fin d) (Fin d) ℝ) (u u' v : Fin d → ℝ) :
    form Jm (u + u') v = form Jm u v + form Jm u' v := by
  simp [form, add_dotProduct]

/-- homogeneity of the form in the first slot -/
lemma form_smul_left (Jm : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (u v : Fin d → ℝ) :
    form Jm (c • u) v = c * form Jm u v := by
  simp [form, smul_dotProduct]

/-- a matrix preserving the form -/
lemma form_mulVec (Jm T : Matrix (Fin d) (Fin d) ℝ) (hT : T.transpose * Jm * T = Jm)
    (u v : Fin d → ℝ) : form Jm (T *ᵥ u) (T *ᵥ v) = form Jm u v := by
  have h2 : ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (u u' : Fin d → ℝ),
      (A *ᵥ u) ⬝ᵥ (B *ᵥ u') = u ⬝ᵥ ((A.transpose * B) *ᵥ u') := fun A B u u' => by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u, Matrix.vecMul_transpose]
  rw [form, form, Matrix.mulVec_mulVec, h2, ← Matrix.mul_assoc, hT]

/-- the corrected projection `𝒫_Y = P_Y + z₀ ⊗ f_Y`, `f_Y = Ω(·, T q / α)` -/
noncomputable def corrProj (Jm T P : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) (z₀ q : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  P + α⁻¹ • Matrix.of fun a b => z₀ a * (Jm *ᵥ (T *ᵥ q)) b

/-- `𝒫_Y v = P_Y v + α⁻¹ Ω(v, T q) z₀` -/
lemma corrProj_mulVec (Jm T P : Matrix (Fin d) (Fin d) ℝ) (α : ℝ) (z₀ q v : Fin d → ℝ) :
    corrProj Jm T P α z₀ q *ᵥ v = P *ᵥ v + (α⁻¹ * form Jm v (T *ᵥ q)) • z₀ := by
  have h1 : (Matrix.of fun a b => z₀ a * (Jm *ᵥ (T *ᵥ q)) b) *ᵥ v =
      form Jm v (T *ᵥ q) • z₀ := by
    ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, form]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [corrProj, Matrix.add_mulVec, Matrix.smul_mulVec, h1, smul_smul]

/-- **Lemma 10.1, the operator estimate** (fixed time, in coordinates).

`V = ℝ^d` with Euclidean norm `eucl`; the intersection form is `Ω(u, v) = u ⬝ J v`
(`form Jm`), the transport matrix is `T`, the projection is `P = P_Y`, `D̃ = Dt`, `Ê_ℓ = Eh`,
`π⁻¹ B_Z = W`; `F` is an orthonormal frame of `Ê_i = Ê_ℓ + ℝ p̂`, `i = ℓ + 1`.

Hypotheses:
* `hT` (G): "These maps preserve `Ω`" (Section 2, the cocycle).
* `hEh`, `hx`, `hy`, `hm` (D): `D̃ = span(x, y, Ê_ℓ, S, α p̂ + z₀)` (the enlarged plane of 10.1,
  with the source mixed vector `α p̂ + z₀`).
* `hPker` (D): "Take the projection `P_Y` with kernel `T D̃`, fixing `Q`" — the kernel part.
* `hPz` (D): the same sentence, "fixing `Q`", for `z₀ ∈ Q`; `hTz` (G): "`A` fixes `z₀`" (transport
  fixes the labelled kernel).  Together with `hm` they give "`P_Y T p̂ = -z₀/α`".
* `hqp` (D): the normalization `Ω(p, q_j) = 1` ("From now on we normalize `q_j` …").
* `hqE`, `hqx`, `hqy` (D): "both terms kill `Ê_ℓ`" (`q_j` represents `F/G` and `Ê_ℓ` pairs
  trivially with `F`); "The two rows are killed … because `q_j ∈ B_Z`".
* `hFE`, `hFW`, `hF` (D): `F` is an orthonormal frame of `Ê_i` ("adjoin each unit input to an
  orthonormal basis of `Ê_i`"), and `Ê_i ⊆ π⁻¹ B_Z`.
* `hP` (G): "It is bounded on the terminal truncations".
* `hTq` (Cor. 5.9 + G): "its norm is bounded, since `‖T_a q_j‖ ≪ b_j ≍ |α|`".
* `hsplit` (G): "The splitting off of the rows has bounded norm at the source."
* `hwedge` (D): `‖∧^{i+1}(T|_{π⁻¹ B_Z})‖ ≤ N`; `hjac` (D): `Jac(T|_{Ê_i}) ≥ J`.

Conclusion: `J ‖α P_Y T w + Ω(w, q_j) z₀‖ ≤ |α| (C_P + C_f ‖z₀‖) N C_s ‖w‖`, i.e. the paper's
`‖α 𝒫_Y T‖ ≪ |α| ‖∧^{i+1}(T|_{π⁻¹ B_Z})‖ / Jac(T|_{Ê_i})` for the operator
`α 𝒫_Y T = α P_Y T + z₀ ⊗ Ω(·, q_j)`. -/
theorem mixed_PYT (T Jm P : Matrix (Fin d) (Fin d) ℝ) (hT : T.transpose * Jm * T = Jm)
    (Dt Eh W : Submodule ℝ (Fin d → ℝ)) (x y z₀ q ph : Fin d → ℝ) {α : ℝ} (hα : α ≠ 0)
    (hEh : Eh ≤ Dt) (hx : x ∈ Dt) (hy : y ∈ Dt) (hm : α • ph + z₀ ∈ Dt)
    (hPker : ∀ v ∈ Dt, P *ᵥ (T *ᵥ v) = 0) (hPz : P *ᵥ z₀ = z₀) (hTz : T *ᵥ z₀ = z₀)
    (hqp : form Jm ph q = 1) (hqE : ∀ v ∈ Eh, form Jm v q = 0) (hqx : form Jm x q = 0)
    (hqy : form Jm y q = 0)
    (F : Matrix (Fin d) (Fin i) ℝ) (hF : F.transpose * F = 1)
    (hFE : ∀ a, ∃ e ∈ Eh, ∃ t : ℝ, F *ᵥ a = e + t • ph) (hFW : ∀ a, F *ᵥ a ∈ W)
    {CP Cf Cs N J : ℝ} (hCP : 0 ≤ CP) (hCf : 0 ≤ Cf) (hN : 0 ≤ N) (hJ : 0 < J)
    (hP : ∀ v, eucl (P *ᵥ v) ≤ CP * eucl v)
    (hTq : ∀ v, |form Jm v (T *ᵥ q)| ≤ Cf * |α| * eucl v)
    (hsplit : ∀ w, ∃ s t : ℝ, ∃ b ∈ W, w = s • x + t • y + b ∧ eucl b ≤ Cs * eucl w)
    (hwedge : ∀ G : Matrix (Fin d) (Fin (i + 1)) ℝ, (∀ a, G *ᵥ a ∈ W) →
      gramDet (T * G) ≤ N ^ 2 * gramDet G)
    (hjac : J ^ 2 ≤ gramDet (T * F)) (w : Fin d → ℝ) :
    J * eucl (α • (P *ᵥ (T *ᵥ w)) + form Jm w q • z₀) ≤
      |α| * ((CP + Cf * eucl z₀) * N * Cs) * eucl w := by
  set Pc := corrProj Jm T P α z₀ q with hPc
  have hαabs : 0 < |α| := abs_pos.2 hα
  -- `P_Y T p̂ = -z₀/α`
  have hPp : P *ᵥ (T *ᵥ ph) = -α⁻¹ • z₀ := by
    have h := hPker _ hm
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hTz, hPz, Matrix.mulVec_smul,
      Matrix.mulVec_smul] at h
    have h2 : P *ᵥ (T *ᵥ ph) = α⁻¹ • (α • P *ᵥ (T *ᵥ ph)) := by
      rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
    rw [h2, eq_neg_of_add_eq_zero_left h, smul_neg, neg_smul]
  -- the norm of `𝒫_Y`
  have hPcn : ∀ v, eucl (Pc *ᵥ v) ≤ (CP + Cf * eucl z₀) * eucl v := by
    intro v
    rw [hPc, corrProj_mulVec]
    refine (eucl_add_le _ _).trans ?_
    rw [eucl_smul, abs_mul, abs_inv]
    have h1 : |α|⁻¹ * |form Jm v (T *ᵥ q)| ≤ Cf * eucl v := by
      rw [inv_mul_le_iff₀ hαabs]
      calc |form Jm v (T *ᵥ q)| ≤ Cf * |α| * eucl v := hTq v
        _ = |α| * (Cf * eucl v) := by ring
    have h2 := mul_le_mul_of_nonneg_right h1 (eucl_nonneg z₀)
    nlinarith [hP v]
  -- `𝒫_Y` kills `T Ê_i`
  have hker : ∀ a, Pc *ᵥ (T *ᵥ (F *ᵥ a)) = 0 := by
    intro a
    obtain ⟨e, he, t, hFa⟩ := hFE a
    rw [hPc, corrProj_mulVec, form_mulVec Jm T hT, hFa, form_add_left, form_smul_left,
      hqE e he, hqp, Matrix.mulVec_add, Matrix.mulVec_add, hPker e (hEh he),
      Matrix.mulVec_smul, Matrix.mulVec_smul, hPp, smul_smul]
    rw [zero_add, zero_add, mul_one, ← add_smul]
    have : t * -α⁻¹ + α⁻¹ * t = 0 := by ring
    rw [this, zero_smul]
  have hK0 : 0 ≤ CP + Cf * eucl z₀ := add_nonneg hCP (mul_nonneg hCf (eucl_nonneg _))
  have hcore := eucl_killer_le T F hF W hFW Pc hK0 hN hJ hPcn hker hwedge hjac
  -- split off the rows
  obtain ⟨s, t, b, hb, hw, hbw⟩ := hsplit w
  have hrows : α • (P *ᵥ (T *ᵥ w)) + form Jm w q • z₀ = α • (Pc *ᵥ (T *ᵥ b)) := by
    rw [hPc, corrProj_mulVec, form_mulVec Jm T hT, smul_add, smul_smul, mul_inv_cancel_left₀ hα,
      hw, form_add_left, form_add_left, form_smul_left, form_smul_left, hqx, hqy,
      Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hPker x hx, hPker y hy]
    simp
  rw [hrows, eucl_smul]
  have h1 := hcore b hb
  calc J * (|α| * eucl (Pc *ᵥ (T *ᵥ b))) = |α| * (J * eucl (Pc *ᵥ (T *ᵥ b))) := by ring
    _ ≤ |α| * ((CP + Cf * eucl z₀) * N * eucl b) := mul_le_mul_of_nonneg_left h1 hαabs.le
    _ ≤ |α| * ((CP + Cf * eucl z₀) * N * (Cs * eucl w)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbw (mul_nonneg hK0 hN)) hαabs.le
    _ = |α| * ((CP + Cf * eucl z₀) * N * Cs) * eucl w := by ring

/-- **Lemma 10.1 with the rates.** Put `μ = max(λ_{i+1}, 0)`. With `|α| ≤ C_α e^{(-λ_i+ε) j}`
("`log|α| = -λ_{ℓ+1} j + o_P(j)`"), the exterior bound `N = C_N e^{(Λ_i + μ + ε) j}` ("the
numerator has upper rate `Λ_i + max(λ_{i+1}, 0)`, by Lemma 5.5") and the Jacobian bound
`J = c_J e^{(Λ_i - ε) j}` ("the denominator has lower rate `Λ_i`, by the absolute flag bound"), the
operator `α P_Y T + z₀ ⊗ Ω(·, q_j)` has norm at most `K e^{-(δ_i - 3ε) j}`, `δ_i = λ_i - μ`. -/
theorem mixed_PYT_rate (T Jm P : Matrix (Fin d) (Fin d) ℝ) (hT : T.transpose * Jm * T = Jm)
    (Dt Eh W : Submodule ℝ (Fin d → ℝ)) (x y z₀ q ph : Fin d → ℝ) {α : ℝ} (hα : α ≠ 0)
    (hEh : Eh ≤ Dt) (hx : x ∈ Dt) (hy : y ∈ Dt) (hm : α • ph + z₀ ∈ Dt)
    (hPker : ∀ v ∈ Dt, P *ᵥ (T *ᵥ v) = 0) (hPz : P *ᵥ z₀ = z₀) (hTz : T *ᵥ z₀ = z₀)
    (hqp : form Jm ph q = 1) (hqE : ∀ v ∈ Eh, form Jm v q = 0) (hqx : form Jm x q = 0)
    (hqy : form Jm y q = 0)
    (F : Matrix (Fin d) (Fin i) ℝ) (hF : F.transpose * F = 1)
    (hFE : ∀ a, ∃ e ∈ Eh, ∃ t : ℝ, F *ᵥ a = e + t • ph) (hFW : ∀ a, F *ᵥ a ∈ W)
    {CP Cf Cs Cα CN cJ lam Lam μ ε j : ℝ} (hCP : 0 ≤ CP) (hCf : 0 ≤ Cf) (hCs : 0 ≤ Cs)
    (hCN : 0 ≤ CN) (hcJ : 0 < cJ)
    (hP : ∀ v, eucl (P *ᵥ v) ≤ CP * eucl v)
    (hTq : ∀ v, |form Jm v (T *ᵥ q)| ≤ Cf * |α| * eucl v)
    (hsplit : ∀ w, ∃ s t : ℝ, ∃ b ∈ W, w = s • x + t • y + b ∧ eucl b ≤ Cs * eucl w)
    (hwedge : ∀ G : Matrix (Fin d) (Fin (i + 1)) ℝ, (∀ a, G *ᵥ a ∈ W) →
      gramDet (T * G) ≤ (CN * Real.exp ((Lam + μ + ε) * j)) ^ 2 * gramDet G)
    (hjac : (cJ * Real.exp ((Lam - ε) * j)) ^ 2 ≤ gramDet (T * F))
    (hαrate : |α| ≤ Cα * Real.exp ((-lam + ε) * j)) (w : Fin d → ℝ) :
    eucl (α • (P *ᵥ (T *ᵥ w)) + form Jm w q • z₀) ≤
      Cα * (CP + Cf * eucl z₀) * CN * Cs / cJ * Real.exp (-((lam - μ - 3 * ε) * j)) *
        eucl w := by
  have hJ : 0 < cJ * Real.exp ((Lam - ε) * j) := mul_pos hcJ (Real.exp_pos _)
  have h := mixed_PYT T Jm P hT Dt Eh W x y z₀ q ph hα hEh hx hy hm hPker hPz hTz hqp hqE hqx
    hqy F hF hFE hFW hCP hCf (mul_nonneg hCN (Real.exp_pos _).le) hJ hP hTq hsplit hwedge hjac w
  have hK0 : 0 ≤ CP + Cf * eucl z₀ := add_nonneg hCP (mul_nonneg hCf (eucl_nonneg _))
  rw [← le_div_iff₀' hJ] at h
  refine h.trans ?_
  have hX : 0 ≤ (CP + Cf * eucl z₀) * (CN * Real.exp ((Lam + μ + ε) * j)) * Cs * eucl w :=
    mul_nonneg (mul_nonneg (mul_nonneg hK0 (mul_nonneg hCN (Real.exp_pos _).le)) hCs)
      (eucl_nonneg w)
  calc |α| * ((CP + Cf * eucl z₀) * (CN * Real.exp ((Lam + μ + ε) * j)) * Cs) * eucl w /
        (cJ * Real.exp ((Lam - ε) * j))
      = |α| * ((CP + Cf * eucl z₀) * (CN * Real.exp ((Lam + μ + ε) * j)) * Cs * eucl w) /
        (cJ * Real.exp ((Lam - ε) * j)) := by ring
    _ ≤ Cα * Real.exp ((-lam + ε) * j) *
        ((CP + Cf * eucl z₀) * (CN * Real.exp ((Lam + μ + ε) * j)) * Cs * eucl w) /
        (cJ * Real.exp ((Lam - ε) * j)) := by
        gcongr
    _ = Cα * (CP + Cf * eucl z₀) * CN * Cs / cJ *
        (Real.exp ((-lam + ε) * j) * Real.exp ((Lam + μ + ε) * j) /
          Real.exp ((Lam - ε) * j)) * eucl w := by
        field_simp
    _ = Cα * (CP + Cf * eucl z₀) * CN * Cs / cJ * Real.exp (-((lam - μ - 3 * ε) * j)) *
        eucl w := by
        rw [← Real.exp_add, ← Real.exp_sub]
        congr 3
        ring

/-! ### Section 10.3: projection and terminal displacement -/

section Displacement

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- the graph map `h₀ = H + Δ` with `H = d α H₀` and `Δ = d Δ₀` (the scaled maps
`H₀ = H/(dα)`, `Δ₀ = Δ/d` of (10.x)) -/
noncomputable def graphMap (H₀ Δ₀ : V →L[ℝ] V) (α d : ℝ) : V →L[ℝ] V := (d * α) • H₀ + d • Δ₀

/-- the bound `B` on `d⁻¹ P_Y T h₀` -/
noncomputable def dispBound (Ω : V →L[ℝ] V →L[ℝ] ℝ) (q z₀ : V) (H₀ Δ₀ : V →L[ℝ] V) (ε₁ : ℝ) :
    ℝ := (‖Ω‖ * ‖q‖ * ‖z₀‖ + ε₁) * ‖H₀‖ + ‖Δ₀‖

/-- **"`d⁻¹ P_Y T h₀` is bounded."**  Hypotheses:
* `hPYT` (Lemma 10.1, in the form `mixed_PYT`): `‖α P_Y T w + Ω(w, q_j) z₀‖ ≤ ε₁ ‖w‖`;
* `hΔ` (G): `P_Y T` is the identity on the image `Q'` of `Δ` ("`A w = w`" for `w ∈ Q'`: the
  transport fixes the labelled kernel; `P_Y` fixes `Q`). -/
theorem norm_PYT_graphMap_le (T P H₀ Δ₀ : V →L[ℝ] V) (Ω : V →L[ℝ] V →L[ℝ] ℝ) (q z₀ : V)
    {α d ε₁ : ℝ} (hd : 0 ≤ d) (hε₁ : 0 ≤ ε₁)
    (hPYT : ∀ w, ‖α • P (T w) + Ω w q • z₀‖ ≤ ε₁ * ‖w‖)
    (hΔ : ∀ u, P (T (Δ₀ u)) = Δ₀ u) (u : V) :
    ‖P (T (graphMap H₀ Δ₀ α d u))‖ ≤ d * dispBound Ω q z₀ H₀ Δ₀ ε₁ * ‖u‖ := by
  have hsplit : P (T (graphMap H₀ Δ₀ α d u)) = d • (α • P (T (H₀ u))) + d • Δ₀ u := by
    simp only [graphMap, add_apply, smul_apply, map_add,
      map_smul, smul_smul, hΔ, mul_comm d α]
  have hH : ‖α • P (T (H₀ u))‖ ≤ (‖Ω‖ * ‖q‖ * ‖z₀‖ + ε₁) * ‖H₀‖ * ‖u‖ := by
    have h2 : ‖Ω (H₀ u) q • z₀‖ ≤ ‖Ω‖ * ‖H₀ u‖ * ‖q‖ * ‖z₀‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (Ω.le_opNorm₂ (H₀ u) q) (norm_nonneg _)
    have h3 := H₀.le_opNorm u
    have h4 : 0 ≤ ‖Ω‖ * ‖q‖ * ‖z₀‖ := by positivity
    calc ‖α • P (T (H₀ u))‖ ≤ ‖α • P (T (H₀ u)) + Ω (H₀ u) q • z₀‖ + ‖Ω (H₀ u) q • z₀‖ := by
          have h5 := norm_sub_le (α • P (T (H₀ u)) + Ω (H₀ u) q • z₀) (Ω (H₀ u) q • z₀)
          rwa [add_sub_cancel_right] at h5
      _ ≤ ε₁ * ‖H₀ u‖ + ‖Ω‖ * ‖H₀ u‖ * ‖q‖ * ‖z₀‖ := add_le_add (hPYT _) h2
      _ = (‖Ω‖ * ‖q‖ * ‖z₀‖ + ε₁) * ‖H₀ u‖ := by ring
      _ ≤ (‖Ω‖ * ‖q‖ * ‖z₀‖ + ε₁) * (‖H₀‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = (‖Ω‖ * ‖q‖ * ‖z₀‖ + ε₁) * ‖H₀‖ * ‖u‖ := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul d (α • P (T (H₀ u))), norm_smul d (Δ₀ u), Real.norm_of_nonneg hd]
  have h6 := Δ₀.le_opNorm u
  calc d * ‖α • P (T (H₀ u))‖ + d * ‖Δ₀ u‖
      ≤ d * ((‖Ω‖ * ‖q‖ * ‖z₀‖ + ε₁) * ‖H₀‖ * ‖u‖) + d * (‖Δ₀‖ * ‖u‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hH hd) (mul_le_mul_of_nonneg_left h6 hd)
    _ = d * dispBound Ω q z₀ H₀ Δ₀ ε₁ * ‖u‖ := by rw [dispBound]; ring

/-- **The developed terminal displacement (10.x).**  If `v₀` solves the correction equation
`v₀ = R_T h₀ π_D (x + v₀)` with `T R_T = P_Y T` (`R_T = T⁻¹ P_Y T`, (D)) and `π_D x = x`, then
`‖d⁻¹ T v₀ - (-Ω(H₀ x, q_j) z₀ + Δ₀ x)‖ ≤ ε₁ ‖H₀‖ ‖x‖ + B ‖π_D‖ ‖v₀‖`.
Paper: "The developed terminal displacement before the radial adjustment is
`d⁻¹ T v₀ = -z₀ Ω(H₀ x, q_j) + Δ₀ x + o(1)` … Replacing `π_D(x + v₀)` by `x` here costs `o(1)`,
since `d⁻¹ P_Y T h₀` is bounded." -/
theorem mixed_displacement (T P R πD H₀ Δ₀ : V →L[ℝ] V) (Ω : V →L[ℝ] V →L[ℝ] ℝ) (q z₀ : V)
    {α d ε₁ : ℝ} (hd : 0 < d) (hε₁ : 0 ≤ ε₁)
    (hPYT : ∀ w, ‖α • P (T w) + Ω w q • z₀‖ ≤ ε₁ * ‖w‖)
    (hΔ : ∀ u, P (T (Δ₀ u)) = Δ₀ u) (hTR : ∀ v, T (R v) = P (T v))
    {x v₀ : V} (hπx : πD x = x) (hv : v₀ = R (graphMap H₀ Δ₀ α d (πD (x + v₀)))) :
    ‖d⁻¹ • T v₀ - (-(Ω (H₀ x) q) • z₀ + Δ₀ x)‖ ≤
      ε₁ * ‖H₀‖ * ‖x‖ + dispBound Ω q z₀ H₀ Δ₀ ε₁ * ‖πD‖ * ‖v₀‖ := by
  have hTv : T v₀ = P (T (graphMap H₀ Δ₀ α d x)) + P (T (graphMap H₀ Δ₀ α d (πD v₀))) := by
    conv_lhs => rw [hv]
    rw [hTR, map_add, hπx, map_add, map_add, map_add]
  have hx : d⁻¹ • P (T (graphMap H₀ Δ₀ α d x)) = α • P (T (H₀ x)) + Δ₀ x := by
    simp only [graphMap, add_apply, smul_apply, map_add,
      map_smul, smul_smul, hΔ, smul_add]
    simp [hd.ne']
  have hkey : d⁻¹ • T v₀ - (-(Ω (H₀ x) q) • z₀ + Δ₀ x) =
      (α • P (T (H₀ x)) + Ω (H₀ x) q • z₀) + d⁻¹ • P (T (graphMap H₀ Δ₀ α d (πD v₀))) := by
    rw [hTv, smul_add, hx, neg_smul]
    abel
  rw [hkey]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖α • P (T (H₀ x)) + Ω (H₀ x) q • z₀‖ ≤ ε₁ * ‖H₀ x‖ := hPYT _
      _ ≤ ε₁ * (‖H₀‖ * ‖x‖) := mul_le_mul_of_nonneg_left (H₀.le_opNorm x) hε₁
      _ = ε₁ * ‖H₀‖ * ‖x‖ := by ring
  · have h1 := norm_PYT_graphMap_le T P H₀ Δ₀ Ω q z₀ hd.le hε₁ hPYT hΔ (πD v₀) (α := α)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd.le)]
    calc d⁻¹ * ‖P (T (graphMap H₀ Δ₀ α d (πD v₀)))‖
        ≤ d⁻¹ * (d * dispBound Ω q z₀ H₀ Δ₀ ε₁ * ‖πD v₀‖) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hd.le)
      _ = dispBound Ω q z₀ H₀ Δ₀ ε₁ * ‖πD v₀‖ := by
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
      _ ≤ dispBound Ω q z₀ H₀ Δ₀ ε₁ * (‖πD‖ * ‖v₀‖) := by
          refine mul_le_mul_of_nonneg_left (πD.le_opNorm v₀) ?_
          rw [dispBound]; positivity
      _ = dispBound Ω q z₀ H₀ Δ₀ ε₁ * ‖πD‖ * ‖v₀‖ := by ring

/-- **Section 10.3, assembled: the correction and the developed terminal displacement.**
Hypotheses beyond those of `mixed_displacement`:
* `hπ`, `hπmem`, `hh`, `hRD` (D): as in `correction_linear` (Section 8.3): `π_D` is the projection
  onto `D̃` along the graph complement `𝒩_a ⊕ Q'`, `h₀` takes values there, and `R_T` is the
  identity modulo `D̃` ("`P_Y` with kernel `T D̃`").
* `hback` ((5.3) + D): "the compact backward estimate `d ‖T⁻¹|_{Y₂^⊥}‖ = o_P(1)`", applied to
  `T R_T v = P_Y T v ∈ Y₂^⊥` ("Take the projection `P_Y` … with image in `Y₂^⊥`"): `β` is the value
  of this `o(1)`.
* `hsmall`: `β B ‖π_D‖ ≤ ε < 1` (late visits). Conclusions: a continuous linear `M` (the corrected
  point is `M x`, `v₀ = M x - x`) solving the correction equation, mapping `D̃` into and onto the
  partner plane `graph(h₀)`, with `‖v₀‖ ≤ ε/(1-ε) ‖x‖` ("`v₀ = o(1)` … and `x + v₀` in the partner
  plane, since `R_T` is the identity modulo `D̃`"), and the displacement formula `‖d⁻¹ T v₀ + Ω(H₀
  x, q_j) z₀ - Δ₀ x‖ ≤ (ε₁ ‖H₀‖ + B ‖π_D‖ ε/(1-ε)) ‖x‖`. -/
theorem mixed_correction [CompleteSpace V] (T P R πD H₀ Δ₀ : V →L[ℝ] V)
    (Ω : V →L[ℝ] V →L[ℝ] ℝ) (q z₀ : V) (D N : Submodule ℝ V) {α d ε₁ β ε : ℝ} (hd : 0 < d)
    (hε₁ : 0 ≤ ε₁) (hβ : 0 ≤ β)
    (hPYT : ∀ w, ‖α • P (T w) + Ω w q • z₀‖ ≤ ε₁ * ‖w‖)
    (hΔ : ∀ u, P (T (Δ₀ u)) = Δ₀ u) (hTR : ∀ v, T (R v) = P (T v))
    (hπ : ∀ x ∈ D, ∀ n ∈ N, πD (x + n) = x) (hπmem : ∀ v, πD v ∈ D)
    (hh : ∀ u ∈ D, graphMap H₀ Δ₀ α d u ∈ N) (hRD : ∀ v, R v - v ∈ D)
    (hback : ∀ v, d * ‖R v‖ ≤ β * ‖P (T v)‖)
    (hsmall : β * dispBound Ω q z₀ H₀ Δ₀ ε₁ * ‖πD‖ ≤ ε) (hε : ε < 1) :
    ∃ M : V →L[ℝ] V,
      (∀ x, M x - x = R (graphMap H₀ Δ₀ α d (πD (x + (M x - x))))) ∧
      (∀ x ∈ D, M x = πD (M x) + graphMap H₀ Δ₀ α d (πD (M x))) ∧
      (∀ u ∈ D, ∃ x ∈ D, M x = u + graphMap H₀ Δ₀ α d u) ∧
      (∀ x, ‖M x - x‖ ≤ ε / (1 - ε) * ‖x‖) ∧
      ∀ x ∈ D, ‖d⁻¹ • T (M x - x) - (-(Ω (H₀ x) q) • z₀ + Δ₀ x)‖ ≤
        (ε₁ * ‖H₀‖ + dispBound Ω q z₀ H₀ Δ₀ ε₁ * ‖πD‖ * (ε / (1 - ε))) * ‖x‖ := by
  have hB : 0 ≤ dispBound Ω q z₀ H₀ Δ₀ ε₁ := by rw [dispBound]; positivity
  have hε0 : 0 ≤ ε := le_trans (by positivity) hsmall
  -- `‖R_T h₀ π_D‖ ≤ ε`
  have hA : ‖R ∘L graphMap H₀ Δ₀ α d ∘L πD‖ ≤ ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ hε0 fun v => ?_
    have h1 := hback (graphMap H₀ Δ₀ α d (πD v))
    have h2 := norm_PYT_graphMap_le T P H₀ Δ₀ Ω q z₀ hd.le hε₁ hPYT hΔ (πD v) (α := α)
    have h3 := πD.le_opNorm v
    have h4 : d * ‖R (graphMap H₀ Δ₀ α d (πD v))‖ ≤
        d * (β * dispBound Ω q z₀ H₀ Δ₀ ε₁ * ‖πD‖ * ‖v‖) := by
      calc d * ‖R (graphMap H₀ Δ₀ α d (πD v))‖
          ≤ β * (d * dispBound Ω q z₀ H₀ Δ₀ ε₁ * ‖πD v‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hβ)
        _ ≤ β * (d * dispBound Ω q z₀ H₀ Δ₀ ε₁ * (‖πD‖ * ‖v‖)) := by gcongr
        _ = d * (β * dispBound Ω q z₀ H₀ Δ₀ ε₁ * ‖πD‖ * ‖v‖) := by ring
    have h5 := le_of_mul_le_mul_left h4 hd
    exact h5.trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg v))
  obtain ⟨M, hM1, -, hM3, hM4, hM5⟩ :=
    correction_linear D N πD (graphMap H₀ Δ₀ α d) R hπ hπmem hh hRD hA hε
  refine ⟨M, hM1, hM3, hM4, hM5, fun x hx => ?_⟩
  have hπx : πD x = x := by
    have := hπ x hx 0 N.zero_mem
    rwa [add_zero] at this
  have h := mixed_displacement T P R πD H₀ Δ₀ Ω q z₀ hd hε₁ hPYT hΔ hTR hπx (hM1 x)
  refine h.trans ?_
  have h6 := mul_le_mul_of_nonneg_left (hM5 x)
    (mul_nonneg hB (norm_nonneg πD))
  calc ε₁ * ‖H₀‖ * ‖x‖ + dispBound Ω q z₀ H₀ Δ₀ ε₁ * ‖πD‖ * ‖M x - x‖
      ≤ ε₁ * ‖H₀‖ * ‖x‖ + dispBound Ω q z₀ H₀ Δ₀ ε₁ * ‖πD‖ * (ε / (1 - ε) * ‖x‖) := by
        linarith
    _ = (ε₁ * ‖H₀‖ + dispBound Ω q z₀ H₀ Δ₀ ε₁ * ‖πD‖ * (ε / (1 - ε))) * ‖x‖ := by ring

end Displacement

end MixedCase

end RationalBilliards
