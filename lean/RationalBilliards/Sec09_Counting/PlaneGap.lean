/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.LinearStrips
import RationalBilliards.Sec09_Counting.RowPacking

/-!
# Changing and transporting the reference plane (Remark 9.5 and Lemma 9.6)

Two linear-algebra statements of Section 9 of the paper, in coordinates: vectors are functions
`Fin d → ℝ`, lengths are Euclidean (`eucl v = sqrt (v ⬝ᵥ v)`), matrices act by `*ᵥ`, and the
squared `m`-dimensional volume of a frame `M` is `gramDet M = det (MᵀM)`.

* `gramDet_graph_le` (Remark 9.5).  The plane `R` is the graph over the plane `R_i` (orthonormal
  frame `P`) of a map of norm `≤ η` into `R_i^⊥`, so that `P + N` is a frame of `R`.  Then
  `A (P + N) = X (A P)` with `X = 1 + A N Pᵀ A⁻¹`, a map of norm at most `1 + a b η`, whence
  `gramDet (A (P + N)) ≤ (1 + a b η)^(2m) gramDet (A P)`.  The graph frame has
  `(P + N)ᵀ (P + N) = 1 + NᵀN`, hence squared volume at least one.
* `dist_transport_le` (Lemma 9.6, directed form).  For `v` in the source plane `E` the vector
  `A (v + H v)` of the transported partner plane differs from `A v ∈ A E` by `A H v`, and
  modulo `A E` this is `Ω(v, y) A w` up to an error of size `a δ ‖v‖`.  The pairing is
  preserved, so `Ω(v, y) = e^{-h} Ω(A v, y₁)` with the bounded next row `y₁ = e^h A y`, and
  `‖A v‖ ≤ 2 ‖A (v + H v)‖` because the perturbation is small.

**Degenerate cases.**  All constants may vanish and `m = 0`, `d = 0` are allowed.
-/

open Matrix

namespace RationalBilliards

/-! ### Euclidean lengths: a few more identities -/

section Eucl

variable {d e m : ℕ}

private lemma eucl_sq' (v : Fin d → ℝ) : eucl v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (dotProduct_self_nonneg' v)

private lemma eucl_zero' : eucl (0 : Fin d → ℝ) = 0 := by
  simp [eucl]

private lemma eucl_smul' (c : ℝ) (v : Fin d → ℝ) : eucl (c • v) = |c| * eucl v := by
  rw [eucl, eucl, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]

private lemma eucl_sub_le' (u v : Fin d → ℝ) : eucl (u - v) ≤ eucl u + eucl v := by
  rw [sub_eq_add_neg, ← eucl_neg v]
  exact eucl_add_le _ _

/-- an operator norm bound, in terms of lengths or of their squares -/
private lemma eucl_mulVec_le_iff (A : Matrix (Fin e) (Fin d) ℝ) {a : ℝ} (ha : 0 ≤ a)
    (v : Fin d → ℝ) :
    eucl (A *ᵥ v) ≤ a * eucl v ↔ (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ a ^ 2 * (v ⬝ᵥ v) := by
  rw [eucl_le_iff _ (mul_nonneg ha (eucl_nonneg v)), mul_pow, eucl_sq']

/-- `(A u) ⬝ (B u') = u ⬝ (AᵀB u')` -/
private lemma mulVec_dotProduct_mulVec_two {k : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin k) ℝ) (u : Fin m → ℝ) (u' : Fin k → ℝ) :
    (A *ᵥ u) ⬝ᵥ (B *ᵥ u') = u ⬝ᵥ ((A.transpose * B) *ᵥ u') := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u, Matrix.vecMul_transpose]

/-- the transpose of an orthonormal frame does not increase lengths (`P Pᵀ` is the orthogonal
projection onto the range of `P`) -/
private lemma eucl_transpose_mulVec_le {P : Matrix (Fin d) (Fin m) ℝ}
    (hP : P.transpose * P = 1) (u : Fin d → ℝ) : eucl (P.transpose *ᵥ u) ≤ eucl u := by
  rw [eucl_le_iff _ (eucl_nonneg u), eucl_sq']
  have h1 : u ⬝ᵥ (P *ᵥ (P.transpose *ᵥ u)) = (P.transpose *ᵥ u) ⬝ᵥ (P.transpose *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h2 : (P *ᵥ (P.transpose *ᵥ u)) ⬝ᵥ (P *ᵥ (P.transpose *ᵥ u)) =
      (P.transpose *ᵥ u) ⬝ᵥ (P.transpose *ᵥ u) :=
    mulVec_dotProduct_mulVec_of_orthonormal hP _
  have h3 : 0 ≤ (u - P *ᵥ (P.transpose *ᵥ u)) ⬝ᵥ (u - P *ᵥ (P.transpose *ᵥ u)) :=
    dotProduct_self_nonneg' _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h2,
    dotProduct_comm (P *ᵥ (P.transpose *ᵥ u)) u, h1] at h3
  linarith

end Eucl

/-! ### Remark 9.5: changing the reference plane -/

/-- **Remark 9.5.**  `P` is an orthonormal frame of `R_i`, `P + N` a frame of the graph `R`
(`N` has columns orthogonal to `R_i`, operator norm `≤ η`); `A` has norm `≤ a` and its inverse
norm `≤ b`.  Then the squared `m`-volume of `A` on the graph frame is at most
`(1 + a b η)^(2m)` times that on `P`, while the graph frame itself has squared volume `≥ 1`. -/
theorem gramDet_graph_le {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (P N : Matrix (Fin d) (Fin m) ℝ) (hP : P.transpose * P = 1) (hPN : P.transpose * N = 0)
    {a b η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 ≤ η)
    (hA : ∀ v : Fin d → ℝ, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ a ^ 2 * (v ⬝ᵥ v))
    (hAinv : ∀ v : Fin d → ℝ, v ⬝ᵥ v ≤ b ^ 2 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)))
    (hN : ∀ w : Fin m → ℝ, (N *ᵥ w) ⬝ᵥ (N *ᵥ w) ≤ η ^ 2 * (w ⬝ᵥ w)) :
    gramDet (A * (P + N)) ≤ (1 + a * b * η) ^ (2 * m) * gramDet (A * P) ∧
      1 ≤ gramDet (P + N) := by
  have hAe : ∀ v : Fin d → ℝ, eucl (A *ᵥ v) ≤ a * eucl v := fun v =>
    (eucl_mulVec_le_iff A ha v).2 (hA v)
  have hNe : ∀ w : Fin m → ℝ, eucl (N *ᵥ w) ≤ η * eucl w := fun w =>
    (eucl_mulVec_le_iff N hη w).2 (hN w)
  -- `A` is injective, hence invertible
  have hinj : Function.Injective A.mulVec := by
    intro v w hvw
    have hvw' : A *ᵥ v = A *ᵥ w := hvw
    have h := hAinv (v - w)
    rw [Matrix.mulVec_sub, hvw', sub_self, dotProduct_zero, mul_zero] at h
    have h0 : (v - w) ⬝ᵥ (v - w) = 0 := le_antisymm h (dotProduct_self_nonneg' _)
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h0)
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hAinve : ∀ v : Fin d → ℝ, eucl (A⁻¹ *ᵥ v) ≤ b * eucl v := by
    intro v
    have h := hAinv (A⁻¹ *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec] at h
    rw [eucl_le_iff _ (mul_nonneg hb (eucl_nonneg v)), mul_pow, eucl_sq']
    exact h
  -- the map from `A R_i` to `A R`
  obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin d) (Fin d) ℝ, X = 1 + A * N * P.transpose * A⁻¹ := ⟨_, rfl⟩
  have hXA : X * (A * P) = A * (P + N) := by
    rw [hX, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add]
    congr 1
    calc A * N * P.transpose * A⁻¹ * (A * P)
        = A * N * P.transpose * (A⁻¹ * A) * P := by simp only [Matrix.mul_assoc]
      _ = A * (N * (P.transpose * P)) := by
          rw [hinv, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = A * N := by rw [hP, Matrix.mul_one]
  have hc : 0 ≤ 1 + a * b * η := by positivity
  have hXv : ∀ v : Fin d → ℝ, (X *ᵥ v) ⬝ᵥ (X *ᵥ v) ≤ (1 + a * b * η) ^ 2 * (v ⬝ᵥ v) := by
    intro v
    rw [← eucl_mulVec_le_iff X hc]
    have hsplit : X *ᵥ v = v + A *ᵥ (N *ᵥ (P.transpose *ᵥ (A⁻¹ *ᵥ v))) := by
      rw [hX, Matrix.add_mulVec, Matrix.one_mulVec]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hsplit]
    have h1 : eucl (A *ᵥ (N *ᵥ (P.transpose *ᵥ (A⁻¹ *ᵥ v)))) ≤ a * (η * (b * eucl v)) := by
      refine (hAe _).trans (mul_le_mul_of_nonneg_left ?_ ha)
      refine (hNe _).trans (mul_le_mul_of_nonneg_left ?_ hη)
      exact (eucl_transpose_mulVec_le hP _).trans (hAinve v)
    calc eucl (v + A *ᵥ (N *ᵥ (P.transpose *ᵥ (A⁻¹ *ᵥ v))))
        ≤ eucl v + eucl (A *ᵥ (N *ᵥ (P.transpose *ᵥ (A⁻¹ *ᵥ v)))) := eucl_add_le _ _
      _ ≤ eucl v + a * (η * (b * eucl v)) := by linarith
      _ = (1 + a * b * η) * eucl v := by ring
  refine ⟨?_, ?_⟩
  · rw [← hXA]
    exact gramDet_mul_le_of_opNorm X (A * P) hc hXv
  · have hlow : ∀ w : Fin m → ℝ,
        (1 : ℝ) ^ 2 * (w ⬝ᵥ w) ≤ ((P + N) *ᵥ w) ⬝ᵥ ((P + N) *ᵥ w) := by
      intro w
      have h1 : (P *ᵥ w) ⬝ᵥ (N *ᵥ w) = 0 := by
        rw [mulVec_dotProduct_mulVec_two, hPN, Matrix.zero_mulVec, dotProduct_zero]
      have h2 : (N *ᵥ w) ⬝ᵥ (P *ᵥ w) = 0 := by rw [dotProduct_comm, h1]
      have h3 : 0 ≤ (N *ᵥ w) ⬝ᵥ (N *ᵥ w) := dotProduct_self_nonneg' _
      rw [Matrix.add_mulVec, add_dotProduct, dotProduct_add, dotProduct_add,
        mulVec_dotProduct_mulVec_of_orthonormal hP, h1, h2]
      linarith
    have h := le_gramDet_mul_of_lower (P + N) (1 : Matrix (Fin m) (Fin m) ℝ) zero_le_one hlow
    have h1 : gramDet (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by simp [gramDet]
    rwa [one_pow, one_mul, Matrix.mul_one, h1] at h

/-! ### The distance to a subspace -/

section DistTo

variable {d k : ℕ}

/-- Euclidean distance from a vector to a subspace -/
noncomputable def distTo (E : Submodule ℝ (Fin d → ℝ)) (v : Fin d → ℝ) : ℝ :=
  ⨅ e : E, eucl (v - (e : Fin d → ℝ))

lemma distTo_nonneg (E : Submodule ℝ (Fin d → ℝ)) (v : Fin d → ℝ) : 0 ≤ distTo E v :=
  le_ciInf fun _ => eucl_nonneg _

/-- every point of the subspace bounds the distance -/
lemma distTo_le (E : Submodule ℝ (Fin d → ℝ)) (v : Fin d → ℝ) {e : Fin d → ℝ} (he : e ∈ E) :
    distTo E v ≤ eucl (v - e) :=
  ciInf_le (f := fun e : E => eucl (v - (e : Fin d → ℝ)))
    ⟨0, by rintro _ ⟨e, rfl⟩; exact eucl_nonneg _⟩ ⟨e, he⟩

/-- a common lower bound of the distances to the points of the subspace -/
lemma le_distTo {E : Submodule ℝ (Fin d → ℝ)} {v : Fin d → ℝ} {c : ℝ}
    (h : ∀ e ∈ E, c ≤ eucl (v - e)) : c ≤ distTo E v :=
  le_ciInf fun e => h e e.2

lemma distTo_le_eucl (E : Submodule ℝ (Fin d → ℝ)) (v : Fin d → ℝ) : distTo E v ≤ eucl v := by
  simpa using distTo_le E v E.zero_mem

/-- approximants: the infimum is approached -/
lemma exists_eucl_sub_lt (E : Submodule ℝ (Fin d → ℝ)) (v : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ e ∈ E, eucl (v - e) < distTo E v + ε := by
  obtain ⟨e, he⟩ := exists_lt_of_ciInf_lt (f := fun e : E => eucl (v - (e : Fin d → ℝ)))
    (lt_add_of_pos_right (distTo E v) hε)
  exact ⟨e, e.2, he⟩

lemma distTo_of_mem {E : Submodule ℝ (Fin d → ℝ)} {e : Fin d → ℝ} (he : e ∈ E) :
    distTo E e = 0 := by
  refine le_antisymm ?_ (distTo_nonneg _ _)
  have h := distTo_le E e he
  rwa [sub_self, eucl_zero'] at h

/-- the distance is invariant under translation by elements of the subspace -/
lemma distTo_add_mem (E : Submodule ℝ (Fin d → ℝ)) (v : Fin d → ℝ) {e : Fin d → ℝ}
    (he : e ∈ E) : distTo E (v + e) = distTo E v := by
  refine le_antisymm (le_distTo fun f hf => ?_) (le_distTo fun f hf => ?_)
  · have h := distTo_le E (v + e) (E.add_mem hf he)
    rwa [show v + e - (f + e) = v - f by abel] at h
  · have h := distTo_le E v (E.sub_mem hf he)
    rwa [show v - (f - e) = v + e - f by abel] at h

lemma distTo_mem_add (E : Submodule ℝ (Fin d → ℝ)) (v : Fin d → ℝ) {e : Fin d → ℝ}
    (he : e ∈ E) : distTo E (e + v) = distTo E v := by
  rw [add_comm]
  exact distTo_add_mem E v he

/-- subadditivity -/
lemma distTo_add_le (E : Submodule ℝ (Fin d → ℝ)) (u v : Fin d → ℝ) :
    distTo E (u + v) ≤ distTo E u + distTo E v := by
  have h1 : ∀ e₁ ∈ E, ∀ e₂ ∈ E, distTo E (u + v) ≤ eucl (u - e₁) + eucl (v - e₂) := by
    intro e₁ h₁ e₂ h₂
    refine (distTo_le E (u + v) (E.add_mem h₁ h₂)).trans ?_
    rw [show u + v - (e₁ + e₂) = (u - e₁) + (v - e₂) by abel]
    exact eucl_add_le _ _
  have h2 : ∀ e₁ ∈ E, distTo E (u + v) - eucl (u - e₁) ≤ distTo E v := fun e₁ h₁ =>
    le_distTo fun e₂ h₂ => by linarith [h1 e₁ h₁ e₂ h₂]
  have h3 : distTo E (u + v) - distTo E v ≤ distTo E u :=
    le_distTo fun e₁ h₁ => by linarith [h2 e₁ h₁]
  linarith

lemma distTo_smul_le (E : Submodule ℝ (Fin d → ℝ)) (c : ℝ) (v : Fin d → ℝ) :
    distTo E (c • v) ≤ |c| * distTo E v := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, abs_zero, zero_mul]
    exact (distTo_of_mem E.zero_mem).le
  · have hc' : 0 < |c| := abs_pos.2 hc
    rw [← div_le_iff₀' hc']
    refine le_distTo fun e he => ?_
    rw [div_le_iff₀' hc', ← eucl_smul', smul_sub]
    exact distTo_le E _ (E.smul_mem c he)

/-- the image of an approximant: a matrix of norm `≤ a` increases distances to a subspace (and
its image) at most by the factor `a` -/
lemma distTo_map_mulVec_le (A : Matrix (Fin k) (Fin d) ℝ) (E : Submodule ℝ (Fin d → ℝ)) {a : ℝ}
    (ha : 0 ≤ a) (hA : ∀ v : Fin d → ℝ, eucl (A *ᵥ v) ≤ a * eucl v) (u : Fin d → ℝ) :
    distTo (E.map A.mulVecLin) (A *ᵥ u) ≤ a * distTo E u := by
  have h : ∀ f ∈ E, distTo (E.map A.mulVecLin) (A *ᵥ u) ≤ a * eucl (u - f) := by
    intro f hf
    have hf' : A *ᵥ f ∈ E.map A.mulVecLin := Submodule.mem_map_of_mem hf
    refine (distTo_le _ _ hf').trans ?_
    rw [← Matrix.mulVec_sub]
    exact hA _
  rcases ha.eq_or_lt with ha0 | ha'
  · have h0 := h 0 E.zero_mem
    rw [← ha0, zero_mul] at h0 ⊢
    exact h0
  · rw [← div_le_iff₀' ha']
    exact le_distTo fun f hf => (div_le_iff₀' ha').2 (h f hf)

end DistTo

/-! ### Lemma 9.6: transport of a common comparison plane -/

/-- **Lemma 9.6 (directed form).**  `A` has norm `≤ a` and inverse norm `≤ b` and preserves the
pairing `Ω(u, v) = u ⬝ᵥ J *ᵥ v`; the next row `y₁ = e^h A y` is bounded by `c₁`; modulo the
source plane `E` the graph map `H` is `v ↦ Ω(v, y) w` up to an error of norm `≤ δ`, and
`A H` is at most half of `A` on `E`.  Then every point of the transported partner plane
`A (1 + H) E` is within relative distance `2 (e^{-h} c₁ dist(A w, A E) + a b δ)` of `A E`. -/
theorem dist_transport_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (J : Matrix (Fin d) (Fin d) ℝ)
    (E : Submodule ℝ (Fin d → ℝ)) (H : Matrix (Fin d) (Fin d) ℝ) (y w : Fin d → ℝ)
    {a b c₁ δ h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc₁ : 0 ≤ c₁) (hδ : 0 ≤ δ)
    -- norm bounds for `A` and its inverse
    (hA : ∀ v : Fin d → ℝ, eucl (A *ᵥ v) ≤ a * eucl v)
    (hAinv : ∀ v : Fin d → ℝ, eucl v ≤ b * eucl (A *ᵥ v))
    -- the pairing `Ω(u, v) = u ⬝ᵥ J *ᵥ v` is preserved by `A`
    (hJ : A.transpose * J * A = J)
    -- the next row `y₁ = e^h A y` is bounded: `|Ω(v₁, y₁)| ≤ c₁ ‖v₁‖`
    (hy₁ : ∀ v₁ : Fin d → ℝ, |v₁ ⬝ᵥ J *ᵥ (Real.exp h • (A *ᵥ y))| ≤ c₁ * eucl v₁)
    -- the graph map modulo `E`: `H v = Ω(v, y) w + (error of size ≤ δ ‖v‖)` modulo `E`
    (hH : ∀ v ∈ E, distTo E (H *ᵥ v - (v ⬝ᵥ J *ᵥ y) • w) ≤ δ * eucl v)
    -- the perturbation is small: `‖A H v‖ ≤ ‖A v‖ / 2` on `E`
    (hsmall : ∀ v ∈ E, eucl (A *ᵥ (H *ᵥ v)) ≤ eucl (A *ᵥ v) / 2) :
    ∀ v ∈ E, distTo (E.map A.mulVecLin) (A *ᵥ (v + H *ᵥ v)) ≤
      2 * (Real.exp (-h) * c₁ * distTo (E.map A.mulVecLin) (A *ᵥ w) + a * b * δ) *
        eucl (A *ᵥ (v + H *ᵥ v)) := by
  intro v hv
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = v ⬝ᵥ J *ᵥ y := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = distTo (E.map A.mulVecLin) (A *ᵥ w) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ distTo_nonneg _ _
  have hAv : A *ᵥ v ∈ E.map A.mulVecLin := Submodule.mem_map_of_mem hv
  -- translation by `A v ∈ A E`
  have h1 : distTo (E.map A.mulVecLin) (A *ᵥ (v + H *ᵥ v)) =
      distTo (E.map A.mulVecLin) (A *ᵥ (H *ᵥ v)) := by
    rw [Matrix.mulVec_add]
    exact distTo_mem_add _ _ hAv
  -- the class of `A H v` modulo `A E`
  have hdecomp : A *ᵥ (H *ᵥ v) = s • (A *ᵥ w) + A *ᵥ (H *ᵥ v - s • w) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    abel
  have h2 : distTo (E.map A.mulVecLin) (A *ᵥ (H *ᵥ v)) ≤ |s| * D + a * (δ * eucl v) := by
    rw [hdecomp, hD]
    refine (distTo_add_le _ _ _).trans (add_le_add (distTo_smul_le _ _ _) ?_)
    have hHv := hH v hv
    rw [← hs] at hHv
    exact (distTo_map_mulVec_le A E ha hA _).trans (mul_le_mul_of_nonneg_left hHv ha)
  -- the pairing is preserved
  have hs' : Real.exp h * s = (A *ᵥ v) ⬝ᵥ J *ᵥ (Real.exp h • (A *ᵥ y)) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hs]
    congr 1
    conv_lhs => rw [← hJ]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v,
      Matrix.vecMul_transpose]
  have hsabs : |s| ≤ Real.exp (-h) * (c₁ * eucl (A *ᵥ v)) := by
    have hy := hy₁ (A *ᵥ v)
    rw [← hs', abs_mul, abs_of_pos (Real.exp_pos h)] at hy
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos h)]
    exact hy
  -- the perturbation is small
  have hv1 : eucl (A *ᵥ v) ≤ 2 * eucl (A *ᵥ (v + H *ᵥ v)) := by
    have h3 : eucl (A *ᵥ (v + H *ᵥ v) - A *ᵥ (H *ᵥ v)) ≤
        eucl (A *ᵥ (v + H *ᵥ v)) + eucl (A *ᵥ (H *ᵥ v)) := eucl_sub_le' _ _
    rw [Matrix.mulVec_add, add_sub_cancel_right] at h3
    rw [Matrix.mulVec_add]
    linarith [hsmall v hv]
  have hK : 0 ≤ Real.exp (-h) * c₁ * D + a * b * δ := by
    have := (Real.exp_pos (-h)).le
    positivity
  rw [h1, ← hD]
  calc distTo (E.map A.mulVecLin) (A *ᵥ (H *ᵥ v)) ≤ |s| * D + a * (δ * eucl v) := h2
    _ ≤ Real.exp (-h) * (c₁ * eucl (A *ᵥ v)) * D + a * (δ * (b * eucl (A *ᵥ v))) :=
        add_le_add (mul_le_mul_of_nonneg_right hsabs hD0)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hAinv v) hδ) ha)
    _ = (Real.exp (-h) * c₁ * D + a * b * δ) * eucl (A *ᵥ v) := by ring
    _ ≤ (Real.exp (-h) * c₁ * D + a * b * δ) * (2 * eucl (A *ᵥ (v + H *ᵥ v))) :=
        mul_le_mul_of_nonneg_left hv1 hK
    _ = 2 * (Real.exp (-h) * c₁ * D + a * b * δ) * eucl (A *ᵥ (v + H *ᵥ v)) := by ring

end RationalBilliards
