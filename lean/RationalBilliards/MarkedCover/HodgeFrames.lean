/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Tactic

/-!
# The Hodge frames of the marked cover, by linear algebra

`Sat9Top.CoverCore` has two measurable families of frames (tex 799–807): `hframe`, symplectic and
orthonormal for the Hodge norm on the absolute tangent space, and `bframe`, the same on the balanced
space, the complement of the tautological plane.  Here both are constructed:

* `exists_hframe`: from the Hodge matrix `G` (Borel, positive definite) and its compatibility
  `G J G = J` with the intersection form: `G^{-1/2}` is such a frame (`sqrt_frame`). The
  compatibility says that the Hodge star maps the tangent space to itself ([Fi16a, Theorem 1.3],
  tex 801–806).
* `exists_bframe`: from `hframe` and `G x = J y` for the two period rows `x`, `y` ("The pair is
  Hodge-orthonormal in area one, and its orthogonal complement is stable under the Hodge star", tex
  806–807).  One base point is treated by a basis (`exists_base`); the other points by a unitary
  reflection that depends on the point in a Borel way (`rot`);
* `star_of_frame`: `G x = J y` from the norms of `x` and `y` and `Ω(x, y) = 1`.

The statements are about matrices only; `N = 2` (`B = 0`) is included.
-/

open Matrix Set MeasureTheory

namespace RationalBilliards
namespace Sat13
namespace Frame

variable {N : ℕ}

/-- `J` is an orthogonal antisymmetric matrix -/
structure IsCx (J : Matrix (Fin N) (Fin N) ℝ) : Prop where
  anti : Jᵀ = -J
  orth : Jᵀ * J = 1

namespace IsCx

variable {J : Matrix (Fin N) (Fin N) ℝ} (h : IsCx J)
include h

lemma sq : J * J = -1 := by
  have := h.orth
  rw [h.anti, Matrix.neg_mul] at this
  rw [← this, neg_neg]

lemma dot_J (v w : Fin N → ℝ) : v ⬝ᵥ (J *ᵥ w) = -((J *ᵥ v) ⬝ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.anti, Matrix.neg_mulVec,
    neg_dotProduct]

lemma dot_JJ (v w : Fin N → ℝ) : (J *ᵥ v) ⬝ᵥ (J *ᵥ w) = v ⬝ᵥ w := by
  rw [h.dot_J, Matrix.mulVec_mulVec, h.sq, Matrix.neg_mulVec, Matrix.one_mulVec, neg_dotProduct,
    neg_neg]

lemma dot_self (v : Fin N → ℝ) : v ⬝ᵥ (J *ᵥ v) = 0 := by
  have := h.dot_J v v
  rw [dotProduct_comm (J *ᵥ v)] at this
  linarith

lemma JJ (v : Fin N → ℝ) : J *ᵥ (J *ᵥ v) = -v := by
  rw [Matrix.mulVec_mulVec, h.sq, Matrix.neg_mulVec, Matrix.one_mulVec]

end IsCx

/-- `k` vectors that are orthonormal together with their images under `J` -/
structure IsUF (J : Matrix (Fin N) (Fin N) ℝ) {k : ℕ} (e : Fin k → Fin N → ℝ) : Prop where
  dot : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0
  dotJ : ∀ i j, e i ⬝ᵥ (J *ᵥ e j) = 0

/-- the matrix with columns `e i`, `J e i` -/
def mat (J : Matrix (Fin N) (Fin N) ℝ) {k : ℕ} (e : Fin k → Fin N → ℝ) :
    Matrix (Fin N) (Fin k ⊕ Fin k) ℝ :=
  Matrix.of fun a c => Sum.elim (fun i => e i a) (fun i => (J *ᵥ e i) a) c

/-- the standard complex structure on the columns -/
def std (k : ℕ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ := Matrix.fromBlocks 0 (-1) 1 0

lemma mat_tr_mul {J : Matrix (Fin N) (Fin N) ℝ} {k : ℕ} (e : Fin k → Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (c d) :
    ((mat J e)ᵀ * A * mat J e) c d =
      (Sum.elim e (fun i => J *ᵥ e i) c) ⬝ᵥ (A *ᵥ (Sum.elim e (fun i => J *ᵥ e i) d)) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ d, (fun a => mat J e a d) = Sum.elim e (fun i => J *ᵥ e i) d := by
    rintro (d | d) <;> rfl
  rw [Matrix.transpose_apply, Matrix.mul_apply', h1]
  rcases c with c | c <;> rfl

lemma mat_orth {J : Matrix (Fin N) (Fin N) ℝ} (h : IsCx J) {k : ℕ} {e : Fin k → Fin N → ℝ}
    (he : IsUF J e) : (mat J e)ᵀ * mat J e = 1 := by
  ext c d
  have := mat_tr_mul (J := J) e 1 c d
  rw [Matrix.mul_one, Matrix.one_mulVec] at this
  rw [this]
  rcases c with c | c <;> rcases d with d | d
  · simp [he.dot, Matrix.one_apply]
  · simp [he.dotJ]
  · simp [dotProduct_comm (J *ᵥ e c), he.dotJ]
  · simp [h.dot_JJ, he.dot, Matrix.one_apply]

lemma mat_J {J : Matrix (Fin N) (Fin N) ℝ} (h : IsCx J) {k : ℕ} {e : Fin k → Fin N → ℝ}
    (he : IsUF J e) : (mat J e)ᵀ * J * mat J e = std k := by
  ext c d
  rw [mat_tr_mul]
  rcases c with c | c <;> rcases d with d | d
  · simp [he.dotJ, std]
  · simp [h.JJ, he.dot, std, Matrix.one_apply]
  · simp [h.dot_JJ, he.dot, std, Matrix.one_apply]
  · simp [h.JJ, dotProduct_comm (J *ᵥ e c), he.dotJ, std]

lemma le_of_orth {k : ℕ} {B : Matrix (Fin N) (Fin k ⊕ Fin k) ℝ} (hB : Bᵀ * B = 1) :
    2 * k ≤ N := by
  have h1 : (Bᵀ * B).rank ≤ Bᵀ.rank := Matrix.rank_mul_le_left _ _
  have h2 : Bᵀ.rank ≤ Fintype.card (Fin N) := Matrix.rank_le_card_width _
  rw [hB, Matrix.rank_one] at h1
  simp only [Fintype.card_sum, Fintype.card_fin] at h1 h2
  omega

/-- one more vector -/
lemma extend {J : Matrix (Fin N) (Fin N) ℝ} (h : IsCx J) {k : ℕ} {e : Fin k → Fin N → ℝ}
    (he : IsUF J e) (hk : 2 * k < N) :
    ∃ e' : Fin (k + 1) → Fin N → ℝ, IsUF J e' ∧ ∀ i : Fin k, e' i.castSucc = e i := by
  obtain ⟨v, hv, hv0⟩ : ∃ v, (mat J e)ᵀ *ᵥ v = 0 ∧ v ≠ 0 := by
    have h1 : LinearMap.ker ((mat J e)ᵀ).mulVecLin ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
    obtain ⟨v, hv, h0⟩ := (Submodule.ne_bot_iff _).1 h1
    exact ⟨v, hv, h0⟩
  have hvv : 0 < v ⬝ᵥ v := by
    have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    rcases h0.eq_or_lt with h1 | h1
    · exact absurd (dotProduct_self_eq_zero.1 h1.symm) hv0
    · exact h1
  set w := (√(v ⬝ᵥ v))⁻¹ • v with hw
  have hww : w ⬝ᵥ w = 1 := by
    rw [hw, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have := Real.mul_self_sqrt hvv.le
    have h2 : √(v ⬝ᵥ v) ≠ 0 := (Real.sqrt_pos.2 hvv).ne'
    field_simp
    nlinarith
  have h1 : ∀ i, e i ⬝ᵥ w = 0 := fun i => by
    have := congrFun hv (Sum.inl i)
    have h2 : e i ⬝ᵥ v = 0 := this
    rw [hw, dotProduct_smul, h2, smul_zero]
  have h2 : ∀ i, (J *ᵥ e i) ⬝ᵥ w = 0 := fun i => by
    have := congrFun hv (Sum.inr i)
    have h2 : (J *ᵥ e i) ⬝ᵥ v = 0 := this
    rw [hw, dotProduct_smul, h2, smul_zero]
  refine ⟨Fin.snoc e w, ⟨fun i j => ?_, fun i j => ?_⟩, fun i => by simp⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [hww]
    · simp [dotProduct_comm w, h1, (Fin.castSucc_lt_last j).ne']
    · simp [h1, (Fin.castSucc_lt_last i).ne]
    · simp [he.dot]
  · refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [h.dot_self]
    · simp [dotProduct_comm w, h2]
    · simp [h.dot_J, h2]
    · simp [he.dotJ]

/-- a full system that begins with a given one -/
lemma exists_full {J : Matrix (Fin N) (Fin N) ℝ} (h : IsCx J) : ∀ (d k : ℕ) (e : Fin k → Fin N → ℝ),
    IsUF J e → N - 2 * k = d → ∃ (k' : ℕ) (hk : k ≤ k') (e' : Fin k' → Fin N → ℝ), IsUF J e' ∧
      2 * k' = N ∧ ∀ i : Fin k, e' (Fin.castLE hk i) = e i := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k e he hd
    have hle := le_of_orth (mat_orth h he)
    rcases hle.lt_or_eq with hlt | heq
    · obtain ⟨e₁, h1, h2⟩ := extend h he hlt
      obtain ⟨k', hk, e', h3, h4, h5⟩ := ih (N - 2 * (k + 1)) (by omega) (k + 1) e₁ h1 rfl
      refine ⟨k', by omega, e', h3, h4, fun i => ?_⟩
      rw [← h2 i, ← h5 i.castSucc]; rfl
    · exact ⟨k, le_rfl, e, he, heq, fun i => rfl⟩

/-- **the complement of a complex line** as a Hermitian space, for one line -/
theorem exists_base {J : Matrix (Fin N) (Fin N) ℝ} (h : IsCx J)
    {Jb : Matrix (Fin (N - 2)) (Fin (N - 2)) ℝ} (hb : IsCx Jb) {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1) :
    ∃ b : Matrix (Fin N) (Fin (N - 2)) ℝ, bᵀ * b = 1 ∧ bᵀ * J * b = Jb ∧
      (∀ c, u ⬝ᵥ (b *ᵥ c) = 0) ∧ ∀ c, (J *ᵥ u) ⬝ᵥ (b *ᵥ c) = 0 := by
  have h1 : IsUF J (fun _ : Fin 1 => u) :=
    ⟨fun i j => by rw [Subsingleton.elim i j]; simp [hu], fun _ _ => h.dot_self u⟩
  obtain ⟨k₁, hk₁, e, he, hN, he0⟩ := exists_full h _ 1 _ h1 rfl
  obtain ⟨k, rfl⟩ : ∃ k, k₁ = k + 1 := ⟨k₁ - 1, by omega⟩
  obtain ⟨k₂, -, f, hf, hN', -⟩ := exists_full hb _ 0 Fin.elim0
    ⟨fun i => i.elim0, fun i => i.elim0⟩ rfl
  obtain rfl : k₂ = k := by omega
  have he00 : e 0 = u := he0 0
  let e₁ : Fin k₂ → Fin N → ℝ := fun i => e i.succ
  have he₁ : IsUF J e₁ := ⟨fun i j => by simp [e₁, he.dot], fun i j => he.dotJ _ _⟩
  have hF := mat_orth hb hf
  have hF' : mat Jb f * (mat Jb f)ᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ _
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)).1 hF
  have hperp : ∀ w : Fin N → ℝ, (∀ i, e₁ i ⬝ᵥ w = 0) → (∀ i, (J *ᵥ e₁ i) ⬝ᵥ w = 0) →
      ∀ c, w ⬝ᵥ ((mat J e₁ * (mat Jb f)ᵀ) *ᵥ c) = 0 := by
    intro w h2 h3 c
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have : (mat J e₁)ᵀ *ᵥ w = 0 := by
      ext (i | i)
      · exact h2 i
      · exact h3 i
    rw [this, zero_dotProduct]
  refine ⟨mat J e₁ * (mat Jb f)ᵀ, ?_, ?_, hperp u (fun i => ?_) (fun i => ?_),
    hperp _ (fun i => ?_) (fun i => ?_)⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (mat J e₁), mat_orth h he₁, Matrix.one_mul, hF']
  · have e1 : ((mat J e₁ * (mat Jb f)ᵀ)ᵀ * J * (mat J e₁ * (mat Jb f)ᵀ)) =
        mat Jb f * ((mat J e₁)ᵀ * J * mat J e₁) * (mat Jb f)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [e1, mat_J h he₁, ← mat_J hb hf]
    calc _ = (mat Jb f * (mat Jb f)ᵀ) * Jb * (mat Jb f * (mat Jb f)ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = Jb := by rw [hF', Matrix.one_mul, Matrix.mul_one]
  · rw [← he00]; simp [e₁, he.dot, Fin.succ_ne_zero]
  · rw [← he00, dotProduct_comm]; exact he.dotJ _ _
  · rw [← he00]; exact he.dotJ _ _
  · rw [← he00, h.dot_JJ]; simp [e₁, he.dot, Fin.succ_ne_zero]

/-! ### A measurable unitary that turns one line into another -/

/-- the projection matrix (times `|w|²`) on the complex line of `w` -/
def Pm (J : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.vecMulVec w w + Matrix.vecMulVec (J *ᵥ w) (J *ᵥ w)

lemma Pm_mulVec (J : Matrix (Fin N) (Fin N) ℝ) (w v : Fin N → ℝ) :
    Pm J w *ᵥ v = (w ⬝ᵥ v) • w + ((J *ᵥ w) ⬝ᵥ v) • (J *ᵥ w) := by
  rw [Pm, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec]
  ext i
  simp [mul_comm]

lemma Pm_tr (J : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) : (Pm J w)ᵀ = Pm J w := by
  ext i j
  simp [Pm, Matrix.vecMulVec_apply, mul_comm]

/-- the reflection in the complement of the complex line of `w` -/
noncomputable def Rm (J : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - (2 / (w ⬝ᵥ w)) • Pm J w

lemma Rm_mulVec (J : Matrix (Fin N) (Fin N) ℝ) (w v : Fin N → ℝ) : Rm J w *ᵥ v =
    v - (2 / (w ⬝ᵥ w)) • ((w ⬝ᵥ v) • w + ((J *ᵥ w) ⬝ᵥ v) • (J *ᵥ w)) := by
  rw [Rm, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pm_mulVec]

lemma Rm_tr (J : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) : (Rm J w)ᵀ = Rm J w := by
  rw [Rm, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Pm_tr]

section

variable {J : Matrix (Fin N) (Fin N) ℝ} (h : IsCx J)
include h

lemma Rm_sq {w : Fin N → ℝ} (hw : w ⬝ᵥ w ≠ 0) : Rm J w * Rm J w = 1 := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  generalize (Pi.single i (1 : ℝ) : Fin N → ℝ) = v
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, Rm_mulVec, Rm_mulVec]
  simp only [dotProduct_sub, dotProduct_smul, dotProduct_add, h.dot_JJ, h.dot_self,
    dotProduct_comm (J *ᵥ w) w, smul_eq_mul]
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  ring

lemma Rm_comm (w : Fin N → ℝ) : J * Rm J w = Rm J w * J := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  generalize (Pi.single i (1 : ℝ) : Fin N → ℝ) = v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Rm_mulVec, Rm_mulVec, h.dot_JJ, h.dot_J w v]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_add, h.JJ]
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.neg_apply]
  ring

end

/-- `u` turned in its complex line so that its product with `u₀` is real and not negative -/
noncomputable def turn (J : Matrix (Fin N) (Fin N) ℝ) (u₀ u : Fin N → ℝ) : Fin N → ℝ :=
  if √((u ⬝ᵥ u₀) ^ 2 + ((J *ᵥ u) ⬝ᵥ u₀) ^ 2) = 0 then u else
    (√((u ⬝ᵥ u₀) ^ 2 + ((J *ᵥ u) ⬝ᵥ u₀) ^ 2))⁻¹ • ((u ⬝ᵥ u₀) • u + ((J *ᵥ u) ⬝ᵥ u₀) • (J *ᵥ u))

lemma turn_spec {J : Matrix (Fin N) (Fin N) ℝ} (h : IsCx J) (u₀ : Fin N → ℝ) {u : Fin N → ℝ}
    (hu : u ⬝ᵥ u = 1) : ∃ c s : ℝ, u = c • turn J u₀ u - s • (J *ᵥ turn J u₀ u) ∧
      turn J u₀ u ⬝ᵥ turn J u₀ u = 1 ∧ 0 ≤ turn J u₀ u ⬝ᵥ u₀ ∧ (J *ᵥ turn J u₀ u) ⬝ᵥ u₀ = 0 := by
  have hq : 0 ≤ (u ⬝ᵥ u₀) ^ 2 + ((J *ᵥ u) ⬝ᵥ u₀) ^ 2 := by positivity
  unfold turn
  split_ifs with h0
  · rw [Real.sqrt_eq_zero hq] at h0
    have h1 : u ⬝ᵥ u₀ = 0 := by nlinarith [sq_nonneg (u ⬝ᵥ u₀), sq_nonneg ((J *ᵥ u) ⬝ᵥ u₀)]
    have h2 : (J *ᵥ u) ⬝ᵥ u₀ = 0 := by
      nlinarith [sq_nonneg (u ⬝ᵥ u₀), sq_nonneg ((J *ᵥ u) ⬝ᵥ u₀)]
    exact ⟨1, 0, by simp, hu, h1.ge, h2⟩
  · set ρ := √((u ⬝ᵥ u₀) ^ 2 + ((J *ᵥ u) ⬝ᵥ u₀) ^ 2) with hρ
    have hρ2 : ρ ^ 2 = (u ⬝ᵥ u₀) ^ 2 + ((J *ᵥ u) ⬝ᵥ u₀) ^ 2 := Real.sq_sqrt hq
    have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
    set a := u ⬝ᵥ u₀
    set b := (J *ᵥ u) ⬝ᵥ u₀
    have hJ : J *ᵥ (ρ⁻¹ • (a • u + b • (J *ᵥ u))) = ρ⁻¹ • (a • (J *ᵥ u) - b • u) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h.JJ,
        smul_neg, sub_eq_add_neg]
    refine ⟨ρ⁻¹ * a, ρ⁻¹ * b, ?_, ?_, ?_, ?_⟩
    · rw [hJ]
      ext j
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      field_simp
      linear_combination (u j) * hρ2
    · simp only [smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, smul_eq_mul,
        h.dot_JJ, h.dot_self, dotProduct_comm (J *ᵥ u) u, hu]
      field_simp
      linear_combination -hρ2
    · rw [smul_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct]
      simp only [smul_eq_mul]
      change 0 ≤ ρ⁻¹ * (a * a + b * b)
      have := mul_self_nonneg a
      have := mul_self_nonneg b
      positivity
    · rw [hJ, smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct]
      simp only [smul_eq_mul]
      change ρ⁻¹ * (a * b - b * a) = 0
      ring

/-- the unitary that turns `u₀` to the complex line of `u` -/
noncomputable def rot (J : Matrix (Fin N) (Fin N) ℝ) (u₀ u : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ := Rm J (u₀ + turn J u₀ u)

lemma rot_spec {J : Matrix (Fin N) (Fin N) ℝ} (h : IsCx J) {u₀ : Fin N → ℝ} (h₀ : u₀ ⬝ᵥ u₀ = 1)
    {u : Fin N → ℝ} (hu : u ⬝ᵥ u = 1) : (rot J u₀ u)ᵀ * rot J u₀ u = 1 ∧
      (rot J u₀ u)ᵀ * J * rot J u₀ u = J ∧ ∀ v, u₀ ⬝ᵥ v = 0 → (J *ᵥ u₀) ⬝ᵥ v = 0 →
        u ⬝ᵥ (rot J u₀ u *ᵥ v) = 0 ∧ (J *ᵥ u) ⬝ᵥ (rot J u₀ u *ᵥ v) = 0 := by
  obtain ⟨c, s, h1, h2, h3, h4⟩ := turn_spec h u₀ hu
  unfold rot
  set t := turn J u₀ u
  set w := u₀ + t with hw
  have h3' : u₀ ⬝ᵥ t = t ⬝ᵥ u₀ := dotProduct_comm _ _
  have hww : w ⬝ᵥ w = 2 + 2 * (t ⬝ᵥ u₀) := by
    simp only [hw, add_dotProduct, dotProduct_add, h₀, h2, h3']; ring
  have hw0 : w ⬝ᵥ w ≠ 0 := by rw [hww]; positivity
  have hsq := Rm_sq h hw0
  have hcomm := Rm_comm h w
  have htr := Rm_tr J w
  have h5 : Rm J w *ᵥ t = -u₀ := by
    have e1 : w ⬝ᵥ t = 1 + t ⬝ᵥ u₀ := by rw [hw, add_dotProduct, h2, h3']; ring
    have e2 : (J *ᵥ w) ⬝ᵥ t = 0 := by
      rw [hw, Matrix.mulVec_add, add_dotProduct, dotProduct_comm (J *ᵥ t), h.dot_self,
        dotProduct_comm, h.dot_J, h4]
      simp
    rw [Rm_mulVec, e1, e2, hww, zero_smul, add_zero, smul_smul]
    have : 2 / (2 + 2 * (t ⬝ᵥ u₀)) * (1 + t ⬝ᵥ u₀) = 1 := by
      have : (2 : ℝ) + 2 * (t ⬝ᵥ u₀) ≠ 0 := by positivity
      field_simp
    rw [this, one_smul, hw]
    abel
  have h6 : Rm J w *ᵥ (J *ᵥ t) = -(J *ᵥ u₀) := by
    rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, h5, Matrix.mulVec_neg]
  have hmove : ∀ a v, a ⬝ᵥ (Rm J w *ᵥ v) = (Rm J w *ᵥ a) ⬝ᵥ v := fun a v => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, htr]
  refine ⟨by rw [htr, hsq], by rw [htr, ← hcomm, Matrix.mul_assoc, hsq, Matrix.mul_one],
    fun v hv hv' => ?_⟩
  have e1 : t ⬝ᵥ (Rm J w *ᵥ v) = 0 := by rw [hmove, h5, neg_dotProduct, hv, neg_zero]
  have e2 : (J *ᵥ t) ⬝ᵥ (Rm J w *ᵥ v) = 0 := by rw [hmove, h6, neg_dotProduct, hv', neg_zero]
  constructor
  · rw [h1, sub_dotProduct, smul_dotProduct, smul_dotProduct, e1, e2]; simp
  · rw [h1, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, h.JJ, sub_dotProduct,
      smul_dotProduct, smul_dotProduct, neg_dotProduct, e1, e2]; simp

lemma measurable_dot {T : Type*} [MeasurableSpace T] {f g : T → Fin N → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun t => f t ⬝ᵥ g t := by
  unfold dotProduct
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hg)

lemma measurable_matrix {T m n : Type*} [MeasurableSpace T] {f : T → Matrix m n ℝ}
    (h : ∀ i j, Measurable fun t => f t i j) : Measurable f :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => h i j

lemma Measurable.entry {T m n : Type*} [MeasurableSpace T] {f : T → Matrix m n ℝ}
    (h : Measurable f) (i : m) (j : n) : Measurable fun t => f t i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp h)

lemma measurable_mulVec {T : Type*} {n k : ℕ} [MeasurableSpace T]
    {f : T → Matrix (Fin n) (Fin k) ℝ} {g : T → Fin k → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun t => f t *ᵥ g t :=
  measurable_pi_iff.2 fun i => measurable_dot (f := fun t => f t i)
    ((measurable_pi_apply i).comp hf) hg

lemma measurable_mul {T : Type*} {n k l : ℕ} [MeasurableSpace T]
    {f : T → Matrix (Fin n) (Fin k) ℝ} {g : T → Matrix (Fin k) (Fin l) ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun t => f t * g t :=
  measurable_matrix fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun a _ => (Measurable.entry hf i a).mul (Measurable.entry hg a j)

lemma measurable_rot (J : Matrix (Fin N) (Fin N) ℝ) (u₀ : Fin N → ℝ) : Measurable (rot J u₀) := by
  have hJ : Measurable fun u : Fin N → ℝ => J *ᵥ u :=
    measurable_mulVec measurable_const measurable_id
  have ha : Measurable fun u : Fin N → ℝ => u ⬝ᵥ u₀ := measurable_dot measurable_id measurable_const
  have hb : Measurable fun u : Fin N → ℝ => (J *ᵥ u) ⬝ᵥ u₀ := measurable_dot hJ measurable_const
  have hρ : Measurable fun u : Fin N → ℝ => √((u ⬝ᵥ u₀) ^ 2 + ((J *ᵥ u) ⬝ᵥ u₀) ^ 2) :=
    Real.continuous_sqrt.measurable.comp ((ha.pow_const 2).add (hb.pow_const 2))
  have ht : Measurable (turn J u₀) :=
    Measurable.ite (hρ (measurableSet_singleton 0)) measurable_id
      (hρ.inv.smul ((ha.smul measurable_id).add (hb.smul hJ)))
  have hw : Measurable fun u => u₀ + turn J u₀ u := ht.const_add u₀
  have hJw : Measurable fun u => J *ᵥ (u₀ + turn J u₀ u) := measurable_mulVec measurable_const hw
  refine measurable_matrix fun i j => ?_
  simp only [rot, Rm, Pm, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  exact measurable_const.sub (((measurable_const.div (measurable_dot hw hw))).mul
    ((((measurable_pi_apply i).comp hw).mul ((measurable_pi_apply j).comp hw)).add
      (((measurable_pi_apply i).comp hJw).mul ((measurable_pi_apply j).comp hJw))))

/-- **The frame of the balanced space from a symplectic orthonormal frame of the whole space** and
the star of the tautological plane -/
theorem exists_bframe {T : Type*} [MeasurableSpace T] {J : Matrix (Fin N) (Fin N) ℝ} (h : IsCx J)
    {Jb : Matrix (Fin (N - 2)) (Fin (N - 2)) ℝ} (hb : IsCx Jb)
    {M G : T → Matrix (Fin N) (Fin N) ℝ} {x y : T → Fin N → ℝ} (hM : Measurable M)
    (hx : Measurable x) (orth : ∀ t, (M t)ᵀ * G t * M t = 1) (symp : ∀ t, (M t)ᵀ * J * M t = J)
    (hx1 : ∀ t, x t ⬝ᵥ (G t *ᵥ x t) = 1) (star : ∀ t, G t *ᵥ x t = J *ᵥ y t) :
    ∃ b : T → Matrix (Fin N) (Fin (N - 2)) ℝ, Measurable b ∧ (∀ t, (b t)ᵀ * G t * b t = 1) ∧
      (∀ t, (b t)ᵀ * J * b t = Jb) ∧ ∀ t c, x t ⬝ᵥ (J *ᵥ (b t *ᵥ c)) = 0 ∧
        y t ⬝ᵥ (J *ᵥ (b t *ᵥ c)) = 0 := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · exact ⟨fun t => hT.elim t, measurable_of_empty _, fun t => hT.elim t, fun t => hT.elim t,
      fun t => hT.elim t⟩
  let u : T → Fin N → ℝ := fun t => (Jᵀ * (M t)ᵀ * J) *ᵥ x t
  have hinv : ∀ t, M t * (Jᵀ * (M t)ᵀ * J) = 1 := fun t => by
    refine mul_eq_one_comm.1 ?_
    calc _ = Jᵀ * ((M t)ᵀ * J * M t) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [symp, h.orth]
  have hMu : ∀ t, M t *ᵥ u t = x t := fun t => by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hpair : ∀ (A : Matrix (Fin N) (Fin N) ℝ) (t) (v w : Fin N → ℝ),
      (M t *ᵥ v) ⬝ᵥ (A *ᵥ (M t *ᵥ w)) = v ⬝ᵥ (((M t)ᵀ * A * M t) *ᵥ w) := fun A t v w => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have huu : ∀ t, u t ⬝ᵥ u t = 1 := fun t => by
    have := hpair (G t) t (u t) (u t)
    rw [hMu, orth, Matrix.one_mulVec, hx1] at this
    exact this.symm
  have hu : Measurable u := by
    refine measurable_mulVec (measurable_mul (measurable_mul measurable_const ?_)
      measurable_const) hx
    exact measurable_matrix fun i j => Measurable.entry hM j i
  obtain ⟨b₀, h1, h2, h3, h4⟩ := exists_base h hb (huu t₀)
  -- `y` in the frame
  have hy : ∀ t, y t = M t *ᵥ (-(J *ᵥ u t)) := fun t => by
    have e1 : (M t)ᵀ *ᵥ (J *ᵥ y t) = u t := by
      rw [← star, ← hMu t, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, orth, Matrix.one_mulVec]
    have e2 : y t = M t *ᵥ ((Jᵀ * (M t)ᵀ * J) *ᵥ y t) := by
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    rw [e2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1, h.anti, Matrix.neg_mulVec]
  refine ⟨fun t => M t * (rot J (u t₀) (u t) * b₀),
    measurable_mul hM (measurable_mul ((measurable_rot J _).comp hu) measurable_const),
    fun t => ?_, fun t => ?_, fun t c => ?_⟩
  · obtain ⟨r1, -, -⟩ := rot_spec h (huu t₀) (huu t)
    calc _ = b₀ᵀ * ((rot J (u t₀) (u t))ᵀ * ((M t)ᵀ * G t * M t) * rot J (u t₀) (u t)) * b₀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [orth, Matrix.mul_one, r1, Matrix.mul_one, h1]
  · obtain ⟨-, r2, -⟩ := rot_spec h (huu t₀) (huu t)
    calc _ = b₀ᵀ * ((rot J (u t₀) (u t))ᵀ * ((M t)ᵀ * J * M t) * rot J (u t₀) (u t)) * b₀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Jb := by rw [symp, r2, h2]
  · obtain ⟨-, -, r3⟩ := rot_spec h (huu t₀) (huu t)
    obtain ⟨r4, r5⟩ := r3 (b₀ *ᵥ c) (h3 c) (h4 c)
    have e : (M t * (rot J (u t₀) (u t) * b₀)) *ᵥ c =
        M t *ᵥ (rot J (u t₀) (u t) *ᵥ (b₀ *ᵥ c)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [e]
    constructor
    · conv_lhs => rw [← hMu t]
      rw [hpair, symp, h.dot_J, r5, neg_zero]
    · rw [hy, hpair, symp, neg_dotProduct, h.dot_JJ, r4, neg_zero]

/-! ### The frame of the whole space -/

section Sqrt

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- the square root of a matrix is a Borel function (continuous on the positive semidefinite
matrices) -/
lemma measurable_sqrtM :
    Measurable (CFC.sqrt : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ) := by
  classical
  have h1 : MeasurableSet {S : Matrix (Fin N) (Fin N) ℝ | 0 ≤ S} :=
    (isClosed_le continuous_const continuous_id).measurableSet
  convert CFC.continuousOn_sqrt.measurable_piecewise (continuousOn_const (c := 0)) h1 using 1
  ext1 S
  by_cases hS : 0 ≤ S
  · simp [hS]
  · simp [hS, CFC.sqrt_of_not_nonneg]

/-- **the frame `G^{-1/2}`**: if `G` is positive definite and compatible with the symplectic matrix
`J` (`G J G = J`: the star `J⁻¹ G` has square `-1`), then `G^{-1/2} = (Jᵀ G J)^{1/2}` is symplectic
and orthonormal for `G` -/
theorem sqrt_frame {J G : Matrix (Fin N) (Fin N) ℝ} (hJ : Jᵀ * J = 1) (hG : G.PosDef)
    (hc : G * J * G = J) :
    (CFC.sqrt (Jᵀ * G * J))ᵀ * G * CFC.sqrt (Jᵀ * G * J) = 1 ∧
      (CFC.sqrt (Jᵀ * G * J))ᵀ * J * CFC.sqrt (Jᵀ * G * J) = J := by
  have hJ' : J * Jᵀ = 1 := mul_eq_one_comm.1 hJ
  set S := CFC.sqrt G with hS
  have hG0 : 0 ≤ G := Matrix.nonneg_iff_posSemidef.2 hG.posSemidef
  have hSS : S * S = G := CFC.sqrt_mul_sqrt_self G hG0
  have hS0 : S.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg G)
  have hT0 : (Jᵀ * S * J).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS0.conjTranspose_mul_mul_same J
  have hT : CFC.sqrt (Jᵀ * G * J) = Jᵀ * S * J := by
    refine CFC.sqrt_unique ?_ (Matrix.nonneg_iff_posSemidef.2 hT0)
    calc _ = Jᵀ * S * (J * Jᵀ) * S * J := by simp only [Matrix.mul_assoc]
      _ = Jᵀ * G * J := by rw [hJ', Matrix.mul_one, Matrix.mul_assoc Jᵀ S S, hSS]
  have hTt : (Jᵀ * S * J)ᵀ = Jᵀ * S * J := by
    have := hT0.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  -- `S` and `T = Jᵀ S J` are inverse to each other
  have hTT : (Jᵀ * S * J) * (Jᵀ * S * J) * G = 1 := by
    calc _ = Jᵀ * S * (J * Jᵀ) * S * J * G := by simp only [Matrix.mul_assoc]
      _ = Jᵀ * (G * J * G) := by
          rw [hJ', Matrix.mul_one, Matrix.mul_assoc Jᵀ S S, hSS]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hc, hJ]
  have hTS : (Jᵀ * S * J) * S = 1 := by
    have h0 : 0 ≤ G⁻¹ := Matrix.nonneg_iff_posSemidef.2 hG.inv.posSemidef
    have h1 : Jᵀ * S * J = CFC.sqrt G⁻¹ := by
      refine (CFC.sqrt_unique ?_ (Matrix.nonneg_iff_posSemidef.2 hT0)).symm
      exact (Matrix.inv_eq_left_inv hTT).symm
    have h2 : IsUnit S.det := by
      have : IsUnit (S * S).det := by rw [hSS]; exact (Matrix.isUnit_iff_isUnit_det _).1 hG.isUnit
      rw [Matrix.det_mul] at this
      exact isUnit_of_mul_isUnit_left this
    have h3 : S⁻¹ = CFC.sqrt G⁻¹ := by
      refine (CFC.sqrt_unique ?_ (Matrix.nonneg_iff_posSemidef.2 hS0.inv)).symm
      rw [← Matrix.mul_inv_rev, hSS]
    rw [h1, ← h3, Matrix.nonsing_inv_mul _ h2]
  have hST : S * (Jᵀ * S * J) = 1 := mul_eq_one_comm.1 hTS
  rw [hT, hTt]
  constructor
  · rw [← hSS]
    calc _ = ((Jᵀ * S * J) * S) * (S * (Jᵀ * S * J)) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hTS, hST, Matrix.one_mul]
  · calc _ = (Jᵀ * S * J) * (J * Jᵀ) * (S * J) := by simp only [Matrix.mul_assoc]
      _ = ((Jᵀ * S * J) * S) * J := by rw [hJ', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = J := by rw [hTS, Matrix.one_mul]

/-- **A Borel symplectic orthonormal frame** for a Borel family of compatible inner products -/
theorem exists_hframe {T : Type*} [MeasurableSpace T] {J : Matrix (Fin N) (Fin N) ℝ}
    (hJ : Jᵀ * J = 1) {G : T → Matrix (Fin N) (Fin N) ℝ} (hG : Measurable G)
    (hpos : ∀ t, (G t).PosDef) (hc : ∀ t, G t * J * G t = J) :
    ∃ M : T → Matrix (Fin N) (Fin N) ℝ, Measurable M ∧ (∀ t, (M t)ᵀ * G t * M t = 1) ∧
      ∀ t, (M t)ᵀ * J * M t = J :=
  ⟨fun t => CFC.sqrt (Jᵀ * G t * J), measurable_sqrtM.comp (measurable_mul (measurable_mul
    measurable_const hG) measurable_const), fun t => (sqrt_frame hJ (hpos t) (hc t)).1,
    fun t => (sqrt_frame hJ (hpos t) (hc t)).2⟩

end Sqrt

/-! ### The star of the tautological plane -/

/-- **The Hodge star from the norms**, for one inner product `H` with a symplectic orthonormal
frame: if `x`, `y` have norm at most one and `Ω(x, y) = 1`, then `∗ x = y` (equality in the inequality of
Cauchy and Schwarz) -/
lemma star_of_frame {N : ℕ} {J M H : Matrix (Fin N) (Fin N) ℝ} (hJ : Jᵀ * J = 1)
    (horth : Mᵀ * H * M = 1) (hsymp : Mᵀ * J * M = J) {x y : Fin N → ℝ} (hx : x ⬝ᵥ (H *ᵥ x) ≤ 1)
    (hy : y ⬝ᵥ (H *ᵥ y) ≤ 1) (hxy : x ⬝ᵥ (J *ᵥ y) = 1) : H *ᵥ x = J *ᵥ y := by
  have h1 : M * (Mᵀ * H) = 1 := mul_eq_one_comm.1 horth
  have h3 : H * (M * Mᵀ) = 1 := mul_eq_one_comm.1 (by rw [Matrix.mul_assoc]; exact h1)
  set ξ := (Mᵀ * H) *ᵥ x with hξ
  set η := (Mᵀ * H) *ᵥ y with hη
  have hinv : ∀ z : Fin N → ℝ, M *ᵥ ((Mᵀ * H) *ᵥ z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have hdot : ∀ (A : Matrix (Fin N) (Fin N) ℝ) (a b : Fin N → ℝ),
      (M *ᵥ a) ⬝ᵥ (A *ᵥ (M *ᵥ b)) = a ⬝ᵥ ((Mᵀ * A * M) *ᵥ b) := fun A a b => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec a,
      Matrix.vecMul_transpose]
  have ex : ξ ⬝ᵥ ξ ≤ 1 := by
    have h4 := hdot H ξ ξ
    rw [hinv, horth, Matrix.one_mulVec] at h4
    rw [← h4]; exact hx
  have ey : η ⬝ᵥ η ≤ 1 := by
    have h4 := hdot H η η
    rw [hinv, horth, Matrix.one_mulVec] at h4
    rw [← h4]; exact hy
  have exy : ξ ⬝ᵥ (J *ᵥ η) = 1 := by
    have h4 := hdot J ξ η
    rw [hinv, hinv, hsymp] at h4
    rw [← h4]; exact hxy
  have eJ : (J *ᵥ η) ⬝ᵥ (J *ᵥ η) = η ⬝ᵥ η := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hJ,
      Matrix.one_mulVec]
  have h0 : ξ - J *ᵥ η = 0 := by
    refine dotProduct_self_eq_zero.1 (le_antisymm ?_ ?_)
    · rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (J *ᵥ η) ξ, exy, eJ]
      linarith
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h5 : Mᵀ *ᵥ (H *ᵥ x) = Mᵀ *ᵥ (J *ᵥ y) := by
    have h7 : Mᵀ *ᵥ (J *ᵥ (M *ᵥ η)) = J *ᵥ η := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hsymp]
    rw [hη, hinv] at h7
    rw [h7, Matrix.mulVec_mulVec]
    exact sub_eq_zero.1 h0
  have h6 : ∀ z : Fin N → ℝ, H *ᵥ (M *ᵥ (Mᵀ *ᵥ z)) = z := fun z => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, h3, Matrix.one_mulVec]
  rw [← h6 (H *ᵥ x), h5, h6]

end Frame
end Sat13
end RationalBilliards
