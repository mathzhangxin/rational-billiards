/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.GradedProduct

/-!
# The decaying lift of a contracted plane (Proposition 5.3 (iii), deterministic part)

For a block-triangular cocycle `(v, z) ↦ (A v, z + C v)` on `ℝ^d ⊕ ℝ^r` ("the kernel is fixed"),
the kernel coordinate of the vector `(P v, z)` after `L` steps is
`kerCoord As Cs P L v z = z + ∑_{l < L} C_l (A_{l-1} ⋯ A_0) P v`.

If the transport `A_{l-1} ⋯ A_0` contracts the plane `P` at an exponential rate that beats the
growth of the shears `C_l`, the series `∑_l C_l (A_{l-1} ⋯ A_0) P v` converges absolutely, and
`kerLift As Cs P`, the matrix with `(kerLift As Cs P) v = -∑_l C_l (A_{l-1} ⋯ A_0) P v`, is the
unique choice of `z` (as a function of `v`) for which the kernel coordinate tends to zero.

* `hasSum_kerLift`, `norm_kerCoord_kerLift_le`: the general statement, for any summable bound
  `‖C_l (A_{l-1} ⋯ A_0) P v‖ ≤ b l * ‖v‖`: the kernel coordinate of the lift after `L` steps is at
  most the tail `∑_{l ≥ L} b l` times `‖v‖`.

Vectors are functions `Fin m → ℝ` with the sup norm; all hypotheses are stated on `mulVec`, so no
matrix norm is involved.
-/

open Finset

namespace RationalBilliards

variable {d r n : ℕ}

/-- the kernel coordinate after `L` backward steps of the vector `(P v, z)`:
`z + ∑_{l<L} C_l (A_{l-1} ⋯ A_0) P v` -/
def kerCoord (As : ℕ → Matrix (Fin d) (Fin d) ℝ) (Cs : ℕ → Matrix (Fin r) (Fin d) ℝ)
    (P : Matrix (Fin d) (Fin n) ℝ) (L : ℕ) (v : Fin n → ℝ) (z : Fin r → ℝ) : Fin r → ℝ :=
  z + ∑ l ∈ Finset.range L, (Cs l).mulVec ((segProd As 0 l).mulVec (P.mulVec v))

/-- the decaying lift: the matrix `-∑_l C_l (A_{l-1} ⋯ A_0) P`, the series being taken entrywise
(it is the honest sum as soon as the series converges absolutely, see `hasSum_kerLift`) -/
noncomputable def kerLift (As : ℕ → Matrix (Fin d) (Fin d) ℝ) (Cs : ℕ → Matrix (Fin r) (Fin d) ℝ)
    (P : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin r) (Fin n) ℝ :=
  -Matrix.of fun i j => ∑' l : ℕ, (Cs l * segProd As 0 l * P) i j

variable (As : ℕ → Matrix (Fin d) (Fin d) ℝ) (Cs : ℕ → Matrix (Fin r) (Fin d) ℝ)
  (P : Matrix (Fin d) (Fin n) ℝ)

@[simp]
lemma kerCoord_zero (v : Fin n → ℝ) (z : Fin r → ℝ) : kerCoord As Cs P 0 v z = z := by
  simp [kerCoord]

/-- changing the kernel coordinate of the initial vector translates the kernel coordinate at all
times -/
lemma kerCoord_eq_sub_add (L : ℕ) (v : Fin n → ℝ) (z z' : Fin r → ℝ) :
    kerCoord As Cs P L v z = (z - z') + kerCoord As Cs P L v z' := by
  simp only [kerCoord]
  abel

/-! ### Auxiliary facts -/

/-- an entry of a matrix is bounded by its operator bound for the sup norms -/
private lemma abs_entry_le {T : Matrix (Fin r) (Fin n) ℝ} {b : ℝ}
    (h : ∀ v : Fin n → ℝ, ‖T.mulVec v‖ ≤ b * ‖v‖) (i : Fin r) (j : Fin n) : |T i j| ≤ b := by
  have h1 := h (Pi.single j 1)
  have h2 : T.mulVec (Pi.single j 1) i = T i j := by simp
  have h3 : ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ = 1 := by rw [Pi.norm_single, norm_one]
  rw [h3, mul_one] at h1
  calc |T i j| = ‖T.mulVec (Pi.single j 1) i‖ := by rw [h2, Real.norm_eq_abs]
    _ ≤ ‖T.mulVec (Pi.single j 1)‖ := norm_le_pi_norm _ i
    _ ≤ b := h1

/-- a series of matrices with a summable operator bound converges entrywise, and the entrywise
sum acts on vectors as the sum of the actions -/
private lemma hasSum_mulVec_of_bound {T : ℕ → Matrix (Fin r) (Fin n) ℝ} {b : ℕ → ℝ}
    (hb : Summable b) (h : ∀ (l : ℕ) (v : Fin n → ℝ), ‖(T l).mulVec v‖ ≤ b l * ‖v‖)
    (v : Fin n → ℝ) :
    HasSum (fun l => (T l).mulVec v) ((Matrix.of fun i j => ∑' l : ℕ, T l i j).mulVec v) := by
  have hent : ∀ i j, HasSum (fun l => T l i j) (∑' l : ℕ, T l i j) := fun i j =>
    (Summable.of_norm_bounded hb fun l => by
      rw [Real.norm_eq_abs]
      exact abs_entry_le (h l) i j).hasSum
  rw [Pi.hasSum]
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact hasSum_sum fun j _ => (hent i j).mul_right (v j)

/-- if `∑ t = -z` then `z + ∑_{l<L} t l` is minus the tail of the series -/
private lemma norm_add_sum_range_le {E : Type*} [NormedAddCommGroup E] {t : ℕ → E} {z : E}
    (ht : HasSum t (-z)) (L : ℕ) {a : ℝ} {g : ℕ → ℝ} (hg : HasSum g a)
    (hle : ∀ l, ‖t (l + L)‖ ≤ g l) : ‖z + ∑ l ∈ Finset.range L, t l‖ ≤ a := by
  have h1 : ∑ l ∈ Finset.range L, t l + ∑' l, t (l + L) = -z := by
    rw [ht.summable.sum_add_tsum_nat_add, ht.tsum_eq]
  have h2 : z + ∑ l ∈ Finset.range L, t l = -∑' l, t (l + L) := by
    rw [eq_neg_iff_add_eq_zero, add_assoc, h1, add_neg_cancel]
  rw [h2, norm_neg]
  exact tsum_of_norm_bounded hg hle

/-! ### The general statement -/

/-- **The series defining the decaying lift.**  If the terms `C_l (A_{l-1} ⋯ A_0) P v` have a
summable bound `b l * ‖v‖`, their sum is `-(kerLift As Cs P) v`. -/
theorem hasSum_kerLift {b : ℕ → ℝ} (hb : Summable b)
    (h : ∀ (l : ℕ) (v : Fin n → ℝ),
      ‖(Cs l).mulVec ((segProd As 0 l).mulVec (P.mulVec v))‖ ≤ b l * ‖v‖)
    (v : Fin n → ℝ) :
    HasSum (fun l => (Cs l).mulVec ((segProd As 0 l).mulVec (P.mulVec v)))
      (-(kerLift As Cs P).mulVec v) := by
  have hT : ∀ (l : ℕ) (v : Fin n → ℝ), (Cs l * segProd As 0 l * P).mulVec v =
      (Cs l).mulVec ((segProd As 0 l).mulVec (P.mulVec v)) := fun l v => by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have h' : ∀ (l : ℕ) (v : Fin n → ℝ), ‖(Cs l * segProd As 0 l * P).mulVec v‖ ≤ b l * ‖v‖ :=
    fun l v => by
      rw [hT]
      exact h l v
  have hs := hasSum_mulVec_of_bound hb h' v
  simp only [hT] at hs
  rw [kerLift, Matrix.neg_mulVec, neg_neg]
  exact hs

/-- **The kernel coordinate of the lift is the tail of the series.**  With a summable bound
`b l * ‖v‖` for the terms, the kernel coordinate of `(P v, (kerLift As Cs P) v)` after `L` steps
has norm at most `(∑_{l ≥ L} b l) * ‖v‖`. -/
theorem norm_kerCoord_kerLift_le {b : ℕ → ℝ} (hb : Summable b)
    (h : ∀ (l : ℕ) (v : Fin n → ℝ),
      ‖(Cs l).mulVec ((segProd As 0 l).mulVec (P.mulVec v))‖ ≤ b l * ‖v‖)
    (L : ℕ) (v : Fin n → ℝ) :
    ‖kerCoord As Cs P L v ((kerLift As Cs P).mulVec v)‖ ≤ (∑' l : ℕ, b (l + L)) * ‖v‖ := by
  have hg : HasSum (fun l : ℕ => b (l + L) * ‖v‖) ((∑' l : ℕ, b (l + L)) * ‖v‖) :=
    ((summable_nat_add_iff L).2 hb).hasSum.mul_right ‖v‖
  exact norm_add_sum_range_le (hasSum_kerLift As Cs P hb h v) L hg fun l => h (l + L) v

/-- with a summable bound for the terms, the kernel coordinate of the lift tends to zero -/
theorem tendsto_kerCoord_kerLift {b : ℕ → ℝ} (hb : Summable b)
    (h : ∀ (l : ℕ) (v : Fin n → ℝ),
      ‖(Cs l).mulVec ((segProd As 0 l).mulVec (P.mulVec v))‖ ≤ b l * ‖v‖)
    (v : Fin n → ℝ) :
    Filter.Tendsto (fun L : ℕ => kerCoord As Cs P L v ((kerLift As Cs P).mulVec v))
      Filter.atTop (nhds 0) := by
  have hs := (hasSum_kerLift As Cs P hb h v).tendsto_sum_nat.const_add ((kerLift As Cs P).mulVec v)
  rw [add_neg_cancel] at hs
  exact hs

/-- if the kernel coordinate of `(P v, κ v)` tends to zero, the kernel coordinate of `(P v, z)`
converges to `z - κ v`; no hypothesis on the cocycle is needed -/
theorem tendsto_kerCoord_of_tendsto (κ : Matrix (Fin r) (Fin n) ℝ) (v : Fin n → ℝ)
    (hκ : Filter.Tendsto (fun L : ℕ => kerCoord As Cs P L v (κ.mulVec v)) Filter.atTop (nhds 0))
    (z : Fin r → ℝ) :
    Filter.Tendsto (fun L : ℕ => kerCoord As Cs P L v z) Filter.atTop (nhds (z - κ.mulVec v)) := by
  have h := hκ.const_add (z - κ.mulVec v)
  rw [add_zero] at h
  exact h.congr fun L => (kerCoord_eq_sub_add As Cs P L v z (κ.mulVec v)).symm

/-- uniqueness of the decaying lift: if the kernel coordinates of `(P v, κ v)` and of `(P v, z)`
both tend to zero, then `z = κ v` -/
theorem eq_mulVec_of_tendsto_kerCoord (κ : Matrix (Fin r) (Fin n) ℝ) (v : Fin n → ℝ)
    (hκ : Filter.Tendsto (fun L : ℕ => kerCoord As Cs P L v (κ.mulVec v)) Filter.atTop (nhds 0))
    (z : Fin r → ℝ)
    (hz : Filter.Tendsto (fun L : ℕ => kerCoord As Cs P L v z) Filter.atTop (nhds 0)) :
    z = κ.mulVec v :=
  sub_eq_zero.1 (tendsto_nhds_unique (tendsto_kerCoord_of_tendsto As Cs P κ v hκ z) hz)

end RationalBilliards
