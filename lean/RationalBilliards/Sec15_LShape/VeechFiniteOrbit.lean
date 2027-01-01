/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.InvariantPrimitiveVectors

/-!
# Veech's lattice orbit formula for a finite orbit of `SL(2, ℤ)`

`X` is a finite set and `V v x`, for a primitive vector `v ∈ ℤ²` and `x ∈ X`, a relation with enough
symmetries: pairs of `A ∈ SL(2, ℤ)` and a permutation `σ` of `X` with `V (A v) (σ x) ↔ V v x`
(`Sym`); every `A` occurs, and the `σ` that occur act transitively on `X`.  If for every primitive
`v` there are `d` points `x` with `V v x`, then for every `g ∈ SL(2, ℝ)` and every `x`

`#{v primitive : V v x, |g v| ≤ R} / R² → (6/π) d/|X|`      (**`orbit_formula`**).

This is the "lattice orbit formula of Veech" of tex 5782–5785, "split among cusps in proportion to
cusp width": for a cusp, `V v x` says that the direction `v` of `x` belongs to the cusp, and `d` is
its width.
-/

open Set Filter Topology MeasureTheory Function Matrix Dynamics
open scoped ENNReal MatrixGroups Real

namespace RationalBilliards
namespace Sat20

/-! ## Integer matrices -/

/-- (D) the linear action on the integer vectors -/
def ivec (A : SL(2, ℤ)) (v : ℤ × ℤ) : ℤ × ℤ :=
  (A.val 0 0 * v.1 + A.val 0 1 * v.2, A.val 1 0 * v.1 + A.val 1 1 * v.2)

lemma ivec_mul (A B : SL(2, ℤ)) (v : ℤ × ℤ) : ivec (A * B) v = ivec A (ivec B v) := by
  have e : ∀ i j, (A * B).val i j = A.val i 0 * B.val 0 j + A.val i 1 * B.val 1 j := fun i j => by
    change (A.val * B.val) i j = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  unfold ivec
  simp only [e]
  exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)

lemma ivec_one (v : ℤ × ℤ) : ivec 1 v = v := by unfold ivec; simp

lemma ivec_inv (A : SL(2, ℤ)) (v : ℤ × ℤ) : ivec A⁻¹ (ivec A v) = v := by
  rw [← ivec_mul, inv_mul_cancel, ivec_one]

lemma ivec_inv' (A : SL(2, ℤ)) (v : ℤ × ℤ) : ivec A (ivec A⁻¹ v) = v := by
  rw [← ivec_mul, mul_inv_cancel, ivec_one]

/-- the action as a bijection -/
def ivE (A : SL(2, ℤ)) : ℤ × ℤ ≃ ℤ × ℤ := ⟨ivec A, ivec A⁻¹, ivec_inv A, ivec_inv' A⟩

lemma prim_iff {v : ℤ × ℤ} : v ∈ PrimP ↔ IsCoprime v.1 v.2 := Int.isCoprime_iff_gcd_eq_one.symm

lemma prim_ivec_of (A : SL(2, ℤ)) {v : ℤ × ℤ} (h : v ∈ PrimP) : ivec A v ∈ PrimP := by
  rw [prim_iff] at h ⊢
  obtain ⟨x, y, h⟩ := h
  have hd : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 := by
    rw [← det_fin_two]; exact A.2
  refine ⟨x * A.val 1 1 - y * A.val 1 0, y * A.val 0 0 - x * A.val 0 1, ?_⟩
  unfold ivec
  linear_combination h + (x * v.1 + y * v.2) * hd

lemma prim_ivec (A : SL(2, ℤ)) {v : ℤ × ℤ} : ivec A v ∈ PrimP ↔ v ∈ PrimP :=
  ⟨fun h => by have := prim_ivec_of A⁻¹ h; rwa [ivec_inv] at this, prim_ivec_of A⟩

/-- the real matrix of an integer matrix -/
def toR : SL(2, ℤ) →* SL(2, ℝ) := SpecialLinearGroup.map (Int.castRingHom ℝ)

lemma ap_toR (A : SL(2, ℤ)) (v : ℤ × ℤ) : ap (toR A) (iv v) = iv (ivec A v) := by
  have e : ∀ i j, (toR A).val i j = (A.val i j : ℝ) := fun i j => rfl
  unfold ap iv ivec
  simp only [e]
  push_cast; rfl

/-- every primitive vector is the image of `(1, 0)` -/
lemma exists_ivec {v : ℤ × ℤ} (h : v ∈ PrimP) : ∃ A : SL(2, ℤ), ivec A (1, 0) = v := by
  rw [prim_iff] at h
  obtain ⟨x, y, h⟩ := h
  refine ⟨⟨!![v.1, -y; v.2, x], ?_⟩, ?_⟩
  · rw [det_fin_two_of]; linear_combination h
  · unfold ivec; simp

/-! ## The formula -/

section Orbit

variable {X : Type*} (V : ℤ × ℤ → X → Prop)

/-- (D) a symmetry of the relation -/
def Sym (A : SL(2, ℤ)) (σ : Equiv.Perm X) : Prop :=
  ∀ v ∈ PrimP, ∀ x, V (ivec A v) (σ x) ↔ V v x

/-- (D) the vectors of `x` -/
def vecs (x : X) : Set (ℤ × ℤ) := {v | v ∈ PrimP ∧ V v x}

lemma vecs_sub (x : X) : vecs V x ⊆ PrimP := fun _ h => h.1

/-- (D) the integer matrices that preserve the vectors of `x` -/
def stab (x : X) : Subgroup SL(2, ℤ) where
  carrier := {A | ∀ v ∈ PrimP, V (ivec A v) x ↔ V v x}
  one_mem' v _ := by rw [ivec_one]
  mul_mem' {A B} hA hB v hv := by
    rw [ivec_mul, hA _ (prim_ivec_of B hv), hB v hv]
  inv_mem' {A} hA v hv := by
    rw [← hA _ (prim_ivec_of A⁻¹ hv), ivec_inv']

variable {V}

lemma isInv_vecs (x : X) : IsInv ((stab V x).map toR) (vecs V x) := by
  rintro _ ⟨A, hA, rfl⟩
  refine ⟨ivE A, ap_toR A, fun v => ?_⟩
  change ivec A v ∈ PrimP ∧ V (ivec A v) x ↔ v ∈ PrimP ∧ V v x
  rw [prim_ivec]
  exact and_congr_right fun hv => hA v hv

lemma isInv_prim (x : X) : IsInv ((stab V x).map toR) PrimP := by
  rintro _ ⟨A, hA, rfl⟩
  exact ⟨ivE A, ap_toR A, fun v => prim_ivec A⟩

lemma map_le (x : X) : (stab V x).map toR ≤ specialLinearIntSubgroup 2 := by
  rintro _ ⟨A, hA, rfl⟩
  rw [specialLinearIntSubgroup_def]
  exact ⟨A, rfl⟩

lemma Nr_shift {A : SL(2, ℤ)} {σ : Equiv.Perm X} (h : Sym V A σ) (x : X) (g : SL(2, ℝ)) (R : ℝ) :
    Nr (vecs V (σ x)) g R = Nr (vecs V x) (g * toR A) R := by
  have h1 : cnt (vecs V (σ x)) g R = ivE A '' cnt (vecs V x) (g * toR A) R := by
    ext v
    rw [(ivE A).image_eq_preimage_symm]
    obtain ⟨w, rfl⟩ := (ivE A).surjective v
    rw [mem_preimage, Equiv.symm_apply_apply]
    change ((ivec A w ∈ PrimP ∧ V (ivec A w) (σ x)) ∧ √(nq (ap g (iv (ivec A w)))) ≤ R) ↔
      (w ∈ PrimP ∧ V w x) ∧ √(nq (ap (g * toR A) (iv w))) ≤ R
    rw [ap_mul, ap_toR, prim_ivec]
    exact and_congr_left fun _ => and_congr_right fun hw => h w hw x
  rw [Nr, h1, ncard_image_of_injective _ (ivE A).injective, Nr]

/-- **Veech's lattice orbit formula** -/
theorem orbit_formula [Fintype X] (h1 : ∀ A, ∃ σ, Sym V A σ)
    (h2 : ∀ x y : X, ∃ A σ, Sym V A σ ∧ σ x = y) {d : ℕ}
    (hd : ∀ v ∈ PrimP, {x | V v x}.ncard = d) (x : X) (g : SL(2, ℝ)) :
    Tendsto (fun R => Nr (vecs V x) g R / R ^ 2) atTop
      (𝓝 (6 / π * (d / Fintype.card X))) := by
  classical
  have hlim : ∀ x, ∃ L : ℝ, ∀ g : SL(2, ℝ),
      Tendsto (fun R => Nr (vecs V x) g R / R ^ 2) atTop (𝓝 L) := fun x => by
    choose B τ hB hτ using h2 x
    refine exists_limit (map_le x) (fun y => toR (B y)) ?_ (vecs_sub V x) (isInv_vecs x)
      (isInv_prim x)
    intro γ hγ
    rw [specialLinearIntSubgroup_def] at hγ
    obtain ⟨A, rfl⟩ := hγ
    obtain ⟨σ, hσ⟩ := h1 A
    refine ⟨σ.symm x, ?_⟩
    refine ⟨A * B (σ.symm x), fun v hv => ?_, map_mul _ _ _⟩
    have h3 := hσ _ (prim_ivec_of (B (σ.symm x)) hv) (σ.symm x)
    rw [Equiv.apply_symm_apply] at h3
    have h4 := hB (σ.symm x) v hv x
    rw [hτ] at h4
    rw [ivec_mul, h3, h4]
  choose L hL using hlim
  have hconst : ∀ y, L y = L x := fun y => by
    obtain ⟨A, σ, hA, rfl⟩ := h2 x y
    refine tendsto_nhds_unique (hL (σ x) g) ((hL x (g * toR A)).congr fun R => ?_)
    rw [Nr_shift hA]
  have hsum : ∀ R, ∑ y, Nr (vecs V y) g R = d * Nr PrimP g R := fun R => by
    set F := (finite_cnt_prim g R).toFinset with hF
    have h3 : ∀ y, (cnt (vecs V y) g R).ncard = ∑ v ∈ F, if V v y then 1 else 0 := fun y => by
      rw [← Finset.card_filter, ← ncard_coe_finset]
      congr 1
      ext v
      simp only [Finset.coe_filter, hF, Finite.mem_toFinset, cnt, vecs, mem_ofPred_eq]
      tauto
    have h4 : ∑ y, (cnt (vecs V y) g R).ncard = d * (cnt PrimP g R).ncard := by
      simp_rw [h3]
      rw [Finset.sum_comm, ncard_eq_toFinset_card _ (finite_cnt_prim g R), mul_comm, ← smul_eq_mul]
      refine Finset.sum_eq_card_nsmul fun v hv => ?_
      rw [← Finset.card_filter, ← hd v ((finite_cnt_prim g R).mem_toFinset.1 hv).1,
        ← ncard_coe_finset]
      congr 1; ext y; simp
    unfold Nr
    exact_mod_cast h4
  have h3 : Tendsto (fun R => ∑ y, Nr (vecs V y) g R / R ^ 2) atTop (𝓝 (∑ y, L y)) :=
    tendsto_finsetSum _ fun y _ => hL y g
  have h4 : Tendsto (fun R => ∑ y, Nr (vecs V y) g R / R ^ 2) atTop (𝓝 (d * (6 / π))) := by
    refine ((tendsto_prim g).const_mul (d : ℝ)).congr fun R => ?_
    rw [← Finset.sum_div, hsum, mul_div_assoc]
  have h5 := tendsto_nhds_unique h3 h4
  simp_rw [hconst] at h5
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h5
  have h6 : (Fintype.card X : ℝ) ≠ 0 := by
    have : Nonempty X := ⟨x⟩
    exact_mod_cast Fintype.card_ne_zero
  have h7 : L x = 6 / π * (d / Fintype.card X) := by
    rw [mul_div_assoc', eq_div_iff h6]; linarith
  rw [← h7]; exact hL x g

end Orbit

end Sat20
end RationalBilliards
