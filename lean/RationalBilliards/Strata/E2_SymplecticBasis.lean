/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic

/-!
# Every surface, 2: unimodular alternating forms have a symplectic basis

`M` is a finitely generated torsion-free abelian group with an alternating form `B` such that every
additive map `M → ℤ` is `B w` for some `w`.  Then there are `e₁, …, e_g, f₁, …, f_g` with
`B e_i f_j = δ_ij`, `B e_i e_j = B f_i f_j = 0`, and `x = ∑ (B x f_k) e_k - (B x e_k) f_k` for all
`x` (`exists_symp`).

No `sorry`, no axiom.
-/

namespace RationalBilliards
namespace Sat20

variable {M : Type*} [AddCommGroup M]

/-- (D) a symplectic system -/
structure Symp (B : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) {g : ℕ} (e f : Fin g → M) : Prop where
  ef : ∀ i j, B (e i) (f j) = if i = j then 1 else 0
  ee : ∀ i j, B (e i) (e j) = 0
  ff : ∀ i j, B (f i) (f j) = 0

variable {B : M →ₗ[ℤ] M →ₗ[ℤ] ℤ} (hB : ∀ x, B x x = 0)

include hB in
lemma skew (x y : M) : B x y = -B y x := by
  have h := hB (x + y)
  simp only [map_add, LinearMap.add_apply, hB, zero_add, add_zero] at h
  linarith

/-- (D) the projection to the orthogonal complement -/
def prS (B : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) {g : ℕ} (e f : Fin g → M) : M →ₗ[ℤ] M where
  toFun x := x - ∑ k, (B x (f k) • e k - B x (e k) • f k)
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply, add_smul]
    have : ∑ k, (B x (f k) • e k + B y (f k) • e k - (B x (e k) • f k + B y (e k) • f k)) =
        ∑ k, (B x (f k) • e k - B x (e k) • f k) + ∑ k, (B y (f k) • e k - B y (e k) • f k) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by abel
    rw [this]; abel
  map_smul' c x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_sub,
      Finset.smul_sum]

lemma prS_apply {g : ℕ} (e f : Fin g → M) (x : M) :
    prS B e f x = x - ∑ k, (B x (f k) • e k - B x (e k) • f k) := rfl

variable {g : ℕ} {e f : Fin g → M}

include hB in
lemma Symp.prS_orth (H : Symp B e f) (x : M) (j : Fin g) :
    B (prS B e f x) (e j) = 0 ∧ B (prS B e f x) (f j) = 0 := by
  have h1 : ∀ i j, B (f i) (e j) = if i = j then -1 else 0 := fun i j => by
    rw [skew hB, H.ef]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  constructor <;>
    simp [prS_apply, H.ef, H.ee, H.ff, h1]

include hB in
lemma Symp.prS_sys (H : Symp B e f) (j : Fin g) : prS B e f (e j) = 0 ∧ prS B e f (f j) = 0 := by
  have h1 : ∀ i j, B (f i) (e j) = if i = j then -1 else 0 := fun i j => by
    rw [skew hB, H.ef]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  constructor <;>
    simp [prS_apply, H.ef, H.ee, H.ff, h1]

include hB in
lemma Symp.prS_prS (H : Symp B e f) (x : M) : prS B e f (prS B e f x) = prS B e f x := by
  rw [prS_apply, Finset.sum_eq_zero fun k _ => ?_, sub_zero]
  rw [(H.prS_orth hB x k).1, (H.prS_orth hB x k).2, zero_smul, zero_smul, sub_zero]

/-- **unimodular alternating forms have symplectic bases** -/
theorem exists_symp [Module.Finite ℤ M] [Module.IsTorsionFree ℤ M] (hB : ∀ x, B x x = 0)
    (hp : ∀ l : M →ₗ[ℤ] ℤ, ∃ w, ∀ z, B w z = l z) :
    ∃ (g : ℕ) (e f : Fin g → M), Symp B e f ∧
      ∀ x, x = ∑ k, (B x (f k) • e k - B x (e k) • f k) := by
  classical
  have hN : IsNoetherian ℤ M := inferInstance
  let 𝒮 : Set (Submodule ℤ M) := {E | ∃ (g : ℕ) (e f : Fin g → M), Symp B e f ∧
    E = Submodule.span ℤ (Set.range e ∪ Set.range f)}
  have h0 : 𝒮.Nonempty := ⟨_, 0, Fin.elim0, Fin.elim0,
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, rfl⟩
  obtain ⟨E, ⟨g, e, f, H, rfl⟩, hmax⟩ := WellFounded.has_min
    (wellFounded_gt (α := Submodule ℤ M)) 𝒮 h0
  refine ⟨g, e, f, H, fun x₀ => ?_⟩
  by_contra hcon
  have hx₀ : prS B e f x₀ ≠ 0 := fun h => hcon (sub_eq_zero.1 h)
  let N : Submodule ℤ M := LinearMap.range (prS B e f)
  have hNf : Module.Finite ℤ N := inferInstance
  have hNt : Module.IsTorsionFree ℤ N := inferInstance
  have hNfree : Module.Free ℤ N := inferInstance
  have hNn : Nontrivial N := ⟨⟨⟨_, x₀, rfl⟩, 0, fun h => hx₀ (congrArg Subtype.val h)⟩⟩
  let b := Module.Free.chooseBasis ℤ N
  obtain ⟨i⟩ : Nonempty (Module.Free.ChooseBasisIndex ℤ N) := b.index_nonempty
  let l : M →ₗ[ℤ] ℤ := (b.coord i).comp (LinearMap.rangeRestrict (prS B e f))
  obtain ⟨w, hw⟩ := hp l
  set y : M := ((b i : ↥N) : M) with hy
  have hyN : prS B e f y = y := by
    obtain ⟨z, hz⟩ := (b i).2
    rw [hy, ← hz, H.prS_prS hB]
  have hly : l y = 1 := by
    have h1 : LinearMap.rangeRestrict (prS B e f) y = b i := Subtype.ext hyN
    change b.coord i (LinearMap.rangeRestrict (prS B e f) y) = 1
    rw [h1]; simp
  have hl0 : ∀ z, prS B e f z = 0 → l z = 0 := fun z hz => by
    have h1 : LinearMap.rangeRestrict (prS B e f) z = 0 := Subtype.ext hz
    change b.coord i (LinearMap.rangeRestrict (prS B e f) z) = 0
    rw [h1, map_zero]
  have hwe : ∀ j, B w (e j) = 0 := fun j => by rw [hw, hl0 _ (H.prS_sys hB j).1]
  have hwf : ∀ j, B w (f j) = 0 := fun j => by rw [hw, hl0 _ (H.prS_sys hB j).2]
  have hye : ∀ j, B y (e j) = 0 := fun j => by rw [← hyN]; exact (H.prS_orth hB y j).1
  have hyf : ∀ j, B y (f j) = 0 := fun j => by rw [← hyN]; exact (H.prS_orth hB y j).2
  have hwy : B w y = 1 := by rw [hw, hly]
  have H' : Symp B (Fin.snoc e w : Fin (g + 1) → M) (Fin.snoc f y : Fin (g + 1) → M) := by
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [hwy]
      · simp [hwf, (Fin.castSucc_lt_last j).ne']
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [skew hB, hye, neg_zero, ite_eq_right (Fin.castSucc_lt_last i).ne]
      · simp [H.ef]
    · refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [hB]
      · simp [hwe]
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [skew hB, hwe, neg_zero]
      · simp [H.ee]
    · refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [hB]
      · simp [hyf]
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [skew hB, hyf, neg_zero]
      · simp [H.ff]
  refine hmax _ ⟨g + 1, _, _, H', rfl⟩ (lt_of_le_of_ne (Submodule.span_mono ?_) fun h => ?_)
  · rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact Or.inl ⟨j.castSucc, by simp⟩
    · exact Or.inr ⟨j.castSucc, by simp⟩
  · have h1 : y ∈ Submodule.span ℤ (Set.range e ∪ Set.range f) := by
      rw [h]; exact Submodule.subset_span (Or.inr ⟨Fin.last g, by simp⟩)
    have h2 : Submodule.span ℤ (Set.range e ∪ Set.range f) ≤ LinearMap.ker (prS B e f) := by
      rw [Submodule.span_le]
      rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact (H.prS_sys hB j).1
      · exact (H.prS_sys hB j).2
    have h3 : prS B e f y = 0 := h2 h1
    rw [← hyN, h3, map_zero] at hly
    exact zero_ne_one hly

end Sat20
end RationalBilliards
