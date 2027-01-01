/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.E2_SymplecticBasis
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Every surface, 3: Poincaré duality over `ℤ` for square-tiled surfaces

A square-tiled surface is a finite set `I` of squares with permutations `r` (the right neighbour)
and `u` (the upper neighbour), and `vt i` is the vertex at the lower left corner of the square `i`.
A cocycle is a pair `(b, l)` of functions on the squares, the values on the bottom and on the left
side, with `b i + l (r i) = l i + b (u i)`.

* `cup`: the cup product `∑ b i · l' (r i) - l i · b' (u i)`; `cup_self`, `cup_cob`: it is
  alternating on cocycles and vanishes on coboundaries;
* **`exists_dual`**: every additive function on the cocycles that vanishes on the coboundaries is
  the cup product with a cocycle;
* **`exists_basis`**: so the cocycles have a symplectic system `A₁ … A_g, B₁ … B_g`, which spans
  them modulo coboundaries;
* **`genus_eq`**: `2 g + |V| = |I| + 2` (Euler's formula).

No `sorry`, no axiom.
-/

open Function

namespace RationalBilliards
namespace Sat20

/-- (D) the combinatorics of a square-tiled surface -/
structure SqSys (I V : Type) where
  /-- the right neighbour -/
  r : Equiv.Perm I
  /-- the upper neighbour -/
  u : Equiv.Perm I
  /-- the lower left vertex -/
  vt : I → V
  surj : Surjective vt
  /-- the upper right vertex, seen in two ways -/
  comm : ∀ i, vt (r (u i)) = vt (u (r i))
  /-- the squares at a vertex are reached by turning around it -/
  turn : ∀ T : Set I, (∀ i, r (u i) ∈ T ↔ u (r i) ∈ T) → ∀ i j, vt i = vt j → i ∈ T → j ∈ T
  /-- the surface is connected -/
  conn : ∀ T : Set I, (∀ i, r i ∈ T ↔ i ∈ T) → (∀ i, u i ∈ T ↔ i ∈ T) → ∀ i j, i ∈ T → j ∈ T

namespace SqSys

variable {I V : Type} (S : SqSys I V)

lemma turn_eq {α : Type*} {s : I → α} (h : ∀ i, s (S.r (S.u i)) = s (S.u (S.r i))) {i j : I}
    (hij : S.vt i = S.vt j) : s i = s j :=
  (S.turn {k | s i = s k} (fun k => by simp only [Set.mem_ofPred_eq, h]) i j hij rfl)

lemma conn_eq {α : Type*} {s : I → α} (h : ∀ i, s (S.r i) = s i) (h' : ∀ i, s (S.u i) = s i)
    (i j : I) : s i = s j :=
  S.conn {k | s i = s k} (fun k => by simp only [Set.mem_ofPred_eq, h])
    (fun k => by simp only [Set.mem_ofPred_eq, h']) i j rfl

variable {R : Type*} [CommRing R]

/-- (D) the cocycles -/
def Zc (R : Type*) [CommRing R] : Submodule R ((I → R) × (I → R)) where
  carrier := {φ | ∀ i, φ.1 i + φ.2 (S.r i) = φ.2 i + φ.1 (S.u i)}
  add_mem' {φ ψ} h h' i := by
    have h1 := h i
    have h2 := h' i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    linear_combination h1 + h2
  zero_mem' i := by simp
  smul_mem' c φ h i := by
    have h1 := h i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    linear_combination c * h1

variable {S} in
lemma mem_zc {φ : (I → R) × (I → R)} :
    φ ∈ S.Zc R ↔ ∀ i, φ.1 i + φ.2 (S.r i) = φ.2 i + φ.1 (S.u i) := Iff.rfl

/-- (D) the coboundary of a function on the vertices -/
def cob (h : V → R) : (I → R) × (I → R) :=
  (fun i => h (S.vt (S.r i)) - h (S.vt i), fun i => h (S.vt (S.u i)) - h (S.vt i))

lemma cob_mem (h : V → R) : S.cob h ∈ S.Zc R := fun i => by
  simp only [cob, S.comm]; ring

lemma cob_add (h h' : V → R) : S.cob (h + h') = S.cob h + S.cob h' := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [cob] <;> ring

lemma cob_smul (c : R) (h : V → R) : S.cob (c • h) = c • S.cob h := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [cob] <;> ring

/-- a function whose coboundary vanishes is constant -/
lemma cob_eq_zero {h : V → R} (h0 : S.cob h = 0) (v w : V) : h v = h w := by
  obtain ⟨i, rfl⟩ := S.surj v
  obtain ⟨j, rfl⟩ := S.surj w
  refine S.conn_eq (s := fun i => h (S.vt i)) (fun i => ?_) (fun i => ?_) i j
  · exact sub_eq_zero.1 (congrFun (congrArg Prod.fst h0) i)
  · exact sub_eq_zero.1 (congrFun (congrArg Prod.snd h0) i)

variable [Fintype I]

/-- (D) **the cup product** -/
def cup (φ ψ : (I → R) × (I → R)) : R := ∑ i, (φ.1 i * ψ.2 (S.r i) - φ.2 i * ψ.1 (S.u i))

lemma cup_add_left (φ φ' ψ : (I → R) × (I → R)) :
    S.cup (φ + φ') ψ = S.cup φ ψ + S.cup φ' ψ := by
  simp only [cup, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

lemma cup_add_right (φ ψ ψ' : (I → R) × (I → R)) :
    S.cup φ (ψ + ψ') = S.cup φ ψ + S.cup φ ψ' := by
  simp only [cup, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

lemma cup_smul_left (c : R) (φ ψ : (I → R) × (I → R)) : S.cup (c • φ) ψ = c * S.cup φ ψ := by
  simp only [cup, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring

lemma cup_smul_right (c : R) (φ ψ : (I → R) × (I → R)) : S.cup φ (c • ψ) = c * S.cup φ ψ := by
  simp only [cup, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring

/-- the cup product is alternating on cocycles -/
lemma cup_self {φ : (I → ℤ) × (I → ℤ)} (h : φ ∈ S.Zc ℤ) : S.cup φ φ = 0 := by
  have e1 : ∑ i, φ.1 (S.u i) ^ 2 = ∑ i, φ.1 i ^ 2 := Equiv.sum_comp S.u fun i => φ.1 i ^ 2
  have e2 : ∑ i, φ.2 (S.r i) ^ 2 = ∑ i, φ.2 i ^ 2 := Equiv.sum_comp S.r fun i => φ.2 i ^ 2
  have h1 : 2 * S.cup φ φ =
      ∑ i, (φ.1 (S.u i) ^ 2 - φ.1 i ^ 2) - ∑ i, (φ.2 (S.r i) ^ 2 - φ.2 i ^ 2) := by
    rw [cup, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := h i
    have h3 : φ.1 (S.u i) = φ.1 i + φ.2 (S.r i) - φ.2 i := by linear_combination -h2
    rw [h3]; ring
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, e1, e2] at h1
  simpa using h1

/-- the cup product with a coboundary vanishes -/
lemma cup_cob {φ : (I → R) × (I → R)} (h : φ ∈ S.Zc R) (f : V → R) : S.cup φ (S.cob f) = 0 := by
  have e1 := Equiv.sum_comp S.u fun i => φ.1 i * f (S.vt (S.r i))
  have e2 := Equiv.sum_comp S.r fun i => φ.2 i * f (S.vt (S.u i))
  have h1 : S.cup φ (S.cob f) = ∑ i, ((φ.1 (S.u i) * f (S.vt (S.r (S.u i))) -
      φ.1 i * f (S.vt (S.r i))) - (φ.2 (S.r i) * f (S.vt (S.u (S.r i))) -
        φ.2 i * f (S.vt (S.u i)))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := h i
    simp only [cob, S.comm]
    linear_combination f (S.vt (S.u (S.r i))) * h2
  rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, e1, e2]
  simp

end SqSys

/-- **sums along cycles**: a function on a finite set whose sums over the classes of `p` vanish is a
coboundary for a permutation `σ`, if the classes are the cycles of `σ` -/
theorem exists_shift {I V : Type} [Fintype I] [DecidableEq V] (σ : Equiv.Perm I) (p : I → V)
    (hp : ∀ i, p (σ i) = p i) (hc : ∀ i j, p i = p j → ∃ k : ℕ, (σ^[k]) i = j) (D : I → ℤ)
    (hD : ∀ v, ∑ i with p i = v, D i = 0) : ∃ s : I → ℤ, ∀ i, s (σ i) - s i = D i := by
  classical
  -- a base point in each class
  have hbase : ∃ β : I → I, (∀ i, p (β i) = p i) ∧ ∀ i j, p i = p j → β i = β j := by
    have h1 : ∀ v : Set.range p, ∃ i, p i = v := fun v => v.2
    choose q hq using h1
    exact ⟨fun i => q ⟨p i, i, rfl⟩, fun i => hq _, fun i j h => by
      have : (⟨p i, i, rfl⟩ : Set.range p) = ⟨p j, j, rfl⟩ := Subtype.ext h
      exact congrArg q this⟩
  obtain ⟨β, hβ, hββ⟩ := hbase
  choose k hk using fun i => hc (β i) i (hβ i)
  let S : I → ℕ → ℤ := fun x n => ∑ j ∈ Finset.range n, D (σ^[j] x)
  have hpit : ∀ (x : I) n, p (σ^[n] x) = p x := fun x n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', hp, ih]
  have hper : ∀ x, x ∈ periodicPts σ := fun x => σ.injective.mem_periodicPts x
  -- the sum over a period vanishes
  have hsum : ∀ x, S x (minimalPeriod σ x) = 0 := fun x => by
    rw [← hD (p x)]
    refine Finset.sum_bij (fun j _ => σ^[j] x) (fun j _ => by simp [hpit]) ?_ ?_ fun _ _ => rfl
    · intro a ha b hb h
      exact iterate_injOn_Iio_minimalPeriod (f := σ) (x := x) (by simpa using ha)
        (by simpa using hb) h
    · intro y hy
      obtain ⟨n, hn⟩ := hc x y (Finset.mem_filter.1 hy).2.symm
      exact ⟨n % minimalPeriod σ x, by
        simpa using Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (hper x)),
        iterate_mod_minimalPeriod_eq.trans hn⟩
  have hadd : ∀ x n, S x (n + minimalPeriod σ x) = S x n := fun x n => by
    simp only [S]
    rw [add_comm, Finset.sum_range_add]
    have h1 : ∑ j ∈ Finset.range n, D (σ^[minimalPeriod σ x + j] x) =
        ∑ j ∈ Finset.range n, D (σ^[j] x) := Finset.sum_congr rfl fun j _ => by
      rw [add_comm, iterate_add_minimalPeriod_eq]
    rw [h1]
    have := hsum x
    simp only [S] at this
    rw [this, zero_add]
  have hmul : ∀ x n q, S x (n + q * minimalPeriod σ x) = S x n := fun x n q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← add_assoc, hadd, ih]
  have heq : ∀ x n n', σ^[n] x = σ^[n'] x → S x n = S x n' := fun x n n' h => by
    have h1 : n % minimalPeriod σ x = n' % minimalPeriod σ x :=
      iterate_injOn_Iio_minimalPeriod (f := σ) (x := x)
        (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (hper x)))
        (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (hper x)))
        (iterate_mod_minimalPeriod_eq.trans (h.trans iterate_mod_minimalPeriod_eq.symm))
    rw [← Nat.mod_add_div' n (minimalPeriod σ x), hmul, h1,
      ← hmul x (n' % minimalPeriod σ x) (n' / minimalPeriod σ x), Nat.mod_add_div']
  refine ⟨fun i => S (β i) (k i), fun i => ?_⟩
  have h1 : β (σ i) = β i := hββ _ _ (hp i)
  have h2 : S (β i) (k (σ i)) = S (β i) (k i + 1) := heq _ _ _ (by
    rw [← h1, hk, h1, iterate_succ_apply', hk])
  change S (β (σ i)) (k (σ i)) - S (β i) (k i) = D i
  rw [h1, h2]
  simp only [S]
  rw [Finset.sum_range_succ, hk]; ring

namespace SqSys

set_option linter.unusedSectionVars false

variable {I V : Type} (S : SqSys I V) [Fintype I]

/-- (D) turning around the lower left vertex -/
def σ : Equiv.Perm I := (S.r.symm.trans S.u.symm).trans (S.r.trans S.u)

lemma σ_apply (i : I) : S.σ (S.r (S.u i)) = S.u (S.r i) := by simp [σ]

lemma vt_σ (j : I) : S.vt (S.σ j) = S.vt j := by
  obtain ⟨i, rfl⟩ : ∃ i, S.r (S.u i) = j := ⟨S.u.symm (S.r.symm j), by simp⟩
  rw [σ_apply, S.comm]

lemma σ_cycle {i j : I} (h : S.vt i = S.vt j) : ∃ k : ℕ, S.σ^[k] i = j := by
  refine S.turn {j | ∃ k : ℕ, S.σ^[k] i = j} (fun m => ⟨?_, ?_⟩) i j h ⟨0, rfl⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rw [iterate_succ_apply', hk, σ_apply]⟩
  · rintro ⟨k, hk⟩
    rw [← σ_apply] at hk
    have hp := minimalPeriod_pos_of_mem_periodicPts (S.σ.injective.mem_periodicPts i)
    refine ⟨k + (minimalPeriod S.σ i - 1), S.σ.injective ?_⟩
    rw [← iterate_succ_apply' S.σ, ← hk]
    have h1 : (k + (minimalPeriod S.σ i - 1)).succ = k + minimalPeriod S.σ i := by omega
    rw [h1, iterate_add_minimalPeriod_eq]

/-- (D) the coboundary of a cochain -/
def δ (R : Type*) [CommRing R] : ((I → R) × (I → R)) →ₗ[R] (I → R) where
  toFun φ i := φ.1 i + φ.2 (S.r i) - (φ.2 i + φ.1 (S.u i))
  map_add' φ ψ := funext fun i => by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' c φ := funext fun i => by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

variable {S} in
lemma mem_ker {R : Type*} [CommRing R] {φ : (I → R) × (I → R)} :
    S.δ R φ = 0 ↔ φ ∈ S.Zc R := by
  rw [mem_zc, funext_iff]
  exact forall_congr' fun i => sub_eq_zero

/-- **Poincaré duality over `ℤ`**: additive functions on the cocycles that vanish on coboundaries
are cup products -/
theorem exists_dual (l : S.Zc ℤ →ₗ[ℤ] ℤ) (hl : ∀ h : V → ℤ, l ⟨S.cob h, S.cob_mem h⟩ = 0) :
    ∃ φ ∈ S.Zc ℤ, ∀ (ψ) (hψ : ψ ∈ S.Zc ℤ), S.cup φ ψ = l ⟨ψ, hψ⟩ := by
  classical
  -- extend to all cochains
  obtain ⟨t, ht⟩ := Module.projective_lifting_property (S.δ ℤ).rangeRestrict LinearMap.id
    (S.δ ℤ).surjective_rangeRestrict
  have ht' : ∀ y, S.δ ℤ (t y) = y := fun y =>
    congrArg Subtype.val (congrArg (fun T : _ →ₗ[ℤ] _ => T y) ht)
  let L : ((I → ℤ) × (I → ℤ)) →ₗ[ℤ] ℤ := l.comp
    ((LinearMap.id - t.comp (S.δ ℤ).rangeRestrict).codRestrict (S.Zc ℤ) fun x => by
      rw [← mem_ker, LinearMap.sub_apply, map_sub]
      exact sub_eq_zero.2 (ht' ((S.δ ℤ).rangeRestrict x)).symm)
  have hL : ∀ (ψ) (hψ : ψ ∈ S.Zc ℤ), L ψ = l ⟨ψ, hψ⟩ := fun ψ hψ => by
    refine congrArg l (Subtype.ext ?_)
    have h1 : (S.δ ℤ).rangeRestrict ψ = 0 := Subtype.ext (mem_ker.2 hψ)
    change ψ - t ((S.δ ℤ).rangeRestrict ψ) = ψ
    rw [h1, map_zero, sub_zero]
  let β : I → ℤ := fun i => L (Pi.single i 1, 0)
  let α : I → ℤ := fun i => L (0, Pi.single i 1)
  have hLs : ∀ ψ, L ψ = ∑ i, (β i * ψ.1 i + α i * ψ.2 i) := fun ψ => by
    have e1 := LinearMap.pi_apply_eq_sum_univ (L.comp (LinearMap.inl ℤ (I → ℤ) (I → ℤ))) ψ.1
    have e2 := LinearMap.pi_apply_eq_sum_univ (L.comp (LinearMap.inr ℤ (I → ℤ) (I → ℤ))) ψ.2
    have e3 : L ψ = L.comp (LinearMap.inl ℤ (I → ℤ) (I → ℤ)) ψ.1 +
        L.comp (LinearMap.inr ℤ (I → ℤ) (I → ℤ)) ψ.2 := by
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, ← map_add]
      congr 1
      exact Prod.ext (by simp) (by simp)
    rw [e3, e1, e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have s1 : (fun j => if i = j then (1 : ℤ) else 0) = Pi.single i 1 := by
      funext j; simp [Pi.single_apply, eq_comm]
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, smul_eq_mul, s1]
    change ψ.1 i * β i + ψ.2 i * α i = _
    ring
  -- the correction
  let D₀ : I → ℤ := fun i => α (S.r i) - β (S.u (S.r i)) + β (S.u i) - α (S.r (S.u i))
  let D : I → ℤ := fun j => D₀ (S.u.symm (S.r.symm j))
  have hDru : ∀ i, D (S.r (S.u i)) = D₀ i := fun i => by simp [D]
  have hD : ∀ v, ∑ j with S.vt j = v, D j = 0 := fun v => by
    let h : V → ℤ := fun w => if w = v then 1 else 0
    have h1 := hL _ (S.cob_mem h)
    rw [hl, hLs] at h1
    have h2 : ∑ j with S.vt j = v, D j = ∑ i, D₀ i * h (S.vt (S.r (S.u i))) := by
      rw [Finset.sum_filter, ← Equiv.sum_comp (S.u.trans S.r)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Equiv.trans_apply, hDru, h]
      split_ifs <;> simp
    rw [h2, ← h1]
    have s1 := Equiv.sum_comp S.r fun i => α i * h (S.vt (S.u i))
    have s2 := Equiv.sum_comp (S.r.trans S.u) fun i => β i * h (S.vt i)
    have s3 := Equiv.sum_comp S.u fun i => β i * h (S.vt (S.r i))
    have s4 := Equiv.sum_comp (S.u.trans S.r) fun i => α i * h (S.vt i)
    have e : ∑ i, D₀ i * h (S.vt (S.r (S.u i))) =
        ∑ i, α (S.r i) * h (S.vt (S.u (S.r i))) -
          ∑ i, β ((S.r.trans S.u) i) * h (S.vt ((S.r.trans S.u) i)) +
          ∑ i, β (S.u i) * h (S.vt (S.r (S.u i))) -
          ∑ i, α ((S.u.trans S.r) i) * h (S.vt ((S.u.trans S.r) i)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [D₀, Equiv.trans_apply, S.comm]; ring
    rw [e, s1, s2, s3, s4, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [cob]; ring
  obtain ⟨s, hs⟩ := exists_shift S.σ S.vt S.vt_σ (fun i j h => S.σ_cycle h) D hD
  have hs' : ∀ i, s (S.u (S.r i)) - s (S.r (S.u i)) = D₀ i := fun i => by
    rw [← hDru, ← hs, σ_apply]
  -- the cocycle
  refine ⟨(fun i => α (S.r i) + s i - s (S.r i), fun i => -(β (S.u i) + s (S.u i) - s i)),
    fun i => ?_, fun ψ hψ => ?_⟩
  · have := hs' i
    simp only [D₀] at this
    simp only
    linear_combination -this
  · rw [← hL ψ hψ, hLs, Finset.sum_add_distrib, ← Equiv.sum_comp S.u fun i => β i * ψ.1 i,
      ← Equiv.sum_comp S.r fun i => α i * ψ.2 i, ← Finset.sum_add_distrib]
    have h1 : ∑ i, s i * (ψ.1 i + ψ.2 (S.r i) - (ψ.2 i + ψ.1 (S.u i))) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hψ i, sub_self, mul_zero]
    have s1 := Equiv.sum_comp S.u fun i => s i * ψ.1 i
    have s2 := Equiv.sum_comp S.r fun i => s i * ψ.2 i
    have h2 : S.cup (fun i => α (S.r i) + s i - s (S.r i),
        fun i => -(β (S.u i) + s (S.u i) - s i)) ψ -
        ∑ i, (β (S.u i) * ψ.1 (S.u i) + α (S.r i) * ψ.2 (S.r i)) =
        ∑ i, s i * (ψ.1 i + ψ.2 (S.r i) - (ψ.2 i + ψ.1 (S.u i))) +
          ((∑ i, s (S.u i) * ψ.1 (S.u i)) - ∑ i, s i * ψ.1 i) -
          ((∑ i, s (S.r i) * ψ.2 (S.r i)) - ∑ i, s i * ψ.2 i) := by
      rw [cup, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only; ring
    rw [h1, s1, s2] at h2
    linarith

/-- (D) the coboundaries -/
def Bc : Submodule ℤ (S.Zc ℤ) where
  carrier := {φ | ∃ h : V → ℤ, φ.1 = S.cob h}
  add_mem' := by
    rintro φ ψ ⟨h, hh⟩ ⟨h', hh'⟩
    exact ⟨h + h', by rw [S.cob_add, ← hh, ← hh']; rfl⟩
  zero_mem' := ⟨0, by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [cob]⟩
  smul_mem' := by
    rintro c φ ⟨h, hh⟩
    exact ⟨c • h, by rw [S.cob_smul, ← hh]; rfl⟩

lemma cup_skew (φ ψ : S.Zc ℤ) : S.cup φ.1 ψ.1 = -S.cup ψ.1 φ.1 := by
  have h := S.cup_self (φ + ψ).2
  rw [Submodule.coe_add, cup_add_left, cup_add_right, cup_add_right, S.cup_self φ.2,
    S.cup_self ψ.2] at h
  linarith

/-- (D) the cup product as a bilinear map -/
def cupZ : S.Zc ℤ →ₗ[ℤ] S.Zc ℤ →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun φ ψ => S.cup φ.1 ψ.1) (fun _ _ _ => S.cup_add_left _ _ _)
    (fun _ _ _ => S.cup_smul_left _ _ _) (fun _ _ _ => S.cup_add_right _ _ _)
    (fun _ _ _ => S.cup_smul_right _ _ _)

lemma cupZ_right (φ : S.Zc ℤ) {ψ : S.Zc ℤ} (h : ψ ∈ S.Bc) : S.cupZ φ ψ = 0 := by
  obtain ⟨f, hf⟩ := h
  change S.cup φ.1 ψ.1 = 0
  rw [hf]; exact S.cup_cob φ.2 f

lemma cupZ_left {φ : S.Zc ℤ} (h : φ ∈ S.Bc) (ψ : S.Zc ℤ) : S.cupZ φ ψ = 0 := by
  change S.cup φ.1 ψ.1 = 0
  rw [S.cup_skew]
  exact neg_eq_zero.2 (S.cupZ_right ψ h)

/-- (D) the cup product on the cocycles modulo coboundaries -/
def cupQ : (S.Zc ℤ ⧸ S.Bc) →ₗ[ℤ] (S.Zc ℤ ⧸ S.Bc) →ₗ[ℤ] ℤ :=
  (S.Bc.liftQ (S.Bc.liftQ S.cupZ fun _ h => LinearMap.ext (S.cupZ_left h)).flip fun _ h =>
    LinearMap.ext fun q => by
      obtain ⟨φ, rfl⟩ := S.Bc.mkQ_surjective q
      exact S.cupZ_right φ h).flip

lemma cupQ_mk (φ ψ : S.Zc ℤ) : S.cupQ (S.Bc.mkQ φ) (S.Bc.mkQ ψ) = S.cup φ.1 ψ.1 := rfl

/-- the classes have no torsion -/
lemma torsion_free {n : ℤ} (hn : n ≠ 0) {φ : S.Zc ℤ} (h : n • φ ∈ S.Bc) : φ ∈ S.Bc := by
  obtain ⟨f, hf⟩ := h
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · have : IsEmpty I := S.vt.isEmpty
    exact ⟨0, Prod.ext (funext fun i => isEmptyElim i) (funext fun i => isEmptyElim i)⟩
  -- modulo `n` the function is constant
  have h1 : ∀ i, n * φ.1.1 i = f (S.vt (S.r i)) - f (S.vt i) := fun i =>
    congrFun (congrArg Prod.fst hf) i
  have h2 : ∀ i, n * φ.1.2 i = f (S.vt (S.u i)) - f (S.vt i) := fun i =>
    congrFun (congrArg Prod.snd hf) i
  have h3 : ∀ v, n ∣ f v - f v₀ := fun v => by
    obtain ⟨i, rfl⟩ := S.surj v₀
    obtain ⟨j, rfl⟩ := S.surj v
    refine S.conn {k | n ∣ f (S.vt k) - f (S.vt i)} (fun k => ?_) (fun k => ?_) i j (by simp)
    · have e : f (S.vt (S.r k)) - f (S.vt i) = f (S.vt k) - f (S.vt i) + n * φ.1.1 k := by
        rw [h1]; ring
      simp only [Set.mem_ofPred_eq]
      rw [e]; exact (dvd_add_left (dvd_mul_right _ _))
    · have e : f (S.vt (S.u k)) - f (S.vt i) = f (S.vt k) - f (S.vt i) + n * φ.1.2 k := by
        rw [h2]; ring
      simp only [Set.mem_ofPred_eq]
      rw [e]; exact (dvd_add_left (dvd_mul_right _ _))
  choose q hq using h3
  refine ⟨q, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩ <;> refine mul_left_cancel₀ hn ?_
  · rw [h1]; simp only [cob]
    linear_combination hq (S.vt (S.r i)) - hq (S.vt i)
  · rw [h2]; simp only [cob]
    linear_combination hq (S.vt (S.u i)) - hq (S.vt i)

/-- **a symplectic system of cocycles that spans modulo coboundaries** -/
theorem exists_basis : ∃ (g : ℕ) (A B : Fin g → S.Zc ℤ),
    (∀ i j, S.cup (A i).1 (B j).1 = if i = j then 1 else 0) ∧
    (∀ i j, S.cup (A i).1 (A j).1 = 0) ∧ (∀ i j, S.cup (B i).1 (B j).1 = 0) ∧
    ∀ φ : S.Zc ℤ, ∃ h : V → ℤ, φ.1 =
      ∑ k, (S.cup φ.1 (B k).1 • (A k).1 - S.cup φ.1 (A k).1 • (B k).1) + S.cob h := by
  have hfin : Module.Finite ℤ (S.Zc ℤ ⧸ S.Bc) := inferInstance
  have htf : Module.IsTorsionFree ℤ (S.Zc ℤ ⧸ S.Bc) := by
    refine ⟨fun n hn x y hxy => ?_⟩
    obtain ⟨φ, rfl⟩ := S.Bc.mkQ_surjective x
    obtain ⟨ψ, rfl⟩ := S.Bc.mkQ_surjective y
    have h1 : n • (φ - ψ) ∈ S.Bc := by
      rw [← Submodule.Quotient.mk_eq_zero, smul_sub]
      exact sub_eq_zero.2 hxy
    exact (Submodule.Quotient.eq _).2 (S.torsion_free hn.ne_zero h1)
  obtain ⟨g, e, f, H, hs⟩ := exists_symp (B := S.cupQ) (fun x => by
    obtain ⟨φ, rfl⟩ := S.Bc.mkQ_surjective x
    exact S.cup_self φ.2) fun l => by
      obtain ⟨φ, hφ, h⟩ := S.exists_dual (l.comp S.Bc.mkQ) fun h => by
        have h1 : S.Bc.mkQ ⟨S.cob h, S.cob_mem h⟩ = 0 :=
          (Submodule.Quotient.mk_eq_zero _).2 ⟨h, rfl⟩
        rw [LinearMap.comp_apply, h1, map_zero]
      refine ⟨S.Bc.mkQ ⟨φ, hφ⟩, fun z => ?_⟩
      obtain ⟨ψ, rfl⟩ := S.Bc.mkQ_surjective z
      exact h ψ.1 ψ.2
  choose A hA using fun i => S.Bc.mkQ_surjective (e i)
  choose B hB using fun i => S.Bc.mkQ_surjective (f i)
  refine ⟨g, A, B, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun φ => ?_⟩
  · rw [← cupQ_mk, hA, hB, H.ef]
  · rw [← cupQ_mk, hA, hA, H.ee]
  · rw [← cupQ_mk, hB, hB, H.ff]
  · have h1 := hs (S.Bc.mkQ φ)
    have h2 : S.Bc.mkQ φ = S.Bc.mkQ (∑ k, (S.cup φ.1 (B k).1 • A k - S.cup φ.1 (A k).1 • B k)) := by
      rw [map_sum]
      refine h1.trans (Finset.sum_congr rfl fun k _ => ?_)
      rw [map_sub, map_smul, map_smul, hA, hB, ← cupQ_mk, ← cupQ_mk, hA, hB]
    obtain ⟨h, hh⟩ := (Submodule.Quotient.eq _).1 h2
    refine ⟨h, ?_⟩
    rw [← hh, Submodule.coe_sub, Submodule.coe_sum]
    simp only [Submodule.coe_sub, Submodule.coe_smul]
    abel

/-! ### Euler's formula -/

/-- (D) an integral cochain as a rational one -/
def toQ (φ : (I → ℤ) × (I → ℤ)) : (I → ℚ) × (I → ℚ) := (fun i => φ.1 i, fun i => φ.2 i)

lemma toQ_mem {φ : (I → ℤ) × (I → ℤ)} (h : φ ∈ S.Zc ℤ) : toQ φ ∈ S.Zc ℚ := fun i => by
  have := h i
  simp only [toQ]
  exact_mod_cast this

lemma cup_toQ (φ ψ : (I → ℤ) × (I → ℤ)) : S.cup (toQ φ) (toQ ψ) = ((S.cup φ ψ : ℤ) : ℚ) := by
  simp only [cup, toQ]; push_cast; rfl

lemma exists_den (s : Finset ℚ) : ∃ M : ℕ, 0 < M ∧ ∀ q ∈ s, ∃ n : ℤ, (M : ℚ) * q = n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Nat.one_pos, fun q hq => absurd hq (Finset.notMem_empty q)⟩
  | insert q s hq ih =>
    obtain ⟨M, hM, h⟩ := ih
    refine ⟨M * q.den, Nat.mul_pos hM q.den_pos, fun q' hq' => ?_⟩
    rcases Finset.mem_insert.1 hq' with rfl | h'
    · refine ⟨M * q'.num, ?_⟩
      push_cast
      rw [mul_assoc, Rat.den_mul_eq_num]
    · obtain ⟨n, hn⟩ := h q' h'
      refine ⟨q.den * n, ?_⟩
      push_cast
      rw [← hn]; ring

/-- a multiple of a rational cocycle is integral -/
lemma exists_mul {φ : (I → ℚ) × (I → ℚ)} (h : φ ∈ S.Zc ℚ) :
    ∃ (M : ℕ) (ψ : S.Zc ℤ), 0 < M ∧ toQ ψ.1 = (M : ℚ) • φ := by
  classical
  obtain ⟨M, hM, h1⟩ := exists_den (Finset.univ.image φ.1 ∪ Finset.univ.image φ.2)
  choose b hb using fun i => h1 (φ.1 i) (by simp)
  choose l hl using fun i => h1 (φ.2 i) (by simp)
  refine ⟨M, ⟨(b, l), fun i => ?_⟩, hM, Prod.ext (funext fun i => (hb i).symm)
    (funext fun i => (hl i).symm)⟩
  have h2 := h i
  have h3 : ((b i + l (S.r i) : ℤ) : ℚ) = ((l i + b (S.u i) : ℤ) : ℚ) := by
    push_cast
    rw [← hb, ← hl, ← hl, ← hb]
    linear_combination (M : ℚ) * h2
  exact_mod_cast h3

/-- the coboundary map has corank one -/
lemma finrank_δ [Nonempty I] :
    Module.finrank ℚ (LinearMap.range (S.δ ℚ)) + 1 = Fintype.card I := by
  classical
  let c : Module.Dual ℚ (I → ℚ) :=
    { toFun := fun x => ∑ i, x i
      map_add' := fun x y => Finset.sum_add_distrib
      map_smul' := fun a x => by simp [Finset.mul_sum] }
  have hc : ∀ x, c x = ∑ i, x i := fun x => rfl
  have h1 : (LinearMap.range (S.δ ℚ)).dualAnnihilator = Submodule.span ℚ {c} := by
    ext l
    rw [Submodule.mem_dualAnnihilator, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h2 : ∀ x, l x = ∑ i, x i * l (Pi.single i 1) := fun x => by
        rw [LinearMap.pi_apply_eq_sum_univ l x]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : (fun j => if i = j then (1 : ℚ) else 0) = Pi.single i 1 := by
          funext j; simp [Pi.single_apply, eq_comm]
        rw [this, smul_eq_mul]
      have h3 : ∀ i, l (Pi.single (S.r i) 1) = l (Pi.single i 1) := fun i => by
        have h4 := h _ ⟨(0, Pi.single (S.r i) 1), rfl⟩
        have h5 : S.δ ℚ (0, Pi.single (S.r i) 1) = Pi.single i 1 - Pi.single (S.r i) 1 := by
          funext j
          simp [δ, Pi.single_apply]
        rw [h5, map_sub] at h4
        linarith
      have h3' : ∀ i, l (Pi.single (S.u i) 1) = l (Pi.single i 1) := fun i => by
        have h4 := h _ ⟨(Pi.single (S.u i) 1, 0), rfl⟩
        have h5 : S.δ ℚ (Pi.single (S.u i) 1, 0) = Pi.single (S.u i) 1 - Pi.single i 1 := by
          funext j
          simp [δ, Pi.single_apply]
        rw [h5, map_sub] at h4
        linarith
      obtain ⟨i₀⟩ := ‹Nonempty I›
      refine ⟨l (Pi.single i₀ 1), LinearMap.ext fun x => ?_⟩
      rw [LinearMap.smul_apply, hc, h2 x, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [S.conn_eq (s := fun i => l (Pi.single i 1)) h3 h3' i₀ i, mul_comm]
    · rintro ⟨a, rfl⟩ _ ⟨φ, rfl⟩
      rw [LinearMap.smul_apply, hc]
      have e1 := Equiv.sum_comp S.r φ.2
      have e2 := Equiv.sum_comp S.u φ.1
      have : ∑ i, S.δ ℚ φ i = 0 := by
        change ∑ i, (φ.1 i + φ.2 (S.r i) - (φ.2 i + φ.1 (S.u i))) = 0
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, e1, e2]; ring
      rw [this, smul_zero]
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (S.δ ℚ))
  have hc0 : c ≠ 0 := fun h => by
    have h3 := hc (fun _ => 1)
    rw [h] at h3
    have h4 : (Fintype.card I : ℚ) = 0 := by simpa using h3.symm
    exact Fintype.card_ne_zero (by exact_mod_cast h4)
  rw [h1, finrank_span_singleton hc0, Module.finrank_fintype_fun_eq_card] at h2
  exact h2

/-- **Euler's formula**: `2 g + |V| = |I| + 2` -/
theorem genus_eq [Nonempty I] [Fintype V] {g : ℕ} {A B : Fin g → S.Zc ℤ}
    (hAB : ∀ i j, S.cup (A i).1 (B j).1 = if i = j then 1 else 0)
    (hAA : ∀ i j, S.cup (A i).1 (A j).1 = 0) (hBB : ∀ i j, S.cup (B i).1 (B j).1 = 0)
    (hsp : ∀ φ : S.Zc ℤ, ∃ h : V → ℤ, φ.1 =
      ∑ k, (S.cup φ.1 (B k).1 • (A k).1 - S.cup φ.1 (A k).1 • (B k).1) + S.cob h) :
    2 * g + Fintype.card V = Fintype.card I + 2 := by
  classical
  let Θ : ((Fin g → ℚ) × (Fin g → ℚ)) × (V → ℚ) →ₗ[ℚ] (I → ℚ) × (I → ℚ) :=
    { toFun := fun q => ∑ k, (q.1.1 k • toQ (A k).1 + q.1.2 k • toQ (B k).1) + S.cob q.2
      map_add' := fun q q' => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, S.cob_add, add_smul]
        rw [show ∑ k, (q.1.1 k • toQ (A k).1 + q'.1.1 k • toQ (A k).1 + (q.1.2 k • toQ (B k).1 +
            q'.1.2 k • toQ (B k).1)) = ∑ k, (q.1.1 k • toQ (A k).1 + q.1.2 k • toQ (B k).1) +
              ∑ k, (q'.1.1 k • toQ (A k).1 + q'.1.2 k • toQ (B k).1) by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by abel]
        abel
      map_smul' := fun c q => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, S.cob_smul, smul_eq_mul, mul_smul,
          RingHom.id_apply, smul_add, Finset.smul_sum] }
  have hΘ : ∀ q, Θ q = ∑ k, (q.1.1 k • toQ (A k).1 + q.1.2 k • toQ (B k).1) + S.cob q.2 :=
    fun _ => rfl
  -- the image is the space of cocycles
  have hr : LinearMap.range Θ = LinearMap.ker (S.δ ℚ) := by
    refine le_antisymm ?_ fun φ hφ => ?_
    · rintro _ ⟨q, rfl⟩
      rw [LinearMap.mem_ker, mem_ker, hΘ]
      exact Submodule.add_mem _ (Submodule.sum_mem _ fun k _ => Submodule.add_mem _
        (Submodule.smul_mem _ _ (S.toQ_mem (A k).2)) (Submodule.smul_mem _ _ (S.toQ_mem (B k).2)))
        (S.cob_mem _)
    · obtain ⟨M, ψ, hM, hψ⟩ := S.exists_mul (mem_ker.1 hφ)
      obtain ⟨h, hh⟩ := hsp ψ
      have hM0 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
      have h1 : Θ ((fun k => ((S.cup ψ.1 (B k).1 : ℤ) : ℚ),
          fun k => -((S.cup ψ.1 (A k).1 : ℤ) : ℚ)),
          fun v => (h v : ℚ)) = toQ ψ.1 := by
        rw [hΘ]
        conv_rhs => rw [hh]
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · simp only [toQ, cob, Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply,
            Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Prod.fst_sub, Pi.sub_apply]
          push_cast
          congr 1
          exact Finset.sum_congr rfl fun k _ => by ring
        · simp only [toQ, cob, Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply,
            Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Prod.snd_sub, Pi.sub_apply]
          push_cast
          congr 1
          exact Finset.sum_congr rfl fun k _ => by ring
      refine ⟨(M : ℚ)⁻¹ • ((fun k => ((S.cup ψ.1 (B k).1 : ℤ) : ℚ),
        fun k => -((S.cup ψ.1 (A k).1 : ℤ) : ℚ)),
          fun v => (h v : ℚ)), ?_⟩
      rw [map_smul, h1, hψ, smul_smul, inv_mul_cancel₀ hM0, one_smul]
  -- the kernel is the space of constants
  have hker : LinearMap.ker Θ = Submodule.span ℚ {((0, 0), fun _ => 1)} := by
    ext q
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hq
      rw [hΘ] at hq
      have hsum : ∀ (φ : (I → ℚ) × (I → ℚ)) (F : Fin g → (I → ℚ) × (I → ℚ)),
          S.cup φ (∑ k, F k) = ∑ k, S.cup φ (F k) := fun φ F => by
        let T : ((I → ℚ) × (I → ℚ)) →+ ℚ :=
          ⟨⟨S.cup φ, by simp [cup]⟩, S.cup_add_right φ⟩
        exact map_sum T _ _
      have key : ∀ φ : S.Zc ℤ, ∑ k, (q.1.1 k * ((S.cup φ.1 (A k).1 : ℤ) : ℚ) +
          q.1.2 k * ((S.cup φ.1 (B k).1 : ℤ) : ℚ)) = 0 := fun φ => by
        have h1 := congrArg (S.cup (toQ φ.1)) hq
        rw [cup_add_right, S.cup_cob (S.toQ_mem φ.2), add_zero, hsum] at h1
        simp only [cup_add_right, cup_smul_right, cup_toQ] at h1
        rw [h1]; simp [cup]
      have hy : q.1.2 = 0 := funext fun j => by
        have := key (A j)
        simp only [hAA, hAB] at this
        simpa using this
      have hx : q.1.1 = 0 := funext fun j => by
        have := key (B j)
        simp only [hBB, S.cup_skew (B j) (A _), hAB] at this
        simpa using this
      have hc : S.cob q.2 = 0 := by
        rw [hy, hx] at hq
        simpa using hq
      obtain ⟨i₀⟩ := ‹Nonempty I›
      refine ⟨q.2 (S.vt i₀), ?_⟩
      refine Prod.ext (Prod.ext ?_ ?_) (funext fun v => ?_)
      · simpa using hx.symm
      · simpa using hy.symm
      · simpa using S.cob_eq_zero hc (S.vt i₀) v
    · rintro ⟨c, rfl⟩
      rw [map_smul, hΘ]
      have : S.cob (fun _ : V => (1 : ℚ)) = 0 :=
        Prod.ext (funext fun i => by simp [cob]) (funext fun i => by simp [cob])
      simp [this]
  have h1 := LinearMap.finrank_range_add_finrank_ker Θ
  have h2 := LinearMap.finrank_range_add_finrank_ker (S.δ ℚ)
  have h3 := S.finrank_δ
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hne : (((0, 0), fun _ => 1) : ((Fin g → ℚ) × (Fin g → ℚ)) × (V → ℚ)) ≠ 0 := fun h => by
    have := congrFun (congrArg Prod.snd h) (S.vt i₀)
    exact one_ne_zero this
  rw [hker, finrank_span_singleton hne, hr] at h1
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1 h2
  omega

end SqSys

end Sat20
end RationalBilliards
