/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# `H¹(Z; 𝔽_p) ≅ 𝔽_p^{2h}` for a surface glued from polygons

The proof of Lemma 15.14 uses that the classes form a space of dimension `2h`
("`H^1(Z;𝔽_p) ≅ 𝔽_p^{2h}`", tex 6134).  For a surface glued from polygons the classes are the closed
cochains (values on the sides, opposite on glued sides, with sum zero around each vertex) modulo the
coboundaries of functions on the faces.  This file is the count of dimensions, for the combinatorial
data of the gluing (`Cells`): sides `X`, vertices `V`, faces `I`.

* `Cells.finrank_closed`: `dim Z¹ = dim B¹ + 2h` if `#X/2 - #V - #I = 2h - 2` (Euler);
* `ncard_vanishing`: the linear algebra of tex 6134–6136: for a linear form that is zero on `B`
  and not on `Z`, `dim Z = dim B + 2h`, the proportion of the elements of `Z ∖ B` on which it
  vanishes is `β = (p^{2h-1} - 1)/(p^{2h} - 1)`.
-/

open Module

namespace RationalBilliards

/-- (D) The combinatorial data of a connected closed surface glued from polygons: the oriented sides
`X`, each on the boundary of one face, glued in pairs by `τ`; `rot` is the next side on the boundary
of the same face; `start` is the vertex at which a side starts. -/
structure Cells (X V I : Type*) where
  /-- the side glued to a side -/
  τ : X → X
  ττ : ∀ x, τ (τ x) = x
  τ_ne : ∀ x, τ x ≠ x
  /-- the next side of the same face -/
  rot : Equiv.Perm X
  /-- the first vertex of a side -/
  start : X → V
  start_surj : start.Surjective
  /-- the face of a side -/
  face : X → I
  face_surj : face.Surjective
  face_rot : ∀ x, face (rot x) = face x
  /-- the glued side runs backwards: it starts where the side ends -/
  start_rot : ∀ x, start (rot x) = start (τ x)
  conn : ∀ x y, Relation.ReflTransGen (fun a b => b = rot a ∨ b = τ a) x y

namespace Cells

variable {X V I : Type*} [Fintype X] [Fintype V] [Fintype I] [DecidableEq V]
  (C : Cells X V I) (K : Type*) [Field K]

/-- (D) cochains: opposite values on glued sides -/
def anti : Submodule K (X → K) where
  carrier := {χ | ∀ x, χ (C.τ x) = -χ x}
  add_mem' ha hb x := by simp only [Pi.add_apply, ha x, hb x]; ring
  zero_mem' x := by simp
  smul_mem' c a ha x := by simp only [Pi.smul_apply, ha x, smul_neg]

/-- (D) the sum of the values around a vertex -/
def div : (X → K) →ₗ[K] (V → K) where
  toFun χ v := ∑ x, if C.start x = v then χ x else 0
  map_add' a b := by
    ext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by split <;> simp
  map_smul' c a := by
    ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by split <;> simp

/-- (D) **closed cochains**: the sum around each vertex is zero (the cover is unbranched there) -/
def closed : Submodule K (X → K) := C.anti K ⊓ LinearMap.ker (C.div K)

/-- (D) the coboundary of a function on the faces -/
def cob : (I → K) →ₗ[K] (X → K) where
  toFun c x := c (C.face (C.τ x)) - c (C.face x)
  map_add' a b := by ext x; simp only [Pi.add_apply]; ring
  map_smul' c a := by ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- (D) coboundaries -/
def exact : Submodule K (X → K) := LinearMap.range (C.cob K)

omit [Fintype V] [Fintype I] in
/-- coboundaries are closed: the sides around a vertex are permuted by `rot ∘ τ` -/
theorem exact_le_closed : C.exact K ≤ C.closed K := by
  rintro _ ⟨c, rfl⟩
  refine ⟨fun x => ?_, ?_⟩
  · show c (C.face (C.τ (C.τ x))) - c (C.face (C.τ x)) = -(c (C.face (C.τ x)) - c (C.face x))
    rw [C.ττ]; ring
  · show C.div K _ = 0
    ext v
    show (∑ x, if C.start x = v then c (C.face (C.τ x)) - c (C.face x) else 0) = 0
    let ρ : Equiv.Perm X := (Function.Involutive.toPerm C.τ C.ττ).trans C.rot
    have h1 : ∀ x, C.start (ρ x) = C.start x := fun x => by
      show C.start (C.rot (C.τ x)) = _
      rw [C.start_rot, C.ττ]
    have h2 : ∀ x, C.face (ρ x) = C.face (C.τ x) := fun x => C.face_rot _
    have h3 := Equiv.sum_comp ρ fun x => if C.start x = v then c (C.face x) else 0
    simp only [h1, h2] at h3
    have h4 : ∀ x, (if C.start x = v then c (C.face (C.τ x)) - c (C.face x) else 0) =
        (if C.start x = v then c (C.face (C.τ x)) else 0) -
          if C.start x = v then c (C.face x) else 0 := fun x => by split <;> simp
    simp only [h4, Finset.sum_sub_distrib, h3, sub_self]

omit [Fintype X] [Fintype V] [DecidableEq V] in
/-- `dim B¹ = #I - 1` -/
theorem finrank_exact [Nonempty X] : finrank K (C.exact K) + 1 = Fintype.card I := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (C.cob K)
  rw [finrank_fintype_fun_eq_card] at h1
  have h2 : finrank K (LinearMap.ker (C.cob K)) = 1 := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine finrank_eq_one_iff'.2 ⟨⟨fun _ => 1, ?_⟩, ?_, ?_⟩
    · rw [LinearMap.mem_ker]; ext x; show (1 : K) - 1 = 0; ring
    · intro h
      exact one_ne_zero (congrFun (congrArg Subtype.val h) (C.face x₀) : (1 : K) = 0)
    · rintro ⟨c, hc⟩
      refine ⟨c (C.face x₀), Subtype.ext (funext fun i => ?_)⟩
      obtain ⟨y, rfl⟩ := C.face_surj i
      show c (C.face x₀) * 1 = c (C.face y)
      rw [mul_one]
      induction C.conn x₀ y with
      | refl => rfl
      | tail _ h ih =>
        rw [ih]
        rcases h with rfl | rfl
        · rw [C.face_rot]
        · exact (sub_eq_zero.1 (congrFun (LinearMap.mem_ker.1 hc) _)).symm
  unfold exact
  omega

omit [Fintype V] [Fintype I] [DecidableEq V] in
/-- `dim C¹ = #X/2` -/
theorem finrank_anti : 2 * finrank K (C.anti K) = Fintype.card X := by
  classical
  let e := Fintype.equivFin X
  let P := {x : X // e x < e (C.τ x)}
  have hne : ∀ x, e x ≠ e (C.τ x) := fun x h => C.τ_ne x (e.injective h).symm
  have hP : ∀ x, ¬ e x < e (C.τ x) → e (C.τ x) < e (C.τ (C.τ x)) := fun x h => by
    rw [C.ττ]; exact lt_of_le_of_ne (not_lt.1 h) (hne x).symm
  let L : C.anti K ≃ₗ[K] (P → K) :=
    { toFun := fun χ x => χ.1 x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun x => if h : e x < e (C.τ x) then f ⟨x, h⟩ else
          -f ⟨C.τ x, hP x h⟩, fun x => by
        by_cases h : e x < e (C.τ x)
        · have h' : ¬ e (C.τ x) < e (C.τ (C.τ x)) := by rw [C.ττ]; exact not_lt.2 h.le
          beta_reduce
          rw [dite_eq_right_of_eq_false (eq_false h'), dite_eq_left_of_eq_true (eq_true h)]
          exact congrArg (fun y => -f y) (Subtype.ext (C.ττ x))
        · simp only [h, hP x h, ↓reduceDIte, neg_neg]⟩
      left_inv := fun χ => by
        ext x
        by_cases h : e x < e (C.τ x)
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte, χ.2 x, neg_neg]
      right_inv := fun f => by
        ext x
        exact dite_eq_left_of_eq_true (eq_true x.2) }
  rw [L.finrank_eq, finrank_fintype_fun_eq_card]
  let Q := {x : X // ¬ e x < e (C.τ x)}
  have h1 : Fintype.card P = Fintype.card Q := Fintype.card_congr
    { toFun := fun x => ⟨C.τ x.1, by rw [C.ττ]; exact not_lt.2 x.2.le⟩
      invFun := fun x => ⟨C.τ x.1, hP x.1 x.2⟩
      left_inv := fun x => Subtype.ext (C.ττ _)
      right_inv := fun x => Subtype.ext (C.ττ _) }
  have h2 := Fintype.card_subtype_compl fun x : X => e x < e (C.τ x)
  have h3 := Fintype.card_subtype_le fun x : X => e x < e (C.τ x)
  change Fintype.card Q = Fintype.card X - Fintype.card P at h2
  change Fintype.card P ≤ _ at h3
  omega

omit [Fintype X] [Fintype V] [Fintype I] [DecidableEq V] in
/-- the cochain of one edge -/
lemma pair_mem [DecidableEq X] (x : X) :
    (Pi.single x 1 - Pi.single (C.τ x) 1 : X → K) ∈ C.anti K := fun y => by
  have hx := C.τ_ne x
  by_cases h2 : y = x
  · subst h2; simp [hx.symm]
  · by_cases h3 : y = C.τ x
    · subst h3; simp [hx, C.ττ]
    · have h4 : C.τ y ≠ x := fun h => h3 (by rw [← h, C.ττ])
      have h5 : C.τ y ≠ C.τ x := fun h => h2 (by rw [← C.ττ y, h, C.ττ])
      simp [h2, h3, h4, h5]

omit [Fintype V] [Fintype I] in
/-- its sums around the vertices -/
lemma div_pair [DecidableEq X] (x : X) :
    C.div K (Pi.single x 1 - Pi.single (C.τ x) 1) =
      Pi.single (C.start x) 1 - Pi.single (C.start (C.τ x)) 1 := by
  have hx := C.τ_ne x
  ext v
  show (∑ y, if C.start y = v then
    (Pi.single x 1 - Pi.single (C.τ x) 1 : X → K) y else 0) = _
  have h2 : ∀ y, (if C.start y = v then
      (Pi.single x 1 - Pi.single (C.τ x) 1 : X → K) y else 0) =
      (if y = x then (if C.start x = v then (1 : K) else 0) else 0) -
      (if y = C.τ x then (if C.start (C.τ x) = v then (1 : K) else 0) else 0) := by
    intro y
    simp only [Pi.sub_apply, Pi.single_apply]
    by_cases h2 : y = x
    · subst h2; simp [hx.symm]
    · by_cases h3 : y = C.τ x
      · subst h3; simp only [h2, ↓reduceIte]; split <;> simp
      · simp [h2, h3]
  rw [Finset.sum_congr rfl fun y _ => h2 y, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Pi.single_apply, eq_comm (a := v)]

omit [Fintype V] [Fintype I] in
/-- **Duality**: a linear form that vanishes on the closed cochains is, on the edges, the difference
of a function on the vertices (a cycle that is zero in homology bounds) -/
theorem exists_potential [DecidableEq X] (f : (X → K) →ₗ[K] K)
    (hf : ∀ χ ∈ C.closed K, f χ = 0) :
    ∃ α : V → K, ∀ x, f (Pi.single x 1) - f (Pi.single (C.τ x) 1) =
      α (C.start x) - α (C.start (C.τ x)) := by
  let D : C.anti K →ₗ[K] (V → K) := (C.div K).domRestrict (C.anti K)
  let f' : C.anti K →ₗ[K] K := f.domRestrict (C.anti K)
  have h1 : f' ∈ LinearMap.range D.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro χ hχ
    exact hf χ.1 ⟨χ.2, hχ⟩
  obtain ⟨g, hg⟩ := h1
  refine ⟨fun v => g (Pi.single v 1), fun x => ?_⟩
  have h2 := congrArg (fun F : C.anti K →ₗ[K] K => F ⟨_, C.pair_mem K x⟩) hg
  have h3 : g (C.div K (Pi.single x 1 - Pi.single (C.τ x) 1)) =
      f (Pi.single x 1 - Pi.single (C.τ x) 1) := h2
  rw [C.div_pair K x, map_sub, map_sub] at h3
  exact h3.symm

omit [Fintype I] in
/-- **The monodromy around a vertex is trivial**: a closed cochain is, around each vertex, the
difference of a function of the corners, if functions invariant under `rot ∘ τ` are functions of the
vertices -/
theorem exists_corner_function
    (horb : ∀ a : X → K, (∀ x, a (C.rot (C.τ x)) = a x) → ∀ x y, C.start x = C.start y → a x = a y)
    {χ : X → K} (hχ : χ ∈ C.closed K) : ∃ t : X → K, ∀ x, t (C.rot (C.τ x)) = t x + χ x := by
  classical
  let δ : (X → K) →ₗ[K] (X → K) :=
    { toFun := fun t x => t (C.rot (C.τ x)) - t x
      map_add' := fun a b => by ext x; simp only [Pi.add_apply]; ring
      map_smul' := fun c a => by
        ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hmem : χ ∈ LinearMap.range δ := by
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ hφ
    rw [Submodule.mem_dualAnnihilator] at hφ
    let a : X → K := fun x => φ (Pi.single x 1)
    have ha : ∀ x, a (C.rot (C.τ x)) = a x := fun x => by
      have h1 := hφ _ ⟨Pi.single (C.rot (C.τ x)) 1, rfl⟩
      have h2 : δ (Pi.single (C.rot (C.τ x)) 1) =
          Pi.single x 1 - Pi.single (C.rot (C.τ x)) 1 := by
        ext y
        show (Pi.single (C.rot (C.τ x)) 1 : X → K) (C.rot (C.τ y)) -
          (Pi.single (C.rot (C.τ x)) 1 : X → K) y = _
        rw [Pi.sub_apply, Pi.single_apply, Pi.single_apply (i := x)]
        have h3 : C.rot (C.τ y) = C.rot (C.τ x) ↔ y = x :=
          ⟨fun h => by rw [← C.ττ y, C.rot.injective h, C.ττ], fun h => by rw [h]⟩
        simp only [h3]
      rw [h2, map_sub, sub_eq_zero] at h1
      exact h1.symm
    have h1 : ∀ x, a x = a (Function.surjInv C.start_surj (C.start x)) := fun x =>
      horb a ha _ _ (Function.surjInv_eq C.start_surj _).symm
    have h2 : φ χ = ∑ x, χ x * a x := by
      have h3 : χ = ∑ x, χ x • (Pi.single x 1 : X → K) := by
        ext y; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [h3]
      rw [map_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [map_smul]; rfl
    have h4 : ∀ v, ∑ x, (if C.start x = v then χ x else 0) = 0 := fun v =>
      congrFun (LinearMap.mem_ker.1 hχ.2) v
    calc φ χ = ∑ x, χ x * a (Function.surjInv C.start_surj (C.start x)) := by
          rw [h2]; exact Finset.sum_congr rfl fun x _ => by rw [← h1]
      _ = ∑ x, ∑ v, (if C.start x = v then χ x else 0) * a (Function.surjInv C.start_surj v) :=
          Finset.sum_congr rfl fun x _ => by simp [ite_mul]
      _ = ∑ v, (∑ x, if C.start x = v then χ x else 0) * a (Function.surjInv C.start_surj v) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => by rw [Finset.sum_mul]
      _ = 0 := Finset.sum_eq_zero fun v _ => by rw [h4, zero_mul]
  obtain ⟨t, ht⟩ := hmem
  exact ⟨t, fun x => by
    have : t (C.rot (C.τ x)) - t x = χ x := congrFun ht x
    linear_combination this⟩

omit [Fintype I] in
/-- `dim Z¹ = #X/2 - (#V - 1)` -/
theorem finrank_closed_add [Nonempty X] :
    finrank K (C.closed K) + Fintype.card V = finrank K (C.anti K) + 1 := by
  classical
  let D : C.anti K →ₗ[K] (V → K) := (C.div K).domRestrict (C.anti K)
  let s : (V → K) →ₗ[K] K := ∑ v, LinearMap.proj v
  have hs : ∀ a, s a = ∑ v, a v := fun a => by simp [s, LinearMap.sum_apply]
  -- the kernel
  have hker : finrank K (LinearMap.ker D) = finrank K (C.closed K) := by
    have h1 : (LinearMap.ker D).map (C.anti K).subtype = C.closed K := by
      ext χ
      simp only [Submodule.mem_map, LinearMap.mem_ker]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
      · rintro ⟨h2, h3⟩; exact ⟨⟨χ, h2⟩, h3, rfl⟩
    rw [← h1]
    exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
  -- the range: the functions with sum zero
  have hr : LinearMap.range D = LinearMap.ker s := by
    apply le_antisymm
    · rintro _ ⟨χ, rfl⟩
      rw [LinearMap.mem_ker, hs]
      show ∑ v, ∑ x, (if C.start x = v then χ.1 x else 0) = 0
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_involution (fun x _ => C.τ x) (fun x _ => by rw [χ.2 x]; ring)
        (fun x _ _ => C.τ_ne x) (fun x _ => Finset.mem_univ _) (fun x _ => C.ττ x)
    · -- `1_{start x} - 1_{start (τ x)}` is a value
      have h1 : ∀ x, (Pi.single (C.start x) 1 - Pi.single (C.start (C.τ x)) 1 : V → K) ∈
          LinearMap.range D := fun x => ⟨⟨_, C.pair_mem K x⟩, C.div_pair K x⟩
      have h2 : ∀ x y, (Pi.single (C.start x) 1 - Pi.single (C.start y) 1 : V → K) ∈
          LinearMap.range D := fun x y => by
        induction C.conn x y with
        | refl => rw [sub_self]; exact Submodule.zero_mem _
        | @tail b c _ h ih =>
          have h3 := Submodule.add_mem _ ih (h1 b)
          rw [sub_add_sub_cancel] at h3
          rcases h with rfl | rfl
          · rwa [C.start_rot]
          · exact h3
      intro a ha
      rw [LinearMap.mem_ker, hs] at ha
      obtain ⟨x₀⟩ := ‹Nonempty X›
      have h3 : a = ∑ v, a v • (Pi.single v 1 - Pi.single (C.start x₀) 1 : V → K) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ha, zero_smul, sub_zero]
        ext w
        simp [Finset.sum_apply, Pi.single_apply]
      rw [h3]
      refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ ?_
      obtain ⟨x, rfl⟩ := C.start_surj v
      exact h2 x x₀
  have hsr : finrank K (LinearMap.range s) = 1 := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have : LinearMap.range s = ⊤ := LinearMap.range_eq_top.2 fun c =>
      ⟨Pi.single (C.start x₀) c, by rw [hs]; simp⟩
    rw [this, finrank_top, finrank_self]
  have h1 := LinearMap.finrank_range_add_finrank_ker D
  have h2 := LinearMap.finrank_range_add_finrank_ker s
  rw [finrank_fintype_fun_eq_card] at h2
  rw [hr, hker] at h1
  omega

/-- **`dim H¹ = 2h`** (tex 6134), `h` the genus read from Euler's formula -/
theorem finrank_closed [Nonempty X] {h : ℕ}
    (hh : Fintype.card X + 4 = 2 * Fintype.card V + 2 * Fintype.card I + 4 * h) :
    finrank K (C.closed K) = finrank K (C.exact K) + 2 * h := by
  have h1 := C.finrank_exact K
  have h2 := C.finrank_anti K
  have h3 := C.finrank_closed_add K
  omega

end Cells

/-- **The probability of `χ(γ) = 0`** (tex 6134–6136) -/
theorem ncard_vanishing {K : Type*} [Field K] [Finite K] {p : ℕ} (hp : Nat.card K = p)
    {W : Type*} [AddCommGroup W] [Module K W] [Finite W] {Z B : Submodule K W} (hBZ : B ≤ Z) {h : ℕ}
    (hh : 1 ≤ h)
    (hd : finrank K Z = finrank K B + 2 * h) (f : W →ₗ[K] K)
    (hB : ∀ x ∈ B, f x = 0) (hZ : ∃ x ∈ Z, f x ≠ 0) :
    ({x | (x ∈ Z ∧ x ∉ B) ∧ f x = 0}.ncard : ℝ) =
      ((p : ℝ) ^ (2 * h - 1) - 1) / ((p : ℝ) ^ (2 * h) - 1) * {x | x ∈ Z ∧ x ∉ B}.ncard := by
  have hcard : ∀ U : Submodule K W, ((U : Set W).ncard : ℝ) =
      (p : ℝ) ^ finrank K U := fun U => by
    have h1 := Module.natCard_eq_pow_finrank (K := K) (V := U)
    rw [hp] at h1
    rw [← Nat.card_coe_set_eq]
    exact_mod_cast h1
  let Z' := Z ⊓ LinearMap.ker f
  have hBZ' : B ≤ Z' := le_inf hBZ fun x hx => hB x hx
  have hd' : finrank K Z' + 1 = finrank K Z := by
    let g := f.domRestrict Z
    have h1 := LinearMap.finrank_range_add_finrank_ker g
    have h2 : LinearMap.range g = ⊤ := by
      obtain ⟨x, hx, hfx⟩ := hZ
      refine LinearMap.range_eq_top.2 fun c => ⟨(c / f x) • ⟨x, hx⟩, ?_⟩
      rw [map_smul]
      show c / f x * f x = c
      exact div_mul_cancel₀ c hfx
    have h3 : (LinearMap.ker g).map Z.subtype = Z' := by
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_ker]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
      · rintro ⟨h2, h3⟩; exact ⟨⟨y, h2⟩, h3, rfl⟩
    rw [h2, finrank_top, finrank_self,
      (Submodule.equivMapOfInjective _ (Submodule.injective_subtype Z) _).finrank_eq, h3] at h1
    omega
  have h1 : {x | (x ∈ Z ∧ x ∉ B) ∧ f x = 0} = (Z' : Set W) \ B := by
    ext x
    show (x ∈ Z ∧ x ∉ B) ∧ f x = 0 ↔ (x ∈ Z ∧ f x = 0) ∧ x ∉ B
    tauto
  have h2 : {x | x ∈ Z ∧ x ∉ B} = (Z : Set W) \ B := rfl
  have h3 := Set.ncard_sdiff_add_ncard_of_subset (s := (B : Set W)) (t := (Z' : Set W)) hBZ'
  have h4 := Set.ncard_sdiff_add_ncard_of_subset (s := (B : Set W)) (t := (Z : Set W)) hBZ
  have h3' : (((Z' : Set W) \ B).ncard : ℝ) + (B : Set W).ncard = (Z' : Set W).ncard := by
    exact_mod_cast h3
  have h4' : (((Z : Set W) \ B).ncard : ℝ) + (B : Set W).ncard = (Z : Set W).ncard := by
    exact_mod_cast h4
  rw [hcard, hcard] at h3' h4'
  rw [h1, h2]
  have h5 : finrank K Z' = finrank K B + (2 * h - 1) := by omega
  rw [h5, pow_add] at h3'
  rw [hd, pow_add] at h4'
  have hp1 : (1 : ℝ) < p := by rw [← hp]; exact_mod_cast Finite.one_lt_card (α := K)
  have h6 : (1 : ℝ) < (p : ℝ) ^ (2 * h) := one_lt_pow₀ hp1 (by omega)
  have h7 : ((p : ℝ) ^ (2 * h) - 1) ≠ 0 := by linarith
  rw [eq_sub_of_add_eq h3', eq_sub_of_add_eq h4']
  field_simp

end RationalBilliards
