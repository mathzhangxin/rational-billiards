/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.CountingStatements

/-!
# Section 15.2: the square-tiled surfaces in `H(2)`

An `n`-square surface is a pair of permutations `(r, u)` of the squares, "right" and "up", acting
transitively, up to renumbering. It lies in `H(2)` if and only if exactly three squares have the
zero as lower left corner; the commutator is then a 3-cycle. `Sq.data` collects these surfaces with
the sums `S`, `P` over their cylinders, the period lattice and primitivity (tex 5771–5790), and the
orbits of `SL(2, ℤ)`.
-/

open Set Function Equiv

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace RationalBilliards
namespace Sq

/-! ## Pairs of permutations -/

section Pair

variable {ι ι' : Type} (r u : Perm ι) (r' u' : Perm ι')

lemma ai (p : Perm ι) (j : ι) : p (p⁻¹ j) = j := p.apply_symm_apply j
lemma ia (p : Perm ι) (j : ι) : p⁻¹ (p j) = j := p.symm_apply_apply j

/-- the lower left corner of the square `j` is the zero -/
def Sing (j : ι) : Prop := u⁻¹ (r⁻¹ j) ≠ r⁻¹ (u⁻¹ j)

/-- a walk through the squares from `i` to `j` with holonomy `v` -/
inductive Walk (i : ι) : ι → ℤ × ℤ → Prop
  | refl : Walk i i 0
  | right {j v} : Walk i j v → Walk i (r j) (v + (1, 0))
  | left {j v} : Walk i j v → Walk i (r⁻¹ j) (v - (1, 0))
  | up {j v} : Walk i j v → Walk i (u j) (v + (0, 1))
  | down {j v} : Walk i j v → Walk i (u⁻¹ j) (v - (0, 1))

/-- the surface is connected and lies in `H(2)` -/
def IsH2 : Prop := (∀ i j, ∃ v, Walk r u i j v) ∧ {j | Sing r u j}.ncard = 3

/-- the period lattice -/
def lattice : AddSubgroup (ℤ × ℤ) := AddSubgroup.closure {v | ∃ i, Walk r u i i v}

/-- the row of `j` has the zero on its lower side -/
def Low (j : ι) : Prop := ∃ k : ℕ, Sing r u ((r ^ k) j)

/-- the length of the horizontal loop that starts at the zero at the corner of `j` -/
noncomputable def gap (j : ι) : ℕ := sInf {k | 0 < k ∧ Sing r u ((r ^ k) j)}

/-- the three corners at the zero are on one row -/
def OneCyl : Prop := ∀ i j, Sing r u i → Sing r u j → ∃ k : ℕ, (r ^ k) i = j

open Classical in
/-- the sum of `w⁻²` over the horizontal cylinders -/
noncomputable def sumS [Fintype ι] : ℝ :=
  ∑ j, if Low r u j then ((minimalPeriod r j : ℝ)⁻¹) ^ 3 else 0

open Classical in
/-- the sum of `(u+v)⁻²` over the pairs of loops, for one cylinder -/
noncomputable def sumP [Fintype ι] : ℝ :=
  if OneCyl r u then ∑ j, if Sing r u j then
    (((minimalPeriod r j - gap r u j : ℕ) : ℝ)⁻¹) ^ 2 else 0
  else 0

/-- the half-turn: a bijection of the squares that reverses both directions -/
def IsHalf (σ : Perm ι) : Prop := (∀ j, σ (r j) = r⁻¹ (σ j)) ∧ ∀ j, σ (u j) = u⁻¹ (σ j)

/-- the regular integral points fixed by a half-turn -/
def fixedPts : Set ι := {j | ¬ Sing r u j ∧ ∃ σ, IsHalf r u σ ∧ σ j = r⁻¹ (u⁻¹ j)}

/-- the number of integral Weierstrass points, the zero included -/
noncomputable def numW : ℕ := 1 + (fixedPts r u).ncard

variable {r u r' u'}

/-! ### Renumbering -/

/-- `e` carries one surface to the other -/
def Conj (r u : Perm ι) (r' u' : Perm ι') (e : ι ≃ ι') : Prop :=
  (∀ j, e (r j) = r' (e j)) ∧ ∀ j, e (u j) = u' (e j)

namespace Conj

variable {e : ι ≃ ι'} (h : Conj r u r' u' e)
include h

lemma r_inv (j : ι) : e (r⁻¹ j) = r'⁻¹ (e j) := by
  rw [Perm.eq_inv_iff_eq, ← h.1, ai]

lemma u_inv (j : ι) : e (u⁻¹ j) = u'⁻¹ (e j) := by
  rw [Perm.eq_inv_iff_eq, ← h.2, ai]

lemma r_pow (k : ℕ) (j : ι) : e ((r ^ k) j) = (r' ^ k) (e j) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, Perm.mul_apply, Perm.mul_apply, ih, h.1]

lemma symm : Conj r' u' r u e.symm :=
  ⟨fun j => by rw [Equiv.symm_apply_eq, h.1, Equiv.apply_symm_apply],
    fun j => by rw [Equiv.symm_apply_eq, h.2, Equiv.apply_symm_apply]⟩

lemma sing (j : ι) : Sing r' u' (e j) ↔ Sing r u j := by
  unfold Sing
  rw [← h.r_inv, ← h.u_inv, ← h.u_inv, ← h.r_inv, Ne, e.injective.eq_iff]

lemma walk {i j : ι} {v : ℤ × ℤ} (hw : Walk r u i j v) : Walk r' u' (e i) (e j) v := by
  induction hw with
  | refl => exact Walk.refl
  | right _ ih => rw [h.1]; exact ih.right
  | left _ ih => rw [h.r_inv]; exact ih.left
  | up _ ih => rw [h.2]; exact ih.up
  | down _ ih => rw [h.u_inv]; exact ih.down

lemma ncard_sing : {j | Sing r' u' j}.ncard = {j | Sing r u j}.ncard := by
  have h1 : {j | Sing r' u' j} = e '' {j | Sing r u j} := by
    ext j
    constructor
    · intro hj; exact ⟨e.symm j, (h.sing _).1 (by rwa [e.apply_symm_apply]), e.apply_symm_apply j⟩
    · rintro ⟨i, hi, rfl⟩; exact (h.sing i).2 hi
  rw [h1, Set.ncard_image_of_injective _ e.injective]

lemma isH2 (hH : IsH2 r u) : IsH2 r' u' := by
  refine ⟨fun i j => ?_, h.ncard_sing.trans hH.2⟩
  obtain ⟨v, hv⟩ := hH.1 (e.symm i) (e.symm j)
  have := h.walk hv
  rw [e.apply_symm_apply, e.apply_symm_apply] at this
  exact ⟨v, this⟩

lemma lattice_eq : lattice r u = lattice r' u' := by
  unfold lattice
  congr 1
  ext v
  constructor
  · rintro ⟨i, hi⟩; exact ⟨e i, h.walk hi⟩
  · rintro ⟨i, hi⟩; exact ⟨e.symm i, h.symm.walk hi⟩

lemma low (j : ι) : Low r' u' (e j) ↔ Low r u j := by
  unfold Low
  refine exists_congr fun k => ?_
  rw [← h.r_pow, h.sing]

lemma period (j : ι) : minimalPeriod r' (e j) = minimalPeriod r j := by
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  unfold IsPeriodicPt IsFixedPt
  rw [Perm.iterate_eq_pow, Perm.iterate_eq_pow, ← h.r_pow, e.injective.eq_iff]

lemma gap_eq (j : ι) : gap r' u' (e j) = gap r u j := by
  unfold gap
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  rw [← h.r_pow, h.sing]

lemma oneCyl : OneCyl r' u' ↔ OneCyl r u := by
  constructor
  · intro H i j hi hj
    obtain ⟨k, hk⟩ := H (e i) (e j) ((h.sing i).2 hi) ((h.sing j).2 hj)
    exact ⟨k, e.injective (by rw [h.r_pow, hk])⟩
  · intro H i j hi hj
    obtain ⟨k, hk⟩ := H (e.symm i) (e.symm j) ((h.symm.sing i).2 hi) ((h.symm.sing j).2 hj)
    refine ⟨k, e.symm.injective ?_⟩
    rw [h.symm.r_pow, hk]

lemma sumS_eq [Fintype ι] [Fintype ι'] : sumS r' u' = sumS r u := by
  classical
  unfold sumS
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.period]
  exact if_congr (h.low j) rfl rfl

lemma sumP_eq [Fintype ι] [Fintype ι'] : sumP r' u' = sumP r u := by
  classical
  unfold sumP
  refine if_congr h.oneCyl ?_ rfl
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.period, h.gap_eq]
  exact if_congr (h.sing j) rfl rfl

lemma fixedPts_image : fixedPts r' u' = e '' fixedPts r u := by
  have key : ∀ {ι ι' : Type} {r u : Perm ι} {r' u' : Perm ι'} {e : ι ≃ ι'},
      Conj r u r' u' e → ∀ j ∈ fixedPts r u, e j ∈ fixedPts r' u' := by
    rintro ι ι' r u r' u' e h j ⟨h1, σ, hσ, hj⟩
    refine ⟨fun hs => h1 ((h.sing j).1 hs), (e.symm.trans σ).trans e, ⟨fun i => ?_, fun i => ?_⟩,
        ?_⟩
    · simp only [Equiv.trans_apply]
      rw [h.symm.1, hσ.1, h.r_inv]
    · simp only [Equiv.trans_apply]
      rw [h.symm.2, hσ.2, h.u_inv]
    · simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [hj, h.r_inv, h.u_inv]
  ext j
  constructor
  · intro hj; exact ⟨e.symm j, key h.symm j hj, e.apply_symm_apply j⟩
  · rintro ⟨i, hi, rfl⟩; exact key h i hi

lemma numW_eq : numW r' u' = numW r u := by
  unfold numW
  rw [h.fixedPts_image, Set.ncard_image_of_injective _ e.injective]

end Conj

/-! ### The two moves -/

lemma sing_shear (j : ι) : Sing r (u * r⁻¹) j ↔ Sing r u j := by
  unfold Sing
  simp only [mul_inv_rev, inv_inv, Perm.mul_apply, ia]
  exact not_congr ⟨fun h => by rw [← h, ia], fun h => by rw [h, ai]⟩

lemma sing_turn (j : ι) : Sing u⁻¹ r j ↔ Sing r u (u j) := by
  unfold Sing
  simp only [inv_inv, ia]
  exact not_congr ⟨fun h => by rw [h, ia], fun h => by rw [← h, ai]⟩

/-- the linear part of the shear on holonomies -/
def shearV : ℤ × ℤ ≃+ ℤ × ℤ where
  toFun v := (v.1 - v.2, v.2)
  invFun v := (v.1 + v.2, v.2)
  left_inv v := by simp
  right_inv v := by simp
  map_add' v w := by ext <;> simp; ring

/-- the linear part of the quarter turn on holonomies -/
def turnV : ℤ × ℤ ≃+ ℤ × ℤ where
  toFun v := (v.2, -v.1)
  invFun v := (-v.2, v.1)
  left_inv v := by simp
  right_inv v := by simp
  map_add' v w := by ext <;> simp; ring

lemma walk_shear {i j : ι} {v : ℤ × ℤ} (h : Walk r (u * r⁻¹) i j v) :
    Walk r u i j (shearV v) := by
  induction h with
  | refl => exact Walk.refl
  | right _ ih => convert ih.right using 1; ext <;> simp [shearV] <;> try ring
  | left _ ih => convert ih.left using 1; ext <;> simp [shearV] <;> try ring
  | up _ ih =>
    convert ih.left.up using 1
    · rfl
    · ext <;> simp [shearV]; ring
  | down _ ih =>
    rw [mul_inv_rev, inv_inv, Perm.mul_apply]
    convert ih.down.right using 1; ext <;> simp [shearV] <;> try ring

lemma walk_shear' {i j : ι} {v : ℤ × ℤ} (h : Walk r u i j v) :
    Walk r (u * r⁻¹) i j (shearV.symm v) := by
  induction h with
  | refl => exact Walk.refl
  | right _ ih => convert ih.right using 1; ext <;> simp [shearV] <;> try ring
  | left _ ih => convert ih.left using 1; ext <;> simp [shearV] <;> try ring
  | @up j v _ ih =>
    have := ih.right.up
    rw [Perm.mul_apply, ia] at this
    convert this using 1; ext <;> simp [shearV] <;> try ring
  | @down j v _ ih =>
    have := ih.down.left
    rw [mul_inv_rev, inv_inv, Perm.mul_apply, ia] at this
    convert this using 1; ext <;> simp [shearV] <;> try ring

lemma walk_turn {i j : ι} {v : ℤ × ℤ} (h : Walk u⁻¹ r i j v) : Walk r u i j (turnV v) := by
  induction h with
  | refl => exact Walk.refl
  | right _ ih => convert ih.down using 1; ext <;> simp [turnV] <;> try ring
  | left _ ih => rw [inv_inv]; convert ih.up using 1; ext <;> simp [turnV] <;> try ring
  | up _ ih => convert ih.right using 1; ext <;> simp [turnV] <;> try ring
  | down _ ih => convert ih.left using 1; ext <;> simp [turnV] <;> try ring

lemma walk_turn' {i j : ι} {v : ℤ × ℤ} (h : Walk r u i j v) :
    Walk u⁻¹ r i j (turnV.symm v) := by
  induction h with
  | refl => exact Walk.refl
  | right _ ih => convert ih.up using 1; ext <;> simp [turnV] <;> try ring
  | left _ ih => convert ih.down using 1; ext <;> simp [turnV] <;> try ring
  | @up j v _ ih =>
    have := ih.left; rw [inv_inv] at this
    convert this using 1; ext <;> simp [turnV] <;> try ring
  | down _ ih => convert ih.right using 1; ext <;> simp [turnV] <;> try ring

lemma ncard_sing_turn : {j | Sing u⁻¹ r j}.ncard = {j | Sing r u j}.ncard := by
  have h1 : {j | Sing r u j} = u '' {j | Sing u⁻¹ r j} := by
    ext j
    constructor
    · intro hj; exact ⟨u⁻¹ j, (sing_turn _).2 (by rwa [ai]), ai _ _⟩
    · rintro ⟨i, hi, rfl⟩; exact (sing_turn i).1 hi
  rw [h1, Set.ncard_image_of_injective _ u.injective]

lemma IsH2.shear (h : IsH2 r u) : IsH2 r (u * r⁻¹) := by
  refine ⟨fun i j => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := h.1 i j; exact ⟨_, walk_shear' hv⟩
  · rw [← h.2]; congr 1; ext j; exact sing_shear j

lemma IsH2.turn (h : IsH2 r u) : IsH2 u⁻¹ r := by
  refine ⟨fun i j => ?_, ncard_sing_turn.trans h.2⟩
  obtain ⟨v, hv⟩ := h.1 i j; exact ⟨_, walk_turn' hv⟩

/-- a lattice is all of `ℤ²` if and only if its image under a linear bijection is -/
lemma closure_top_iff (φ : ℤ × ℤ ≃+ ℤ × ℤ) {A B : Set (ℤ × ℤ)} (h1 : ∀ v ∈ A, φ v ∈ B)
    (h2 : ∀ v ∈ B, φ.symm v ∈ A) :
    AddSubgroup.closure A = ⊤ ↔ AddSubgroup.closure B = ⊤ := by
  have hB : B = φ '' A := by
    ext v
    refine ⟨fun hv => ⟨φ.symm v, h2 v hv, φ.apply_symm_apply v⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩
    exact h1 w hw
  have h3 : AddSubgroup.closure B = (AddSubgroup.closure A).map (φ : ℤ × ℤ →+ ℤ × ℤ) := by
    rw [AddMonoidHom.map_closure, hB]; rfl
  rw [h3]
  constructor
  · intro h; rw [h]; exact AddSubgroup.map_top_of_surjective _ φ.surjective
  · intro h
    refine AddSubgroup.map_injective (f := (φ : ℤ × ℤ →+ ℤ × ℤ)) φ.injective ?_
    rw [h]; exact (AddSubgroup.map_top_of_surjective _ φ.surjective).symm

lemma lattice_shear : lattice r (u * r⁻¹) = ⊤ ↔ lattice r u = ⊤ :=
  closure_top_iff shearV (fun _ ⟨i, h⟩ => ⟨i, walk_shear h⟩) fun _ ⟨i, h⟩ => ⟨i, walk_shear' h⟩

lemma lattice_turn : lattice u⁻¹ r = ⊤ ↔ lattice r u = ⊤ :=
  closure_top_iff turnV (fun _ ⟨i, h⟩ => ⟨i, walk_turn h⟩) fun _ ⟨i, h⟩ => ⟨i, walk_turn' h⟩

lemma IsHalf.inv_r {σ : Perm ι} (h : IsHalf r u σ) (j : ι) : σ (r⁻¹ j) = r (σ j) := by
  have := h.1 (r⁻¹ j)
  rw [ai, Perm.eq_inv_iff_eq] at this
  exact this.symm

lemma IsHalf.inv_u {σ : Perm ι} (h : IsHalf r u σ) (j : ι) : σ (u⁻¹ j) = u (σ j) := by
  have := h.2 (u⁻¹ j)
  rw [ai, Perm.eq_inv_iff_eq] at this
  exact this.symm

lemma fixedPts_shear : fixedPts r (u * r⁻¹) = fixedPts r u := by
  ext j
  refine and_congr (not_congr (sing_shear j)) ?_
  constructor
  · rintro ⟨σ, hσ, hj⟩
    refine ⟨r⁻¹ * σ, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · rw [Perm.mul_apply, Perm.mul_apply, hσ.1]
    · have h1 := hσ.2 (r i)
      simp only [Perm.mul_apply, mul_inv_rev, inv_inv, ia] at h1 ⊢
      rw [h1, hσ.1, ia]
    · simp only [Perm.mul_apply, mul_inv_rev, inv_inv, ia] at hj ⊢
      rw [hj]
  · rintro ⟨σ, hσ, hj⟩
    refine ⟨r * σ, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · rw [Perm.mul_apply, Perm.mul_apply, hσ.1, ai, ia]
    · simp only [Perm.mul_apply, mul_inv_rev, inv_inv]
      rw [hσ.2, hσ.inv_r]
    · simp only [Perm.mul_apply, mul_inv_rev, inv_inv, ia]
      rw [hj, ai]

lemma fixedPts_turn : fixedPts r u = u '' fixedPts u⁻¹ r := by
  have key : ∀ j, j ∈ fixedPts u⁻¹ r ↔ u j ∈ fixedPts r u := by
    intro j
    refine and_congr (not_congr (sing_turn j)) (exists_congr fun σ => ?_)
    have h0 : IsHalf u⁻¹ r σ ↔ IsHalf r u σ := by
      constructor
      · intro h
        exact ⟨h.2, fun i => by have := h.inv_r i; rwa [inv_inv] at this⟩
      · intro h
        exact ⟨fun i => by rw [inv_inv, h.inv_u], h.1⟩
    rw [h0]
    refine and_congr_right fun h => ?_
    rw [h.2, ia, inv_inv, Perm.inv_eq_iff_eq]
  ext j
  constructor
  · intro hj; exact ⟨u⁻¹ j, (key _).2 (by rwa [ai]), ai _ _⟩
  · rintro ⟨i, hi, rfl⟩; exact (key i).1 hi

lemma numW_shear : numW r (u * r⁻¹) = numW r u := by unfold numW; rw [fixedPts_shear]

lemma numW_turn : numW u⁻¹ r = numW r u := by
  unfold numW
  rw [fixedPts_turn (r := r) (u := u), Set.ncard_image_of_injective _ u.injective]

lemma Conj.shear {e : ι ≃ ι'} (h : Conj r u r' u' e) : Conj r (u * r⁻¹) r' (u' * r'⁻¹) e :=
  ⟨h.1, fun j => by rw [Perm.mul_apply, Perm.mul_apply, h.2, h.r_inv]⟩

lemma Conj.turn {e : ι ≃ ι'} (h : Conj r u r' u' e) : Conj u⁻¹ r u'⁻¹ r' e := ⟨h.u_inv, h.1⟩

end Pair

/-! ## The surfaces -/

/-- a surface with numbered squares -/
structure Raw where
  /-- the number of squares -/
  n : ℕ
  /-- right -/
  r : Perm (Fin n)
  /-- up -/
  u : Perm (Fin n)
  isH2 : IsH2 r u

/-- translation equivalence is renumbering of the squares -/
instance setoid : Setoid Raw where
  r a b := ∃ e, Conj a.r a.u b.r b.u e
  iseqv := ⟨fun _ => ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl⟩,
    fun ⟨e, h⟩ => ⟨e.symm, h.symm⟩,
    fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨e.trans e', fun j => by simp [h.1, h'.1], fun j => by simp [h.2, h'.2]⟩⟩

/-- (D) the square-tiled surfaces in `H(2)` up to translation equivalence -/
def Surf : Type := Quotient setoid

/-- the number of squares -/
def size : Surf → ℕ := Quotient.lift Raw.n fun a b ⟨e, _⟩ => by
  simpa using Fintype.card_congr e

/-- the sum `S` -/
noncomputable def sS : Surf → ℝ :=
  Quotient.lift (fun a => sumS a.r a.u) fun _ _ ⟨_, h⟩ => h.sumS_eq.symm

/-- the sum `P` -/
noncomputable def sP : Surf → ℝ :=
  Quotient.lift (fun a => sumP a.r a.u) fun _ _ ⟨_, h⟩ => h.sumP_eq.symm

/-- the period lattice is `ℤ²` -/
def Prim : Surf → Prop :=
  Quotient.lift (fun a => lattice a.r a.u = ⊤) fun _ _ ⟨_, h⟩ => by rw [h.lattice_eq]

/-- the number of integral Weierstrass points -/
noncomputable def sW : Surf → ℕ :=
  Quotient.lift (fun a => numW a.r a.u) fun _ _ ⟨_, h⟩ => h.numW_eq.symm

/-- the shear -/
def shear : Surf → Surf :=
  Quotient.map (fun a => ⟨a.n, a.r, a.u * a.r⁻¹, a.isH2.shear⟩) fun _ _ ⟨e, h⟩ => ⟨e, h.shear⟩

/-- the quarter turn -/
def turn : Surf → Surf :=
  Quotient.map (fun a => ⟨a.n, a.u⁻¹, a.r, a.isH2.turn⟩) fun _ _ ⟨e, h⟩ => ⟨e, h.turn⟩

/-- the action of the two generators of `SL(2, ℤ)` -/
def Move (Y Y' : Surf) : Prop := Y' = shear Y ∨ Y' = turn Y

/-- a function invariant under the moves is constant on orbits -/
lemma eq_of_orbit {α : Type*} {f : Surf → α} (hs : ∀ Y, f (shear Y) = f Y)
    (ht : ∀ Y, f (turn Y) = f Y) {Y Y' : Surf} (h : Quot.mk Move Y = Quot.mk Move Y') :
    f Y = f Y' := by
  have h1 : ∀ Y Y', Move Y Y' → f Y = f Y' := by
    rintro Y Y' (rfl | rfl)
    · exact (hs Y).symm
    · exact (ht Y).symm
  exact congrArg (Quot.lift f h1) h

lemma prim_shear (Y : Surf) : Prim (shear Y) = Prim Y :=
  Quotient.inductionOn Y fun _ => propext lattice_shear

lemma prim_turn (Y : Surf) : Prim (turn Y) = Prim Y :=
  Quotient.inductionOn Y fun _ => propext lattice_turn

lemma sW_shear (Y : Surf) : sW (shear Y) = sW Y := Quotient.inductionOn Y fun _ => numW_shear

lemma sW_turn (Y : Surf) : sW (turn Y) = sW Y := Quotient.inductionOn Y fun _ => numW_turn

lemma finite_size (n : ℕ) : {Y : Surf | size Y = n}.Finite := by
  let f : {p : Perm (Fin n) × Perm (Fin n) // IsH2 p.1 p.2} → Surf :=
    fun p => Quotient.mk setoid ⟨n, p.1.1, p.1.2, p.2⟩
  refine (Set.finite_range f).subset fun Y hY => ?_
  induction Y using Quotient.inductionOn with
  | h a =>
    obtain ⟨n', r, u, h⟩ := a
    obtain rfl : n' = n := hY
    exact ⟨⟨(r, u), h⟩, rfl⟩

/-- **(D) the data `STData` of Section 15.2, constructed**: the square-tiled surfaces in `H(2)`, the
sums `S` and `P`, primitivity and the `SL(2, ℤ)`-orbits.  Primitivity is constant on orbits
(proved): "`SL₂(ℤ)` preserves `ℤ²`". -/
noncomputable def data : STData where
  Surf := Surf
  surfs n := (finite_size n).toFinset
  S := sS
  P := sP
  prim := Prim
  Orb := Quot Move
  orbit := Quot.mk Move
  prim_orbit _ _ h := iff_of_eq (eq_of_orbit prim_shear prim_turn h)

/-- (D) the number of integral Weierstrass points of the surfaces of an orbit, the zero included -/
noncomputable def wp : data.Orb → ℕ := Quot.lift sW (by
  rintro Y Y' (rfl | rfl)
  · exact (sW_shear Y).symm
  · exact (sW_turn Y).symm)

lemma mem_surfs {n : ℕ} {Y : Surf} : Y ∈ data.surfs n ↔ size Y = n := Set.Finite.mem_toFinset _

/-! ### Surfaces with other index sets -/

/-- the surface of a pair of permutations of any finite set of squares -/
noncomputable def ofPair {ι : Type} [Fintype ι] {r u : Perm ι} (h : IsH2 r u) : Surf :=
  let e := Fintype.equivFin ι
  have hc : Conj r u ((e.symm.trans r).trans e) ((e.symm.trans u).trans e) e :=
    ⟨fun j => by simp, fun j => by simp⟩
  Quotient.mk setoid ⟨Fintype.card ι, _, _, hc.isH2 h⟩

lemma conj_equivFin {ι : Type} [Fintype ι] (r u : Perm ι) :
    Conj r u (((Fintype.equivFin ι).symm.trans r).trans (Fintype.equivFin ι))
      (((Fintype.equivFin ι).symm.trans u).trans (Fintype.equivFin ι)) (Fintype.equivFin ι) :=
  ⟨fun j => by simp, fun j => by simp⟩

lemma size_ofPair {ι : Type} [Fintype ι] {r u : Perm ι} (h : IsH2 r u) :
    size (ofPair h) = Fintype.card ι := rfl

lemma prim_ofPair {ι : Type} [Fintype ι] {r u : Perm ι} (h : IsH2 r u) :
    Prim (ofPair h) ↔ lattice r u = ⊤ := by
  rw [(conj_equivFin r u).lattice_eq]; rfl

lemma sW_ofPair {ι : Type} [Fintype ι] {r u : Perm ι} (h : IsH2 r u) :
    sW (ofPair h) = numW r u := (conj_equivFin r u).numW_eq

end Sq
end RationalBilliards
