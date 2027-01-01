/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.VeechFiniteOrbit
import RationalBilliards.Sec15_LShape.CuspOfDirection

/-!
# Veech's lattice orbit formula for the square-tiled surfaces in `H(2)`

Paper, tex 5782–5787: "The lattice orbit formula of Veech, as in [Le06, Lemma 2 and its proof],
gives unoriented density `3/π` per squared radius, split among cusps in proportion to cusp width.
These widths count the horizontal twist orbits by their sizes.  The same formula for a conjugated
stabilizer handles the diagonal map."

* `Sq.exists_sym`, `Sq.sym_trans`: the shear and the quarter turn give the symmetries of the
  relation "the direction `v` of the surface `Y` belongs to the cusp `c`", for every element of
  `SL(2, ℤ)`, and they act transitively on an orbit `𝒪`;
* `Sq.ncard_dir`: for every primitive `v` there are `width c` such surfaces in `𝒪`;
* **`Sq.veechAt`**: the formula at every surface of every orbit, for every diagonal map and cusp.
-/

open Set Filter Topology Function Equiv Matrix
open scoped MatrixGroups Real

namespace RationalBilliards
namespace Sq

open Sat20

variable {n : ℕ} {O : data.Orb}

lemma mem_orb {Y : Surf} : Y ∈ orb n O ↔ size Y = n ∧ data.orbit Y = O :=
  mem_filterProp.trans (and_congr mem_surfs Iff.rfl)

lemma act_mem (l : List Bool) {Y : Surf} (h : Y ∈ orb n O) : act l Y ∈ orb n O := by
  rw [mem_orb] at h ⊢
  exact ⟨(size_act l Y).trans h.1, (orbit_act l Y).trans h.2⟩

lemma shear_mem {Y : Surf} (h : Y ∈ orb n O) : shear Y ∈ orb n O := act_mem [true] h
lemma turn_mem {Y : Surf} (h : Y ∈ orb n O) : turn Y ∈ orb n O := act_mem [false] h
lemma unshear_mem {Y : Surf} (h : Y ∈ orb n O) : unshear Y ∈ orb n O :=
  act_mem [false, true, false, true, false] h

/-- the shear on an orbit -/
def shE (n : ℕ) (O : data.Orb) : Perm {Y // Y ∈ orb n O} where
  toFun Y := ⟨shear Y.1, shear_mem Y.2⟩
  invFun Y := ⟨unshear Y.1, unshear_mem Y.2⟩
  left_inv Y := Subtype.ext (unshear_shear Y.1)
  right_inv Y := Subtype.ext (shear_unshear Y.1)

/-- the quarter turn on an orbit -/
def tuE (n : ℕ) (O : data.Orb) : Perm {Y // Y ∈ orb n O} where
  toFun Y := ⟨turn Y.1, turn_mem Y.2⟩
  invFun Y := ⟨turn Y.1, turn_mem Y.2⟩
  left_inv Y := Subtype.ext (turn_turn Y.1)
  right_inv Y := Subtype.ext (turn_turn Y.1)

/-- (D) the direction `v` of the surface `Y` belongs to the cusp `c` -/
def InCusp (c : Cusp n O) (v : ℤ × ℤ) (Y : {Y // Y ∈ orb n O}) : Prop := dirCusp v Y.1 = c.1

lemma sym_shear (c : Cusp n O) : Sym (InCusp c) ModularGroup.T (shE n O) := by
  intro v hv Y
  have h0 : ivec ModularGroup.T v = (v.1 + v.2, v.2) := by
    unfold ivec; simp [ModularGroup.T]
  have h1 := Sat20.prim_iff.1 (prim_ivec_of ModularGroup.T hv)
  have h2 := dirCusp_shear h1 Y.1
  rw [h0] at h2 ⊢
  dsimp only at h2
  rw [add_sub_cancel_right] at h2
  change dirCusp _ (shear Y.1) = _ ↔ dirCusp v Y.1 = _
  rw [← h2]

lemma sym_turn (c : Cusp n O) : Sym (InCusp c) ModularGroup.S (tuE n O) := by
  intro v hv Y
  have h0 : ivec ModularGroup.S v = (-v.2, v.1) := by
    unfold ivec; simp [ModularGroup.S]
  have h1 := Sat20.prim_iff.1 (prim_ivec_of ModularGroup.S hv)
  have h2 := dirCusp_turn h1 Y.1
  rw [h0] at h2 ⊢
  dsimp only at h2
  rw [neg_neg] at h2
  change dirCusp _ (turn Y.1) = _ ↔ dirCusp v Y.1 = _
  rw [← h2]

end Sq

namespace Sat20

variable {X : Type*} {V : ℤ × ℤ → X → Prop}

lemma Sym.mul {A B : SL(2, ℤ)} {σ τ : Perm X} (h : Sym V A σ) (h' : Sym V B τ) :
    Sym V (A * B) (σ * τ) := fun v hv x => by
  rw [ivec_mul, Perm.mul_apply, h _ (prim_ivec_of B hv), h' v hv]

lemma Sym.one : Sym V 1 1 := fun v _ x => by rw [ivec_one, Perm.one_apply]

lemma Sym.inv {A : SL(2, ℤ)} {σ : Perm X} (h : Sym V A σ) : Sym V A⁻¹ σ⁻¹ := fun v hv x => by
  have h1 := h _ (prim_ivec_of A⁻¹ hv) (σ⁻¹ x)
  rw [ivec_inv', show σ (σ⁻¹ x) = x from σ.apply_symm_apply x] at h1
  exact h1.symm

end Sat20

namespace Sq

open Sat20

variable {n : ℕ} {O : data.Orb}

/-- every integer matrix is part of a symmetry -/
lemma exists_sym (c : Cusp n O) (A : SL(2, ℤ)) : ∃ σ, Sym (InCusp c) A σ := by
  have hA : A ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top A
  induction hA using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨_, sym_turn c⟩
    · exact ⟨_, sym_shear c⟩
  | one => exact ⟨1, Sym.one⟩
  | mul x y _ _ hx hy =>
    obtain ⟨σ, hσ⟩ := hx
    obtain ⟨τ, hτ⟩ := hy
    exact ⟨_, hσ.mul hτ⟩
  | inv x _ hx =>
    obtain ⟨σ, hσ⟩ := hx
    exact ⟨_, hσ.inv⟩

/-- the symmetries act transitively on the orbit -/
lemma sym_trans (c : Cusp n O) (x y : {Y // Y ∈ orb n O}) :
    ∃ A σ, Sym (InCusp c) A σ ∧ σ x = y := by
  set f : Surf → Prop := fun Y => ∃ (h : Y ∈ orb n O) (A : SL(2, ℤ)) (σ : Perm _),
    Sym (InCusp c) A σ ∧ σ x = ⟨Y, h⟩ with hf
  have h1 : ∀ Y, f (shear Y) = f Y := fun Y => propext ⟨by
    rintro ⟨h, A, σ, h1, h2⟩
    have h3 : unshear (shear Y) ∈ orb n O := unshear_mem h
    rw [unshear_shear] at h3
    refine ⟨h3, _, _, (sym_shear c).inv.mul h1, ?_⟩
    rw [Perm.mul_apply, h2, Perm.inv_eq_iff_eq]; rfl, by
    rintro ⟨h, A, σ, h1, h2⟩
    exact ⟨shear_mem h, _, _, (sym_shear c).mul h1, by rw [Perm.mul_apply, h2]; rfl⟩⟩
  have h2 : ∀ Y, f (turn Y) = f Y := fun Y => propext ⟨by
    rintro ⟨h, A, σ, h1, h2⟩
    have h3 : turn (turn Y) ∈ orb n O := turn_mem h
    rw [turn_turn] at h3
    refine ⟨h3, _, _, (sym_turn c).inv.mul h1, ?_⟩
    rw [Perm.mul_apply, h2, Perm.inv_eq_iff_eq]; rfl, by
    rintro ⟨h, A, σ, h1, h2⟩
    exact ⟨turn_mem h, _, _, (sym_turn c).mul h1, by rw [Perm.mul_apply, h2]; rfl⟩⟩
  have h3 : f x.1 = f y.1 := eq_of_orbit h1 h2 ((mem_orb.1 x.2).2.trans (mem_orb.1 y.2).2.symm)
  have h4 : f x.1 := ⟨x.2, 1, 1, Sym.one, rfl⟩
  rw [h3] at h4
  obtain ⟨h, A, σ, h5, h6⟩ := h4
  exact ⟨A, σ, h5, h6⟩

/-- **every primitive direction belongs to the cusp `c` for `width c` surfaces of the orbit** -/
lemma ncard_dir (c : Cusp n O) {v : ℤ × ℤ} (hv : v ∈ PrimP) :
    {Y | InCusp c v Y}.ncard = c.width := by
  classical
  obtain ⟨A, rfl⟩ := exists_ivec hv
  obtain ⟨σ, hσ⟩ := exists_sym c A
  have h0 : ((1, 0) : ℤ × ℤ) ∈ PrimP := by simp [PrimP]
  have h1 : {Y | InCusp c (ivec A (1, 0)) Y} = σ '' {Y | InCusp c (1, 0) Y} := by
    ext Y
    rw [σ.image_eq_preimage_symm]
    obtain ⟨Z, rfl⟩ := σ.surjective Y
    rw [mem_preimage, Equiv.symm_apply_apply]
    exact hσ _ h0 Z
  rw [h1, ncard_image_of_injective _ σ.injective,
    ← ncard_image_of_injective _ (Subtype.val_injective (p := fun Y => Y ∈ orb n O)), Cusp.width,
    ← ncard_coe_finset]
  congr 1
  ext Y
  simp only [mem_image, mem_ofPred_eq, InCusp, dirCusp_one, Subtype.exists, exists_and_right,
    exists_eq_right, Finset.coe_filter]
  constructor
  · rintro ⟨h, h2⟩; exact ⟨h, h2⟩
  · rintro ⟨h, h2⟩; exact ⟨h, h2⟩

/-- the diagonal map `diag(s, s⁻¹)` -/
noncomputable def dg (s : ℝ) (hs : 0 < s) : SL(2, ℝ) :=
  ⟨!![s, 0; 0, s⁻¹], by rw [det_fin_two_of]; field_simp; ring⟩

lemma lenD_eq (s : ℝ) (hs : 0 < s) (v : ℤ × ℤ) : lenD s v = √(nq (ap (dg s hs) (iv v))) := by
  unfold lenD nq ap iv dg
  congr 1
  simp [div_eq_inv_mul]

lemma prm_or {v : ℤ × ℤ} (h : v ∈ PrimP) : Prm v ∨ Prm (-v) := by
  have h1 := Sat20.prim_iff.1 h
  have h2 := ne_of_coprime h1
  unfold Prm
  simp only [Prod.fst_neg, Prod.snd_neg]
  rcases lt_trichotomy v.2 0 with h3 | h3 | h3
  · exact Or.inr ⟨h1.neg_neg, Or.inl (by omega)⟩
  · rcases lt_or_gt_of_ne (h2.resolve_right (by omega)) with h4 | h4
    · exact Or.inr ⟨h1.neg_neg, Or.inr (by omega)⟩
    · exact Or.inl ⟨h1, Or.inr (by omega)⟩
  · exact Or.inl ⟨h1, Or.inl h3⟩

lemma two_mul_Ncl (Y₀ : {Y // Y ∈ orb n O}) {s : ℝ} (hs : 0 < s) (c : Cusp n O) (R : ℝ) :
    2 * Ncl Y₀ s c R = Nr (vecs (InCusp c) Y₀) (dg s hs) R := by
  set H : Set (ℤ × ℤ) := {v | Prm v ∧ cuspOf Y₀ (surfV Y₀.1 v) = c ∧ lenD s v ≤ R} with hH
  have hiff : ∀ v, v ∈ H ↔ Prm v ∧ v ∈ cnt (vecs (InCusp c) Y₀) (dg s hs) R := fun v => by
    simp only [hH, mem_ofPred_eq, cnt, vecs, ← lenD_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ⟨Sat20.prim_iff.2 h1.1, ?_⟩, h3⟩
      rw [cuspOf_eq Y₀ (surfV_mem Y₀.2 v)] at h2
      rw [InCusp, ← mk_surfV h1.1]
      exact congrArg Subtype.val h2
    · rintro ⟨h1, ⟨-, h2⟩, h3⟩
      refine ⟨h1, ?_, h3⟩
      rw [cuspOf_eq Y₀ (surfV_mem Y₀.2 v)]
      rw [InCusp, ← mk_surfV h1.1] at h2
      exact Subtype.ext h2
  have hneg : ∀ v, -v ∈ cnt (vecs (InCusp c) Y₀) (dg s hs) R ↔
      v ∈ cnt (vecs (InCusp c) Y₀) (dg s hs) R := fun v => by
    simp only [cnt, vecs, mem_ofPred_eq, ← lenD_eq, InCusp, dirCusp_neg, Sat20.prim_iff,
      Prod.fst_neg, Prod.snd_neg, IsCoprime.neg_neg_iff]
    have : lenD s (-v) = lenD s v := by
      unfold lenD; congr 1; simp only [Prod.fst_neg, Prod.snd_neg]; push_cast; ring
    rw [this]
  have hfin : (cnt (vecs (InCusp c) Y₀) (dg s hs) R).Finite := finite_cnt (vecs_sub _ _) _ _
  have hHs : H ⊆ cnt (vecs (InCusp c) Y₀) (dg s hs) R := fun v hv => ((hiff v).1 hv).2
  have hunion : cnt (vecs (InCusp c) Y₀) (dg s hs) R = H ∪ (fun v => -v) '' H := by
    ext v
    constructor
    · intro hv
      rcases prm_or hv.1.1 with h1 | h1
      · exact Or.inl ((hiff v).2 ⟨h1, hv⟩)
      · exact Or.inr ⟨-v, (hiff _).2 ⟨h1, (hneg v).2 hv⟩, neg_neg v⟩
    · rintro (h1 | ⟨w, h1, rfl⟩)
      · exact hHs h1
      · exact (hneg w).2 (hHs h1)
  have hdisj : Disjoint H ((fun v => -v) '' H) := by
    rw [disjoint_left]
    rintro _ h1 ⟨w, h2, rfl⟩
    have h3 := ((hiff _).1 h1).1.2
    have h4 := ((hiff _).1 h2).1.2
    simp only [Prod.fst_neg, Prod.snd_neg] at h3
    omega
  have h1 : (cnt (vecs (InCusp c) Y₀) (dg s hs) R).ncard = 2 * H.ncard := by
    rw [hunion, ncard_union_eq hdisj (hfin.subset hHs) ((hfin.subset hHs).image _),
      ncard_image_of_injective _ neg_injective, two_mul]
  rw [Nr, h1, Ncl]
  push_cast; rfl

/-- **Veech's lattice orbit formula** (tex 5782–5787) at every surface of an orbit, for every
diagonal map `diag(s, s⁻¹)` and every cusp -/
theorem veechAt (Y₀ : {Y // Y ∈ orb n O}) {s : ℝ} (hs : 0 < s) (c : Cusp n O) : VeechAt Y₀ s c := by
  have h := orbit_formula (V := InCusp c) (exists_sym c) (sym_trans c)
    (fun v hv => ncard_dir c hv) Y₀ (dg s hs)
  have h1 := h.mul_const (1 / 2 : ℝ)
  have h2 : 6 / π * ((c.width : ℝ) / Fintype.card {Y // Y ∈ orb n O}) * (1 / 2) =
      3 / π * ((c.width : ℝ) / (orb n O).card) := by
    rw [Fintype.card_coe]; ring
  rw [h2] at h1
  refine h1.congr fun R => ?_
  rw [← two_mul_Ncl]; ring

/-- **Veech's lattice orbit formula for the integer L-shaped surfaces**: `Sq.VeechFormula` is a
theorem -/
theorem veechFormula : VeechFormula := fun _ _ _ _ v _ _ c => veechAt (base v) (side_pos v) c

end Sq
end RationalBilliards
