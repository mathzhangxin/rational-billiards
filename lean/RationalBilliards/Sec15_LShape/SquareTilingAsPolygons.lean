/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.E8_PeriodData
import RationalBilliards.Sec15_LShape.ThreeSquares
import RationalBilliards.Strata.PolygonalArea

/-!
# A square-tiled surface as a system of polygons

`S : SqSys I V` is the combinatorics of a square-tiled surface.

* `SqSys.poly`: (D) the unit squares `i ∈ I`, glued along their sides by the two permutations;
* `isTranslationSurface_poly`, `isPolygonal_poly`, `simpleCorners_poly`, `isLinked_poly`,
  `convex_poly`: it is a connected translation surface glued from convex polygons;
* `hasGenus_poly`: its genus, read from Euler's formula, is the `g` with `2 g + |V| = |I| + 2`;

That the glued squares are homeomorphic to the tiled surface is `Sec15_LShape/SquareTilingHomeo`.

No `sorry`, no axiom.
-/

open Set Filter Topology Function
open scoped Manifold

namespace RationalBilliards
namespace Sat20

open PolySystem PolySystem.Three

namespace SqSys

variable {I V : Type} (S : SqSys I V)

/-- (D) the square across the side `j` (bottom, right, top, left) -/
def nb (i : I) : Fin 4 → I := ![S.u.symm i, S.r i, S.u i, S.r.symm i]

lemma nb_nb (i : I) (j : Fin 4) : S.nb (S.nb i j) (j + 2) = i := by
  fin_cases j <;> simp [nb]

/-- (D) **the squares glued along their sides** -/
noncomputable def poly : PolySystem I where
  piece _ := (Table.rect 1 1).carrier
  sides _ := (Table.rect 1 1).sides
  marked _ := ∅
  next i e := S.nb i (idx e)
  lin _ _ := LinearIsometryEquiv.refl ℝ ℂ
  shift _ e := shd (idx e)

lemma mem_poly (i : I) (j : Fin 4) : s j ∈ S.poly.sides i := mem_sides.2 ⟨j, rfl⟩

lemma next_poly (i : I) (j : Fin 4) : S.poly.next i (s j) = S.nb i j := by
  show S.nb i (idx (s j)) = _; rw [idx_s]

lemma shift_poly (i : I) (j : Fin 4) : S.poly.shift i (s j) = shd j := by
  show shd (idx (s j)) = _; rw [idx_s]

lemma glue_poly (i : I) (j : Fin 4) : S.poly.glue i (s j) = s (j + 2) := by
  show ((s j).2 + shd (idx (s j)), (s j).1 + shd (idx (s j))) = _
  rw [idx_s]
  fin_cases j <;> simp [s, shd, Prod.ext_iff, Complex.ext_iff]

theorem isTranslationSurface_poly : S.poly.IsTranslationSurface where
  wellFormed :=
    have h := (Table.rect_isPolygonalDomain 1 1 one_pos one_pos).billiard_wellFormed
    { isOpen := fun _ => h.isOpen ()
      isBounded := fun _ => h.isBounded ()
      frontier_eq := fun _ => h.frontier_eq ()
      side_ne := fun _ => h.side_ne ()
      sides_disjoint := fun _ => h.sides_disjoint ()
      marked_subset := fun _ => h.marked_subset () }
  leftOriented _ := Table.rect_leftOriented 1 1 one_pos one_pos
  lin_eq _ _ _ := rfl
  glued_mem i e he := by
    obtain ⟨j, rfl⟩ := mem_sides.1 he
    show S.poly.glue i (s j) ∈ _
    rw [glue_poly]; exact S.mem_poly _ _
  next_next i e he := by
    obtain ⟨j, rfl⟩ := mem_sides.1 he
    show S.poly.next (S.poly.next i (s j)) (S.poly.glue i (s j)) = i
    rw [glue_poly, next_poly, next_poly, nb_nb]
  shift_glued i e he := by
    obtain ⟨j, rfl⟩ := mem_sides.1 he
    show S.poly.shift (S.poly.next i (s j)) (S.poly.glue i (s j)) = -S.poly.shift i (s j)
    rw [glue_poly, shift_poly, shift_poly]
    fin_cases j <;> simp [shd, Complex.ext_iff]

/-- (D) the sides are numbered by `Fin 4` -/
noncomputable def sideE (i : I) : Fin 4 ≃ {e : ℂ × ℂ // e ∈ S.poly.sides i} :=
  Equiv.ofBijective (fun j => ⟨s j, S.mem_poly i j⟩)
    ⟨fun _ _ h => s_injective (congrArg Subtype.val h), fun e =>
      let ⟨j, hj⟩ := mem_sides.1 e.2; ⟨j, Subtype.ext hj⟩⟩

theorem isPolygonal_poly : S.poly.IsPolygonal := fun i => by
  refine ⟨⟨s 0, S.mem_poly i 0⟩, (S.sideE i).permCongr (finRotate 4), fun e => ?_, fun e e' => ?_⟩
  · obtain ⟨j, rfl⟩ := (S.sideE i).surjective e
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact s_succ j
  · obtain ⟨j, rfl⟩ := (S.sideE i).surjective e
    obtain ⟨j', rfl⟩ := (S.sideE i).surjective e'
    have h1 : ∀ k : ℕ, ((S.sideE i).permCongr (finRotate 4) ^ k) (S.sideE i j) =
        S.sideE i ((finRotate 4 ^ k) j) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.permCongr_apply, Equiv.symm_apply_apply,
          pow_succ', Equiv.Perm.mul_apply]
    have h2 : ∀ j j' : Fin 4, ∃ k : ℕ, (finRotate 4 ^ k) j = j' := fun j j' =>
      ⟨(j' - j).val, by revert j j'; decide⟩
    obtain ⟨k, hk⟩ := h2 j j'
    exact ⟨k, by rw [h1, hk]⟩

theorem simpleCorners_poly : S.poly.SimpleCorners := fun i e he e' he' h => by
  obtain ⟨j, rfl⟩ := mem_sides.1 he
  obtain ⟨j', rfl⟩ := mem_sides.1 he'
  rw [fst_injective h]

theorem isLinked_poly : S.poly.IsLinked := fun i j => by
  let R := Relation.ReflTransGen (fun a b => ∃ e ∈ S.poly.sides a, S.poly.next a e = b)
  have h0 : ∀ i (j : Fin 4), R i (S.nb i j) := fun i j =>
    .single ⟨s j, S.mem_poly i j, S.next_poly i j⟩
  refine S.conn {k | R i k} (fun k => ⟨fun h => ?_, fun h => h.trans (h0 k 1)⟩)
    (fun k => ⟨fun h => ?_, fun h => h.trans (h0 k 2)⟩) i j .refl
  · have h1 := h.trans (h0 (S.r k) 3)
    rwa [show S.nb (S.r k) 3 = k from S.r.symm_apply_apply k] at h1
  · have h1 := h.trans (h0 (S.u k) 0)
    rwa [show S.nb (S.u k) 0 = k from S.u.symm_apply_apply k] at h1

theorem convex_poly (i : I) : Convex ℝ (S.poly.piece i) := by
  have h : S.poly.piece i = {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1} ∩ {z | z.im ∈ Ioo (0 : ℝ) 1} := rfl
  rw [h]
  exact ((convex_Ioo (𝕜 := ℝ) _ _).is_linear_preimage Complex.reLm.isLinear).inter
    ((convex_Ioo (𝕜 := ℝ) _ _).is_linear_preimage Complex.imLm.isLinear)

theorem nonempty_poly (i : I) : (S.poly.piece i).Nonempty :=
  ⟨⟨1 / 2, 1 / 2⟩, by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num⟩

theorem geoSys_poly [Finite I] [Nonempty I] : Sat18.GeoSys S.poly :=
  ⟨inferInstance, inferInstance, S.isTranslationSurface_poly, S.simpleCorners_poly,
    fun i => ⟨S.nonempty_poly i, (S.convex_poly i).isPreconnected⟩, S.isLinked_poly⟩

/-! ### The vertices -/

/-- (D) the corner `j` as a corner of the unit square -/
def cb : Fin 4 → Bool × Bool := ![(false, false), (true, false), (true, true), (false, true)]

lemma s_fst (j : Fin 4) : (s j).1 = cp (cb j).1 (cb j).2 := by
  fin_cases j <;> simp [s, cb, cp, Complex.ext_iff]

/-- (D) the vertex at the corner `j` of the square `i` -/
def vc (i : I) (j : Fin 4) : V := S.cr i (cb j).1 (cb j).2

/-- a function of the corners that is respected by the gluing is a function of the vertices -/
lemma vertex_rel {α : Type*} (c : I → Fin 4 → α) (h1 : ∀ i, c i 1 = c (S.r i) 0)
    (h2 : ∀ i, c i 2 = c (S.r i) 3) (h3 : ∀ i, c i 3 = c (S.u i) 0)
    (h4 : ∀ i, c i 2 = c (S.u i) 1) {i i' : I} {j j' : Fin 4} (h : S.vc i j = S.vc i' j') :
    c i j = c i' j' := by
  have key : ∀ i j, ∃ k, c i j = c k 0 ∧ S.vc i j = S.vt k := fun i j => by
    fin_cases j
    · exact ⟨i, rfl, rfl⟩
    · exact ⟨S.r i, h1 i, rfl⟩
    · exact ⟨S.u (S.r i), (h2 i).trans (h3 _), rfl⟩
    · exact ⟨S.u i, h3 i, rfl⟩
  obtain ⟨k, e1, e2⟩ := key i j
  obtain ⟨k', e1', e2'⟩ := key i' j'
  rw [e1, e1']
  exact S.turn_eq (s := fun k => c k 0) (fun i => by
    show c (S.r (S.u i)) 0 = c (S.u (S.r i)) 0
    rw [← h1, ← h3, ← h2, h4]) (e2.symm.trans (h.trans e2'))

/-- (D) the corner of the square `i` -/
noncomputable def cnr (w : I × Fin 4) : I × ℂ := (w.1, (s w.2).1)

/-- the first end of the side `j` -/
lemma step_fst (i : I) (j : Fin 4) :
    S.poly.CornerStep (cnr (i, j)) (cnr (S.nb i j, j + 3)) := by
  refine ⟨s j, S.mem_poly i j, Or.inl rfl, Prod.ext (S.next_poly i j).symm ?_⟩
  show (s (j + 3)).1 = (s j).1 + S.poly.shift i (s j)
  rw [shift_poly]
  fin_cases j <;> simp [s, shd, Complex.ext_iff]

lemma class_eq {i i' : I} {j j' : Fin 4} (h : S.vc i j = S.vc i' j') :
    S.poly.cornerClass (cnr (i, j)) = S.poly.cornerClass (cnr (i', j')) := by
  have h0 : ∀ i j, S.poly.cornerClass (cnr (i, j)) = S.poly.cornerClass (cnr (S.nb i j, j + 3)) :=
    fun i j => cornerClass_eq (S.step_fst i j)
  refine S.vertex_rel (fun i j => S.poly.cornerClass (cnr (i, j))) (fun i => h0 i 1)
    (fun i => ?_) (fun i => ?_) (fun i => h0 i 2) h
  · have := h0 (S.r i) 3
    rw [show S.nb (S.r i) 3 = i from S.r.symm_apply_apply i] at this
    exact this.symm
  · have := h0 (S.u i) 0
    rw [show S.nb (S.u i) 0 = i from S.u.symm_apply_apply i] at this
    exact this.symm

/-- (D) the number of a corner -/
noncomputable def cidx : ℂ → Fin 4 := Function.invFun fun j => (s j).1

lemma cidx_s (j : Fin 4) : cidx (s j).1 = j := Function.leftInverse_invFun fst_injective j

/-- the vertex is respected by the gluing -/
lemma vc_step {v w : I × ℂ} (h : S.poly.CornerStep v w) :
    S.vc v.1 (cidx v.2) = S.vc w.1 (cidx w.2) := by
  obtain ⟨i, z⟩ := v
  obtain ⟨e, he, h1, rfl⟩ := h
  obtain ⟨j, rfl⟩ := mem_sides.1 he
  dsimp only at h1 ⊢
  rw [next_poly, shift_poly]
  rcases h1 with rfl | rfl
  · have e : (s j).1 + shd j = (s (j + 3)).1 := by
      fin_cases j <;> simp [s, shd, Complex.ext_iff]
    rw [e, cidx_s, cidx_s]
    fin_cases j <;> simp [vc, cb, cr, bs, nb, S.comm]
  · have e : (s j).2 + shd j = (s (j + 2)).1 := by
      fin_cases j <;> simp [s, shd, Complex.ext_iff]
    rw [e, ← s_succ, cidx_s, cidx_s]
    have h2 := S.comm (S.u.symm i)
    simp only [Equiv.apply_symm_apply] at h2
    fin_cases j <;> simp [vc, cb, cr, bs, nb, h2]

lemma vc_class {v w : I × ℂ} (h : w ∈ S.poly.cornerClass v) :
    S.vc v.1 (cidx v.2) = S.vc w.1 (cidx w.2) := by
  have h' : Relation.EqvGen S.poly.CornerStep v w := h
  clear h
  induction h' with
  | rel _ _ h => exact S.vc_step h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

lemma cornerSet_poly : S.poly.cornerSet = range cnr := by
  ext v
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨j, rfl⟩ := mem_sides.1 he
    rcases h with h | h
    · exact ⟨(v.1, j), Prod.ext rfl h.symm⟩
    · exact ⟨(v.1, finRotate 4 j), Prod.ext rfl ((s_succ j).trans h.symm)⟩
  · rintro ⟨w, rfl⟩
    exact ⟨s w.2, S.mem_poly _ _, Or.inl rfl⟩

lemma ncard_vertex : (S.poly.cornerClass '' S.poly.cornerSet).ncard = Nat.card V := by
  let g : V → Set (I × ℂ) := fun v => S.poly.cornerClass (cnr ((S.surj v).choose, 0))
  have hv : ∀ v, S.vc (S.surj v).choose 0 = v := fun v => (S.surj v).choose_spec
  have hg : Injective g := fun v v' h => by
    have h1 : cnr ((S.surj v').choose, 0) ∈ g v := by
      rw [h]; exact Relation.EqvGen.refl _
    have h2 := S.vc_class h1
    simp only [cnr, cidx_s] at h2
    rwa [hv, hv] at h2
  have hr : S.poly.cornerClass '' S.poly.cornerSet = range g := by
    rw [cornerSet_poly]
    ext C
    constructor
    · rintro ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
      exact ⟨S.vc i j, S.class_eq (hv _)⟩
    · rintro ⟨v, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
  rw [hr, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hg]

/-- **Euler's formula** -/
theorem hasGenus_poly [Fintype I] [Fintype V] {g : ℕ}
    (h : 2 * g + Fintype.card V = Fintype.card I + 2) : S.poly.HasGenus g := by
  unfold HasGenus
  rw [ncard_vertex]
  have h1 : Nat.card S.poly.Side = 4 * Fintype.card I := by
    rw [Nat.card_congr (Equiv.sigmaCongrRight fun i => (S.sideE i).symm)]
    simp [mul_comm]
  rw [h1, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

end SqSys

end Sat20
end RationalBilliards
