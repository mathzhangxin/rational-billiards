/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.Unfolding

/-!
# The unfolding intertwines the billiard flow and the straight-line flow

For `g ∈ G_Q`, the lift of a billiard state `(x, v)` to the copy `g` is the state
`(g, g x, g v)` of the unfolding. A billiard trajectory reflected in the side `e` continues in
the copy `g r_e`, so the boundary crossings of the two flows correspond, with the same lengths
(Section 14.3, step "Families and cylinders").
-/

open Set

namespace RationalBilliards

namespace Table

/-- The step of a flow when the side reached is unique. -/
lemma _root_.RationalBilliards.PolySystem.step_eq_of_unique {ι : Type*} (S : PolySystem ι)
    (st : State ι) (h : S.RegularHit st) (e : ℂ × ℂ)
    (huniq : ∀ e' ∈ S.sides st.piece, S.hitPoint st ∈ openSegment ℝ e'.1 e'.2 → e' = e) :
    S.step st = some ⟨S.next st.piece e, S.lin st.piece e (S.hitPoint st) + S.shift st.piece e,
      S.lin st.piece e st.vel⟩ := by
  unfold PolySystem.step
  rw [dif_pos h, huniq _ h.2.choose_spec.1 h.2.choose_spec.2]

variable (Q : Table)

/-- The lift of a billiard state to the copy `g` of the unfolding. -/
noncomputable def liftState (g : Q.reflGroup) (st : State Unit) : State Q.reflGroup :=
  ⟨g, (g : ℂ ≃ₗᵢ[ℝ] ℂ) st.pos, (g : ℂ ≃ₗᵢ[ℝ] ℂ) st.vel⟩

variable {Q}

lemma hitTime_liftState (g : Q.reflGroup) (st : State Unit) :
    Q.unfolding.hitTime (Q.liftState g st) = Q.billiard.hitTime st := by
  unfold PolySystem.hitTime
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, liftState, unfolding, billiard]
  rw [← map_smul, ← map_add, (g : ℂ ≃ₗᵢ[ℝ] ℂ).injective.mem_set_image]

lemma hitPoint_liftState (g : Q.reflGroup) (st : State Unit) :
    Q.unfolding.hitPoint (Q.liftState g st) = (g : ℂ ≃ₗᵢ[ℝ] ℂ) (Q.billiard.hitPoint st) := by
  unfold PolySystem.hitPoint
  rw [hitTime_liftState]
  show (g : ℂ ≃ₗᵢ[ℝ] ℂ) st.pos + _ • (g : ℂ ≃ₗᵢ[ℝ] ℂ) st.vel = _
  rw [← map_smul, ← map_add]

/-- A point lies in the open part of at most one side. -/
lemma side_unique (hQ : Q.IsPolygonalDomain) {e e' : ℂ × ℂ} (he : e ∈ Q.sides)
    (he' : e' ∈ Q.sides) {p : ℂ} (hp : p ∈ openSegment ℝ e.1 e.2)
    (hp' : p ∈ openSegment ℝ e'.1 e'.2) : e = e' := by
  by_contra hne
  exact Set.disjoint_left.1 (hQ.sides_disjoint e he e' he' hne) hp
    (openSegment_subset_segment ℝ _ _ hp')

lemma regularHit_liftState (g : Q.reflGroup) (st : State Unit) :
    Q.unfolding.RegularHit (Q.liftState g st) ↔ Q.billiard.RegularHit st := by
  constructor
  · rintro ⟨-, e₂, he₂, hp⟩
    have he₂' : e₂ ∈ Q.sides.image (orientSide g) := he₂
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he₂'
    rw [hitPoint_liftState, openSegment_orientSide,
      (g : ℂ ≃ₗᵢ[ℝ] ℂ).injective.mem_set_image] at hp
    exact ⟨fun m hm => by simp [billiard] at hm, e, he, hp⟩
  · rintro ⟨-, e, he, hp⟩
    refine ⟨fun m hm => by simp [unfolding, liftState] at hm, orientSide g e,
      Finset.mem_image.2 ⟨e, he, rfl⟩, ?_⟩
    rw [hitPoint_liftState, openSegment_orientSide]
    exact mem_image_of_mem _ hp

/-- A point of a side is fixed by the affine reflection in that side. -/
lemma linRefl_sub_of_mem_segment {e : ℂ × ℂ} {p : ℂ} (hp : p ∈ segment ℝ e.1 e.2) :
    linRefl (e.2 - e.1) (p - e.1) = p - e.1 := by
  rw [segment_eq_image'] at hp
  obtain ⟨t, -, rfl⟩ := hp
  rw [add_sub_cancel_left, map_smul, linRefl_self]

/-- The new position of the billiard after a regular hit is the hit point itself. -/
lemma billiard_newPos {e : ℂ × ℂ} {p : ℂ} (hp : p ∈ segment ℝ e.1 e.2) :
    linRefl (e.2 - e.1) p + (e.1 - linRefl (e.2 - e.1) e.1) = p := by
  have := linRefl_sub_of_mem_segment hp
  rw [map_sub] at this
  linear_combination this

/-- **One step of the flows.** If the billiard trajectory of `st` reaches the open part of the
side `e`, the lift of `st` to the copy `g` reaches the corresponding side of that copy and continues
in the copy `g r_e` as the lift of the reflected billiard state. -/
lemma step_liftState (hQ : Q.IsPolygonalDomain) (g : Q.reflGroup) (st : State Unit)
    {e : ℂ × ℂ} (he : e ∈ Q.sides) (hp : Q.billiard.hitPoint st ∈ openSegment ℝ e.1 e.2) :
    ∃ st', Q.billiard.step st = some st' ∧
      Q.unfolding.step (Q.liftState g st) =
        some (Q.liftState (g * ⟨linRefl (e.2 - e.1), Q.linRefl_mem he⟩) st') := by
  have hreg : Q.billiard.RegularHit st := by
    refine ⟨?_, e, he, hp⟩
    intro m hm; simp [billiard] at hm
  have hreg' := (regularHit_liftState g st).2 hreg
  have hpseg := openSegment_subset_segment ℝ _ _ hp
  refine ⟨_, Q.billiard.step_eq_of_unique st hreg e
    (fun e' he' hp' => side_unique hQ he' he hp' hp), ?_⟩
  rw [Q.unfolding.step_eq_of_unique _ hreg' (orientSide g e) ?_]
  · change some (State.mk (Q.unfolding.next g (orientSide g e)) _ _) = _
    rw [unfolding_next_orientSide Q g he]
    congr 1
    ext
    · rfl
    · change (Q.unfolding.hitPoint (Q.liftState g st)) + Q.unfolding.shift g (orientSide g e) = _
      rw [unfolding_shift_orientSide, hitPoint_liftState]
      have hlin : Q.billiard.lin st.piece e = linRefl (e.2 - e.1) := rfl
      have hsh : Q.billiard.shift st.piece e = e.1 - linRefl (e.2 - e.1) e.1 := rfl
      rw [hlin, hsh, billiard_newPos hpseg]
      show _ = (((g * ⟨linRefl (e.2 - e.1), Q.linRefl_mem he⟩ : Q.reflGroup)) :
        ℂ ≃ₗᵢ[ℝ] ℂ) (Q.billiard.hitPoint st)
      rw [Subgroup.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, ← map_add]
      congr 1
      have := linRefl_sub_of_mem_segment hpseg
      rw [map_sub] at this
      linear_combination -this
    · change (g : ℂ ≃ₗᵢ[ℝ] ℂ) st.vel = _
      have hlin : Q.billiard.lin st.piece e = linRefl (e.2 - e.1) := rfl
      rw [hlin]
      show _ = (((g * ⟨linRefl (e.2 - e.1), Q.linRefl_mem he⟩ : Q.reflGroup)) :
        ℂ ≃ₗᵢ[ℝ] ℂ) (linRefl (e.2 - e.1) st.vel)
      rw [Subgroup.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
      congr 1
      unfold linRefl; exact (Submodule.reflection_reflection _ _).symm
  · intro e₂ he₂ hp₂
    have he₂' : e₂ ∈ Q.sides.image (orientSide g) := he₂
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 he₂'
    rw [hitPoint_liftState, openSegment_orientSide,
      (g : ℂ ≃ₗᵢ[ℝ] ℂ).injective.mem_set_image] at hp₂
    rw [side_unique hQ he₀ he hp₂ hp]

/-- If the billiard trajectory stops, so does its lift. -/
lemma step_liftState_none (g : Q.reflGroup) (st : State Unit)
    (h : ¬ Q.billiard.RegularHit st) :
    Q.billiard.step st = none ∧ Q.unfolding.step (Q.liftState g st) = none := by
  constructor
  · unfold PolySystem.step; rw [dif_neg h]
  · unfold PolySystem.step; rw [dif_neg (mt (regularHit_liftState g st).1 h)]

lemma segLength_liftState (g : Q.reflGroup) (b : State Unit) :
    Q.unfolding.segLength (some (Q.liftState g b)) = Q.billiard.segLength (some b) := by
  simp only [PolySystem.segLength, Option.elim, hitTime_liftState]
  simp [liftState]

end Table

end RationalBilliards
