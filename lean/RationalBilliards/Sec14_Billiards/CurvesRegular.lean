/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.RectFold
import RationalBilliards.Sec14_Billiards.TrajectoriesAsCurves

/-!
# Translation surfaces and billiards satisfy the conditions for curves

`PolySystem.Regular` (`Sec14_Billiards/TrajectoriesAsCurves.lean`) for a translation surface and for
the billiard flow of
a polygonal domain without slits.
-/

open Set

namespace RationalBilliards

namespace PolySystem

variable {ι : Type*} {S : PolySystem ι}

lemma crossed_eq (hS : S.IsTranslationSurface) (b : State ι) {e : ℂ × ℂ}
    (he : e ∈ S.sides b.piece) :
    S.crossed b e = ⟨S.next b.piece e, b.pos + S.shift b.piece e, b.vel⟩ := by
  unfold crossed; rw [hS.lin_eq _ _ he]; rfl

/-- a translation surface is regular -/
theorem IsTranslationSurface.regular (hS : S.IsTranslationSurface) : S.Regular where
  inj b b' e e' he he' hp hp' h := by
    rw [crossed_eq hS b he, crossed_eq hS b' he'] at h
    obtain ⟨h1, h2, h3⟩ := State.mk.inj h
    have g1 := hS.glued_mem _ _ he
    have g2 := hS.glued_mem _ _ he'
    have p1 := mem_openSegment_glue (S := S) (i := b.piece) hp
    have p2 := mem_openSegment_glue (S := S) (i := b'.piece) hp'
    rw [← h2] at p2
    rw [← h1] at g2
    have h4 : (e.2 + S.shift b.piece e, e.1 + S.shift b.piece e) =
        (e'.2 + S.shift b'.piece e', e'.1 + S.shift b'.piece e') :=
      side_unique hS.wellFormed g1 g2 p1 p2
    have h5 : b.piece = b'.piece := by
      rw [← hS.next_next _ _ he, ← hS.next_next _ _ he', h4, h1]
    have h6 : S.shift b.piece e = S.shift b'.piece e' := by
      have a1 := hS.shift_glued _ _ he
      have a2 := hS.shift_glued _ _ he'
      rw [h4, h1, a2] at a1
      exact (neg_injective a1).symm
    rw [h6] at h2
    exact State.ext h5 (add_right_cancel h2) h3
  out b e he hp := by
    rw [crossed_eq hS b he]
    exact not_mem_piece_of_mem_segment hS.wellFormed (hS.glued_mem _ _ he)
      (openSegment_subset_segment ℝ _ _ (mem_openSegment_glue (S := S) (i := b.piece) hp))
  into a e he hT hv hp := by
    have h1 := (cross_isEntry hS hT he hp).hitTime_pos hS
    rwa [show S.crossed (a.fwd (S.hitTime a)) e = S.cross a e from
      crossed_eq hS (a.fwd (S.hitTime a)) he]

end PolySystem

namespace Table

variable {Q : Table}

/-- crossing a side of the table: the velocity is reflected -/
lemma billiard_crossed (b : State Unit) {e : ℂ × ℂ} (hp : b.pos ∈ openSegment ℝ e.1 e.2) :
    Q.billiard.crossed b e = ⟨(), b.pos, linRefl (e.2 - e.1) b.vel⟩ :=
  State.ext rfl (billiard_newPos (openSegment_subset_segment ℝ _ _ hp)) rfl

/-- the billiard flow is regular -/
theorem billiard_regular (hQ : Q.IsPolygonalDomain) (hL : Q.LeftOriented) :
    Q.billiard.Regular where
  inj b b' e e' he he' hp hp' h := by
    rw [billiard_crossed b hp, billiard_crossed b' hp'] at h
    obtain ⟨-, h2, h3⟩ := State.mk.inj h
    rw [← h2] at hp'
    obtain rfl := side_unique hQ he he' hp hp'
    exact State.ext rfl h2 ((linRefl _).injective h3)
  out b e he hp := by
    rw [billiard_crossed b hp]
    exact PolySystem.not_mem_piece_of_mem_segment hQ.billiard_wellFormed (i := ()) he
      (openSegment_subset_segment ℝ _ _ hp)
  into a e he hT hv hp := by
    have hS := Q.unfolding_isTranslationSurface' hQ hL
    obtain ⟨st', h1, h2⟩ := step_liftState hQ 1 a he hp
    have h3 : Q.billiard.step a = some (Q.billiard.crossed (a.fwd (Q.billiard.hitTime a)) e) :=
      PolySystem.step_eq hQ.billiard_wellFormed a (fun m hm => absurd hm (Finset.notMem_empty _))
        he hp
    rw [h1] at h3
    rw [← Option.some.inj h3, ← hitTime_liftState (1 * ⟨linRefl (e.2 - e.1), Q.linRefl_mem he⟩)]
    have hT' : 0 < Q.unfolding.hitTime (Q.liftState 1 a) := by rwa [hitTime_liftState]
    obtain ⟨-, e₂, he₂, hp₂⟩ := PolySystem.regularHit_of_step_eq_some h2
    have h4 := (PolySystem.cross_isEntry hS hT' he₂ hp₂).hitTime_pos hS
    have h5 : Q.unfolding.step (Q.liftState 1 a) =
        some (Q.unfolding.cross (Q.liftState 1 a) e₂) :=
      PolySystem.step_eq hS.wellFormed _ (fun m hm => absurd hm (Finset.notMem_empty _)) he₂ hp₂
    rw [h2] at h5
    rwa [Option.some.inj h5]

end Table

end RationalBilliards
