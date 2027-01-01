/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.UnfoldingFamilies

/-!
# Periodic families of a rational billiard and `G_Q`-orbits of cylinders of its unfolding

Section 14.3 of the paper, steps "Families and cylinders" and "Conclusion".

* `Table.projFamily` — the projection of cylinders of the unfolding (families of `X_Q`) to
  periodic families of the billiard; `Table.actFamily` — the action of `G_Q` on cylinders.
* `Table.projFamily_surjective`, `Table.exists_act_of_projFamily_eq` — the periodic families of
  `Q` are exactly the `G_Q`-orbits of cylinders of `X_Q` (valid in all directions).
* `Table.mem_familiesUpTo_iff_proj` — in generic directions primitive lengths agree.
* `Table.finite_nonGeneric` — only finitely many directions are not generic.
* `Table.unfolding_count` — the counting identity of Proposition 14.3, reduced to three inputs:
  finiteness of the number of cylinders of bounded length, freeness of the action of `G_Q` on
  generic cylinders, and finiteness of the set of cylinders in the exceptional directions.
-/

open Set

namespace RationalBilliards

/-- A map that respects the generating relations respects the generated equivalence relations. -/
lemma eqvGen_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → s (f a) (f b)) {a b : α} (hab : Relation.EqvGen r a b) :
    Relation.EqvGen s (f a) (f b) := by
  induction hab with
  | rel _ _ h' => exact .rel _ _ (h _ _ h')
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

namespace PolySystem

variable {ι : Type*} (S : PolySystem ι)

/-- The family of a periodic state. -/
def fam (a : S.periodicStates) : S.Family := Quotient.mk S.familySetoid a

lemma fam_eq_iff {a b : S.periodicStates} :
    S.fam a = S.fam b ↔ Relation.EqvGen S.FamilyStep a b :=
  ⟨fun h => Quotient.exact (s := S.familySetoid) h, fun h => Quotient.sound (s := S.familySetoid) h⟩

lemma exists_fam (F : S.Family) : ∃ a, S.fam a = F :=
  Quotient.inductionOn (s := S.familySetoid) F fun a => ⟨a, rfl⟩

lemma mem_familiesUpTo {L : ℝ} {F : S.Family} :
    F ∈ S.familiesUpTo L ↔ ∀ a : S.periodicStates, S.fam a = F → S.primLength a ≤ L := Iff.rfl

lemma vel_ne_zero (a : S.periodicStates) : a.1.vel ≠ 0 := by
  intro h
  have := a.2.2.2.1
  rw [h, norm_zero] at this
  exact zero_ne_one this

end PolySystem

namespace Table

variable {Q : Table}

/-! ### Periodic states -/

lemma mem_proj (hQ : Q.IsPolygonalDomain) {A : State Q.reflGroup}
    (hA : A ∈ Q.unfolding.periodicStates) : proj A ∈ Q.billiard.periodicStates := by
  obtain ⟨hpos, -, hvel, n, hn⟩ := hA
  have hpos' : A.pos ∈ (A.piece : ℂ ≃ₗᵢ[ℝ] ℂ) '' Q.carrier := hpos
  obtain ⟨x, hx, hxe⟩ := hpos'
  refine ⟨?_, ?_, ?_, n, isPeriodicWith_proj hQ hn⟩
  · show (A.piece : ℂ ≃ₗᵢ[ℝ] ℂ).symm A.pos ∈ Q.carrier
    rw [← hxe, LinearIsometryEquiv.symm_apply_apply]
    exact hx
  · show (proj A).pos ∉ (∅ : Finset ℂ)
    simp
  · show ‖(A.piece : ℂ ≃ₗᵢ[ℝ] ℂ).symm A.vel‖ = 1
    rw [LinearIsometryEquiv.norm_map]
    exact hvel

lemma mem_lift (hQ : Q.IsPolygonalDomain) (hrat : Q.IsRational) (g : Q.reflGroup)
    {b : State Unit} (hb : b ∈ Q.billiard.periodicStates) :
    Q.liftState g b ∈ Q.unfolding.periodicStates := by
  obtain ⟨hpos, -, hvel, hper⟩ := hb
  refine ⟨?_, ?_, ?_, isPeriodic_lift hQ hrat g hper⟩
  · show (g : ℂ ≃ₗᵢ[ℝ] ℂ) b.pos ∈ (g : ℂ ≃ₗᵢ[ℝ] ℂ) '' Q.carrier
    exact mem_image_of_mem _ hpos
  · show (Q.liftState g b).pos ∉ (∅ : Finset ℂ)
    simp
  · show ‖(g : ℂ ≃ₗᵢ[ℝ] ℂ) b.vel‖ = 1
    rw [LinearIsometryEquiv.norm_map]
    exact hvel

lemma mem_act (hQ : Q.IsPolygonalDomain) (hrat : Q.IsRational) (c : Q.reflGroup)
    {A : State Q.reflGroup} (hA : A ∈ Q.unfolding.periodicStates) :
    act c A ∈ Q.unfolding.periodicStates := by
  rw [act_eq]
  exact mem_lift hQ hrat _ (mem_proj hQ hA)

/-! ### The generating relations under projection, lift and the action -/

lemma sameTrajectory_proj (hQ : Q.IsPolygonalDomain) {A B : State Q.reflGroup}
    (h : Q.unfolding.SameTrajectory A B) : Q.billiard.SameTrajectory (proj A) (proj B) := by
  obtain ⟨g, a, rfl⟩ : ∃ g a, A = Q.liftState g a := ⟨A.piece, proj A, (liftState_proj A).symm⟩
  obtain ⟨k, hk, c, hc, hpiece, hvel, s, hs0, hs1, hpos⟩ := h
  rw [orbit_lift hQ] at hc
  rcases hb : Q.billiard.orbit a k with _ | c0
  · rw [hb] at hc; cases hc
  · rw [hb, Option.map_some] at hc
    obtain rfl := Option.some.inj hc
    have hB : B = Q.liftState (g * Q.word a k) ⟨(), c0.pos + s • c0.vel, c0.vel⟩ := by
      refine State.ext hpiece ?_ ?_
      · rw [hpos]
        show ((g * Q.word a k : Q.reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) c0.pos +
          s • ((g * Q.word a k : Q.reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) c0.vel =
          ((g * Q.word a k : Q.reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) (c0.pos + s • c0.vel)
        rw [map_add, map_smul]
      · rw [hvel]; rfl
    rw [hB, proj_liftState, proj_liftState]
    exact ⟨k, hk, c0, hb, rfl, rfl, s, hs0, by rwa [hitTime_liftState] at hs1, rfl⟩

lemma transverse_proj (hQ : Q.IsPolygonalDomain) {A B : State Q.reflGroup}
    (h : Q.unfolding.Transverse A B) : Q.billiard.Transverse (proj A) (proj B) := by
  obtain ⟨hpiece, hvel, hseg, hper⟩ := h
  have hsegeq : segment ℝ (proj A).pos (proj B).pos =
      (A.piece : ℂ ≃ₗᵢ[ℝ] ℂ).symm '' segment ℝ A.pos B.pos := by
    rw [image_segment_liso]
    show segment ℝ ((A.piece : ℂ ≃ₗᵢ[ℝ] ℂ).symm A.pos) ((B.piece : ℂ ≃ₗᵢ[ℝ] ℂ).symm B.pos) = _
    rw [hpiece]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · show (B.piece : ℂ ≃ₗᵢ[ℝ] ℂ).symm B.vel = (A.piece : ℂ ≃ₗᵢ[ℝ] ℂ).symm A.vel
    rw [hpiece, hvel]
  · rw [hsegeq]
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ (A.piece : ℂ ≃ₗᵢ[ℝ] ℂ) '' Q.carrier := hseg hy
    obtain ⟨x, hx, hxe⟩ := hy'
    show (A.piece : ℂ ≃ₗᵢ[ℝ] ℂ).symm y ∈ Q.carrier
    rw [← hxe, LinearIsometryEquiv.symm_apply_apply]
    exact hx
  · rw [hsegeq]
    rintro _ ⟨y, hy, rfl⟩
    exact mem_proj hQ (hper y hy)

lemma reversal_proj {A B : State Q.reflGroup} (h : PolySystem.Reversal A B) :
    PolySystem.Reversal (proj A) (proj B) := by
  have h' : B = ⟨A.piece, A.pos, -A.vel⟩ := h
  subst h'
  unfold PolySystem.Reversal
  refine State.ext rfl rfl ?_
  show (A.piece : ℂ ≃ₗᵢ[ℝ] ℂ).symm (-A.vel) = -((A.piece : ℂ ≃ₗᵢ[ℝ] ℂ).symm A.vel)
  rw [map_neg]

lemma sameTrajectory_lift (hQ : Q.IsPolygonalDomain) (g : Q.reflGroup) {a b : State Unit}
    (h : Q.billiard.SameTrajectory a b) :
    ∃ g' : Q.reflGroup, Q.unfolding.SameTrajectory (Q.liftState g a) (Q.liftState g' b) := by
  obtain ⟨k, hk, c, hc, -, hvel, s, hs0, hs1, hpos⟩ := h
  refine ⟨g * Q.word a k, k, hk, Q.liftState (g * Q.word a k) c, ?_, rfl, ?_, s, hs0, ?_, ?_⟩
  · rw [orbit_lift hQ, hc, Option.map_some]
  · show ((g * Q.word a k : Q.reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) b.vel =
      ((g * Q.word a k : Q.reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) c.vel
    rw [hvel]
  · rwa [hitTime_liftState]
  · show ((g * Q.word a k : Q.reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) b.pos =
      ((g * Q.word a k : Q.reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) c.pos +
        s • ((g * Q.word a k : Q.reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) c.vel
    rw [hpos, map_add, map_smul]

lemma transverse_lift (hQ : Q.IsPolygonalDomain) (hrat : Q.IsRational) (g : Q.reflGroup)
    {a b : State Unit} (h : Q.billiard.Transverse a b) :
    Q.unfolding.Transverse (Q.liftState g a) (Q.liftState g b) := by
  obtain ⟨-, hvel, hseg, hper⟩ := h
  have hsegeq : segment ℝ (Q.liftState g a).pos (Q.liftState g b).pos =
      (g : ℂ ≃ₗᵢ[ℝ] ℂ) '' segment ℝ a.pos b.pos := (image_segment_liso _ _ _).symm
  refine ⟨rfl, ?_, ?_, ?_⟩
  · show (g : ℂ ≃ₗᵢ[ℝ] ℂ) b.vel = (g : ℂ ≃ₗᵢ[ℝ] ℂ) a.vel
    rw [hvel]
  · rw [hsegeq]
    rintro _ ⟨y, hy, rfl⟩
    show (g : ℂ ≃ₗᵢ[ℝ] ℂ) y ∈ (g : ℂ ≃ₗᵢ[ℝ] ℂ) '' Q.carrier
    exact mem_image_of_mem _ (hseg hy)
  · rw [hsegeq]
    rintro _ ⟨y, hy, rfl⟩
    exact mem_lift hQ hrat g (hper y hy)

lemma reversal_lift (g : Q.reflGroup) {a b : State Unit} (h : PolySystem.Reversal a b) :
    PolySystem.Reversal (Q.liftState g a) (Q.liftState g b) := by
  have h' : b = ⟨a.piece, a.pos, -a.vel⟩ := h
  subst h'
  unfold PolySystem.Reversal
  refine State.ext rfl rfl ?_
  show (g : ℂ ≃ₗᵢ[ℝ] ℂ) (-a.vel) = -((g : ℂ ≃ₗᵢ[ℝ] ℂ) a.vel)
  rw [map_neg]

lemma sameTrajectory_act (hQ : Q.IsPolygonalDomain) (c : Q.reflGroup) {A B : State Q.reflGroup}
    (h : Q.unfolding.SameTrajectory A B) : Q.unfolding.SameTrajectory (act c A) (act c B) := by
  obtain ⟨k, hk, d, hd, hpiece, hvel, s, hs0, hs1, hpos⟩ := h
  refine ⟨k, hk, act c d, ?_, ?_, ?_, s, hs0, ?_, ?_⟩
  · rw [orbit_act hQ, hd, Option.map_some]
  · show c * B.piece = c * d.piece
    rw [hpiece]
  · show (c : ℂ ≃ₗᵢ[ℝ] ℂ) B.vel = (c : ℂ ≃ₗᵢ[ℝ] ℂ) d.vel
    rw [hvel]
  · rwa [hitTime_act]
  · show (c : ℂ ≃ₗᵢ[ℝ] ℂ) B.pos = (c : ℂ ≃ₗᵢ[ℝ] ℂ) d.pos + s • (c : ℂ ≃ₗᵢ[ℝ] ℂ) d.vel
    rw [hpos, map_add, map_smul]

lemma transverse_act (hQ : Q.IsPolygonalDomain) (hrat : Q.IsRational) (c : Q.reflGroup)
    {A B : State Q.reflGroup} (h : Q.unfolding.Transverse A B) :
    Q.unfolding.Transverse (act c A) (act c B) := by
  have hp : B.piece = A.piece := h.1
  have := transverse_lift hQ hrat (c * A.piece) (transverse_proj hQ h)
  rw [act_eq, act_eq, hp]
  exact this

lemma reversal_act (c : Q.reflGroup) {A B : State Q.reflGroup} (h : PolySystem.Reversal A B) :
    PolySystem.Reversal (act c A) (act c B) := by
  have h' : B = ⟨A.piece, A.pos, -A.vel⟩ := h
  subst h'
  unfold PolySystem.Reversal
  refine State.ext rfl rfl ?_
  show (c : ℂ ≃ₗᵢ[ℝ] ℂ) (-A.vel) = -((c : ℂ ≃ₗᵢ[ℝ] ℂ) A.vel)
  rw [map_neg]

/-! ### Maps of periodic states -/

/-- The projection of periodic states of the unfolding to periodic states of the billiard. -/
noncomputable def projPS (hQ : Q.IsPolygonalDomain) (A : Q.unfolding.periodicStates) :
    Q.billiard.periodicStates := ⟨proj A.1, mem_proj hQ A.2⟩

/-- The lift of a periodic billiard state to the copy `g`. -/
noncomputable def liftPS (hQ : Q.IsPolygonalDomain) (hrat : Q.IsRational) (g : Q.reflGroup)
    (b : Q.billiard.periodicStates) : Q.unfolding.periodicStates :=
  ⟨Q.liftState g b.1, mem_lift hQ hrat g b.2⟩

/-- The action of `G_Q` on periodic states of the unfolding. -/
noncomputable def actPS (hQ : Q.IsPolygonalDomain) (hrat : Q.IsRational) (c : Q.reflGroup)
    (A : Q.unfolding.periodicStates) : Q.unfolding.periodicStates :=
  ⟨act c A.1, mem_act hQ hrat c A.2⟩

section

variable (hQ : Q.IsPolygonalDomain) (hrat : Q.IsRational)

lemma actPS_liftPS (c g : Q.reflGroup) (b : Q.billiard.periodicStates) :
    actPS hQ hrat c (liftPS hQ hrat g b) = liftPS hQ hrat (c * g) b :=
  Subtype.ext (act_liftState c g b.1)

lemma liftPS_projPS (A : Q.unfolding.periodicStates) :
    liftPS hQ hrat A.1.piece (projPS hQ A) = A := Subtype.ext (liftState_proj A.1)

lemma projPS_liftPS (g : Q.reflGroup) (b : Q.billiard.periodicStates) :
    projPS hQ (liftPS hQ hrat g b) = b := Subtype.ext (proj_liftState g b.1)

lemma projPS_actPS (c : Q.reflGroup) (A : Q.unfolding.periodicStates) :
    projPS hQ (actPS hQ hrat c A) = projPS hQ A := Subtype.ext (proj_act c A.1)

lemma actPS_mul (c d : Q.reflGroup) (A : Q.unfolding.periodicStates) :
    actPS hQ hrat c (actPS hQ hrat d A) = actPS hQ hrat (c * d) A :=
  Subtype.ext (act_mul c d A.1)

lemma actPS_one (A : Q.unfolding.periodicStates) : actPS hQ hrat 1 A = A :=
  Subtype.ext (act_one A.1)

lemma actPS_eq_liftPS (c : Q.reflGroup) (A : Q.unfolding.periodicStates) :
    actPS hQ hrat c A = liftPS hQ hrat (c * A.1.piece) (projPS hQ A) :=
  Subtype.ext (act_eq c A.1)

lemma familyStep_proj {A B : Q.unfolding.periodicStates} (h : Q.unfolding.FamilyStep A B) :
    Q.billiard.FamilyStep (projPS hQ A) (projPS hQ B) := by
  rcases h with h | h | h
  · exact Or.inl (sameTrajectory_proj hQ h)
  · exact Or.inr (Or.inl (transverse_proj hQ h))
  · exact Or.inr (Or.inr (reversal_proj h))

lemma familyStep_act (c : Q.reflGroup) {A B : Q.unfolding.periodicStates}
    (h : Q.unfolding.FamilyStep A B) :
    Q.unfolding.FamilyStep (actPS hQ hrat c A) (actPS hQ hrat c B) := by
  rcases h with h | h | h
  · exact Or.inl (sameTrajectory_act hQ c h)
  · exact Or.inr (Or.inl (transverse_act hQ hrat c h))
  · exact Or.inr (Or.inr (reversal_act c h))

lemma eqvGen_proj {A B : Q.unfolding.periodicStates}
    (h : Relation.EqvGen Q.unfolding.FamilyStep A B) :
    Relation.EqvGen Q.billiard.FamilyStep (projPS hQ A) (projPS hQ B) :=
  eqvGen_map (projPS hQ) (fun _ _ h' => familyStep_proj hQ h') h

lemma eqvGen_act (c : Q.reflGroup) {A B : Q.unfolding.periodicStates}
    (h : Relation.EqvGen Q.unfolding.FamilyStep A B) :
    Relation.EqvGen Q.unfolding.FamilyStep (actPS hQ hrat c A) (actPS hQ hrat c B) :=
  eqvGen_map (actPS hQ hrat c) (fun _ _ h' => familyStep_act hQ hrat c h') h

/-- **Lifting families.** If two periodic billiard states are in the same family, then every lift
of the first is in the same cylinder as some lift of the second. -/
lemma lift_eqvGen {a b : Q.billiard.periodicStates}
    (h : Relation.EqvGen Q.billiard.FamilyStep a b) :
    ∀ g : Q.reflGroup, ∃ g' : Q.reflGroup,
      Relation.EqvGen Q.unfolding.FamilyStep (liftPS hQ hrat g a) (liftPS hQ hrat g' b) := by
  induction h with
  | rel a b hab =>
    intro g
    rcases hab with h1 | h1 | h1
    · obtain ⟨g', hg'⟩ := sameTrajectory_lift hQ g h1
      exact ⟨g', .rel _ _ (Or.inl hg')⟩
    · exact ⟨g, .rel _ _ (Or.inr (Or.inl (transverse_lift hQ hrat g h1)))⟩
    · exact ⟨g, .rel _ _ (Or.inr (Or.inr (reversal_lift g h1)))⟩
  | refl a => exact fun g => ⟨g, .refl _⟩
  | symm a b _ ih =>
    intro g
    obtain ⟨g', hg'⟩ := ih 1
    refine ⟨g * g'⁻¹, ?_⟩
    have := eqvGen_act hQ hrat (g * g'⁻¹) hg'
    rw [actPS_liftPS, actPS_liftPS, mul_one, inv_mul_cancel_right] at this
    exact .symm _ _ this
  | trans a b c _ _ ih1 ih2 =>
    intro g
    obtain ⟨g1, h1⟩ := ih1 g
    obtain ⟨g2, h2⟩ := ih2 g1
    exact ⟨g2, .trans _ _ _ h1 h2⟩

/-! ### Families -/

/-- The projection of cylinders of the unfolding to periodic families of the billiard. -/
noncomputable def projFamily : Q.unfolding.Family → Q.billiard.Family :=
  Quot.map (projPS hQ) fun _ _ h => eqvGen_proj hQ h

/-- The action of `G_Q` on the cylinders of the unfolding. -/
noncomputable def actFamily (c : Q.reflGroup) : Q.unfolding.Family → Q.unfolding.Family :=
  Quot.map (actPS hQ hrat c) fun _ _ h => eqvGen_act hQ hrat c h

lemma projFamily_fam (A : Q.unfolding.periodicStates) :
    projFamily hQ (Q.unfolding.fam A) = Q.billiard.fam (projPS hQ A) := rfl

lemma actFamily_fam (c : Q.reflGroup) (A : Q.unfolding.periodicStates) :
    actFamily hQ hrat c (Q.unfolding.fam A) = Q.unfolding.fam (actPS hQ hrat c A) := rfl

lemma projFamily_actFamily (c : Q.reflGroup) (F : Q.unfolding.Family) :
    projFamily hQ (actFamily hQ hrat c F) = projFamily hQ F := by
  obtain ⟨A, rfl⟩ := Q.unfolding.exists_fam F
  rw [actFamily_fam, projFamily_fam, projFamily_fam, projPS_actPS]

lemma actFamily_mul (c d : Q.reflGroup) (F : Q.unfolding.Family) :
    actFamily hQ hrat c (actFamily hQ hrat d F) = actFamily hQ hrat (c * d) F := by
  obtain ⟨A, rfl⟩ := Q.unfolding.exists_fam F
  rw [actFamily_fam, actFamily_fam, actFamily_fam, actPS_mul]

lemma actFamily_one (F : Q.unfolding.Family) : actFamily hQ hrat 1 F = F := by
  obtain ⟨A, rfl⟩ := Q.unfolding.exists_fam F
  rw [actFamily_fam, actPS_one]

include hrat in
/-- Every periodic family of the billiard is the projection of a cylinder of the unfolding. -/
theorem projFamily_surjective : Function.Surjective (projFamily hQ) := by
  intro F
  obtain ⟨b, rfl⟩ := Q.billiard.exists_fam F
  exact ⟨Q.unfolding.fam (liftPS hQ hrat 1 b), by rw [projFamily_fam, projPS_liftPS]⟩

/-- Two cylinders of the unfolding with the same projection differ by an element of `G_Q`. -/
theorem exists_act_of_projFamily_eq {F F' : Q.unfolding.Family}
    (h : projFamily hQ F = projFamily hQ F') :
    ∃ c : Q.reflGroup, actFamily hQ hrat c F' = F := by
  obtain ⟨A, rfl⟩ := Q.unfolding.exists_fam F
  obtain ⟨A', rfl⟩ := Q.unfolding.exists_fam F'
  rw [projFamily_fam, projFamily_fam, PolySystem.fam_eq_iff] at h
  obtain ⟨g', hg'⟩ := lift_eqvGen hQ hrat h A.1.piece
  rw [liftPS_projPS] at hg'
  refine ⟨g' * A'.1.piece⁻¹, ?_⟩
  rw [actFamily_fam, PolySystem.fam_eq_iff, actPS_eq_liftPS, inv_mul_cancel_right]
  exact .symm _ _ hg'

end

/-! ### Generic directions -/

lemma isGeneric_neg_iff {v : ℂ} : Q.IsGeneric (-v) ↔ Q.IsGeneric v :=
  ⟨fun h => by simpa using h.neg, fun h => h.neg⟩

lemma isGeneric_smul_iff (c : Q.reflGroup) {v : ℂ} :
    Q.IsGeneric ((c : ℂ ≃ₗᵢ[ℝ] ℂ) v) ↔ Q.IsGeneric v :=
  ⟨fun h => h.of_smul c, fun h => h.smul c⟩

/-- All members of a cylinder of the unfolding have the same velocity up to sign. -/
lemma vel_of_eqvGen {A B : Q.unfolding.periodicStates}
    (h : Relation.EqvGen Q.unfolding.FamilyStep A B) :
    B.1.vel = A.1.vel ∨ B.1.vel = -A.1.vel := by
  induction h with
  | rel A B h =>
    rcases h with h | h | h
    · obtain ⟨k, -, c, hc, -, hvel, -⟩ := h
      left; rw [hvel, unfolding_orbit_vel hc]
    · left; exact h.2.1
    · right
      have h' : B.1 = ⟨A.1.piece, A.1.pos, -A.1.vel⟩ := h
      rw [h']
  | refl A => left; rfl
  | symm A B _ ih =>
    rcases ih with h | h
    · left; exact h.symm
    · right; rw [h, neg_neg]
  | trans A B C _ _ ih1 ih2 =>
    rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
    · left; rw [h2, h1]
    · right; rw [h2, h1]
    · right; rw [h2, h1]
    · left; rw [h2, h1, neg_neg]

lemma isGeneric_of_eqvGen_unfolding {A B : Q.unfolding.periodicStates}
    (h : Relation.EqvGen Q.unfolding.FamilyStep A B) :
    Q.IsGeneric A.1.vel ↔ Q.IsGeneric B.1.vel := by
  rcases vel_of_eqvGen h with h1 | h1
  · rw [h1]
  · rw [h1, isGeneric_neg_iff]

lemma isGeneric_of_eqvGen_billiard (hQ : Q.IsPolygonalDomain) {a b : Q.billiard.periodicStates}
    (h : Relation.EqvGen Q.billiard.FamilyStep a b) :
    Q.IsGeneric a.1.vel ↔ Q.IsGeneric b.1.vel := by
  induction h with
  | rel a b h =>
    rcases h with h | h | h
    · obtain ⟨k, -, c, hc, -, hvel, -⟩ := h
      rw [hvel, ← word_vel hQ hc, isGeneric_smul_iff]
    · rw [h.2.1]
    · have h' : b.1 = ⟨a.1.piece, a.1.pos, -a.1.vel⟩ := h
      rw [h', isGeneric_neg_iff]
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- A cylinder of the unfolding is *generic* if its direction is generic. -/
def XGeneric (F : Q.unfolding.Family) : Prop :=
  Quot.liftOn F (fun A => Q.IsGeneric A.1.vel)
    fun _ _ h => propext (isGeneric_of_eqvGen_unfolding h)

/-- A periodic family of the billiard is *generic* if its directions are generic. -/
def BGeneric (hQ : Q.IsPolygonalDomain) (F : Q.billiard.Family) : Prop :=
  Quot.liftOn F (fun a => Q.IsGeneric a.1.vel)
    fun _ _ h => propext (isGeneric_of_eqvGen_billiard hQ h)

lemma xGeneric_fam (A : Q.unfolding.periodicStates) :
    XGeneric (Q.unfolding.fam A) ↔ Q.IsGeneric A.1.vel := Iff.rfl

lemma bGeneric_fam (hQ : Q.IsPolygonalDomain) (a : Q.billiard.periodicStates) :
    BGeneric hQ (Q.billiard.fam a) ↔ Q.IsGeneric a.1.vel := Iff.rfl

section

variable (hQ : Q.IsPolygonalDomain) (hrat : Q.IsRational)
include hQ hrat

omit hQ hrat in
lemma isGeneric_proj (A : State Q.reflGroup) : Q.IsGeneric (proj A).vel ↔ Q.IsGeneric A.vel := by
  have h : (A.piece : ℂ ≃ₗᵢ[ℝ] ℂ) (proj A).vel = A.vel := by simp [proj]
  rw [← h, isGeneric_smul_iff]

omit hrat in
lemma bGeneric_projFamily (F : Q.unfolding.Family) :
    BGeneric hQ (projFamily hQ F) ↔ XGeneric F := by
  obtain ⟨A, rfl⟩ := Q.unfolding.exists_fam F
  rw [projFamily_fam, bGeneric_fam, xGeneric_fam]
  exact isGeneric_proj A.1

lemma xGeneric_actFamily (c : Q.reflGroup) (F : Q.unfolding.Family) :
    XGeneric (actFamily hQ hrat c F) ↔ XGeneric F := by
  obtain ⟨A, rfl⟩ := Q.unfolding.exists_fam F
  rw [actFamily_fam, xGeneric_fam, xGeneric_fam]
  exact isGeneric_smul_iff c

omit hrat in
/-- In a generic direction a periodic state of the unfolding and its projection have the same
primitive length. -/
lemma primLength_eq_proj (A : Q.unfolding.periodicStates) (hg : Q.IsGeneric A.1.vel) :
    Q.unfolding.primLength A.1 = Q.billiard.primLength (proj A.1) := by
  have h := primLength_lift hQ A.1.piece ((isGeneric_proj A.1).2 hg)
    (Q.billiard.vel_ne_zero (projPS hQ A))
  rwa [liftState_proj] at h

/-- **Lengths.** A generic cylinder of the unfolding has primitive length at most `R` exactly when
its projection has. -/
lemma mem_familiesUpTo_iff_proj {F : Q.unfolding.Family} (hF : XGeneric F) (R : ℝ) :
    F ∈ Q.unfolding.familiesUpTo R ↔ projFamily hQ F ∈ Q.billiard.familiesUpTo R := by
  rw [PolySystem.mem_familiesUpTo, PolySystem.mem_familiesUpTo]
  constructor
  · intro h b hb
    have hbg : Q.IsGeneric b.1.vel := by
      have h1 : BGeneric hQ (projFamily hQ F) := (bGeneric_projFamily hQ F).2 hF
      rw [← hb] at h1
      exact h1
    obtain ⟨c, hc⟩ := exists_act_of_projFamily_eq hQ hrat (F := F)
      (F' := Q.unfolding.fam (liftPS hQ hrat 1 b))
      (by rw [projFamily_fam, projPS_liftPS, hb])
    rw [actFamily_fam, actPS_liftPS] at hc
    have h2 := h _ hc
    have h3 : Q.unfolding.primLength (Q.liftState (c * 1) b.1) = Q.billiard.primLength b.1 :=
      primLength_lift hQ _ hbg (Q.billiard.vel_ne_zero b)
    rw [← h3]
    exact h2
  · intro h A hA
    have hAg : Q.IsGeneric A.1.vel := by
      rw [← hA] at hF
      exact hF
    rw [primLength_eq_proj hQ A hAg]
    exact h (projPS hQ A) (by rw [← hA, projFamily_fam])

end

/-! ### Only finitely many directions are not generic -/

/-- A real-linear map of `ℂ` that multiplies two independent vectors by `ε` is `ε`. -/
lemma liso_eq_smul_of_two {h : ℂ ≃ₗᵢ[ℝ] ℂ} {ε : ℝ} {v u : ℂ} (hv0 : v ≠ 0) (hu : u.im ≠ 0)
    (hv : h v = ε • v) (hw : h (u * v) = ε • (u * v)) (z : ℂ) : h z = ε • z := by
  have key : z / v = (((z / v).re - (z / v).im / u.im * u.re : ℝ) : ℂ) +
      (((z / v).im / u.im : ℝ) : ℂ) * u := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im]
      ring
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re]
      rw [div_mul_cancel₀ _ hu]
      ring
  obtain ⟨α, β, hz⟩ : ∃ α β : ℝ, z = α • v + β • (u * v) := by
    refine ⟨(z / v).re - (z / v).im / u.im * u.re, (z / v).im / u.im, ?_⟩
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, ← key,
      div_mul_cancel₀ _ hv0]
  rw [hz, map_add, map_smul, map_smul, hv, hw]
  simp only [Complex.real_smul]
  ring

/-- A linear isometry of `ℂ` other than `ε` multiplies only finitely many unit vectors by `ε`. -/
lemma finite_unit_eigen (h : ℂ ≃ₗᵢ[ℝ] ℂ) (ε : ℝ) (hne : ¬ ∀ z, h z = ε • z) :
    {v : ℂ | ‖v‖ = 1 ∧ h v = ε • v}.Finite := by
  by_cases hS : ∃ v : ℂ, ‖v‖ = 1 ∧ h v = ε • v
  · obtain ⟨v, hv1, hv⟩ := hS
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv1
    refine (Set.toFinite {v, -v}).subset ?_
    rintro w ⟨hw1, hw⟩
    by_contra hcon
    apply hne
    have hwv : w / v * v = w := div_mul_cancel₀ _ hv0
    refine liso_eq_smul_of_two hv0 (u := w / v) ?_ hv (by rw [hwv]; exact hw)
    intro him
    apply hcon
    have hn : ‖w / v‖ = 1 := by rw [norm_div, hw1, hv1, div_one]
    have hre : w / v = (((w / v).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [him]
    have habs : |(w / v).re| = 1 := by
      have h2 : ‖(((w / v).re : ℝ) : ℂ)‖ = 1 := by rw [← hre]; exact hn
      rwa [Complex.norm_real, Real.norm_eq_abs] at h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 habs with h1 | h1
    · left
      rw [← hwv, hre, h1]
      simp
    · right
      rw [← hwv, hre, h1]
      simp
  · exact Set.finite_empty.subset fun w hw => (hS ⟨w, hw⟩).elim

/-- Only finitely many unit vectors are not generic (Section 14.3: "the finitely many lines fixed
as unoriented lines by some reflection in `G_Q`"). -/
lemma finite_nonGeneric (hrat : Q.IsRational) : {v : ℂ | ‖v‖ = 1 ∧ ¬ Q.IsGeneric v}.Finite := by
  have hfin : ∀ h ∈ (Q.reflGroup : Set (ℂ ≃ₗᵢ[ℝ] ℂ)),
      ({v : ℂ | ‖v‖ = 1 ∧ (h v = v ∨ h v = -v) ∧
        ¬ ((∀ z, h z = z) ∨ (∀ z, h z = -z))}).Finite := by
    intro h _
    by_cases h1 : ∀ z, h z = z
    · exact Set.finite_empty.subset fun v hv => hv.2.2 (Or.inl h1)
    by_cases h2 : ∀ z, h z = -z
    · exact Set.finite_empty.subset fun v hv => hv.2.2 (Or.inr h2)
    refine ((finite_unit_eigen h 1 (by simpa using h1)).union
      (finite_unit_eigen h (-1) (by simpa using h2))).subset ?_
    rintro v ⟨hv1, hv | hv, -⟩
    · exact Or.inl ⟨hv1, by simpa using hv⟩
    · exact Or.inr ⟨hv1, by simpa using hv⟩
  refine (Set.Finite.biUnion hrat hfin).subset ?_
  rintro v ⟨hv1, hv⟩
  by_contra hcon
  apply hv
  intro h hh hfix
  by_contra hne
  exact hcon (Set.mem_biUnion (show h ∈ (Q.reflGroup : Set (ℂ ≃ₗᵢ[ℝ] ℂ)) from hh)
    ⟨hv1, hfix, hne⟩)

/-! ### The counting identity -/

section

variable (hQ : Q.IsPolygonalDomain) (hrat : Q.IsRational)
include hQ hrat

omit hQ in
/-- The exceptional cylinders are finite in number as soon as each direction carries finitely
many cylinders. -/
theorem finite_nonGeneric_families
    (H2 : ∀ v : ℂ, {F : Q.unfolding.Family |
      ∃ A : Q.unfolding.periodicStates, Q.unfolding.fam A = F ∧ A.1.vel = v}.Finite) :
    {F : Q.unfolding.Family | ¬ XGeneric F}.Finite := by
  refine (Set.Finite.biUnion (finite_nonGeneric hrat) fun v _ => H2 v).subset ?_
  intro F hF
  obtain ⟨A, rfl⟩ := Q.unfolding.exists_fam F
  exact Set.mem_biUnion (show A.1.vel ∈ {v : ℂ | ‖v‖ = 1 ∧ ¬ Q.IsGeneric v} from
    ⟨A.2.2.2.1, hF⟩) ⟨A, rfl, rfl⟩

/-- The action of `G_Q` on generic cylinders is free as soon as `-1` fixes no generic cylinder. -/
theorem free_of_neg
    (H1 : ∀ A : Q.unfolding.periodicStates, Q.IsGeneric A.1.vel → ∀ c : Q.reflGroup,
      (∀ z, (c : ℂ ≃ₗᵢ[ℝ] ℂ) z = -z) →
      ¬ Relation.EqvGen Q.unfolding.FamilyStep (actPS hQ hrat c A) A)
    (F : Q.unfolding.Family) (hF : XGeneric F) (c : Q.reflGroup)
    (hc : actFamily hQ hrat c F = F) : c = 1 := by
  obtain ⟨A, rfl⟩ := Q.unfolding.exists_fam F
  rw [actFamily_fam, PolySystem.fam_eq_iff] at hc
  have hvel : (c : ℂ ≃ₗᵢ[ℝ] ℂ) A.1.vel = A.1.vel ∨ (c : ℂ ≃ₗᵢ[ℝ] ℂ) A.1.vel = -A.1.vel := by
    rcases vel_of_eqvGen hc with h | h
    · left; exact h.symm
    · right
      have h' : A.1.vel = -((c : ℂ ≃ₗᵢ[ℝ] ℂ) A.1.vel) := h
      exact (neg_eq_iff_eq_neg.2 h').symm
  rcases hF c c.2 hvel with h | h
  · ext z
    exact h z
  · exact absurd hc (H1 A hF c h)

/-- **The counting identity of Proposition 14.3**, from its three geometric inputs: the cylinders
of bounded length of the unfolding are finite in number, `G_Q` acts freely on the generic
cylinders, and the exceptional directions carry finitely many cylinders. -/
theorem unfolding_count
    (hfin : ∀ R, (Q.unfolding.familiesUpTo R).Finite)
    (hfree : ∀ F : Q.unfolding.Family, XGeneric F → ∀ c : Q.reflGroup,
      actFamily hQ hrat c F = F → c = 1)
    (hexc : {F : Q.unfolding.Family | ¬ XGeneric F}.Finite) :
    (∀ R, (Q.billiard.familiesUpTo R).Finite) ∧
      ∃ K, ∀ R, |(Q.N R : ℝ) - (Q.unfolding.count R : ℝ) / Q.groupOrder| ≤ K := by
  have : Finite Q.reflGroup := hrat.to_subtype
  set NX : Set Q.unfolding.Family := {F | ¬ XGeneric F} with hNX
  set NB : Set Q.billiard.Family := projFamily hQ '' NX with hNB
  have hNBfin : NB.Finite := hexc.image _
  -- the generic and exceptional parts
  set Xg : ℝ → Set Q.unfolding.Family := fun R => {F | F ∈ Q.unfolding.familiesUpTo R ∧ XGeneric F}
    with hXg
  set Xn : ℝ → Set Q.unfolding.Family :=
    fun R => {F | F ∈ Q.unfolding.familiesUpTo R ∧ ¬ XGeneric F} with hXn
  set Bg : ℝ → Set Q.billiard.Family :=
    fun R => {F | F ∈ Q.billiard.familiesUpTo R ∧ BGeneric hQ F} with hBg
  set Bn : ℝ → Set Q.billiard.Family :=
    fun R => {F | F ∈ Q.billiard.familiesUpTo R ∧ ¬ BGeneric hQ F} with hBn
  have hXsplit : ∀ R, Q.unfolding.familiesUpTo R = Xg R ∪ Xn R := by
    intro R; ext F
    simp only [hXg, hXn, mem_union, mem_ofPred_eq]
    constructor
    · intro h
      by_cases hg : XGeneric F
      · exact Or.inl ⟨h, hg⟩
      · exact Or.inr ⟨h, hg⟩
    · rintro (h | h) <;> exact h.1
  have hBsplit : ∀ R, Q.billiard.familiesUpTo R = Bg R ∪ Bn R := by
    intro R; ext F
    simp only [hBg, hBn, mem_union, mem_ofPred_eq]
    constructor
    · intro h
      by_cases hg : BGeneric hQ F
      · exact Or.inl ⟨h, hg⟩
      · exact Or.inr ⟨h, hg⟩
    · rintro (h | h) <;> exact h.1
  have hXdisj : ∀ R, Disjoint (Xg R) (Xn R) := by
    intro R
    rw [Set.disjoint_left]
    intro F h1 h2
    exact h2.2 h1.2
  have hBdisj : ∀ R, Disjoint (Bg R) (Bn R) := by
    intro R
    rw [Set.disjoint_left]
    intro F h1 h2
    exact h2.2 h1.2
  have hXgfin : ∀ R, (Xg R).Finite := fun R => (hfin R).subset fun F h => h.1
  have hXnfin : ∀ R, (Xn R).Finite := fun R => (hfin R).subset fun F h => h.1
  have hXnsub : ∀ R, Xn R ⊆ NX := fun R F h => h.2
  have hBnsub : ∀ R, Bn R ⊆ NB := by
    intro R F h
    obtain ⟨F', rfl⟩ := projFamily_surjective hQ hrat F
    exact ⟨F', fun hg => h.2 ((bGeneric_projFamily hQ F').2 hg), rfl⟩
  have himage : ∀ R, projFamily hQ '' Xg R = Bg R := by
    intro R
    ext F
    constructor
    · rintro ⟨F', ⟨h1, h2⟩, rfl⟩
      exact ⟨(mem_familiesUpTo_iff_proj hQ hrat h2 R).1 h1, (bGeneric_projFamily hQ F').2 h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨F', rfl⟩ := projFamily_surjective hQ hrat F
      have hg := (bGeneric_projFamily hQ F').1 h2
      exact ⟨F', ⟨(mem_familiesUpTo_iff_proj hQ hrat hg R).2 h1, hg⟩, rfl⟩
  have hBgfin : ∀ R, (Bg R).Finite := fun R => by
    rw [← himage R]
    exact (hXgfin R).image _
  have hBnfin : ∀ R, (Bn R).Finite := fun R => hNBfin.subset (hBnsub R)
  have hBfin : ∀ R, (Q.billiard.familiesUpTo R).Finite := fun R => by
    rw [hBsplit R]
    exact (hBgfin R).union (hBnfin R)
  -- each generic family has exactly `|G_Q|` lifts
  have hcard : ∀ R, (Xg R).ncard = Nat.card Q.reflGroup * (Bg R).ncard := by
    intro R
    set s : Q.billiard.Family → Q.unfolding.Family :=
      Function.surjInv (projFamily_surjective hQ hrat) with hs
    have hsproj : ∀ y, projFamily hQ (s y) = y := Function.surjInv_eq _
    set Φ : Q.reflGroup × Q.billiard.Family → Q.unfolding.Family :=
      fun p => actFamily hQ hrat p.1 (s p.2) with hΦ
    have hΦproj : ∀ p, projFamily hQ (Φ p) = p.2 := fun p => by
      simp only [hΦ]
      rw [projFamily_actFamily, hsproj]
    have himg : Φ '' ((univ : Set Q.reflGroup) ×ˢ Bg R) = Xg R := by
      ext F
      constructor
      · rintro ⟨⟨c, y⟩, ⟨-, hy⟩, rfl⟩
        have hy' : y ∈ Bg R := hy
        have hg : XGeneric (Φ (c, y)) := by
          rw [← bGeneric_projFamily hQ, hΦproj]
          exact hy'.2
        refine ⟨(mem_familiesUpTo_iff_proj hQ hrat hg R).2 ?_, hg⟩
        rw [hΦproj]
        exact hy'.1
      · rintro ⟨h1, h2⟩
        have hy : projFamily hQ F ∈ Bg R :=
          ⟨(mem_familiesUpTo_iff_proj hQ hrat h2 R).1 h1, (bGeneric_projFamily hQ F).2 h2⟩
        obtain ⟨c, hc⟩ := exists_act_of_projFamily_eq hQ hrat (F := F)
          (F' := s (projFamily hQ F)) (hsproj _).symm
        exact ⟨(c, projFamily hQ F), ⟨mem_univ _, hy⟩, hc⟩
    have hinj : Set.InjOn Φ ((univ : Set Q.reflGroup) ×ˢ Bg R) := by
      rintro ⟨c, y⟩ ⟨-, hy⟩ ⟨c', y'⟩ ⟨-, -⟩ heq
      have hy' : y ∈ Bg R := hy
      have hyy : y = y' := by
        have := congrArg (projFamily hQ) heq
        rwa [hΦproj, hΦproj] at this
      subst hyy
      have hg : XGeneric (s y) := by
        rw [← bGeneric_projFamily hQ, hsproj]
        exact hy'.2
      have h1 : actFamily hQ hrat (c'⁻¹ * c) (s y) = s y := by
        have h2 : actFamily hQ hrat c (s y) = actFamily hQ hrat c' (s y) := heq
        rw [← actFamily_mul, h2, actFamily_mul, inv_mul_cancel, actFamily_one]
      have h3 := hfree (s y) hg _ h1
      have h4 : c = c' := by
        rw [inv_mul_eq_one] at h3
        exact h3.symm
      rw [h4]
    rw [← himg, hinj.ncard_image, Set.ncard_prod, Set.ncard_univ]
  refine ⟨hBfin, ((NB.ncard : ℝ) + NX.ncard), fun R => ?_⟩
  have hG : (0 : ℝ) < Q.groupOrder := by
    have : 0 < Q.groupOrder := Nat.card_pos
    exact_mod_cast this
  have hN : (Q.N R : ℝ) = (Bg R).ncard + (Bn R).ncard := by
    have : Q.N R = (Bg R).ncard + (Bn R).ncard := by
      show (Q.billiard.familiesUpTo R).ncard = _
      rw [hBsplit R, Set.ncard_union_eq (hBdisj R) (hBgfin R) (hBnfin R)]
    exact_mod_cast this
  have hX : (Q.unfolding.count R : ℝ) = Q.groupOrder * (Bg R).ncard + (Xn R).ncard := by
    have : Q.unfolding.count R = Nat.card Q.reflGroup * (Bg R).ncard + (Xn R).ncard := by
      show (Q.unfolding.familiesUpTo R).ncard = _
      rw [hXsplit R, Set.ncard_union_eq (hXdisj R) (hXgfin R) (hXnfin R), hcard R]
    have h2 : (Q.unfolding.count R : ℝ) =
        (Nat.card Q.reflGroup : ℝ) * (Bg R).ncard + (Xn R).ncard := by exact_mod_cast this
    exact h2
  have h1 : ((Bn R).ncard : ℝ) ≤ NB.ncard := by
    exact_mod_cast Set.ncard_le_ncard (hBnsub R) hNBfin
  have h2 : ((Xn R).ncard : ℝ) ≤ NX.ncard := by
    exact_mod_cast Set.ncard_le_ncard (hXnsub R) hexc
  have h3 : (Q.N R : ℝ) - (Q.unfolding.count R : ℝ) / Q.groupOrder =
      (Bn R).ncard - (Xn R).ncard / Q.groupOrder := by
    rw [hN, hX]
    field_simp
    ring
  have h4 : ((Xn R).ncard : ℝ) / Q.groupOrder ≤ (Xn R).ncard := by
    apply div_le_self (Nat.cast_nonneg _)
    have : 1 ≤ Q.groupOrder := Nat.card_pos
    exact_mod_cast this
  have h5 : (0 : ℝ) ≤ ((Xn R).ncard : ℝ) / Q.groupOrder := by positivity
  have h6 : (0 : ℝ) ≤ ((Bn R).ncard : ℝ) := Nat.cast_nonneg _
  rw [h3, abs_le]
  constructor <;> linarith

end

end Table

end RationalBilliards
