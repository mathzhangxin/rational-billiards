/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.CylinderCountZeroMarked

/-!
# Lemma 15.2: reduction to the correspondence with the diagonals

Lemma 15.2 (tex 5664–5688): the cylinders of `X`, the half-turn, "Restoring the marks splits the
cylinder into two bands", the action of the sign changes and the lengths, reduced to the
correspondence of the middle circles with the generalized diagonals (`LDiagCore`), which is proved
in `Sec15_LShape/DiagonalsCount.lean`. The cylinders of `X` are taken as pairs of bands `{F, -F}`
exchanged by
the half-turn, as in tex 5673–5682.
-/

open Set Filter Topology

namespace RationalBilliards
namespace PolySystem

variable {ι : Type*} {S : PolySystem ι} {β : State ι} {n : ℕ}

/-! ### The primitive length of a family -/

/-- a point of the leaf whose next crossing is the base of the cycle -/
lemma IsCycle.exists_before (hS : S.IsTranslationSurface) (hc : S.IsCycle β n)
    (hu : ‖β.vel‖ = 1) : ∃ A, S.OnCycle β A ∧ A ∈ S.periodicStates ∧
      ∀ k, S.orbit A (1 + k) = S.orbit β k := by
  have hW := hS.wellFormed
  obtain ⟨γ, hγ⟩ := hc.exists_orbit (n - 1)
  have hlast : S.step γ = some β := by
    have h1 := hc.orbit
    have h2 : S.orbit β (n - 1 + 1) = S.step γ := by
      show (S.orbit β (n - 1)).bind S.step = _
      rw [hγ]; rfl
    rwa [← h2, Nat.sub_add_cancel hc.pos]
  have hmem : γ ∈ S.cyc β := ⟨_, hγ⟩
  have hcl := hc.of_mem hS hmem
  have hv := hc.vel_mem hS hmem
  obtain ⟨e, e', hl, -⟩ := hcl.isLeg hS
  have hT := hl.entry.hitTime_pos hS
  refine ⟨γ.fwd (S.hitTime γ / 2), ⟨γ, hmem, _, half_pos hT, half_lt_self hT, rfl⟩,
    hcl.fwd_mem hS (by rw [hv]; exact hu) (half_pos hT) (half_lt_self hT), fun k => ?_⟩
  rw [orbit_fwd hW _ hl.entry.vel_ne_zero (half_pos hT).le (half_lt_self hT) hl.regularHit
    (by omega)]
  exact orbit_of_eq_some (by rw [orbit_one]; exact hlast) k

/-- the primitive length is at most the length of any cycle through the point -/
lemma primLength_le_sum (hS : S.IsTranslationSurface) (hc : S.IsCycle β n) (hu : ‖β.vel‖ = 1)
    (γ : ℕ → State ι) (hγ : ∀ k, S.orbit β k = some (γ k)) {A : State ι} (hA : S.OnCycle β A) :
    S.primLength A ≤ ∑ k ∈ Finset.range n, S.hitTime (γ k) := by
  obtain ⟨A', h1, h2, h3⟩ := hc.exists_before hS hu
  rw [← primLength_of_sameTrajectory hS.wellFormed hS.regular (hA.mem hS hc hu)
    (hA.sameTrajectory hS hc h1)]
  obtain ⟨B, hcB, hvB, horb⟩ := exists_cycle_of_period hS h2
  have hB : B = β := by
    have h4 := horb 0
    rw [h3 0] at h4
    exact (Option.some.inj h4).symm
  subst hB
  rw [primLength_eq_sum hS h2 hcB hvB horb γ hγ]
  have hle : S.period A' ≤ n := period_le ⟨hc.pos, by rw [h3 0]; rfl, by
    rw [add_comm, h3, h3 0]; exact hc.orbit⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun k _ _ => ?_
  obtain ⟨e, he⟩ := hc.isEntry_of_orbit hS k _ (hγ k)
  exact (he.hitTime_pos hS).le

/-- **a trajectory and its reversal have the same primitive length** -/
lemma primLength_rev (hS : S.IsTranslationSurface) {A : State ι} (hA : A ∈ S.periodicStates) :
    S.primLength A.rev = S.primLength A := by
  have key : ∀ {A : State ι}, A ∈ S.periodicStates → S.primLength A.rev ≤ S.primLength A := by
    intro A hA
    obtain ⟨B, hcB, hvB, horb⟩ := exists_cycle_of_period hS hA
    obtain ⟨α, m, hcα, hvα, s, hs0, hs, hAs⟩ := exists_cycle_of_periodic hS hA
    set p := S.period A with hp
    have hBα : B ∈ S.cyc α := by
      obtain ⟨e, e', hl, -⟩ := hcα.isLeg hS
      have h1 := horb 0
      rw [hAs, orbit_fwd hS.wellFormed α hl.entry.vel_ne_zero hs0.le hs hl.regularHit
        (by omega)] at h1
      exact ⟨1 + 0, h1⟩
    have hAB : S.OnCycle B A :=
      (hcα.onCycle_congr hBα).2 ⟨α, mem_cyc_self _ α, s, hs0, hs, hAs⟩
    have hu : ‖B.vel‖ = 1 := by rw [hvB]; exact hA.2.2.1
    obtain ⟨γ, hγ⟩ : ∃ γ : ℕ → State ι, ∀ k, S.orbit B k = some (γ k) :=
      ⟨_, fun k => (hcB.exists_orbit k).choose_spec⟩
    have hcb := hcB.bar hS
    obtain ⟨γ', hγ'⟩ : ∃ γ : ℕ → State ι, ∀ k, S.orbit (S.bar B) k = some (γ k) :=
      ⟨_, fun k => (hcb.exists_orbit k).choose_spec⟩
    have hu' : ‖(S.bar B).vel‖ = 1 := by
      show ‖-B.vel‖ = 1
      rw [norm_neg]; exact hu
    refine (primLength_le_sum hS hcb hu' γ' hγ' (hcB.onCycle_rev hS hAB)).trans
      (le_of_eq ?_)
    rw [primLength_eq_sum hS hA hcB hvB horb γ hγ]
    have h1 : ∀ k ∈ Finset.range p, S.hitTime (γ' k) = S.hitTime (γ (p - 1 - k + 1)) := by
      intro k hk
      have hk := Finset.mem_range.1 hk
      have h2 := hcB.orbit_bar hS k (p - k) (γ (p - k)) B (hγ _) (by
        rw [Nat.sub_add_cancel hk.le]; exact hcB.orbit)
      rw [hγ' k] at h2
      rw [Option.some.inj h2, show p - 1 - k + 1 = p - k by omega]
      obtain ⟨e, e', hl, -⟩ := hcB.isLeg_of_orbit hS (hγ (p - k))
      exact hl.hitTime_bar hS
    rw [Finset.sum_congr rfl h1,
      Finset.sum_range_reflect (fun k => S.hitTime (γ (k + 1))) p]
    have h3 : γ p = γ 0 := by
      have a1 := hcB.orbit
      rw [hγ p] at a1
      have a2 : S.orbit B 0 = some B := rfl
      rw [hγ 0] at a2
      rw [Option.some.inj a1, Option.some.inj a2]
    have h4 := Finset.sum_range_succ (fun k => S.hitTime (γ k)) p
    have h5 := Finset.sum_range_succ' (fun k => S.hitTime (γ k)) p
    rw [h3] at h4
    linarith
  refine le_antisymm (key hA) ?_
  have := key (rev_mem_periodicStates hS hA)
  rwa [State.rev_rev] at this

/-- **the primitive length is constant on a periodic family** of a translation surface -/
theorem primLength_sameFam (hS : S.IsTranslationSurface) {A B : State ι} (h : S.SameFam A B) :
    S.primLength B = S.primLength A := by
  obtain ⟨hA, hB, he⟩ := h
  obtain ⟨α, m, hc, hv, s, hs0, hs, rfl⟩ := exists_cycle_of_periodic hS hA
  have hu : ‖α.vel‖ = 1 := by rw [hv]; exact hA.2.2.1
  have hAα : S.OnCycle α (α.fwd s) := ⟨α, mem_cyc_self _ α, s, hs0, hs, rfl⟩
  rcases (inBand_of_eqvGen hS hc he).1 (inBand_fwd _ hs0 hs) with ⟨η, h1, h2⟩ | ⟨η, h1, h2⟩
  · exact primLength_slide hS hc hu (h1 η right_mem_uIcc) hAα h2
  · rw [← primLength_rev hS hB]
    exact primLength_slide hS hc hu (h1 η right_mem_uIcc) hAα h2

end PolySystem

/-! ### The second equality of Lemma 15.2 -/

/-- **The second equality of Lemma 15.2** for the table `Q(z)` (tex 5679–5688): the billiard
families off the axes correspond one-to-one to the generalized diagonals off the axes between two
different convex corners.  "Its two fixed points cut the middle circle into halves that fold to the
same diagonal … Conversely, lift a diagonal and continue through the second endpoint by half-turn
and reversal.  This closes a regular geodesic." -/
structure LDiagCore (z : ℝ × ℝ) (hz : z ∈ lParams) where
  /-- (D) the diagonal of a family: the corners `i < j` and the direction at `i` -/
  diag : (lQ z).billiard.Family → (Fin 5 × Fin 5) × ℂ
  /-- It joins two different convex corners -/
  mem : ∀ F, Table.BGeneric (lQ_hQ hz) F → (diag F).1 ∈ lPairs
  /-- It is parallel to the family up to a sign change -/
  generic : ∀ F, Table.BGeneric (lQ_hQ hz) F → (lQ z).IsGeneric (diag F).2
  /-- It is a generalized diagonal of half the length of the family -/
  isDiagonal : ∀ b : (lQ z).billiard.periodicStates,
    Table.BGeneric (lQ_hQ hz) ((lQ z).billiard.fam b) →
      (lQ z).IsDiagonal (lCorner z (diag ((lQ z).billiard.fam b)).1.1)
        (lCorner z (diag ((lQ z).billiard.fam b)).1.2) (diag ((lQ z).billiard.fam b)).2
          ((lQ z).billiard.primLength b.1 / 2)
  /-- Every such diagonal is the diagonal of a family twice as long -/
  surj : ∀ p ∈ lPairs, ∀ (w : ℂ) (ℓ : ℝ), (lQ z).IsGeneric w →
    (lQ z).IsDiagonal (lCorner z p.1) (lCorner z p.2) w ℓ →
      ∃ b : (lQ z).billiard.periodicStates, Table.BGeneric (lQ_hQ hz) ((lQ z).billiard.fam b) ∧
        diag ((lQ z).billiard.fam b) = (p, w) ∧ (lQ z).billiard.primLength b.1 = 2 * ℓ
  /-- Of one family only: "The choice of lift changes the cylinder only by a sign change" -/
  inj : ∀ F F', Table.BGeneric (lQ_hQ hz) F → Table.BGeneric (lQ_hQ hz) F' →
    diag F = diag F' → F = F'

namespace LDiagCore

variable {z : ℝ × ℝ} (hz : z ∈ lParams)

lemma hT_comm (c : (lQ z).reflGroup) : c * hT hz = hT hz * c := by
  apply Subtype.ext
  ext1 w
  show (c : ℂ ≃ₗᵢ[ℝ] ℂ) (((hT hz : (lQ z).reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) w) =
    ((hT hz : (lQ z).reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) ((c : ℂ ≃ₗᵢ[ℝ] ℂ) w)
  rw [hT_apply, hT_apply, map_neg]

lemma eq_hT {c : (lQ z).reflGroup} (h : ∀ w, (c : ℂ ≃ₗᵢ[ℝ] ℂ) w = -w) : c = hT hz := by
  apply Subtype.ext
  ext1 w
  rw [h, hT_apply]

lemma hT_mul_self : hT hz * hT hz = 1 := by
  apply Subtype.ext
  ext1 w
  show ((hT hz : (lQ z).reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ)
    (((hT hz : (lQ z).reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) w) = w
  rw [hT_apply, hT_apply, neg_neg]

/-- the action of `G_Q` on the bands of the unfolding -/
noncomputable abbrev act (c : (lQ z).reflGroup) : (lQ z).unfolding.Family →
    (lQ z).unfolding.Family := Table.actFamily (lQ_hQ hz) (lQ_rat hz) c

lemma act_hT_hT (F : (lQ z).unfolding.Family) : act hz (hT hz) (act hz (hT hz) F) = F := by
  dsimp only [act]
  rw [Table.actFamily_mul, hT_mul_self, Table.actFamily_one]

lemma act_comm (c : (lQ z).reflGroup) (F : (lQ z).unfolding.Family) :
    act hz c (act hz (hT hz) F) = act hz (hT hz) (act hz c F) := by
  dsimp only [act]
  rw [Table.actFamily_mul, Table.actFamily_mul, hT_comm]

/-- (D) two bands are one cylinder: equal, or exchanged by the half-turn (tex 5673–5682) -/
def pairs : Setoid (lQ z).unfolding.Family where
  r F F' := F' = F ∨ F' = act hz (hT hz) F
  iseqv := ⟨fun _ => Or.inl rfl, by
    rintro F F' (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (act_hT_hT hz F).symm, by
    rintro F F' F'' (rfl | rfl) (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (act_hT_hT hz F)⟩

open Classical in
/-- (D) half the length of a band (lengths divided by two, tex 5656) -/
noncomputable def halfLen (F : (lQ z).unfolding.Family) : ℝ :=
  if Table.XGeneric F then
    (lQ z).unfolding.primLength ((lQ z).unfolding.exists_fam F).choose.1 / 2 else 0

include hz in
lemma halfLen_fam (A : (lQ z).unfolding.periodicStates)
    (hA : Table.XGeneric ((lQ z).unfolding.fam A)) :
    halfLen ((lQ z).unfolding.fam A) = (lQ z).unfolding.primLength A.1 / 2 := by
  have hS := (lQ z).unfolding_isTranslationSurface' (lQ_hQ hz) (lQ_left hz)
  unfold halfLen
  rw [ite_eq_left_of_eq_true _ _ (eq_true hA)]
  have h1 := ((lQ z).unfolding.exists_fam ((lQ z).unfolding.fam A)).choose_spec
  rw [PolySystem.primLength_sameFam hS (PolySystem.sameFam_iff.2 h1)]

lemma halfLen_act (c : (lQ z).reflGroup) (F : (lQ z).unfolding.Family) :
    halfLen (act hz c F) = halfLen F := by
  by_cases hF : Table.XGeneric F
  · obtain ⟨A, rfl⟩ := (lQ z).unfolding.exists_fam F
    have h1 : Table.XGeneric (act hz c ((lQ z).unfolding.fam A)) :=
      (Table.xGeneric_actFamily _ _ _ _).2 hF
    have h2 : act hz c ((lQ z).unfolding.fam A) =
        (lQ z).unfolding.fam (Table.actPS (lQ_hQ hz) (lQ_rat hz) c A) :=
      Table.actFamily_fam _ _ _ _
    rw [h2] at h1 ⊢
    rw [halfLen_fam hz _ h1, halfLen_fam hz _ hF,
      Table.primLength_eq_proj (lQ_hQ hz) _ h1, Table.primLength_eq_proj (lQ_hQ hz) _ hF]
    have h3 := congrArg Subtype.val (Table.projPS_actPS (lQ_hQ hz) (lQ_rat hz) c A)
    have h4 : Table.proj (Table.actPS (lQ_hQ hz) (lQ_rat hz) c A).1 = Table.proj A.1 := h3
    rw [h4]
  · have h1 : ¬ Table.XGeneric (act hz c F) := fun h =>
      hF ((Table.xGeneric_actFamily _ _ _ _).1 h)
    unfold halfLen
    rw [ite_eq_right_of_eq_false _ _ (eq_false hF), ite_eq_right_of_eq_false _ _ (eq_false h1)]

variable {hz}

/-- **all of `LDiagInputs`** from the correspondence of families and diagonals -/
noncomputable def toLDiagInputs (I : LDiagCore z hz) : LDiagInputs z hz where
  Cyl := Quotient (pairs hz)
  cylOf F := Quotient.mk _ F
  circ := Quotient.lift halfLen (by
    rintro F F' (rfl | rfl)
    · rfl
    · exact (halfLen_act hz _ F).symm)
  cylAct c := Quotient.map (act hz c) (by
    rintro F F' (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (act_comm hz c F))
  diag := Quotient.lift (fun F => I.diag (Table.projFamily (lQ_hQ hz) F)) (by
    rintro F F' (rfl | rfl)
    · rfl
    · exact congrArg I.diag (Table.projFamily_actFamily (lQ_hQ hz) (lQ_rat hz) _ F).symm)
  primLength_eq A hA := by
    show _ = 2 * halfLen ((lQ z).unfolding.fam A)
    rw [halfLen_fam hz A hA]; ring
  cylOf_act F _ c := rfl
  two_bands F hF := by
    have h1 : {F' | Table.XGeneric F' ∧
        (Quotient.mk (pairs hz) F' : Quotient (pairs hz)) = Quotient.mk _ F} =
        {F, act hz (hT hz) F} := by
      ext F'
      rw [mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨-, h⟩
        rcases Quotient.exact h with h | h
        · exact Or.inl h.symm
        · right; rw [h, act_hT_hT]
      · rintro (rfl | rfl)
        · exact ⟨hF, rfl⟩
        · exact ⟨(Table.xGeneric_actFamily _ _ _ _).2 hF,
            Quotient.sound (Or.inr (act_hT_hT hz F).symm)⟩
    exact (congrArg ncard h1).trans
      (ncard_pair fun h => hT_ne_one (hz := hz) (lQ_free hz F hF _ h.symm))
  halfTurn F _ c hc := by
    rw [eq_hT hz hc]
    exact Quotient.sound (Or.inr (act_hT_hT hz F).symm)
  diag_mem F hF := I.mem _ ((Table.bGeneric_projFamily _ F).2 hF)
  diag_generic F hF := I.generic _ ((Table.bGeneric_projFamily _ F).2 hF)
  diag_isDiagonal F hF := by
    obtain ⟨A, rfl⟩ := (lQ z).unfolding.exists_fam F
    show (lQ z).IsDiagonal _ _ _ (halfLen ((lQ z).unfolding.fam A))
    rw [halfLen_fam hz A hF, Table.primLength_eq_proj (lQ_hQ hz) A hF]
    exact I.isDiagonal (Table.projPS (lQ_hQ hz) A) ((Table.bGeneric_projFamily _ _).2 hF)
  diag_act F _ c := by
    show I.diag (Table.projFamily (lQ_hQ hz) (act hz c F)) = I.diag (Table.projFamily _ F)
    rw [Table.projFamily_actFamily]
  diag_surj p hp w ℓ hw hd := by
    obtain ⟨b, h1, h2, h3⟩ := I.surj p hp w ℓ hw hd
    set A := Table.liftPS (lQ_hQ hz) (lQ_rat hz) 1 b with hA
    have h4 : Table.projFamily (lQ_hQ hz) ((lQ z).unfolding.fam A) = (lQ z).billiard.fam b := by
      rw [Table.projFamily_fam, Table.projPS_liftPS]
    have h5 : Table.XGeneric ((lQ z).unfolding.fam A) :=
      (Table.bGeneric_projFamily (lQ_hQ hz) _).1 (by rw [h4]; exact h1)
    refine ⟨(lQ z).unfolding.fam A, h5, ?_, ?_⟩
    · show I.diag (Table.projFamily (lQ_hQ hz) ((lQ z).unfolding.fam A)) = _
      rw [h4, h2]
    · show halfLen ((lQ z).unfolding.fam A) = ℓ
      have h6 : Table.proj A.1 = b.1 :=
        congrArg Subtype.val (Table.projPS_liftPS (lQ_hQ hz) (lQ_rat hz) 1 b)
      rw [halfLen_fam hz A h5, Table.primLength_eq_proj (lQ_hQ hz) A h5, h6, h3]
      ring
  diag_lift F F' hF hF' h := by
    have h1 := I.inj _ _ ((Table.bGeneric_projFamily (lQ_hQ hz) F).2 hF)
      ((Table.bGeneric_projFamily (lQ_hQ hz) F').2 hF') h
    obtain ⟨c, hc⟩ := Table.exists_act_of_projFamily_eq (lQ_hQ hz) (lQ_rat hz) h1.symm
    exact ⟨c, congrArg (Quotient.mk (pairs hz)) hc.symm⟩

end LDiagCore

end RationalBilliards
