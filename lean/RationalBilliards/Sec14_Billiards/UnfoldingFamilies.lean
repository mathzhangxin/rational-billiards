/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.UnfoldingFlow

/-!
# Periodic trajectories of a rational billiard and of its unfolding

Section 14.3, step "Families and cylinders": copies, words of reflections, the action of `G_Q`
on the unfolding, and the correspondence of periodic trajectories and primitive lengths.
-/

open Set

namespace RationalBilliards

namespace PolySystem

variable {ι : Type*} (S : PolySystem ι)

lemma orbit_succ (st : State ι) (n : ℕ) : S.orbit st (n + 1) = (S.orbit st n).bind S.step := rfl

/-- Periodicity of the boundary states propagates. -/
lemma orbit_add_period {st : State ι} {n : ℕ} (h : S.IsPeriodicWith st n) (i : ℕ) :
    S.orbit st (1 + i + n) = S.orbit st (1 + i) := by
  induction i with
  | zero => rw [add_zero, add_comm]; exact h.2.2
  | succ i ih =>
    rw [show 1 + (i + 1) + n = (1 + i + n) + 1 by omega, orbit_succ, ih]
    rfl

lemma orbit_add_mul_period {st : State ι} {n : ℕ} (h : S.IsPeriodicWith st n) (k : ℕ) :
    S.orbit st (1 + k * n) = S.orbit st 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 1 + (k + 1) * n = 1 + k * n + n by ring, orbit_add_period S h, ih]

end PolySystem

namespace Table

variable {Q : Table}

open Classical in
/-- The linear reflection in the side that the billiard trajectory of `b` reaches next (the side
chosen in `PolySystem.step`), or `1` if the trajectory stops. -/
noncomputable def reflOf (Q : Table) (b : State Unit) : Q.reflGroup :=
  if h : Q.billiard.RegularHit b then
    ⟨linRefl (h.2.choose.2 - h.2.choose.1), Q.linRefl_mem h.2.choose_spec.1⟩
  else 1

/-- The copy reached after `n` crossings, relative to the starting copy. -/
noncomputable def word (Q : Table) (b : State Unit) : ℕ → Q.reflGroup
  | 0 => 1
  | n + 1 => word Q b n * (Q.billiard.orbit b n).elim 1 Q.reflOf

lemma word_succ (b : State Unit) (n : ℕ) :
    Q.word b (n + 1) = Q.word b n * (Q.billiard.orbit b n).elim 1 Q.reflOf := rfl

/-- **The orbits correspond**, with the copy reached given by `word`, independently of the
starting copy. -/
lemma orbit_lift (hQ : Q.IsPolygonalDomain) (g : Q.reflGroup) (b : State Unit) (n : ℕ) :
    Q.unfolding.orbit (Q.liftState g b) n =
      (Q.billiard.orbit b n).map (Q.liftState (g * Q.word b n)) := by
  induction n with
  | zero => simp [PolySystem.orbit, word]
  | succ n ih =>
    rw [PolySystem.orbit_succ, PolySystem.orbit_succ, ih, word_succ]
    rcases hb : Q.billiard.orbit b n with _ | c
    · rfl
    · simp only [Option.map_some, Option.bind_some, Option.elim]
      by_cases hreg : Q.billiard.RegularHit c
      · obtain ⟨st', hst', hstep⟩ :=
          step_liftState hQ (g * Q.word b n) c hreg.2.choose_spec.1 hreg.2.choose_spec.2
        rw [hstep, hst', reflOf, dif_pos hreg, mul_assoc]
        rfl
      · obtain ⟨h1, h2⟩ := step_liftState_none (g * Q.word b n) c hreg
        rw [h1, h2]
        rfl

lemma liftState_injective {g g' : Q.reflGroup} {b b' : State Unit}
    (h : Q.liftState g b = Q.liftState g' b') : g = g' ∧ b = b' := by
  have hg : g = g' := congrArg State.piece h
  subst hg
  refine ⟨rfl, ?_⟩
  have h1 := congrArg State.pos h
  have h2 := congrArg State.vel h
  simp only [liftState] at h1 h2
  ext
  · exact (g : ℂ ≃ₗᵢ[ℝ] ℂ).injective h1
  · exact (g : ℂ ≃ₗᵢ[ℝ] ℂ).injective h2

/-- The projection of a state of the unfolding to the table. -/
noncomputable def proj (st : State Q.reflGroup) : State Unit :=
  ⟨(), (st.piece : ℂ ≃ₗᵢ[ℝ] ℂ).symm st.pos, (st.piece : ℂ ≃ₗᵢ[ℝ] ℂ).symm st.vel⟩

lemma liftState_proj (st : State Q.reflGroup) : Q.liftState st.piece (proj st) = st := by
  ext <;> simp [liftState, proj]

lemma proj_liftState (g : Q.reflGroup) (b : State Unit) : proj (Q.liftState g b) = b := by
  ext <;> simp [liftState, proj]

/-- The action of `G_Q` on the unfolding (left multiplication on copies). -/
noncomputable def act (c : Q.reflGroup) (st : State Q.reflGroup) : State Q.reflGroup :=
  ⟨c * st.piece, (c : ℂ ≃ₗᵢ[ℝ] ℂ) st.pos, (c : ℂ ≃ₗᵢ[ℝ] ℂ) st.vel⟩

lemma act_liftState (c g : Q.reflGroup) (b : State Unit) :
    act c (Q.liftState g b) = Q.liftState (c * g) b := by
  ext <;> simp [act, liftState]

lemma proj_act (c : Q.reflGroup) (st : State Q.reflGroup) : proj (act c st) = proj st := by
  rw [← liftState_proj st, act_liftState, proj_liftState, proj_liftState]

lemma act_mul (c d : Q.reflGroup) (st : State Q.reflGroup) : act c (act d st) = act (c * d) st := by
  ext <;> simp [act, mul_assoc]

lemma act_one (st : State Q.reflGroup) : act 1 st = st := by
  ext <;> simp [act]

lemma act_eq (c : Q.reflGroup) (A : State Q.reflGroup) :
    act c A = Q.liftState (c * A.piece) (proj A) := by
  ext <;> simp [act, liftState, proj]

lemma orbit_act (hQ : Q.IsPolygonalDomain) (c : Q.reflGroup) (st : State Q.reflGroup) (n : ℕ) :
    Q.unfolding.orbit (act c st) n = (Q.unfolding.orbit st n).map (act c) := by
  conv_lhs => rw [← liftState_proj st, act_liftState, orbit_lift hQ]
  conv_rhs => rw [← liftState_proj st, orbit_lift hQ, Option.map_map]
  congr 1

lemma hitTime_act (c : Q.reflGroup) (st : State Q.reflGroup) :
    Q.unfolding.hitTime (act c st) = Q.unfolding.hitTime st := by
  conv_lhs => rw [← liftState_proj st, act_liftState, hitTime_liftState]
  conv_rhs => rw [← liftState_proj st, hitTime_liftState]

/-- In the unfolding the velocity is constant along trajectories. -/
lemma unfolding_step_vel {st st' : State Q.reflGroup} (h : Q.unfolding.step st = some st') :
    st'.vel = st.vel := by
  unfold PolySystem.step at h
  split_ifs at h with hr
  obtain rfl := Option.some.inj h
  rfl

lemma unfolding_orbit_vel {st b : State Q.reflGroup} {n : ℕ} (h : Q.unfolding.orbit st n = some b) :
    b.vel = st.vel := by
  induction n generalizing b with
  | zero => obtain rfl := Option.some.inj h; rfl
  | succ n ih =>
    rw [PolySystem.orbit_succ] at h
    rcases hb : Q.unfolding.orbit st n with _ | c
    · rw [hb] at h; cases h
    · rw [hb, Option.bind_some] at h
      rw [unfolding_step_vel h, ih hb]

/-- The velocity of the billiard after `n` crossings is `(word b n)⁻¹` of the initial one. -/
lemma word_vel (hQ : Q.IsPolygonalDomain) {b b' : State Unit} {n : ℕ}
    (h : Q.billiard.orbit b n = some b') :
    ((Q.word b n : Q.reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) b'.vel = b.vel := by
  have h1 := orbit_lift hQ 1 b n
  rw [h, Option.map_some] at h1
  have := unfolding_orbit_vel h1
  simpa [liftState] using this

/-! ### Periodic trajectories -/

/-- A periodic trajectory of the unfolding projects to a periodic billiard trajectory with the
same period. -/
lemma isPeriodicWith_proj (hQ : Q.IsPolygonalDomain) {st : State Q.reflGroup} {n : ℕ}
    (h : Q.unfolding.IsPeriodicWith st n) : Q.billiard.IsPeriodicWith (proj st) n := by
  obtain ⟨hn, hs, he⟩ := h
  rw [← liftState_proj st, orbit_lift hQ, orbit_lift hQ] at he
  rw [← liftState_proj st, orbit_lift hQ] at hs
  refine ⟨hn, by simpa using hs, ?_⟩
  obtain ⟨b1, hb1⟩ := Option.isSome_iff_exists.1 (by simpa using hs)
  rw [hb1] at he ⊢
  rcases hb : Q.billiard.orbit (proj st) (n + 1) with _ | b2
  · rw [hb] at he; cases he
  · rw [hb] at he
    simp only [Option.map_some, Option.some.injEq] at he
    rw [(liftState_injective he).2]

lemma word_period {b : State Unit} {n : ℕ} (h : Q.billiard.IsPeriodicWith b n) (i : ℕ) :
    Q.word b (n + 1 + i) = Q.word b (n + 1) * (Q.word b 1)⁻¹ * Q.word b (1 + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show n + 1 + (i + 1) = (n + 1 + i) + 1 by omega, word_succ b (n + 1 + i), ih,
      show 1 + (i + 1) = (1 + i) + 1 by omega, word_succ b (1 + i),
      show n + 1 + i = 1 + i + n by omega, Q.billiard.orbit_add_period h]
    simp only [mul_assoc]

lemma word_mul_period {b : State Unit} {n : ℕ} (h : Q.billiard.IsPeriodicWith b n) (k : ℕ) :
    Q.word b (1 + k * n) = Q.word b 1 * ((Q.word b 1)⁻¹ * Q.word b (n + 1)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 1 + (k + 1) * n = n + 1 + k * n by ring, word_period h, ih, pow_succ']
    simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]

/-- Every lift of a periodic billiard trajectory is periodic (after at most `|G_Q|`
repetitions). -/
lemma isPeriodicWith_lift (hQ : Q.IsPolygonalDomain) (hrat : Q.IsRational) (g : Q.reflGroup)
    {b : State Unit} {n : ℕ} (h : Q.billiard.IsPeriodicWith b n) :
    Q.unfolding.IsPeriodicWith (Q.liftState g b)
      (orderOf ((Q.word b 1)⁻¹ * Q.word b (n + 1)) * n) := by
  have : Finite Q.reflGroup := hrat.to_subtype
  have hpos := orderOf_pos ((Q.word b 1)⁻¹ * Q.word b (n + 1))
  refine ⟨Nat.mul_pos hpos h.1, ?_, ?_⟩
  · rw [orbit_lift hQ]; simpa using h.2.1
  · rw [orbit_lift hQ, orbit_lift hQ, add_comm, Q.billiard.orbit_add_mul_period h,
      word_mul_period h, pow_orderOf_eq_one, mul_one]

lemma isPeriodic_lift (hQ : Q.IsPolygonalDomain) (hrat : Q.IsRational) (g : Q.reflGroup)
    {b : State Unit} (h : Q.billiard.IsPeriodic b) : Q.unfolding.IsPeriodic (Q.liftState g b) :=
  ⟨_, isPeriodicWith_lift hQ hrat g h.choose_spec⟩

/-! ### Generic directions -/

/-- A direction is *generic* if the only elements of `G_Q` fixing it as an unoriented line are
`±1` (Section 14.3: the excluded directions are the finitely many lines fixed by a reflection
in `G_Q`). -/
def IsGeneric (Q : Table) (v : ℂ) : Prop :=
  ∀ h ∈ Q.reflGroup, (h v = v ∨ h v = -v) → (∀ z, h z = z) ∨ (∀ z, h z = -z)

lemma IsGeneric.smul {v : ℂ} (hv : Q.IsGeneric v) (c : Q.reflGroup) :
    Q.IsGeneric ((c : ℂ ≃ₗᵢ[ℝ] ℂ) v) := by
  intro h hh hfix
  have hc : ((c⁻¹ : Q.reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) * h * c ∈ Q.reflGroup :=
    Q.reflGroup.mul_mem (Q.reflGroup.mul_mem (c⁻¹).2 hh) c.2
  have key : ∀ w, (((c⁻¹ : Q.reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) * h * c) w =
      (c : ℂ ≃ₗᵢ[ℝ] ℂ).symm (h ((c : ℂ ≃ₗᵢ[ℝ] ℂ) w)) := by
    intro w
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, InvMemClass.coe_inv]
    rfl
  have hfix' : (((c⁻¹ : Q.reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) * h * c) v = v ∨
      (((c⁻¹ : Q.reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) * h * c) v = -v := by
    rw [key]
    rcases hfix with h1 | h1
    · left; rw [h1]; simp
    · right; rw [h1, map_neg]; simp
  rcases hv _ hc hfix' with h2 | h2
  · left; intro z
    have := h2 ((c : ℂ ≃ₗᵢ[ℝ] ℂ).symm z)
    rw [key] at this
    simpa using congrArg (c : ℂ ≃ₗᵢ[ℝ] ℂ) this
  · right; intro z
    have := h2 ((c : ℂ ≃ₗᵢ[ℝ] ℂ).symm z)
    rw [key] at this
    simpa using congrArg (c : ℂ ≃ₗᵢ[ℝ] ℂ) this

lemma IsGeneric.of_smul {v : ℂ} (c : Q.reflGroup) (hv : Q.IsGeneric ((c : ℂ ≃ₗᵢ[ℝ] ℂ) v)) :
    Q.IsGeneric v := by
  have := hv.smul c⁻¹
  simpa using this

lemma IsGeneric.neg {v : ℂ} (hv : Q.IsGeneric v) : Q.IsGeneric (-v) := by
  intro h hh hfix
  apply hv h hh
  rcases hfix with h1 | h1
  · left; rw [map_neg] at h1; linear_combination -h1
  · right; rw [map_neg] at h1; linear_combination -h1

/-- In a generic direction the oriented velocity has trivial stabilizer. -/
lemma IsGeneric.eq_one {v : ℂ} (hv : Q.IsGeneric v) (hv0 : v ≠ 0) {h : Q.reflGroup}
    (hh : (h : ℂ ≃ₗᵢ[ℝ] ℂ) v = v) : h = 1 := by
  rcases hv h h.2 (Or.inl hh) with h1 | h1
  · ext z; exact h1 z
  · exfalso; apply hv0
    have := h1 v
    rw [hh] at this
    linear_combination this / 2

/-- In a generic direction a lift is periodic exactly when the billiard trajectory is, with the
same period: a return of the billiard state forces a return to the same copy. -/
lemma isPeriodicWith_lift_iff (hQ : Q.IsPolygonalDomain) (g : Q.reflGroup) {b : State Unit}
    (hv : Q.IsGeneric b.vel) (hv0 : b.vel ≠ 0) (n : ℕ) :
    Q.unfolding.IsPeriodicWith (Q.liftState g b) n ↔ Q.billiard.IsPeriodicWith b n := by
  constructor
  · intro h
    simpa [proj_liftState] using isPeriodicWith_proj hQ h
  · intro h
    obtain ⟨b1, hb1⟩ := Option.isSome_iff_exists.1 h.2.1
    have hb2 : Q.billiard.orbit b (n + 1) = some b1 := h.2.2.trans hb1
    have hw1 := word_vel hQ hb1
    have hw2 := word_vel hQ hb2
    have hv1 : Q.IsGeneric b1.vel := by
      apply IsGeneric.of_smul (Q.word b 1); rw [hw1]; exact hv
    have hv10 : b1.vel ≠ 0 := by
      intro h0; apply hv0; rw [← hw1, h0, map_zero]
    have hu : (Q.word b 1)⁻¹ * Q.word b (n + 1) = 1 := by
      apply hv1.eq_one hv10
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv, LinearIsometryEquiv.coe_mul,
        Function.comp_apply, hw2]
      rw [← hw1]
      exact (LinearIsometryEquiv.symm_apply_apply _ _)
    have hw : Q.word b (n + 1) = Q.word b 1 := by
      rw [← mul_one (Q.word b 1), ← hu, mul_inv_cancel_left]
    refine ⟨h.1, ?_, ?_⟩
    · rw [orbit_lift hQ]; simpa using h.2.1
    · rw [orbit_lift hQ, orbit_lift hQ, h.2.2, hw]

lemma period_lift (hQ : Q.IsPolygonalDomain) (g : Q.reflGroup) {b : State Unit}
    (hv : Q.IsGeneric b.vel) (hv0 : b.vel ≠ 0) :
    Q.unfolding.period (Q.liftState g b) = Q.billiard.period b := by
  have hfun : Q.unfolding.IsPeriodicWith (Q.liftState g b) = Q.billiard.IsPeriodicWith b :=
    funext fun n => propext (isPeriodicWith_lift_iff hQ g hv hv0 n)
  unfold PolySystem.period PolySystem.IsPeriodic
  rw [hfun]

/-- In a generic direction primitive lengths are preserved (before area normalization). -/
lemma primLength_lift (hQ : Q.IsPolygonalDomain) (g : Q.reflGroup) {b : State Unit}
    (hv : Q.IsGeneric b.vel) (hv0 : b.vel ≠ 0) :
    Q.unfolding.primLength (Q.liftState g b) = Q.billiard.primLength b := by
  unfold PolySystem.primLength
  rw [period_lift hQ g hv hv0]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [orbit_lift hQ]
  rcases Q.billiard.orbit b k with _ | c
  · rfl
  · exact segLength_liftState _ c

end Table

end RationalBilliards
