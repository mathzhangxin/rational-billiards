/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.Bands
import RationalBilliards.Sec14_Billiards.UnfoldingOrbits

/-!
# The two geometric facts about cylinders of the unfolding used in Proposition 14.3

Section 14.3 of the paper, second paragraph of "Families and cylinders" and "Excluded directions".

* `Table.finite_families_of_direction` — in a fixed direction only finitely many cylinders occur
  ("by the finitely many outgoing obstacle prongs and choices of side").
* `Table.not_eqvGen_neg` — in a generic direction `-I` fixes no cylinder ("on an invariant
  annulus this would act in flat coordinates by `(s, y) ↦ (b - s, h - y)` and fix points on the
  central circle; this is impossible away from vertices").

Both are statements about the straight-line flow on the unfolding. Both are proved here, from the
structure of bands of parallel periodic trajectories in
`Sec14_Billiards/Bands.lean`.
-/

open Set

namespace RationalBilliards

namespace Table

open PolySystem

variable {Q : Table}

/-- **Finitely many cylinders in each direction** (Section 14.3, "Excluded directions"). -/
theorem finite_families_of_direction (hQ : Q.IsPolygonalDomain) (hrat : Q.IsRational)
    (hL : Q.LeftOriented) (v : ℂ) :
    {F : Q.unfolding.Family |
      ∃ A : Q.unfolding.periodicStates, Q.unfolding.fam A = F ∧ A.1.vel = v}.Finite := by
  have : Finite Q.reflGroup := hrat.to_subtype
  exact PolySystem.finite_families_of_direction (Q.unfolding_isTranslationSurface' hQ hL) v

/-! ### The action of `G_Q` on entries, legs and cycles of the unfolding -/

lemma piece_act (c g : Q.reflGroup) :
    Q.unfolding.piece (c * g) = (c : ℂ ≃ₗᵢ[ℝ] ℂ) '' Q.unfolding.piece g := by
  show ((c * g : Q.reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) '' Q.carrier =
    (c : ℂ ≃ₗᵢ[ℝ] ℂ) '' ((g : ℂ ≃ₗᵢ[ℝ] ℂ) '' Q.carrier)
  rw [Set.image_image]
  rfl

lemma mem_piece_act (c : Q.reflGroup) {g : Q.reflGroup} {p : ℂ} :
    (c : ℂ ≃ₗᵢ[ℝ] ℂ) p ∈ Q.unfolding.piece (c * g) ↔ p ∈ Q.unfolding.piece g := by
  rw [piece_act]
  exact (c : ℂ ≃ₗᵢ[ℝ] ℂ).injective.mem_set_image

lemma exists_side_act (c : Q.reflGroup) {g : Q.reflGroup} {e : ℂ × ℂ}
    (he : e ∈ Q.unfolding.sides g) :
    ∃ e' ∈ Q.unfolding.sides (c * g),
      openSegment ℝ e'.1 e'.2 = (c : ℂ ≃ₗᵢ[ℝ] ℂ) '' openSegment ℝ e.1 e.2 := by
  have he' : e ∈ Q.sides.image (orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ)) := he
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he'
  refine ⟨orientSide ((c * g : Q.reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) f,
    Finset.mem_image.2 ⟨f, hf, rfl⟩, ?_⟩
  rw [openSegment_orientSide, openSegment_orientSide, Set.image_image]
  rfl

lemma isEntry_act (c : Q.reflGroup) (hS : Q.unfolding.IsTranslationSurface)
    {x : State Q.reflGroup} {e : ℂ × ℂ} (h : Q.unfolding.IsEntry x e) :
    ∃ e', Q.unfolding.IsEntry (act c x) e' ∧
      openSegment ℝ e'.1 e'.2 = (c : ℂ ≃ₗᵢ[ℝ] ℂ) '' openSegment ℝ e.1 e.2 := by
  obtain ⟨e', he', hseg⟩ := exists_side_act c h.mem
  have hpos : (act c x).pos ∈ openSegment ℝ e'.1 e'.2 := by
    rw [hseg]
    exact Set.mem_image_of_mem _ h.pos
  have hT := h.hitTime_pos hS
  refine ⟨e', ⟨he', hpos, ?_⟩, hseg⟩
  refine im_div_pos_of_enter hS.wellFormed hS.leftOriented (act c x) he' hpos (half_pos hT)
    fun t ht0 ht => ?_
  show (c : ℂ ≃ₗᵢ[ℝ] ℂ) x.pos + t • (c : ℂ ≃ₗᵢ[ℝ] ℂ) x.vel ∈ Q.unfolding.piece (c * x.piece)
  rw [← map_smul, ← map_add, mem_piece_act]
  exact mem_piece_of_lt_hitTime x ht0 (by linarith)

lemma step_act (c : Q.reflGroup) (hQ : Q.IsPolygonalDomain) (x : State Q.reflGroup) :
    Q.unfolding.step (act c x) = (Q.unfolding.step x).map (act c) :=
  orbit_act hQ c x 1

lemma isCycle_act (c : Q.reflGroup) (hQ : Q.IsPolygonalDomain)
    (hS : Q.unfolding.IsTranslationSurface) {x : State Q.reflGroup} {n : ℕ}
    (h : Q.unfolding.IsCycle x n) : Q.unfolding.IsCycle (act c x) n := by
  obtain ⟨e, he⟩ := h.entry
  obtain ⟨e', he', -⟩ := isEntry_act c hS he
  exact ⟨h.pos, ⟨e', he'⟩, by rw [orbit_act hQ, h.orbit]; rfl⟩

/-- `τ x`: reverse the leg of `x`, then apply `c`. For `c = -I` this preserves the velocity and
conjugates the flow to its inverse. -/
noncomputable def tau (c : Q.reflGroup) (x : State Q.reflGroup) : State Q.reflGroup :=
  act c (Q.unfolding.bar x)

lemma seg_diff_im {e : ℂ × ℂ} {p q : ℂ} (hp : p ∈ segment ℝ e.1 e.2)
    (hq : q ∈ segment ℝ e.1 e.2) : ((q - p) / (e.2 - e.1)).im = 0 := by
  rw [segment_eq_image'] at hp hq
  obtain ⟨θ, -, rfl⟩ := hp
  obtain ⟨θ', -, rfl⟩ := hq
  have : e.1 + θ' • (e.2 - e.1) - (e.1 + θ • (e.2 - e.1)) = (θ' - θ) • (e.2 - e.1) := by
    rw [sub_smul]; abel
  rw [this, PolySystem.im_smul_div]
  by_cases hd : e.2 - e.1 = 0
  · simp [hd]
  · rw [div_self hd]; simp

/-- `τ` reverses the transverse coordinate. -/
lemma tau_slide (hS : Q.unfolding.IsTranslationSurface) {c : Q.reflGroup}
    (hc : ∀ z, (c : ℂ ≃ₗᵢ[ℝ] ℂ) z = -z) {x : State Q.reflGroup} {e e' : ℂ × ℂ}
    (hl : Q.unfolding.IsLeg x e e') {η : ℝ} (hl' : Q.unfolding.IsLeg (Q.unfolding.slide x η) e e')
    (hh : Q.unfolding.hitPoint (Q.unfolding.slide x η) =
      Q.unfolding.hitPoint x + sideDisp x.vel (e'.2 - e'.1) η) :
    tau c (Q.unfolding.slide x η) = Q.unfolding.slide (tau c x) (-η) := by
  have hW := hS.wellFormed
  obtain ⟨e'', he'', hseg⟩ := isEntry_act c hS (hl.bar hS).entry
  have he''τ : Q.unfolding.IsEntry (tau c x) e'' := he''
  have hτv : (tau c x).vel = x.vel := by
    show (c : ℂ ≃ₗᵢ[ℝ] ℂ) (-x.vel) = x.vel
    rw [hc, neg_neg]
  rw [he''τ.slide_eq hW]
  refine State.ext rfl ?_ rfl
  show (c : ℂ ≃ₗᵢ[ℝ] ℂ) (Q.unfolding.hitPoint (Q.unfolding.slide x η)) =
    (c : ℂ ≃ₗᵢ[ℝ] ℂ) (Q.unfolding.hitPoint x) + sideDisp (tau c x).vel (e''.2 - e''.1) (-η)
  rw [hτv, hh, map_add]
  congr 1
  have hp1 : (c : ℂ ≃ₗᵢ[ℝ] ℂ) (Q.unfolding.hitPoint x) ∈ segment ℝ e''.1 e''.2 :=
    openSegment_subset_segment ℝ _ _ (by rw [hseg]; exact Set.mem_image_of_mem _ hl.hit)
  have hp2 : (c : ℂ ≃ₗᵢ[ℝ] ℂ) (Q.unfolding.hitPoint x) +
      (c : ℂ ≃ₗᵢ[ℝ] ℂ) (sideDisp x.vel (e'.2 - e'.1) η) ∈ segment ℝ e''.1 e''.2 := by
    refine openSegment_subset_segment ℝ _ _ ?_
    rw [hseg, ← map_add, ← hh]
    exact Set.mem_image_of_mem _ hl'.hit
  have h0 : ((c : ℂ ≃ₗᵢ[ℝ] ℂ) (sideDisp x.vel (e'.2 - e'.1) η) / (e''.2 - e''.1)).im = 0 := by
    have := seg_diff_im hp1 hp2
    rwa [add_sub_cancel_left] at this
  have hd'' : e''.2 - e''.1 ≠ 0 := sub_ne_zero.2 (hW.side_ne _ e'' he''.mem).symm
  have hx'' : ((e''.2 - e''.1) / x.vel).im ≠ 0 := by
    have := he''τ.im_pos
    rw [hτv] at this
    exact im_div_symm_ne this.ne'
  have hwv : ((c : ℂ ≃ₗᵢ[ℝ] ℂ) (sideDisp x.vel (e'.2 - e'.1) η) / x.vel).im = -η := by
    rw [hc, neg_div, Complex.neg_im, sideDisp_im _ _ _ (im_div_symm_ne (hl.exit_im_neg hS).ne)]
  rw [eq_sideDisp hd'' hx'' h0, hwv]

/-- No state of a cycle is carried by `τ` (for `c = -I`) to a state further along the cycle:
following the pieces along the cycle, the middle would give either `c g = g` or `c g = g ρ` with
`ρ` a reflection in a side. -/
lemma no_tau_orbit (hQ : Q.IsPolygonalDomain) (hL : Q.LeftOriented) {c : Q.reflGroup}
    (hc : ∀ z, (c : ℂ ≃ₗᵢ[ℝ] ℂ) z = -z) {β : State Q.reflGroup} {n : ℕ}
    (hcβ : Q.unfolding.IsCycle β n) :
    ∀ k, ∀ x ∈ Q.unfolding.cyc β, Q.unfolding.orbit x k = some (tau c x) → False := by
  have hS := Q.unfolding_isTranslationSurface' hQ hL
  have hW := hS.wellFormed
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rintro x ⟨j, hj⟩ hx
    have hcx := hcβ.of_orbit hS hj
    obtain ⟨e, e', hl, h1⟩ := hcx.isLeg hS
    rcases k with _ | _ | k
    · have hxe : x = tau c x := Option.some.inj hx
      have hp : x.piece = c * x.piece := by
        have := congrArg State.piece hxe
        exact this
      have hc1 : c = 1 := by simpa using hp
      have h2 := hc 1
      rw [hc1] at h2
      have h3 : (1 : ℂ) = -1 := by simpa using h2
      norm_num at h3
    · have hx' : Q.unfolding.step x = some (tau c x) := hx
      rw [hl.step_eq hS] at hx'
      have hp : Q.unfolding.next x.piece e' = c * x.piece := by
        have := congrArg State.piece (Option.some.inj hx')
        exact this
      have he' : e' ∈ Q.sides.image (orientSide (x.piece : ℂ ≃ₗᵢ[ℝ] ℂ)) := hl.mem'
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he'
      rw [Q.unfolding_next_orientSide x.piece hf] at hp
      have hd : (x.piece : ℂ ≃ₗᵢ[ℝ] ℂ) (linRefl (f.2 - f.1) (f.2 - f.1)) =
          (c : ℂ ≃ₗᵢ[ℝ] ℂ) ((x.piece : ℂ ≃ₗᵢ[ℝ] ℂ) (f.2 - f.1)) := by
        have := congrArg (fun g : Q.reflGroup => (g : ℂ ≃ₗᵢ[ℝ] ℂ) (f.2 - f.1)) hp
        exact this
      rw [linRefl_self, hc] at hd
      have h0 : (x.piece : ℂ ≃ₗᵢ[ℝ] ℂ) (f.2 - f.1) = 0 := by
        linear_combination (1 / 2 : ℂ) * hd
      have hd0 : f.2 - f.1 = 0 :=
        (map_eq_zero_iff (x.piece : ℂ ≃ₗᵢ[ℝ] ℂ) (x.piece : ℂ ≃ₗᵢ[ℝ] ℂ).injective).1 h0
      have hf12 : f.1 = f.2 := (sub_eq_zero.1 hd0).symm
      apply hW.side_ne x.piece _ hl.mem'
      unfold orientSide
      split_ifs <;> simp [hf12]
    · have hx₁mem : Q.unfolding.cross x e' ∈ Q.unfolding.cyc β :=
        ⟨j + 1, by rw [orbit_of_eq_some hj]; exact h1⟩
      have hcx₁ := hcx.of_orbit hS h1
      have h2 : Q.unfolding.orbit (Q.unfolding.cross x e') (k + 1) = some (tau c x) := by
        rw [← orbit_of_eq_some h1 (k + 1), show 1 + (k + 1) = k + 1 + 1 by omega]
        exact hx
      obtain ⟨y, hy, hstep⟩ := Option.bind_eq_some_iff.1 h2
      have hτstep : Q.unfolding.step (tau c (Q.unfolding.cross x e')) = some (tau c x) := by
        show Q.unfolding.step (act c (Q.unfolding.bar (Q.unfolding.cross x e'))) = _
        rw [step_act c hQ, hcx.step_bar hS (k := 0) rfl h1]
        rfl
      have hcτ : Q.unfolding.IsCycle (tau c (Q.unfolding.cross x e')) n :=
        isCycle_act c hQ hS (hcx₁.bar hS)
      obtain ⟨a, a', hla, -⟩ := hcτ.isLeg hS
      obtain ⟨b, b', hlb, -⟩ := (hcx₁.of_orbit hS hy).isLeg hS
      have hyτ : y = tau c (Q.unfolding.cross x e') :=
        step_inj_of_leg hS hlb hla (hstep.trans hτstep.symm)
      exact ih k (by omega) _ hx₁mem (hyτ ▸ hy)

/-- **`-I` fixes no generic cylinder** (Section 14.3, "Families and cylinders", second
paragraph). The hypothesis that the direction is generic is not needed. -/
theorem not_eqvGen_neg (hQ : Q.IsPolygonalDomain) (hrat : Q.IsRational) (hL : Q.LeftOriented)
    (A : Q.unfolding.periodicStates) (_hA : Q.IsGeneric A.1.vel) (c : Q.reflGroup)
    (hc : ∀ z, (c : ℂ ≃ₗᵢ[ℝ] ℂ) z = -z) :
    ¬ Relation.EqvGen Q.unfolding.FamilyStep (actPS hQ hrat c A) A := by
  intro hEq
  have hS := Q.unfolding_isTranslationSurface' hQ hL
  have hW := hS.wellFormed
  obtain ⟨β, n, hcβ, hvel, s₁, hs₁0, hs₁, hAβ⟩ := exists_cycle_of_periodic hS A.2
  obtain ⟨e, e', hl, -⟩ := hcβ.isLeg hS
  have hv := hl.entry.vel_ne_zero
  have hin : Q.unfolding.InBand β (act c A.1) :=
    (inBand_of_eqvGen hS hcβ hEq).2 (by rw [hAβ]; exact Q.unfolding.inBand_fwd hs₁0 hs₁)
  have hrev : (act c A.1).rev = (tau c β).fwd (Q.unfolding.hitTime β - s₁) := by
    rw [hAβ]
    refine State.ext rfl ?_ ?_
    · show (c : ℂ ≃ₗᵢ[ℝ] ℂ) (β.pos + s₁ • β.vel) =
        (c : ℂ ≃ₗᵢ[ℝ] ℂ) (Q.unfolding.hitPoint β) +
          (Q.unfolding.hitTime β - s₁) • (c : ℂ ≃ₗᵢ[ℝ] ℂ) (-β.vel)
      rw [hitPoint_eq, map_add, map_add, map_smul, map_smul, map_neg, sub_smul]
      simp only [smul_neg]
      abel
    · show -((c : ℂ ≃ₗᵢ[ℝ] ℂ) β.vel) = (c : ℂ ≃ₗᵢ[ℝ] ℂ) (-β.vel)
      rw [map_neg]
  obtain ⟨eτ, heτ, -⟩ := isEntry_act c hS (hl.bar hS).entry
  have heτ' : Q.unfolding.IsEntry (tau c β) eτ := heτ
  have hτT : Q.unfolding.hitTime (tau c β) = Q.unfolding.hitTime β := by
    show Q.unfolding.hitTime (act c (Q.unfolding.bar β)) = _
    rw [hitTime_act, hl.hitTime_bar hS]
  have hon : Q.unfolding.OnBand β (act c A.1).rev := by
    rcases hin with h | h
    · exfalso
      obtain ⟨η, hη, γ, ⟨k, hk⟩, s, hs0, hs, hB⟩ := h
      have hcη := (hη η right_mem_uIcc).isCycle hS hcβ
      have h1 : γ.vel = β.vel := hcη.vel_of_orbit hS k γ hk
      have h2 : (act c A.1).vel = γ.vel := by rw [hB]; rfl
      have h3 : (act c A.1).vel = -β.vel := by
        rw [hAβ]
        show (c : ℂ ≃ₗᵢ[ℝ] ℂ) β.vel = -β.vel
        exact hc _
      rw [h3, h1] at h2
      apply hv
      linear_combination (-1 / 2 : ℂ) * h2
    · exact h
  obtain ⟨η₀, hη₀, γ, ⟨k₀, hk₀⟩, s₂, hs₂0, hs₂, hB⟩ := hon
  have hB₀ := hη₀ η₀ right_mem_uIcc
  have hc₀ := hB₀.isCycle hS hcβ
  obtain ⟨eγ, heγ⟩ := hc₀.isEntry_of_orbit hS k₀ γ hk₀
  have hτγ : tau c β = γ :=
    fwd_inj_of_boundary (heτ'.not_mem hW) (heγ.not_mem hW) (by linarith)
      (by rw [hτT]; linarith) hs₂0 hs₂ (hrev.symm.trans hB)
  have hmid : η₀ / 2 ∈ uIcc 0 η₀ := by
    rcases le_total 0 η₀ with h | h
    · rw [uIcc_of_le h]; constructor <;> linarith
    · rw [uIcc_of_ge h]; constructor <;> linarith
  have hBm := hη₀ _ hmid
  have hcm := hBm.isCycle hS hcβ
  obtain ⟨γ₀, hγ₀⟩ := hcβ.exists_orbit k₀
  have hγ : γ = Q.unfolding.slide γ₀ η₀ := by
    have := hB₀.orbit_slide hS hcβ k₀ γ₀ hγ₀
    rw [hk₀] at this
    exact Option.some.inj this
  obtain ⟨f, f', hlγ₀, -⟩ := hcβ.isLeg_of_orbit hS hγ₀
  have hmain : Q.unfolding.orbit (Q.unfolding.slide β (η₀ / 2)) k₀ =
      some (tau c (Q.unfolding.slide β (η₀ / 2))) := by
    obtain ⟨hl', hh⟩ := hBm β (Q.unfolding.mem_cyc_self β) e e' hl
    rw [tau_slide hS hc hl hl' hh, hτγ, hγ,
      hlγ₀.entry.slide_slide hW (hB₀ γ₀ ⟨k₀, hγ₀⟩ f f' hlγ₀).1.entry,
      show η₀ + -(η₀ / 2) = η₀ / 2 by ring]
    exact hBm.orbit_slide hS hcβ k₀ γ₀ hγ₀
  exact no_tau_orbit hQ hL hc hcm k₀ _ (Q.unfolding.mem_cyc_self _) hmain

end Table

end RationalBilliards
