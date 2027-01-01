/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.SlitLocalFiniteness
import RationalBilliards.Sec14_Billiards.UnfoldingCylinders
import RationalBilliards.Sec14_Billiards.RectFold
import RationalBilliards.Sec14_Billiards.RectangleCounting

/-!
# Proposition 14.3 for polygonal domains with slits

Paper, Remark 1.5 (1), Proposition 14.3 (tex 5519–5591): `Q` is any bounded connected polygonal
domain with finitely many sides, holes and slits allowed (`Table.IsPolygonalDomain`, without
`Table.LeftOriented`).  A slit is one side of `Q` with `Q` on both of its banks; a billiard
trajectory is reflected at it from either bank, and in the unfolding both banks of the side `g e` of
the copy `g Q` are glued to the opposite banks of the side `g r_e e` of the copy `g r_e Q`.

* `unfolding_isGlued`: the unfolding is a translation surface glued from polygons;
* `finite_families_of_directionG`, `not_eqvGen_negG`: the two geometric facts about its cylinders;
* **`unfolding_identityG`**: `N_Q(R) = |G_Q|⁻¹ N_{X_Q}(R) + O_Q(1)` and `N_Q(R) < ∞`.
-/

open Set

namespace RationalBilliards

namespace Table

open PolySystem

variable {Q : Table}

/-- the reflection in the line spanned by `d`, in the coordinate along `d` -/
lemma linRefl_apply {d : ℂ} (hd : d ≠ 0) (z : ℂ) :
    linRefl d z = d * (starRingEnd ℂ) (z / d) := by
  obtain ⟨c, rfl⟩ : ∃ c, z = c * d := ⟨z / d, (div_mul_cancel₀ _ hd).symm⟩
  rw [mul_div_cancel_right₀ _ hd]
  have h : c * d = c.re • d + c.im • (Complex.I * d) := by
    rw [Complex.real_smul, Complex.real_smul]
    linear_combination -d * Complex.re_add_im c
  rw [h, map_add, map_smul, map_smul, linRefl_self, linRefl_I_mul, Complex.real_smul,
    Complex.real_smul]
  apply Complex.ext <;> simp <;> ring

/-- **the unfolding of a polygonal domain, slits allowed, is a translation surface glued from
polygons** (Section 14.3, step "The unfolding"; finiteness of `G_Q` is not needed) -/
theorem unfolding_isGlued (hQ : Q.IsPolygonalDomain) : Q.unfolding.IsGlued where
  wellFormed :=
    { isOpen := fun g => by
        have := ((g : ℂ ≃ₗᵢ[ℝ] ℂ).toHomeomorph.isOpen_image (s := Q.carrier)).2 hQ.isOpen
        simpa [unfolding] using this
      isBounded := fun g => (g : ℂ ≃ₗᵢ[ℝ] ℂ).lipschitzWith.isBounded_image hQ.isBounded
      frontier_eq := fun g => by
        have h := (g : ℂ ≃ₗᵢ[ℝ] ℂ).toHomeomorph.image_frontier Q.carrier
        simp only [LinearIsometryEquiv.coe_toHomeomorph] at h
        simp only [unfolding]
        rw [← h, hQ.frontier_eq, Set.image_iUnion₂]
        ext z
        simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
        constructor
        · rintro ⟨e, he, hz⟩
          exact ⟨orientSide g e, ⟨e, he, rfl⟩, by rw [segment_orientSide]; exact hz⟩
        · rintro ⟨_, ⟨e, he, rfl⟩, hz⟩
          exact ⟨e, he, by rw [← segment_orientSide]; exact hz⟩
      side_ne := fun g e₂ he₂ => by
        simp only [unfolding, Finset.mem_image] at he₂
        obtain ⟨e, he, rfl⟩ := he₂
        have h := hQ.side_ne e he
        unfold orientSide; split_ifs
        · exact fun h' => h ((g : ℂ ≃ₗᵢ[ℝ] ℂ).injective h')
        · exact fun h' => h ((g : ℂ ≃ₗᵢ[ℝ] ℂ).injective h').symm
      sides_disjoint := fun g e₂ he₂ e₃ he₃ hne => by
        simp only [unfolding, Finset.mem_image] at he₂ he₃
        obtain ⟨e, he, rfl⟩ := he₂
        obtain ⟨e', he', rfl⟩ := he₃
        have hee' : e ≠ e' := fun h => hne (h ▸ rfl)
        rw [openSegment_orientSide, segment_orientSide]
        exact (Set.disjoint_image_iff (g : ℂ ≃ₗᵢ[ℝ] ℂ).injective).2
          (hQ.sides_disjoint e he e' he' hee')
      marked_subset := fun g => by simp [unfolding] }
  near := by
    intro g e₂ he₂ p hp
    simp only [unfolding, Finset.mem_image] at he₂
    obtain ⟨e, he, rfl⟩ := he₂
    rw [openSegment_orientSide] at hp
    obtain ⟨p0, hp0, rfl⟩ := hp
    have hd : e.2 - e.1 ≠ 0 := sub_ne_zero.2 (hQ.side_ne e he).symm
    have hWb := hQ.billiard_wellFormed
    obtain ⟨ε, hε, hball⟩ := exists_half (S := Q.billiard) (i := ()) hWb he hp0
    refine ⟨ε, hε, fun w hw hin => ?_⟩
    obtain ⟨w0, rfl⟩ := (g : ℂ ≃ₗᵢ[ℝ] ℂ).surjective w
    have hw0 : ‖w0‖ < ε := by rwa [LinearIsometryEquiv.norm_map] at hw
    have hin0 : p0 + w0 ∈ Q.carrier := by
      have h1 : (g : ℂ ≃ₗᵢ[ℝ] ℂ) p0 + (g : ℂ ≃ₗᵢ[ℝ] ℂ) w0 ∈ (g : ℂ ≃ₗᵢ[ℝ] ℂ) '' Q.carrier := hin
      rw [← map_add] at h1
      exact (g : ℂ ≃ₗᵢ[ℝ] ℂ).injective.mem_set_image.1 h1
    have him : ((-linRefl (e.2 - e.1) w0) / (e.2 - e.1)).im = (w0 / (e.2 - e.1)).im := by
      rw [linRefl_apply hd, neg_div, mul_div_cancel_left₀ _ hd, Complex.neg_im, Complex.conj_im,
        neg_neg]
    have him0 : (w0 / (e.2 - e.1)).im ≠ 0 := fun h0 =>
      not_mem_piece_of_mem_segment (S := Q.billiard) (i := ()) hWb he
        (openSegment_subset_segment ℝ _ _ ((hball w0 hw0).1 h0)) hin0
    have hout : p0 + -linRefl (e.2 - e.1) w0 ∈ Q.carrier :=
      (hball w0 hw0).2.2 _ (by rw [norm_neg, LinearIsometryEquiv.norm_map]; exact hw0)
        (by rw [him]; exact mul_self_pos.2 him0) hin0
    rw [unfolding_next_orientSide Q g he, unfolding_shift_orientSide]
    refine ⟨_, hout, ?_⟩
    have h2 := linRefl_sub_of_mem_segment (openSegment_subset_segment ℝ _ _ hp0)
    have h3 : linRefl (e.2 - e.1) (linRefl (e.2 - e.1) w0) = w0 := by
      unfold linRefl; exact Submodule.reflection_reflection _ _
    show (g : ℂ ≃ₗᵢ[ℝ] ℂ) (linRefl (e.2 - e.1) (p0 + -linRefl (e.2 - e.1) w0)) = _
    rw [map_add, map_neg, h3, ← map_add, ← map_sub]
    rw [map_sub] at h2
    congr 1
    linear_combination h2
  lin_eq := fun _ _ _ => rfl
  glued_mem := by
    intro g e₂ he₂
    simp only [unfolding, Finset.mem_image] at he₂
    obtain ⟨e, he, rfl⟩ := he₂
    rw [unfolding_next_orientSide Q g he, unfolding_shift_orientSide,
      glued_eq Q g he (hQ.side_ne e he)]
    exact Finset.mem_image.2 ⟨e, he, rfl⟩
  next_next := by
    intro g e₂ he₂
    simp only [unfolding, Finset.mem_image] at he₂
    obtain ⟨e, he, rfl⟩ := he₂
    rw [unfolding_next_orientSide Q g he, unfolding_shift_orientSide,
      glued_eq Q g he (hQ.side_ne e he), unfolding_next_orientSide Q _ he]
    apply Subtype.ext
    simp [mul_assoc, linRefl_mul_self]
  shift_glued := by
    intro g e₂ he₂
    simp only [unfolding, Finset.mem_image] at he₂
    obtain ⟨e, he, rfl⟩ := he₂
    rw [unfolding_next_orientSide Q g he, unfolding_shift_orientSide,
      glued_eq Q g he (hQ.side_ne e he), unfolding_shift_orientSide]
    simp only [Subgroup.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, map_sub]
    have h2 : linRefl (e.2 - e.1) (linRefl (e.2 - e.1) e.1) = e.1 := by
      unfold linRefl; exact Submodule.reflection_reflection _ _
    rw [h2]; ring

/-- **Finitely many cylinders in each direction** (Section 14.3, "Excluded directions"). -/
theorem finite_families_of_directionG (hQ : Q.IsPolygonalDomain) (hrat : Q.IsRational)
    (v : ℂ) :
    {F : Q.unfolding.Family |
      ∃ A : Q.unfolding.periodicStates, Q.unfolding.fam A = F ∧ A.1.vel = v}.Finite := by
  have : Finite Q.reflGroup := hrat.to_subtype
  exact PolySystem.finite_families_of_directionG (unfolding_isGlued hQ) v

lemma isEntry_actG (c : Q.reflGroup) {x : State Q.reflGroup} {e : ℂ × ℂ}
    (h : Q.unfolding.IsEntryG x e) :
    ∃ e', Q.unfolding.IsEntryG (act c x) e' ∧
      openSegment ℝ e'.1 e'.2 = (c : ℂ ≃ₗᵢ[ℝ] ℂ) '' openSegment ℝ e.1 e.2 := by
  obtain ⟨e', he', hseg⟩ := exists_side_act c h.mem
  have hpos : (act c x).pos ∈ openSegment ℝ e'.1 e'.2 := by
    rw [hseg]
    exact Set.mem_image_of_mem _ h.pos
  refine ⟨e', ⟨he', hpos, ?_⟩, hseg⟩
  rw [hitTime_act]; exact h.hitTime_pos

lemma isCycle_actG (c : Q.reflGroup) (hQ : Q.IsPolygonalDomain)
    {x : State Q.reflGroup} {n : ℕ}
    (h : Q.unfolding.IsCycleG x n) : Q.unfolding.IsCycleG (act c x) n := by
  obtain ⟨e, he⟩ := h.entry
  obtain ⟨e', he', -⟩ := isEntry_actG c he
  exact ⟨h.pos, ⟨e', he'⟩, by rw [orbit_act hQ, h.orbit]; rfl⟩

/-- `τ` reverses the transverse coordinate. -/
lemma tau_slideG (hS : Q.unfolding.IsGlued) {c : Q.reflGroup}
    (hc : ∀ z, (c : ℂ ≃ₗᵢ[ℝ] ℂ) z = -z) {x : State Q.reflGroup} {e e' : ℂ × ℂ}
    (hl : Q.unfolding.IsLegG x e e') {η : ℝ}
    (hl' : Q.unfolding.IsLegG (Q.unfolding.slideG x η) e e')
    (hh : Q.unfolding.hitPoint (Q.unfolding.slideG x η) =
      Q.unfolding.hitPoint x + sideDisp x.vel (e'.2 - e'.1) η) :
    tau c (Q.unfolding.slideG x η) = Q.unfolding.slideG (tau c x) (-η) := by
  have hW := hS.wellFormed
  obtain ⟨e'', he'', hseg⟩ := isEntry_actG c (hl.bar hS).entry
  have he''τ : Q.unfolding.IsEntryG (tau c x) e'' := he''
  have hτv : (tau c x).vel = x.vel := by
    show (c : ℂ ≃ₗᵢ[ℝ] ℂ) (-x.vel) = x.vel
    rw [hc, neg_neg]
  rw [he''τ.slide_eq hW]
  refine State.ext rfl ?_ rfl
  show (c : ℂ ≃ₗᵢ[ℝ] ℂ) (Q.unfolding.hitPoint (Q.unfolding.slideG x η)) =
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
    have := he''τ.im_ne hW
    rw [hτv] at this
    exact im_div_symm_ne this
  have hwv : ((c : ℂ ≃ₗᵢ[ℝ] ℂ) (sideDisp x.vel (e'.2 - e'.1) η) / x.vel).im = -η := by
    rw [hc, neg_div, Complex.neg_im, sideDisp_im _ _ _ (im_div_symm_ne (hl.exit_im_ne hW))]
  rw [eq_sideDisp hd'' hx'' h0, hwv]

/-- No state of a cycle is carried by `τ` (for `c = -I`) to a state further along the cycle:
following the pieces along the cycle, the middle would give either `c g = g` or `c g = g ρ` with
`ρ` a reflection in a side. -/
lemma no_tau_orbitG (hQ : Q.IsPolygonalDomain) {c : Q.reflGroup}
    (hc : ∀ z, (c : ℂ ≃ₗᵢ[ℝ] ℂ) z = -z) {β : State Q.reflGroup} {n : ℕ}
    (hcβ : Q.unfolding.IsCycleG β n) :
    ∀ k, ∀ x ∈ Q.unfolding.cyc β, Q.unfolding.orbit x k = some (tau c x) → False := by
  have hS := unfolding_isGlued hQ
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
      have hcτ : Q.unfolding.IsCycleG (tau c (Q.unfolding.cross x e')) n :=
        isCycle_actG c hQ (hcx₁.bar hS)
      obtain ⟨a, a', hla, -⟩ := hcτ.isLeg hS
      obtain ⟨b, b', hlb, -⟩ := (hcx₁.of_orbit hS hy).isLeg hS
      have hyτ : y = tau c (Q.unfolding.cross x e') :=
        step_inj_of_legG hS hlb hla (hstep.trans hτstep.symm)
      exact ih k (by omega) _ hx₁mem (hyτ ▸ hy)

/-- **`-I` fixes no generic cylinder** (Section 14.3, "Families and cylinders", second
paragraph). The hypothesis that the direction is generic is not needed. -/
theorem not_eqvGen_negG (hQ : Q.IsPolygonalDomain) (hrat : Q.IsRational)
    (A : Q.unfolding.periodicStates) (_hA : Q.IsGeneric A.1.vel) (c : Q.reflGroup)
    (hc : ∀ z, (c : ℂ ≃ₗᵢ[ℝ] ℂ) z = -z) :
    ¬ Relation.EqvGen Q.unfolding.FamilyStep (actPS hQ hrat c A) A := by
  intro hEq
  have hS := unfolding_isGlued hQ
  have hW := hS.wellFormed
  obtain ⟨β, n, hcβ, hvel, s₁, hs₁0, hs₁, hAβ⟩ := exists_cycle_of_periodicG hS A.2
  obtain ⟨e, e', hl, -⟩ := hcβ.isLeg hS
  have hv := hl.entry.vel_ne_zero hW
  have hin : Q.unfolding.InBandG β (act c A.1) :=
    (inBand_of_eqvGenG hS hcβ hEq).2 (by rw [hAβ]; exact Q.unfolding.inBand_fwdG hs₁0 hs₁)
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
  obtain ⟨eτ, heτ, -⟩ := isEntry_actG c (hl.bar hS).entry
  have heτ' : Q.unfolding.IsEntryG (tau c β) eτ := heτ
  have hτT : Q.unfolding.hitTime (tau c β) = Q.unfolding.hitTime β := by
    show Q.unfolding.hitTime (act c (Q.unfolding.bar β)) = _
    rw [hitTime_act, hl.hitTime_bar hS]
  have hon : Q.unfolding.OnBandG β (act c A.1).rev := by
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
  have hγ : γ = Q.unfolding.slideG γ₀ η₀ := by
    have := hB₀.orbit_slide hS hcβ k₀ γ₀ hγ₀
    rw [hk₀] at this
    exact Option.some.inj this
  obtain ⟨f, f', hlγ₀, -⟩ := hcβ.isLeg_of_orbit hS hγ₀
  have hmain : Q.unfolding.orbit (Q.unfolding.slideG β (η₀ / 2)) k₀ =
      some (tau c (Q.unfolding.slideG β (η₀ / 2))) := by
    obtain ⟨hl', hh⟩ := hBm β (Q.unfolding.mem_cyc_self β) e e' hl
    rw [tau_slideG hS hc hl hl' hh, hτγ, hγ,
      hlγ₀.entry.slide_slide hW (hB₀ γ₀ ⟨k₀, hγ₀⟩ f f' hlγ₀).1.entry,
      show η₀ + -(η₀ / 2) = η₀ / 2 by ring]
    exact hBm.orbit_slide hS hcβ k₀ γ₀ hγ₀
  exact no_tau_orbitG hQ hc hcm k₀ _ (Q.unfolding.mem_cyc_self _) hmain

/-- **Proposition 14.3** (unfolding identity) for polygonal domains with holes and slits, in
unnormalized lengths: `N_Q(R)` is finite and `N_Q(R) = |G_Q|⁻¹ N_{X_Q}(R) + O_Q(1)`. -/
theorem unfolding_identityG (hQ : Q.IsPolygonalDomain) (hrat : Q.IsRational) :
    (∀ R, (Q.billiard.familiesUpTo R).Finite) ∧
      ∃ K, ∀ R, |(Q.N R : ℝ) - (Q.unfolding.count R : ℝ) / Q.groupOrder| ≤ K := by
  have : Finite Q.reflGroup := hrat.to_subtype
  exact unfolding_count hQ hrat (finite_familiesUpToG (unfolding_isGlued hQ))
    (free_of_neg hQ hrat fun A hA c hc => not_eqvGen_negG hQ hrat A hA c hc)
    (finite_nonGeneric_families hrat fun v => finite_families_of_directionG hQ hrat v)

end Table

end RationalBilliards
