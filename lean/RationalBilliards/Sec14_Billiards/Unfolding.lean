/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec14_Billiards.Polygon
import Mathlib.Analysis.Complex.Isometry

/-!
# The unfolding of a rational polygonal domain is a translation surface

This proves `Table.unfolding_isTranslationSurface'`: for a rational polygonal domain whose sides
are oriented with the domain on the left, the unfolding `X_Q` of `Sec14_Billiards/Polygon.lean` (one
copy `g Q`
for each `g ∈ G_Q`, glued by translations) satisfies `PolySystem.IsTranslationSurface`
(Section 14.3 of the paper, step "The unfolding"). Everything here is proved.
-/

open Set Complex ComplexConjugate

namespace RationalBilliards

open Table

/-! ### Linear isometries of the plane -/

/-- Every linear isometry of `ℂ` is `z ↦ a z` or `z ↦ a z̄` with `|a| = 1`. -/
lemma liso_cases (g : ℂ ≃ₗᵢ[ℝ] ℂ) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ((∀ z, g z = a * z) ∨ (∀ z, g z = a * conj z)) := by
  obtain ⟨a, h | h⟩ := linear_isometry_complex g
  · exact ⟨a, by simp, Or.inl fun z => by rw [h, rotation_apply]⟩
  · exact ⟨a, by simp, Or.inr fun z => by rw [h]; simp [rotation_apply]⟩

lemma orientPres_iff (g : ℂ ≃ₗᵢ[ℝ] ℂ) : OrientPres g ↔ ∀ z, g (I * z) = I * g z := by
  refine ⟨fun hg z => ?_, fun h => by unfold OrientPres; simpa using h 1⟩
  obtain ⟨a, ha, h | h⟩ := liso_cases g
  · rw [h, h]; ring
  · exfalso
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    unfold OrientPres at hg
    rw [h, h] at hg
    simp at hg
    apply ha0
    have : a * I * 2 = 0 := by linear_combination -hg
    simpa [I_ne_zero] using this

lemma not_orientPres_iff (g : ℂ ≃ₗᵢ[ℝ] ℂ) : ¬ OrientPres g ↔ ∀ z, g (I * z) = -(I * g z) := by
  constructor
  · intro hg z
    obtain ⟨a, ha, h | h⟩ := liso_cases g
    · exact absurd ((orientPres_iff g).2 fun z => by rw [h, h]; ring) hg
    · rw [h, h]; simp; ring
  · intro h hg
    have h1 := h 1
    rw [mul_one, hg] at h1
    have : I * g 1 = 0 := by linear_combination h1 / 2
    have hg1 : g 1 ≠ 0 := by
      intro h0; have := g.norm_map 1; rw [h0] at this; simp at this
    exact hg1 (by simp at this)

lemma orientPres_mul {g h : ℂ ≃ₗᵢ[ℝ] ℂ} :
    OrientPres (g * h) ↔ (OrientPres g ↔ OrientPres h) := by
  by_cases hg : OrientPres g <;> by_cases hh : OrientPres h
  · have : OrientPres (g * h) := (orientPres_iff _).2 fun z => by
      simp [LinearIsometryEquiv.coe_mul, (orientPres_iff h).1 hh, (orientPres_iff g).1 hg]
    tauto
  · have : ¬ OrientPres (g * h) := (not_orientPres_iff _).2 fun z => by
      simp [LinearIsometryEquiv.coe_mul, (not_orientPres_iff h).1 hh, (orientPres_iff g).1 hg]
    tauto
  · have : ¬ OrientPres (g * h) := (not_orientPres_iff _).2 fun z => by
      simp [LinearIsometryEquiv.coe_mul, (orientPres_iff h).1 hh, (not_orientPres_iff g).1 hg]
    tauto
  · have : OrientPres (g * h) := (orientPres_iff _).2 fun z => by
      simp [LinearIsometryEquiv.coe_mul, (not_orientPres_iff h).1 hh,
        (not_orientPres_iff g).1 hg]
    tauto

/-- The reflection in a line fixes the direction of the line. -/
lemma linRefl_self (d : ℂ) : linRefl d d = d := by
  rw [linRefl]
  exact Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self d)

/-- The reflection in a line negates the normal direction. -/
lemma linRefl_I_mul (d : ℂ) : linRefl d (I * d) = -(I * d) := by
  rw [linRefl]
  refine Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, Complex.inner]
  simp [Complex.mul_re, Complex.mul_im]; ring

/-- A reflection reverses orientation. -/
lemma linRefl_not_orientPres {d : ℂ} (hd : d ≠ 0) : ¬ OrientPres (linRefl d) := by
  intro hp
  have h1 := (orientPres_iff _).1 hp d
  rw [linRefl_I_mul, linRefl_self] at h1
  have : I * d = 0 := by linear_combination -h1 / 2
  exact hd (by simpa [I_ne_zero] using this)

lemma linRefl_neg (d : ℂ) : linRefl (-d) = linRefl d := by
  unfold linRefl
  congr 1
  rw [← Set.neg_singleton, Submodule.span_neg]

lemma linRefl_swap (a b : ℂ) : linRefl (a - b) = linRefl (b - a) := by
  rw [← neg_sub, linRefl_neg]

lemma linRefl_mul_self (d : ℂ) : linRefl d * linRefl d = 1 := by
  unfold linRefl; exact Submodule.reflection_mul_reflection _

/-- The translation part of the gluing does not depend on the point of the side. -/
lemma linRefl_sub_eq (e : ℂ × ℂ) :
    linRefl (e.2 - e.1) e.2 - e.2 = linRefl (e.2 - e.1) e.1 - e.1 := by
  have := linRefl_self (e.2 - e.1)
  rw [map_sub] at this
  linear_combination this

/-! ### Images of segments -/

lemma image_segment_liso (g : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) :
    g '' segment ℝ a b = segment ℝ (g a) (g b) := by
  simpa using image_segment ℝ (g.toLinearEquiv.toLinearMap.toAffineMap) a b

lemma image_openSegment_liso (g : ℂ ≃ₗᵢ[ℝ] ℂ) (a b : ℂ) :
    g '' openSegment ℝ a b = openSegment ℝ (g a) (g b) := by
  simpa using image_openSegment ℝ (g.toLinearEquiv.toLinearMap.toAffineMap) a b

namespace Table

lemma segment_orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) (e : ℂ × ℂ) :
    segment ℝ (orientSide g e).1 (orientSide g e).2 = g '' segment ℝ e.1 e.2 := by
  rw [image_segment_liso]; unfold orientSide; split_ifs
  · rfl
  · exact segment_symm ℝ _ _

lemma openSegment_orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) (e : ℂ × ℂ) :
    openSegment ℝ (orientSide g e).1 (orientSide g e).2 = g '' openSegment ℝ e.1 e.2 := by
  rw [image_openSegment_liso]; unfold orientSide; split_ifs
  · rfl
  · exact openSegment_symm ℝ _ _

variable (Q : Table)

lemma linRefl_mem {e : ℂ × ℂ} (he : e ∈ Q.sides) : linRefl (e.2 - e.1) ∈ Q.reflGroup :=
  Subgroup.subset_closure ⟨e, he, rfl⟩

lemma unfolding_next_orientSide (g : Q.reflGroup) {e : ℂ × ℂ} (he : e ∈ Q.sides) :
    Q.unfolding.next g (orientSide g e) = g * ⟨linRefl (e.2 - e.1), Q.linRefl_mem he⟩ := by
  have hd : linRefl ((g : ℂ ≃ₗᵢ[ℝ] ℂ).symm ((orientSide g e).2 - (orientSide g e).1)) =
      linRefl (e.2 - e.1) := by
    unfold orientSide; split_ifs
    · simp [← map_sub]
    · rw [← map_sub, LinearIsometryEquiv.symm_apply_apply, linRefl_swap]
  simp only [unfolding]
  split_ifs with h
  · congr 2
  · exact absurd (hd ▸ Q.linRefl_mem he) h

lemma unfolding_shift_orientSide (g : Q.reflGroup) (e : ℂ × ℂ) :
    Q.unfolding.shift g (orientSide g e) =
      (g : ℂ ≃ₗᵢ[ℝ] ℂ) (linRefl (e.2 - e.1) e.1 - e.1) := by
  simp only [unfolding]
  unfold orientSide; split_ifs
  · simp [← map_sub]
  · simp only [← map_sub, LinearIsometryEquiv.symm_apply_apply]
    rw [linRefl_swap e.1 e.2]
    congr 1
    exact linRefl_sub_eq e

/-! ### The unfolding is a translation surface -/

lemma orientPres_of_mul {g : ℂ ≃ₗᵢ[ℝ] ℂ} {a : ℂ} (h : ∀ z, g z = a * z) : OrientPres g :=
  (orientPres_iff g).2 fun z => by rw [h, h]; ring

lemma not_orientPres_of_conj {g : ℂ ≃ₗᵢ[ℝ] ℂ} {a : ℂ} (h : ∀ z, g z = a * conj z) :
    ¬ OrientPres g :=
  (not_orientPres_iff g).2 fun z => by rw [h, h]; simp; ring

/-- The side of the copy `g r_e` glued to the side `g e` of the copy `g`. -/
lemma glued_eq (g : Q.reflGroup) {e : ℂ × ℂ} (he : e ∈ Q.sides) (hne : e.1 ≠ e.2) :
    ((orientSide g e).2 + (g : ℂ ≃ₗᵢ[ℝ] ℂ) (linRefl (e.2 - e.1) e.1 - e.1),
      (orientSide g e).1 + (g : ℂ ≃ₗᵢ[ℝ] ℂ) (linRefl (e.2 - e.1) e.1 - e.1)) =
      orientSide ((g * ⟨linRefl (e.2 - e.1), Q.linRefl_mem he⟩ : Q.reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) e := by
  have hd : e.2 - e.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hr := linRefl_not_orientPres hd
  have hK := linRefl_sub_eq e
  simp only [Subgroup.coe_mul]
  unfold orientSide
  by_cases hg : OrientPres (g : ℂ ≃ₗᵢ[ℝ] ℂ)
  · have hgr : ¬ OrientPres ((g : ℂ ≃ₗᵢ[ℝ] ℂ) * linRefl (e.2 - e.1)) := by
      rw [orientPres_mul]; tauto
    simp only [hg, hgr, ↓reduceIte]
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, ← map_add]
    refine Prod.ext ?_ ?_ <;> simp only <;> congr 1 <;>
      first | ring1 | linear_combination hK | linear_combination -hK
  · have hgr : OrientPres ((g : ℂ ≃ₗᵢ[ℝ] ℂ) * linRefl (e.2 - e.1)) := by
      rw [orientPres_mul]; tauto
    simp only [hg, hgr, ↓reduceIte]
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, ← map_add]
    refine Prod.ext ?_ ?_ <;> simp only <;> congr 1 <;>
      first | ring1 | linear_combination hK | linear_combination -hK

/-- **The unfolding is a translation surface** (Section 14.3, step "The unfolding"). For a
polygonal domain whose sides are oriented with the domain on the left, the unfolding satisfies
`PolySystem.IsTranslationSurface`. (Finiteness of `G_Q` is not needed for this.) -/
theorem unfolding_isTranslationSurface' (hQ : Q.IsPolygonalDomain) (hL : Q.LeftOriented) :
    Q.unfolding.IsTranslationSurface where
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
  leftOriented := by
    intro g e₂ he₂ p hp
    simp only [unfolding, Finset.mem_image] at he₂
    obtain ⟨e, he, rfl⟩ := he₂
    rw [openSegment_orientSide] at hp
    obtain ⟨p0, hp0, rfl⟩ := hp
    obtain ⟨ε, hε, hε'⟩ := hL e he p0 hp0
    refine ⟨ε, hε, fun w hw => ?_⟩
    set w0 := (g : ℂ ≃ₗᵢ[ℝ] ℂ).symm w with hw0def
    have hw0 : ‖w0‖ < ε := by rw [hw0def, LinearIsometryEquiv.norm_map]; exact hw
    have hgw : (g : ℂ ≃ₗᵢ[ℝ] ℂ) w0 = w := by simp [hw0def]
    have hmem : (g : ℂ ≃ₗᵢ[ℝ] ℂ) p0 + w ∈ (g : ℂ ≃ₗᵢ[ℝ] ℂ) '' Q.carrier ↔
        p0 + w0 ∈ Q.carrier := by
      rw [← hgw, ← map_add]; exact (g : ℂ ≃ₗᵢ[ℝ] ℂ).injective.mem_set_image
    have key : (w / ((orientSide g e).2 - (orientSide g e).1)).im = (w0 / (e.2 - e.1)).im := by
      obtain ⟨a, ha, h | h⟩ := liso_cases (g : ℂ ≃ₗᵢ[ℝ] ℂ)
      · have ha0 : a ≠ 0 := by rintro rfl; simp at ha
        unfold orientSide
        simp only [orientPres_of_mul h, ↓reduceIte]
        rw [← hgw, h, h, h, ← mul_sub, mul_div_mul_left _ _ ha0]
      · have ha0 : a ≠ 0 := by rintro rfl; simp at ha
        unfold orientSide
        simp only [not_orientPres_of_conj h, ↓reduceIte]
        rw [← hgw, h, h, h, ← mul_sub,
          mul_div_mul_left _ _ ha0, ← map_sub, ← map_div₀, Complex.conj_im, ← neg_sub e.2 e.1,
          div_neg, Complex.neg_im, neg_neg]
    simp only [unfolding]
    rw [key]
    exact ⟨fun h => hmem.2 ((hε' w0 hw0).1 h), fun h h' => (hε' w0 hw0).2 h (hmem.1 h')⟩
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

end Table

end RationalBilliards
