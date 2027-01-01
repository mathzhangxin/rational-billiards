/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.DomainCells

/-!
# The unfolding of a domain with slits, cut into convex cells

`cutSys hQ`: the pieces are `g C`, for `g ∈ G_Q` and a cell `C` of `Q`
(`Sec14_Billiards/DomainCells.lean`); across an edge in the domain one goes to the neighbouring cell
of the same
copy, across an edge in a side to the same cell of the reflected copy, by the translation of the
unfolding.

**`geoSys_cut`: this is a surface of the kind of `Strata/PolygonalStructure.lean`**, for every
rational
polygonal domain; the domain may have slits and corners of any kind.
-/

open Set Filter Topology Metric Function

namespace RationalBilliards
namespace Sat18Cnt

open Sat18 PolySystem Table

/-! ### Reflections and oriented sides -/

lemma linRefl_mul_left {r : ℝ} (hr : r ≠ 0) (d : ℂ) : linRefl (r * d) = linRefl d := by
  have h : Submodule.span ℝ {(r : ℂ) * d} = Submodule.span ℝ {d} := by
    rw [← Complex.real_smul]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 r hr) d
  unfold linRefl; simp only [h]

lemma linRefl_eq_of_parallel {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (h : (u / v).im = 0) :
    linRefl u = linRefl v := by
  obtain ⟨r, rfl⟩ := im_div_eq_zero hv h
  refine linRefl_mul_left (fun h0 => hu (by rw [h0]; simp)) v

lemma orientPres_inv (g : ℂ ≃ₗᵢ[ℝ] ℂ) : OrientPres g⁻¹ ↔ OrientPres g := by
  have h1 : OrientPres (g⁻¹ * g) := by
    rw [inv_mul_cancel]; change Complex.I = Complex.I * 1; rw [mul_one]
  rw [orientPres_mul] at h1; exact h1

lemma orientSide_inv (g : ℂ ≃ₗᵢ[ℝ] ℂ) (e : ℂ × ℂ) : orientSide g⁻¹ (orientSide g e) = e := by
  have h : ∀ z, g⁻¹ (g z) = z := fun z => g.symm_apply_apply z
  unfold orientSide
  by_cases hg : OrientPres g
  · simp only [orientPres_inv, hg, ite_true, h]
  · simp only [orientPres_inv, hg, ite_false, h]

lemma orientSide_swap (g : ℂ ≃ₗᵢ[ℝ] ℂ) (e : ℂ × ℂ) :
    orientSide g (e.2, e.1) = ((orientSide g e).2, (orientSide g e).1) := by
  unfold orientSide; split_ifs <;> rfl

/-- the side of the reflected copy that is glued to a side -/
lemma glued_eq' (g : ℂ ≃ₗᵢ[ℝ] ℂ) {e : ℂ × ℂ} (hne : e.1 ≠ e.2) :
    ((orientSide g e).2 + g (linRefl (e.2 - e.1) e.1 - e.1),
      (orientSide g e).1 + g (linRefl (e.2 - e.1) e.1 - e.1)) =
      orientSide (g * linRefl (e.2 - e.1)) e := by
  have hd : e.2 - e.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hr := linRefl_not_orientPres hd
  have hK := linRefl_sub_eq e
  unfold orientSide
  by_cases hg : OrientPres g
  · have hgr : ¬ OrientPres (g * linRefl (e.2 - e.1)) := by rw [orientPres_mul]; tauto
    simp only [hg, hgr, ↓reduceIte]
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, ← map_add]
    refine Prod.ext ?_ ?_ <;> simp only <;> congr 1 <;>
      first | ring1 | linear_combination hK | linear_combination -hK
  · have hgr : OrientPres (g * linRefl (e.2 - e.1)) := by rw [orientPres_mul]; tauto
    simp only [hg, hgr, ↓reduceIte]
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, ← map_add]
    refine Prod.ext ?_ ?_ <;> simp only <;> congr 1 <;>
      first | ring1 | linear_combination hK | linear_combination -hK

lemma im_orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) (e : ℂ × ℂ) (w : ℂ) :
    (g w / ((orientSide g e).2 - (orientSide g e).1)).im = (w / (e.2 - e.1)).im := by
  obtain ⟨a, ha, h | h⟩ := liso_cases g
  · have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    unfold orientSide
    simp only [orientPres_of_mul h, ↓reduceIte]
    rw [h, h, h, ← mul_sub, mul_div_mul_left _ _ ha0]
  · have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    unfold orientSide
    simp only [not_orientPres_of_conj h, ↓reduceIte]
    rw [h, h, h, ← mul_sub, mul_div_mul_left _ _ ha0, ← map_sub, ← map_div₀, Complex.conj_im,
      ← neg_sub e.2 e.1, div_neg, Complex.neg_im, neg_neg]

variable {Q : Table}

/-! ### The system -/

/-- (D) the table of a cell -/
noncomputable def cTab (hQ : Q.IsPolygonalDomain) (σ : CellIx Q) : Table :=
  cellTable (ds_ne hQ σ.1) (cel_nonempty σ)

lemma mem_cTab (hQ : Q.IsPolygonalDomain) {σ : CellIx Q} {e : ℂ × ℂ} :
    e ∈ (cTab hQ σ).sides ↔ EdgeOf σ e := mem_cellTable _ _

lemma cTab_dom (hQ : Q.IsPolygonalDomain) (σ : CellIx Q) : (cTab hQ σ).IsPolygonalDomain :=
  cellTable_isPolygonalDomain _ _ (cel_bounded hQ σ)

open Classical in
/-- (D) **the unfolding cut into cells** -/
noncomputable def cutSys (hQ : Q.IsPolygonalDomain) : PolySystem (Q.reflGroup × CellIx Q) where
  piece i := (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ) '' cel i.2
  sides i := (cTab hQ i.2).sides.image (orientSide (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ))
  marked _ := ∅
  next i e' :=
    let e := orientSide (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ)⁻¹ e'
    if openSegment ℝ e.1 e.2 ⊆ Q.carrier then (i.1, across i.2 e) else
      if h : linRefl (e.2 - e.1) ∈ Q.reflGroup then (i.1 * ⟨_, h⟩, i.2) else i
  lin _ _ := LinearIsometryEquiv.refl ℝ ℂ
  shift i e' :=
    let e := orientSide (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ)⁻¹ e'
    if openSegment ℝ e.1 e.2 ⊆ Q.carrier then 0 else
      (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ) (linRefl (e.2 - e.1) e.1 - e.1)

variable (hQ : Q.IsPolygonalDomain)

lemma mem_cutSides {i : Q.reflGroup × CellIx Q} {e' : ℂ × ℂ} : e' ∈ (cutSys hQ).sides i ↔
    ∃ e, EdgeOf i.2 e ∧ orientSide (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ) e = e' := by
  simp only [cutSys, Finset.mem_image, mem_cTab hQ]

lemma next_in (i : Q.reflGroup × CellIx Q) {e : ℂ × ℂ} (h : openSegment ℝ e.1 e.2 ⊆ Q.carrier) :
    (cutSys hQ).next i (orientSide (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ) e) = (i.1, across i.2 e) := by
  simp only [cutSys, orientSide_inv, h, ite_true]

lemma shift_in (i : Q.reflGroup × CellIx Q) {e : ℂ × ℂ} (h : openSegment ℝ e.1 e.2 ⊆ Q.carrier) :
    (cutSys hQ).shift i (orientSide (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ) e) = 0 := by
  simp only [cutSys, orientSide_inv, h, ite_true]

include hQ in
lemma refl_mem {σ : CellIx Q} {e : ℂ × ℂ} (he : EdgeOf σ e)
    (h : ¬ openSegment ℝ e.1 e.2 ⊆ Q.carrier) : linRefl (e.2 - e.1) ∈ Q.reflGroup := by
  obtain ⟨m, hm, -, -, h1⟩ := (edge_cases hQ he).resolve_left h
  rw [linRefl_eq_of_parallel he.dir_ne (sub_ne_zero.2 (hQ.side_ne m hm).symm) h1]
  exact Q.linRefl_mem hm

lemma next_mir (i : Q.reflGroup × CellIx Q) {e : ℂ × ℂ} (h : ¬ openSegment ℝ e.1 e.2 ⊆ Q.carrier)
    (hr : linRefl (e.2 - e.1) ∈ Q.reflGroup) :
    (cutSys hQ).next i (orientSide (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ) e) = (i.1 * ⟨_, hr⟩, i.2) := by
  simp only [cutSys, orientSide_inv, h, ite_false, hr, ↓reduceDIte]

lemma shift_mir (i : Q.reflGroup × CellIx Q) {e : ℂ × ℂ} (h : ¬ openSegment ℝ e.1 e.2 ⊆ Q.carrier) :
    (cutSys hQ).shift i (orientSide (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ) e) =
      (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ) (linRefl (e.2 - e.1) e.1 - e.1) := by
  simp only [cutSys, orientSide_inv, h, ite_false]

lemma cut_wellFormed : (cutSys hQ).WellFormed where
  isOpen i := by
    have := ((i.1 : ℂ ≃ₗᵢ[ℝ] ℂ).toHomeomorph.isOpen_image (s := cel i.2)).2 (cTab_dom hQ i.2).isOpen
    simpa [cutSys] using this
  isBounded i := (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ).lipschitzWith.isBounded_image (cTab_dom hQ i.2).isBounded
  frontier_eq i := by
    have h := (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ).toHomeomorph.image_frontier (cel i.2)
    simp only [LinearIsometryEquiv.coe_toHomeomorph] at h
    have h1 : frontier (cel i.2) = ⋃ e ∈ (cTab hQ i.2).sides, segment ℝ e.1 e.2 :=
      (cTab_dom hQ i.2).frontier_eq
    simp only [cutSys]
    rw [← h, h1, Set.image_iUnion₂]
    ext z
    simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
    constructor
    · rintro ⟨e, he, hz⟩
      exact ⟨orientSide i.1 e, ⟨e, he, rfl⟩, by rw [segment_orientSide]; exact hz⟩
    · rintro ⟨_, ⟨e, he, rfl⟩, hz⟩
      exact ⟨e, he, by rw [← segment_orientSide]; exact hz⟩
  side_ne i e₂ he₂ := by
    obtain ⟨e, he, rfl⟩ := (mem_cutSides hQ).1 he₂
    have h := he.ne
    unfold orientSide; split_ifs
    · exact fun h' => h ((i.1 : ℂ ≃ₗᵢ[ℝ] ℂ).injective h')
    · exact fun h' => h ((i.1 : ℂ ≃ₗᵢ[ℝ] ℂ).injective h').symm
  sides_disjoint i e₂ he₂ e₃ he₃ hne := by
    obtain ⟨e, he, rfl⟩ := (mem_cutSides hQ).1 he₂
    obtain ⟨e', he', rfl⟩ := (mem_cutSides hQ).1 he₃
    have hee' : e ≠ e' := fun h => hne (h ▸ rfl)
    rw [openSegment_orientSide, segment_orientSide]
    exact (Set.disjoint_image_iff (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ).injective).2
      ((cTab_dom hQ i.2).sides_disjoint e ((mem_cTab hQ).2 he) e' ((mem_cTab hQ).2 he') hee')
  marked_subset i := by simp [cutSys]

/-- **the cut unfolding is a translation surface** -/
theorem cut_isTranslationSurface : (cutSys hQ).IsTranslationSurface where
  wellFormed := cut_wellFormed hQ
  leftOriented := by
    intro i e₂ he₂ p hp
    obtain ⟨e, he, rfl⟩ := (mem_cutSides hQ).1 he₂
    rw [openSegment_orientSide] at hp
    obtain ⟨p0, hp0, rfl⟩ := hp
    obtain ⟨ε, hε, hε'⟩ := he.left (ds_ne hQ i.2.1) (cel_nonempty i.2) hp0
    refine ⟨ε, hε, fun w hw => ?_⟩
    obtain ⟨w0, rfl⟩ := (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ).surjective w
    rw [LinearIsometryEquiv.norm_map] at hw
    have hmem : (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ) p0 + (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ) w0 ∈ (cutSys hQ).piece i ↔
        p0 + w0 ∈ cel i.2 := by
      rw [← map_add]; exact (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ).injective.mem_set_image
    rw [im_orientSide]
    exact ⟨fun h => hmem.2 ((hε' w0 hw).1 h), fun h h' => (hε' w0 hw).2 h (hmem.1 h')⟩
  lin_eq := fun _ _ _ => rfl
  glued_mem := by
    intro i e₂ he₂
    obtain ⟨e, he, rfl⟩ := (mem_cutSides hQ).1 he₂
    by_cases h : openSegment ℝ e.1 e.2 ⊆ Q.carrier
    · rw [next_in hQ i h, shift_in hQ i h, add_zero, add_zero, ← orientSide_swap]
      exact (mem_cutSides hQ).2 ⟨_, across_edge hQ he h, rfl⟩
    · have hr := refl_mem hQ he h
      rw [next_mir hQ i h hr, shift_mir hQ i h, glued_eq' _ he.ne]
      exact (mem_cutSides hQ).2 ⟨e, he, rfl⟩
  next_next := by
    intro i e₂ he₂
    obtain ⟨e, he, rfl⟩ := (mem_cutSides hQ).1 he₂
    by_cases h : openSegment ℝ e.1 e.2 ⊆ Q.carrier
    · rw [next_in hQ i h, shift_in hQ i h, add_zero, add_zero, ← orientSide_swap]
      have h' : openSegment ℝ (e.2, e.1).1 (e.2, e.1).2 ⊆ Q.carrier := by
        rw [openSegment_symm]; exact h
      rw [next_in hQ (i.1, across i.2 e) h']
      exact Prod.ext rfl (across_across hQ he h)
    · have hr := refl_mem hQ he h
      rw [next_mir hQ i h hr, shift_mir hQ i h, glued_eq' _ he.ne]
      have h1 := next_mir hQ (i.1 * ⟨_, hr⟩, i.2) h hr
      simp only [Subgroup.coe_mul] at h1
      rw [h1]
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      simp [mul_assoc, linRefl_mul_self]
  shift_glued := by
    intro i e₂ he₂
    obtain ⟨e, he, rfl⟩ := (mem_cutSides hQ).1 he₂
    by_cases h : openSegment ℝ e.1 e.2 ⊆ Q.carrier
    · rw [next_in hQ i h, shift_in hQ i h, add_zero, add_zero, ← orientSide_swap]
      have h' : openSegment ℝ (e.2, e.1).1 (e.2, e.1).2 ⊆ Q.carrier := by
        rw [openSegment_symm]; exact h
      rw [shift_in hQ (i.1, across i.2 e) h', neg_zero]
    · have hr := refl_mem hQ he h
      rw [next_mir hQ i h hr, shift_mir hQ i h, glued_eq' _ he.ne]
      have h1 := shift_mir hQ (i.1 * ⟨_, hr⟩, i.2) h
      simp only [Subgroup.coe_mul] at h1
      rw [h1]
      simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, map_sub]
      have h2 : linRefl (e.2 - e.1) (linRefl (e.2 - e.1) e.1) = e.1 := by
        unfold linRefl; exact Submodule.reflection_reflection _ _
      rw [h2]; ring

lemma cut_simpleCorners : (cutSys hQ).SimpleCorners := by
  intro i e he e' he' h
  obtain ⟨f, hf, rfl⟩ := (mem_cutSides hQ).1 he
  obtain ⟨f', hf', rfl⟩ := (mem_cutSides hQ).1 he'
  unfold orientSide at h
  congr 1
  have hL : (cTab hQ i.2).LeftOriented := cellTable_leftOriented _ _
  have hU : (cTab hQ i.2).SimpleCorners := cellTable_simpleCorners _ _
  split_ifs at h with hg
  · exact hf.eq_of_fst hf' (cel_nonempty i.2) ((i.1 : ℂ ≃ₗᵢ[ℝ] ℂ).injective h)
  · exact eq_of_end_eq (cTab_dom hQ i.2) hL hU ((mem_cTab hQ).2 hf) ((mem_cTab hQ).2 hf')
      ((i.1 : ℂ ≃ₗᵢ[ℝ] ℂ).injective h)

/-! ### The cut unfolding is connected -/

/-- (D) linked pieces -/
def Lk (hQ : Q.IsPolygonalDomain) (i j : Q.reflGroup × CellIx Q) : Prop :=
  Relation.ReflTransGen (fun a b => ∃ e ∈ (cutSys hQ).sides a, (cutSys hQ).next a e = b) i j

lemma Lk.symm {i j : Q.reflGroup × CellIx Q} (h : Lk hQ i j) : Lk hQ j i := by
  refine reflTransGen_swap_of ?_ h
  rintro a _ ⟨e, he, rfl⟩
  exact ⟨_, (cut_isTranslationSurface hQ).glued_mem a e he,
    (cut_isTranslationSurface hQ).next_next a e he⟩

/-- a punctured disc is connected -/
lemma isPreconnected_punctured (z : ℂ) (ε : ℝ) : IsPreconnected (ball z ε \ {z}) := by
  have h1 : ball z ε \ {z} = (fun p : ℝ × ℝ => z + p.1 * Complex.exp (p.2 * Complex.I)) ''
      (Ioo 0 ε ×ˢ univ) := by
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : w - z ≠ 0 := sub_ne_zero.2 h2
      refine ⟨(‖w - z‖, (w - z).arg), ⟨⟨norm_pos_iff.2 h3, by rwa [mem_ball_iff_norm] at h1⟩,
        mem_univ _⟩, ?_⟩
      simp only [Complex.norm_mul_exp_arg_mul_I]; ring
    · rintro ⟨⟨r, θ⟩, ⟨⟨h0, h1⟩, -⟩, rfl⟩
      have h2 : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos h0]
      refine ⟨by rw [mem_ball_iff_norm, add_sub_cancel_left, h2]; exact h1, fun h3 => ?_⟩
      have h4 : (r : ℂ) * Complex.exp (θ * Complex.I) = 0 := by
        have : z + (r : ℂ) * Complex.exp (θ * Complex.I) = z := h3
        linear_combination this
      rw [h4, norm_zero] at h2; exact h0.ne h2
  rw [h1]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- a cell with `z` in its closure has points near `z`, different from `z` -/
lemma cell_near {σ : CellIx Q} {z : ℂ} (hz : z ∈ closure (cel σ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ cel σ, q ∈ ball z ε \ {z} := by
  have h1 : IsOpen (cel σ ∩ ball z ε) := isOpen_cell.inter isOpen_ball
  have h2 : (cel σ ∩ ball z ε).Nonempty := by
    obtain ⟨w, hw, hw'⟩ := Metric.mem_closure_iff.1 hz ε hε
    exact ⟨w, hw, by rwa [mem_ball, dist_comm]⟩
  by_contra h3
  push Not at h3
  have h4 : cel σ ∩ ball z ε ⊆ {z} := fun q hq => by
    by_contra h5; exact h3 q hq.1 ⟨hq.2, h5⟩
  have h5 : (cel σ ∩ ball z ε).Finite := (finite_singleton z).subset h4
  exact (infinite_of_mem_nhds h2.some (h1.mem_nhds h2.some_mem)) h5

include hQ in
/-- the cells at a point of the domain are joined through edges at the point -/
lemma cells_at_point {X : Type*} {φ : CellIx Q → X} {z : ℂ} (hz : z ∈ Q.carrier)
    (hφ : ∀ (σ : CellIx Q) (e : ℂ × ℂ), EdgeOf σ e → openSegment ℝ e.1 e.2 ⊆ Q.carrier →
      z ∈ segment ℝ e.1 e.2 → φ σ = φ (across σ e)) {σ σ' : CellIx Q}
    (h : z ∈ closure (cel σ)) (h' : z ∈ closure (cel σ')) : φ σ = φ σ' := by
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1
    ((hQ.isOpen.eventually_mem hz).and (lines_near z))
  obtain ⟨q, hq, hqV⟩ := cell_near h hε
  obtain ⟨q', hq', hqV'⟩ := cell_near h' hε
  exact cells_at hQ (isPreconnected_punctured z ε) (fun w hw => (h1 w hw.1).1) (fun h => h.2 rfl)
    (fun w hw => (h1 w hw.1).2) hφ hqV hqV' (subset_closure hq) (subset_closure hq')

lemma link_cells (g : Q.reflGroup) (σ τ : CellIx Q) : Lk hQ (g, σ) (g, τ) := by
  set φ : CellIx Q → Set (Q.reflGroup × CellIx Q) := fun σ => {j | Lk hQ (g, σ) j} with hφ
  have hstep : ∀ (σ : CellIx Q) (e : ℂ × ℂ), EdgeOf σ e → openSegment ℝ e.1 e.2 ⊆ Q.carrier →
      φ σ = φ (across σ e) := fun σ e he h => by
    have h1 : Lk hQ (g, σ) (g, across σ e) := Relation.ReflTransGen.single
      ⟨orientSide g e, (mem_cutSides hQ).2 ⟨e, he, rfl⟩, next_in hQ (g, σ) h⟩
    ext j
    exact ⟨fun h2 => (Lk.symm hQ h1).trans h2, fun h2 => h1.trans h2⟩
  have hnear : ∀ q : ℂ, ∀ᶠ y in 𝓝 q, ∀ τ : CellIx Q, y ∈ closure (cel τ) → q ∈ closure (cel τ) :=
    fun q => eventually_all.2 fun τ => by
      by_cases h1 : q ∈ closure (cel τ)
      · exact Eventually.of_forall fun _ _ => h1
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h1] with y hy h2 using absurd h2 hy
  obtain ⟨p, hp, hpQ⟩ := σ.2
  obtain ⟨p', hp', hpQ'⟩ := τ.2
  have key := hQ.isConnected.isPreconnected.induction₂ (fun a b => ∀ τ τ' : CellIx Q,
    a ∈ closure (cel τ) → b ∈ closure (cel τ') → φ τ = φ τ') (fun a ha => by
      filter_upwards [(hnear a).filter_mono nhdsWithin_le_nhds] with b hb τ τ' h1 h2
      exact cells_at_point hQ ha (fun σ e he h _ => hstep σ e he h) h1 (hb τ' h2))
    (fun a b c _ hb _ h1 h2 τ τ' h3 h4 => by
      obtain ⟨ρ, hρ⟩ := exists_cell_mem hQ hb
      exact (h1 τ ρ h3 hρ).trans (h2 ρ τ' hρ h4))
    (fun a b _ _ h1 τ τ' h3 h4 => (h1 τ' τ h4 h3).symm) hpQ hpQ' σ τ (subset_closure hp)
      (subset_closure hp')
  have h1 : (g, τ) ∈ φ τ := Relation.ReflTransGen.refl
  rw [← key] at h1; exact h1

include hQ in
/-- each side of the domain is parallel to an edge of a cell that is not in the domain -/
lemma exists_mirror {m : ℂ × ℂ} (hm : m ∈ Q.sides) : ∃ (σ : CellIx Q) (e : ℂ × ℂ), EdgeOf σ e ∧
    ¬ openSegment ℝ e.1 e.2 ⊆ Q.carrier ∧ linRefl (e.2 - e.1) = linRefl (m.2 - m.1) := by
  have hD : m.2 - m.1 ≠ 0 := sub_ne_zero.2 (hQ.side_ne m hm).symm
  have h1 : ∀ k : Ln Q, ((m.2 - m.1) / di k).im ≠ 0 →
      {t : ℝ | hh k (m.1 + t * (m.2 - m.1)) = 0}.Subsingleton := by
    intro k hk x hx y hy
    rw [mem_ofPred_eq, hh, ht_add, im_real_smul_div] at hx hy
    exact mul_right_cancel₀ hk (by linarith)
  have h2 : (⋃ k : Ln Q, {t : ℝ | ((m.2 - m.1) / di k).im ≠ 0 ∧
      hh k (m.1 + t * (m.2 - m.1)) = 0}).Finite := finite_iUnion fun k => by
    by_cases hk : ((m.2 - m.1) / di k).im = 0
    · simp [hk]
    · exact (h1 k hk).finite.subset fun t ht => ht.2
  obtain ⟨t, ⟨ht0, ht1⟩, ht2⟩ := ((Ioo_infinite (zero_lt_one' ℝ)).sdiff h2).nonempty
  set p := m.1 + (t : ℂ) * (m.2 - m.1) with hp
  have hpm : p ∈ openSegment ℝ m.1 m.2 := mem_oseg_iff.2 ⟨t, ht0, ht1, rfl⟩
  have hpf : p ∈ frontier Q.carrier := by
    rw [hQ.frontier_eq]
    exact mem_iUnion₂.2 ⟨m, hm, openSegment_subset_segment ℝ _ _ hpm⟩
  obtain ⟨σ, hσ⟩ := exists_cell hQ (frontier_subset_closure hpf)
  have hpσ : p ∈ frontier (Cell ba (ds σ.1)) := by
    rw [isOpen_cell.frontier_eq]
    refine ⟨hσ, fun h => ?_⟩
    rw [hQ.isOpen.frontier_eq] at hpf
    exact hpf.2 (cell_subset hQ σ h)
  obtain ⟨e, he, hpe⟩ := exists_edge_of_frontier (ds_ne hQ σ.1) (cel_nonempty σ)
    (cel_bounded hQ σ) hpσ
  obtain ⟨k, k1, k2⟩ := IsEdge.exists_line (cel_nonempty σ) he
  have a1 : hh k e.1 = 0 := by simpa [ht_ds, sg_ne] using k1
  have a2 : hh k e.2 = 0 := by simpa [ht_ds, sg_ne] using k2
  have a3 : hh k p = 0 := by
    obtain ⟨s, -, -, hs⟩ := mem_seg_iff.1 hpe
    rw [hs, hh, ht_conv]; rw [hh] at a1 a2; rw [a1, a2]; ring
  have hkm : ((m.2 - m.1) / di k).im = 0 := by
    by_contra h
    exact ht2 (mem_iUnion.2 ⟨k, h, a3⟩)
  have hke := hh_dir a1 a2
  have hpar : linRefl (e.2 - e.1) = linRefl (m.2 - m.1) := by
    rw [linRefl_eq_of_parallel he.dir_ne (di_ne hQ k) hke,
      linRefl_eq_of_parallel hD (di_ne hQ k) hkm]
  refine ⟨σ, e, he, fun hin => ?_, hpar⟩
  -- the edge is on the line of the side and contains inner points of the side
  obtain ⟨r, hr⟩ := im_div_eq_zero (di_ne hQ k) hke
  obtain ⟨r', hr'⟩ := im_div_eq_zero (di_ne hQ k) hkm
  have hr0 : r' ≠ 0 := fun h => hD (by rw [hr', h]; simp)
  have hr0' : (r' : ℂ) ≠ 0 := by exact_mod_cast hr0
  have hE : e.2 - e.1 = ((r / r' : ℝ) : ℂ) * (m.2 - m.1) := by
    rw [hr, hr']; push_cast; field_simp
  obtain ⟨s, hs0, hs1, hs⟩ := mem_seg_iff.1 hpe
  -- move from `p` towards the middle of the edge
  have hcont : Tendsto (fun x : ℝ => t + x * ((1 / 2 - s) * (r / r'))) (𝓝[>] 0) (𝓝 t) := by
    have : ContinuousAt (fun x : ℝ => t + x * ((1 / 2 - s) * (r / r'))) 0 := by fun_prop
    have h4 := this.tendsto
    simp only [zero_mul, add_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  obtain ⟨x, hx1, hx0, hx2⟩ := ((hcont.eventually (Ioo_mem_nhds ht0 ht1)).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  set q := m.1 + ((t + x * ((1 / 2 - s) * (r / r')) : ℝ) : ℂ) * (m.2 - m.1) with hq
  have hqm : q ∈ segment ℝ m.1 m.2 := mem_seg_iff.2 ⟨_, hx1.1.le, hx1.2.le, rfl⟩
  have hqe : q ∈ openSegment ℝ e.1 e.2 := by
    refine mem_oseg_iff.2 ⟨s + x * (1 / 2 - s), by nlinarith, by nlinarith, ?_⟩
    have h5 : q = p + ((x * (1 / 2 - s) : ℝ) : ℂ) * (e.2 - e.1) := by
      rw [hq, hE, hp]; push_cast; ring
    rw [h5, hs]; push_cast; ring
  have h6 : q ∈ frontier Q.carrier := by
    rw [hQ.frontier_eq]; exact mem_iUnion₂.2 ⟨m, hm, hqm⟩
  rw [hQ.isOpen.frontier_eq] at h6
  exact h6.2 (hin hqe)

/-- **the pieces are linked** -/
lemma cut_isLinked : (cutSys hQ).IsLinked := by
  have hstep : ∀ m ∈ Q.sides, ∀ (hr : linRefl (m.2 - m.1) ∈ Q.reflGroup) (g : Q.reflGroup)
      (σ τ : CellIx Q), Lk hQ (g, σ) (g * ⟨linRefl (m.2 - m.1), hr⟩, τ) := fun m hm hr g σ τ => by
    obtain ⟨ρ, e, he, h, hpar⟩ := exists_mirror hQ hm
    have hr' := refl_mem hQ he h
    have h1 : Lk hQ (g, ρ) (g * ⟨linRefl (e.2 - e.1), hr'⟩, ρ) := Relation.ReflTransGen.single
      ⟨orientSide g e, (mem_cutSides hQ).2 ⟨e, he, rfl⟩, next_mir hQ (g, ρ) h hr'⟩
    have h2 : (⟨linRefl (e.2 - e.1), hr'⟩ : Q.reflGroup) = ⟨linRefl (m.2 - m.1), hr⟩ :=
      Subtype.ext hpar
    rw [h2] at h1
    exact ((link_cells hQ g σ ρ).trans h1).trans (link_cells hQ _ ρ τ)
  have key : ∀ x (hx : x ∈ Q.reflGroup), ∀ (g : Q.reflGroup) (σ τ : CellIx Q),
      Lk hQ (g, σ) (g * ⟨x, hx⟩, τ) := by
    intro x hx
    unfold reflGroup at hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨e, he, rfl⟩ := hx
      exact hstep e he _
    | one => intro g σ τ; rw [show g * ⟨1, _⟩ = g from mul_one g]; exact link_cells hQ g σ τ
    | mul x y hx hy ihx ihy =>
      intro g σ τ
      have := Relation.ReflTransGen.trans (ihx g σ σ) (ihy _ σ τ)
      rwa [mul_assoc] at this
    | inv x hx ih =>
      intro g σ τ
      have h1 := ih (g * ⟨x⁻¹, Subgroup.inv_mem _ hx⟩) τ σ
      rw [mul_assoc, show (⟨x⁻¹, Subgroup.inv_mem _ hx⟩ : Q.reflGroup) * ⟨x, hx⟩ = 1 from
        Subtype.ext (inv_mul_cancel x), mul_one] at h1
      exact Lk.symm hQ h1
  rintro ⟨g, σ⟩ ⟨h, τ⟩
  have := key _ (g⁻¹ * h).2 g σ τ
  rwa [show g * ⟨((g⁻¹ * h : Q.reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ), (g⁻¹ * h).2⟩ = h from
    mul_inv_cancel_left g h] at this

/-- **the cut unfolding of a rational polygonal domain is a surface of the kind of
`Strata/PolygonalStructure.lean`** -/
theorem geoSys_cut (hr : Q.IsRational) : GeoSys (cutSys hQ) where
  finite := by
    have := hr.to_subtype
    infer_instance
  nonempty := by
    obtain ⟨z, hz⟩ := hQ.isConnected.nonempty
    exact ⟨(1, (exists_cell_mem hQ hz).choose)⟩
  surf := cut_isTranslationSurface hQ
  simple := cut_simpleCorners hQ
  conn i := (cTab_dom hQ i.2).isConnected.image _ (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ).continuous.continuousOn
  linked := cut_isLinked hQ

end Sat18Cnt
end RationalBilliards
