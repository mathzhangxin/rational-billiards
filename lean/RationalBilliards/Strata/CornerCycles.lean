/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.PolygonBoundary

/-!
# Turning around a point of a polygonal surface

On the boundary points of the pieces of a polygonal surface with simple corners there is a map
`rot`: turn counterclockwise around the point, through the piece, up to the incoming side, and cross
it.  Proved:

* `exists_data`: at every boundary point one side leaves, one arrives, with one sector between them;
* `rot_injective`, `mem_periodicPts`: `rot` is injective and every point is periodic.

So the points of the glued surface are the cycles of `rot`, and the sectors of a cycle fit together
to a cone.
-/

open Set Filter Topology Metric Function

namespace RationalBilliards
namespace Sat18

open PolySystem

variable {ι : Type*} {S : PolySystem ι}

lemma segment_sub_frontier (hS : S.WellFormed) {i : ι} {e : ℂ × ℂ} (he : e ∈ S.sides i) :
    segment ℝ e.1 e.2 ⊆ frontier (S.piece i) := by
  rw [hS.frontier_eq]; exact fun z hz => mem_iUnion₂.2 ⟨e, he, hz⟩

/-- a start of a side is in no open side -/
lemma eq_end_of_in (hS : S.WellFormed) {i : ι} {e f : ℂ × ℂ} (he : e ∈ S.sides i)
    (hf : In S i e.1 f) : f.2 = e.1 := by
  obtain ⟨h1, h2, h3⟩ := hf
  by_contra hne
  have h4 := mem_openSegment_of_ne_left_right (Ne.symm h3) hne h2
  by_cases h : f = e
  · subst h; exact h3 rfl
  · exact Set.disjoint_left.1 (hS.sides_disjoint i f h1 e he h) h4 (left_mem_segment ℝ _ _)

/-- at every end of a side another side starts -/
lemma exists_start' (hW : S.WellFormed) (hL : S.LeftOriented)
    (hU : S.SimpleCorners) {i : ι} {f : ℂ × ℂ}
    (hf : f ∈ S.sides i) : ∃ e ∈ S.sides i, e.1 = f.2 := by
  have h1 : ∀ e : {e : ℂ × ℂ // e ∈ S.sides i}, ∃ f : {e : ℂ × ℂ // e ∈ S.sides i},
      f.1.2 = e.1.1 := fun e => by
    have hne := hW.side_ne i _ e.2
    have ho : Out S i e.1.1 e.1 := ⟨e.2, left_mem_segment ℝ _ _, hne⟩
    obtain ⟨θ, hθ⟩ := exists_angle (sub_ne_zero.2 hne.symm)
    obtain ⟨-, -, g, hg, -⟩ := sector' hW hL ho hθ
    exact ⟨⟨g, hg.1⟩, eq_end_of_in hW e.2 hg⟩
  choose φ hφ using h1
  have h2 : Injective φ := fun a b h => Subtype.ext
    (hU i _ a.2 _ b.2 (by rw [← hφ, ← hφ, h]))
  obtain ⟨e, he⟩ := Finite.injective_iff_surjective.1 h2 ⟨f, hf⟩
  exact ⟨e.1, e.2, by rw [← hφ, he]⟩

/-- sides that end at the same point are equal -/
lemma eq_of_end_eq' (hW : S.WellFormed) (hL : S.LeftOriented)
    (hU : S.SimpleCorners) {i : ι} {f f' : ℂ × ℂ}
    (hf : f ∈ S.sides i) (hf' : f' ∈ S.sides i) (h : f.2 = f'.2) : f = f' := by
  have h1 : ∀ e : {e : ℂ × ℂ // e ∈ S.sides i}, ∃ f : {e : ℂ × ℂ // e ∈ S.sides i},
      f.1.1 = e.1.2 := fun e => by
    obtain ⟨g, hg, h⟩ := exists_start' hW hL hU e.2
    exact ⟨⟨g, hg⟩, h⟩
  choose φ hφ using h1
  have h2 : Surjective φ := fun e => by
    have hne := hW.side_ne i _ e.2
    obtain ⟨θ, hθ⟩ := exists_angle (sub_ne_zero.2 hne.symm)
    obtain ⟨-, -, g, hg, -⟩ := sector' hW hL ⟨e.2, left_mem_segment ℝ _ _, hne⟩ hθ
    refine ⟨⟨g, hg.1⟩, Subtype.ext (hU i _ (φ _).2 _ e.2 ?_)⟩
    rw [hφ]; exact eq_end_of_in hW e.2 hg
  have h3 := Finite.injective_iff_surjective.2 h2
  have h4 : φ ⟨f, hf⟩ = φ ⟨f', hf'⟩ := Subtype.ext
    (hU i _ (φ _).2 _ (φ _).2 (by rw [hφ, hφ]; exact h))
  exact congrArg Subtype.val (h3 h4)

lemma exists_start (hS : S.IsTranslationSurface) (hU : S.SimpleCorners) {i : ι} {f : ℂ × ℂ}
    (hf : f ∈ S.sides i) : ∃ e ∈ S.sides i, e.1 = f.2 :=
  exists_start' hS.wellFormed hS.leftOriented hU hf

lemma eq_of_end_eq (hS : S.IsTranslationSurface) (hU : S.SimpleCorners) {i : ι} {f f' : ℂ × ℂ}
    (hf : f ∈ S.sides i) (hf' : f' ∈ S.sides i) (h : f.2 = f'.2) : f = f' :=
  eq_of_end_eq' hS.wellFormed hS.leftOriented hU hf hf' h

lemma in_unique (hS : S.IsTranslationSurface) (hU : S.SimpleCorners) {i : ι} {v : ℂ}
    {e e' : ℂ × ℂ} (h : In S i v e) (h' : In S i v e') : e = e' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  by_contra hne
  by_cases hv : v = e.2
  · by_cases hv' : v = e'.2
    · exact hne (eq_of_end_eq hS hU h1 h1' (hv.symm.trans hv'))
    · exact Set.disjoint_left.1 (hS.wellFormed.sides_disjoint i e' h1' e h1 (Ne.symm hne))
        (mem_openSegment_of_ne_left_right (Ne.symm h3') (Ne.symm hv') h2') h2
  · exact Set.disjoint_left.1 (hS.wellFormed.sides_disjoint i e h1 e' h1' hne)
      (mem_openSegment_of_ne_left_right (Ne.symm h3) (Ne.symm hv) h2) h2'

lemma exists_out (hS : S.IsTranslationSurface) (hU : S.SimpleCorners) {i : ι} {v : ℂ}
    (hv : v ∈ frontier (S.piece i)) : ∃ e, Out S i v e := by
  rw [hS.wellFormed.frontier_eq, mem_iUnion₂] at hv
  obtain ⟨e, he, h⟩ := hv
  by_cases h1 : v = e.2
  · obtain ⟨g, hg, h2⟩ := exists_start hS hU he
    have h3 : v = g.1 := h1.trans h2.symm
    exact ⟨g, hg, h3 ▸ left_mem_segment ℝ _ _, h3 ▸ hS.wellFormed.side_ne i g hg⟩
  · exact ⟨e, he, h, h1⟩

/-- **the sector of a piece at a boundary point** -/
lemma exists_data (hS : S.IsTranslationSurface) (hU : S.SimpleCorners) {i : ι} {v : ℂ}
    (hv : v ∈ frontier (S.piece i)) : ∃ (e f : ℂ × ℂ) (α : ℝ), Out S i v e ∧ In S i v f ∧ 0 < α ∧
      α < 2 * Real.pi ∧ ∀ θ, Ang θ (e.2 - e.1) → Ang (θ + α) (f.1 - f.2) ∧
        ∃ ε > 0, ∀ r ∈ Ioo 0 ε, (∀ φ ∈ Ioo θ (θ + α), v + pol r φ ∈ S.piece i) ∧
          (∀ φ ∈ Ioo (θ + α) (θ + 2 * Real.pi), v + pol r φ ∉ closure (S.piece i)) ∧
          v + pol r θ ∈ openSegment ℝ e.1 e.2 ∧ v + pol r (θ + α) ∈ openSegment ℝ f.1 f.2 := by
  obtain ⟨e, he⟩ := exists_out hS hU hv
  obtain ⟨θ₀, hθ₀⟩ := exists_angle (sub_ne_zero.2 (hS.wellFormed.side_ne i _ he.1).symm)
  obtain ⟨θ₁, h1, f, hf, hf', -, ε₁, hε₁, h2⟩ := sector hS he hθ₀
  obtain ⟨ε₂, hε₂, h3⟩ := not_mem_closure hS hU he hθ₀ h1 hf hf'
  obtain ⟨ε₃, hε₃, h4⟩ := ray_iff hS.wellFormed i v
  refine ⟨e, f, θ₁ - θ₀, he, hf, by linarith [h1.1], by linarith [h1.2], fun θ hθ => ?_⟩
  obtain ⟨k, hk⟩ := hθ.unique hθ₀
  have e1 : θ + (θ₁ - θ₀) = θ₁ + k * (2 * Real.pi) := by rw [hk]; ring
  have hf1 : Ang (θ + (θ₁ - θ₀)) (f.1 - f.2) := by rw [e1]; exact hf'.add_int k
  have e2 : ∀ r φ, pol r φ = pol r (φ - k * (2 * Real.pi)) := fun r φ => by
    rw [← pol_add_int r (φ - k * (2 * Real.pi)) k]; congr 1; ring
  refine ⟨hf1, min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun r hr => ?_⟩
  obtain ⟨hr0, hr⟩ := hr
  rw [lt_min_iff, lt_min_iff] at hr
  refine ⟨fun φ hφ => ?_, fun φ hφ => ?_, (h4 r hr0 hr.2.2 _).2.1 e he hθ,
    (h4 r hr0 hr.2.2 _).2.2 f hf hf1⟩
  · rw [e2]
    exact h2 r ⟨hr0, hr.1⟩ _ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  · rw [e2]
    exact h3 r ⟨hr0, hr.2.1⟩ _ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩

/-! ### The turn -/

variable (S) in
/-- (D) the boundary points of the pieces -/
abbrev Fr : Type _ := {a : ι × ℂ // a.2 ∈ frontier (S.piece a.1)}

/-- (D) the outgoing side -/
noncomputable def sOut (hS : S.IsTranslationSurface) (hU : S.SimpleCorners) (a : Fr S) : ℂ × ℂ :=
  (exists_data hS hU a.2).choose

/-- (D) the incoming side -/
noncomputable def sIn (hS : S.IsTranslationSurface) (hU : S.SimpleCorners) (a : Fr S) : ℂ × ℂ :=
  (exists_data hS hU a.2).choose_spec.choose

/-- (D) the angle of the piece -/
noncomputable def ang (hS : S.IsTranslationSurface) (hU : S.SimpleCorners) (a : Fr S) : ℝ :=
  (exists_data hS hU a.2).choose_spec.choose_spec.choose

variable (hS : S.IsTranslationSurface) (hU : S.SimpleCorners)

lemma data_spec (a : Fr S) : Out S a.1.1 a.1.2 (sOut hS hU a) ∧ In S a.1.1 a.1.2 (sIn hS hU a) ∧
    0 < ang hS hU a ∧ ang hS hU a < 2 * Real.pi ∧ ∀ θ, Ang θ ((sOut hS hU a).2 - (sOut hS hU a).1) →
      Ang (θ + ang hS hU a) ((sIn hS hU a).1 - (sIn hS hU a).2) ∧
        ∃ ε > 0, ∀ r ∈ Ioo 0 ε,
          (∀ φ ∈ Ioo θ (θ + ang hS hU a), a.1.2 + pol r φ ∈ S.piece a.1.1) ∧
          (∀ φ ∈ Ioo (θ + ang hS hU a) (θ + 2 * Real.pi),
            a.1.2 + pol r φ ∉ closure (S.piece a.1.1)) ∧
          a.1.2 + pol r θ ∈ openSegment ℝ (sOut hS hU a).1 (sOut hS hU a).2 ∧
          a.1.2 + pol r (θ + ang hS hU a) ∈ openSegment ℝ (sIn hS hU a).1 (sIn hS hU a).2 :=
  (exists_data hS hU a.2).choose_spec.choose_spec.choose_spec

lemma add_mem_segment_glue {i : ι} {e : ℂ × ℂ} {v : ℂ} (hv : v ∈ segment ℝ e.1 e.2) :
    v + S.shift i e ∈ segment ℝ (S.glue i e).1 (S.glue i e).2 := by
  have h : segment ℝ (S.glue i e).1 (S.glue i e).2 = segment ℝ (S.shift i e + e.1)
      (S.shift i e + e.2) := by
    rw [segment_symm]; unfold glue; dsimp only; rw [add_comm e.1, add_comm e.2]
  rw [h, add_comm v]
  exact (mem_segment_translate ℝ (S.shift i e)).2 hv

/-- (D) **the turn**: through the piece to the incoming side, and across it -/
noncomputable def rot (a : Fr S) : Fr S :=
  ⟨(S.next a.1.1 (sIn hS hU a), a.1.2 + S.shift a.1.1 (sIn hS hU a)),
    segment_sub_frontier hS.wellFormed (hS.glued_mem _ _ (data_spec hS hU a).2.1.1)
      (add_mem_segment_glue (data_spec hS hU a).2.1.2.1)⟩

variable (S) in
/-- (D) gluing across a side: the point `v` of the side `e` of the piece `i` is the point
`v + shift i e` of the piece `next i e` -/
def GStep (a b : ι × ℂ) : Prop :=
  ∃ e ∈ S.sides a.1, a.2 ∈ segment ℝ e.1 e.2 ∧ b = (S.next a.1 e, a.2 + S.shift a.1 e)

include hS in
lemma glue_glue {i : ι} {e : ℂ × ℂ} (he : e ∈ S.sides i) :
    S.glue i e ∈ S.sides (S.next i e) ∧ S.next (S.next i e) (S.glue i e) = i ∧
      S.shift (S.next i e) (S.glue i e) = -S.shift i e :=
  ⟨hS.glued_mem i e he, hS.next_next i e he, hS.shift_glued i e he⟩

lemma out_glue {i : ι} {e : ℂ × ℂ} {v : ℂ} (h : In S i v e) (hS : S.IsTranslationSurface) :
    Out S (S.next i e) (v + S.shift i e) (S.glue i e) := by
  refine ⟨hS.glued_mem i e h.1, add_mem_segment_glue h.2.1, fun h1 => h.2.2 ?_⟩
  exact add_right_cancel (show v + S.shift i e = e.1 + S.shift i e from h1)

lemma in_glue {i : ι} {e : ℂ × ℂ} {v : ℂ} (h : Out S i v e) (hS : S.IsTranslationSurface) :
    In S (S.next i e) (v + S.shift i e) (S.glue i e) := by
  refine ⟨hS.glued_mem i e h.1, add_mem_segment_glue h.2.1, fun h1 => h.2.2 ?_⟩
  exact add_right_cancel (show v + S.shift i e = e.2 + S.shift i e from h1)

/-- the side by which the turn enters the next piece -/
lemma sOut_rot (a : Fr S) : sOut hS hU (rot hS hU a) = S.glue a.1.1 (sIn hS hU a) :=
  out_unique hS.wellFormed hU (data_spec hS hU (rot hS hU a)).1
    (out_glue (data_spec hS hU a).2.1 hS)

/-- the directions around the point fit together -/
lemma ang_rot {a : Fr S} {θ : ℝ} (h : Ang θ ((sOut hS hU a).2 - (sOut hS hU a).1)) :
    Ang (θ + ang hS hU a) ((sOut hS hU (rot hS hU a)).2 - (sOut hS hU (rot hS hU a)).1) := by
  rw [sOut_rot]
  have := ((data_spec hS hU a).2.2.2.2 θ h).1
  unfold glue
  simpa using this

lemma gstep_rot (a : Fr S) : GStep S a.1 (rot hS hU a).1 :=
  ⟨sIn hS hU a, (data_spec hS hU a).2.1.1, (data_spec hS hU a).2.1.2.1, rfl⟩

lemma mem_frontier_of_gstep (hS : S.IsTranslationSurface) {a b : ι × ℂ} (h : GStep S a b) :
    a.2 ∈ frontier (S.piece a.1) ∧ b.2 ∈ frontier (S.piece b.1) := by
  obtain ⟨e, he, hv, rfl⟩ := h
  exact ⟨segment_sub_frontier hS.wellFormed he hv,
    segment_sub_frontier hS.wellFormed (hS.glued_mem _ _ he) (add_mem_segment_glue hv)⟩

/-- **gluing across a side is the turn or its inverse** -/
lemma gstep_cases {a b : Fr S} (h : GStep S a.1 b.1) : b = rot hS hU a ∨ a = rot hS hU b := by
  obtain ⟨⟨i, v⟩, ha⟩ := a
  obtain ⟨⟨j, w⟩, hb⟩ := b
  obtain ⟨e, he, hv, h⟩ := h
  dsimp only at he hv h
  by_cases h1 : v = e.1
  · right
    have ho : Out S i v e := ⟨he, hv, by rw [h1]; exact hS.wellFormed.side_ne i e he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have h2 : sIn hS hU ⟨(S.next i e, v + S.shift i e), hb⟩ = S.glue i e :=
      in_unique hS hU (data_spec hS hU ⟨(S.next i e, v + S.shift i e), hb⟩).2.1 (in_glue ho hS)
    obtain ⟨-, h3, h4⟩ := glue_glue hS he
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change i = S.next (S.next i e) (sIn hS hU _)
      rw [h2, h3]
    · change v = v + S.shift i e + S.shift (S.next i e) (sIn hS hU _)
      rw [h2, h4]; ring
  · left
    have h2 : sIn hS hU ⟨(i, v), ha⟩ = e :=
      in_unique hS hU (data_spec hS hU ⟨(i, v), ha⟩).2.1 ⟨he, hv, h1⟩
    refine Subtype.ext ?_
    refine h.trans ?_
    change _ = (S.next i (sIn hS hU _), v + S.shift i (sIn hS hU _))
    rw [h2]

lemma rot_injective : Injective (rot hS hU) := by
  intro a b h
  have h1 := sOut_rot hS hU a
  have h2 := sOut_rot hS hU b
  rw [h, h2] at h1
  have ha := glue_glue hS (data_spec hS hU a).2.1.1
  have hb := glue_glue hS (data_spec hS hU b).2.1.1
  have h3 : S.next a.1.1 (sIn hS hU a) = S.next b.1.1 (sIn hS hU b) :=
    congrArg (fun c : Fr S => c.1.1) h
  have h4 : a.1.2 + S.shift a.1.1 (sIn hS hU a) = b.1.2 + S.shift b.1.1 (sIn hS hU b) :=
    congrArg (fun c : Fr S => c.1.2) h
  rw [← h1, h3] at ha
  have h5 : S.shift a.1.1 (sIn hS hU a) = S.shift b.1.1 (sIn hS hU b) :=
    neg_injective (ha.2.2.symm.trans hb.2.2)
  refine Subtype.ext (Prod.ext (ha.2.1.symm.trans hb.2.1) ?_)
  rw [h5] at h4; exact add_right_cancel h4

variable (S) in
/-- (D) the corners -/
def Vert : Set (Fr S) := {a | ∃ e ∈ S.sides a.1.1, a.1.2 = e.1}

lemma finite_vert [Finite ι] : (Vert S).Finite := by
  have h1 : (⋃ i, (fun e : ℂ × ℂ => (i, e.1)) '' (S.sides i : Set (ℂ × ℂ))).Finite :=
    finite_iUnion fun i => (S.sides i).finite_toSet.image _
  refine Finite.of_finite_image (f := Subtype.val) (h1.subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨⟨⟨i, v⟩, ha⟩, ⟨e, he, h⟩, rfl⟩
  exact mem_iUnion.2 ⟨i, e, he, Prod.ext rfl h.symm⟩

lemma rot_mem_vert {a : Fr S} (ha : a ∈ Vert S) : rot hS hU a ∈ Vert S := by
  obtain ⟨e, he, h⟩ := ha
  have h1 := (data_spec hS hU a).2.1
  rw [h] at h1
  have h2 := eq_end_of_in hS.wellFormed he h1
  refine ⟨_, hS.glued_mem _ _ h1.1, ?_⟩
  change a.1.2 + _ = _ + _
  rw [h, h2]

/-- inside a side the two sides of the sector are the same side -/
lemma sIn_eq_sOut {a : Fr S} (ha : a ∉ Vert S) : sIn hS hU a = sOut hS hU a := by
  have h1 := (data_spec hS hU a).1
  exact in_unique hS hU (data_spec hS hU a).2.1 ⟨h1.1, h1.2.1, fun h => ha ⟨_, h1.1, h⟩⟩

lemma rot_not_mem_vert {a : Fr S} (ha : a ∉ Vert S) : rot hS hU a ∉ Vert S := by
  rintro ⟨e, he, h⟩
  have h1 := (data_spec hS hU a).2.1
  have ho := out_glue h1 hS
  have h2 : e = S.glue a.1.1 (sIn hS hU a) := out_unique hS.wellFormed hU (v := (rot hS hU a).1.2)
    ⟨he, h ▸ left_mem_segment ℝ _ _, h ▸ hS.wellFormed.side_ne _ e he⟩ ho
  rw [h2] at h
  have h3 : a.1.2 = (sIn hS hU a).2 := add_right_cancel
    (show a.1.2 + S.shift a.1.1 (sIn hS hU a) = (sIn hS hU a).2 + S.shift a.1.1
        (sIn hS hU a) from h)
  rw [sIn_eq_sOut hS hU ha] at h3
  exact (data_spec hS hU a).1.2.2 h3

/-- inside a side: crossing it twice -/
lemma rot_rot {a : Fr S} (ha : a ∉ Vert S) : rot hS hU (rot hS hU a) = a := by
  have h1 := sIn_eq_sOut hS hU (rot_not_mem_vert hS hU ha)
  rw [sOut_rot] at h1
  obtain ⟨-, h3, h4⟩ := glue_glue hS (data_spec hS hU a).2.1.1
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change S.next (S.next a.1.1 (sIn hS hU a)) (sIn hS hU (rot hS hU a)) = _
    rw [h1, h3]
  · change a.1.2 + S.shift a.1.1 (sIn hS hU a) +
      S.shift (S.next a.1.1 (sIn hS hU a)) (sIn hS hU (rot hS hU a)) = _
    rw [h1, h4]; ring

lemma mem_periodicPts [Finite ι] (a : Fr S) : a ∈ periodicPts (rot hS hU) := by
  by_cases ha : a ∈ Vert S
  · have h1 : ∀ n : ℕ, (rot hS hU)^[n] a ∈ Vert S := fun n => by
      induction n with
      | zero => exact ha
      | succ n ih => rw [iterate_succ_apply']; exact rot_mem_vert hS hU ih
    have h2 : ∃ m n : ℕ, m < n ∧ (rot hS hU)^[m] a = (rot hS hU)^[n] a := by
      obtain ⟨m, -, n, -, hne, h⟩ := infinite_univ.exists_ne_map_eq_of_mapsTo
        (fun n _ => h1 n) (finite_vert (S := S))
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact ⟨m, n, h', h⟩
      · exact ⟨n, m, h', h.symm⟩
    obtain ⟨m, n, hmn, h⟩ := h2
    refine ⟨n - m, by omega, ?_⟩
    refine ((rot_injective hS hU).iterate m) ?_
    rw [← iterate_add_apply, Nat.add_sub_cancel' hmn.le]; exact h.symm
  · exact ⟨2, two_pos, rot_rot hS hU ha⟩

/-- inside a side the angle is `π` -/
lemma ang_of_not_mem_vert {a : Fr S} (ha : a ∉ Vert S) : ang hS hU a = Real.pi := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := data_spec hS hU a
  obtain ⟨θ, hθ⟩ := exists_angle (sub_ne_zero.2 (hS.wellFormed.side_ne _ _ h1.1).symm)
  have h6 := (h5 θ hθ).1
  rw [sIn_eq_sOut hS hU ha] at h6
  have h7 : Ang (θ + Real.pi) ((sOut hS hU a).1 - (sOut hS hU a).2) := by
    obtain ⟨t, ht, h⟩ := hθ
    refine ⟨t, ht, ?_⟩
    have : pol 1 (θ + Real.pi) = -pol 1 θ := by
      simp only [pol, Complex.ofReal_one, one_mul]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [this, h, ← smul_neg, neg_sub]
  obtain ⟨k, hk⟩ := h6.unique h7
  have hπ := Real.pi_pos
  have h8 : k = 0 := by
    have a1 : (k : ℝ) < 1 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (not_lt.1 hc) Real.two_pi_pos.le
      linarith
    have a2 : (-1 : ℝ) < k := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (not_lt.1 hc) Real.two_pi_pos.le
      linarith
    have a3 : k < 1 := by exact_mod_cast a1
    have a4 : -1 < k := by exact_mod_cast a2
    omega
  rw [h8] at hk
  simp only [Int.cast_zero, zero_mul, add_zero] at hk
  linarith

end Sat18
end RationalBilliards
