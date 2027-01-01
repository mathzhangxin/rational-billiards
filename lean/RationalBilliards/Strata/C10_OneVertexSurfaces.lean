/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C09_Primitives
import RationalBilliards.Strata.TrajectoriesAreGeodesics

/-!
# Construction of a stratum, 10: polygonal surfaces with one vertex

`H : GeoSys S` is a surface glued from closed polygons (`Strata/PolygonalStructure.lean`).
Hypotheses here
(`One H p₀`): all vertices are one point `p₀`, and the closed polygons without their vertices are
convex.

* `exists_loop`: for each side a `C¹` loop at the vertex with the class of the side;
* **`zero_of_loops`**: a closed form that vanishes near the vertex and has zero integral along loops
  whose sides span the relative homology combinatorially has zero integral along all relative paths;
* `exists_circle`: functions to the circle from functions on the polygons;
* `gens_of`: from this, `Gens`.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat18 PolySystem

set_option linter.unusedSectionVars false

variable {ι : Type} {S : PolySystem ι}

variable (S) in
/-- (D) a closed polygon without its vertices -/
def Vc (i : ι) : Set ℂ := {z | z ∈ closure (S.piece i) ∧ ∀ e ∈ S.sides i, z ≠ e.1 ∧ z ≠ e.2}

variable (S) in
/-- (D) a vertex of a polygon -/
def Cn (i : ι) (v : ℂ) : Prop := ∃ e ∈ S.sides i, v = e.1 ∨ v = e.2

section Combinatorics

variable (H : GeoSys S)

include H in
lemma Cn.mem {i : ι} {v : ℂ} (h : Cn S i v) : v ∈ closure (S.piece i) := by
  obtain ⟨e, he, rfl | rfl⟩ := h
  · exact frontier_subset_closure (H.side_mem_closure he (left_mem_segment ℝ _ _))
  · exact frontier_subset_closure (H.side_mem_closure he (right_mem_segment ℝ _ _))

lemma mem_vc_or {i : ι} {z : ℂ} (hz : z ∈ closure (S.piece i)) : z ∈ Vc S i ∨ Cn S i z := by
  by_cases h : Cn S i z
  · exact Or.inr h
  · exact Or.inl ⟨hz, fun e he => ⟨fun h1 => h ⟨e, he, Or.inl h1⟩, fun h1 => h ⟨e, he, Or.inr h1⟩⟩⟩

lemma Cn.notMem {i : ι} {v : ℂ} (h : Cn S i v) : v ∉ Vc S i := fun h1 => by
  obtain ⟨e, he, h2 | h2⟩ := h
  · exact (h1.2 e he).1 h2
  · exact (h1.2 e he).2 h2

/-- the vertices are isolated -/
lemma vc_nhds {i : ι} {z : ℂ} (hz : z ∈ Vc S i) :
    ∀ᶠ w in 𝓝 z, w ∈ closure (S.piece i) → w ∈ Vc S i := by
  have h1 : ∀ᶠ w in 𝓝 z, ∀ e ∈ S.sides i, w ≠ e.1 ∧ w ≠ e.2 :=
    (Filter.eventually_all_finset _).2 fun e he =>
      Filter.Eventually.and (isOpen_ne.mem_nhds (hz.2 e he).1) (isOpen_ne.mem_nhds (hz.2 e he).2)
  filter_upwards [h1] with w h2 h3 using ⟨h3, h2⟩

include H in
lemma open_sub_vc {i : ι} {e : ℂ × ℂ} (he : e ∈ S.sides i) : openSegment ℝ e.1 e.2 ⊆ Vc S i :=
  fun b hb => by
  refine ⟨frontier_subset_closure (H.side_mem_closure he (openSegment_subset_segment ℝ _ _ hb)),
    fun e' he' => ?_⟩
  by_cases h : e = e'
  · subst h
    have h1 := H.surf.wellFormed.side_ne _ _ he
    constructor
    · rintro rfl; exact h1 (left_mem_openSegment_iff.1 hb)
    · rintro rfl; exact h1 (right_mem_openSegment_iff.1 hb)
  · have h1 := H.surf.wellFormed.sides_disjoint i e he e' he' h
    constructor
    · rintro rfl; exact disjoint_left.1 h1 hb (left_mem_segment ℝ _ _)
    · rintro rfl; exact disjoint_left.1 h1 hb (right_mem_segment ℝ _ _)

include H in
lemma piece_sub_vc (i : ι) : S.piece i ⊆ Vc S i := fun z hz => by
  refine (mem_vc_or (subset_closure hz)).resolve_right ?_
  rintro ⟨e, he, h⟩
  have h1 : z ∈ frontier (S.piece i) := by
    rcases h with rfl | rfl
    · exact H.side_mem_closure he (left_mem_segment ℝ _ _)
    · exact H.side_mem_closure he (right_mem_segment ℝ _ _)
  rw [(H.surf.wellFormed.isOpen _).frontier_eq] at h1
  exact h1.2 hz

lemma seg_cases {e : ℂ × ℂ} {b : ℂ} (hb : b ∈ segment ℝ e.1 e.2) :
    b = e.1 ∨ b = e.2 ∨ b ∈ openSegment ℝ e.1 e.2 := by
  by_cases h1 : e.1 = b
  · exact Or.inl h1.symm
  · by_cases h2 : e.2 = b
    · exact Or.inr (Or.inl h2.symm)
    · exact Or.inr (Or.inr (mem_openSegment_of_ne_left_right h1 h2 hb))

/-- the side `e` of `i` seen from the other polygon -/
lemma glued_side (H : GeoSys S) {i : ι} {e : ℂ × ℂ} (he : e ∈ S.sides i) :
    Cn S (S.next i e) (e.1 + S.shift i e) ∧ Cn S (S.next i e) (e.2 + S.shift i e) ∧
      ∀ b ∈ openSegment ℝ e.1 e.2, b + S.shift i e ∈ Vc S (S.next i e) := by
  have h1 := H.surf.glued_mem i e he
  exact ⟨⟨_, h1, Or.inr rfl⟩, ⟨_, h1, Or.inl rfl⟩, fun b hb =>
    open_sub_vc H h1 (mem_openSegment_glue (S := S) (i := i) hb)⟩

lemma neBot_side {x y : ℂ} {v : ℂ} (hv : v ∈ segment ℝ x y) :
    (𝓝[openSegment ℝ x y] v).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_openSegment]; exact hv

include H in
lemma neBot_vc {i : ι} {v : ℂ} (h : Cn S i v) : (𝓝[Vc S i] v).NeBot := by
  obtain ⟨e, he, h⟩ := h
  have h1 : v ∈ segment ℝ e.1 e.2 := by
    rcases h with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  have := neBot_side h1
  exact NeBot.mono this (nhdsWithin_mono _ (open_sub_vc H he))

end Combinatorics

open Classical in
/-- (D) the point of the surface at a position of a closed polygon, as a map of the plane -/
noncomputable def Jm (H : GeoSys S) (p₀ : Fin 1 → H.Space) (i : ι) (z : ℂ) : H.Space :=
  if h : z ∈ closure (S.piece i) then H.pt i z h else p₀ 0

/-- (D) one vertex, and polygons that are convex without their vertices -/
structure One (H : GeoSys S) (p₀ : Fin 1 → H.Space) : Prop where
  range : range p₀ = H.corners
  conv : ∀ i, Convex ℝ (Vc S i)

variable {H : GeoSys S} {p₀ : Fin 1 → H.Space}

lemma jm_eq {i : ι} {z : ℂ} (h : z ∈ closure (S.piece i)) : Jm H p₀ i z = H.pt i z h :=
  dite_eq_left h

lemma jm_surj (x : H.Space) : ∃ i z, z ∈ closure (S.piece i) ∧ Jm H p₀ i z = x := by
  obtain ⟨⟨i, z, hz⟩, rfl⟩ := mk_surjective (S := S) x
  exact ⟨i, z, hz, jm_eq hz⟩

lemma jm_cont (i : ι) : ContinuousOn (Jm H p₀ i) (closure (S.piece i)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : Continuous fun z : closure (S.piece i) => H.pt i z z.2 :=
    continuous_mk.comp (continuous_sigmaMk (σ := fun i => closure (S.piece i)))
  exact h.congr fun z => (jm_eq z.2).symm

lemma jm_glue {i : ι} {e : ℂ × ℂ} (he : e ∈ S.sides i) {b : ℂ} (hb : b ∈ segment ℝ e.1 e.2) :
    Jm H p₀ i b = Jm H p₀ (S.next i e) (b + S.shift i e) := by
  have h1 : b ∈ closure (S.piece i) := frontier_subset_closure (H.side_mem_closure he hb)
  have h2 : b + S.shift i e ∈ closure (S.piece (S.next i e)) :=
    frontier_subset_closure (H.side_mem_closure (H.surf.glued_mem i e he)
      (add_mem_segment_glue hb))
  rw [jm_eq h1, jm_eq h2, H.pt_glue he hb h1 h2]

lemma One.eq (K : One H p₀) {x : H.Space} (hx : x ∈ H.corners) : x = p₀ 0 := by
  rw [← K.range] at hx
  obtain ⟨j, rfl⟩ := hx
  rw [Subsingleton.elim j 0]

lemma One.jm_cn (K : One H p₀) {i : ι} {v : ℂ} (h : Cn S i v) : Jm H p₀ i v = p₀ 0 := by
  have h1 := h.mem H
  rw [jm_eq h1]
  obtain ⟨e, he, rfl | rfl⟩ := h
  · exact K.eq (H.pt_corner he h1)
  · exact K.eq (H.pt_corner' he h1)

lemma One.notMem (K : One H p₀) {i : ι} {z : ℂ} (hz : z ∈ Vc S i) :
    Jm H p₀ i z ∉ Set.range p₀ := by
  rw [K.range, jm_eq hz.1]
  by_cases h : z ∈ S.piece i
  · exact H.piece_not_corner h
  · have h1 : z ∈ frontier (S.piece i) := by
      rw [(H.surf.wellFormed.isOpen _).frontier_eq]; exact ⟨hz.1, h⟩
    rw [H.surf.wellFormed.frontier_eq] at h1
    obtain ⟨e, he, h2⟩ := mem_iUnion₂.1 h1
    rcases seg_cases h2 with h3 | h3 | h3
    · exact absurd h3 (hz.2 e he).1
    · exact absurd h3 (hz.2 e he).2
    · exact H.side_not_corner he h3 hz.1

lemma One.vc_of (K : One H p₀) {i : ι} {z : ℂ} (hz : z ∈ closure (S.piece i))
    (h : Jm H p₀ i z ∉ Set.range p₀) : z ∈ Vc S i :=
  (mem_vc_or hz).resolve_right fun h1 => h (K.jm_cn h1 ▸ mem_range_self 0)

/-- **the chart at a regular point in terms of the positions** -/
lemma One.loc (K : One H p₀) {x : H.Space} (hx : x ∉ Set.range p₀) {i : ι} {z : ℂ}
    (hz : z ∈ closure (S.piece i)) (hzx : Jm H p₀ i z = x) :
    ∀ᶠ w in 𝓝 z, w ∈ closure (S.piece i) → Jm H p₀ i w ∈ (H.cht x).source ∧
      H.cht x (Jm H p₀ i w) = w - z := by
  have h1 : H.order x = 1 :=
    H.order_eq_one fun a ha h5 => hx (K.range ▸ (⟨a, ha, h5⟩ : x ∈ H.corners))
  rw [jm_eq hz] at hzx
  filter_upwards [H.sideFlat_near hx h1 hz hzx] with w h2 h3
  obtain ⟨h4, h5⟩ := h2 h3
  rw [GeoSys.sideFlat, OpenPartialHomeomorph.restrOpen_source] at h4
  rw [jm_eq h3]
  exact ⟨h4.1, h5⟩

lemma cht_mem_atlas (x : H.Space) : H.cht x ∈ atlas ℂ H.Space := mem_range_self x

/-- the polygons without vertices are mapped smoothly -/
theorem One.good (K : One H p₀) (i : ι) : Good (Jm H p₀ i) (Vc S i) where
  conv := K.conv i
  cont := (jm_cont i).mono fun _ h => h.1
  path φ hφ ht t := by
    set x := Jm H p₀ i (φ t) with hxd
    have h1 := K.loc (K.notMem (ht t)) (ht t).1 hxd.symm
    obtain ⟨h2, h3⟩ := h1.self_of_nhds (ht t).1
    rw [sub_self] at h3
    have h4 : (0 : ℂ) ∈ (H.cht x).target := h3 ▸ (H.cht x).map_source h2
    have h5 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (fun s => (H.cht x).symm (φ s - φ t)) t := by
      have a1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (H.cht x).symm (φ t - φ t) := by
        rw [sub_self]; exact contMDiffAt_cs (cht_mem_atlas x) h4
      exact a1.comp t (hφ.sub contDiff_const).contMDiff.contMDiffAt
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [hφ.continuous.continuousAt.eventually h1] with s hs
    obtain ⟨a1, a2⟩ := hs (ht s).1
    rw [← a2, (H.cht x).left_inv a1]

/-- a property of the positions near all the positions of a point holds near the point -/
lemma ev_rep (x : H.Space) {P : ι → ℂ → Prop} (h : ∀ i z, z ∈ closure (S.piece i) →
      Jm H p₀ i z = x → ∀ᶠ w in 𝓝 z, w ∈ closure (S.piece i) → P i w) :
    ∀ᶠ y in 𝓝 x, ∀ i w, w ∈ closure (S.piece i) → Jm H p₀ i w = y → P i w := by
  have := H.finite
  let O : Set (Pt S) := interior {p | P p.1 p.2.1}
  have h1 : prj ⁻¹' {x} ⊆ O := by
    rintro ⟨i, z, hz⟩ hx
    rw [mem_interior_iff_mem_nhds, Sigma.nhds_mk]
    have h2 := h i z hz ((jm_eq hz).trans hx)
    rw [mem_map]
    have h3 : Tendsto (Subtype.val : closure (S.piece i) → ℂ) (𝓝 ⟨z, hz⟩) (𝓝 z) :=
      continuous_subtypeVal.tendsto _
    filter_upwards [h3.eventually h2] with w hw using hw w.2
  have h4 := eventually_fibre_subset (isClosedMap_mk H.surf H.simple) isOpen_interior h1
  filter_upwards [h4] with y hy i w hw hwy
  have h5 : (⟨i, w, hw⟩ : Pt S) ∈ O := hy ((jm_eq hw).symm.trans hwy)
  exact interior_subset h5

/-- functions on the polygons that agree across the sides give a function on the surface -/
lemma exists_lift (u : ι → ℂ → ℂ) (hu : ∀ i, ∀ e ∈ S.sides i, ∀ b ∈ segment ℝ e.1 e.2,
      u i b = u (S.next i e) (b + S.shift i e)) :
    ∃ U : H.Space → ℂ, ∀ i z, z ∈ closure (S.piece i) → U (Jm H p₀ i z) = u i z := by
  refine ⟨Quot.lift (fun p : Pt S => u p.1 p.2.1) ?_, fun i z hz => by rw [jm_eq hz]; rfl⟩
  rintro p q ⟨e, he, hb, h⟩
  have h1 : q.1 = S.next p.1 e := congrArg Prod.fst h
  have h2 : (q.2 : ℂ) = p.2 + S.shift p.1 e := congrArg Prod.snd h
  change u p.1 p.2 = u q.1 (q.2 : ℂ)
  have h3 : u q.1 (q.2 : ℂ) = u (S.next p.1 e) (p.2 + S.shift p.1 e) := by rw [← h2, ← h1]
  exact (hu p.1 e he _ hb).trans h3.symm

variable {κ : Fin 1 → ℕ}

lemma one_inj : Function.Injective p₀ := fun _ _ _ => Subsingleton.elim _ _

lemma rev_path {S₀ : Type} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] {y y' : S₀} {γ : ℝ → S₀}
    (h : IsC1Path y y' γ) : IsC1Path y' y (γ ∘ fun t => 1 - t) := by
  refine ⟨h.smooth.comp (by fun_prop : ContDiff ℝ 1 fun t : ℝ => 1 - t).contMDiff, ?_, ?_⟩
  · simp [h.right]
  · simp [h.left]

/-- near a vertex -/
lemma One.near_cn (K : One H p₀) {O : Set H.Space} (hO : O ∈ 𝓝 (p₀ 0)) {i : ι} {v : ℂ}
    (hv : Cn S i v) : ∃ ρ > 0, ∀ z ∈ Vc S i ∩ ball v ρ, Jm H p₀ i z ∈ O := by
  have h1 : ContinuousWithinAt (Jm H p₀ i) (Vc S i) v :=
    ((jm_cont i) v (hv.mem H)).mono fun _ h => h.1
  have h2 := h1.eventually (show ∀ᶠ y in 𝓝 (Jm H p₀ i v), y ∈ O by rw [K.jm_cn hv]; exact hO)
  obtain ⟨ρ, hρ, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
  exact ⟨ρ, hρ, fun z hz => h3 ⟨hz.2, hz.1⟩⟩

lemma ev_of_ball {V : Set ℂ} {v : ℂ} {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ z in 𝓝[V] v, z ∈ V ∩ ball v ρ := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds v hρ)] with z a b
    using ⟨a, b⟩

/-- a primitive near the vertex of a form that vanishes near it is constant near it -/
lemma prim_const {ζ : FF H.Space} (hζ : ζ ∈ VF p₀) {f : H.Space → ℂ}
    (hf : ∀ᶠ y in 𝓝 (p₀ 0), HD f (ζ y) y) : ∀ᶠ y in 𝓝 (p₀ 0), f y = f (p₀ 0) := by
  have h := const_of_hd (g := fun _ => 0) hf (by
    filter_upwards [hζ.2 0] with y hy
    rw [hy]; exact HD.const 0 y)
  simpa using h

/-- **a loop along a side**: a `C¹` loop at the vertex with the integrals of the side, for all
closed forms that vanish near the vertex -/
theorem One.exists_loop (K : One H p₀) (a : TranslationStructure H.Space p₀ κ) {i : ι} {e : ℂ × ℂ}
    (he : e ∈ S.sides i) : ∃ γ, IsC1Path (p₀ 0) (p₀ 0) γ ∧ ∀ ζ ∈ VF p₀,
      ∀ᶠ w in 𝓝[Vc S i] e.1, ∀ᶠ w' in 𝓝[Vc S i] e.2,
        fP ζ γ = fP ζ fun t => Jm H p₀ i (sg w w' t) := by
  have G := K.good i
  obtain ⟨O, hO, -, hn⟩ := exists_nice one_inj a (p₀ 0) univ_mem
  have key : ∀ v, Cn S i v → ∃ ρ > 0, (∀ z ∈ Vc S i ∩ ball v ρ, Jm H p₀ i z ∈ O) ∧
      ∃ w ∈ Vc S i ∩ ball v ρ, ∃ γ, IsC1Path (p₀ 0) (Jm H p₀ i w) γ ∧ ∀ t, γ t ∈ O := by
    intro v hv
    obtain ⟨ρ, hρ, h1⟩ := K.near_cn hO hv
    obtain ⟨ρ', hρ', h2⟩ := K.near_cn (exists_short (p₀ 0) hO) hv
    have := neBot_vc H hv
    obtain ⟨w, hw, hw'⟩ := ((ev_of_ball hρ).and (ev_of_ball (V := Vc S i) (v := v) hρ')).exists
    exact ⟨ρ, hρ, h1, w, hw, h2 w hw'⟩
  obtain ⟨ρ₁, hρ₁, a1, w₁, hw₁, β₁, hβ₁, b1⟩ := key e.1 ⟨e, he, Or.inl rfl⟩
  obtain ⟨ρ₂, hρ₂, a2, w₂, hw₂, β₂, hβ₂, b2⟩ := key e.2 ⟨e, he, Or.inr rfl⟩
  obtain ⟨γ₁, hγ₁, h1⟩ := exists_concat_fP hβ₁ (G.seg hw₁.1 hw₂.1)
  obtain ⟨γ, hγ, h2⟩ := exists_concat_fP hγ₁ (rev_path hβ₂)
  refine ⟨γ, hγ, fun ζ hζ => ?_⟩
  obtain ⟨f, hf⟩ := hn ζ hζ
  have hc := prim_const hζ (Filter.mem_of_superset hO hf)
  obtain ⟨ρ₃, hρ₃, a3⟩ := K.near_cn hc (v := e.1) (i := i) ⟨e, he, Or.inl rfl⟩
  obtain ⟨ρ₄, hρ₄, a4⟩ := K.near_cn hc (v := e.2) (i := i) ⟨e, he, Or.inr rfl⟩
  filter_upwards [ev_of_ball hρ₁, ev_of_ball hρ₃] with w c1 c3
  filter_upwards [ev_of_ball hρ₂, ev_of_ball hρ₄] with w' c2 c4
  have d1 := fP_of_prim hζ.1 hβ₁.smooth fun t _ => hf _ (b1 t)
  have d2 := fP_of_prim hζ.1 hβ₂.smooth fun t _ => hf _ (b2 t)
  rw [hβ₁.left, hβ₁.right] at d1
  rw [hβ₂.left, hβ₂.right] at d2
  have d3 := G.prim hζ.1 (convex_ball e.1 ρ₁) c1 hw₁ fun z hz => hf _ (a1 z hz)
  have d4 := G.prim hζ.1 (convex_ball e.2 ρ₂) hw₂ c2 fun z hz => hf _ (a2 z hz)
  have d5 := G.add one_inj a hζ c1.1 hw₁.1 c2.1
  have d6 := G.add one_inj a hζ hw₁.1 hw₂.1 c2.1
  have e3 : f (Jm H p₀ i w) = f (p₀ 0) := a3 w c3
  have e4 : f (Jm H p₀ i w') = f (p₀ 0) := a4 w' c4
  rw [h2 ζ hζ.1, h1 ζ hζ.1, fP_rev hζ.1 hβ₂.smooth, d1, d2, d5, d6, d3, d4, e3, e4]
  ring

variable (S) in
/-- (D) the sides `E j` of the polygons `I j` span: a function on the vertices of the polygons whose
differences agree across the sides and vanish along the `E j` is constant on each polygon -/
def Span {d : ℕ} (I : Fin d → ι) (E : Fin d → ℂ × ℂ) : Prop :=
  ∀ c : ι → ℂ → ℂ, (∀ i, ∀ e ∈ S.sides i, c i e.2 - c i e.1 =
      c (S.next i e) (e.2 + S.shift i e) - c (S.next i e) (e.1 + S.shift i e)) →
    (∀ j, c (I j) (E j).2 = c (I j) (E j).1) → ∀ i, ∃ k, ∀ v, Cn S i v → c i v = k

/-- **a form with zero integrals along spanning loops has zero integrals along all relative
paths** -/
theorem One.zero_of_loops (K : One H p₀) (a : TranslationStructure H.Space p₀ κ) {d : ℕ}
    {I : Fin d → ι} {E : Fin d → ℂ × ℂ} (hE : ∀ j, E j ∈ S.sides (I j)) (hsp : Span S I E)
    {γ : Fin d → ℝ → H.Space} (hγ : ∀ j, ∀ ζ ∈ VF p₀, ∀ᶠ w in 𝓝[Vc S (I j)] (E j).1,
      ∀ᶠ w' in 𝓝[Vc S (I j)] (E j).2, fP ζ (γ j) = fP ζ fun t => Jm H p₀ (I j) (sg w w' t))
    {ζ : FF H.Space} (hζ : ζ ∈ VF p₀) (h0 : ∀ j, fP ζ (γ j) = 0) {δ : ℝ → H.Space}
    (hδ : Adm p₀ δ) : fP ζ δ = 0 := by
  classical
  -- primitives on the polygons
  choose o ho using fun i => (H.conn i).nonempty
  have hoV : ∀ i, o i ∈ Vc S i := fun i => piece_sub_vc H i (ho i)
  let F : ι → ℂ → ℂ := fun i z => fP ζ fun t => Jm H p₀ i (sg (o i) z t)
  have hF : ∀ i, ∀ z ∈ Vc S i, ∀ z' ∈ Vc S i,
      fP ζ (fun t => Jm H p₀ i (sg z z' t)) = F i z' - F i z := fun i z hz z' hz' => by
    have := (K.good i).add one_inj a hζ (hoV i) hz hz'
    simp only [F]
    rw [this]; ring
  -- constants at the vertices
  have hcn : ∀ i v, ∃ k, Cn S i v → ∀ᶠ w in 𝓝[Vc S i] v, F i w = k := by
    intro i v
    by_cases hv : Cn S i v
    · obtain ⟨ρ, hρ, h1⟩ := K.near_cn (hζ.2 0) hv
      have := neBot_vc H hv
      obtain ⟨w, hw⟩ := (ev_of_ball (V := Vc S i) (v := v) hρ).exists
      refine ⟨F i w, fun _ => ?_⟩
      filter_upwards [ev_of_ball hρ] with w' hw'
      have h2 := (K.good i).prim hζ.1 (f := fun _ => 0) (convex_ball v ρ) hw hw' fun z hz => by
        have h3 : ζ (Jm H p₀ i z) = 0 := h1 z hz
        rw [h3]; exact HD.const 0 _
      rw [hF i w hw.1 w' hw'.1] at h2
      linear_combination h2
    · exact ⟨0, fun h => absurd h hv⟩
  choose c hc using hcn
  -- across a side the primitives differ by a constant
  have hD : ∀ i, ∀ e ∈ S.sides i, ∀ b ∈ openSegment ℝ e.1 e.2, ∀ b' ∈ openSegment ℝ e.1 e.2,
      F i b' - F i b =
        F (S.next i e) (b' + S.shift i e) - F (S.next i e) (b + S.shift i e) := by
    intro i e he b hb b' hb'
    have h1 := glued_side H he
    rw [← hF i b (open_sub_vc H he hb) b' (open_sub_vc H he hb'),
      ← hF _ _ (h1.2.2 b hb) _ (h1.2.2 b' hb')]
    congr 1
    funext t
    have h2 := sg_mem (convex_openSegment e.1 e.2) hb hb' t
    rw [jm_glue he (openSegment_subset_segment ℝ _ _ h2)]
    congr 1
    simp only [sg]; ring
  have hs : ∀ i, ∀ e ∈ S.sides i, ∀ v, v = e.1 ∨ v = e.2 → ∃ b ∈ openSegment ℝ e.1 e.2,
      F i b = c i v ∧ F (S.next i e) (b + S.shift i e) = c (S.next i e) (v + S.shift i e) := by
    intro i e he v hv
    have h1 := glued_side H he
    have h2 : Cn S (S.next i e) (v + S.shift i e) := by
      rcases hv with rfl | rfl
      exacts [h1.1, h1.2.1]
    have h3 : v ∈ segment ℝ e.1 e.2 := by
      rcases hv with rfl | rfl
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    have := neBot_side h3
    have h4 : Tendsto (fun b => b + S.shift i e) (𝓝[openSegment ℝ e.1 e.2] v)
        (𝓝[Vc S (S.next i e)] (v + S.shift i e)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_id.add continuous_const).tendsto v).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with b hb using h1.2.2 b hb
    have h5 := (hc i v ⟨e, he, hv⟩).filter_mono (nhdsWithin_mono v (open_sub_vc H he))
    obtain ⟨b, b1, b2, b3⟩ :=
      ((show ∀ᶠ b in 𝓝[openSegment ℝ e.1 e.2] v, b ∈ openSegment ℝ e.1 e.2 from
        self_mem_nhdsWithin).and (h5.and (h4.eventually (hc _ _ h2)))).exists
    exact ⟨b, b1, b2, b3⟩
  have hk := hsp c (fun i e he => by
    obtain ⟨b, b1, b2, b3⟩ := hs i e he _ (Or.inl rfl)
    obtain ⟨b', b1', b2', b3'⟩ := hs i e he _ (Or.inr rfl)
    rw [← b2, ← b3, ← b2', ← b3']
    exact hD i e he b b1 b' b1') fun j => by
    have h1 : Cn S (I j) (E j).1 := ⟨_, hE j, Or.inl rfl⟩
    have h2 : Cn S (I j) (E j).2 := ⟨_, hE j, Or.inr rfl⟩
    have n1 := neBot_vc H h1
    have n2 := neBot_vc H h2
    obtain ⟨w, a1, a2, a3⟩ :=
      ((hγ j ζ hζ).and ((hc _ _ h1).and self_mem_nhdsWithin)).exists
    obtain ⟨w', b1, b2, b3⟩ := (a1.and ((hc _ _ h2).and self_mem_nhdsWithin)).exists
    rw [h0 j, hF _ w a3 w' b3, a2, b2] at b1
    linear_combination -b1
  choose k hk using hk
  -- the primitive on the surface
  let u : ι → ℂ → ℂ := fun i z => if z ∈ Vc S i then F i z - k i else 0
  have u1 : ∀ i, ∀ z ∈ Vc S i, u i z = F i z - k i := fun i z hz => ite_eq_left hz
  have u2 : ∀ i v, Cn S i v → u i v = 0 := fun i v hv => ite_eq_right hv.notMem
  obtain ⟨h, hh⟩ := exists_lift (H := H) (p₀ := p₀) u fun i e he b hb => by
    have h1 := glued_side H he
    rcases seg_cases hb with rfl | rfl | hb
    · rw [u2 _ _ ⟨e, he, Or.inl rfl⟩, u2 _ _ h1.1]
    · rw [u2 _ _ ⟨e, he, Or.inr rfl⟩, u2 _ _ h1.2.1]
    · rw [u1 _ _ (open_sub_vc H he hb), u1 _ _ (h1.2.2 b hb)]
      obtain ⟨b', b1, b2, b3⟩ := hs i e he _ (Or.inl rfl)
      have h2 := hD i e he b' b1 b hb
      rw [b2, b3, hk _ _ ⟨e, he, Or.inl rfl⟩, hk _ _ h1.1] at h2
      exact h2
  obtain ⟨i₀⟩ := H.nonempty
  have hp : h (p₀ 0) = 0 := by
    obtain ⟨i, z, hz, hx⟩ := jm_surj (p₀ := p₀) (p₀ 0)
    have h1 : Cn S i z := (mem_vc_or hz).resolve_left fun h1 =>
      K.notMem h1 (hx ▸ mem_range_self 0)
    rw [← hx, hh i z hz, u2 i z h1]
  have hHD : ∀ x, HD h (ζ x) x := by
    intro x
    obtain ⟨g, -, hg⟩ := hζ.1 x
    have h1 : ∀ᶠ y in 𝓝 x, ∀ i w, w ∈ closure (S.piece i) → Jm H p₀ i w = y →
        h (Jm H p₀ i w) = g (Jm H p₀ i w) + (h x - g x) := by
      refine ev_rep x fun i z hz hzx => ?_
      rcases mem_vc_or hz with hzV | hzc
      · have h2 := (K.good i).near hζ.1 hzV (f := g) (by rwa [hzx])
        rw [eventually_nhdsWithin_iff] at h2
        filter_upwards [h2, vc_nhds hzV] with w a1 a2 hw
        have a3 := a1 (a2 hw)
        rw [hF i z hzV w (a2 hw)] at a3
        rw [hh i w hw, u1 i w (a2 hw), ← hzx, hh i z hz, u1 i z hzV]
        linear_combination a3
      · have hx : x = p₀ 0 := hzx.symm.trans (K.jm_cn hzc)
        rw [hx, hp]
        rw [hx] at hg
        have h2 := (hc i z hzc)
        rw [eventually_nhdsWithin_iff] at h2
        have h3 := (jm_cont (p₀ := p₀) i z hz).eventually
          (show ∀ᶠ y in 𝓝 (Jm H p₀ i z), g y = g (p₀ 0) by
            rw [K.jm_cn hzc]; exact prim_const hζ hg)
        rw [eventually_nhdsWithin_iff] at h3
        filter_upwards [h2, h3] with w a1 a2 hw
        rw [a2 hw, hh i w hw]
        by_cases hwV : w ∈ Vc S i
        · rw [u1 i w hwV, a1 hwV, hk i z hzc]; ring
        · rw [show u i w = 0 from ite_eq_right hwV]; ring
    have h4 := hg.self_of_nhds.add (HD.const (h x - g x) x)
    rw [add_zero] at h4
    refine h4.congr ?_
    filter_upwards [h1] with y hy
    obtain ⟨i, w, hw, rfl⟩ := jm_surj (p₀ := p₀) y
    exact hy i w hw rfl
  rw [fP_of_prim hζ.1 hδ.1 fun t _ => hHD (δ t)]
  obtain ⟨-, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hδ
  rw [← hi, ← hj, Subsingleton.elim i j, sub_self]

/-- **functions on the surface from functions on the polygons** that agree near the open sides and
are `1` near the vertices -/
theorem One.exists_circle (K : One H p₀) {u : ι → ℂ → ℂ} (hu : ∀ i, ContDiff ℝ 1 (u i))
    (h0 : ∀ i z, u i z ≠ 0) (hg : ∀ i, ∀ e ∈ S.sides i, ∀ b ∈ openSegment ℝ e.1 e.2,
      ∀ᶠ z in 𝓝 b, u (S.next i e) (z + S.shift i e) = u i z)
    (hc : ∀ i v, Cn S i v → ∀ᶠ z in 𝓝 v, u i z = 1) :
    ∃ U : H.Space → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 U ∧ (∀ x, U x ≠ 0) ∧
      (∀ i z, z ∈ closure (S.piece i) → U (Jm H p₀ i z) = u i z) ∧
        ∀ᶠ y in 𝓝 (p₀ 0), U y = 1 := by
  obtain ⟨U, hU⟩ := exists_lift (H := H) (p₀ := p₀) u fun i e he b hb => by
    have h1 := glued_side H he
    rcases seg_cases hb with rfl | rfl | hb
    · rw [(hc _ _ ⟨e, he, Or.inl rfl⟩).self_of_nhds, (hc _ _ h1.1).self_of_nhds]
    · rw [(hc _ _ ⟨e, he, Or.inr rfl⟩).self_of_nhds, (hc _ _ h1.2.1).self_of_nhds]
    · exact ((hg i e he b hb).self_of_nhds).symm
  have hp : ∀ᶠ y in 𝓝 (p₀ 0), U y = 1 := by
    have h1 := ev_rep (p₀ := p₀) (p₀ 0) (P := fun i w => u i w = 1) fun i z hz hzx => by
      have h2 : Cn S i z := (mem_vc_or hz).resolve_left fun h1 =>
        K.notMem h1 (hzx ▸ mem_range_self 0)
      filter_upwards [hc i z h2] with w hw _ using hw
    filter_upwards [h1] with y hy
    obtain ⟨i, w, hw, rfl⟩ := jm_surj (p₀ := p₀) y
    rw [hU i w hw]; exact hy i w hw rfl
  refine ⟨U, fun x => ?_, fun x => ?_, hU, hp⟩
  swap
  · obtain ⟨i, w, hw, rfl⟩ := jm_surj (p₀ := p₀) x
    rw [hU i w hw]; exact h0 i w
  by_cases hx : x ∈ Set.range p₀
  · obtain ⟨j, rfl⟩ := hx
    rw [Subsingleton.elim j 0]
    exact contMDiffAt_const.congr_of_eventuallyEq hp
  obtain ⟨i, z, hz, hzx⟩ := jm_surj (p₀ := p₀) x
  have hzV : z ∈ Vc S i := K.vc_of hz (hzx ▸ hx)
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun y => u i (z + H.cht x y)) x := by
    have a1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (H.cht x) x :=
      contMDiffAt_c (cht_mem_atlas x) (H.atl.mem x)
    have a2 : ContDiff ℝ 1 fun w => u i (z + w) := (hu i).comp (contDiff_const.add contDiff_id)
    exact a2.contMDiff.contMDiffAt.comp x a1
  refine h1.congr_of_eventuallyEq ?_
  have h2 := ev_rep (p₀ := p₀) x
    (P := fun j w => u j w = u i (z + H.cht x (Jm H p₀ j w))) fun j w hw hwx => by
    have h3 := K.loc hx hw hwx
    have h4 : ∀ᶠ w' in 𝓝 w, u j w' = u i (z + (w' - w)) := by
      have := H.finite
      by_cases h5 : (⟨i, z, hz⟩ : Pt S) = ⟨j, w, hw⟩
      · obtain rfl : i = j := congrArg Sigma.fst h5
        obtain rfl : z = w := congrArg Prod.snd (congrArg pv h5)
        exact Eventually.of_forall fun w' => by rw [add_sub_cancel]
      · have h6 : (prj ⟨i, z, hz⟩ : H.Space) = prj ⟨j, w, hw⟩ :=
          ((jm_eq (p₀ := p₀) hz).symm.trans hzx).trans ((jm_eq (p₀ := p₀) hw).symm.trans hwx).symm
        have h7 : z ∉ S.piece i := fun h7 => h5 (eq_of_mk_eq H.surf H.simple h7 h6)
        have h8 : z ∈ frontier (S.piece i) := by
          rw [(H.surf.wellFormed.isOpen _).frontier_eq]; exact ⟨hz, h7⟩
        obtain ⟨e, he, h9, h10⟩ := gstep_of_mk_eq H.surf H.simple (a := ⟨(i, z), h8⟩) (by
          rintro ⟨e, he, h⟩; exact (hzV.2 e he).1 h) (q := ⟨j, w, hw⟩) h6 h5
        have hb : z ∈ openSegment ℝ e.1 e.2 := by
          rcases seg_cases h9 with h | h | h
          · exact absurd h (hzV.2 e he).1
          · exact absurd h (hzV.2 e he).2
          · exact h
        obtain rfl : j = S.next i e := congrArg Prod.fst h10
        obtain rfl : w = z + S.shift i e := congrArg Prod.snd h10
        have t1 : Tendsto (fun w' => w' - S.shift i e) (𝓝 (z + S.shift i e)) (𝓝 z) := by
          have : Continuous fun w' : ℂ => w' - S.shift i e := by fun_prop
          simpa using this.tendsto (z + S.shift i e)
        filter_upwards [t1.eventually (hg i e he z hb)] with w' hw'
        rw [sub_add_cancel] at hw'
        rw [hw']; congr 1; ring
    filter_upwards [h3, h4] with w' a1 a2 hw'
    rw [(a1 hw').2, a2]
  filter_upwards [h2] with y hy
  obtain ⟨j, w, hw, rfl⟩ := jm_surj (p₀ := p₀) y
  rw [hU j w hw]; exact hy j w hw rfl

/-- the form of a function to the circle that is `1` near the marked points -/
lemma lg_mem {U : H.Space → ℂ} (h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 U) (h0 : ∀ x, U x ≠ 0)
    (hp : ∀ᶠ y in 𝓝 (p₀ 0), U y = 1) : lg U ∈ VF p₀ := by
  refine ⟨isCl_lg h1 h0, fun j => ?_⟩
  rw [Subsingleton.elim j 0]
  filter_upwards [hp.eventually_nhds] with y hy
  have h2 : dm U y = 0 := ((HD.const (1 : ℂ) y).congr hy).dm_eq
  have h3 : ∀ L : ℂ →L[ℝ] ℂ, L = 0 → ((2 * Real.pi * Complex.I)⁻¹ * (U y)⁻¹ : ℂ) • L = 0 :=
    fun L hL => by subst hL; ext v; simp
  exact h3 _ h2

/-- generators from dual forms with integral periods -/
lemma gens_of {d : ℕ} {γ : Fin d → ℝ → H.Space}
    {θ : Fin d → FF H.Space} (hγ : ∀ j, Adm p₀ (γ j)) (hθ : Dual p₀ γ θ)
    (hi : ∀ j δ, Adm p₀ δ → ∃ n : ℤ, fP (θ j) δ = n)
    (hz : ∀ ζ ∈ VF p₀, (∀ j, fP ζ (γ j) = 0) → ∀ δ, Adm p₀ δ → fP ζ δ = 0) : Gens p₀ γ where
  adm := hγ
  gen δ hδ := by
    choose n hn using fun j => hi j δ hδ
    refine ⟨n, fun ξ hξ => ?_⟩
    obtain ⟨ξ', hξ', h1⟩ := exists_cut one_inj hξ
    have hl : ∀ i, IsCl (θ i) := fun i => (hθ.1 i).1
    have h2 := hz (ξ' + (-1 : ℂ) • lin θ fun j => fP ξ' (γ j))
      (Submodule.add_mem _ hξ' (Submodule.smul_mem _ _ (lin_mem hθ.1 _))) (fun j => by
        rw [fP_add hξ'.1 ((lin_mem hθ.1 _).1.smul _) (hγ j).1, fP_smul, fP_lin hl _ (hγ j).1]
        simp [hθ.2]) δ hδ
    rw [fP_add hξ'.1 ((lin_mem hθ.1 _).1.smul _) hδ.1, fP_smul, fP_lin hl _ hδ.1, h1 δ hδ] at h2
    have h3 : ∑ j, (n j : ℂ) * fP ξ (γ j) = ∑ j, fP ξ' (γ j) * fP (θ j) δ :=
      Finset.sum_congr rfl fun j _ => by rw [hn, h1 _ (hγ j), mul_comm]
    rw [h3]
    linear_combination h2

end Sat19
end RationalBilliards
