/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.ConvexCells

/-!
# A polygonal domain cut into convex cells

`Q` is a polygonal domain; slits and corners of any kind are allowed.  It is cut with the lines of
its sides and the perpendiculars at the ends of the sides.

* `Table.CellIx Q`: the cells that meet `Q`; `cell_subset`: they are in `Q`; `exists_cell`:
  their closures cover the closure of `Q`;
* `edge_cases`: the open edge of a cell is in `Q` or in one side of `Q`;
* `across`: the cell on the other side of an edge in `Q`; `across_edge`: it has the opposite
  edge; `across_across`;
* **`cells_at`**: two cells that have a point `z` in their closures and meet a connected set of `Q`
  near `z`, for instance a punctured disc or a half disc, are joined by crossing edges through `z`.
-/

open Set Filter Topology Metric Function

namespace RationalBilliards
namespace Sat18Cnt

variable (Q : Table)

/-- (D) the lines: for each side its line and the two perpendiculars at its ends -/
abbrev Ln : Type := Q.sides × Fin 3

variable {Q}

/-- (D) a point of the line -/
noncomputable def ba (k : Ln Q) : ℂ := ![k.1.1.1, k.1.1.1, k.1.1.2] k.2

/-- (D) the direction of the line -/
noncomputable def di (k : Ln Q) : ℂ := ![1, Complex.I, Complex.I] k.2 * (k.1.1.2 - k.1.1.1)

/-- (D) the sign -/
def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_ne (b : Bool) : sg b ≠ 0 := by cases b <;> simp [sg]
lemma sg_inv (b : Bool) : (sg b)⁻¹ = sg b := by cases b <;> simp [sg]
lemma sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]
lemma eq_not {b c : Bool} (h : b ≠ c) : c = !b := by cases b <;> cases c <;> simp_all

/-- (D) the height over the line -/
noncomputable def hh (k : Ln Q) (w : ℂ) : ℝ := ht (ba k) (di k) w

/-- (D) the direction with sign -/
noncomputable def ds (σ : Ln Q → Bool) (k : Ln Q) : ℂ := (sg (σ k) : ℂ) * di k

lemma ht_ds (σ : Ln Q → Bool) (k : Ln Q) (w : ℂ) :
    ht (ba k) (ds σ k) w = sg (σ k) * hh k w := by rw [ds, ht_smul, sg_inv, hh]

/-- (D) the cell with given signs -/
noncomputable def CellQ (σ : Ln Q → Bool) : Set ℂ := Cell ba (ds σ)

lemma mem_cellQ {σ : Ln Q → Bool} {w : ℂ} : w ∈ CellQ σ ↔ ∀ k, 0 < sg (σ k) * hh k w := by
  simp only [CellQ, Cell, mem_ofPred_eq, ht_ds]

variable (Q) in
/-- (D) the cells that meet the domain -/
def CellIx : Type := {σ : Ln Q → Bool // (CellQ σ ∩ Q.carrier).Nonempty}

instance : Finite (CellIx Q) := inferInstanceAs (Finite (Subtype _))

/-- (D) the cell -/
noncomputable def cel (σ : CellIx Q) : Set ℂ := CellQ σ.1

variable (hQ : Q.IsPolygonalDomain)
include hQ

lemma di_ne (k : Ln Q) : di k ≠ 0 := by
  obtain ⟨⟨e, he⟩, j⟩ := k
  have h1 : e.2 - e.1 ≠ 0 := sub_ne_zero.2 (hQ.side_ne e he).symm
  refine mul_ne_zero ?_ h1
  fin_cases j <;> simp [Complex.I_ne_zero]

lemma ds_ne (σ : Ln Q → Bool) (k : Ln Q) : ds σ k ≠ 0 :=
  mul_ne_zero (by exact_mod_cast sg_ne _) (di_ne hQ k)

omit hQ in
lemma cel_nonempty (σ : CellIx Q) : (Cell ba (ds σ.1)).Nonempty := σ.2.mono inter_subset_left

omit hQ in
lemma mem_closure_cel {σ : CellIx Q} {w : ℂ} :
    w ∈ closure (cel σ) ↔ ∀ k, 0 ≤ sg (σ.1 k) * hh k w := by
  rw [cel, CellQ, mem_closure_cell (cel_nonempty σ)]
  simp only [ht_ds]

/-- (D) the lines of a side -/
noncomputable def lnOf {e : ℂ × ℂ} (he : e ∈ Q.sides) (j : Fin 3) : Ln Q := (⟨e, he⟩, j)

omit hQ in
lemma hh_zero {e : ℂ × ℂ} (he : e ∈ Q.sides) (w : ℂ) :
    hh (lnOf he 0) w = ht e.1 (e.2 - e.1) w := by simp [hh, lnOf, ba, di]

lemma side_line {e : ℂ × ℂ} (he : e ∈ Q.sides) {w : ℂ} (hw : w ∈ segment ℝ e.1 e.2) :
    hh (lnOf he 0) w = 0 := by
  obtain ⟨t, -, -, rfl⟩ := mem_seg_iff.1 hw
  rw [hh_zero]; exact ht_on _ (sub_ne_zero.2 (hQ.side_ne e he).symm) _

/-- **the cells are in the domain** -/
lemma cell_subset (σ : CellIx Q) : cel σ ⊆ Q.carrier := by
  refine convex_cell.isPreconnected.subset_of_closure_inter_subset hQ.isOpen σ.2 ?_
  rintro w ⟨h1, h2⟩
  by_contra h3
  have h4 : w ∈ frontier Q.carrier := by rw [hQ.isOpen.frontier_eq]; exact ⟨h1, h3⟩
  rw [hQ.frontier_eq] at h4
  obtain ⟨e, he, hw⟩ := mem_iUnion₂.1 h4
  have h5 := mem_cellQ.1 h2 (lnOf he 0)
  rw [side_line hQ he hw, mul_zero] at h5
  exact lt_irrefl _ h5

lemma cel_bounded (σ : CellIx Q) : Bornology.IsBounded (Cell ba (ds σ.1)) :=
  hQ.isBounded.subset (cell_subset hQ σ)

omit hQ in
/-- (D) the edges of a cell -/
def EdgeOf (σ : CellIx Q) (e : ℂ × ℂ) : Prop := IsEdge (cel σ) e

/-- a direction that is parallel to no line -/
lemma exists_dir : ∃ v : ℂ, ∀ k : Ln Q, (v / di k).im ≠ 0 := by
  have h1 : ∀ k : Ln Q, {x : ℝ | (((1 : ℂ) + x * Complex.I) / di k).im = 0}.Subsingleton := by
    intro k x hx y hy
    have h2 : ∀ x : ℝ, (((1 : ℂ) + x * Complex.I) / di k).im =
        (1 / di k).im + x * (Complex.I / di k).im := fun x => by
      rw [add_div, Complex.add_im, im_real_smul_div]
    rw [mem_ofPred_eq, h2] at hx hy
    by_contra hxy
    have h3 : (Complex.I / di k).im = 0 := by
      have : (x - y) * (Complex.I / di k).im = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxy)
    rw [h3, mul_zero, add_zero] at hx
    have h4 : (Complex.I / di k).im = (1 / di k).re := by
      rw [div_eq_mul_inv, one_div, Complex.mul_im]; simp
    have h5 : 1 / di k = 0 := Complex.ext (by rw [← h4, h3]; rfl) (by rw [hx]; rfl)
    exact di_ne hQ k (by simpa using h5)
  have h2 : (⋃ k : Ln Q, {x : ℝ | (((1 : ℂ) + x * Complex.I) / di k).im = 0}).Finite :=
    finite_iUnion fun k => (h1 k).finite
  obtain ⟨x, hx⟩ := h2.infinite_compl.nonempty
  refine ⟨1 + x * Complex.I, fun k h => hx (mem_iUnion.2 ⟨k, h⟩)⟩

/-- every point of the domain is in the closure of a cell -/
lemma exists_cell_mem {z : ℂ} (hz : z ∈ Q.carrier) : ∃ σ : CellIx Q, z ∈ closure (cel σ) := by
  classical
  obtain ⟨v, hv⟩ := exists_dir hQ
  let σ : Ln Q → Bool := fun k => decide (0 < hh k z ∨ (hh k z = 0 ∧ 0 < (v / di k).im))
  have h1 : ∀ k, ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < sg (σ k) * hh k (z + t * v) := by
    intro k
    have hc : ContinuousAt (fun t : ℝ => sg (σ k) * hh k (z + t * v)) 0 :=
      (continuous_const.mul ((continuous_ht _ _).comp (by fun_prop))).continuousAt
    rcases lt_trichotomy (hh k z) 0 with h | h | h
    · have h2 : σ k = false := by simp [σ, h.ne, h.le]
      refine (hc.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      simp [h2, sg, h]
    · filter_upwards [self_mem_nhdsWithin] with t ht0
      have h3 : hh k (z + t * v) = t * (v / di k).im := by
        rw [hh, ht_add, im_real_smul_div]; rw [hh] at h; rw [h, zero_add]
      rw [h3]
      rcases lt_or_gt_of_ne (hv k) with h4 | h4
      · have h2 : σ k = false := by simp [σ, h, h4.le]
        rw [h2]; have := mul_pos ht0 (neg_pos.2 h4); simp only [sg]; simp; linarith
      · have h2 : σ k = true := by simp [σ, h, h4]
        rw [h2]; have := mul_pos ht0 h4; simpa [sg] using this
    · have h2 : σ k = true := by simp [σ, h]
      refine (hc.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      simp [h2, sg, h]
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t * v ∈ CellQ σ :=
    (eventually_all.2 h1).mono fun t h => mem_cellQ.2 h
  have h3 : Tendsto (fun t : ℝ => z + t * v) (𝓝[>] 0) (𝓝 z) := by
    have : ContinuousAt (fun t : ℝ => z + t * v) 0 := by fun_prop
    have h4 := this.tendsto
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht1, ht2⟩ := (h2.and (h3.eventually (hQ.isOpen.mem_nhds hz))).exists
  exact ⟨⟨σ, _, ht1, ht2⟩, mem_closure_of_tendsto h3 h2⟩

/-- **the closed cells cover the closed domain** -/
lemma exists_cell {z : ℂ} (hz : z ∈ closure Q.carrier) : ∃ σ : CellIx Q, z ∈ closure (cel σ) := by
  have h1 : IsClosed (⋃ σ : CellIx Q, closure (cel σ)) :=
    isClosed_iUnion_of_finite fun _ => isClosed_closure
  have h2 : Q.carrier ⊆ ⋃ σ : CellIx Q, closure (cel σ) := fun w hw =>
    mem_iUnion.2 (exists_cell_mem hQ hw)
  exact mem_iUnion.1 (closure_minimal h2 h1 hz)

omit hQ in
/-- a line of the family through an inner point of an edge contains the edge -/
lemma edge_line {σ : CellIx Q} {e : ℂ × ℂ} (he : EdgeOf σ e) {p : ℂ}
    (hp : p ∈ openSegment ℝ e.1 e.2) {k : Ln Q} (h : hh k p = 0) : hh k e.1 = 0 ∧ hh k e.2 = 0 := by
  have h1 := IsEdge.line_of_mem (cel_nonempty σ) he hp (k := k) (by rw [ht_ds, h, mul_zero])
  simp only [ht_ds, mul_eq_zero, sg_ne, false_or] at h1
  exact h1

omit hQ in
lemma hh_dir {k : Ln Q} {p q : ℂ} (h1 : hh k p = 0) (h2 : hh k q = 0) :
    ((q - p) / di k).im = 0 := by
  have := ht_add (ba k) (di k) p (q - p)
  rw [add_sub_cancel] at this
  rw [hh] at h1 h2; linarith

/-- the ends of the sides are not inner points of edges -/
lemma edge_no_end {σ : CellIx Q} {e m : ℂ × ℂ} (he : EdgeOf σ e) (hm : m ∈ Q.sides) {p : ℂ}
    (hp : p ∈ openSegment ℝ e.1 e.2) : p ≠ m.1 ∧ p ≠ m.2 := by
  have h0 : m.2 - m.1 ≠ 0 := sub_ne_zero.2 (hQ.side_ne m hm).symm
  have key : ∀ j : Fin 3, j ≠ 0 → hh (lnOf hm 0) p = 0 → hh (lnOf hm j) p = 0 → False := by
    intro j hj h1 h2
    obtain ⟨a1, a2⟩ := edge_line he hp h1
    obtain ⟨b1, b2⟩ := edge_line he hp h2
    have h3 := hh_dir a1 a2
    have h4 := hh_dir b1 b2
    have h5 : di (lnOf hm 0) = m.2 - m.1 := by simp [di, lnOf]
    have h6 : di (lnOf hm j) = Complex.I * (m.2 - m.1) := by
      fin_cases j
      · exact absurd rfl hj
      · simp [di, lnOf]
      · simp [di, lnOf]
    rw [h5] at h3
    rw [h6, mul_comm, ← div_div, Complex.div_I, Complex.neg_im, Complex.mul_I_im, neg_eq_zero] at h4
    have h7 : (e.2 - e.1) / (m.2 - m.1) = 0 := Complex.ext h4 h3
    exact he.dir_ne ((div_eq_zero_iff.1 h7).resolve_right h0)
  constructor
  · rintro rfl
    exact key 1 (by decide) (side_line hQ hm (left_mem_segment ℝ _ _)) (by simp [hh, lnOf, ba, ht])
  · rintro rfl
    exact key 2 (by decide) (side_line hQ hm (right_mem_segment ℝ _ _)) (by simp [hh, lnOf, ba, ht])

/-- an open edge that meets the boundary is in one side -/
lemma edge_side {σ : CellIx Q} {e : ℂ × ℂ} (he : EdgeOf σ e) {p : ℂ}
    (hp : p ∈ openSegment ℝ e.1 e.2) (hpf : p ∈ frontier Q.carrier) :
    ∃ m ∈ Q.sides, openSegment ℝ e.1 e.2 ⊆ openSegment ℝ m.1 m.2 ∧
      segment ℝ e.1 e.2 ⊆ segment ℝ m.1 m.2 ∧ ((e.2 - e.1) / (m.2 - m.1)).im = 0 := by
  rw [hQ.frontier_eq] at hpf
  obtain ⟨m, hm, hpm⟩ := mem_iUnion₂.1 hpf
  have h0 : m.2 - m.1 ≠ 0 := sub_ne_zero.2 (hQ.side_ne m hm).symm
  obtain ⟨a1, a2⟩ := edge_line he hp (side_line hQ hm hpm)
  have hdir := hh_dir a1 a2
  rw [show di (lnOf hm 0) = m.2 - m.1 by simp [di, lnOf]] at hdir
  rw [hh_zero] at a1 a2
  obtain ⟨x, hx⟩ := ht_line h0 a1
  obtain ⟨y, hy⟩ := ht_line h0 a2
  obtain ⟨u, hu0, hu1, hu⟩ := mem_seg_iff.1 hpm
  have hno := fun q hq => edge_no_end hQ he hm (p := q) hq
  have hxy : x ≠ y := fun h => he.ne (by rw [hx, hy, h])
  obtain ⟨t, ht0, ht1, htp⟩ := mem_oseg_iff.1 hp
  have hu' : u = x + t * (y - x) := by
    have h1 : ((u - (x + t * (y - x)) : ℝ) : ℂ) * (m.2 - m.1) = 0 := by
      push_cast; rw [hx, hy] at htp; linear_combination htp - hu
    have h2 := (mul_eq_zero.1 h1).resolve_right h0
    have h3 : u - (x + t * (y - x)) = 0 := by exact_mod_cast h2
    linarith
  have hbt : ∀ c : ℝ, (x < c ∧ c < y) ∨ (y < c ∧ c < x) →
      m.1 + c * (m.2 - m.1) ∈ openSegment ℝ e.1 e.2 := fun c hc => by
    have h1 : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
    have h2 : ((y : ℂ) - x) ≠ 0 := by exact_mod_cast h1
    refine mem_oseg_iff.2 ⟨(c - x) / (y - x), ?_, ?_, ?_⟩
    · rcases hc with hc | hc
      · exact div_pos (by linarith) (by linarith)
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · rcases hc with hc | hc
      · rw [div_lt_one (by linarith)]; linarith
      · rw [div_lt_one_of_neg (by linarith)]; linarith
    · rw [hx, hy]; push_cast; field_simp; ring
  have hub : (x < u ∧ u < y) ∨ (y < u ∧ u < x) := by
    rcases lt_or_gt_of_ne hxy with h | h
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  have hn0 : ¬((x < 0 ∧ 0 < y) ∨ (y < 0 ∧ 0 < x)) := fun h =>
    (edge_no_end hQ he hm (hbt 0 h)).1 (by simp)
  have hn1 : ¬((x < 1 ∧ 1 < y) ∨ (y < 1 ∧ 1 < x)) := fun h =>
    (edge_no_end hQ he hm (hbt 1 h)).2 (by simp)
  have hxI : 0 ≤ x ∧ x ≤ 1 := by
    constructor <;> by_contra h <;> rw [not_le] at h
    · rcases hub with h1 | h1
      · exact hn0 (Or.inl ⟨h, by linarith⟩)
      · linarith
    · rcases hub with h1 | h1
      · linarith
      · exact hn1 (Or.inr ⟨by linarith, h⟩)
  have hyI : 0 ≤ y ∧ y ≤ 1 := by
    constructor <;> by_contra h <;> rw [not_le] at h
    · rcases hub with h1 | h1
      · linarith
      · exact hn0 (Or.inr ⟨h, by linarith⟩)
    · rcases hub with h1 | h1
      · exact hn1 (Or.inl ⟨by linarith, h⟩)
      · linarith
  have hsub : segment ℝ e.1 e.2 ⊆ segment ℝ m.1 m.2 :=
    (convex_segment _ _).segment_subset (mem_seg_iff.2 ⟨x, hxI.1, hxI.2, hx⟩)
      (mem_seg_iff.2 ⟨y, hyI.1, hyI.2, hy⟩)
  refine ⟨m, hm, fun q hq => ?_, hsub, hdir⟩
  have h1 := edge_no_end hQ he hm hq
  exact mem_openSegment_of_ne_left_right h1.1.symm h1.2.symm
    (hsub (openSegment_subset_segment ℝ _ _ hq))

/-- **an open edge is in the domain or in one side** -/
lemma edge_cases {σ : CellIx Q} {e : ℂ × ℂ} (he : EdgeOf σ e) :
    openSegment ℝ e.1 e.2 ⊆ Q.carrier ∨ ∃ m ∈ Q.sides,
      openSegment ℝ e.1 e.2 ⊆ openSegment ℝ m.1 m.2 ∧
      segment ℝ e.1 e.2 ⊆ segment ℝ m.1 m.2 ∧ ((e.2 - e.1) / (m.2 - m.1)).im = 0 := by
  by_cases h : ∃ p ∈ openSegment ℝ e.1 e.2, p ∈ frontier Q.carrier
  · obtain ⟨p, hp, hpf⟩ := h
    exact Or.inr (edge_side hQ he hp hpf)
  · refine Or.inl fun p hp => ?_
    by_contra h1
    refine h ⟨p, hp, ?_⟩
    rw [hQ.isOpen.frontier_eq]
    exact ⟨closure_mono (cell_subset hQ σ)
      (he.mem_closure (openSegment_subset_segment ℝ _ _ hp)), h1⟩

/-- an edge that contains a point of the domain is in the domain -/
lemma edge_inside {σ : CellIx Q} {e : ℂ × ℂ} (he : EdgeOf σ e) {p : ℂ}
    (hp : p ∈ segment ℝ e.1 e.2) (hpQ : p ∈ Q.carrier) : openSegment ℝ e.1 e.2 ⊆ Q.carrier := by
  rcases edge_cases hQ he with h | ⟨m, hm, -, h, -⟩
  · exact h
  · have h1 : p ∈ frontier Q.carrier := by
      rw [hQ.frontier_eq]; exact mem_iUnion₂.2 ⟨m, hm, h hp⟩
    rw [hQ.isOpen.frontier_eq] at h1
    exact absurd hpQ h1.2

omit hQ in
open Classical in
/-- (D) the signs on the other side of an edge -/
noncomputable def flip (σ : Ln Q → Bool) (e : ℂ × ℂ) (k : Ln Q) : Bool :=
  if hh k e.1 = 0 ∧ hh k e.2 = 0 then !σ k else σ k

omit hQ in
lemma flip_flip (σ : Ln Q → Bool) (e : ℂ × ℂ) : flip (flip σ e) (e.2, e.1) = σ := by
  funext k
  simp only [flip]
  by_cases h : hh k e.1 = 0 ∧ hh k e.2 = 0
  · simp [h]
  · have h' : ¬(hh k e.2 = 0 ∧ hh k e.1 = 0) := fun h1 => h h1.symm
    simp [h, h']

/-- near an inner point of an edge the other side of the edge is the cell with the other signs -/
lemma flip_near {σ : CellIx Q} {e : ℂ × ℂ} (he : EdgeOf σ e) {p : ℂ}
    (hp : p ∈ openSegment ℝ e.1 e.2) : ∀ᶠ w : ℂ in 𝓝 0, (w / (e.2 - e.1)).im < 0 →
      p + w ∈ CellQ (flip σ.1 e) := by
  have hpc := mem_closure_cel.1 (he.mem_closure (openSegment_subset_segment ℝ _ _ hp))
  have hp0 : ht e.1 (e.2 - e.1) p = 0 :=
    (he.seg.subset (openSegment_subset_segment ℝ _ _ hp)).2
  have h1 : ∀ k, ∀ᶠ w : ℂ in 𝓝 0, (w / (e.2 - e.1)).im < 0 →
      0 < sg (flip σ.1 e k) * hh k (p + w) := by
    intro k
    by_cases h : hh k e.1 = 0 ∧ hh k e.2 = 0
    · obtain ⟨r, hr, -, h2⟩ := IsEdge.same_line (ds_ne hQ σ.1) (cel_nonempty σ) he (k := k)
        (by rw [ht_ds, h.1, mul_zero]) (by rw [ht_ds, h.2, mul_zero])
      refine Eventually.of_forall fun w hw => ?_
      have h3 : flip σ.1 e k = !σ.1 k := by simp [flip, h]
      have h4 := h2 (p + w)
      rw [ht_ds, ht_add, hp0, zero_add] at h4
      rw [h3, sg_not, neg_mul, h4]
      have := mul_pos hr (neg_pos.2 hw); linarith
    · have h3 : flip σ.1 e k = σ.1 k := by simp only [flip, h, ite_false]
      have h4 : 0 < sg (σ.1 k) * hh k p := by
        refine lt_of_le_of_ne (hpc k) fun h5 => h (edge_line he hp ?_)
        exact (mul_eq_zero.1 h5.symm).resolve_left (sg_ne _)
      have hc : ContinuousAt (fun w : ℂ => sg (σ.1 k) * hh k (p + w)) 0 :=
        (continuous_const.mul ((continuous_ht _ _).comp (by fun_prop))).continuousAt
      rw [h3]
      exact (hc.eventually (lt_mem_nhds (by simpa using h4))).mono fun w hw _ => hw
  filter_upwards [eventually_all.2 h1] with w hw h using mem_cellQ.2 fun k => hw k h

lemma flip_mem {σ : CellIx Q} {e : ℂ × ℂ} (he : EdgeOf σ e)
    (hin : openSegment ℝ e.1 e.2 ⊆ Q.carrier) : (CellQ (flip σ.1 e) ∩ Q.carrier).Nonempty := by
  set p := e.1 + ((1 / 2 : ℝ) : ℂ) * (e.2 - e.1) with hpdef
  have hp : p ∈ openSegment ℝ e.1 e.2 := mem_oseg_iff.2 ⟨1 / 2, by norm_num, by norm_num, rfl⟩
  have h1 : ∀ᶠ w : ℂ in 𝓝 0, p + w ∈ Q.carrier := by
    have : ContinuousAt (fun w : ℂ => p + w) 0 := by fun_prop
    exact this.eventually (hQ.isOpen.mem_nhds (by simpa using hin hp))
  have h2 : Tendsto (fun t : ℝ => (t : ℂ) * (-Complex.I * (e.2 - e.1))) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun t : ℝ => (t : ℂ) * (-Complex.I * (e.2 - e.1))) 0 := by fun_prop
    have h4 := this.tendsto
    simp only [Complex.ofReal_zero, zero_mul] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨h3, h4⟩, h5⟩ := ((h2.eventually ((flip_near hQ he hp).and h1)).and
    self_mem_nhdsWithin).exists
  refine ⟨_, h3 ?_, h4⟩
  rw [im_real_smul_div, mul_div_cancel_right₀ _ he.dir_ne]
  have : (0 : ℝ) < t := h5
  simpa using this

omit hQ in
open Classical in
/-- (D) the cell on the other side of an edge -/
noncomputable def across (σ : CellIx Q) (e : ℂ × ℂ) : CellIx Q :=
  if h : (CellQ (flip σ.1 e) ∩ Q.carrier).Nonempty then ⟨flip σ.1 e, h⟩ else σ

lemma across_val {σ : CellIx Q} {e : ℂ × ℂ} (he : EdgeOf σ e)
    (hin : openSegment ℝ e.1 e.2 ⊆ Q.carrier) : (across σ e).1 = flip σ.1 e := by
  simp only [across, flip_mem hQ he hin, ↓reduceDIte]

/-- **the cell on the other side has the opposite edge** -/
lemma across_edge {σ : CellIx Q} {e : ℂ × ℂ} (he : EdgeOf σ e)
    (hin : openSegment ℝ e.1 e.2 ⊆ Q.carrier) : EdgeOf (across σ e) (e.2, e.1) := by
  have hv := across_val hQ he hin
  obtain ⟨k₀, h1, h2⟩ := IsEdge.exists_line (cel_nonempty σ) he
  have a1 : hh k₀ e.1 = 0 := by simpa [ht_ds, sg_ne] using h1
  have a2 : hh k₀ e.2 = 0 := by simpa [ht_ds, sg_ne] using h2
  have hrev : ∀ w, ht e.2 (e.1 - e.2) w = -ht e.1 (e.2 - e.1) w := fun w => by
    have h3 : ht e.1 (e.2 - e.1) e.2 = 0 := by
      rw [ht, div_self he.dir_ne]; simp
    rw [← ht_base h3, show e.1 - e.2 = ((-1 : ℝ) : ℂ) * (e.2 - e.1) by push_cast; ring, ht_smul]
    norm_num
  refine ⟨he.ne.symm, ?_, fun w hw => ?_⟩
  · rw [segment_symm]
    refine he.seg.trans ?_
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq, hrev, neg_eq_zero]
    refine and_congr_left fun hw => ?_
    rw [mem_closure_cel, mem_closure_cel, hv]
    refine forall_congr' fun k => ?_
    by_cases h : hh k e.1 = 0 ∧ hh k e.2 = 0
    · obtain ⟨r, hr, -, h3⟩ := IsEdge.same_line (ds_ne hQ σ.1) (cel_nonempty σ) he (k := k)
        (by rw [ht_ds, h.1, mul_zero]) (by rw [ht_ds, h.2, mul_zero])
      have h4 := h3 w
      rw [hw, mul_zero, ht_ds] at h4
      have h5 : hh k w = 0 := (mul_eq_zero.1 h4).resolve_left (sg_ne _)
      simp [h5]
    · simp only [flip, h, ite_false]
  · simp only [hrev]
    obtain ⟨r, hr, -, h3⟩ := IsEdge.same_line (ds_ne hQ σ.1) (cel_nonempty σ) he h1 h2
    have h4 := h3 w
    have h5 := mem_cellQ.1 (show w ∈ CellQ (across σ e).1 from hw) k₀
    rw [hv, show flip σ.1 e k₀ = !σ.1 k₀ by simp [flip, a1, a2], sg_not] at h5
    rw [ht_ds] at h4
    have h6 : r * ht e.1 (e.2 - e.1) w < 0 := by rw [← h4]; linarith
    have := (mul_neg_iff.1 h6).resolve_right fun h => absurd hr (not_lt.2 h.1.le)
    linarith [this.2]

lemma across_across {σ : CellIx Q} {e : ℂ × ℂ} (he : EdgeOf σ e)
    (hin : openSegment ℝ e.1 e.2 ⊆ Q.carrier) : across (across σ e) (e.2, e.1) = σ := by
  apply Subtype.ext
  have hin' : openSegment ℝ (e.2, e.1).1 (e.2, e.1).2 ⊆ Q.carrier := by
    rw [openSegment_symm]; exact hin
  rw [across_val hQ (across_edge hQ he hin) hin', across_val hQ he hin, flip_flip]

/-- two cells at a point `q` of the domain through which only lines through `z` pass -/
lemma cells_step {X : Type*} {φ : CellIx Q → X} {z q : ℂ} (hqQ : q ∈ Q.carrier) (hzq : z ≠ q)
    (hq : ∀ k : Ln Q, hh k z ≠ 0 → 0 < hh k q * hh k z)
    (hφ : ∀ (σ : CellIx Q) (e : ℂ × ℂ), EdgeOf σ e → openSegment ℝ e.1 e.2 ⊆ Q.carrier →
      z ∈ segment ℝ e.1 e.2 → φ σ = φ (across σ e)) {σ σ' : CellIx Q}
    (h : q ∈ closure (cel σ)) (h' : q ∈ closure (cel σ')) : φ σ = φ σ' := by
  by_cases hσ : σ = σ'
  · rw [hσ]
  have hzc : ∀ τ : CellIx Q, q ∈ closure (cel τ) → z ∈ closure (cel τ) := fun τ hτ => by
    rw [mem_closure_cel] at hτ ⊢
    intro k
    rcases eq_or_ne (hh k z) 0 with h0 | h0
    · rw [h0, mul_zero]
    · have h1 := hτ k
      have h2 := hq k h0
      have h3 : 0 ≤ sg (τ.1 k) * hh k q * (hh k q * hh k z) := mul_nonneg h1 h2.le
      have h4 : hh k q ≠ 0 := fun h => by rw [h, zero_mul] at h2; exact lt_irrefl _ h2
      have h5 : sg (τ.1 k) * hh k q * (hh k q * hh k z) =
        hh k q ^ 2 * (sg (τ.1 k) * hh k z) := by ring
      rw [h5] at h3
      exact nonneg_of_mul_nonneg_right h3 (by positivity)
  have hdiff : ∀ k, σ.1 k ≠ σ'.1 k → hh k q = 0 ∧ hh k z = 0 := fun k hk => by
    have h1 := mem_closure_cel.1 h k
    have h2 := mem_closure_cel.1 h' k
    rw [eq_not hk, sg_not] at h2
    have h3 : sg (σ.1 k) * hh k q = 0 := by linarith
    have h4 := (mul_eq_zero.1 h3).resolve_left (sg_ne _)
    refine ⟨h4, ?_⟩
    by_contra h5
    have := hq k h5
    rw [h4, zero_mul] at this; exact lt_irrefl _ this
  obtain ⟨k₀, hk₀⟩ : ∃ k, σ.1 k ≠ σ'.1 k := by
    by_contra h1
    push Not at h1
    exact hσ (Subtype.ext (funext h1))
  obtain ⟨b1, b2⟩ := hdiff k₀ hk₀
  obtain ⟨e, he, -, -, hqe, hze⟩ := exists_edge (ds_ne hQ σ.1) (cel_bounded hQ σ) (k := k₀) h
    (hzc σ h) (by rw [ht_ds, b1, mul_zero]) (by rw [ht_ds, b2, mul_zero]) hzq.symm
  have hin := edge_inside hQ he hqe hqQ
  rw [hφ σ e he hin hze]
  congr 1
  apply Subtype.ext
  rw [across_val hQ he hin]
  -- a line contains the edge if and only if it contains `q` and `z`
  have hq0 : ht e.1 (e.2 - e.1) q = 0 := (he.seg.subset hqe).2
  have hz0 : ht e.1 (e.2 - e.1) z = 0 := (he.seg.subset hze).2
  have hiff : ∀ k : Ln Q, hh k q = 0 → hh k z = 0 → hh k e.1 = 0 ∧ hh k e.2 = 0 := fun k h1 h2 => by
    have h3 := hh_dir h1 h2
    obtain ⟨x, hx⟩ := ht_line he.dir_ne hq0
    obtain ⟨y, hy⟩ := ht_line he.dir_ne hz0
    have h4 : z - q = ((y - x : ℝ) : ℂ) * (e.2 - e.1) := by push_cast; rw [hx, hy]; ring
    have h5 : y - x ≠ 0 := fun h5 => by
      rw [h5] at h4; simp only [Complex.ofReal_zero, zero_mul] at h4
      exact hzq (sub_eq_zero.1 h4)
    rw [h4, im_real_smul_div] at h3
    have h6 := (mul_eq_zero.1 h3).resolve_left h5
    have h7 : ∀ c : ℝ, hh k (q + c * (e.2 - e.1)) = 0 := fun c => by
      rw [hh, ht_add, im_real_smul_div, h6, mul_zero, add_zero]; exact h1
    constructor
    · have := h7 (-x)
      rwa [show q + ((-x : ℝ) : ℂ) * (e.2 - e.1) = e.1 by push_cast; rw [hx]; ring] at this
    · have := h7 (1 - x)
      rwa [show q + ((1 - x : ℝ) : ℂ) * (e.2 - e.1) = e.2 by push_cast; rw [hx]; ring] at this
  obtain ⟨w, hw⟩ := cel_nonempty σ
  obtain ⟨w', hw'⟩ := cel_nonempty σ'
  replace hw := mem_cellQ.1 (show w ∈ CellQ σ.1 from hw)
  replace hw' := mem_cellQ.1 (show w' ∈ CellQ σ'.1 from hw')
  funext k
  by_cases hk : hh k e.1 = 0 ∧ hh k e.2 = 0
  · simp only [flip, hk, and_self, ite_true]
    by_contra h1
    have h1' : σ.1 k = σ'.1 k := by
      rcases hb : σ.1 k <;> rcases hb' : σ'.1 k <;> simp_all
    obtain ⟨c1, c2⟩ := hiff k₀ b1 b2
    obtain ⟨r, hr, -, h3⟩ := IsEdge.same_line (ds_ne hQ σ.1) (cel_nonempty σ) he (k := k)
        (by rw [ht_ds, hk.1, mul_zero]) (by rw [ht_ds, hk.2, mul_zero])
    obtain ⟨r', hr', -, h3'⟩ := IsEdge.same_line (ds_ne hQ σ.1) (cel_nonempty σ) he (k := k₀)
        (by rw [ht_ds, c1, mul_zero]) (by rw [ht_ds, c2, mul_zero])
    simp only [ht_ds] at h3 h3'
    have d1 := hw' k
    rw [← h1', h3] at d1
    have d2 := hw' k₀
    rw [eq_not hk₀, sg_not, neg_mul, h3'] at d2
    have d3 := (pos_iff_pos_of_mul_pos d1).1 hr
    have d4 := mul_pos hr' d3
    linarith
  · simp only [flip, hk, ite_false]
    by_contra h1
    obtain ⟨c1, c2⟩ := hdiff k h1
    exact hk (hiff k c1 c2)

/-- **two cells at `z` are joined through edges at `z`** if they meet a connected set `V` of the
domain near `z`: a function that does not change across the edges through `z` has the same value -/
theorem cells_at {X : Type*} {φ : CellIx Q → X} {z : ℂ} {V : Set ℂ} (hV : IsPreconnected V)
    (hVQ : V ⊆ Q.carrier) (hzV : z ∉ V)
    (hq : ∀ q ∈ V, ∀ k : Ln Q, hh k z ≠ 0 → 0 < hh k q * hh k z)
    (hφ : ∀ (σ : CellIx Q) (e : ℂ × ℂ), EdgeOf σ e → openSegment ℝ e.1 e.2 ⊆ Q.carrier →
      z ∈ segment ℝ e.1 e.2 → φ σ = φ (across σ e)) {σ σ' : CellIx Q} {q q' : ℂ} (hqV : q ∈ V)
    (hqV' : q' ∈ V) (h : q ∈ closure (cel σ)) (h' : q' ∈ closure (cel σ')) : φ σ = φ σ' := by
  have hstep : ∀ q ∈ V, ∀ τ τ' : CellIx Q, q ∈ closure (cel τ) → q ∈ closure (cel τ') →
      φ τ = φ τ' := fun q hqV τ τ' h h' =>
    cells_step hQ (hVQ hqV) (fun h => hzV (by rw [h]; exact hqV)) (hq q hqV) hφ h h'
  have hnear : ∀ q : ℂ, ∀ᶠ y in 𝓝 q, ∀ τ : CellIx Q, y ∈ closure (cel τ) → q ∈ closure (cel τ) :=
    fun q => eventually_all.2 fun τ => by
      by_cases h1 : q ∈ closure (cel τ)
      · exact Eventually.of_forall fun _ _ => h1
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h1] with y hy h2 using absurd h2 hy
  refine hV.induction₂ (fun a b => ∀ τ τ' : CellIx Q, a ∈ closure (cel τ) → b ∈ closure (cel τ') →
    φ τ = φ τ') ?_ ?_ ?_ hqV hqV' σ σ' h h'
  · intro a ha
    filter_upwards [(hnear a).filter_mono nhdsWithin_le_nhds] with b hb
    exact fun τ τ' h1 h2 => hstep a ha τ τ' h1 (hb τ' h2)
  · intro a b c _ hb _ h1 h2 τ τ' h3 h4
    obtain ⟨ρ, hρ⟩ := exists_cell_mem hQ (hVQ hb)
    exact (h1 τ ρ h3 hρ).trans (h2 ρ τ' hρ h4)
  · exact fun a b _ _ h1 τ τ' h3 h4 => (h1 τ' τ h4 h3).symm

omit hQ in
/-- the lines near a point -/
lemma lines_near (z : ℂ) : ∀ᶠ q in 𝓝 z, ∀ k : Ln Q, hh k z ≠ 0 → 0 < hh k q * hh k z :=
  eventually_all.2 fun k => by
    by_cases h : hh k z = 0
    · exact Eventually.of_forall fun _ h1 => absurd h h1
    · have hc : ContinuousAt (fun q => hh k q * hh k z) z :=
        ((continuous_ht _ _).mul continuous_const).continuousAt
      have h1 : 0 < hh k z * hh k z := mul_self_pos.2 h
      exact (hc.eventually (lt_mem_nhds h1)).mono fun q hq _ => hq

end Sat18Cnt
end RationalBilliards
