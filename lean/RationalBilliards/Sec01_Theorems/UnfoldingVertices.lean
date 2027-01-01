/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.PolygonConstant
import RationalBilliards.Sec15_LShape.LSurfaceInStratum

/-!
# The marked points of `X_Q` over a vertex

Paper v14, tex 316–320, 360–371.  Let `z` be a vertex of the rational polygonal domain `Q` at which
`Q` has one sector, of angle `α`, and assume that the reflections in the sides of `Q` that end at
`z` generate the group `G_Q`.  Then `X_Q` has one marked point over `z`, with cone angle `|G_Q| α`:

* `Pt_sector`: the cells of one copy of `Q` at `z` give one point;
* `Pt_side`: the two copies that a side at `z` glues give the same point;
* `Pt_all`: so all copies do;
* `order_vertex`: the cone angle of this point is `2 π n` if `|G_Q| α = 2 π n`;
* **`xq_profile`**: if every vertex of `Q` is of this kind, the marked points of `X_Q` are the
  vertices of `Q`, with the orders `n - 1`.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Function MeasureTheory
open scoped ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open PolySystem Sat18 GeoSys Table

variable {Q : Table}

section Vertex

variable {hQ : Q.IsPolygonalDomain} (H : GeoSys (cutSys hQ)) {z : ℂ}

/-- a cell that comes near `z` has `z` in its closure -/
lemma cell_at_of_near {q : ℂ} (hq : ∀ k : Ln Q, hh k z ≠ 0 → 0 < hh k q * hh k z) {τ : CellIx Q}
    (hτ : q ∈ closure (cel τ)) : z ∈ closure (cel τ) := by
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

/-- **the cells of one copy at a vertex with one sector give one point** -/
lemma Pt_sector (hz : z ∉ Q.carrier)
    (hsec : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → IsPreconnected (Q.carrier ∩ ball z ε))
    {g : Q.reflGroup} {σ τ : CellIx Q} (h : z ∈ closure (cel σ)) (h' : z ∈ closure (cel τ)) :
    Pt H g σ z = Pt H g τ z := by
  obtain ⟨ε₀, hε₀, hsec⟩ := hsec
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff_ball.1 (lines_near (Q := Q) z)
  have hε : 0 < min (ε₀ / 2) ε₁ := lt_min (half_pos hε₀) hε₁
  obtain ⟨q, hq, hqV⟩ := cell_near h hε
  obtain ⟨q', hq', hqV'⟩ := cell_near h' hε
  exact cells_at hQ (φ := fun σ => Pt H g σ z)
    (hsec _ hε ((min_le_left _ _).trans_lt (half_lt_self hε₀))) inter_subset_left
    (fun h => hz h.1) (fun w hw => h1 w (ball_subset_ball (min_le_right _ _) hw.2))
    (fun _ _ he hin hze => Pt_across H he hin hze) ⟨cell_subset hQ σ hq, hqV.1⟩
    ⟨cell_subset hQ τ hq', hqV'.1⟩ (subset_closure hq) (subset_closure hq')

/-- a side has an edge of a cell at each of its ends -/
lemma exists_edge_at {m : ℂ × ℂ} (hm : m ∈ Q.sides) (hz : z = m.1 ∨ z = m.2)
    (hQ : Q.IsPolygonalDomain) : ∃ (σ : CellIx Q) (e : ℂ × ℂ), EdgeOf σ e ∧
      ¬ openSegment ℝ e.1 e.2 ⊆ Q.carrier ∧ linRefl (e.2 - e.1) = linRefl (m.2 - m.1) ∧
      z ∈ segment ℝ e.1 e.2 ∧ (z = e.1 ∨ z = e.2) := by
  have hD : m.2 - m.1 ≠ 0 := sub_ne_zero.2 (hQ.side_ne m hm).symm
  have hzm : z ∈ segment ℝ m.1 m.2 := by
    rcases hz with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  -- an inner point `p` of the side near `z`
  obtain ⟨p, hp, hpm, hpz⟩ : ∃ p, (∀ k : Ln Q, hh k z ≠ 0 → 0 < hh k p * hh k z) ∧
      p ∈ openSegment ℝ m.1 m.2 ∧ p ≠ z := by
    have hc : z ∈ closure (openSegment ℝ m.1 m.2) := by
      rw [closure_openSegment]; exact hzm
    obtain ⟨p, h1, h2⟩ := mem_closure_iff_nhds.1 hc _ (lines_near (Q := Q) z)
    refine ⟨p, h1, h2, ?_⟩
    rintro rfl
    exact ends_notMem_side (hQ := hQ) ⟨m, hm, hz⟩ hm h2
  have hpf : p ∈ frontier Q.carrier := by
    rw [hQ.frontier_eq]
    exact mem_iUnion₂.2 ⟨m, hm, openSegment_subset_segment ℝ _ _ hpm⟩
  obtain ⟨σ, hσ⟩ := exists_cell hQ (frontier_subset_closure hpf)
  have hσz := cell_at_of_near hp hσ
  have b1 := side_line hQ hm (openSegment_subset_segment ℝ _ _ hpm)
  have b2 := side_line hQ hm hzm
  obtain ⟨e, he, ⟨r, hr, hre⟩, he1, hpe, hze⟩ := exists_edge (ds_ne hQ σ.1) (cel_bounded hQ σ)
    (k := lnOf hm 0) hσ hσz (by rw [ht_ds, b1, mul_zero]) (by rw [ht_ds, b2, mul_zero]) hpz
  refine ⟨σ, e, he, fun hin => ?_, ?_, hze, ?_⟩
  · -- the middle of `p` and `z` is on the side and on the open edge
    have h1 : midpoint ℝ p z ∈ openSegment ℝ e.1 e.2 := by
      obtain ⟨s, hs0, hs1, hs⟩ := mem_seg_iff.1 hpe
      obtain ⟨t, ht0, ht1, ht⟩ := mem_seg_iff.1 hze
      have hst : s ≠ t := fun h => hpz (by rw [hs, ht, h])
      refine mem_oseg_iff.2 ⟨(s + t) / 2, ?_, ?_, ?_⟩
      · rcases lt_or_gt_of_ne hst with h | h <;> linarith
      · rcases lt_or_gt_of_ne hst with h | h <;> linarith
      · rw [midpoint_eq_smul_add, hs, ht, invOf_eq_inv, Complex.real_smul]; push_cast; ring
    have h2 : midpoint ℝ p z ∈ segment ℝ m.1 m.2 :=
      (convex_segment _ _).segment_subset (openSegment_subset_segment ℝ _ _ hpm) hzm
        (midpoint_mem_segment p z)
    have h3 : midpoint ℝ p z ∈ frontier Q.carrier := by
      rw [hQ.frontier_eq]; exact mem_iUnion₂.2 ⟨m, hm, h2⟩
    rw [hQ.isOpen.frontier_eq] at h3
    exact h3.2 (hin h1)
  · have h1 : di (lnOf hm 0) = m.2 - m.1 := by simp [di, lnOf]
    rw [hre, ds, h1, ← mul_assoc, ← Complex.ofReal_mul]
    exact linRefl_mul_left (mul_ne_zero hr.ne' (sg_ne _)) _
  · by_contra h
    rw [not_or] at h
    have h1 : z ∈ openSegment ℝ e.1 e.2 :=
      mem_openSegment_of_ne_left_right (Ne.symm h.1) (Ne.symm h.2) hze
    have h2 := edge_no_end hQ he hm h1
    rcases hz with hz | hz
    · exact h2.1 hz
    · exact h2.2 hz

/-- **a side at `z` glues two copies at `z`** -/
lemma Pt_side {m : ℂ × ℂ} (hm : m ∈ Q.sides) (hz : z = m.1 ∨ z = m.2) (g : Q.reflGroup) :
    ∃ σ : CellIx Q, z ∈ closure (cel σ) ∧
      Pt H g σ z = Pt H (g * ⟨linRefl (m.2 - m.1), Q.linRefl_mem hm⟩) σ z := by
  obtain ⟨σ, e, he, hin, hpar, hze, -⟩ := exists_edge_at hm hz hQ
  have hr := refl_mem hQ he hin
  refine ⟨σ, he.mem_closure hze, (Pt_mirror H he hin hr hze).trans ?_⟩
  congr 2
  exact Subtype.ext hpar

/-- (D) **a vertex with one sector** of angle `α`, `|G_Q| α = 2 π n`, whose sides generate `G_Q` -/
structure OneSector (Q : Table) (z : ℂ) (n : ℕ) : Prop where
  /-- the domain near `z` is connected, and its angle is `2 π n / |G_Q|` -/
  sector : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → IsPreconnected (Q.carrier ∩ ball z ε) ∧
    Q.groupOrder * (volume (Q.carrier ∩ ball z ε)).toReal = n * Real.pi * ε ^ 2
  /-- the reflections in the sides at `z` generate the group -/
  gen : Q.reflGroup ≤
    Subgroup.closure {ρ | ∃ m ∈ Q.sides, (z = m.1 ∨ z = m.2) ∧ ρ = linRefl (m.2 - m.1)}

/-- **all copies give one point over `z`** -/
theorem Pt_all {n : ℕ} (hz : z ∈ ends Q) (h : OneSector Q z n) {g g' : Q.reflGroup}
    {σ τ : CellIx Q} (hσ : z ∈ closure (cel σ)) (hτ : z ∈ closure (cel τ)) :
    Pt H g σ z = Pt H g' τ z := by
  have hzQ := ends_notMem (hQ := hQ) hz
  have hs : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → IsPreconnected (Q.carrier ∩ ball z ε) := by
    obtain ⟨ε₀, h0, h1⟩ := h.sector
    exact ⟨ε₀, h0, fun ε a b => (h1 ε a b).1⟩
  have key : ∀ x ∈ Subgroup.closure
      {ρ | ∃ m ∈ Q.sides, (z = m.1 ∨ z = m.2) ∧ ρ = linRefl (m.2 - m.1)},
      ∃ hx : x ∈ Q.reflGroup, ∀ g : Q.reflGroup, Pt H g σ z = Pt H (g * ⟨x, hx⟩) σ z := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨m, hm, hzm, rfl⟩ := hx
      refine ⟨Q.linRefl_mem hm, fun g => ?_⟩
      obtain ⟨ρ, hρ, h1⟩ := Pt_side H hm hzm g
      rw [Pt_sector H hzQ hs hσ hρ, h1]
      exact Pt_sector H hzQ hs hρ hσ
    | one => exact ⟨one_mem _, fun g => by rw [show g * ⟨1, _⟩ = g from mul_one g]⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨a1, a2⟩ := ihx
      obtain ⟨b1, b2⟩ := ihy
      refine ⟨mul_mem a1 b1, fun g => ?_⟩
      rw [a2, b2, mul_assoc]; rfl
    | inv x _ ih =>
      obtain ⟨a1, a2⟩ := ih
      refine ⟨inv_mem a1, fun g => ?_⟩
      have h1 := a2 (g * ⟨x⁻¹, inv_mem a1⟩)
      rw [h1, mul_assoc, show (⟨x⁻¹, inv_mem a1⟩ : Q.reflGroup) * ⟨x, a1⟩ = 1 from
        Subtype.ext (inv_mul_cancel x), mul_one]
  obtain ⟨h1, h2⟩ := key _ (h.gen (g⁻¹ * g').2)
  rw [h2 g, show g * ⟨((g⁻¹ * g' : Q.reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ), h1⟩ = g' from
    mul_inv_cancel_left g g']
  exact Pt_sector H hzQ hs hσ hτ

/-- the area of the domain near `z`, from the cells -/
lemma volume_near (hQ : Q.IsPolygonalDomain) (z : ℂ) (ε : ℝ) :
    ∑ᶠ σ : CellIx Q, (volume (cel σ ∩ ball z ε)).toReal =
      (volume (Q.carrier ∩ ball z ε)).toReal := by
  have h0 : ∀ σ : CellIx Q, MeasurableSet (cel σ ∩ ball z ε) := fun σ =>
    (isOpen_cell.inter isOpen_ball).measurableSet
  have := Fintype.ofFinite (CellIx Q)
  have hfin : ∀ σ : CellIx Q, volume (cel σ ∩ ball z ε) ≠ ∞ := fun σ =>
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  rw [finsum_eq_sum_of_fintype, ← ENNReal.toReal_sum fun σ _ => hfin σ]
  congr 1
  rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion (fun σ τ h =>
    (cel_disjoint h).mono inter_subset_left inter_subset_left) h0]
  refine le_antisymm (measure_mono (iUnion_subset fun σ =>
    inter_subset_inter_left _ (cell_subset hQ σ))) ?_
  have h1 : Q.carrier ∩ ball z ε ⊆
      (⋃ σ : CellIx Q, cel σ ∩ ball z ε) ∪ ⋃ σ : CellIx Q, frontier (cel σ) := by
    rintro w ⟨hw, hw'⟩
    obtain ⟨σ, hσ⟩ := exists_cell_mem hQ hw
    by_cases h : w ∈ cel σ
    · exact Or.inl (mem_iUnion.2 ⟨σ, h, hw'⟩)
    · refine Or.inr (mem_iUnion.2 ⟨σ, ?_⟩)
      have h3 : IsOpen (cel σ) := isOpen_cell
      rw [h3.frontier_eq]; exact ⟨hσ, h⟩
  refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
  have h2 : volume (⋃ σ : CellIx Q, frontier (cel σ)) = 0 :=
    measure_iUnion_null fun σ => (convex_cell : Convex ℝ (cel σ)).addHaar_frontier volume
  rw [h2, add_zero]

/-- the area of a piece near the image of `z` -/
lemma volume_piece_near (hQ : Q.IsPolygonalDomain) (i : Q.reflGroup × CellIx Q) (z : ℂ) (ε : ℝ) :
    volume ((cutSys hQ).piece i ∩ ball ((i.1 : ℂ ≃ₗᵢ[ℝ] ℂ) z) ε) = volume (cel i.2 ∩ ball z ε) := by
  have h1 : (cutSys hQ).piece i ∩ ball ((i.1 : ℂ ≃ₗᵢ[ℝ] ℂ) z) ε =
      (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ) '' (cel i.2 ∩ ball z ε) := by
    rw [image_inter (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ).injective, LinearIsometryEquiv.image_ball]; rfl
  have h3 := (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ).measurePreserving.measure_preimage_emb
    (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ).toHomeomorph.measurableEmbedding
      ((i.1 : ℂ ≃ₗᵢ[ℝ] ℂ) '' (cel i.2 ∩ ball z ε))
  rw [preimage_image_eq _ (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ).injective] at h3
  rw [h1]; exact h3.symm

/-- **the cone angle over `z`** is `2 π n = |G_Q| α` -/
theorem order_vertex (hr : Q.IsRational) {n : ℕ} (hz : z ∈ ends Q) (h : OneSector Q z n)
    {g : Q.reflGroup} {σ : CellIx Q} (hσ : z ∈ closure (cel σ)) : H.order (Pt H g σ z) = n := by
  classical
  have hzQ := ends_notMem (hQ := hQ) hz
  have : Finite Q.reflGroup := hr.to_subtype
  obtain ⟨m, hm, hzm⟩ := id hz
  obtain ⟨σ₀, e, he, -, -, hze, hze'⟩ := exists_edge_at hm hzm hQ
  have hσ₀ : z ∈ closure (cel σ₀) := he.mem_closure hze
  have hfr : ∀ (g' : Q.reflGroup) (τ : CellIx Q), z ∈ closure (cel τ) →
      (g' : ℂ ≃ₗᵢ[ℝ] ℂ) z ∈ frontier ((cutSys hQ).piece (g', τ)) := fun g' τ hτ => by
    rw [(H.surf.wellFormed.isOpen _).frontier_eq]
    refine ⟨mem_closure_piece.2 hτ, ?_⟩
    rintro ⟨w, hw, hwz⟩
    rw [(g' : ℂ ≃ₗᵢ[ℝ] ℂ).injective hwz] at hw
    exact hzQ (cell_subset hQ τ hw)
  let a : Fr (cutSys hQ) := ⟨((g, σ₀), (g : ℂ ≃ₗᵢ[ℝ] ℂ) z), hfr g σ₀ hσ₀⟩
  have ha : a ∈ Vert (cutSys hQ) := by
    have h1 : a.1 ∈ (cutSys hQ).cornerSet := by
      refine ⟨orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) e, (mem_cutSides hQ).2 ⟨e, he, rfl⟩, ?_⟩
      change (g : ℂ ≃ₗᵢ[ℝ] ℂ) z = _ ∨ (g : ℂ ≃ₗᵢ[ℝ] ℂ) z = _
      unfold orientSide
      split_ifs <;> rcases hze' with h1 | h1 <;> rw [h1] <;> simp
    rw [cornerSet_eq H.surf H.simple] at h1
    obtain ⟨b, hb, hba⟩ := h1
    obtain rfl : b = a := Subtype.ext hba
    exact hb
  have hPt : ∀ (g' : Q.reflGroup) (τ : CellIx Q) (w : ℂ) (hw : (g' : ℂ ≃ₗᵢ[ℝ] ℂ) w ∈
      frontier ((cutSys hQ).piece (g', τ))), w ∈ closure (cel τ) →
      (prj (ofFr ⟨((g', τ), (g' : ℂ ≃ₗᵢ[ℝ] ℂ) w), hw⟩) : H.Space) = Pt H g' τ w :=
    fun g' τ w hw hwτ => by rw [Pt_eq H hwτ]; rfl
  have haP : (prj (ofFr a) : H.Space) = Pt H g σ₀ z := hPt g σ₀ z _ hσ₀
  rw [Pt_all H hz h (g' := g) hσ hσ₀, ← haP]
  refine H.order_of_area ha ?_
  have := H.finite
  -- the corners at the point
  have hcls : (cutSys hQ).cornerClass a.1 =
      (fun i : Q.reflGroup × CellIx Q => (i, (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ) z)) ''
        {i | z ∈ closure (cel i.2)} := by
    rw [cornerClass_eq_fibre H.surf H.simple ha]
    ext w
    constructor
    · rintro ⟨⟨⟨⟨g', τ⟩, ζ⟩, hb⟩, hb', rfl⟩
      obtain ⟨z', rfl⟩ := (g' : ℂ ≃ₗᵢ[ℝ] ℂ).surjective ζ
      have hz' : z' ∈ closure (cel τ) := mem_closure_piece.1 (frontier_subset_closure hb)
      have h1 : Pt H g' τ z' = Pt H g σ₀ z := (hPt g' τ z' hb hz').symm.trans (hb'.trans haP)
      have h2 := congrArg (fold hQ H) h1
      rw [fold_Pt hQ _ hz', fold_Pt hQ _ hσ₀] at h2
      subst h2
      exact ⟨(g', τ), hz', rfl⟩
    · rintro ⟨⟨g', τ⟩, hτ, rfl⟩
      have hτ' : z ∈ closure (cel τ) := hτ
      let b : Fr (cutSys hQ) := ⟨((g', τ), (g' : ℂ ≃ₗᵢ[ℝ] ℂ) z), hfr g' τ hτ'⟩
      have h1 : (prj (ofFr b) : H.Space) = Pt H g' τ z := hPt g' τ z _ hτ'
      have h2 : Pt H g' τ z = Pt H g σ₀ z := Pt_all H hz h hτ' hσ₀
      have h3 : (prj (ofFr b) : H.Space) = prj (ofFr a) := h1.trans (h2.trans haP.symm)
      exact ⟨b, h3, rfl⟩
  obtain ⟨ε₀, hε₀, hsec⟩ := h.sector
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff_ball.1 (lines_near (Q := Q) z)
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun ε hε hεm => ?_⟩
  rw [hcls, finsum_mem_image (fun i _ j _ hij => congrArg Prod.fst hij)]
  dsimp only
  simp only [volume_piece_near hQ]
  have h2 : (Function.support fun i : Q.reflGroup × CellIx Q =>
      (volume (cel i.2 ∩ ball z ε)).toReal) ⊆ {i | z ∈ closure (cel i.2)} := by
    intro i hi
    by_contra hiz
    refine hi ?_
    have h3 : cel i.2 ∩ ball z ε = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw => hiz ?_
      exact cell_at_of_near (h1 w (ball_subset_ball (hεm.le.trans (min_le_right _ _)) hw.2))
        (subset_closure hw.1)
    change (volume (cel i.2 ∩ ball z ε)).toReal = 0
    rw [h3, measure_empty, ENNReal.toReal_zero]
  rw [finsum_mem_def, indicator_eq_self.2 h2]
  have _ := Fintype.ofFinite Q.reflGroup
  have _ := Fintype.ofFinite (CellIx Q)
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← finsum_eq_sum_of_fintype,
    volume_near hQ, ← Nat.card_eq_fintype_card]
  exact (hsec ε hε (hεm.trans_le (min_le_left _ _))).2

end Vertex

/-! ### All marked points -/

/-- **the marked points of `X_Q`** when every vertex `z` of `Q` has one sector of angle
`2 π f(z) / |G_Q|` and sides that generate `G_Q`: they are the vertices of `Q`, and the point over
`z` has order `f(z) - 1` -/
theorem xq_profile (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational) {f : ℂ → ℕ}
    (h : ∀ z ∈ ends Q, OneSector Q z (f z)) :
    ∃ e : Fin (xqN hQ hr) ≃ ends Q, ∀ i, xqK hQ hr i + 1 = f (e i) := by
  set H := geoSys_cut hQ hr
  have hc : ∀ z ∈ ends Q, ∃ σ : CellIx Q, z ∈ closure (cel σ) := by
    rintro z ⟨m, hm, hz⟩
    obtain ⟨σ, e, he, -, -, hze, -⟩ := exists_edge_at hm hz hQ
    exact ⟨σ, he.mem_closure hze⟩
  have hx : ∀ i, ∃ (g : Q.reflGroup) (σ : CellIx Q) (z : ℂ), z ∈ ends Q ∧
      z ∈ closure (cel σ) ∧ Pt H g σ z = xqP hQ hr i := fun i => by
    have : xqP hQ hr i ∈ verts H := by rw [← xq_range]; exact mem_range_self i
    exact this
  choose g σ z hz hσ hP using hx
  let F : Fin (xqN hQ hr) → ends Q := fun i => ⟨z i, hz i⟩
  have hF : Function.Bijective F := by
    constructor
    · intro i j hij
      have h1 : z i = z j := congrArg Subtype.val hij
      refine xq_inj hQ hr ?_
      rw [← hP i, ← hP j]
      have h2 : z i ∈ closure (cel (σ j)) := h1 ▸ hσ j
      rw [← h1]
      exact Pt_all H (hz i) (h _ (hz i)) (hσ i) h2
    · rintro ⟨w, hw⟩
      obtain ⟨τ, hτ⟩ := hc w hw
      have h1 : Pt H 1 τ w ∈ range (xqP hQ hr) := by
        rw [xq_range]; exact ⟨1, τ, w, hw, hτ, rfl⟩
      obtain ⟨i, hi⟩ := h1
      refine ⟨i, Subtype.ext ?_⟩
      have h2 := congrArg (fold hQ H) ((hP i).trans hi)
      rw [fold_Pt hQ _ (hσ i), fold_Pt hQ _ hτ] at h2
      exact h2
  refine ⟨Equiv.ofBijective F hF, fun i => ?_⟩
  rw [← xq_ord, ← hP i]
  exact order_vertex H hr (hz i) (h _ (hz i)) (hσ i)

end Sat18Cnt
end RationalBilliards
