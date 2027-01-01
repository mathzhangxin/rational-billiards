/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.SlitUnfoldingCells
import RationalBilliards.Sec14_Billiards.PatchedFlatMaps
import RationalBilliards.Sec14_Billiards.SlitUnfolding

/-!
# The surface of the unfolding of a domain with slits

For every rational polygonal domain `Q`, with slits and corners of any kind (Remark 1.5 (1), tex
344–348), the surface `X_Q` glued from the copies `g Q` is constructed as a marked translation
surface, the marked points being the images of the vertices:

* `Pt`: the points of the cut surface (`Sec14_Billiards/SlitUnfoldingCells.lean`); `fl g`: the map
  from the copy `g Q`;
  `patch_fl`: it is flat;
* `patch_side`: the flat disc around an inner point of a side, one half disc in the copy `g Q` and
  the other one in the copy `g r Q`.
-/

open Set Filter Topology Metric Dynamics Function
open scoped Manifold

namespace RationalBilliards
namespace Sat18Cnt

open PolySystem Sat18 GeoSys Table

variable {Q : Table} {hQ : Q.IsPolygonalDomain} (H : GeoSys (cutSys hQ))

/-! ### The points of the cut surface -/

lemma mem_closure_piece {g : Q.reflGroup} {σ : CellIx Q} {z : ℂ} :
    (g : ℂ ≃ₗᵢ[ℝ] ℂ) z ∈ closure ((cutSys hQ).piece (g, σ)) ↔ z ∈ closure (cel σ) := by
  have h := (g : ℂ ≃ₗᵢ[ℝ] ℂ).toHomeomorph.image_closure (cel σ)
  simp only [LinearIsometryEquiv.coe_toHomeomorph] at h
  change (g : ℂ ≃ₗᵢ[ℝ] ℂ) z ∈ closure ((g : ℂ ≃ₗᵢ[ℝ] ℂ) '' cel σ) ↔ _
  rw [← h]; exact (g : ℂ ≃ₗᵢ[ℝ] ℂ).injective.mem_set_image

open Classical in
/-- (D) the point of the surface at the position `z` of the closed cell `σ` of the copy `g` -/
noncomputable def Pt (g : Q.reflGroup) (σ : CellIx Q) (z : ℂ) : H.Space :=
  if h : z ∈ closure (cel σ) then
    H.pt (g, σ) ((g : ℂ ≃ₗᵢ[ℝ] ℂ) z) (mem_closure_piece.2 h) else Classical.arbitrary _

lemma Pt_eq {g : Q.reflGroup} {σ : CellIx Q} {z : ℂ} (h : z ∈ closure (cel σ)) :
    Pt H g σ z = H.pt (g, σ) ((g : ℂ ≃ₗᵢ[ℝ] ℂ) z) (mem_closure_piece.2 h) := by
  simp only [Pt, h, ↓reduceDIte]

lemma pt_congr {i j : Q.reflGroup × CellIx Q} {z w : ℂ} (hij : i = j) (hzw : z = w)
    (hz : z ∈ closure ((cutSys hQ).piece i)) :
    ∃ hw : w ∈ closure ((cutSys hQ).piece j), H.pt i z hz = H.pt j w hw := by
  subst hij hzw; exact ⟨hz, rfl⟩

/-- every point -/
lemma exists_Pt (x : H.Space) : ∃ g σ z, z ∈ closure (cel σ) ∧ Pt H g σ z = x := by
  obtain ⟨⟨⟨g, σ⟩, z, hz⟩, rfl⟩ := mk_surjective x
  obtain ⟨z, rfl⟩ := (g : ℂ ≃ₗᵢ[ℝ] ℂ).surjective z
  have h := mem_closure_piece.1 hz
  exact ⟨g, σ, z, h, Pt_eq H h⟩

/-- across an edge in the domain -/
lemma Pt_across {g : Q.reflGroup} {σ : CellIx Q} {e : ℂ × ℂ} (he : EdgeOf σ e)
    (hin : openSegment ℝ e.1 e.2 ⊆ Q.carrier) {z : ℂ} (hz : z ∈ segment ℝ e.1 e.2) :
    Pt H g σ z = Pt H g (across σ e) z := by
  have h1 := he.mem_closure hz
  have h2 := (across_edge hQ he hin).mem_closure (by rw [segment_symm]; exact hz)
  have h2' : z ∈ closure (cel (across σ e)) := h2
  have h3 : orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) e ∈ (cutSys hQ).sides (g, σ) :=
    (mem_cutSides hQ).2 ⟨e, he, rfl⟩
  have h4 : (g : ℂ ≃ₗᵢ[ℝ] ℂ) z ∈ segment ℝ (orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) e).1
      (orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) e).2 := by
    rw [segment_orientSide]; exact mem_image_of_mem _ hz
  have h5 := next_in hQ (g, σ) hin
  have h6 := shift_in hQ (g, σ) hin
  simp only at h5 h6
  have h7 : (g : ℂ ≃ₗᵢ[ℝ] ℂ) z + (cutSys hQ).shift (g, σ) (orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) e) ∈
      closure ((cutSys hQ).piece ((cutSys hQ).next (g, σ) (orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) e))) := by
    rw [h5, h6, add_zero]; exact mem_closure_piece.2 h2'
  rw [Pt_eq H h1, Pt_eq H h2', H.pt_glue h3 h4 _ h7]
  exact (pt_congr H h5 (by rw [h6, add_zero]) h7).choose_spec

/-- across an edge in a side -/
lemma Pt_mirror {g : Q.reflGroup} {σ : CellIx Q} {e : ℂ × ℂ} (he : EdgeOf σ e)
    (hin : ¬ openSegment ℝ e.1 e.2 ⊆ Q.carrier) (hr : linRefl (e.2 - e.1) ∈ Q.reflGroup) {z : ℂ}
    (hz : z ∈ segment ℝ e.1 e.2) : Pt H g σ z = Pt H (g * ⟨linRefl (e.2 - e.1), hr⟩) σ z := by
  have h1 := he.mem_closure hz
  have h3 : orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) e ∈ (cutSys hQ).sides (g, σ) :=
    (mem_cutSides hQ).2 ⟨e, he, rfl⟩
  have h4 : (g : ℂ ≃ₗᵢ[ℝ] ℂ) z ∈ segment ℝ (orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) e).1
      (orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) e).2 := by
    rw [segment_orientSide]; exact mem_image_of_mem _ hz
  have h5 := next_mir hQ (g, σ) hin hr
  have h6 := shift_mir hQ (g, σ) hin
  simp only at h5 h6
  have h8 : (g : ℂ ≃ₗᵢ[ℝ] ℂ) z + (g : ℂ ≃ₗᵢ[ℝ] ℂ) (linRefl (e.2 - e.1) e.1 - e.1) =
      ((g * ⟨linRefl (e.2 - e.1), hr⟩ : Q.reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) z := by
    obtain ⟨t, -, -, rfl⟩ := mem_seg_iff.1 hz
    simp only [Subgroup.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [← map_add]; congr 1
    rw [map_add, ← Complex.real_smul, LinearIsometryEquiv.map_smul, linRefl_self]; ring
  have h7 : (g : ℂ ≃ₗᵢ[ℝ] ℂ) z + (cutSys hQ).shift (g, σ) (orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) e) ∈
      closure ((cutSys hQ).piece ((cutSys hQ).next (g, σ) (orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) e))) := by
    rw [h5, h6, h8]; exact mem_closure_piece.2 h1
  rw [Pt_eq H h1, Pt_eq H h1, H.pt_glue h3 h4 _ h7]
  exact (pt_congr H h5 (by rw [h6, h8]) h7).choose_spec

/-- at a point of the domain all cells give the same point of the surface -/
lemma Pt_indep {g : Q.reflGroup} {σ τ : CellIx Q} {z : ℂ} (hz : z ∈ Q.carrier)
    (h : z ∈ closure (cel σ)) (h' : z ∈ closure (cel τ)) : Pt H g σ z = Pt H g τ z :=
  cells_at_point hQ (φ := fun σ => Pt H g σ z) hz
    (fun _ _ he hin hze => Pt_across H he hin hze) h h'

/-! ### The copies of the domain -/

open Classical in
/-- (D) the point of the surface at the position `z` of the copy `g` -/
noncomputable def flz (g : Q.reflGroup) (z : ℂ) : H.Space :=
  if h : ∃ σ : CellIx Q, z ∈ closure (cel σ) then Pt H g h.choose z else Classical.arbitrary _

/-- (D) the map from the copy `g Q` to the surface -/
noncomputable def fl (g : Q.reflGroup) (ζ : ℂ) : H.Space := flz H g ((g : ℂ ≃ₗᵢ[ℝ] ℂ).symm ζ)

lemma fl_eq {g : Q.reflGroup} {σ : CellIx Q} {z : ℂ} (hz : z ∈ Q.carrier)
    (h : z ∈ closure (cel σ)) : fl H g ((g : ℂ ≃ₗᵢ[ℝ] ℂ) z) = Pt H g σ z := by
  have h1 : ∃ σ : CellIx Q, z ∈ closure (cel σ) := ⟨σ, h⟩
  rw [fl, LinearIsometryEquiv.symm_apply_apply]
  simp only [flz, h1, ↓reduceDIte]
  exact Pt_indep H hz h1.choose_spec h

/-- (D) the copy `g Q` is flat -/
noncomputable def patch_fl (g : Q.reflGroup) :
    Patch H ((g : ℂ ≃ₗᵢ[ℝ] ℂ) '' Q.carrier) (fl H g) where
  isOpen := (g : ℂ ≃ₗᵢ[ℝ] ℂ).toHomeomorph.isOpen_image.2 hQ.isOpen
  J := CellIx Q
  A σ := closure ((cutSys hQ).piece (g, σ))
  closed _ := isClosed_closure
  i σ := (g, σ)
  q _ := 0
  cover := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_cell_mem hQ hz
    exact ⟨σ, mem_closure_piece.2 hσ⟩
  eq := by
    rintro σ _ ⟨z, hz, rfl⟩ h
    have h1 := mem_closure_piece.1 h
    rw [fl_eq H hz h1, Pt_eq H h1]
    exact pt_congr H rfl (zero_add _).symm _

/-! ### The sides -/

lemma linRefl_im {D : ℂ} (hD : D ≠ 0) (w : ℂ) : (linRefl D w / D).im = -(w / D).im ∧
    ((w / D).im = 0 → linRefl D w = w) := by
  have h1 : w = (w / D).re • D + (w / D).im • (Complex.I * D) := by
    conv_lhs => rw [← div_mul_cancel₀ w hD, ← Complex.re_add_im (w / D)]
    rw [Complex.real_smul, Complex.real_smul]; ring
  have h2 : linRefl D w = (w / D).re • D - (w / D).im • (Complex.I * D) := by
    conv_lhs => rw [h1]
    rw [map_add, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul, linRefl_self,
      linRefl_I_mul, smul_neg, sub_eq_add_neg]
  constructor
  · rw [h2, Complex.real_smul, Complex.real_smul, sub_div, mul_div_assoc, div_self hD, mul_one,
      mul_div_assoc, mul_div_assoc, div_self hD, mul_one]
    simp
  · intro h; rw [h2]; conv_rhs => rw [h1]
    rw [h]; simp

variable (Q) in
/-- (D) the vertices of the domain -/
def ends : Set ℂ := {z | ∃ m ∈ Q.sides, z = m.1 ∨ z = m.2}

include hQ in
lemma ends_notMem {z : ℂ} (hz : z ∈ ends Q) : z ∉ Q.carrier := by
  obtain ⟨m, hm, h⟩ := hz
  have h1 : z ∈ frontier Q.carrier := by
    rw [hQ.frontier_eq]
    refine mem_iUnion₂.2 ⟨m, hm, ?_⟩
    rcases h with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  rw [hQ.isOpen.frontier_eq] at h1; exact h1.2

include hQ in
lemma ends_notMem_side {z : ℂ} (hz : z ∈ ends Q) {m : ℂ × ℂ} (hm : m ∈ Q.sides) :
    z ∉ openSegment ℝ m.1 m.2 := by
  obtain ⟨m', hm', h⟩ := hz
  intro h1
  by_cases hmm : m = m'
  · subst hmm
    have h2 := hQ.side_ne m hm
    have h3 : m.2 - m.1 ≠ 0 := sub_ne_zero.2 h2.symm
    obtain ⟨t, h0, h1', ht⟩ := mem_oseg_iff.1 h1
    rcases h with rfl | rfl
    · have h4 : (t : ℂ) * (m.2 - m.1) = 0 := by linear_combination -ht
      exact h0.ne' (by exact_mod_cast (mul_eq_zero.1 h4).resolve_right h3)
    · have h4 : ((1 - t : ℝ) : ℂ) * (m.2 - m.1) = 0 := by push_cast; linear_combination ht
      have h5 : 1 - t = 0 := by exact_mod_cast (mul_eq_zero.1 h4).resolve_right h3
      linarith
  · refine disjoint_left.1 (hQ.sides_disjoint m hm m' hm' hmm) h1 ?_
    rcases h with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

/-- (D) the data at an inner point `p` of the side `m`: the bank with `β < 0` is in the domain -/
structure Bank (Q : Table) (m : ℂ × ℂ) (p : ℂ) (s ε : ℝ) : Prop where
  side : m ∈ Q.sides
  mem : p ∈ openSegment ℝ m.1 m.2
  sne : s ≠ 0
  pos : 0 < ε
  line : ∀ w : ℂ, ‖w‖ < ε → (w / (m.2 - m.1)).im = 0 → p + w ∈ openSegment ℝ m.1 m.2
  half : ∀ w : ℂ, ‖w‖ < ε → (w / (m.2 - m.1)).im * s < 0 → p + w ∈ Q.carrier

/-- (D) the cells on the bank -/
def BankCell (m : ℂ × ℂ) (s : ℝ) (σ : CellIx Q) : Prop :=
  ∀ q ∈ cel σ, ht m.1 (m.2 - m.1) q * s < 0

namespace Bank

variable {m : ℂ × ℂ} {p : ℂ} {s ε : ℝ} (B : Bank Q m p s ε)
include hQ B

lemma dir : m.2 - m.1 ≠ 0 := sub_ne_zero.2 (hQ.side_ne m B.side).symm

omit hQ in
lemma ht_p : ht m.1 (m.2 - m.1) p = 0 := by
  obtain ⟨t, -, -, rfl⟩ := mem_oseg_iff.1 B.mem
  by_cases h : m.2 - m.1 = 0
  · simp [ht, h]
  · exact ht_on _ h _

omit hQ in
lemma ht_add (w : ℂ) : ht m.1 (m.2 - m.1) (p + w) = (w / (m.2 - m.1)).im := by
  rw [Sat18Cnt.ht_add, B.ht_p, zero_add]

omit hQ in
/-- a cell that has a point on the bank in its closure is on the bank -/
lemma cell_of {σ : CellIx Q} {q : ℂ} (hq : q ∈ closure (cel σ))
    (h : ht m.1 (m.2 - m.1) q * s < 0) : BankCell m s σ := by
  intro q' hq'
  have h1 := mem_closure_cel.1 hq (lnOf B.side 0)
  have h2 := mem_cellQ.1 hq' (lnOf B.side 0)
  rw [hh_zero] at h1 h2
  have hs2 : 0 < s ^ 2 := by have := B.sne; positivity
  have h3 : ht m.1 (m.2 - m.1) q ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl _ h
  set a := sg (σ.1 (lnOf B.side 0))
  set x := ht m.1 (m.2 - m.1) q
  set y := ht m.1 (m.2 - m.1) q'
  by_contra h4
  rw [not_lt] at h4
  have h5 : 0 < a * x := lt_of_le_of_ne h1 (Ne.symm (mul_ne_zero (sg_ne _) h3))
  have h6 : 0 < (a * x) * (a * y) := mul_pos h5 h2
  have h7 : (x * s) * (y * s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le h4
  have h8 : (a * x) * (a * y) * s ^ 2 = a ^ 2 * ((x * s) * (y * s)) := by ring
  have h9 := mul_pos h6 hs2
  rw [h8] at h9
  nlinarith [sq_nonneg a]

/-- the closed half disc is covered by the cells on the bank -/
lemma exists_bankCell {w : ℂ} (hw : ‖w‖ < ε) (h : (w / (m.2 - m.1)).im * s ≤ 0) :
    ∃ σ : CellIx Q, BankCell m s σ ∧ p + w ∈ closure (cel σ) := by
  have hD := B.dir (hQ := hQ)
  -- points of the open half disc near `w`
  set v : ℂ := ((-s : ℝ) : ℂ) * (Complex.I * (m.2 - m.1)) with hv
  have hvim : (v / (m.2 - m.1)).im = -s := by
    rw [hv, im_real_smul_div, mul_div_cancel_right₀ _ hD, Complex.I_im, mul_one]
  have hc : ContinuousAt (fun t : ℝ => w + t * v) 0 := by fun_prop
  have hc' : Tendsto (fun t : ℝ => w + t * v) (𝓝[>] 0) (𝓝 w) := by
    have h4 := hc.tendsto
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, p + (w + t * v) ∈
      ⋃ σ ∈ {σ : CellIx Q | BankCell m s σ}, closure (cel σ) := by
    filter_upwards [hc'.eventually ((isOpen_lt continuous_norm continuous_const).mem_nhds hw),
      self_mem_nhdsWithin] with t a1 a2
    have a3 : ((w + t * v) / (m.2 - m.1)).im * s < 0 := by
      rw [add_div, Complex.add_im, im_real_smul_div, hvim]
      have := mul_pos (show 0 < t from a2) (sq_pos_of_ne_zero B.sne)
      nlinarith
    obtain ⟨σ, hσ⟩ := exists_cell_mem hQ (B.half _ a1 a3)
    exact mem_iUnion₂.2 ⟨σ, B.cell_of hσ (by rw [B.ht_add]; exact a3), hσ⟩
  have h2 : IsClosed (⋃ σ ∈ {σ : CellIx Q | BankCell m s σ}, closure (cel σ)) :=
    (toFinite _).isClosed_biUnion fun _ _ => isClosed_closure
  have h3 := h2.mem_of_tendsto (hc'.const_add p) h1
  obtain ⟨σ, hσ, h4⟩ := mem_iUnion₂.1 h3
  exact ⟨σ, hσ, h4⟩

/-- all cells on the bank give the same point of the surface -/
lemma indep {g : Q.reflGroup} {σ τ : CellIx Q} (hσ : BankCell m s σ) (hτ : BankCell m s τ) {w : ℂ}
    (hw : ‖w‖ < ε) (hβ : (w / (m.2 - m.1)).im * s ≤ 0) (h : p + w ∈ closure (cel σ))
    (h' : p + w ∈ closure (cel τ)) : Pt H g σ (p + w) = Pt H g τ (p + w) := by
  rcases hβ.lt_or_eq with hβ | hβ
  · exact Pt_indep H (B.half w hw hβ) h h'
  have hβ0 : (w / (m.2 - m.1)).im = 0 := (mul_eq_zero.1 hβ).resolve_right B.sne
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 (lines_near (Q := Q) (p + w))
  set δ' := min δ (ε - ‖w‖) with hδ'
  have hδ0 : 0 < δ' := lt_min hδ (by linarith)
  set V : Set ℂ := ball (p + w) δ' ∩ {q | ht m.1 (m.2 - m.1) q * s < 0} with hV
  have hVc : Convex ℝ V := by
    refine (convex_ball _ _).inter ?_
    rw [convex_iff_segment_subset]
    intro x hx y hy q hq
    obtain ⟨t, h0, h1, rfl⟩ := mem_seg_iff.1 hq
    simp only [mem_ofPred_eq] at hx hy ⊢
    rw [ht_conv, add_mul, mul_assoc, mul_assoc]
    rcases h0.eq_or_lt with rfl | h0
    · simpa using hx
    · have := mul_neg_of_pos_of_neg h0 hy
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1) hx.le
      linarith
  have hsplit : ∀ q ∈ V, ∃ w', q = p + w' ∧ ‖w'‖ < ε ∧ (w' / (m.2 - m.1)).im * s < 0 := by
    rintro q ⟨a1, a2⟩
    refine ⟨q - p, by ring, ?_, ?_⟩
    · rw [mem_ball_iff_norm] at a1
      have a3 := a1.trans_le (min_le_right _ _)
      calc ‖q - p‖ = ‖(q - (p + w)) + w‖ := by congr 1; ring
        _ ≤ ‖q - (p + w)‖ + ‖w‖ := norm_add_le _ _
        _ < ε := by linarith
    · have := B.ht_add (q - p)
      rw [add_sub_cancel] at this
      rw [← this]; exact a2
  obtain ⟨q, hq, hqV⟩ := cell_near h hδ0
  obtain ⟨q', hq', hqV'⟩ := cell_near h' hδ0
  refine cells_at hQ (φ := fun σ => Pt H g σ (p + w)) hVc.isPreconnected (fun q hq => ?_) ?_
    (fun q hq => h1 q (ball_subset_ball (min_le_left _ _) hq.1))
    (fun _ _ he hin hze => Pt_across H he hin hze) ⟨hqV.1, hσ q hq⟩ ⟨hqV'.1, hτ q' hq'⟩
    (subset_closure hq) (subset_closure hq')
  · obtain ⟨w', rfl, a1, a2⟩ := hsplit q hq
    exact B.half w' a1 a2
  · rintro ⟨-, h2⟩
    simp only [mem_ofPred_eq, B.ht_add, hβ0, zero_mul] at h2
    exact lt_irrefl _ h2

/-- on the side the points of the two copies are glued -/
lemma glue {g : Q.reflGroup} {σ : CellIx Q} (hσ : BankCell m s σ) {w : ℂ} (hw : ‖w‖ < ε)
    (hβ : (w / (m.2 - m.1)).im = 0) (h : p + w ∈ closure (cel σ)) :
    Pt H g σ (p + w) = Pt H (g * ⟨linRefl (m.2 - m.1), Q.linRefl_mem B.side⟩) σ (p + w) := by
  have hD := B.dir (hQ := hQ)
  -- a second point of the side near the first one
  have hnear : ∀ᶠ y in 𝓝 (p + w), ∀ τ : CellIx Q, y ∈ closure (cel τ) → p + w ∈ closure (cel τ) :=
    eventually_all.2 fun τ => by
      by_cases h1 : p + w ∈ closure (cel τ)
      · exact Eventually.of_forall fun _ _ => h1
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h1] with y hy h2 using absurd h2 hy
  have hc' : Tendsto (fun t : ℝ => w + t * (m.2 - m.1)) (𝓝[>] 0) (𝓝 w) := by
    have hc : ContinuousAt (fun t : ℝ => w + t * (m.2 - m.1)) 0 := by fun_prop
    have h4 := hc.tendsto
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨a1, a2⟩, a3⟩ := (((hc'.const_add p).eventually hnear).and
    (hc'.eventually ((isOpen_lt continuous_norm continuous_const).mem_nhds hw))).and
      self_mem_nhdsWithin |>.exists
  have ht0 : 0 < t := a3
  set w' := w + t * (m.2 - m.1) with hw'
  have hβ' : (w' / (m.2 - m.1)).im = 0 := by
    rw [hw', add_div, Complex.add_im, im_real_smul_div, hβ, div_self hD]; simp
  obtain ⟨τ, hτ, hτw⟩ := B.exists_bankCell (hQ := hQ) a2 (by rw [hβ', zero_mul])
  have hτw' := a1 τ hτw
  have hne : p + w ≠ p + w' := fun h1 => by
    have h2 : (t : ℂ) * (m.2 - m.1) = 0 := by
      have := add_left_cancel h1; rw [hw'] at this; linear_combination -this
    exact ht0.ne' (by exact_mod_cast (mul_eq_zero.1 h2).resolve_right hD)
  have hl : ∀ x : ℂ, (x / (m.2 - m.1)).im = 0 → hh (lnOf B.side 0) (p + x) = 0 := fun x hx => by
    rw [hh_zero, B.ht_add, hx]
  obtain ⟨e, he, ⟨r, hr, hre⟩, -, hze, hze'⟩ := exists_edge (ds_ne hQ τ.1) (cel_bounded hQ τ)
    (k := lnOf B.side 0) hτw' hτw (by rw [ht_ds, hl w hβ, mul_zero])
    (by rw [ht_ds, hl w' hβ', mul_zero]) hne
  have hpar : linRefl (e.2 - e.1) = linRefl (m.2 - m.1) := by
    have h1 : ds τ.1 (lnOf B.side 0) = (sg (τ.1 (lnOf B.side 0)) : ℂ) * (m.2 - m.1) := by
      simp [ds, di, lnOf]
    rw [hre, linRefl_mul_left hr.ne', h1, linRefl_mul_left (sg_ne _)]
  have hin : ¬ openSegment ℝ e.1 e.2 ⊆ Q.carrier := fun hin => by
    -- the middle of the two points is an inner point of the edge and is on the side
    obtain ⟨x, hx0, hx1, hx⟩ := mem_seg_iff.1 hze
    obtain ⟨y, hy0, hy1, hy⟩ := mem_seg_iff.1 hze'
    have hxy : x ≠ y := fun h1 => hne (by rw [hx, hy, h1])
    have h1 : p + (w + ((t / 2 : ℝ) : ℂ) * (m.2 - m.1)) ∈ openSegment ℝ e.1 e.2 := by
      refine mem_oseg_iff.2 ⟨(x + y) / 2, ?_, ?_, ?_⟩
      · rcases lt_or_gt_of_ne hxy with h2 | h2 <;> linarith
      · rcases lt_or_gt_of_ne hxy with h2 | h2 <;> linarith
      · rw [hw'] at hy; push_cast; linear_combination hx / 2 + hy / 2
    have h2 : ‖w + ((t / 2 : ℝ) : ℂ) * (m.2 - m.1)‖ < ε := by
      calc ‖w + ((t / 2 : ℝ) : ℂ) * (m.2 - m.1)‖ =
          ‖((1 / 2 : ℝ) : ℂ) * w + ((1 / 2 : ℝ) : ℂ) * w'‖ := by
            congr 1; rw [hw']; push_cast; ring
        _ ≤ ‖((1 / 2 : ℝ) : ℂ) * w‖ + ‖((1 / 2 : ℝ) : ℂ) * w'‖ := norm_add_le _ _
        _ = 1 / 2 * ‖w‖ + 1 / 2 * ‖w'‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        _ < ε := by linarith [show ‖w'‖ < ε from a2]
    have h3 := B.line _ h2 (by
      rw [add_div, Complex.add_im, im_real_smul_div, hβ, div_self hD]; simp)
    have h4 : p + (w + ((t / 2 : ℝ) : ℂ) * (m.2 - m.1)) ∈ frontier Q.carrier := by
      rw [hQ.frontier_eq]
      exact mem_iUnion₂.2 ⟨m, B.side, openSegment_subset_segment ℝ _ _ h3⟩
    rw [hQ.isOpen.frontier_eq] at h4
    exact h4.2 (hin h1)
  have hr' := refl_mem hQ he hin
  have h5 := Pt_mirror H (g := g) he hin hr' hze
  have h6 : (⟨linRefl (e.2 - e.1), hr'⟩ : Q.reflGroup) =
      ⟨linRefl (m.2 - m.1), Q.linRefl_mem B.side⟩ := Subtype.ext hpar
  rw [h6] at h5
  have hβle : (w / (m.2 - m.1)).im * s ≤ 0 := by rw [hβ, zero_mul]
  rw [B.indep H hσ hτ hw hβle h hτw', h5, B.indep H hτ hσ hw hβle hτw' h]

/-- the reflected point is on the bank -/
lemma refl_bank {w : ℂ} (hw : ‖w‖ < ε) (h : 0 ≤ (w / (m.2 - m.1)).im * s) :
    ‖linRefl (m.2 - m.1) w‖ < ε ∧ (linRefl (m.2 - m.1) w / (m.2 - m.1)).im * s ≤ 0 := by
  rw [LinearIsometryEquiv.norm_map, (linRefl_im (B.dir (hQ := hQ)) w).1]
  exact ⟨hw, by linarith⟩

end Bank

open Classical in
/-- (D) the point of the surface for a point of the closed bank -/
noncomputable def bk (g : Q.reflGroup) (m : ℂ × ℂ) (s : ℝ) (z : ℂ) : H.Space :=
  if h : ∃ σ : CellIx Q, BankCell m s σ ∧ z ∈ closure (cel σ) then Pt H g h.choose z else
    Classical.arbitrary _

lemma bk_eq {g : Q.reflGroup} {m : ℂ × ℂ} {p : ℂ} {s ε : ℝ} (B : Bank Q m p s ε) {σ : CellIx Q}
    (hσ : BankCell m s σ) {w : ℂ} (hw : ‖w‖ < ε) (hβ : (w / (m.2 - m.1)).im * s ≤ 0)
    (h : p + w ∈ closure (cel σ)) : bk H g m s (p + w) = Pt H g σ (p + w) := by
  have h1 : ∃ σ : CellIx Q, BankCell m s σ ∧ p + w ∈ closure (cel σ) := ⟨σ, hσ, h⟩
  simp only [bk, h1, ↓reduceDIte]
  exact B.indep H h1.choose_spec.1 hσ hw hβ h1.choose_spec.2 h

/-- (D) the copy on the other side -/
noncomputable def gr (g : Q.reflGroup) {m : ℂ × ℂ} (hm : m ∈ Q.sides) : Q.reflGroup :=
  g * ⟨linRefl (m.2 - m.1), Q.linRefl_mem hm⟩

open Classical in
/-- (D) the disc about an inner point of a side, in coordinates of the domain -/
noncomputable def dsc (g : Q.reflGroup) {m : ℂ × ℂ} (hm : m ∈ Q.sides) (s : ℝ) (p w : ℂ) :
    H.Space :=
  if (w / (m.2 - m.1)).im * s ≤ 0 then bk H g m s (p + w) else
    bk H (gr g hm) m s (p + linRefl (m.2 - m.1) w)

lemma dsc_left {g : Q.reflGroup} {m : ℂ × ℂ} {p : ℂ} {s ε : ℝ} (B : Bank Q m p s ε) {σ : CellIx Q}
    (hσ : BankCell m s σ) {w : ℂ} (hw : ‖w‖ < ε) (hβ : (w / (m.2 - m.1)).im * s ≤ 0)
    (h : p + w ∈ closure (cel σ)) : dsc H g B.side s p w = Pt H g σ (p + w) := by
  simp only [dsc, hβ, ite_true]; exact bk_eq H B hσ hw hβ h

lemma dsc_right {g : Q.reflGroup} {m : ℂ × ℂ} {p : ℂ} {s ε : ℝ} (B : Bank Q m p s ε) {σ : CellIx Q}
    (hσ : BankCell m s σ) {w : ℂ} (hw : ‖w‖ < ε) (hβ : 0 ≤ (w / (m.2 - m.1)).im * s)
    (h : p + linRefl (m.2 - m.1) w ∈ closure (cel σ)) :
    dsc H g B.side s p w = Pt H (gr g B.side) σ (p + linRefl (m.2 - m.1) w) := by
  obtain ⟨h1, h2⟩ := B.refl_bank (hQ := hQ) hw hβ
  rcases hβ.eq_or_lt with h0 | h0
  · have h3 : (w / (m.2 - m.1)).im = 0 := (mul_eq_zero.1 h0.symm).resolve_right B.sne
    have h4 := (linRefl_im (B.dir (hQ := hQ)) w).2 h3
    rw [h4] at h ⊢
    rw [dsc_left H B hσ hw h0.symm.le h]
    exact B.glue H hσ hw h3 h
  · simp only [dsc, not_le.2 h0, ite_false]
    exact bk_eq H B hσ h1 h2 h

/-- the position in the reflected copy -/
lemma gr_pos {g : Q.reflGroup} {m : ℂ × ℂ} {p : ℂ} {s ε : ℝ} (B : Bank Q m p s ε) (w : ℂ) :
    (gr g B.side : ℂ ≃ₗᵢ[ℝ] ℂ) (p + linRefl (m.2 - m.1) w) = (g : ℂ ≃ₗᵢ[ℝ] ℂ) p +
      (g : ℂ ≃ₗᵢ[ℝ] ℂ) (linRefl (m.2 - m.1) m.1 - m.1) + (g : ℂ ≃ₗᵢ[ℝ] ℂ) w := by
  obtain ⟨t, -, -, rfl⟩ := mem_oseg_iff.1 B.mem
  have h2 : linRefl (m.2 - m.1) (linRefl (m.2 - m.1) w) = w := by
    unfold linRefl; exact Submodule.reflection_reflection _ _
  simp only [gr, Subgroup.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
  rw [← map_add, ← map_add]; congr 1
  rw [map_add, map_add, ← Complex.real_smul, LinearIsometryEquiv.map_smul, linRefl_self, h2]; ring

lemma continuous_beta (g : Q.reflGroup) (D : ℂ) (s : ℝ) :
    Continuous fun w : ℂ => ((g : ℂ ≃ₗᵢ[ℝ] ℂ).symm w / D).im * s := by
  have := (g : ℂ ≃ₗᵢ[ℝ] ℂ).symm.continuous
  fun_prop

/-- (D) **the disc about an inner point of a side is flat** -/
noncomputable def patch_side (g : Q.reflGroup) {m : ℂ × ℂ} {p : ℂ} {s ε : ℝ}
    (B : Bank Q m p s ε) :
    Patch H (ball 0 ε) (fun w => dsc H g B.side s p ((g : ℂ ≃ₗᵢ[ℝ] ℂ).symm w)) where
  isOpen := isOpen_ball
  J := {σ : CellIx Q // BankCell m s σ} ⊕ {σ : CellIx Q // BankCell m s σ}
  A := Sum.elim (fun σ => {w | ((g : ℂ ≃ₗᵢ[ℝ] ℂ).symm w / (m.2 - m.1)).im * s ≤ 0} ∩
      {w | p + (g : ℂ ≃ₗᵢ[ℝ] ℂ).symm w ∈ closure (cel σ.1)})
    (fun σ => {w | 0 ≤ ((g : ℂ ≃ₗᵢ[ℝ] ℂ).symm w / (m.2 - m.1)).im * s} ∩
      {w | p + linRefl (m.2 - m.1) ((g : ℂ ≃ₗᵢ[ℝ] ℂ).symm w) ∈ closure (cel σ.1)})
  closed := by
    have h1 := (g : ℂ ≃ₗᵢ[ℝ] ℂ).symm.continuous
    have h2 := (linRefl (m.2 - m.1)).continuous
    rintro (σ | σ)
    · exact (isClosed_le (continuous_beta g _ s) continuous_const).inter
        (isClosed_closure.preimage (by fun_prop))
    · exact (isClosed_le continuous_const (continuous_beta g _ s)).inter
        (isClosed_closure.preimage (by fun_prop))
  i := Sum.elim (fun σ => (g, σ.1)) fun σ => (gr g B.side, σ.1)
  q := Sum.elim (fun _ => (g : ℂ ≃ₗᵢ[ℝ] ℂ) p) fun _ => (g : ℂ ≃ₗᵢ[ℝ] ℂ) p +
      (g : ℂ ≃ₗᵢ[ℝ] ℂ) (linRefl (m.2 - m.1) m.1 - m.1)
  cover w hw := by
    have hw' : ‖(g : ℂ ≃ₗᵢ[ℝ] ℂ).symm w‖ < ε := by
      rw [LinearIsometryEquiv.norm_map]; simpa using hw
    rcases le_total (((g : ℂ ≃ₗᵢ[ℝ] ℂ).symm w / (m.2 - m.1)).im * s) 0 with h | h
    · obtain ⟨σ, h1, h2⟩ := B.exists_bankCell (hQ := hQ) hw' h
      exact ⟨Sum.inl ⟨σ, h1⟩, h, h2⟩
    · obtain ⟨a1, a2⟩ := B.refl_bank (hQ := hQ) hw' h
      obtain ⟨σ, h1, h2⟩ := B.exists_bankCell (hQ := hQ) a1 a2
      exact ⟨Sum.inr ⟨σ, h1⟩, h, h2⟩
  eq := by
    intro j w hw hj
    have hw' : ‖(g : ℂ ≃ₗᵢ[ℝ] ℂ).symm w‖ < ε := by
      rw [LinearIsometryEquiv.norm_map]; simpa using hw
    have hgw : (g : ℂ ≃ₗᵢ[ℝ] ℂ) ((g : ℂ ≃ₗᵢ[ℝ] ℂ).symm w) = w :=
      LinearIsometryEquiv.apply_symm_apply _ _
    rcases j with σ | σ
    · obtain ⟨h1, h2⟩ := hj
      have h2 : p + (g : ℂ ≃ₗᵢ[ℝ] ℂ).symm w ∈ closure (cel σ.1) := h2
      rw [dsc_left H B σ.2 hw' h1 h2, Pt_eq H h2]
      exact pt_congr H rfl (by rw [map_add, hgw]; rfl) _
    · obtain ⟨h1, h2⟩ := hj
      have h2 : p + linRefl (m.2 - m.1) ((g : ℂ ≃ₗᵢ[ℝ] ℂ).symm w) ∈ closure (cel σ.1) := h2
      rw [dsc_right H B σ.2 hw' h1 h2, Pt_eq H h2]
      exact pt_congr H rfl (by rw [gr_pos B, hgw]; rfl) _

/-! ### The marked points -/

/-- (D) the images of the vertices -/
def verts : Set H.Space := {x | ∃ (g : Q.reflGroup) (σ : CellIx Q) (z : ℂ), z ∈ ends Q ∧
  z ∈ closure (cel σ) ∧ Pt H g σ z = x}

lemma finite_verts (hr : Q.IsRational) : (verts H).Finite := by
  have := hr.to_subtype
  have h1 : (ends Q).Finite := by
    refine ((Q.sides.finite_toSet.image Prod.fst).union
      (Q.sides.finite_toSet.image Prod.snd)).subset ?_
    rintro z ⟨m, hm, rfl | rfl⟩
    · exact Or.inl ⟨m, hm, rfl⟩
    · exact Or.inr ⟨m, hm, rfl⟩
  have h2 : (⋃ i : Q.reflGroup × CellIx Q, (fun z => Pt H i.1 i.2 z) '' ends Q).Finite :=
    finite_iUnion fun i => h1.image _
  refine h2.subset ?_
  rintro x ⟨g, σ, z, hz, -, rfl⟩
  exact mem_iUnion.2 ⟨(g, σ), z, hz, rfl⟩

lemma fl_notMem {g : Q.reflGroup} {ζ : ℂ} (hζ : ζ ∈ (g : ℂ ≃ₗᵢ[ℝ] ℂ) '' Q.carrier) :
    fl H g ζ ∉ verts H := by
  rintro ⟨g', σ', z', hz', h1, h2⟩
  rw [Pt_eq H h1] at h2
  obtain ⟨σ, -, h3, h4⟩ := (patch_fl H g).exists_rep hζ _ h2
  obtain ⟨z, hz, rfl⟩ := hζ
  have h5 : g = g' := congrArg Prod.fst h3
  subst h5
  have h6 : (g : ℂ ≃ₗᵢ[ℝ] ℂ) z = (g : ℂ ≃ₗᵢ[ℝ] ℂ) z' := (zero_add _).symm.trans h4
  rw [(g : ℂ ≃ₗᵢ[ℝ] ℂ).injective h6] at hz
  exact ends_notMem (hQ := hQ) hz' hz

include hQ in
lemma bank_notMem {m : ℂ × ℂ} {p : ℂ} {s ε : ℝ} (B : Bank Q m p s ε) {w : ℂ} (hw : ‖w‖ < ε)
    (hβ : (w / (m.2 - m.1)).im * s ≤ 0) : p + w ∉ ends Q := fun h => by
  rcases hβ.lt_or_eq with h1 | h1
  · exact ends_notMem (hQ := hQ) h (B.half w hw h1)
  · exact ends_notMem_side (hQ := hQ) h B.side
      (B.line w hw ((mul_eq_zero.1 h1).resolve_right B.sne))

lemma dsc_notMem {g : Q.reflGroup} {m : ℂ × ℂ} {p : ℂ} {s ε : ℝ} (B : Bank Q m p s ε) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) ε) : dsc H g B.side s p ((g : ℂ ≃ₗᵢ[ℝ] ℂ).symm w) ∉ verts H := by
  rintro ⟨g', σ', z', hz', h1, h2⟩
  rw [Pt_eq H h1] at h2
  have hw' : ‖(g : ℂ ≃ₗᵢ[ℝ] ℂ).symm w‖ < ε := by
    rw [LinearIsometryEquiv.norm_map]; simpa using hw
  have hgw : (g : ℂ ≃ₗᵢ[ℝ] ℂ) ((g : ℂ ≃ₗᵢ[ℝ] ℂ).symm w) = w :=
    LinearIsometryEquiv.apply_symm_apply _ _
  obtain ⟨σ | σ, hA, h3, h4⟩ := (patch_side H g B).exists_rep hw _ h2
  · have h5 : g = g' := congrArg Prod.fst h3
    subst h5
    have h6 : (g : ℂ ≃ₗᵢ[ℝ] ℂ) (p + (g : ℂ ≃ₗᵢ[ℝ] ℂ).symm w) = (g : ℂ ≃ₗᵢ[ℝ] ℂ) z' := by
      rw [map_add, hgw]; exact h4
    rw [← (g : ℂ ≃ₗᵢ[ℝ] ℂ).injective h6] at hz'
    exact bank_notMem (hQ := hQ) B hw' hA.1 hz'
  · have h5 : gr g B.side = g' := congrArg Prod.fst h3
    subst h5
    have h6 : (gr g B.side : ℂ ≃ₗᵢ[ℝ] ℂ) (p + linRefl (m.2 - m.1) ((g : ℂ ≃ₗᵢ[ℝ] ℂ).symm w)) =
        (gr g B.side : ℂ ≃ₗᵢ[ℝ] ℂ) z' := by
      rw [gr_pos B, hgw]; exact h4
    rw [← (gr g B.side : ℂ ≃ₗᵢ[ℝ] ℂ).injective h6] at hz'
    obtain ⟨a1, a2⟩ := B.refl_bank (hQ := hQ) hw' hA.1
    exact bank_notMem (hQ := hQ) B a1 a2 hz'

include hQ in
/-- the bank from which a direction comes -/
lemma exists_bank {m : ℂ × ℂ} (hm : m ∈ Q.sides) {p : ℂ} (hp : p ∈ openSegment ℝ m.1 m.2) {u : ℂ}
    (h : ∃ τ > 0, ∀ t : ℝ, 0 < t → t < τ → p - t * u ∈ Q.carrier) :
    ∃ ε, Bank Q m p (u / (m.2 - m.1)).im ε := by
  obtain ⟨ε, hε, h1⟩ := exists_half (S := Q.billiard) hQ.billiard_wellFormed (i := ()) hm hp
  obtain ⟨τ, hτ, h2⟩ := h
  have hc : ContinuousAt (fun t : ℝ => -(t * u : ℂ)) 0 := by fun_prop
  have hc' : Tendsto (fun t : ℝ => -(t * u : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h4 := hc.tendsto
    simp only [Complex.ofReal_zero, zero_mul, neg_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  obtain ⟨t, h3, ht0, ht1⟩ := ((hc'.eventually (ball_mem_nhds 0 hε)).and
    (Ioo_mem_nhdsGT hτ)).exists
  have h3 : ‖-(t * u : ℂ)‖ < ε := by simpa using h3
  have h4 : p + -(t * u) ∈ Q.carrier := by rw [← sub_eq_add_neg]; exact h2 t ht0 ht1
  have h5 : (-(t * u : ℂ) / (m.2 - m.1)).im = -(t * (u / (m.2 - m.1)).im) := by
    rw [neg_div, Complex.neg_im, im_real_smul_div]
  refine ⟨ε, hm, hp, fun h0 => ?_, hε, fun w hw => (h1 w hw).1, fun w hw hβ => ?_⟩
  · have h6 := (h1 _ h3).1 (by rw [h5, h0]; simp)
    have h7 : p + -(t * u) ∈ frontier Q.carrier := by
      rw [hQ.frontier_eq]; exact mem_iUnion₂.2 ⟨m, hm, openSegment_subset_segment ℝ _ _ h6⟩
    rw [hQ.isOpen.frontier_eq] at h7
    exact h7.2 h4
  · refine (h1 _ h3).2.2 w hw ?_ h4
    rw [h5]; nlinarith [mul_pos ht0 (neg_pos.2 hβ)]

include hQ in
/-- a point of a closed cell is in the domain, or a vertex, or an inner point of a side; then the
cell is on one bank -/
lemma point_cases {σ : CellIx Q} {z : ℂ} (hz : z ∈ closure (cel σ)) : z ∈ Q.carrier ∨ z ∈ ends Q ∨
    ∃ (m : ℂ × ℂ) (u : ℂ) (ε : ℝ), Bank Q m z (u / (m.2 - m.1)).im ε ∧
      BankCell m (u / (m.2 - m.1)).im σ := by
  by_cases h1 : z ∈ Q.carrier
  · exact Or.inl h1
  refine Or.inr ?_
  have h2 : z ∈ frontier Q.carrier := by
    rw [hQ.isOpen.frontier_eq]; exact ⟨closure_mono (cell_subset hQ σ) hz, h1⟩
  rw [hQ.frontier_eq] at h2
  obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.1 h2
  by_cases h3 : z ∈ ends Q
  · exact Or.inl h3
  refine Or.inr ?_
  have h4 : z ∈ openSegment ℝ m.1 m.2 := mem_openSegment_of_ne_left_right
    (fun h => h3 ⟨m, hm, Or.inl h.symm⟩) (fun h => h3 ⟨m, hm, Or.inr h.symm⟩) hzm
  obtain ⟨q, hq⟩ := cel_nonempty σ
  obtain ⟨ε, B⟩ := exists_bank (hQ := hQ) hm h4 (u := z - q) ⟨1, one_pos, fun t h0 h1 => by
    have h5 := mem_cell_conv ((mem_closure_cell (cel_nonempty σ)).1 hz) hq h0 h1.le
    have h6 := cell_subset hQ σ h5
    rwa [show z - t * (z - q) = z + t * (q - z) by ring]⟩
  refine ⟨m, z - q, ε, B, B.cell_of (subset_closure hq) ?_⟩
  have h7 := B.ht_add (q - z)
  rw [add_sub_cancel] at h7
  rw [h7, ← neg_sub z q, neg_div, Complex.neg_im]
  have := sq_pos_of_ne_zero B.sne
  nlinarith

/-- off the vertices the angle is `2 π` -/
lemma order_reg {x : H.Space} (hx : x ∉ verts H) : H.order x = 1 := by
  obtain ⟨g, σ, z, hz, rfl⟩ := exists_Pt H x
  rcases point_cases (hQ := hQ) hz with h | h | ⟨m, u, ε, B, hσ⟩
  · rw [← fl_eq H h hz]
    exact (patch_fl H g).order_eq_one (mem_image_of_mem _ h)
  · exact absurd ⟨g, σ, z, h, hz, rfl⟩ hx
  · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ε := mem_ball_self B.pos
    have h1 := (patch_side H g B).order_eq_one h0
    have h2 := dsc_left H (g := g) B hσ (w := 0) (by simpa using B.pos) (by simp)
      (by rwa [add_zero])
    simp only [map_zero] at h1
    rw [h2, add_zero] at h1; exact h1

/-! ### The surface is glued from the copies -/

section Final

variable {n : ℕ} {pts : Fin n → H.Space} {prof : Fin n → ℕ} (hinj : Injective pts)
  (hκ : ∀ i, H.order (pts i) = prof i + 1) (hreg : ∀ x, x ∉ range pts → H.order x = 1)
  (hrange : range pts = verts H)

include hrange in
/-- the discs around the inner points of the sides -/
lemma sideDisc (g : Q.reflGroup) {m : ℂ × ℂ} {p u : ℂ} {ε : ℝ}
    (B : Bank Q m p (u / (m.2 - m.1)).im ε) :
    SideDisc Q.unfolding (H.translationStructure hinj hκ hreg) 1 (fl H) g
      (orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) m) ((g : ℂ ≃ₗᵢ[ℝ] ℂ) p) ((g : ℂ ≃ₗᵢ[ℝ] ℂ) u) ε
      (fun w => dsc H g B.side (u / (m.2 - m.1)).im p ((g : ℂ ≃ₗᵢ[ℝ] ℂ).symm w)) where
  mem := Finset.mem_image_of_mem _ B.side
  mem_side := by rw [openSegment_orientSide]; exact mem_image_of_mem _ B.mem
  ne := by rw [im_orientSide]; exact B.sne
  pos := B.pos
  flat := (patch_side H g B).flatOn hinj hκ hreg fun w hw => by
    rw [hrange]; exact dsc_notMem H B hw
  left := by
    intro w hw hβ
    obtain ⟨w, rfl⟩ := (g : ℂ ≃ₗᵢ[ℝ] ℂ).surjective w
    rw [LinearIsometryEquiv.norm_map] at hw
    rw [im_orientSide, im_orientSide] at hβ
    have h1 := B.half w hw hβ
    obtain ⟨σ, h2, h3⟩ := B.exists_bankCell (hQ := hQ) hw hβ.le
    rw [← map_add, LinearIsometryEquiv.symm_apply_apply]
    refine ⟨mem_image_of_mem _ h1, by simp [unfolding], ?_⟩
    rw [dsc_left H B h2 hw hβ.le h3, fl_eq H h1 h3]
  right := by
    intro w hw hβ
    obtain ⟨w, rfl⟩ := (g : ℂ ≃ₗᵢ[ℝ] ℂ).surjective w
    rw [LinearIsometryEquiv.norm_map] at hw
    rw [im_orientSide, im_orientSide] at hβ
    obtain ⟨a1, a2⟩ := B.refl_bank (hQ := hQ) hw hβ.le
    have a3 : (linRefl (m.2 - m.1) w / (m.2 - m.1)).im * (u / (m.2 - m.1)).im < 0 := by
      rw [(linRefl_im (B.dir (hQ := hQ)) w).1]; linarith
    have h1 := B.half _ a1 a3
    obtain ⟨σ, h2, h3⟩ := B.exists_bankCell (hQ := hQ) a1 a2
    rw [unfolding_next_orientSide Q g B.side, unfolding_shift_orientSide, ← gr_pos B,
      LinearIsometryEquiv.symm_apply_apply]
    refine ⟨mem_image_of_mem _ h1, by simp [unfolding], ?_⟩
    rw [dsc_right H B h2 hw hβ.le h3]
    exact (fl_eq H (g := gr g B.side) h1 h3).symm

include hrange in
/-- (D) **the surface is glued from the copies `g Q`** -/
noncomputable def laid_cut : Laid Q.unfolding (H.translationStructure hinj hκ hreg) 1 where
  glued := unfolding_isGlued hQ
  pos := one_pos
  Φ := fl H
  flat g := by
    have h1 : Q.unfolding.piece g \ Q.unfolding.marked g = (g : ℂ ≃ₗᵢ[ℝ] ℂ) '' Q.carrier := by
      simp [unfolding]
    rw [h1]
    exact (patch_fl H g).flatOn hinj hκ hreg fun w hw => by rw [hrange]; exact fl_notMem H hw
  inj g g' ζ hζ ζ' hζ' h := by
    obtain ⟨z', hz', rfl⟩ := hζ'.1
    obtain ⟨σ', hσ'⟩ := exists_cell_mem hQ hz'
    rw [fl_eq H hz' hσ', Pt_eq H hσ'] at h
    obtain ⟨σ, -, h3, h4⟩ := (patch_fl H g).exists_rep hζ.1 _ h.symm
    exact ⟨congrArg Prod.fst h3, (zero_add _).symm.trans h4⟩
  side g e₂ he₂ p₂ hp₂ u₂ hu₂ := by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 he₂
    rw [openSegment_orientSide] at hp₂
    obtain ⟨p, hp, rfl⟩ := hp₂
    obtain ⟨u, rfl⟩ := (g : ℂ ≃ₗᵢ[ℝ] ℂ).surjective u₂
    obtain ⟨τ, hτ, h1⟩ := hu₂
    obtain ⟨ε, B⟩ := exists_bank (hQ := hQ) hm hp (u := u) ⟨τ, hτ, fun t h0 h2 => by
      have h3 := h1 t h0 h2
      rw [← LinearIsometryEquiv.map_smul, ← map_sub] at h3
      have h4 := (g : ℂ ≃ₗᵢ[ℝ] ℂ).injective.mem_set_image.1 h3
      rwa [Complex.real_smul] at h4⟩
    exact ⟨ε, _, sideDisc H hinj hκ hreg hrange g B⟩
  corner g q hq := by
    have hq' : ∃ z ∈ ends Q, (g : ℂ ≃ₗᵢ[ℝ] ℂ) z = q := by
      have key : ∀ m ∈ Q.sides, ((orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) m).1 = q ∨
          (orientSide (g : ℂ ≃ₗᵢ[ℝ] ℂ) m).2 = q) → ∃ z ∈ ends Q, (g : ℂ ≃ₗᵢ[ℝ] ℂ) z = q := by
        intro m hm h
        unfold orientSide at h
        split_ifs at h
        · rcases h with h | h
          · exact ⟨m.1, ⟨m, hm, Or.inl rfl⟩, h⟩
          · exact ⟨m.2, ⟨m, hm, Or.inr rfl⟩, h⟩
        · rcases h with h | h
          · exact ⟨m.2, ⟨m, hm, Or.inr rfl⟩, h⟩
          · exact ⟨m.1, ⟨m, hm, Or.inl rfl⟩, h⟩
      rcases hq with (hq | ⟨e, he, h⟩) | ⟨e, he, h⟩
      · simp [unfolding] at hq
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 he
        exact key m hm (Or.inl h)
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 he
        exact key m hm (Or.inr h)
    obtain ⟨z₀, hz₀, rfl⟩ := hq'
    rw [tendsto_def]
    intro N hN
    have h1 : ∀ σ : CellIx Q, ∀ᶠ ζ in 𝓝 ((g : ℂ ≃ₗᵢ[ℝ] ℂ) z₀),
        ∀ hζ : ζ ∈ closure ((cutSys hQ).piece (g, σ)), H.pt (g, σ) ζ hζ ∈ N := by
      intro σ
      by_cases hσ : z₀ ∈ closure (cel σ)
      · have h2 : H.pt (g, σ) ((g : ℂ ≃ₗᵢ[ℝ] ℂ) z₀) (mem_closure_piece.2 hσ) ∈ range pts := by
          rw [hrange, ← Pt_eq H hσ]; exact ⟨g, σ, z₀, hz₀, hσ, rfl⟩
        have h3 : Continuous fun z : closure ((cutSys hQ).piece (g, σ)) => H.pt (g, σ) z z.2 :=
          continuous_mk.comp (continuous_sigmaMk (σ := fun i => closure ((cutSys hQ).piece i)))
        have h4 := (h3.continuousAt (x := ⟨_, mem_closure_piece.2 hσ⟩)).eventually
          (show ∀ᶠ y in 𝓝 (H.pt (g, σ) ((g : ℂ ≃ₗᵢ[ℝ] ℂ) z₀) (mem_closure_piece.2 hσ)), y ∈ N from
            nhds_le_nhdsSet h2 hN)
        rw [nhds_subtype_eq_comap_nhdsWithin, eventually_comap, eventually_nhdsWithin_iff] at h4
        filter_upwards [h4] with ζ a1 a2 using a1 a2 ⟨ζ, a2⟩ rfl
      · have h2 : (g : ℂ ≃ₗᵢ[ℝ] ℂ) z₀ ∉ closure ((cutSys hQ).piece (g, σ)) := fun h =>
          hσ (mem_closure_piece.1 h)
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h2] with ζ a1 a2 using absurd a2 a1
    refine mem_nhdsWithin_iff_eventually.2 ?_
    filter_upwards [eventually_all.2 h1] with ζ a1 a2
    obtain ⟨z, hz, rfl⟩ := a2.1
    obtain ⟨σ, hσ⟩ := exists_cell_mem hQ hz
    rw [mem_preimage, fl_eq H hz hσ, Pt_eq H hσ]
    exact a1 σ _
  surj x hx := by
    obtain ⟨g, σ, z, hz, rfl⟩ := exists_Pt H x
    rw [hrange] at hx
    rcases point_cases (hQ := hQ) hz with h | h | ⟨m, u, ε, B, hσ⟩
    · exact Or.inl ⟨g, (g : ℂ ≃ₗᵢ[ℝ] ℂ) z, ⟨mem_image_of_mem _ h, by simp [unfolding]⟩,
        fl_eq H h hz⟩
    · exact absurd ⟨g, σ, z, h, hz, rfl⟩ hx
    · refine Or.inr ⟨g, _, _, _, ε, _, sideDisc H hinj hκ hreg hrange g B, ?_⟩
      have h2 := dsc_left H (g := g) B hσ (w := 0) (by simpa using B.pos) (by simp)
        (by rwa [add_zero])
      simp only [map_zero]
      rw [h2, add_zero]

end Final

end Sat18Cnt
end RationalBilliards
