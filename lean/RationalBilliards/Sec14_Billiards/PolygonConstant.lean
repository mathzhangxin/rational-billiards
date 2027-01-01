/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.SlitUnfoldingSurface
import RationalBilliards.Sec14_Billiards.UnfoldingScale

/-!
# Theorem 1.4 with its constant for every rational polygonal domain

`xqTS hQ hr`: **the marked translation surface `X_Q`** of a rational polygonal domain, slits and
corners of any kind allowed, before the normalization of the area (tex 316–322): glued from the
copies `g Q`, marked at the images of the vertices.

* `xq_laid`: it is glued from the copies in the sense of `Laid`; `xq_range`: the marked points;
  `xq_area`: its area is `|G_Q| area(Q)`;
* `Placed`: `X_Q`, with lengths divided by `√A`, is the surface of `α`.

The third case of the definition of `μ_X` (a torus with one marked point, tex 277–278) does not
occur for `X_Q`: a side has two ends, and their images are different (`two_le_xqN`).
-/

open Set Filter Topology MeasureTheory Function Dynamics
open scoped ENNReal MatrixGroups Real Manifold

namespace RationalBilliards
namespace Sat18Cnt

open Moduli Sec13 Sat13 Sat18 GeoSys PolySystem Table

variable {Q : Table} (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational)

/-- (D) the space of `X_Q` -/
abbrev XQ : Type := (geoSys_cut hQ hr).Space

/-- (D) the number of the marked points -/
noncomputable def xqN : ℕ := Nat.card (verts (geoSys_cut hQ hr))

/-- (D) the marked points -/
noncomputable def xqP : Fin (xqN hQ hr) → XQ hQ hr :=
  have := (finite_verts (geoSys_cut hQ hr) hr).to_subtype
  fun i => ((Finite.equivFin (verts (geoSys_cut hQ hr))).symm i : XQ hQ hr)

/-- (D) their orders -/
noncomputable def xqK (i : Fin (xqN hQ hr)) : ℕ := (geoSys_cut hQ hr).order (xqP hQ hr i) - 1

lemma xq_inj : Injective (xqP hQ hr) :=
  have := (finite_verts (geoSys_cut hQ hr) hr).to_subtype
  Subtype.val_injective.comp (Finite.equivFin (verts (geoSys_cut hQ hr))).symm.injective

/-- the marked points are the images of the vertices -/
lemma xq_range : range (xqP hQ hr) = verts (geoSys_cut hQ hr) := by
  have := (finite_verts (geoSys_cut hQ hr) hr).to_subtype
  ext x
  constructor
  · rintro ⟨i, rfl⟩; exact Subtype.coe_prop _
  · intro hx
    refine ⟨Finite.equivFin (verts (geoSys_cut hQ hr)) ⟨x, hx⟩, ?_⟩
    simp only [xqP, Equiv.symm_apply_apply]

lemma xq_ord (i : Fin (xqN hQ hr)) :
    (geoSys_cut hQ hr).order (xqP hQ hr i) = xqK hQ hr i + 1 :=
  (Nat.sub_add_cancel (Nat.pos_of_ne_zero ((geoSys_cut hQ hr).isConeChart _).ne)).symm

lemma xq_reg (x : XQ hQ hr) (hx : x ∉ range (xqP hQ hr)) : (geoSys_cut hQ hr).order x = 1 := by
  rw [xq_range] at hx; exact order_reg _ hx

/-- (D) **the marked translation surface `X_Q`**, before the normalization of the area -/
noncomputable def xqTS : TranslationStructure (XQ hQ hr) (xqP hQ hr) (xqK hQ hr) :=
  (geoSys_cut hQ hr).translationStructure (xq_inj hQ hr) (xq_ord hQ hr) (xq_reg hQ hr)

/-- `X_Q` is glued from the copies `g Q` -/
noncomputable def xq_laid : Laid Q.unfolding (xqTS hQ hr) 1 :=
  laid_cut _ (xq_inj hQ hr) (xq_ord hQ hr) (xq_reg hQ hr) (xq_range hQ hr)

/-! ### The area -/

lemma cel_disjoint {σ τ : CellIx Q} (h : σ ≠ τ) : Disjoint (cel σ) (cel τ) := by
  refine disjoint_left.2 fun w h1 h2 => h (Subtype.ext (funext fun k => ?_))
  by_contra hk
  have a := mem_cellQ.1 h1 k
  have b := mem_cellQ.1 h2 k
  rw [eq_not hk, sg_not] at b
  linarith

include hQ in
/-- the cells have the area of the domain -/
lemma volume_cells : ∑ᶠ σ : CellIx Q, volume (cel σ) = volume Q.carrier := by
  have h0 : ∀ σ : CellIx Q, MeasurableSet (cel σ) := fun σ => isOpen_cell.measurableSet
  have := Fintype.ofFinite (CellIx Q)
  rw [finsum_eq_sum_of_fintype, ← tsum_fintype (L := .unconditional _),
    ← measure_iUnion (fun σ τ h => cel_disjoint h) h0]
  refine le_antisymm (measure_mono (iUnion_subset fun σ => cell_subset hQ σ)) ?_
  have h1 : Q.carrier ⊆ (⋃ σ : CellIx Q, cel σ) ∪ ⋃ σ : CellIx Q, frontier (cel σ) := by
    intro z hz
    obtain ⟨σ, hσ⟩ := exists_cell_mem hQ hz
    by_cases h : z ∈ cel σ
    · exact Or.inl (mem_iUnion.2 ⟨σ, h⟩)
    · refine Or.inr (mem_iUnion.2 ⟨σ, ?_⟩)
      have h3 : IsOpen (cel σ) := isOpen_cell
      rw [h3.frontier_eq]; exact ⟨hσ, h⟩
  refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
  have h2 : volume (⋃ σ : CellIx Q, frontier (cel σ)) = 0 :=
    measure_iUnion_null fun σ => (convex_cell : Convex ℝ (cel σ)).addHaar_frontier volume
  rw [h2, add_zero]

include hr in
/-- **the area of `X_Q`** before the normalization is `|G_Q| area(Q)` (tex 316) -/
theorem xq_area : Sat13.flatArea (xqTS hQ hr) = ENNReal.ofReal (Q.groupOrder * Q.area) := by
  refine ((geoSys_cut hQ hr).flatArea_eq (xq_inj hQ hr) (xq_ord hQ hr) (xq_reg hQ hr)).trans ?_
  congr 1
  have : Finite Q.reflGroup := hr.to_subtype
  have _ := Fintype.ofFinite Q.reflGroup
  have _ := Fintype.ofFinite (CellIx Q)
  have h1 : ∀ i : Q.reflGroup × CellIx Q, volume ((cutSys hQ).piece i) = volume (cel i.2) :=
    fun i => by
    have h3 := (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ).measurePreserving.measure_preimage_emb
      (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ).toHomeomorph.measurableEmbedding ((i.1 : ℂ ≃ₗᵢ[ℝ] ℂ) '' cel i.2)
    rw [preimage_image_eq _ (i.1 : ℂ ≃ₗᵢ[ℝ] ℂ).injective] at h3
    exact h3.symm
  have h2 : ∀ σ : CellIx Q, volume (cel σ) ≠ ∞ := fun σ =>
    (measure_mono (cell_subset hQ σ)).trans_lt hQ.isBounded.measure_lt_top |>.ne
  have h4 := volume_cells hQ
  rw [finsum_eq_sum_of_fintype] at h4
  unfold PolySystem.area
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun i _ => by rw [h1 i],
    Fintype.sum_prod_type]
  change ∑ _ : Q.reflGroup, ∑ σ : CellIx Q, (volume (cel σ)).toReal = _
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, groupOrder,
    Nat.card_eq_fintype_card, Table.area, ← h4, ENNReal.toReal_sum fun σ _ => h2 σ]

/-! ### There are at least two marked points -/

/-- (D) the point of the closed domain below a point of the surface -/
noncomputable def fold (H : GeoSys (cutSys hQ)) : H.Space → ℂ :=
  Quot.lift (fun p : Sat18.Pt (cutSys hQ) => (p.1.1 : ℂ ≃ₗᵢ[ℝ] ℂ).symm p.2.1) (by
    rintro ⟨⟨g, σ⟩, ζ, hζ⟩ ⟨⟨g', σ'⟩, ζ', hζ'⟩ ⟨e', he', hs, h⟩
    obtain ⟨e, he, rfl⟩ := (mem_cutSides hQ).1 he'
    simp only [pv] at hs h ⊢
    rw [segment_orientSide] at hs
    obtain ⟨z, hz, rfl⟩ := hs
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    by_cases hin : openSegment ℝ e.1 e.2 ⊆ Q.carrier
    · have h5 := next_in hQ (g, σ) hin
      have h6 := shift_in hQ (g, σ) hin
      simp only at h5 h6
      rw [h5] at h1
      rw [h6, add_zero] at h2
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      rw [h2]
    · have hr := refl_mem hQ he hin
      have h5 := next_mir hQ (g, σ) hin hr
      have h6 := shift_mir hQ (g, σ) hin
      simp only at h5 h6
      rw [h5] at h1
      rw [h6] at h2
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      have h8 : (g : ℂ ≃ₗᵢ[ℝ] ℂ) z + (g : ℂ ≃ₗᵢ[ℝ] ℂ) (linRefl (e.2 - e.1) e.1 - e.1) =
          ((g * ⟨linRefl (e.2 - e.1), hr⟩ : Q.reflGroup) : ℂ ≃ₗᵢ[ℝ] ℂ) z := by
        obtain ⟨t, -, -, rfl⟩ := mem_seg_iff.1 hz
        simp only [Subgroup.coe_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
        rw [← map_add]; congr 1
        rw [map_add, ← Complex.real_smul, LinearIsometryEquiv.map_smul, linRefl_self]; ring
      rw [h2, h8, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply])

lemma fold_Pt (H : GeoSys (cutSys hQ)) {g : Q.reflGroup} {σ : CellIx Q} {z : ℂ}
    (h : z ∈ closure (cel σ)) : fold hQ H (Pt H g σ z) = z := by
  rw [Pt_eq H h]
  exact LinearIsometryEquiv.symm_apply_apply _ _

/-- **`X_Q` has at least two marked points**: the images of the two ends of a side are different.
The paper says that `X_Q` has "at least three obstacles because the gluings only identify copies of
the same vertex" (tex 5087–5088).  So the case "a torus with one marked point" of tex 277–278 does
not occur for tables. -/
theorem two_le_xqN : 2 ≤ xqN hQ hr := by
  have h1 : Q.sides.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h2 := hQ.frontier_eq
    rw [h] at h2
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] at h2
    have h3 := (isClopen_iff_frontier_eq_empty.2 h2).eq_univ hQ.isConnected.nonempty
    have h4 := hQ.isBounded
    rw [h3] at h4
    exact NormedSpace.unbounded_univ ℝ ℂ h4
  obtain ⟨m, hm⟩ := h1
  have hfr : ∀ z ∈ segment ℝ m.1 m.2, z ∈ closure Q.carrier := fun z hz => by
    refine frontier_subset_closure ?_
    rw [hQ.frontier_eq]; exact mem_iUnion₂.2 ⟨m, hm, hz⟩
  obtain ⟨σ, hσ⟩ := exists_cell hQ (hfr _ (left_mem_segment ℝ _ _))
  obtain ⟨τ, hτ⟩ := exists_cell hQ (hfr _ (right_mem_segment ℝ _ _))
  have a1 : Pt (geoSys_cut hQ hr) 1 σ m.1 ∈ range (xqP hQ hr) := by
    rw [xq_range]; exact ⟨1, σ, m.1, ⟨m, hm, Or.inl rfl⟩, hσ, rfl⟩
  have a2 : Pt (geoSys_cut hQ hr) 1 τ m.2 ∈ range (xqP hQ hr) := by
    rw [xq_range]; exact ⟨1, τ, m.2, ⟨m, hm, Or.inr rfl⟩, hτ, rfl⟩
  obtain ⟨i, hi⟩ := a1
  obtain ⟨j, hj⟩ := a2
  have hij : i ≠ j := fun h => hQ.side_ne m hm (by
    rw [h, hj] at hi
    have := congrArg (fold hQ (geoSys_cut hQ hr)) hi
    rw [fold_Pt hQ _ hτ, fold_Pt hQ _ hσ] at this
    exact this.symm)
  by_contra h
  have h2 : xqN hQ hr ≤ 1 := by omega
  have h3 : i.1 = j.1 := by have := i.2; have := j.2; omega
  exact hij (Fin.ext h3)

/-! ### Theorem 1.4 -/

section Placed

variable {T₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀] {n : ℕ} {q₀ : Fin n → T₀}
  {κ₀ : Fin n → ℕ}

/-- (D) **`X_Q` is the surface of `α`**: "We divide its lengths by `√A` and mark
the images of all the vertices of `Q`"
(tex 318–320): there is a homeomorphism between the surfaces that carries the geodesics off the
marked points to each other, the velocities being multiplied by `1/√A` -/
structure Placed (α : TranslationStructure T₀ q₀ κ₀) where
  pos : 0 < unitScale Q
  f : XQ hQ hr ≃ₜ T₀
  equiv : GeoEquiv (xqTS hQ hr) α f (dil (unitScale Q) pos.ne')

/-- the counting equation (14.3) of the proof of Theorem 1.4 (tex 5594–5595) -/
lemma count_placed {α : TranslationStructure T₀ q₀ κ₀} (h : Placed hQ hr α) (R : ℝ) :
    (Q.unfolding.count R : ℕ∞) = cylCount α (R / √(Q.groupOrder * Q.area)) := by
  have : Finite Q.reflGroup := hr.to_subtype
  rw [(xq_laid hQ hr).count_eq R, one_mul, cylCount_eq, cylCount_eq,
    ← h.equiv.cylEquiv.injective.encard_image]
  congr 1
  have hn : ∀ C, ‖cvec (h.equiv.cylEquiv C)‖ = unitScale Q * ‖cvec C‖ := fun C => by
    rw [← norm_dil h.pos]
    rcases h.equiv.cvec_cylEquiv C with h2 | h2
    · exact congrArg _ h2
    · exact (congrArg _ h2).trans (norm_neg _)
  have hR : R / √(Q.groupOrder * Q.area) = unitScale Q * R := by rw [unitScale, div_eq_inv_mul]
  rw [hR]
  ext C
  constructor
  · rintro ⟨C, hC, rfl⟩
    rw [mem_ofPred_eq, hn]; exact mul_le_mul_of_nonneg_left hC h.pos.le
  · intro hC
    refine ⟨h.equiv.cylEquiv.symm C, ?_, Equiv.apply_symm_apply _ _⟩
    have h3 := hn (h.equiv.cylEquiv.symm C)
    rw [Equiv.apply_symm_apply] at h3
    rw [mem_ofPred_eq, h3] at hC
    exact le_of_mul_le_mul_left hC h.pos

end Placed

variable {g m : ℕ} {κ : Fin m → ℕ}
  {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {X' : Type} [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X']
  [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X']
  [ChartedSpace (PeriodSpace (abelianPeriodDim (upGenus g m) m)) X']
  [MulAction SL(2, ℝ) X'] [MulAction {r : ℝ // 0 < r} X'] {A' : X' → ℝ}
  [hS' : IsAbelianStratum (upGenus g m) (upOrder κ) A']
  {𝔐 : SurfaceModel g κ A} {𝔐' : SurfaceModel (upGenus g m) (upOrder κ) A'}
  {x' : unitAreaLocus A'} {x : unitAreaLocus A}

end Sat18Cnt
end RationalBilliards
