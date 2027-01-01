/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.PolygonalStructure

/-!
# The flat area of the surface of a polygonal system is the area of the pieces

* `GeoSys.pieceChart`: the position is a flat chart on every open piece;
* `GeoSys.coeff_pieceChart`: the form of the surface is `dz` there;
* `GeoSys.flatArea_eq`: `Sat13.flatArea` of the translation structure is the sum of the Lebesgue
  measures of the pieces, i.e. `S.area`.
-/

open Set Filter Topology Metric Function Dynamics MeasureTheory
open scoped Manifold Dynamics ENNReal

namespace RationalBilliards
namespace Sat18

open PolySystem

variable {ι : Type} {S : PolySystem ι}

lemma volume_segment (p q : ℂ) : volume (segment ℝ p q) = 0 := by
  have h1 : segment ℝ p q ⊆ (line[ℝ, p, q] : Set ℂ) := by
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t, -, rfl⟩
    exact AffineMap.lineMap_mem_affineSpan_pair t p q
  refine measure_mono_null h1 (Measure.addHaar_affineSubspace volume _ fun h => ?_)
  have h2 : Module.finrank ℝ (line[ℝ, p, q]).direction ≤ 1 := by
    have := (collinear_pair ℝ p q).finrank_le_one
    rwa [← direction_affineSpan] at this
  rw [h, AffineSubspace.direction_top, finrank_top, Complex.finrank_real_complex] at h2
  omega

lemma volume_frontier (hS : S.WellFormed) (i : ι) : volume (frontier (S.piece i)) = 0 := by
  rw [hS.frontier_eq]
  exact (measure_biUnion_null_iff (S.sides i).countable_toSet).2 fun e _ => volume_segment _ _

namespace GeoSys

variable (H : GeoSys S)

/-- (D) the point of the surface at a position in a piece -/
def pt (i : ι) (z : ℂ) (hz : z ∈ closure (S.piece i)) : H.Space := prj ⟨i, z, hz⟩

/-- the position in an open piece is a chart -/
lemma exists_pieceChart (i : ι) : ∃ e : OpenPartialHomeomorph H.Space ℂ,
    e.target = S.piece i ∧ (∀ x, x ∈ e.source ↔ ∃ z, ∃ hz : z ∈ S.piece i,
      x = H.pt i z (subset_closure hz)) ∧
      ∀ z (hz : z ∈ S.piece i), e (H.pt i z (subset_closure hz)) = z := by
  classical
  have := H.finite
  have hS := H.surf
  have hU := H.simple
  have hO := hS.wellFormed.isOpen i
  obtain ⟨z₀, hz₀⟩ := (H.conn i).1
  let G : ℂ → H.Space := fun z => if h : z ∈ S.piece i then H.pt i z (subset_closure h) else
    H.pt i z₀ (subset_closure hz₀)
  have hG : ∀ z (h : z ∈ S.piece i), G z = H.pt i z (subset_closure h) := fun z h => dite_eq_left h
  have hc : ContinuousOn G (S.piece i) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : (S.piece i).domRestrict G = prj ∘ fun z : S.piece i =>
        (⟨i, z, subset_closure z.2⟩ : Pt S) := funext fun z => hG z z.2
    rw [h1]
    exact continuous_mk.comp (continuous_sigmaMk.comp (continuous_subtypeVal.subtype_mk _))
  have hi : InjOn G (S.piece i) := fun z hz w hw h => by
    rw [hG z hz, hG w hw] at h
    exact congrArg Prod.snd (congrArg pv (eq_of_mk_eq (p := ⟨i, z, subset_closure hz⟩)
      (q := ⟨i, w, subset_closure hw⟩) hS hU hz h))
  let E := hi.toPartialEquiv G (S.piece i)
  have hopen : IsOpenMap (E.source.domRestrict E) := by
    intro V hV
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    have : (E.source.domRestrict E) '' (Subtype.val ⁻¹' W) =
        prj '' {p : Pt S | p.1 = i ∧ p.2.1 ∈ S.piece i ∩ W} := by
      ext y
      constructor
      · rintro ⟨⟨z, hz⟩, hzW, rfl⟩
        exact ⟨⟨i, z, subset_closure hz⟩, ⟨rfl, hz, hzW⟩, (hG z hz).symm⟩
      · rintro ⟨⟨j, z, hz⟩, ⟨h1, h2, h3⟩, rfl⟩
        obtain rfl : j = i := h1
        exact ⟨⟨z, h2⟩, h3, hG z h2⟩
    rw [this]
    refine isOpen_mk_image hS hU ((isClopen_piece i).isOpen.inter
      ((hO.inter hW).preimage continuous_pos)) ?_
    rintro ⟨j, z, hz⟩ ⟨h1, h2, -⟩
    obtain rfl : j = i := h1
    exact h2
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict E hc hopen hO
  refine ⟨e.symm, rfl, fun x => ?_, fun z hz => ?_⟩
  · constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, hG z hz⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, hG z hz⟩
  · rw [← hG z hz]; exact e.left_inv hz

/-- (D) the position in an open piece, as a chart -/
noncomputable def pieceChart (i : ι) : OpenPartialHomeomorph H.Space ℂ :=
  (H.exists_pieceChart i).choose

lemma pieceChart_target (i : ι) : (H.pieceChart i).target = S.piece i :=
  (H.exists_pieceChart i).choose_spec.1

lemma mem_pieceChart_source {i : ι} {x : H.Space} : x ∈ (H.pieceChart i).source ↔
    ∃ z, ∃ hz : z ∈ S.piece i, x = H.pt i z (subset_closure hz) :=
  (H.exists_pieceChart i).choose_spec.2.1 x

lemma pieceChart_pt {i : ι} {z : ℂ} (hz : z ∈ S.piece i) :
    H.pieceChart i (H.pt i z (subset_closure hz)) = z :=
  (H.exists_pieceChart i).choose_spec.2.2 z hz

lemma compat_pieceChart (x : H.Space) (i : ι) :
    Compat (H.atl.chart x) (H.pieceChart i) (H.atl.deg x) 1 := by
  intro w hw hw'
  have hC := H.isConeChart x
  have hw : w ∈ (H.cht x).source := hw
  obtain ⟨z, hz, rfl⟩ := H.mem_pieceChart_source.1 hw'
  obtain ⟨q, h1, h2, h3⟩ := (hC.mem_iff ⟨i, z, subset_closure hz⟩).1 hw
  obtain ⟨j, v, hv⟩ := q
  obtain rfl : j = i := h2
  have h3 : ‖z - v‖ < H.rad x := h3
  have key : ∀ z' (hz' : z' ∈ S.piece j), ‖z' - v‖ < H.rad x →
      H.cht x (H.pt j z' (subset_closure hz')) ^ H.order x = z' - v := fun z' hz' h' =>
    hC.pow ⟨j, z', subset_closure hz'⟩ ⟨j, v, hv⟩ h1 rfl h'
  have h4 : ∀ᶠ w' in 𝓝 (H.pt j z (subset_closure hz)), ‖H.pieceChart j w' - v‖ < H.rad x := by
    have h5 := ((H.pieceChart j).continuousAt hw').sub_const v |>.norm
    refine h5.eventually (Iio_mem_nhds ?_)
    rw [H.pieceChart_pt hz]; exact h3
  filter_upwards [h4, (H.pieceChart j).open_source.mem_nhds hw'] with w' h5 h6
  obtain ⟨z', hz', rfl⟩ := H.mem_pieceChart_source.1 h6
  rw [H.pieceChart_pt hz'] at h5
  change H.cht x _ ^ H.order x - _ = H.cht x _ ^ H.order x - _
  rw [key z' hz' h5, key z hz h3, H.pieceChart_pt hz', H.pieceChart_pt hz]
  ring

lemma pieceChart_mem (i : ι) : H.pieceChart i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 H.Space :=
  H.atl.mem_maximalAtlas one_ne_zero fun x => H.compat_pieceChart x i

/-- (D) the one-form of the surface -/
noncomputable def form : TauCeti.RiemannSurface.OneForm H.Space := H.atl.form

/-- **the form is `dz` in the pieces** -/
lemma coeff_pieceChart (i : ι) {z : ℂ} (hz : z ∈ S.piece i) :
    H.form.coeff (H.pieceChart i) z = 1 :=
  H.atl.coeff_form_flat (fun x => H.compat_pieceChart x i) (by rwa [H.pieceChart_target])

/-! ### The boundary of the pieces is a null set -/

/-- (D) the image of the boundary of the pieces -/
def bdry : Set H.Space := {x | ∃ a : Fr S, prj (ofFr a) = x}

lemma cover : H.bdry ∪ ⋃ i, (H.pieceChart i).source = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨p, rfl⟩ := mk_surjective x
  by_cases hp : p.2.1 ∈ S.piece p.1
  · exact Or.inr (mem_iUnion.2 ⟨p.1, H.mem_pieceChart_source.2 ⟨p.2.1, hp, rfl⟩⟩)
  · exact Or.inl ⟨⟨pv p, by
      rw [(H.surf.wellFormed.isOpen _).frontier_eq]; exact ⟨p.2.2, hp⟩⟩, rfl⟩

lemma disjoint_source {i j : ι} (hij : i ≠ j) :
    Disjoint (H.pieceChart i).source (H.pieceChart j).source := by
  have := H.finite
  refine disjoint_left.2 fun x hx hx' => hij ?_
  obtain ⟨z, hz, rfl⟩ := H.mem_pieceChart_source.1 hx
  obtain ⟨w, hw, h⟩ := H.mem_pieceChart_source.1 hx'
  exact congrArg Prod.fst (congrArg pv (eq_of_mk_eq (p := ⟨i, z, subset_closure hz⟩)
    (q := ⟨j, w, subset_closure hw⟩) H.surf H.simple hz h))

lemma isClosed_bdry : IsClosed H.bdry := by
  have h1 : H.bdry = (⋃ i, (H.pieceChart i).source)ᶜ := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨a, rfl⟩ hx
      have := H.finite
      obtain ⟨i, hx⟩ := mem_iUnion.1 hx
      obtain ⟨z, hz, h⟩ := H.mem_pieceChart_source.1 hx
      have h2 := eq_of_mk_eq (p := ⟨i, z, subset_closure hz⟩) H.surf H.simple hz h.symm
      have h3 := a.2
      rw [(H.surf.wellFormed.isOpen _).frontier_eq] at h3
      have h4 : a.1 = (i, z) := (congrArg pv h2).symm
      rw [h4] at h3; exact h3.2 hz
    · have h2 : x ∈ H.bdry ∪ ⋃ i, (H.pieceChart i).source := by rw [H.cover]; trivial
      exact h2.resolve_right hx
  rw [h1]
  exact (isOpen_iUnion fun i => (H.pieceChart i).open_source).isClosed_compl

/-- (D) the images of the corners -/
def corners : Set H.Space := (fun a => (prj (ofFr a) : H.Space)) '' Vert S

lemma finite_corners : H.corners.Finite := have := H.finite; finite_vert.image _

lemma fibre_finite (x : H.Space) : {q : Pt S | prj q = x}.Finite := by
  have := H.finite
  obtain ⟨p, rfl⟩ := mk_surjective x
  by_cases hp : p.2.1 ∈ S.piece p.1
  · exact (finite_singleton p).subset fun q hq => (eq_of_mk_eq H.surf H.simple hp hq.symm).symm
  · let a : Fr S := ⟨pv p, by
      rw [(H.surf.wellFormed.isOpen _).frontier_eq]; exact ⟨p.2.2, hp⟩⟩
    refine ((finite_orb H.surf H.simple a).image ofFr).subset fun q hq => ?_
    obtain ⟨b, hb, h⟩ := (mem_orb_iff H.surf H.simple).1 (show prj q = prj (ofFr a) from hq)
    exact ⟨b, hb, h⟩

variable [MeasurableSpace H.Space] [BorelSpace H.Space]

/-- **the boundary of the pieces has area zero** -/
lemma null_bdry {ν : Measure H.Space} (hν : Sat13.IsEnergy H.form ν) : ν H.bdry = 0 := by
  have hsc : SecondCountableTopology H.Space :=
    ChartedSpace.secondCountable_of_sigmaCompact ℂ H.Space
  have hmem : ∀ x : H.Space, H.cht x ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 H.Space := fun x =>
    IsManifold.subset_maximalAtlas (mem_range_self x)
  -- corners
  have h1 : ν H.corners = 0 := by
    refine (measure_biUnion_null_iff H.finite_corners.countable (s := fun x => {x})).2
      (fun x _ => ?_) |> fun h => by simpa using h
    rw [hν _ (hmem x) {x} (singleton_subset_iff.2 (H.isConeChart x).mem)
        (measurableSet_singleton x),
      image_singleton]
    exact setLIntegral_measure_zero _ _ (by simp)
  -- the other points
  have h2 : ν (H.bdry \ H.corners) = 0 := by
    refine measure_null_of_locally_null _ fun x hx => ?_
    have hC := H.isConeChart x
    have hn : H.order x = 1 := H.order_eq_one fun a ha h => hx.2 ⟨a, ha, h⟩
    refine ⟨(H.cht x).source ∩ H.bdry, ?_, ?_⟩
    · exact inter_mem (mem_nhdsWithin_of_mem_nhds ((H.cht x).open_source.mem_nhds hC.mem))
        (mem_of_superset self_mem_nhdsWithin sdiff_subset)
    · rw [hν _ (hmem x) _ inter_subset_left
        ((H.cht x).open_source.measurableSet.inter H.isClosed_bdry.measurableSet)]
      refine setLIntegral_measure_zero _ _ ?_
      have h3 : H.cht x '' ((H.cht x).source ∩ H.bdry) ⊆
          ⋃ q ∈ {q : Pt S | prj q = x}, (fun z => z + -q.2.1) '' frontier (S.piece q.1) := by
        rintro _ ⟨_, ⟨hy, a, rfl⟩, rfl⟩
        obtain ⟨q, a1, a2, a3⟩ := (hC.mem_iff (ofFr a)).1 hy
        have a4 := hC.pow (ofFr a) q a1 a2 a3
        rw [hn, pow_one] at a4
        refine mem_iUnion₂.2 ⟨q, a1, a.1.2, ?_, ?_⟩
        · rw [a2]; exact a.2
        · exact (sub_eq_add_neg _ _).symm.trans a4.symm
      refine measure_mono_null h3 ((measure_biUnion_null_iff (H.fibre_finite x).countable).2
        fun q _ => ?_)
      rw [image_add_right, neg_neg, measure_preimage_add_right]
      exact volume_frontier H.surf.wellFormed q.1
  refine measure_mono_null (t := H.corners ∪ H.bdry \ H.corners) (fun x hx => ?_)
    (measure_union_null h1 h2)
  by_cases h : x ∈ H.corners
  · exact Or.inl h
  · exact Or.inr ⟨hx, h⟩

/-- the total area -/
lemma energy_univ {ν : Measure H.Space} (hν : Sat13.IsEnergy H.form ν) :
    ν univ = ∑ᶠ i, volume (S.piece i) := by
  classical
  have := H.finite
  have _ := Fintype.ofFinite ι
  have h1 : ∀ i, ν (H.pieceChart i).source = volume (S.piece i) := fun i => by
    rw [hν _ (H.pieceChart_mem i) _ Subset.rfl (H.pieceChart i).open_source.measurableSet,
      (H.pieceChart i).image_source_eq_target, H.pieceChart_target,
      setLIntegral_congr_fun (g := fun _ => 1) (H.surf.wellFormed.isOpen i).measurableSet
        (fun z hz => by dsimp only; rw [H.coeff_pieceChart i hz]; simp), setLIntegral_one]
  have h2 : ν univ = ν (⋃ i, (H.pieceChart i).source) := by
    refine le_antisymm ?_ (measure_mono (subset_univ _))
    rw [← H.cover]
    refine (measure_union_le _ _).trans ?_
    rw [H.null_bdry hν, zero_add]
  rw [h2, measure_iUnion (fun i j hij => H.disjoint_source hij)
    (fun i => (H.pieceChart i).open_source.measurableSet), tsum_fintype,
    finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun i _ => h1 i

omit [MeasurableSpace H.Space] [BorelSpace H.Space] in
/-- **the flat area of the surface is the sum of the areas of the pieces** -/
theorem flatArea_eq {m : ℕ} {p₀ : Fin m → H.Space} {κ : Fin m → ℕ}
    (hinj : Injective p₀) (hκ : ∀ i, H.order (p₀ i) = κ i + 1)
    (hreg : ∀ x, x ∉ range p₀ → H.order x = 1) :
    Sat13.flatArea (H.translationStructure hinj hκ hreg) = ENNReal.ofReal S.area := by
  let _ : MeasurableSpace H.Space := borel _
  have _ : BorelSpace H.Space := ⟨rfl⟩
  have h1 := Sat13.energyMeas_spec (H.translationStructure hinj hκ hreg)
    (H.translationStructure hinj hκ hreg).ω
  refine (H.energy_univ (ν := Sat13.energyMeas (H.translationStructure hinj hκ hreg)
    (H.translationStructure hinj hκ hreg).ω) h1).trans ?_
  have := H.finite
  have _ := Fintype.ofFinite ι
  unfold PolySystem.area
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ENNReal.ofReal_sum_of_nonneg fun i _ => ENNReal.toReal_nonneg]
  exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal
    (H.surf.wellFormed.isBounded i).measure_lt_top.ne).symm

end GeoSys

end Sat18
end RationalBilliards
