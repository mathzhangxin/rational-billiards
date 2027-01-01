/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.UnfoldingStructure
import RationalBilliards.Sec14_Billiards.CylindersOfStructure

/-!
# Flat charts of a polygonal surface

* `GeoSys.flatChart`: a chart of the glued surface in which the developing maps are `z + const` is a
  flat chart of the translation structure;
* `GeoSys.pieceFlat`: the position in an open piece, off the marked points;
* `GeoSys.sideFlat`: a flat chart at a regular boundary point, in which the coordinate of a point of
  a closed piece is the difference of the positions.
-/

open Set Filter Topology Metric Function MeasureTheory Dynamics
open scoped Manifold Dynamics

namespace RationalBilliards
namespace Sat18
namespace GeoSys

open PolySystem Sat12Com

variable {ι : Type} {S : PolySystem ι} (H : GeoSys S) {m : ℕ} {p₀ : Fin m → H.Space}
  {κ : Fin m → ℕ}

/-- the developing map at `x` is a primitive of the form near `x` -/
lemma isPrimAt_dev (hinj : Injective p₀) (hκ : ∀ i, H.order (p₀ i) = κ i + 1)
    (hreg : ∀ x, x ∉ range p₀ → H.order x = 1) (y : H.Space) :
    IsPrimAt (H.translationStructure hinj hκ hreg) (H.atl.dev y) y := by
  have he : H.cht y ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 H.Space :=
    IsManifold.subset_maximalAtlas (mem_range_self y)
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (H.atl.dev y) y := by
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (H.cht y) y :=
      mdifferentiableAt_atlas (mem_range_self y) (H.atl.mem y)
    have h3 : DifferentiableAt ℂ (fun z : ℂ => z ^ H.order y) (H.cht y y) := by fun_prop
    exact h3.mdifferentiableAt.comp y h2
  obtain ⟨L, hL, hLv⟩ := Sat10Top.hasMFDerivAt_real (S := H.Space) h1
  refine ⟨L, hL, fun v => ?_⟩
  refine (hLv v).trans ?_
  have h4 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : H.Space → H.Space) y = ContinuousLinearMap.id ℝ _ :=
    mfderiv_id
  have h5 : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : H.Space → H.Space) y) v = v := by
    rw [h4]; rfl
  exact (congrArg (fun w : ℂ => (show ℂ →L[ℂ] ℂ from H.form y) w) h5).symm

/-- **a chart whose coordinate is a developing map is flat** -/
theorem flatChart (hinj : Injective p₀) (hκ : ∀ i, H.order (p₀ i) = κ i + 1)
    (hreg : ∀ x, x ∉ range p₀ → H.order x = 1) {e : OpenPartialHomeomorph H.Space ℂ}
    (h : ∀ x, Compat (H.cht x) e (H.order x) 1) (he : ∀ y ∈ e.source, y ∉ range p₀) :
    FlatChart (H.translationStructure hinj hκ hreg) e where
  prim y hy := by
    obtain ⟨L, hL, hLv⟩ := H.isPrimAt_dev hinj hκ hreg y
    refine ⟨L, ?_, hLv⟩
    have h1 := hL.add (hasMFDerivAt_const (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (e y - H.atl.dev y y) y)
    have h2 := h1.congr_mfderiv (add_zero (show ℂ →L[ℝ] ℂ from L))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [h y y (H.atl.mem y) hy] with w hw
    simp only [pow_one] at hw
    change e w = H.cht y w ^ H.order y + (e y - H.cht y y ^ H.order y)
    linear_combination -hw
  avoid := he
  symm z hz := by
    set y := e.symm z with hyz
    have hy : y ∈ e.source := e.map_target hz
    have hym : y ∈ (H.cht y).source := H.atl.mem y
    have h1 : z ∈ (e.symm ≫ₕ H.cht y).source := by
      rw [OpenPartialHomeomorph.trans_source]; exact ⟨hz, hym⟩
    have h2 := (analyticAt_trans (H.isConeChart y).ne (h y).symm h1).differentiableAt
      |>.restrictScalars ℝ
    have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (H.cht y).symm (H.cht y (e.symm z)) :=
      mdifferentiableAt_atlas_symm (mem_range_self y) ((H.cht y).map_source hym)
    refine (h3.comp z h2.mdifferentiableAt).congr_of_eventuallyEq ?_
    filter_upwards [(e.symm ≫ₕ H.cht y).open_source.mem_nhds h1] with w hw
    rw [OpenPartialHomeomorph.trans_source] at hw
    exact ((H.cht y).left_inv hw.2).symm

lemma compat_restr {e e' : OpenPartialHomeomorph H.Space ℂ} {n n' : ℕ} {U : Set H.Space}
    (hU : IsOpen U) (h : Compat e e' n n') : Compat e (e'.restrOpen U hU) n n' := fun w hw hw' =>
  h w hw (by rw [OpenPartialHomeomorph.restrOpen_source] at hw'; exact hw'.1)

lemma isOpen_compl_range (p₀ : Fin m → H.Space) : IsOpen (range p₀)ᶜ :=
  (finite_range p₀).isClosed.isOpen_compl

/-- (D) the position in an open piece, off the marked points -/
noncomputable def pieceFlat (p₀ : Fin m → H.Space) (i : ι) : OpenPartialHomeomorph H.Space ℂ :=
  (H.pieceChart i).restrOpen _ (H.isOpen_compl_range p₀)

theorem flatChart_piece (hinj : Injective p₀) (hκ : ∀ i, H.order (p₀ i) = κ i + 1)
    (hreg : ∀ x, x ∉ range p₀ → H.order x = 1) (i : ι) :
    FlatChart (H.translationStructure hinj hκ hreg) (H.pieceFlat p₀ i) :=
  H.flatChart hinj hκ hreg (fun x => H.compat_restr _ (H.compat_pieceChart x i)) fun y hy => by
    rw [pieceFlat, OpenPartialHomeomorph.restrOpen_source] at hy; exact hy.2

lemma mem_pieceFlat {i : ι} {z : ℂ} (hz : z ∈ S.piece i)
    (h : H.pt i z (subset_closure hz) ∉ range p₀) :
    H.pt i z (subset_closure hz) ∈ (H.pieceFlat p₀ i).source := by
  rw [pieceFlat, OpenPartialHomeomorph.restrOpen_source]
  exact ⟨H.mem_pieceChart_source.2 ⟨z, hz, rfl⟩, h⟩

lemma pieceFlat_pt {i : ι} {z : ℂ} (hz : z ∈ S.piece i) :
    H.pieceFlat p₀ i (H.pt i z (subset_closure hz)) = z := H.pieceChart_pt hz

/-- (D) the cone chart at a regular point, off the marked points -/
noncomputable def sideFlat (p₀ : Fin m → H.Space) (x : H.Space) : OpenPartialHomeomorph H.Space ℂ :=
  (H.cht x).restrOpen _ (H.isOpen_compl_range p₀)

theorem flatChart_side (hinj : Injective p₀) (hκ : ∀ i, H.order (p₀ i) = κ i + 1)
    (hreg : ∀ x, x ∉ range p₀ → H.order x = 1) {x : H.Space} (hx : x ∉ range p₀) :
    FlatChart (H.translationStructure hinj hκ hreg) (H.sideFlat p₀ x) :=
  H.flatChart hinj hκ hreg (fun y => H.compat_restr _ (by
    have := H.atl.compat' y x
    rwa [show H.atl.deg x = 1 from hreg x hx] at this)) fun y hy => by
    rw [sideFlat, OpenPartialHomeomorph.restrOpen_source] at hy; exact hy.2

lemma mem_sideFlat {x : H.Space} (hx : x ∉ range p₀) : x ∈ (H.sideFlat p₀ x).source := by
  rw [sideFlat, OpenPartialHomeomorph.restrOpen_source]
  exact ⟨H.atl.mem x, hx⟩

/-- **the coordinate at a regular point `x` is the difference of the positions**, for the points
near a point `q` that represents `x`, in the same closed piece -/
lemma sideFlat_near {x : H.Space} (hx : x ∉ range p₀) (h1 : H.order x = 1) {i : ι} {b : ℂ}
    (hb : b ∈ closure (S.piece i)) (hbx : H.pt i b hb = x) :
    ∀ᶠ z in 𝓝 b, ∀ hz : z ∈ closure (S.piece i), H.pt i z hz ∈ (H.sideFlat p₀ x).source ∧
      H.sideFlat p₀ x (H.pt i z hz) = z - b := by
  have hC := H.isConeChart x
  have h2 : ∀ᶠ z in 𝓝[closure (S.piece i)] b, ∃ hz : z ∈ closure (S.piece i),
      H.pt i z hz ∉ range p₀ := by
    have h3 : Continuous fun z : closure (S.piece i) => H.pt i z z.2 :=
      continuous_mk.comp (continuous_sigmaMk (σ := fun i => closure (S.piece i)))
    have h4 := (h3.continuousAt (x := ⟨b, hb⟩)).eventually
      ((H.isOpen_compl_range p₀).mem_nhds (by change H.pt i b hb ∉ _; rwa [hbx]))
    rw [nhds_subtype_eq_comap_nhdsWithin, eventually_comap] at h4
    filter_upwards [h4, self_mem_nhdsWithin] with z a1 a2 using ⟨a2, a1 ⟨z, a2⟩ rfl⟩
  rw [eventually_nhdsWithin_iff] at h2
  filter_upwards [h2, ball_mem_nhds b hC.pos] with z a1 a2 hz
  rw [mem_ball_iff_norm] at a2
  obtain ⟨_, a3⟩ := a1 hz
  have a4 : H.pt i z hz ∈ (H.cht x).source :=
    (hC.mem_iff ⟨i, z, hz⟩).2 ⟨⟨i, b, hb⟩, hbx, rfl, a2⟩
  refine ⟨?_, ?_⟩
  · rw [sideFlat, OpenPartialHomeomorph.restrOpen_source]; exact ⟨a4, a3⟩
  · have a5 := hC.pow ⟨i, z, hz⟩ ⟨i, b, hb⟩ hbx rfl a2
    rw [h1, pow_one] at a5
    exact a5

end GeoSys
end Sat18
end RationalBilliards
