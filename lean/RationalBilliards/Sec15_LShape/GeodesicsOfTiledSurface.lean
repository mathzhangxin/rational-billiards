/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.SquareTilingHomeo
import RationalBilliards.Sec15_LShape.ValuesOnClosedGeodesics

/-!
# Closed geodesics of a square-tiled structure are not zero in `H₁(S; 𝔽_p)`

`Q` is the tiling of a structure `a` by unit squares, `Q.homeo` the map from the glued squares.

* `Tile.marks`: (D) the glued squares, marked at all their vertices;
* `Tile.geoAt`: a path that is straight in the squares is a geodesic of the glued squares;
* **`Tile.exists_ne_of_strip`**: for a strip of closed geodesics of `a`, run once, there are a line
  of the strip and a homomorphism `π₁ → ℤ/p` that is not zero on it.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Function
open scoped Manifold

namespace RationalBilliards
namespace Sat20

open Dynamics Moduli PolySystem PolySystem.Three Sec13 Sat13 Sat18 Sat18Cnt Sat22

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a : TranslationStructure S₀ p₀ κ}
  {𝓛 : FlatLoc S₀ (range p₀)}

namespace Tile

variable (Q : Tile a 𝓛)

/-- the vertices are marked points of the glued squares -/
theorem exists_marks : ∃ (n : ℕ) (p₁ : Fin n → Q.geo.Space) (κ₁ : Fin n → ℕ),
    Q.geo.Marks p₁ κ₁ := by
  have hfin : (Q.geo.corners).Finite := by
    have h1 : Q.geo.corners ⊆ Q.homeo ⁻¹' range Q.vx := by
      rintro x ⟨b, ⟨e, he, hb⟩, rfl⟩
      obtain ⟨j, rfl⟩ := mem_sides.1 he
      refine ⟨Q.S.vc b.1.1 j, ?_⟩
      have h2 : Q.homeo (prj (ofFr b)) = Q.Jb b.1.1 b.1.2 := rfl
      have hb : (b.1.2 : ℂ) = (s j).1 := hb
      rw [h2, hb, Q.Jb_s]
    exact ((finite_range Q.vx).preimage Q.homeo.injective.injOn).subset h1
  have := hfin.fintype
  let e := (Fintype.equivFin Q.geo.corners).symm
  have hr : range (fun i => (e i : Q.geo.Space)) = Q.geo.corners := by
    rw [range_comp' (g := Subtype.val) (f := e), e.surjective.range_eq, image_univ,
      Subtype.range_coe]
  refine ⟨_, fun i => (e i : Q.geo.Space), fun i => Q.geo.order (e i) - 1,
    fun i i' h => e.injective (Subtype.ext h), fun i => ?_, fun x hx => ?_, ?_⟩
  · have := (Q.geo.isConeChart (e i)).ne
    omega
  · exact Q.geo.order_eq_one fun b hb h => hx (by rw [hr]; exact ⟨b, hb, h⟩)
  · have h0 : Q.geo.obs = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro x ⟨i, z, hz, hzm, -⟩
      exact absurd hzm (Finset.notMem_empty _)
    rw [h0, union_empty, hr]

variable {n : ℕ} {p₁ : Fin n → Q.geo.Space} {κ₁ : Fin n → ℕ} (K : Q.geo.Marks p₁ κ₁)

lemma homeo_ptMap (i : Q.I) {z : ℂ} (hz : z ∈ closure (Q.S.poly.piece i)) :
    Q.homeo (ptMap Q.geo i z) = Q.Jb i z := by rw [ptMap_eq hz]; rfl

/-- **a path that is straight in the squares is a geodesic of the glued squares** -/
theorem geoAt {γ : ℝ → Q.geo.Space} {i : Q.I} {z v : ℂ} (hz : z ∈ Dm) (hzC : z ∈ Cq)
    (hγ : ∀ᶠ t : ℝ in 𝓝 0, Q.homeo (γ t) = Q.J i (z + t • v)) :
    GeoAt K.ts γ ((1 : ℝ) • v) 0 := by
  have hW := Q.geo.surf.wellFormed
  have hzc : z ∈ closure (Q.S.poly.piece i) := by rw [closure_piece]; exact hzC
  have hline : ContinuousAt (fun t : ℝ => z + t • v) 0 := by fun_prop
  have hline0 : (fun t : ℝ => z + t • v) 0 = z := by simp
  by_cases hp : z ∈ Q.S.poly.piece i
  · -- inside a square
    have hO := (hW.isOpen i).inter isOpen_dm
    have h1 := ((laid_of_marks K).flat i).geo z ⟨hp, Finset.notMem_empty _⟩ v
    refine h1.congr ?_
    filter_upwards [hγ, hline.eventually (hO.mem_nhds (by rw [hline0]; exact ⟨hp, hz⟩))]
      with t h2 h3
    refine Q.homeo.injective ?_
    change _ = Q.homeo (ptMap Q.geo i (z + t • v))
    rw [h2, Q.homeo_ptMap i (subset_closure h3.1), Q.Jb_dm i h3.2]
  · -- on a side
    have hfr : z ∈ frontier (Q.S.poly.piece i) := by
      rw [(hW.isOpen i).frontier_eq]; exact ⟨hzc, hp⟩
    rw [hW.frontier_eq] at hfr
    obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hfr
    obtain ⟨j, rfl⟩ := mem_sides.1 he
    have hz2 : z ∈ Dm ∧ z + shd j ∈ Dm := by
      rcases side_cases j hze with ⟨-, h, -⟩ | h
      · exact absurd hz h
      · exact h
    have hzo : z ∈ openSegment ℝ (s j).1 (s j).2 := by
      refine mem_openSegment_of_ne_left_right (fun h => ?_) (fun h => ?_) hze
      · exact corner_notMem j (h ▸ hz)
      · rw [← s_succ] at h; exact corner_notMem _ (h ▸ hz)
    have hd : (s j).2 - (s j).1 ≠ 0 := sub_ne_zero.2 (hW.side_ne _ _ he).symm
    obtain ⟨ε, D, hD, hD0⟩ := exists_sideDisc K he hzo (u := -Complex.I * ((s j).2 - (s j).1)) (by
      rw [mul_div_cancel_right₀ _ hd]; simp)
    have hu : (-Complex.I * ((s j).2 - (s j).1) / ((s j).2 - (s j).1)).im = -1 := by
      rw [mul_div_cancel_right₀ _ hd]; simp
    -- a smaller disk
    have hO : {w : ℂ | z + w ∈ Dm ∧ z + w + shd j ∈ Dm} ∈ 𝓝 (0 : ℂ) := by
      have h1 : ContinuousAt (fun w : ℂ => z + w) 0 := by fun_prop
      have h2 : ContinuousAt (fun w : ℂ => z + w + shd j) 0 := by fun_prop
      exact inter_mem (h1.preimage_mem_nhds (isOpen_dm.mem_nhds (by simpa using hz2.1)))
        (h2.preimage_mem_nhds (isOpen_dm.mem_nhds (by simpa using hz2.2)))
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 hO
    set δ := min r ε with hδ
    have hδ0 : 0 < δ := lt_min hr hD.pos
    have hdense : Dense {w : ℂ | (w / ((s j).2 - (s j).1)).im ≠ 0} := by
      have h1 : IsOpenMap fun w : ℂ => (w / ((s j).2 - (s j).1)).im := by
        have h2 := Complex.isOpenMap_im.comp (Homeomorph.mulRight₀ _ (inv_ne_zero hd)).isOpenMap
        exact h2
      exact (dense_compl_singleton (0 : ℝ)).preimage h1
    have hE : EqOn (fun w => Q.homeo (D w)) (fun w => Q.J i (z + w)) (ball 0 δ) := by
      refine EqOn.of_subset_closure (s := ball 0 δ ∩
        {w : ℂ | (w / ((s j).2 - (s j).1)).im ≠ 0}) (fun w hw => ?_) ?_ ?_ inter_subset_left
        (hdense.open_subset_closure_inter isOpen_ball)
      · have hw1 : ‖w‖ < ε := (mem_ball_zero_iff.1 hw.1).trans_le (min_le_right _ _)
        have hw2 := hb (ball_subset_ball (min_le_left _ _) hw.1)
        rcases lt_or_gt_of_ne hw.2 with h | h
        · obtain ⟨h1, -, h3⟩ := hD.right w hw1 (by rw [hu]; linarith)
          rw [SqSys.next_poly, SqSys.shift_poly] at h1 h3
          have h4 : z + shd j + w = z + w + shd j := by ring
          rw [h4] at h1 h3
          change Q.homeo (D w) = _
          rw [h3, Q.homeo_ptMap _ (subset_closure h1), Q.Jb_dm _ hw2.2, Q.J_nb i j hw2.1 hw2.2]
        · obtain ⟨h1, -, h3⟩ := hD.left w hw1 (by rw [hu]; linarith)
          change Q.homeo (D w) = _
          rw [h3, Q.homeo_ptMap _ (subset_closure h1), Q.Jb_dm _ hw2.1]
      · exact Q.homeo.continuous.comp_continuousOn
          (hD.flat.continuousOn.mono (ball_subset_ball (min_le_right _ _)))
      · intro w hw
        have h1 := (Q.sol i (z + w) (hb (ball_subset_ball (min_le_left _ _) hw)).1).cont
        exact (ContinuousAt.comp (g := Q.J i) (f := fun w => z + w) h1
          (by fun_prop)).continuousWithinAt
    have h1 := hD.flat.geo 0 (mem_ball_self hD.pos) v
    refine h1.congr ?_
    have h2 : ContinuousAt (fun t : ℝ => t • v) 0 := by fun_prop
    have h5 : ball (0 : ℂ) δ ∈ 𝓝 ((0 : ℝ) • v) := by rw [zero_smul]; exact ball_mem_nhds _ hδ0
    filter_upwards [hγ, h2.eventually h5] with t h3 h4
    refine Q.homeo.injective ?_
    rw [h3, zero_add]; exact (hE h4).symm

/-- a line of a strip that avoids the vertices is a geodesic of the glued squares -/
lemma isGeo_line {v : ℂ} {F : ℂ → S₀} {h : ℝ} (hF : Str 𝓛 v F (-h) h) {y : ℝ} (hy1 : -h < y)
    (hy2 : y < h) (hy : ∀ t : ℝ, F (⟨t, y⟩ : ℂ) ∉ range Q.vx) :
    Sat18.IsGeo K.ts (fun t => Q.homeo.symm (F (⟨0, y⟩ + t))) v := by
  intro t₀
  set γ : ℝ → Q.geo.Space := fun t => Q.homeo.symm (F (⟨0, y⟩ + t))
  have hpt : ∀ t : ℝ, (⟨0, y⟩ + t : ℂ) = ⟨t, y⟩ := fun t => by apply Complex.ext <;> simp
  obtain ⟨i, z, hz, hz1, hz2, hzx⟩ : ∃ i, ∃ z ∈ Dm, z.re ∈ Icc (0 : ℝ) 1 ∧
      z.im ∈ Icc (0 : ℝ) 1 ∧ Q.J i z = F (⟨0, y⟩ + t₀) :=
    (Q.surj _).resolve_left fun h => hy t₀ (by rw [← hpt]; exact h)
  have hline : ContinuousAt (fun t : ℝ => z + t • v) 0 := by fun_prop
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (hline.preimage_mem_nhds
    (isOpen_dm.mem_nhds (by simpa using hz)))
  have hE : EqOn (fun t : ℝ => F (⟨0, y⟩ + (t₀ + t : ℝ))) (fun t : ℝ => Q.J i (z + t • v))
      (ball 0 r) := by
    refine Sol.eqOn' (𝓛 := 𝓛) (convex_ball (0 : ℝ) r).isPreconnected
      (Φ := fun t : ℝ => (⟨0, y⟩ + (t₀ + t : ℝ)) * v) (Φ₂ := fun t : ℝ => z + t • v)
      ((⟨0, y⟩ + t₀) * v - z) (fun t ht => ?_) (fun t ht => ?_) (fun t => ?_)
      (mem_ball_self hr) (by simpa using hzx.symm)
    · exact Sol.comp (g := fun t : ℝ => (⟨0, y⟩ + (t₀ + t : ℝ) : ℂ)) (t' := t)
        (hF.sol _ (by rw [hpt]; exact hy1) (by rw [hpt]; exact hy2)) (by fun_prop)
    · exact Sol.comp (g := fun t : ℝ => z + t • v) (t' := t) (Q.sol i _ (hb ht)) (by fun_prop)
    · simp only [Complex.real_smul]; push_cast; ring
  have h1 := Q.geoAt K (γ := fun t => γ (t₀ + t)) (v := v) hz ⟨hz1, hz2⟩ (i := i) (by
    filter_upwards [ball_mem_nhds (0 : ℝ) hr] with t ht
    exact (Q.homeo.apply_symm_apply _).trans (hE ht))
  have h2 := GeoAt.shift (t := t₀) (a := -t₀) (γ := fun t => γ (t₀ + t))
    (by rwa [add_neg_cancel])
  rw [one_smul] at h2
  refine h2.congr (Eventually.of_forall fun t => ?_)
  show γ t = γ (t₀ + (t + -t₀)); congr 1; ring

include Q in
/-- **strips of closed geodesics are not zero in `H₁(S; 𝔽_p)`** (tex 6133), for a square-tiled
structure: on some line of the strip some homomorphism is not zero -/
theorem exists_ne_of_strip [PathConnectedSpace S₀] [Nonempty (Fin m)] {p : ℕ} [Fact p.Prime]
    {v : ℂ} (hv : v ≠ 0) {F : ℂ → S₀} {h : ℝ} (h0 : 0 < h) (hF : Str 𝓛 v F (-h) h)
    (hon : ∀ z : ℂ, -h < z.im → z.im < h → Once F z) (x₀ : S₀) :
    ∃ (y : ℂ) (g : C(ℝ, S₀)) (χ : Hm x₀ p), -h < y.im ∧ y.im < h ∧ (∀ t : ℝ, g t = F (y + t)) ∧
      along g χ 0 1 ≠ 0 := by
  classical
  -- a line that avoids the vertices
  obtain ⟨y, hy1, hy2, hy⟩ : ∃ y : ℝ, -h < y ∧ y < h ∧ ∀ t : ℝ, F (⟨t, y⟩ : ℂ) ∉ range Q.vx := by
    by_contra hcon
    push Not at hcon
    choose! t ht using hcon
    have hinf : (Ioo (-h) h).Infinite := Ioo_infinite (by linarith)
    refine hinf ((finite_range Q.vx).of_injOn (f := fun y => F (⟨t y, y⟩ : ℂ))
      (fun y hy => ht y hy.1 hy.2) fun y hy y' hy' e => ?_)
    obtain ⟨k, hk⟩ := hF.injective (range_nonempty p₀) hv hon (z := ⟨t y, y⟩) (z' := ⟨t y', y'⟩)
      hy.1 hy.2 hy'.1 hy'.2 e
    have := congrArg Complex.im hk
    simpa using this.symm
  obtain ⟨n, p₁, κ₁, K⟩ := Q.exists_marks
  let γ : ℝ → Q.geo.Space := fun t => Q.homeo.symm (F (⟨0, y⟩ + t))
  have hpt : ∀ t : ℝ, (⟨0, y⟩ + t : ℂ) = ⟨t, y⟩ := fun t => by apply Complex.ext <;> simp
  have hgeo : Sat18.IsGeo K.ts γ v := Q.isGeo_line K hF hy1 hy2 hy
  let q : ClosedGeo K.ts :=
    { γ := γ
      c := v
      ne := hv
      geo := hgeo
      least := by
        refine ⟨⟨one_pos, fun t => ?_⟩, fun T hT => ?_⟩
        · refine congrArg Q.homeo.symm ?_
          rw [Complex.ofReal_add, Complex.ofReal_one, ← add_assoc]
          exact hF.per _ (by rw [hpt]; exact hy1) (by rw [hpt]; exact hy2)
        · by_contra hlt
          refine hon ⟨0, y⟩ hy1 hy2 T ⟨hT.1, not_le.1 hlt⟩ ?_
          have h1 := Q.homeo.symm.injective (hT.2 0)
          simpa using h1 }
  have : ∀ i, ContractibleSpace (closure (Q.S.poly.piece i)) := fun i =>
    (Q.S.convex_poly i).closure.contractibleSpace (Q.S.nonempty_poly i).closure
  obtain ⟨χ, hχ⟩ := exists_ne_of_closedGeo (p := p) Q.S.convex_poly Q.homeo K Q.S.isPolygonal_poly
    q x₀
  refine ⟨⟨0, y⟩, _, χ, hy1, hy2, fun t => ?_, hχ⟩
  exact Q.homeo.apply_symm_apply _

end Tile

end Sat20
end RationalBilliards
