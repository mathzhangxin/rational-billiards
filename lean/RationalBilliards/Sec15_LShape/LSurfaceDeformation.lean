/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C25_Components
import RationalBilliards.Strata.C04_SmallDifference

/-!
# Changing the sides of an L-shaped surface

`D`, `D'` are two L-shaped surfaces (`PolySystem.Dims`: three rectangles with opposite sides
glued, one double zero), with nearly the same sides.

* `stretch`: a smooth map of the rectangles of `D` onto those of `D'` that is a translation near
  the sides;
* `Dims.exists_map`: these maps fit together to a homeomorphism of the surfaces;
* **`Dims.exists_iso`**: a structure on the surface of `D` whose form is that of the L plus
  `Σ v_a θ_a`, `θ_a` the four dual forms and `v` the change of the sides, is isomorphic to the L
  with the sides of `D'`.

So in the period coordinates of `H(2)` at the L the surfaces with nearby sides are the points whose
coordinates are the sides.  No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat18 PolySystem

/-! ### Stretching an interval -/

/-- (D) the interval `[0, w]` onto `[0, w']`, a translation near the ends -/
noncomputable def stretch (w w' x : ℝ) : ℝ := x + (w' - w) * bmp (x / w)

lemma exists_lip : ∃ K : ℝ, 0 < K ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    |bmp s - bmp t| ≤ K * |s - t| := by
  obtain ⟨K, hK⟩ := contDiff_bmp.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (0 : ℝ) 1) isCompact_Icc
  refine ⟨K + 1, by positivity, fun s hs t ht => ?_⟩
  have h := hK.dist_le_mul s hs t ht
  rw [Real.dist_eq, Real.dist_eq] at h
  nlinarith [abs_nonneg (s - t)]

/-- (D) a bound of the slope of the step -/
noncomputable def lip : ℝ := exists_lip.choose

lemma lip_pos : 0 < lip := exists_lip.choose_spec.1
lemma lip_le {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |bmp s - bmp t| ≤ lip * |s - t| := exists_lip.choose_spec.2 s hs t ht

lemma stretch_zero (w w' : ℝ) : stretch w w' 0 = 0 := by
  rw [stretch, zero_div, bmp_zero (by norm_num)]; ring

lemma stretch_self {w : ℝ} (hw : 0 < w) (w' : ℝ) : stretch w w' w = w' := by
  rw [stretch, div_self hw.ne', bmp_one (by norm_num)]; ring

lemma continuous_stretch (w w' : ℝ) : Continuous (stretch w w') :=
  continuous_id.add (continuous_const.mul
    (contDiff_bmp.continuous.comp (continuous_id.div_const w)))

lemma stretch_strictMonoOn {w w' : ℝ} (hw : 0 < w) (h : |w' - w| * lip < w) :
    StrictMonoOn (stretch w w') (Icc 0 w) := by
  intro x hx y hy hxy
  have h1 : x / w ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx.1 hw.le, (div_le_one hw).2 hx.2⟩
  have h2 : y / w ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hy.1 hw.le, (div_le_one hw).2 hy.2⟩
  have h3 := lip_le h2 h1
  have h4 : |y / w - x / w| = (y - x) / w := by
    rw [← sub_div, abs_of_pos (div_pos (sub_pos.2 hxy) hw)]
  rw [h4] at h3
  have h5 : |(w' - w) * (bmp (y / w) - bmp (x / w))| < y - x := by
    rw [abs_mul]
    calc |w' - w| * |bmp (y / w) - bmp (x / w)| ≤ |w' - w| * (lip * ((y - x) / w)) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = (|w' - w| * lip) * ((y - x) / w) := by ring
      _ < w * ((y - x) / w) := mul_lt_mul_of_pos_right h (div_pos (sub_pos.2 hxy) hw)
      _ = y - x := by field_simp
  have h6 := neg_abs_le ((w' - w) * (bmp (y / w) - bmp (x / w)))
  change x + _ < y + _
  linarith

lemma stretch_bij {w w' : ℝ} (hw : 0 < w) (h : |w' - w| * lip < w) :
    BijOn (stretch w w') (Icc 0 w) (Icc 0 w') := by
  have hm := stretch_strictMonoOn hw h
  have h0 : (0 : ℝ) ∈ Icc 0 w := ⟨le_rfl, hw.le⟩
  have h1 : w ∈ Icc 0 w := ⟨hw.le, le_rfl⟩
  refine ⟨fun x hx => ⟨?_, ?_⟩, hm.injOn, ?_⟩
  · rw [← stretch_zero w w']; exact hm.monotoneOn h0 hx hx.1
  · conv_rhs => rw [← stretch_self hw w']
    exact hm.monotoneOn hx h1 hx.2
  · have h2 := intermediate_value_Icc hw.le (continuous_stretch w w').continuousOn
    rwa [stretch_zero, stretch_self hw] at h2

end Sat19

namespace PolySystem.Dims

open Sec13 Sat12Com Sat13 Sat18 Sat19 Three

variable (D D' : Dims)

/-- (D) the sides of `D'` are near those of `D` -/
def NearSides : Prop := ∀ i, |D'.wd i - D.wd i| * lip < D.wd i ∧ |D'.hg i - D.hg i| * lip < D.hg i

/-- (D) the map of the rectangles -/
noncomputable def psi (i : Fin 3) (z : ℂ) : ℂ :=
  ⟨stretch (D.wd i) (D'.wd i) z.re, stretch (D.hg i) (D'.hg i) z.im⟩

variable {D D'}

lemma continuous_psi (i : Fin 3) : Continuous (D.psi D' i) := by
  have h : D.psi D' i = fun z => Complex.equivRealProdCLM.symm
      (stretch (D.wd i) (D'.wd i) z.re, stretch (D.hg i) (D'.hg i) z.im) := by
    funext z; exact Complex.ext (by simp [psi]) (by simp [psi])
  rw [h]
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (((continuous_stretch _ _).comp Complex.continuous_re).prodMk
      ((continuous_stretch _ _).comp Complex.continuous_im))

lemma mem_cl {i : Fin 3} {z : ℂ} : z ∈ closure (D.surf.piece i) ↔
    z.re ∈ Icc 0 (D.wd i) ∧ z.im ∈ Icc 0 (D.hg i) := by
  rw [cl_piece, Complex.mem_reProdIm]

lemma psi_bij (h : D.NearSides D') (i : Fin 3) :
    BijOn (D.psi D' i) (closure (D.surf.piece i)) (closure (D'.surf.piece i)) := by
  have h1 := stretch_bij (D.wd_pos i) (h i).1
  have h2 := stretch_bij (D.hg_pos i) (h i).2
  refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, fun z hz => ?_⟩
  · rw [mem_cl] at hz ⊢
    exact ⟨h1.mapsTo hz.1, h2.mapsTo hz.2⟩
  · rw [mem_cl] at hz hw
    exact Complex.ext (h1.injOn hz.1 hw.1 (congrArg Complex.re e))
      (h2.injOn hz.2 hw.2 (congrArg Complex.im e))
  · rw [mem_cl] at hz
    obtain ⟨x, hx, hx'⟩ := h1.surjOn hz.1
    obtain ⟨y, hy, hy'⟩ := h2.surjOn hz.2
    exact ⟨⟨x, y⟩, mem_cl.2 ⟨hx, hy⟩, Complex.ext hx' hy'⟩

/-- (D) the condition for a point of a closed rectangle to lie on a side: bottom, right, top,
left -/
def OnSide (D : Dims) (i : Fin 3) (k : Fin 4) (z : ℂ) : Prop :=
  (![z.im = 0, z.re = D.wd i, z.im = D.hg i, z.re = 0] : Fin 4 → Prop) k

lemma mem_onSide {i : Fin 3} {k : Fin 4} {z : ℂ} :
    z ∈ segment ℝ (D.s i k).1 (D.s i k).2 ↔ z ∈ closure (D.surf.piece i) ∧ D.OnSide i k z := by
  have hw := D.wd_pos i
  have hh := D.hg_pos i
  rw [mem_cl]
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    obtain rfl : s = 1 - t := by linarith
    have p1 := mul_nonneg ht hw.le
    have p2 := mul_nonneg hs hw.le
    have p3 := mul_nonneg ht hh.le
    have p4 := mul_nonneg hs hh.le
    fin_cases k <;> simp [Dims.s, OnSide]
    all_goals repeat' apply And.intro
    all_goals nlinarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    fin_cases k
    · have h3 : z.im = 0 := h3
      refine ⟨1 - z.re / D.wd i, z.re / D.wd i, sub_nonneg.2 ((div_le_one hw).2 h1.2),
        div_nonneg h1.1 hw.le, by ring, Complex.ext ?_ ?_⟩ <;> simp [Dims.s, h3, hw.ne']
    · have h3 : z.re = D.wd i := h3
      refine ⟨1 - z.im / D.hg i, z.im / D.hg i, sub_nonneg.2 ((div_le_one hh).2 h2.2),
        div_nonneg h2.1 hh.le, by ring, Complex.ext ?_ ?_⟩ <;> simp [Dims.s, h3, hh.ne']
      ring
    · have h3 : z.im = D.hg i := h3
      refine ⟨z.re / D.wd i, 1 - z.re / D.wd i, div_nonneg h1.1 hw.le,
        sub_nonneg.2 ((div_le_one hw).2 h1.2), by ring, Complex.ext ?_ ?_⟩ <;>
        simp [Dims.s, h3, hw.ne']
      ring
    · have h3 : z.re = 0 := h3
      refine ⟨z.im / D.hg i, 1 - z.im / D.hg i, div_nonneg h2.1 hh.le,
        sub_nonneg.2 ((div_le_one hh).2 h2.2), by ring, Complex.ext ?_ ?_⟩ <;>
        simp [Dims.s, h3, hh.ne']

lemma onSide_psi (h : D.NearSides D') {i : Fin 3} {k : Fin 4} {z : ℂ}
    (hz : z ∈ closure (D.surf.piece i)) : D'.OnSide i k (D.psi D' i z) ↔ D.OnSide i k z := by
  rw [mem_cl] at hz
  have hw := D.wd_pos i
  have hh := D.hg_pos i
  have i1 := (stretch_bij hw (h i).1).injOn
  have i2 := (stretch_bij hh (h i).2).injOn
  fin_cases k
  · change stretch _ _ z.im = 0 ↔ z.im = 0
    refine ⟨fun e => ?_, fun e => by rw [e, stretch_zero]⟩
    exact i2 hz.2 ⟨le_rfl, hh.le⟩ (e.trans (stretch_zero _ _).symm)
  · change stretch _ _ z.re = D'.wd i ↔ z.re = D.wd i
    refine ⟨fun e => ?_, fun e => by rw [e, stretch_self hw]⟩
    exact i1 hz.1 ⟨hw.le, le_rfl⟩ (e.trans (stretch_self hw _).symm)
  · change stretch _ _ z.im = D'.hg i ↔ z.im = D.hg i
    refine ⟨fun e => ?_, fun e => by rw [e, stretch_self hh]⟩
    exact i2 hz.2 ⟨hh.le, le_rfl⟩ (e.trans (stretch_self hh _).symm)
  · change stretch _ _ z.re = 0 ↔ z.re = 0
    refine ⟨fun e => ?_, fun e => by rw [e, stretch_zero]⟩
    exact i1 hz.1 ⟨le_rfl, hw.le⟩ (e.trans (stretch_zero _ _).symm)

/-- across a side the maps differ by the shifts -/
lemma psi_shift {i : Fin 3} {k : Fin 4} {z : ℂ} (hz : D.OnSide i k z) :
    D.psi D' (nx i k) (z + D.shd i k) = D.psi D' i z + D'.shd i k := by
  have hw := D.wd_pos i
  have hh := D.hg_pos i
  have hw' := D.wd_pos (nx i k)
  have hh' := D.hg_pos (nx i k)
  fin_cases k
  · have hz : z.im = 0 := hz
    change 0 < D.hg (nx i 0) at hh'
    refine Complex.ext ?_ ?_
    · change stretch (D.wd (nx i 0)) (D'.wd (nx i 0)) (z.re + 0) = stretch _ _ z.re + 0
      rw [(D.wd_nx i).1, (D'.wd_nx i).1, add_zero, add_zero]
    · change stretch (D.hg (nx i 0)) (D'.hg (nx i 0)) (z.im + D.hg (nx i 0)) =
        stretch _ _ z.im + D'.hg (nx i 0)
      rw [hz, stretch_zero, zero_add, zero_add, stretch_self hh']
  · have hz : z.re = D.wd i := hz
    refine Complex.ext ?_ ?_
    · change stretch (D.wd (nx i 1)) (D'.wd (nx i 1)) (z.re + -D.wd i) = stretch _ _ z.re + -D'.wd i
      rw [hz, stretch_self hw, add_neg_cancel, add_neg_cancel, stretch_zero]
    · change stretch (D.hg (nx i 1)) (D'.hg (nx i 1)) (z.im + 0) = stretch _ _ z.im + 0
      rw [(D.hg_nx i).1, (D'.hg_nx i).1, add_zero, add_zero]
  · have hz : z.im = D.hg i := hz
    refine Complex.ext ?_ ?_
    · change stretch (D.wd (nx i 2)) (D'.wd (nx i 2)) (z.re + 0) = stretch _ _ z.re + 0
      rw [(D.wd_nx i).2, (D'.wd_nx i).2, add_zero, add_zero]
    · change stretch (D.hg (nx i 2)) (D'.hg (nx i 2)) (z.im + -D.hg i) = stretch _ _ z.im + -D'.hg i
      rw [hz, stretch_self hh, add_neg_cancel, add_neg_cancel, stretch_zero]
  · have hz : z.re = 0 := hz
    change 0 < D.wd (nx i 3) at hw'
    refine Complex.ext ?_ ?_
    · change stretch (D.wd (nx i 3)) (D'.wd (nx i 3)) (z.re + D.wd (nx i 3)) =
        stretch _ _ z.re + D'.wd (nx i 3)
      rw [hz, stretch_zero, zero_add, zero_add, stretch_self hw']
    · change stretch (D.hg (nx i 3)) (D'.hg (nx i 3)) (z.im + 0) = stretch _ _ z.im + 0
      rw [(D.hg_nx i).2, (D'.hg_nx i).2, add_zero, add_zero]

/-! ### The homeomorphism -/

/-- (D) the map of the disjoint union of the rectangles -/
noncomputable def psiPt (h : D.NearSides D') (p : Sat18.Pt D.surf) : Sat18.Pt D'.surf :=
  ⟨p.1, D.psi D' p.1 p.2.1, (psi_bij h p.1).mapsTo p.2.2⟩

lemma continuous_psiPt (h : D.NearSides D') : Continuous (psiPt h) :=
  continuous_sigma fun i => by
    have h1 : Continuous fun z : closure (D.surf.piece i) =>
        (⟨D.psi D' i z, (psi_bij h i).mapsTo z.2⟩ : closure (D'.surf.piece i)) :=
      ((continuous_psi i).comp continuous_subtypeVal).subtype_mk _
    exact (continuous_sigmaMk (σ := fun i => closure (D'.surf.piece i))).comp h1

lemma psiPt_bij (h : D.NearSides D') : Function.Bijective (psiPt h) := by
  constructor
  · rintro ⟨i, z, hz⟩ ⟨j, w, hw⟩ e
    have e1 := congrArg pv e
    obtain ⟨h1, h2⟩ := Prod.mk.inj e1
    obtain rfl : i = j := h1
    obtain rfl : z = w := (psi_bij h i).injOn hz hw h2
    rfl
  · rintro ⟨i, z, hz⟩
    obtain ⟨w, hw, rfl⟩ := (psi_bij h i).surjOn hz
    exact ⟨⟨i, w, hw⟩, rfl⟩

lemma gstep_psi (h : D.NearSides D') {p q : Sat18.Pt D.surf} :
    GStep D'.surf (pv (psiPt h p)) (pv (psiPt h q)) ↔ GStep D.surf (pv p) (pv q) := by
  obtain ⟨i, z, hz⟩ := p
  obtain ⟨j, w, hw⟩ := q
  constructor
  · rintro ⟨e, he, hb, hq⟩
    obtain ⟨k, hk⟩ := D'.mem_sides.1 he
    have hk : D'.s i k = e := hk
    subst hk
    have h1 := (onSide_psi h hz).1 (mem_onSide.1 hb).2
    have h2 := mem_onSide.2 ⟨hz, h1⟩
    refine ⟨_, D.s_mem i k, h2, ?_⟩
    change (j, D.psi D' j w) = (D'.surf.next i (D'.s i k), D.psi D' i z +
      D'.surf.shift i (D'.s i k)) at hq
    change (j, w) = (D.surf.next i (D.s i k), z + D.surf.shift i (D.s i k))
    rw [next_s, shift_s] at hq ⊢
    obtain ⟨rfl, hq⟩ := Prod.mk.inj hq
    rw [← psi_shift h1] at hq
    have h3 : z + D.shd i k ∈ closure (D.surf.piece (nx i k)) := by
      have := frontier_subset_closure (D.geoSys.side_mem_closure
        (D.geoSys.surf.glued_mem i _ (D.s_mem i k)) (add_mem_segment_glue h2))
      rwa [next_s, shift_s] at this
    rw [(psi_bij h _).injOn hw h3 hq]
  · rintro ⟨e, he, hb, hq⟩
    obtain ⟨k, hk⟩ := D.mem_sides.1 he
    have hk : D.s i k = e := hk
    subst hk
    have h1 : D.OnSide i k z := (mem_onSide.1 hb).2
    refine ⟨_, D'.s_mem i k, mem_onSide.2 ⟨(psi_bij h i).mapsTo hz, (onSide_psi h hz).2 h1⟩, ?_⟩
    change (j, w) = (D.surf.next i (D.s i k), z + D.surf.shift i (D.s i k)) at hq
    change (j, D.psi D' j w) = (D'.surf.next i (D'.s i k), D.psi D' i z +
      D'.surf.shift i (D'.s i k))
    rw [next_s, shift_s] at hq ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    rw [psi_shift h1]

/-- **the homeomorphism of the surfaces** that is `psi` on the rectangles -/
theorem exists_map (h : D.NearSides D') : ∃ f : D.Sf ≃ₜ D'.Sf, ∀ i, ∀ z ∈ closure (D.surf.piece i),
    f (Jm D.geoSys D.zero i z) = Jm D'.geoSys D'.zero i (D.psi D' i z) := by
  let e : Sat18.Pt D.surf ≃ Sat18.Pt D'.surf := Equiv.ofBijective _ (psiPt_bij h)
  let F : D.Sf → D'.Sf := Quot.lift (fun p => (prj (psiPt h p) : Surf D'.surf))
    fun p q hpq => mk_eq_of_gstep ((gstep_psi h).2 hpq)
  let G : D'.Sf → D.Sf := Quot.lift (fun p => (prj (e.symm p) : Surf D.surf)) fun p q hpq => by
    refine mk_eq_of_gstep ((gstep_psi h).1 ?_)
    have h1 : ∀ p, psiPt h (e.symm p) = p := e.apply_symm_apply
    rw [h1, h1]; exact hpq
  have hF : Continuous F := continuous_quot_lift _ (continuous_mk.comp (continuous_psiPt h))
  have hGF : ∀ x, G (F x) = x := fun x => by
    obtain ⟨p, rfl⟩ := mk_surjective (S := D.surf) x
    exact congrArg prj (e.symm_apply_apply p)
  have hFG : ∀ x, F (G x) = x := fun x => by
    obtain ⟨p, rfl⟩ := mk_surjective (S := D'.surf) x
    exact congrArg prj (e.apply_symm_apply p)
  let E : D.Sf ≃ D'.Sf := ⟨F, G, hGF, hFG⟩
  refine ⟨hF.homeoOfEquivCompactToT2 (f := E), fun i z hz => ?_⟩
  rw [jm_eq hz, jm_eq ((psi_bij h i).mapsTo hz)]
  rfl

/-! ### The structures -/

/-- the natural coordinate of the L at a regular point is the difference of the positions -/
lemma nat_near {𝓛 : FlatLoc D.Sf (range D.zero)} (h𝓛 : IsNatural D.trans 𝓛) {x : D.Sf}
    (hx : x ∉ range D.zero) {i : Fin 3} {z : ℂ} (hz : z ∈ closure (D.surf.piece i))
    (hzx : Jm D.geoSys D.zero i z = x) :
    ∀ᶠ w in 𝓝 z, w ∈ closure (D.surf.piece i) → 𝓛.c x (Jm D.geoSys D.zero i w) = w - z := by
  have hF := D.geoSys.flatChart_side D.zero_spec.1 D.zero_order.1 D.zero_order.2 hx
  have h1 : ∀ᶠ y in 𝓝 x, HD (D.geoSys.sideFlat D.zero x) (cv D.trans y) y := by
    filter_upwards [(D.geoSys.sideFlat D.zero x).open_source.mem_nhds
      (D.geoSys.mem_sideFlat hx)] with y hy
    exact isPrimAt_iff.1 (hF.prim y hy)
  have h2 := const_of_hd (hd_flat h𝓛 hx) h1
  have hor : D.geoSys.order x = 1 := D.geoSys.order_eq_one fun a ha h5 =>
    hx (D.zero_spec.2 ▸ (⟨a, ha, h5⟩ : x ∈ D.geoSys.corners))
  have hzx' := hzx
  rw [jm_eq hz] at hzx'
  have h3 := D.geoSys.sideFlat_near hx hor hz hzx'
  have h0 : D.geoSys.sideFlat D.zero x x = 0 := by
    have := (h3.self_of_nhds hz).2
    rwa [hzx', sub_self] at this
  have h5 : Tendsto (Jm D.geoSys D.zero i) (𝓝[closure (D.surf.piece i)] z) (𝓝 x) := by
    have := (jm_cont (H := D.geoSys) (p₀ := D.zero) i) z hz
    rwa [ContinuousWithinAt, hzx] at this
  filter_upwards [eventually_nhdsWithin_iff.1 (h5.eventually h2), h3] with w a1 a2 hw
  have a3 := a1 hw
  rw [𝓛.c_self, h0, jm_eq hw, (a2 hw).2] at a3
  rw [jm_eq hw]
  linear_combination a3

variable (D D') in
/-- (D) the change of the periods: the widths, and the heights downwards -/
noncomputable def dv : Fin (abelianPeriodDim 2 1) → ℂ :=
  (![((D'.a₀ - D.a₀ : ℝ) : ℂ), ((D'.a₁ - D.a₁ : ℝ) : ℂ), -((D'.b₀ - D.b₀ : ℝ) : ℂ) * Complex.I,
    -((D'.b₁ - D.b₁ : ℝ) : ℂ) * Complex.I] : Fin 4 → ℂ)

/-- the primitives of the dual forms give the map of the rectangles -/
lemma psi_eq (i : Fin 3) (z : ℂ) : D.psi D' i z =
    z + ∑ a : Fin 4, (D.dv D' : Fin 4 → ℂ) a * D.qf (Ad a) (Bd a) i z := by
  rw [Fin.sum_univ_four]
  fin_cases i <;> refine Complex.ext ?_ ?_ <;>
    simp [psi, stretch, dv, qf, Ad, Bd, Dims.wd, Dims.hg] <;> ring

lemma the_spec : ∀ a i, ∀ w ∈ Vc D.surf i, ∀ w' ∈ Vc D.surf i,
      fP (D.the a) (fun t => Jm D.geoSys D.zero i (Sat19.sg w w' t)) =
        D.qf (Ad a) (Bd a) i w' - D.qf (Ad a) (Bd a) i w :=
  D.exists_coord'.choose_spec.choose_spec.2

/-- near a point that is not a vertex the closed rectangle has no vertex -/
lemma ev_vc {i : Fin 3} {z : ℂ} (hz : z ∈ Vc D.surf i) :
    ∀ᶠ w in 𝓝 z, w ∈ closure (D.surf.piece i) → w ∈ Vc D.surf i := by
  have h1 : ({w | Cn D.surf i w} : Set ℂ).Finite := by
    refine (((D.surf.sides i).finite_toSet.image Prod.fst).union
      ((D.surf.sides i).finite_toSet.image Prod.snd)).subset ?_
    rintro w ⟨e, he, rfl | rfl⟩
    · exact Or.inl ⟨e, he, rfl⟩
    · exact Or.inr ⟨e, he, rfl⟩
  have h2 : z ∉ {w | Cn D.surf i w} := by
    rintro ⟨e, he, h | h⟩
    · exact (hz.2 e he).1 h
    · exact (hz.2 e he).2 h
  filter_upwards [h1.isClosed.isOpen_compl.mem_nhds h2] with w a b
  exact (mem_vc_or b).resolve_right a

lemma hd_sum {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S] (s : Finset ι) {f : ι → S → ℂ}
    {L : ι → ℂ →L[ℝ] ℂ} {x : S} (h : ∀ a ∈ s, HD (f a) (L a) x) :
    HD (fun y => ∑ a ∈ s, f a y) (∑ a ∈ s, L a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HD.const 0 x
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- the natural coordinate of the changed structure is the map of the rectangles -/
lemma nat_near' {c : TranslationStructure D.Sf D.zero k2}
    (hc : cv c = cv D.trans + Sec13.lin D.the (D.dv D'))
    {𝓛 : FlatLoc D.Sf (range D.zero)} (h𝓛 : IsNatural c 𝓛) {x : D.Sf}
    (hx : x ∉ range D.zero) {i : Fin 3} {z : ℂ} (hz : z ∈ closure (D.surf.piece i))
    (hzx : Jm D.geoSys D.zero i z = x) :
    ∀ᶠ w in 𝓝 z, w ∈ closure (D.surf.piece i) →
      𝓛.c x (Jm D.geoSys D.zero i w) = D.psi D' i w - D.psi D' i z := by
  obtain ⟨𝓛₀, h𝓛₀⟩ := exists_natural D.trans
  have hcl : ∀ a, IsCl (D.the a) := fun a => (D.coord_gam.dual.1 a).1
  choose g hg hgp using fun a => hcl a x
  have h1 : ∀ᶠ y in 𝓝 x, HD (fun y => 𝓛₀.c x y + ∑ a, D.dv D' a * g a y) (cv c y) y := by
    filter_upwards [hd_flat h𝓛₀ hx, eventually_all.2 hgp] with y a1 a2
    have a4 := hd_sum Finset.univ (f := fun a y => D.dv D' a * g a y)
      (L := fun a => D.dv D' a • D.the a y) (x := y)
      fun a _ => (a2 a).const_smul (D.dv D' a)
    have a5 : Sec13.lin D.the (D.dv D') y = ∑ a, D.dv D' a • D.the a y := by
      rw [Sec13.lin, Finset.sum_apply]; rfl
    rw [hc, Pi.add_apply, a5]
    exact a1.add a4
  have h2 := const_of_hd (hd_flat h𝓛 hx) h1
  have hzV : z ∈ Vc D.surf i := D.one.vc_of hz (by rw [hzx]; exact hx)
  have h3 : ∀ᶠ w in 𝓝[Vc D.surf i] z, ∀ a, D.qf (Ad a) (Bd a) i w - D.qf (Ad a) (Bd a) i z =
      g a (Jm D.geoSys D.zero i w) - g a x := eventually_all.2 fun a => by
    have h4 := (D.one.good i).near (hcl a) hzV (f := g a) (by rw [hzx]; exact hgp a)
    filter_upwards [h4, self_mem_nhdsWithin] with w b1 b2
    rw [the_spec a i z hzV w b2, hzx] at b1
    exact b1
  have h5 : Tendsto (Jm D.geoSys D.zero i) (𝓝[closure (D.surf.piece i)] z) (𝓝 x) := by
    have := (jm_cont (H := D.geoSys) (p₀ := D.zero) i) z hz
    rwa [ContinuousWithinAt, hzx] at this
  filter_upwards [eventually_nhdsWithin_iff.1 (h5.eventually h2), eventually_nhdsWithin_iff.1 h3,
    ev_vc hzV, nat_near h𝓛₀ hx hz hzx] with w b1 b2 b3 b4 hw
  have b5 := b1 hw
  have b6 := b2 (b3 hw)
  rw [𝓛.c_self, 𝓛₀.c_self, b4 hw] at b5
  rw [psi_eq, psi_eq]
  have b7 : ∑ a, D.dv D' a * g a (Jm D.geoSys D.zero i w) - ∑ a, D.dv D' a * g a x =
      ∑ a : Fin 4, (D.dv D' : Fin 4 → ℂ) a * D.qf (Ad a) (Bd a) i w -
        ∑ a : Fin 4, (D.dv D' : Fin 4 → ℂ) a * D.qf (Ad a) (Bd a) i z := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_sub, ← mul_sub, ← b6 a]
  linear_combination b5 + b7

/-- a map between two surfaces with the right flat coordinate is `C¹` and pulls the form back -/
lemma c1_of_dev₂ {S T : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S]
    [TopologicalSpace T] [T2Space T] [CompactSpace T] [ConnectedSpace T]
    [ChartedSpace ℂ T] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T] {m m' : ℕ}
    {p₀ : Fin m → S} {q₀ : Fin m' → T} {κ : Fin m → ℕ} {κ' : Fin m' → ℕ}
    {b : TranslationStructure S p₀ κ} {c : TranslationStructure T q₀ κ'}
    {𝓛 : FlatLoc S (range p₀)} {𝓛' : FlatLoc T (range q₀)}
    (h𝓛 : IsNatural b 𝓛) (h𝓛' : IsNatural c 𝓛')
    {f : S → T} {x : S} (hx : x ∉ range p₀) (hfx : f x ∉ range q₀) (hc : ContinuousAt f x)
    (hd : ∀ᶠ y in 𝓝 x, 𝓛'.c (f x) (f y) = 𝓛.c x y) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x ∧ pul f (cv c) x = cv b x := by
  have h1 : f =ᶠ[𝓝 x] fun y => (𝓛'.c (f x)).symm (𝓛.c x y) := by
    filter_upwards [hd, hc.eventually ((𝓛'.c (f x)).open_source.mem_nhds (𝓛'.mem _))] with y b1 b2
    rw [← b1, (𝓛'.c (f x)).left_inv b2]
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x := by
    refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
    refine ContMDiffAt.comp (g := (𝓛'.c (f x)).symm) (f := 𝓛.c x) x ?_ (c1_flat h𝓛 x).1
    rw [𝓛.c_self]; exact (c1_flat h𝓛' (f x)).2
  refine ⟨h3, ?_⟩
  have h4 := (hd_flat h𝓛' hfx).self_of_nhds.comp (HD.of_contMDiffAt h3)
  exact h4.unique ((hd_flat h𝓛 hx).self_of_nhds.congr hd)

/-- **the L with other sides**: the structure on the surface of `D` with the form of the L plus the
combination of the dual forms given by the change of the sides is the L with the sides of `D'` -/
theorem exists_iso (h : D.NearSides D') {c : TranslationStructure D.Sf D.zero k2}
    (hc : cv c = cv D.trans + Sec13.lin D.the (D.dv D')) :
    ∃ f : D.Sf ≃ₜ D'.Sf, (∀ i, f (D.zero i) = D'.zero i) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f (range D.zero)ᶜ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f.symm (range D'.zero)ᶜ ∧
      ∀ x, x ∉ range D.zero → ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
        D'.trans.complexCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = c.complexCovector x v := by
  obtain ⟨f, hf⟩ := exists_map h
  obtain ⟨𝓛, h𝓛⟩ := exists_natural c
  obtain ⟨𝓛', h𝓛'⟩ := exists_natural D'.trans
  have hz : ∀ i, f (D.zero i) = D'.zero i := fun i => by
    rw [Subsingleton.elim i 0]
    have c1 : Cn D.surf 0 0 := D.cn_iff.2 ⟨Or.inl rfl, Or.inl rfl⟩
    have c2 : Cn D'.surf 0 (D.psi D' 0 0) := D'.cn_iff.2
      ⟨Or.inl (stretch_zero _ _), Or.inl (stretch_zero _ _)⟩
    rw [← D.one.jm_cn c1, hf 0 0 (c1.mem D.geoSys), D'.one.jm_cn c2]
  have hreg : ∀ x, x ∉ range D.zero → f x ∉ range D'.zero := by
    rintro x hx ⟨i, hi⟩
    exact hx ⟨i, f.injective ((hz i).trans hi)⟩
  have hdev : ∀ x, x ∉ range D.zero → ∀ᶠ y in 𝓝 x, 𝓛'.c (f x) (f y) = 𝓛.c x y := fun x hx => by
    have h1 := ev_rep (H := D.geoSys) (p₀ := D.zero) x
      (P := fun i w => 𝓛'.c (f x) (f (Jm D.geoSys D.zero i w)) = 𝓛.c x (Jm D.geoSys D.zero i w))
      fun i z hz hzx => by
        have a1 := nat_near' hc h𝓛 hx hz hzx
        have a2 := nat_near h𝓛' (hreg x hx) ((psi_bij h i).mapsTo hz) (by rw [← hf i z hz, hzx])
        filter_upwards [a1, (continuous_psi i).continuousAt.eventually a2] with w b1 b2 hw
        rw [b1 hw, hf i w hw, b2 ((psi_bij h i).mapsTo hw)]
    filter_upwards [h1] with y hy
    obtain ⟨i, w, hw, rfl⟩ := jm_surj (H := D.geoSys) (p₀ := D.zero) y
    exact hy i w hw rfl
  have h1 := fun x (hx : x ∉ range D.zero) =>
    c1_of_dev₂ h𝓛 h𝓛' hx (hreg x hx) f.continuous.continuousAt (hdev x hx)
  refine ⟨f, hz, fun x hx => (h1 x hx).1.contMDiffWithinAt, fun z hzn => ?_, fun x hx v => ?_⟩
  · have hx : f.symm z ∉ range D.zero := by
      rintro ⟨i, hi⟩
      exact hzn ⟨i, by rw [← f.apply_symm_apply z, ← hi, hz]⟩
    refine (c1_of_dev₂ h𝓛' h𝓛 hzn hx f.symm.continuous.continuousAt ?_).1.contMDiffWithinAt
    filter_upwards [f.symm.continuous.continuousAt.eventually (hdev _ hx)] with z' hz'
    rw [f.apply_symm_apply, f.apply_symm_apply] at hz'
    exact hz'.symm
  · exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h1 x hx).2

end PolySystem.Dims

end RationalBilliards
