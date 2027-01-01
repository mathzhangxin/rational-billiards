/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.PiecewiseSimilarities
import RationalBilliards.Sec15_LShape.MarksCutCylinders
import RationalBilliards.Sec15_LShape.CrossToL
import RationalBilliards.Sec15_LShape.HalfTurn
import RationalBilliards.Sec14_Billiards.LaidSurfaceSimpleCorners

/-!
# The half-turn of the L-shaped surface as a map of the surface

Paper v14, Lemma 15.2 (tex 5673–5681): "The half-turn of the unfolding fixes the zero and the five
regular vertices … It preserves each cylinder."

`D.Sf` is the surface of the L with the dimensions `D`, three rectangles with opposite sides glued,
`D.trans` its translation structure, marked at its zero.

* `Dims.turn`: the half-turn turns each rectangle about its centre;
* `Dims.turn_near`: it takes the form to its negative;
* `Dims.axial_periodic`: every horizontal or vertical trajectory from an inner point of a rectangle
  is closed; so the half-turn preserves the horizontal and the vertical cylinders too;
* **`Dims.halfTurn`**: `D.turn` is a half-turn that preserves every cylinder, in every direction;
* `Dims.fixed_subset`: it has at most six fixed points: the zero, the three centres of the
  rectangles, and the middles of two sides;
* `Dims.turn_cross`: on the cross in the plane it is `z ↦ -z`.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Function Dynamics
open scoped Manifold

namespace RationalBilliards
namespace PolySystem.Dims

open Sat18 GeoSys PolySystem Sat18Cnt Sat13
open PolySystem.Three (nx)

variable (D : Dims)

/-- (D) the upper right corner of a rectangle -/
noncomputable def dg (i : Fin 3) : ℂ := ⟨D.wd i, D.hg i⟩

lemma dg_sub_mem {i : Fin 3} {z : ℂ} (h : z ∈ closure (D.surf.piece i)) :
    D.dg i - z ∈ closure (D.surf.piece i) := by
  rw [mem_closedPiece] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  rw [Complex.sub_re, Complex.sub_im]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [dg] <;> linarith

/-- the half-turn of a rectangle exchanges opposite sides -/
lemma s_opp (i : Fin 3) (j : Fin 4) :
    (D.s i (j + 2)).1 = D.dg i - (D.s i j).1 ∧ (D.s i (j + 2)).2 = D.dg i - (D.s i j).2 := by
  fin_cases j <;> constructor <;> apply Complex.ext <;> simp [s, dg]

lemma nx_opp (i : Fin 3) (j : Fin 4) : nx i (j + 2) = nx i j := by revert i j; decide

lemma shd_opp (i : Fin 3) (j : Fin 4) :
    D.dg (nx i j) - D.shd i j = D.dg i + D.shd i (j + 2) := by
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [shd, dg, nx, wd, hg, add_comm]

/-- points glued to each other are turned to points glued to each other -/
lemma turn_gstep {p q : Fin 3 × ℂ} (h : GStep D.surf p q) :
    D.ptAt p.1 (D.dg p.1 - p.2) = D.ptAt q.1 (D.dg q.1 - q.2) := by
  obtain ⟨i, z⟩ := p
  obtain ⟨e, he, hz, rfl⟩ := h
  obtain ⟨j, rfl⟩ := D.mem_sides.1 he
  dsimp only at hz ⊢
  rw [next_s, shift_s]
  have h1 : D.dg i - z ∈ segment ℝ (D.s i (j + 2)).1 (D.s i (j + 2)).2 := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    refine ⟨a, b, ha, hb, hab, ?_⟩
    rw [(D.s_opp i j).1, (D.s_opp i j).2, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab,
      one_smul]
  have h2 := D.ptAt_glue i (j + 2) h1 (z' := D.dg (nx i j) - (z + D.shd i j)) (by
    linear_combination D.shd_opp i j)
  rw [nx_opp] at h2
  exact h2

/-- (D) **the half-turn of the surface**: each rectangle is turned about its centre -/
noncomputable def turn : D.Sf → D.Sf :=
  Quot.lift (fun p : Sat18.Pt D.surf => D.ptAt p.1 (D.dg p.1 - p.2.1)) fun p q h =>
    D.turn_gstep (p := (p.1, p.2.1)) (q := (q.1, q.2.1)) h

lemma turn_pt (i : Fin 3) (z : ℂ) (hz : z ∈ closure (D.surf.piece i)) :
    D.turn (D.geoSys.pt i z hz) = D.geoSys.pt i (D.dg i - z) (D.dg_sub_mem hz) :=
  D.ptAt_eq (D.dg_sub_mem hz)

lemma turn_turn (x : D.Sf) : D.turn (D.turn x) = x := by
  obtain ⟨⟨i, z, hz⟩, rfl⟩ := mk_surjective x
  have h := D.turn_pt i z hz
  have h2 := D.turn_pt i _ (D.dg_sub_mem hz)
  have h3 : D.geoSys.pt i (D.dg i - (D.dg i - z)) (D.dg_sub_mem (D.dg_sub_mem hz)) =
      D.geoSys.pt i z hz := by congr 1; ring
  exact (congrArg D.turn h).trans (h2.trans h3)

lemma turn_injective : Injective D.turn := fun x y h => by
  rw [← D.turn_turn x, h, D.turn_turn]

/-! ### The form -/

/-- **the half-turn changes the sign of the developing map** -/
lemma turn_near (x : D.Sf) : ∀ᶠ w in 𝓝 x, D.turn w ∈ (D.geoSys.cht (D.turn x)).source ∧
    D.geoSys.atl.dev (D.turn x) (D.turn w) = -D.geoSys.atl.dev x w := by
  set H := D.geoSys with hH
  have hC := H.isConeChart x
  have hC₀ := H.isConeChart (D.turn x)
  have hd : ContinuousAt (H.atl.dev x) x := ((H.cht x).continuousAt hC.mem).pow _
  have h0 : H.atl.dev x x = 0 := H.dev_centre x
  have hd' : Tendsto (H.atl.dev x) (𝓝 x) (𝓝 0) := by
    have := hd.tendsto; rwa [h0] at this
  filter_upwards [(H.cht x).open_source.mem_nhds hC.mem,
    hd'.eventually (ball_mem_nhds 0 hC₀.pos)] with w hw h3
  obtain ⟨p, rfl⟩ := mk_surjective w
  obtain ⟨q, hq, hqp, hn⟩ := (hC.mem_iff p).1 hw
  have h4 : H.atl.dev x (prj p) = p.2.1 - q.2.1 := hC.pow p q hq hqp hn
  rw [h4] at h3 ⊢
  obtain ⟨i, z, hz⟩ := p
  obtain ⟨i', z', hz'⟩ := q
  obtain rfl : i' = i := hqp
  have h6 : (D.dg i' - z) - (D.dg i' - z') = -(z - z') := by ring
  have h7 : ‖(D.dg i' - z) - (D.dg i' - z')‖ < H.rad (D.turn x) := by
    rw [h6, norm_neg]; simpa [dist_eq_norm] using h3
  have h8 : H.pt i' _ (D.dg_sub_mem hz') = D.turn x :=
    (D.turn_pt i' z' hz').symm.trans (congrArg D.turn hq)
  have h9 : D.turn (prj ⟨i', z, hz⟩) = H.pt i' _ (D.dg_sub_mem hz) := D.turn_pt i' z hz
  rw [h9]
  refine ⟨(hC₀.mem_iff ⟨i', _, D.dg_sub_mem hz⟩).2 ⟨⟨i', _, D.dg_sub_mem hz'⟩, h8, rfl, h7⟩, ?_⟩
  exact (hC₀.pow ⟨i', _, D.dg_sub_mem hz⟩ ⟨i', _, D.dg_sub_mem hz'⟩ h8 rfl h7).trans h6

lemma continuous_turn : Continuous D.turn := by
  refine continuous_quot_lift _ (continuous_sigma fun i => ?_)
  have h : Continuous fun z : closure (D.surf.piece i) =>
      D.geoSys.pt i (D.dg i - z) (D.dg_sub_mem z.2) :=
    (continuous_mk.comp (continuous_sigmaMk (σ := fun i => closure (D.surf.piece i)))).comp
      ((continuous_const.sub continuous_subtypeVal).subtype_mk fun z => D.dg_sub_mem z.2)
  exact h.congr fun z => (D.ptAt_eq (D.dg_sub_mem z.2)).symm

/-- the zero is a corner of each rectangle -/
lemma zero_eq (x : D.Sf) : x ∈ range D.zero ↔ x = D.zero 0 := by
  constructor
  · rintro ⟨i, rfl⟩; rw [Subsingleton.elim i 0]
  · rintro rfl; exact mem_range_self _

/-- **the half-turn fixes the zero** -/
lemma turn_zero : D.turn (D.zero 0) = D.zero 0 := by
  have h0 : ∀ j, ∃ h, D.geoSys.pt 0 (D.s 0 j).1 h = D.zero 0 := fun j => by
    have h := frontier_subset_closure (D.geoSys.side_mem_closure (D.s_mem 0 j)
      (left_mem_segment ℝ _ _))
    exact ⟨h, (D.zero_eq _).1 (D.zero_spec.2 ▸ D.geoSys.pt_corner (D.s_mem 0 j) h)⟩
  obtain ⟨h1, h2⟩ := h0 0
  obtain ⟨h3, h4⟩ := h0 2
  rw [← h2, D.turn_pt, h2, ← h4]
  congr 1
  exact (D.s_opp 0 0).1.symm

lemma turn_notMem {x : D.Sf} (h : x ∉ range D.zero) : D.turn x ∉ range D.zero := by
  rw [zero_eq] at h ⊢
  intro h1
  exact h (D.turn_injective (h1.trans D.turn_zero.symm))

/-- **the half-turn takes the form to its negative** -/
theorem formMap_turn : Sat22.FormMap D.trans D.trans D.turn (-1) := by
  set H := D.geoSys with hH
  have hd : ∀ x, D.turn x ∉ range D.zero → MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) D.turn x := by
    intro x hx
    have h1 := D.zero_order.2 _ hx
    obtain ⟨L, hL, -⟩ := H.isPrimAt_dev D.zero_spec.1 D.zero_order.1 D.zero_order.2 x
    have hC₀ := H.isConeChart (D.turn x)
    have h0 : -H.atl.dev x x = H.cht (D.turn x) (D.turn x) := by
      rw [H.cht_centre, H.dev_centre, neg_zero]
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (H.cht (D.turn x)).symm (-H.atl.dev x x) := by
      rw [h0]
      exact mdifferentiableAt_atlas_symm (mem_range_self (D.turn x))
        ((H.cht (D.turn x)).map_source hC₀.mem)
    have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => -H.atl.dev x w) x := by
      have h4 : DifferentiableAt ℝ (fun z : ℂ => -z) (H.atl.dev x x) := by fun_prop
      exact h4.mdifferentiableAt.comp x hL.mdifferentiableAt
    refine (h2.comp x h3).congr_of_eventuallyEq ?_
    filter_upwards [D.turn_near x] with w hw
    rw [comp_apply, ← hw.2]
    change D.turn w = (H.cht (D.turn x)).symm (H.cht (D.turn x) (D.turn w) ^ H.order (D.turn x))
    rw [h1, pow_one]
    exact ((H.cht (D.turn x)).left_inv hw.1).symm
  refine ⟨by norm_num, D.continuous_turn, hd, fun x hx v => ?_⟩
  obtain ⟨L, hL, hLv⟩ := H.isPrimAt_dev D.zero_spec.1 D.zero_order.1 D.zero_order.2 x
  obtain ⟨L₀, hL₀, hLv₀⟩ := H.isPrimAt_dev D.zero_spec.1 D.zero_order.1 D.zero_order.2 (D.turn x)
  have h2 := hL₀.comp x (hd x hx).hasMFDerivAt
  have h5 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => -z) (H.atl.dev x x)
      (-ContinuousLinearMap.id ℝ ℂ) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (H.atl.dev x x)).neg).hasMFDerivAt
  have h3 := (h5.comp x hL).congr_of_eventuallyEq ((D.turn_near x).mono fun _ h => h.2)
  have h4 := hasMFDerivAt_unique h2 h3
  have h6 := congrArg (fun M : ℂ →L[ℝ] ℂ => M v) h4
  have h7 : L₀ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) D.turn x v) = -L v := h6
  refine (hLv₀ _).symm.trans (h7.trans ?_)
  rw [hLv, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
  rfl

/-! ### The cylinders -/

/-- a horizontal trajectory reaches the vertical side -/
lemma step_axial_H {v : ℂ} (hv₁ : v.re ≠ 0) (hv₂ : v.im = 0) {k : Fin 3} {y₁ y₂ : ℝ}
    (h1 : -D.wd k ≤ y₁) (h1' : y₁ < D.wd k) (h2 : |y₂| < D.hg k) :
    D.surf.step (D.ct v k y₁ y₂) = some (D.ct v (r k) (-D.wd (r k)) y₂) := by
  have a1 := abs_pos.2 hv₁
  have hT : 0 < (D.wd k - y₁) / (2 * |v.re|) := div_pos (by linarith) (by positivity)
  have e1 : y₁ + 2 * |v.re| * ((D.wd k - y₁) / (2 * |v.re|)) = D.wd k := by field_simp; ring
  have e2 : ∀ t : ℝ, y₂ + 2 * |v.im| * t = y₂ := fun t => by rw [hv₂]; simp
  have hH : D.surf.hitTime (D.ct v k y₁ y₂) = (D.wd k - y₁) / (2 * |v.re|) := by
    refine hitTime_eq_of D.isTranslationSurface.wellFormed _ (fun h => hv₁ ?_) hT
      (fun t ht ht' => ?_) fun hmem => ?_
    · have h : v = 0 := h
      rw [h]; rfl
    · have := (D.mem_piece v k (y₁ + 2 * |v.re| * t) (y₂ + 2 * |v.im| * t)).2 (by
        have e3 : 0 < 2 * |v.re| * t := by positivity
        have e4 : 2 * |v.re| * t < 2 * |v.re| * ((D.wd k - y₁) / (2 * |v.re|)) := by gcongr
        rw [e2]
        refine ⟨?_, h2⟩
        rw [abs_lt]; constructor <;> linarith)
      rw [← ct_fwd] at this
      exact this
    · have := (D.mem_piece v k _ _).1 (by rw [← ct_fwd]; exact hmem)
      rw [e1, abs_of_pos (D.wd_pos k)] at this
      exact lt_irrefl _ this.1
  obtain ⟨e, h3, h4, h5⟩ := D.cross_H (v := v) (k := k) (ς := 1) (y₂ := y₂) (Or.inl rfl) h2
  have h6 : (D.ct v k y₁ y₂).fwd (D.surf.hitTime (D.ct v k y₁ y₂)) =
      D.ct v k (1 * D.wd k) y₂ := by
    rw [hH, ct_fwd, e1, e2, one_mul]
  rw [step_crossed D.isTranslationSurface.wellFormed (fun m hm => absurd hm
    (Finset.notMem_empty _)) h6 h3 h4, h5, neg_one_mul]

/-- a vertical trajectory reaches the horizontal side -/
lemma step_axial_V {v : ℂ} (hv₁ : v.re = 0) (hv₂ : v.im ≠ 0) {k : Fin 3} {y₁ y₂ : ℝ}
    (h1 : -D.hg k ≤ y₂) (h1' : y₂ < D.hg k) (h2 : |y₁| < D.wd k) :
    D.surf.step (D.ct v k y₁ y₂) = some (D.ct v (u k) y₁ (-D.hg (u k))) := by
  have a1 := abs_pos.2 hv₂
  have hT : 0 < (D.hg k - y₂) / (2 * |v.im|) := div_pos (by linarith) (by positivity)
  have e1 : y₂ + 2 * |v.im| * ((D.hg k - y₂) / (2 * |v.im|)) = D.hg k := by field_simp; ring
  have e2 : ∀ t : ℝ, y₁ + 2 * |v.re| * t = y₁ := fun t => by rw [hv₁]; simp
  have hH : D.surf.hitTime (D.ct v k y₁ y₂) = (D.hg k - y₂) / (2 * |v.im|) := by
    refine hitTime_eq_of D.isTranslationSurface.wellFormed _ (fun h => hv₂ ?_) hT
      (fun t ht ht' => ?_) fun hmem => ?_
    · have h : v = 0 := h
      rw [h]; rfl
    · have := (D.mem_piece v k (y₁ + 2 * |v.re| * t) (y₂ + 2 * |v.im| * t)).2 (by
        have e3 : 0 < 2 * |v.im| * t := by positivity
        have e4 : 2 * |v.im| * t < 2 * |v.im| * ((D.hg k - y₂) / (2 * |v.im|)) := by gcongr
        rw [e2]
        refine ⟨h2, ?_⟩
        rw [abs_lt]; constructor <;> linarith)
      rw [← ct_fwd] at this
      exact this
    · have := (D.mem_piece v k _ _).1 (by rw [← ct_fwd]; exact hmem)
      rw [e1, abs_of_pos (D.hg_pos k)] at this
      exact lt_irrefl _ this.2
  obtain ⟨e, h3, h4, h5⟩ := D.cross_V (v := v) (k := k) (ς := 1) (y₁ := y₁) (Or.inl rfl) h2
  have h6 : (D.ct v k y₁ y₂).fwd (D.surf.hitTime (D.ct v k y₁ y₂)) =
      D.ct v k y₁ (1 * D.hg k) := by
    rw [hH, ct_fwd, e1, e2, one_mul]
  rw [step_crossed D.isTranslationSurface.wellFormed (fun m hm => absurd hm
    (Finset.notMem_empty _)) h6 h3 h4, h5, neg_one_mul]

/-- **the horizontal and the vertical trajectories of the inner points of the rectangles are
closed** -/
theorem axial_periodic {a : State (Fin 3)} (ha : a.pos ∈ D.surf.piece a.piece)
    (hv : ‖a.vel‖ = 1) (h : a.vel.re = 0 ∨ a.vel.im = 0) : a ∈ D.surf.periodicStates := by
  refine ⟨ha, Finset.notMem_empty _, hv, 2, two_pos, ?_⟩
  obtain ⟨y₁, y₂, hy⟩ := D.exists_ct a
  obtain ⟨v, hv'⟩ : ∃ v, v = a.vel := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = a.piece := ⟨_, rfl⟩
  rw [← hv', ← hk] at hy
  rw [← hv'] at h hv
  subst hy
  have hm := (D.mem_piece v k y₁ y₂).1 ha
  obtain ⟨m1, m2⟩ := hm
  -- three steps are enough
  have key : ∀ b c : State (Fin 3), D.surf.step (D.ct v k y₁ y₂) = some b →
      D.surf.step b = some c → D.surf.step c = some b →
      (D.surf.orbit (D.ct v k y₁ y₂) 1).isSome ∧
        D.surf.orbit (D.ct v k y₁ y₂) (2 + 1) = D.surf.orbit (D.ct v k y₁ y₂) 1 :=
    fun b c h1 h2 h3 => by
      have o1 : D.surf.orbit (D.ct v k y₁ y₂) 1 = some b := h1
      have o2 : D.surf.orbit (D.ct v k y₁ y₂) 2 = some c := by
        show (D.surf.orbit (D.ct v k y₁ y₂) 1).bind D.surf.step = _
        rw [o1]; exact h2
      have o3 : D.surf.orbit (D.ct v k y₁ y₂) (2 + 1) = some b := by
        show (D.surf.orbit (D.ct v k y₁ y₂) 2).bind D.surf.step = _
        rw [o2]; exact h3
      rw [o3, o1]; exact ⟨rfl, rfl⟩
  have hne : v ≠ 0 := fun h0 => by rw [h0, norm_zero] at hv; exact zero_ne_one hv
  rcases h with h | h
  · have h0 : v.im ≠ 0 := fun h0 => hne (Complex.ext h h0)
    have b1 := D.hg_pos k
    have b2 := D.hg_pos (u k)
    refine key _ _ (D.step_axial_V h h0 (abs_lt.1 m2).1.le (abs_lt.1 m2).2 m1)
      (D.step_axial_V h h0 le_rfl (by linarith) (by rwa [wd_u])) ?_
    rw [u_u]
    exact D.step_axial_V h h0 le_rfl (by linarith) m1
  · have h0 : v.re ≠ 0 := fun h0 => hne (Complex.ext h0 h)
    have b1 := D.wd_pos k
    have b2 := D.wd_pos (r k)
    refine key _ _ (D.step_axial_H h0 h (abs_lt.1 m1).1.le (abs_lt.1 m1).2 m2)
      (D.step_axial_H h0 h le_rfl (by linarith) (by rwa [hg_r])) ?_
    rw [r_r]
    exact D.step_axial_H h0 h le_rfl (by linarith) m2

/-- **the half-turn preserves every family of parallel closed trajectories, in every direction**
(tex 5673–5680); off the axes this is `half_sameFam` -/
theorem half_sameFam_all {A : State (Fin 3)} (hA : A ∈ D.surf.periodicStates) :
    D.surf.SameFam A (D.half A) := by
  by_cases h : A.vel.re = 0 ∨ A.vel.im = 0
  · have hpos : (D.half A).pos ∈ D.surf.piece A.piece := by
      have h1 := D.mem_openPiece.1 hA.1
      refine D.mem_openPiece.2 ?_
      show (0 < (D.dg A.piece - A.pos).re ∧ (D.dg A.piece - A.pos).re < _) ∧
        0 < (D.dg A.piece - A.pos).im ∧ (D.dg A.piece - A.pos).im < _
      rw [Complex.sub_re, Complex.sub_im]
      simp only [dg]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1.1, h1.1.2, h1.2.1, h1.2.2]
    have hseg := (D.isDZ.convex A.piece).segment_subset hA.1 hpos
    exact sameFam_of_transverse hA (D.axial_periodic (a := D.half A) hpos hA.2.2.1 h)
      ⟨rfl, rfl, hseg, fun y hy =>
        D.axial_periodic (a := ⟨A.piece, y, A.vel⟩) (hseg hy) hA.2.2.1 h⟩
  · push Not at h
    exact half_sameFam hA h.1 h.2

/-- the surface of the L is glued from its three rectangles -/
lemma marks : D.geoSys.Marks D.zero (![2] : Fin 1 → ℕ) :=
  ⟨D.zero_spec.1, D.zero_order.1, D.zero_order.2, by
    have h1 : D.geoSys.obs = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro x ⟨i, z, hz, hzm, -⟩
      exact absurd hzm (Finset.notMem_empty _)
    rw [h1, union_empty]; exact D.zero_spec.2⟩

/-- **the half-turn of the surface preserves every cylinder** -/
theorem halfTurn : Sat22.HalfTurn D.trans D.turn where
  map := D.formMap_turn
  notMem _ h := D.turn_notMem h
  band v x hx := by
    obtain ⟨𝓛, h𝓛⟩ := exists_natural D.trans
    -- the half-turn preserves the union of the closed geodesics
    have hcore : ∀ y ∈ core D.trans v, D.turn y ∈ core D.trans v := by
      rintro _ ⟨γ, hγ, rfl⟩
      have h1 : IsClosedGeo D.trans (fun t => D.turn (γ t)) (-v) :=
        { toIsGeo := geo_of_sol h𝓛 fun t =>
            (D.formMap_turn.sol_down h𝓛 h𝓛 (sol_of_geo h𝓛 hγ.toIsGeo t)
              (D.turn_notMem (hγ.notMem t))).congr_coord 0
                (Eventually.of_forall fun s => by push_cast; ring)
          ne_zero := neg_ne_zero.2 hγ.ne_zero
          periodic := fun t => congrArg D.turn (hγ.periodic t)
          primitive := fun t ht e => hγ.primitive t ht (D.turn_injective e) }
      rw [← core_neg]
      exact ⟨_, h1, rfl⟩
    obtain ⟨q, rfl, rfl⟩ := exists_closedGeo hx
    let L : Laid D.surf D.trans 1 := laid_of_marks D.marks
    obtain ⟨t, a, ha⟩ := L.exists_free q
    obtain ⟨ha', hb', hab⟩ := D.half_sameFam_all ha.periodic.1
    have h1 : cyl (L.geoOf ⟨a, ha'⟩) = cyl (L.geoOf ⟨D.half a, hb'⟩) :=
      congrArg L.toCyl (Quotient.sound (s := D.surf.familySetoid) hab)
    rw [Laid.cyl_geoOf ha] at h1
    -- the point of the free state, and its image
    set y := q.γ (1 / ‖q.c‖ * t) with hy
    have hya : y = ptMap D.geoSys a.piece a.pos := ha.eq
    have hz : (L.geoOf ⟨D.half a, hb'⟩).γ 0 = D.turn y := by
      rw [Laid.geoOf_zero, hya, ptMap_eq (subset_closure ha.mem), D.turn_pt]
      exact ptMap_eq (D.dg_sub_mem (subset_closure ha.mem))
    have hyc : y ∈ connectedComponentIn (core D.trans q.c) (q.γ 0) := by
      have h2 : range q.γ ⊆ core D.trans q.c := by
        rintro _ ⟨s, rfl⟩
        have := mem_core_of (q.shift s)
        simpa [Sat18.ClosedGeo.shift] using this
      exact (isPreconnected_range q.geo.continuous).subset_connectedComponentIn
        (mem_range_self 0) h2 (mem_range_self _)
    have hzc : D.turn y ∈ connectedComponentIn (core D.trans q.c) (q.γ 0) := by
      have h2 : cylOf q = cylOf (L.geoOf ⟨D.half a, hb'⟩) := congrArg toCylinder h1
      have h3 := congrArg Cylinder.band h2
      rw [cylOf, mkCyl_band] at h3
      rw [h3, cylOf, mkCyl_band, ← hz]
      exact mem_connectedComponentIn (mem_core_of _)
    have h4 : D.turn '' connectedComponentIn (core D.trans q.c) (q.γ 0) ⊆
        connectedComponentIn (core D.trans q.c) (D.turn y) := by
      refine (isPreconnected_connectedComponentIn.image _
        D.continuous_turn.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ hyc) ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hcore _ (connectedComponentIn_subset _ _ hw)
    rw [connectedComponentIn_eq hzc]
    exact h4 (mem_image_of_mem _ (mem_connectedComponentIn hx))

/-! ### The fixed points -/

/-- (D) the zero, the centres of the three rectangles, the middle of the horizontal sides of the
rectangle `1` and the middle of the vertical sides of the rectangle `2` -/
noncomputable def fixPt : Fin 6 → D.Sf := ![D.zero 0, D.ptAt 0 (D.dg 0 / 2), D.ptAt 1 (D.dg 1 / 2),
  D.ptAt 2 (D.dg 2 / 2), D.ptAt 1 ⟨D.wd 1 / 2, 0⟩, D.ptAt 2 ⟨0, D.hg 2 / 2⟩]

lemma half_re (z : ℂ) : (z / 2).re = z.re / 2 ∧ (z / 2).im = z.im / 2 := by
  have h : z / 2 = ((1 / 2 : ℝ) : ℂ) * z := by push_cast; ring
  rw [h, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  constructor <;> ring

/-- **a fixed point of the half-turn is one of these six points** -/
theorem fixed_subset : {x | D.turn x = x} ⊆ range D.fixPt := by
  intro x hx
  obtain ⟨⟨i, z, hz⟩, rfl⟩ := mk_surjective x
  have hx' : D.geoSys.pt i _ (D.dg_sub_mem hz) = D.geoSys.pt i z hz :=
    (D.turn_pt i z hz).symm.trans hx
  have hgoal : D.ptAt i z = prj (⟨i, z, hz⟩ : Sat18.Pt D.surf) := D.ptAt_eq hz
  rw [← hgoal]
  have := D.wd_pos i
  have := D.hg_pos i
  have hcentre : z = D.dg i / 2 → D.ptAt i z ∈ range D.fixPt := by
    rintro rfl
    fin_cases i
    exacts [⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  by_cases hin : z ∈ D.surf.piece i
  · exact hcentre (by linear_combination (D.geoSys.pt_eq hin _ hx'.symm).2 / 2)
  · -- a point of a side
    have hfr : z ∈ frontier (D.surf.piece i) := by
      rw [(D.isTranslationSurface.wellFormed.isOpen i).frontier_eq]; exact ⟨hz, hin⟩
    let a : Fr D.surf := ⟨(i, z), hfr⟩
    by_cases hv : a ∈ Vert D.surf
    · refine ⟨0, ?_⟩
      have h1 : D.geoSys.pt i z hz ∈ D.geoSys.corners := ⟨a, hv, rfl⟩
      rw [← D.zero_spec.2, zero_eq] at h1
      exact h1.symm.trans hgoal.symm
    · by_cases he : D.dg i - z = z
      · exact hcentre (by linear_combination -he / 2)
      · have h1 := gstep_of_mk_eq D.geoSys.surf D.geoSys.simple hv
          (q := ⟨i, D.dg i - z, D.dg_sub_mem hz⟩) hx'.symm (fun h => he (by
            have := congrArg pv h
            exact (congrArg Prod.snd this).symm))
        obtain ⟨e, hes, hze, h2⟩ := h1
        obtain ⟨j, rfl⟩ := D.mem_sides.1 hes
        change (i, D.dg i - z) = (D.surf.next i (D.s i j), z + D.surf.shift i (D.s i j)) at h2
        rw [next_s, shift_s] at h2
        have h3 : i = nx i j := congrArg Prod.fst h2
        have h4 : D.dg i - z = z + D.shd i j := congrArg Prod.snd h2
        have h5 : z = (D.dg i - D.shd i j) / 2 := by linear_combination -h4 / 2
        have k1 := D.wd_pos 1
        have k2 := D.hg_pos 2
        fin_cases i <;> fin_cases j <;> try exact absurd h3 (by decide)
        · -- below the rectangle `1`
          refine ⟨4, congrArg (D.ptAt 1) ?_⟩
          rw [h5]
          apply Complex.ext
          · rw [(half_re _).1]; simp [shd, dg]
          · rw [(half_re _).2]; simp [shd, dg, nx]
        · refine ⟨4, ?_⟩
          have h6 : (⟨D.wd 1 / 2, 0⟩ : ℂ) ∈ segment ℝ (D.s 1 0).1 (D.s 1 0).2 :=
            mem_seg_hor rfl rfl k1.ne (Or.inl ⟨by simp only [s, Matrix.cons_val]; linarith,
              by simp only [s, Matrix.cons_val]; linarith⟩)
          refine (D.ptAt_glue 1 0 (z' := z) h6 ?_)
          rw [h5]
          apply Complex.ext
          · rw [(half_re _).1]; simp [shd, dg]
          · rw [(half_re _).2]; simp [shd, dg, nx]
        · refine ⟨5, ?_⟩
          have h6 : (⟨0, D.hg 2 / 2⟩ : ℂ) ∈ segment ℝ (D.s 2 3).1 (D.s 2 3).2 :=
            mem_seg_ver rfl rfl k2.ne' (Or.inr ⟨by simp only [s, Matrix.cons_val]; linarith,
              by simp only [s, Matrix.cons_val]; linarith⟩)
          refine (D.ptAt_glue 2 3 (z' := z) h6 ?_)
          rw [h5]
          apply Complex.ext
          · rw [(half_re _).1]; simp [shd, dg, nx]
          · rw [(half_re _).2]; simp [shd, dg]
        · refine ⟨5, congrArg (D.ptAt 2) ?_⟩
          rw [h5]
          apply Complex.ext
          · rw [(half_re _).1]; simp [shd, dg, nx]
          · rw [(half_re _).2]; simp [shd, dg]

lemma finite_fixed : {x | D.turn x = x}.Finite := (finite_range D.fixPt).subset D.fixed_subset

/-- **the half-turn has at most six fixed points** -/
theorem ncard_fixed : {x | D.turn x = x}.ncard ≤ 6 := by
  refine (ncard_le_ncard D.fixed_subset (finite_range _)).trans ?_
  rw [← image_univ]
  exact (ncard_image_le finite_univ).trans (by rw [ncard_univ, Nat.card_fin])

/-- **on the cross in the plane the half-turn is `z ↦ -z`** -/
theorem turn_cross {z : ℂ} (hz : z ∈ D.Cross) : D.turn (D.cross z) = D.cross (-z) := by
  obtain ⟨j, hj⟩ := D.exists_part hz
  have hz' : -z ∈ D.Cross := by
    change _ ∨ _
    rw [Complex.neg_re, Complex.neg_im, abs_neg, abs_neg]; exact hz
  obtain ⟨j', h1, h2, h3⟩ : ∃ j', -z ∈ D.Part j' ∧ armPiece j' = armPiece j ∧
      D.armShift j' = D.dg (armPiece j) - D.armShift j := by
    fin_cases j <;> obtain ⟨h1, h2⟩ := hj
    · refine ⟨0, ⟨by rwa [Complex.neg_re, abs_neg], by rwa [Complex.neg_im, abs_neg]⟩, rfl, ?_⟩
      apply Complex.ext <;> simp [armShift, armPiece, dg, wd, hg] <;> ring
    · refine ⟨2, ⟨by rw [Complex.neg_re]; linarith, by rwa [Complex.neg_im, abs_neg]⟩, rfl, ?_⟩
      apply Complex.ext <;> simp [armShift, armPiece, dg, wd, hg] <;> ring
    · refine ⟨1, ⟨by rw [Complex.neg_re]; linarith, by rwa [Complex.neg_im, abs_neg]⟩, rfl, ?_⟩
      apply Complex.ext <;> simp [armShift, armPiece, dg, wd, hg] <;> ring
    · refine ⟨4, ⟨by rwa [Complex.neg_re, abs_neg], by rw [Complex.neg_im]; linarith⟩, rfl, ?_⟩
      apply Complex.ext <;> simp [armShift, armPiece, dg, wd, hg] <;> ring
    · refine ⟨3, ⟨by rwa [Complex.neg_re, abs_neg], by rw [Complex.neg_im]; linarith⟩, rfl, ?_⟩
      apply Complex.ext <;> simp [armShift, armPiece, dg, wd, hg] <;> ring
  have m := D.part_mem hz hj
  rw [D.cross_eq hj, D.cross_eq h1, D.ptAt_eq m, D.turn_pt, h2, h3, ← D.ptAt_eq (D.dg_sub_mem m)]
  congr 1; ring

end PolySystem.Dims
end RationalBilliards
