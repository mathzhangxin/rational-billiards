/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.SlitLocalFiniteness
import RationalBilliards.Sec14_Billiards.CylindersOfStructure

/-!
# A surface glued from polygonal pieces, slits allowed

`Laid P α s`: the surface of the translation structure `α` is glued from the pieces of the
polygonal system `P`, lengths multiplied by `s`: the pieces are mapped to the surface by flat maps,
injectively off the marked points of the flow; around a point of the open part of a side the two
half disks on the two sides of the crossing form a flat disk; corners go to marked points.  A piece
may lie on both banks of a side (Remark 1.5 (1)): the condition at a side is about one bank.

Here: the flow of `P` runs along the geodesics of `α`.

* `Laid.orbit_on`: the whole orbit;
* `Laid.unbounded`: the crossing times are unbounded.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat18Cnt

open PolySystem Sat18 Sat12Com

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {ι : Type*}

/-! ### Flat maps -/

/-- (D) `D` maps the open set `O` of the plane to the surface, off the marked points, and the
straight line with velocity `v` to a path with velocity `s v` -/
structure FlatOn (α : TranslationStructure S₀ p₀ κ) (s : ℝ) (O : Set ℂ) (D : ℂ → S₀) : Prop where
  isOpen : IsOpen O
  geo : ∀ w ∈ O, ∀ v : ℂ, GeoAt α (fun t : ℝ => D (w + t • v)) (s • v) 0

variable {α : TranslationStructure S₀ p₀ κ} {s : ℝ} {O O' : Set ℂ} {D D' : ℂ → S₀}

lemma _root_.RationalBilliards.Sat18.GeoAt.shift {γ : ℝ → S₀} {c : ℂ} {t a : ℝ}
    (h : GeoAt α γ c (t + a)) :
    GeoAt α (fun t => γ (t + a)) c t := by
  have := GeoAt.affine (α := α) (γ := γ) (c := c) (a := 1) (b := a) (t := t) (by rwa [one_mul])
  simpa using this

/-- being a geodesic at a time depends on the path near the time only -/
lemma _root_.RationalBilliards.Sat18.GeoAt.congr {γ γ' : ℝ → S₀} {c : ℂ} {t : ℝ}
    (h : GeoAt α γ c t) (he : γ' =ᶠ[𝓝 t] γ) :
    GeoAt α γ' c t := by
  have h0 := he.self_of_nhds
  exact ⟨by rw [h0]; exact h.avoid, h.diff.congr_of_eventuallyEq he,
    (pathVelocity_congr α he).trans h.vel⟩

lemma FlatOn.at (h : FlatOn α s O D) {w v : ℂ} {t : ℝ} (hw : w + t • v ∈ O) :
    GeoAt α (fun t : ℝ => D (w + t • v)) (s • v) t := by
  have h1 := h.geo _ hw v
  have h2 := GeoAt.shift (t := t) (a := -t) (γ := fun t' : ℝ => D (w + t • v + t' • v))
    (by rwa [add_neg_cancel])
  refine h2.congr (Eventually.of_forall fun t' => ?_)
  show D (w + t' • v) = D (w + t • v + (t' + -t) • v)
  congr 1; module

/-- a geodesic follows a flat map -/
lemma FlatOn.follow (h : FlatOn α s O D) {γ : ℝ → S₀} {u : ℂ} (hγ : Sat18.IsGeo α γ (s • u)) {w : ℂ}
    {T a b t₀ : ℝ} (hO : ∀ t ∈ Ioo a b, w + t • u ∈ O) (ht₀ : t₀ ∈ Ioo a b)
    (h0 : γ (T + t₀) = D (w + t₀ • u)) : ∀ t ∈ Ioo a b, γ (T + t) = D (w + t • u) := by
  have h1 : ∀ t ∈ Ioo a b, GeoAt α (fun t => γ (T + t)) (s • u) t := fun t _ => by
    have := GeoAt.shift (t := t) (a := T) (hγ (t + T))
    simpa only [add_comm T] using this
  exact fun t ht => eqOn_of_geo isOpen_Ioo isPreconnected_Ioo h1 (fun t ht => h.at (hO t ht)) ht₀ h0
    ht

/-- two flat maps that agree at a point agree near it -/
lemma FlatOn.eq_near (h : FlatOn α s O D) (h' : FlatOn α s O' D') {w w' : ℂ} (hw : w ∈ O)
    (hw' : w' ∈ O') (he : D w = D' w') : ∃ ε > 0, ∀ y : ℂ, ‖y‖ < ε →
      w + y ∈ O ∧ w' + y ∈ O' ∧ D (w + y) = D' (w' + y) := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 h.isOpen w hw
  obtain ⟨r', hr', hb'⟩ := Metric.isOpen_iff.1 h'.isOpen w' hw'
  have hm : 0 < min r r' := lt_min hr hr'
  refine ⟨min r r' / 2, half_pos hm, fun y hy => ?_⟩
  have h1 : ∀ t ∈ Ioo (-1 : ℝ) 2, ‖t • y‖ < min r r' := fun t ht => by
    rw [norm_smul, Real.norm_eq_abs]
    have : |t| ≤ 2 := abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩
    nlinarith [norm_nonneg y]
  have h2 : ∀ t ∈ Ioo (-1 : ℝ) 2, w + t • y ∈ O := fun t ht => hb (by
    rw [mem_ball_iff_norm, add_sub_cancel_left]; exact (h1 t ht).trans_le (min_le_left _ _))
  have h3 : ∀ t ∈ Ioo (-1 : ℝ) 2, w' + t • y ∈ O' := fun t ht => hb' (by
    rw [mem_ball_iff_norm, add_sub_cancel_left]; exact (h1 t ht).trans_le (min_le_right _ _))
  have h4 : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  have h5 := eqOn_of_geo isOpen_Ioo isPreconnected_Ioo (fun t ht => h.at (h2 t ht))
    (fun t ht => h'.at (h3 t ht)) (t₀ := 0) (by constructor <;> norm_num) (by simpa using he) h4
  have a2 := h2 1 h4
  have a3 := h3 1 h4
  simp only [one_smul] at a2 a3 h5
  exact ⟨a2, a3, h5⟩

/-- the inverse of a flat chart, scaled, is a flat map -/
lemma flatOn_chart {e : OpenPartialHomeomorph S₀ ℂ} (he : FlatChart α e) (x : S₀) :
    FlatOn α s {y : ℂ | e x + s • y ∈ e.target} fun y => e.symm (e x + s • y) := by
  refine ⟨e.open_target.preimage (by fun_prop), fun y hy v => ?_⟩
  have h1 : e x + s • y ∈ e.target := hy
  have h0 : ∀ B : ℂ, Continuous fun t : ℝ => B + s • (y + t • v) := fun B => by fun_prop
  have h2 : ContinuousAt (fun t : ℝ => e x + s • (y + t • v)) 0 := (h0 _).continuousAt
  have h3 : ∀ᶠ t : ℝ in 𝓝 0, e x + s • (y + t • v) ∈ e.target :=
    h2.eventually (e.open_target.mem_nhds (by simpa using h1))
  refine geo_of_line (γ := fun t : ℝ => e.symm (e x + s • (y + t • v))) he
    (e.map_target (by simpa using h1)) ?_
  filter_upwards [h3] with t ht
  refine ⟨e.map_target ht, ?_⟩
  show e (e.symm _) = e (e.symm _) + _
  rw [e.right_inv ht, e.right_inv (by simpa using h1)]
  simp only [Complex.real_smul]; push_cast; ring

/-- a flat map is continuous -/
lemma FlatOn.continuousOn (h : FlatOn α s O D) : ContinuousOn D O := by
  intro w hw
  obtain ⟨e, he, hwe⟩ := exists_flatChart α (h.geo w hw 0).avoid
  simp only [smul_zero, add_zero] at hwe
  -- in the chart the map is `y ↦ e (D w) + s y`
  let E : ℂ → S₀ := fun y => e.symm (e (D w) + s • y)
  have hE : FlatOn α s {y : ℂ | e (D w) + s • y ∈ e.target} E := flatOn_chart he (D w)
  obtain ⟨ε, hε, hy⟩ := h.eq_near hE hw (w' := 0)
    (by show e (D w) + s • (0 : ℂ) ∈ e.target; simpa using e.map_source hwe)
    (by show D w = e.symm _; rw [smul_zero, add_zero, e.left_inv hwe])
  have h1 : ContinuousAt (fun z => E (z - w)) w := by
    have : ContinuousAt e.symm (e (D w) + s • (w - w)) := by
      rw [sub_self, smul_zero, add_zero]
      exact e.symm.continuousAt (e.map_source hwe)
    have h0 : ∀ B : ℂ, Continuous fun z : ℂ => B + s • (z - w) := fun B => by fun_prop
    exact ContinuousAt.comp (g := e.symm) (f := fun z => e (D w) + s • (z - w)) this
      (h0 _).continuousAt
  refine (h1.congr ?_).continuousWithinAt
  filter_upwards [ball_mem_nhds w hε] with z hz
  have := (hy (z - w) (mem_ball_iff_norm.1 hz)).2.2
  rw [add_sub_cancel, zero_add] at this
  exact this.symm

/-! ### The surface glued from pieces -/

/-- (D) the flat disk around a point `p` of the open part of the side `e` of the piece `i`, seen by
trajectories of velocity `u` that reach the side there: the half disk from which they come is in
the piece `i`, the other one in the glued piece -/
structure SideDisc (P : PolySystem ι) (α : TranslationStructure S₀ p₀ κ) (s : ℝ) (Φ : ι → ℂ → S₀)
    (i : ι) (e : ℂ × ℂ) (p u : ℂ) (ε : ℝ) (D : ℂ → S₀) : Prop where
  mem : e ∈ P.sides i
  mem_side : p ∈ openSegment ℝ e.1 e.2
  ne : (u / (e.2 - e.1)).im ≠ 0
  pos : 0 < ε
  flat : FlatOn α s (ball 0 ε) D
  left : ∀ w : ℂ, ‖w‖ < ε → (w / (e.2 - e.1)).im * (u / (e.2 - e.1)).im < 0 →
    p + w ∈ P.piece i ∧ p + w ∉ P.marked i ∧ D w = Φ i (p + w)
  right : ∀ w : ℂ, ‖w‖ < ε → 0 < (w / (e.2 - e.1)).im * (u / (e.2 - e.1)).im →
    p + P.shift i e + w ∈ P.piece (P.next i e) ∧ p + P.shift i e + w ∉ P.marked (P.next i e) ∧
      D w = Φ (P.next i e) (p + P.shift i e + w)

/-- (D) **the surface of `α` is glued from the pieces of `P`**, lengths multiplied by `s`, slits
allowed.  The marked points of `α` are the images of the corners and the marked points of `P`. -/
structure Laid (P : PolySystem ι) (α : TranslationStructure S₀ p₀ κ) (s : ℝ) where
  glued : P.IsGlued
  pos : 0 < s
  /-- the map on the pieces -/
  Φ : ι → ℂ → S₀
  flat : ∀ i, FlatOn α s (P.piece i \ P.marked i) (Φ i)
  inj : ∀ i j, ∀ z ∈ P.piece i \ P.marked i, ∀ w ∈ P.piece j \ P.marked j, Φ i z = Φ j w →
    i = j ∧ z = w
  /-- around a point of the open part of a side, on the bank from which `u` comes -/
  side : ∀ i, ∀ e ∈ P.sides i, ∀ p ∈ openSegment ℝ e.1 e.2, ∀ u : ℂ,
    (∃ τ > 0, ∀ t : ℝ, 0 < t → t < τ → p - t • u ∈ P.piece i) →
      ∃ ε D, SideDisc P α s Φ i e p u ε D
  /-- corners and marked points of the flow go to marked points -/
  corner : ∀ i, ∀ q ∈ P.obstacles i,
    Tendsto (Φ i) (𝓝[P.piece i \ P.marked i] q) (𝓝ˢ (range p₀))
  /-- every other point is in a piece or on a side -/
  surj : ∀ x ∉ range p₀, (∃ i, ∃ z ∈ P.piece i \ P.marked i, Φ i z = x) ∨
    ∃ i e p u ε D, SideDisc P α s Φ i e p u ε D ∧ D 0 = x

omit [CompactSpace S₀] [ConnectedSpace S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] bc in
lemma mem_range_of_tendsto [RegularSpace S₀] {β : Type*} {l : Filter β} [l.NeBot] {f : β → S₀}
    {x : S₀} (h : Tendsto f l (𝓝ˢ (range p₀))) (h' : Tendsto f l (𝓝 x)) : x ∈ range p₀ := by
  by_contra hx
  have hc : IsClosed (range p₀) := (finite_range p₀).isClosed
  have hd : Disjoint (𝓝ˢ (range p₀)) (𝓝 x) := by
    rw [disjoint_nhdsSet_nhds, hc.closure_eq]; exact hx
  exact (inferInstance : (map f l).NeBot).ne (le_bot_iff.1 (hd h h'))

namespace Laid

variable {P : PolySystem ι} (H : Laid P α s)

/-- (D) the state `a` is on the geodesic `γ` at the time `T` -/
structure On (γ : ℝ → S₀) (u : ℂ) (T : ℝ) (a : State ι) : Prop where
  vel : a.vel = u
  mem : a.pos ∈ P.piece a.piece
  notMem : a.pos ∉ P.marked a.piece
  eq : γ T = H.Φ a.piece a.pos

/-- (D) the boundary state `b` runs into the geodesic `γ` at the time `T` -/
structure OnB (γ : ℝ → S₀) (u : ℂ) (T : ℝ) (b : State ι) : Prop where
  vel : b.vel = u
  entry : ∃ e, P.IsEntryG b e
  on : ∃ δ > 0, ∀ t, 0 < t → t < δ → H.On γ u (T + t) (b.fwd t)

variable {H} {γ : ℝ → S₀} {u : ℂ} {T : ℝ} {a b : State ι}

/-- the first point of a leg that is not in the free part of the piece is not a corner -/
lemma On.no_obstacle (hγ : Sat18.IsGeo α γ (s • u)) (h : H.On γ u T a) {τ : ℝ} (hτ : 0 < τ)
    (hin : ∀ t, 0 ≤ t → t < τ → a.pos + t • u ∈ P.piece a.piece \ P.marked a.piece) :
    (∀ t, 0 ≤ t → t < τ → γ (T + t) = H.Φ a.piece (a.pos + t • u)) ∧
      a.pos + τ • u ∉ P.obstacles a.piece := by
  obtain ⟨ε, hε, hb⟩ : ∃ ε > 0, ∀ t ∈ Ioo (-ε) τ,
      a.pos + t • u ∈ P.piece a.piece \ P.marked a.piece := by
    have h1 : ContinuousAt (fun t : ℝ => a.pos + t • u) 0 := by fun_prop
    have h2 := h1.eventually ((H.flat a.piece).isOpen.mem_nhds (x := a.pos + (0 : ℝ) • u)
      (hin 0 le_rfl hτ))
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨ε, hε, fun t ht => ?_⟩
    rcases le_or_gt 0 t with h0 | h0
    · exact hin t h0 ht.2
    · exact hb (by rw [Real.dist_0_eq_abs, abs_of_neg h0]; linarith [ht.1])
  have h3 := (H.flat a.piece).follow hγ (T := T) hb (t₀ := 0) ⟨by linarith, hτ⟩
    (by simpa using h.eq)
  refine ⟨fun t h0 ht => h3 t ⟨by linarith, ht⟩, fun hq => ?_⟩
  have h4 : Tendsto (fun t : ℝ => a.pos + t • u) (𝓝[<] τ)
      (𝓝[P.piece a.piece \ P.marked a.piece] (a.pos + τ • u)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((by fun_prop : Continuous fun t : ℝ => a.pos + t • u).tendsto τ).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hτ] with t ht using hin t ht.1.le ht.2
  have h5 := (H.corner _ _ hq).comp h4
  have h6 : Tendsto (fun t : ℝ => γ (T + t)) (𝓝[<] τ) (𝓝 (γ (T + τ))) :=
    ((hγ.continuous.comp (continuous_const.add continuous_id)).tendsto τ).mono_left
      nhdsWithin_le_nhds
  refine (hγ (T + τ)).avoid (mem_range_of_tendsto (h5.congr' ?_) h6)
  filter_upwards [Ioo_mem_nhdsLT hτ] with t ht using (h3 t ⟨by linarith [ht.1], ht.2⟩).symm

/-- **one leg**: from a state on a geodesic off the marked points the flow follows the geodesic to
the open part of a side, crosses it, and the next state is on the geodesic -/
theorem On.leg (hγ : Sat18.IsGeo α γ (s • u)) (hu : u ≠ 0) (h : H.On γ u T a) :
    0 < P.hitTime a ∧ (∀ t, 0 ≤ t → t < P.hitTime a → H.On γ u (T + t) (a.fwd t)) ∧
      P.RegularHit a ∧ ∃ b, P.step a = some b ∧ H.OnB γ u (T + P.hitTime a) b := by
  have hW := H.glued.wellFormed
  have hv : a.vel ≠ 0 := by rw [h.vel]; exact hu
  have hT := hitTime_pos_of_mem hW a hv h.mem
  have hin : ∀ t, 0 ≤ t → t < P.hitTime a → a.pos + t • u ∈ P.piece a.piece := fun t h0 ht => by
    rcases h0.eq_or_lt with rfl | h0
    · simpa using h.mem
    · have := mem_piece_of_lt_hitTime a h0 ht; rwa [h.vel] at this
  have hav : P.AvoidsMarked a := by
    intro q hq t ht htq
    rw [h.vel] at htq
    have hfin : {t : ℝ | t ∈ Ioc 0 (P.hitTime a) ∧ a.pos + t • u ∈ P.marked a.piece}.Finite := by
      refine ((P.marked a.piece).finite_toSet.preimage (f := fun t : ℝ => a.pos + t • u)
        fun t _ t' _ e => ?_).subset fun t ht => ht.2
      exact smul_left_injective ℝ hu (add_left_cancel e)
    obtain ⟨τ, ⟨h1, h2⟩, h3⟩ := Set.exists_min_image _ id hfin
      ⟨t, ht, by rw [htq]; exact hq⟩
    refine (h.no_obstacle hγ h1.1 fun t h0 ht => ⟨hin t h0 (ht.trans_le h1.2), fun hm => ?_⟩).2
      (Or.inl (Or.inl h2))
    rcases h0.eq_or_lt with rfl | h0
    · exact h.notMem (by simpa using hm)
    · exact absurd (h3 _ ⟨⟨h0, ht.le.trans h1.2⟩, hm⟩) (not_le.2 ht)
  have hfree : ∀ t, 0 ≤ t → t < P.hitTime a → a.pos + t • u ∈ P.piece a.piece \ P.marked a.piece :=
    fun t h0 ht => ⟨hin t h0 ht, fun hm => by
      rcases h0.eq_or_lt with rfl | h0
      · exact h.notMem (by simpa using hm)
      · exact hav _ hm t ⟨h0, ht.le⟩ (by rw [h.vel])⟩
  obtain ⟨hfol, hobs⟩ := h.no_obstacle hγ hT hfree
  have hon : ∀ t, 0 ≤ t → t < P.hitTime a → H.On γ u (T + t) (a.fwd t) := fun t h0 ht => by
    have e1 : (a.fwd t).pos = a.pos + t • u := by rw [State.fwd_pos, h.vel]
    exact ⟨h.vel, by rw [e1]; exact (hfree t h0 ht).1, by rw [e1]; exact (hfree t h0 ht).2,
      by rw [e1]; exact hfol t h0 ht⟩
  have hhp : P.hitPoint a = a.pos + P.hitTime a • u := by rw [hitPoint_eq, h.vel]
  -- the side
  obtain ⟨e, he, hp⟩ : ∃ e ∈ P.sides a.piece, P.hitPoint a ∈ openSegment ℝ e.1 e.2 := by
    have hfr := hitPoint_mem_frontier hW a hv hT
    rw [hW.frontier_eq] at hfr
    obtain ⟨e, he, hp⟩ := mem_iUnion₂.1 hfr
    refine ⟨e, he, ?_⟩
    rw [← insert_endpoints_openSegment] at hp
    rcases hp with hp | hp | hp
    · exact absurd (Or.inl (Or.inr ⟨e, he, by rw [← hhp]; exact hp.symm⟩)) hobs
    · exact absurd (Or.inr ⟨e, he, by rw [← hhp]; exact hp.symm⟩) hobs
    · exact hp
  refine ⟨hT, hon, ⟨hav, e, he, hp⟩, P.cross a e, ?_, ?_⟩
  · rw [PolySystem.step_eq hW a hav he hp, H.glued.lin_eq _ _ he]; rfl
  have hentry := cross_isEntryG H.glued hT hv he hp
  obtain ⟨ε, D, hD⟩ := H.side a.piece e he _ hp u ⟨P.hitTime a, hT, fun t h0 ht => by
    have := hin (P.hitTime a - t) (by linarith) (by linarith)
    rwa [show P.hitPoint a - t • u = a.pos + (P.hitTime a - t) • u by rw [hhp]; module]⟩
  have hun := norm_pos_iff.2 hu
  have hsm : ∀ t : ℝ, |t| < ε / ‖u‖ → ‖t • u‖ < ε := fun t ht => by
    rw [norm_smul, Real.norm_eq_abs]; exact (lt_div_iff₀ hun).1 ht
  have hεu : 0 < ε / ‖u‖ := div_pos hD.pos hun
  have hsq : 0 < (u / (e.2 - e.1)).im ^ 2 := by have := hD.ne; positivity
  set t₀ := -(min (P.hitTime a) (ε / ‖u‖) / 2) with ht₀
  have hm := lt_min hT hεu
  have hm1 := min_le_left (P.hitTime a) (ε / ‖u‖)
  have hm2 := min_le_right (P.hitTime a) (ε / ‖u‖)
  have key := hD.flat.follow hγ (T := T + P.hitTime a) (w := 0) (a := -(ε / ‖u‖)) (b := ε / ‖u‖)
    (t₀ := t₀) (fun t ht => by
      rw [zero_add, mem_ball_zero_iff]; exact hsm t (abs_lt.2 ht))
    ⟨by linarith, by linarith⟩ (by
      have h1 := (hD.left (t₀ • u) (hsm _ (by rw [abs_lt]; constructor <;> linarith)) (by
        rw [im_smul_div]; nlinarith)).2.2
      rw [zero_add, h1, add_assoc, hfol _ (by linarith) (by linarith), hhp]
      congr 1; module)
  refine ⟨h.vel, ⟨_, hentry⟩, ε / ‖u‖, hεu, fun t h0 ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hD.right (t • u) (hsm t (by rwa [abs_of_pos h0])) (by
    rw [im_smul_div]; nlinarith)
  have h4 := key t ⟨by linarith, ht⟩
  rw [zero_add, h3] at h4
  have h5 : ((P.cross a e).fwd t).pos = P.hitPoint a + P.shift a.piece e + t • u := by
    rw [State.fwd_pos]; show _ + t • a.vel = _; rw [h.vel]; rfl
  exact ⟨h.vel, by rw [h5]; exact h1, by rw [h5]; exact h2, by rw [h5]; exact h4⟩

/-- one leg from a boundary state -/
theorem OnB.leg (hγ : Sat18.IsGeo α γ (s • u)) (hu : u ≠ 0) (h : H.OnB γ u T b) :
    0 < P.hitTime b ∧ (∀ t, 0 < t → t < P.hitTime b → H.On γ u (T + t) (b.fwd t)) ∧
      P.RegularHit b ∧ ∃ b', P.step b = some b' ∧ H.OnB γ u (T + P.hitTime b) b' := by
  have hW := H.glued.wellFormed
  have hv : b.vel ≠ 0 := by rw [h.vel]; exact hu
  obtain ⟨e₀, he₀⟩ := h.entry
  have hT := he₀.hitTime_pos
  obtain ⟨δ, hδ, hon⟩ := h.on
  obtain ⟨t₀, ht₀, ht₀δ, ht₀T⟩ : ∃ t₀, 0 < t₀ ∧ t₀ < δ ∧ t₀ < P.hitTime b := by
    have := lt_min hδ hT
    exact ⟨min δ (P.hitTime b) / 2, half_pos this, by linarith [min_le_left δ (P.hitTime b)],
      by linarith [min_le_right δ (P.hitTime b)]⟩
  obtain ⟨h1, h2, h3, b', hb', hB⟩ := (hon t₀ ht₀ ht₀δ).leg hγ hu
  have hht := hitTime_fwd hW b hv ht₀.le ht₀T
  have hall : ∀ t, 0 < t → t < P.hitTime b → H.On γ u (T + t) (b.fwd t) := fun t h0 ht => by
    rcases lt_or_ge t t₀ with h4 | h4
    · exact hon t h0 (h4.trans ht₀δ)
    · have := h2 (t - t₀) (by linarith) (by rw [hht]; linarith)
      rwa [show T + t₀ + (t - t₀) = T + t by ring, show (b.fwd t₀).fwd (t - t₀) = b.fwd t from
        State.ext rfl (by simp only [State.fwd_pos, State.fwd_vel]; module) rfl] at this
  have hreg : P.RegularHit b := by
    obtain ⟨-, e, he, hp⟩ := h3
    rw [hitPoint_fwd hW b hv ht₀.le ht₀T] at hp
    refine ⟨fun q hq t ht htq => ?_, e, he, hp⟩
    rcases ht.2.lt_or_eq with h4 | h4
    · exact (hall t ht.1 h4).notMem (by rw [State.fwd_pos, htq]; exact hq)
    · refine hitPoint_not_mem hW b hv ?_
      rw [hitPoint_eq, ← h4, htq]; exact hW.marked_subset _ hq
  refine ⟨hT, hall, hreg, b', ?_, ?_⟩
  · rw [← hb', step_fwd hW b hv ht₀.le ht₀T hreg]
  · rw [hht, show T + t₀ + (P.hitTime b - t₀) = T + P.hitTime b by ring] at hB; exact hB

end Laid

end Sat18Cnt
end RationalBilliards
