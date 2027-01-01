/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.LaidSurfaceFamilies
import RationalBilliards.Sec14_Billiards.OrbitsBetweenCorners
import RationalBilliards.Sec14_Billiards.SaddleConnections

/-!
# Trajectories from corner to corner are saddle connections

`H : Laid P α s`: the surface of `α` is glued from the pieces of `P`, lengths multiplied by `s`,
slits allowed, and `P` has no marked points in its pieces.

* `isSaddle_of_geo`: a geodesic on an interval whose ends tend to the marked points is a saddle
  connection;
* `saddle_param_unique`: the holonomy and the open segment determine the parametrization;
* `Laid.exists_saddle`: **a trajectory of `P` from corner to corner of length `ℓ` and direction `u`
  is a saddle connection of holonomy `ℓ s u`**.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat18Cnt

open PolySystem Sat18 Moduli

/-- a path that tends to a finite set tends to one of its points -/
lemma exists_tendsto_of_nhdsSet {X : Type*} [TopologicalSpace X] [T2Space X] {F : Set X}
    (hF : F.Finite) {f : ℝ → X} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Ioo a b))
    (h : Tendsto f (𝓝[>] a) (𝓝ˢ F)) : ∃ p ∈ F, Tendsto f (𝓝[>] a) (𝓝 p) := by
  obtain ⟨U, hU, hd⟩ := hF.t2_separation
  have h1 : (⋃ p ∈ F, U p) ∈ 𝓝ˢ F := by
    refine (isOpen_biUnion fun p _ => (hU p).2).mem_nhdsSet.2 fun p hp => ?_
    exact mem_iUnion₂.2 ⟨p, hp, (hU p).1⟩
  obtain ⟨b', hb', hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h h1)
  have hb'a : a < b' := hb'
  set d := min b b' with hdd
  have had : a < d := lt_min hab hb'a
  have hpre : IsPreconnected (f '' Ioo a d) :=
    isPreconnected_Ioo.image _ (hf.mono (Ioo_subset_Ioo_right (min_le_left _ _)))
  have hcov : f '' Ioo a d ⊆ ⋃ p ∈ F, U p := by
    rintro _ ⟨t, ht, rfl⟩
    exact hsub ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  obtain ⟨t₀, ht₀⟩ := exists_between had
  obtain ⟨p, hp, hpt⟩ := mem_iUnion₂.1 (hcov (mem_image_of_mem f ht₀))
  have hW : IsOpen (⋃ q ∈ F \ {p}, U q) := isOpen_biUnion fun q _ => (hU q).2
  have hdis : Disjoint (U p) (⋃ q ∈ F \ {p}, U q) := by
    refine disjoint_iUnion₂_right.2 fun q hq => hd hp hq.1 fun h => hq.2 h.symm
  have hin : f '' Ioo a d ⊆ U p := by
    refine hpre.subset_left_of_subset_union (hU p).2 hW hdis (fun x hx => ?_)
      ⟨f t₀, mem_image_of_mem f ht₀, hpt⟩
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hcov hx)
    by_cases hqp : q = p
    · exact Or.inl (hqp ▸ hxq)
    · exact Or.inr (mem_iUnion₂.2 ⟨q, ⟨hq, hqp⟩, hxq⟩)
  refine ⟨p, hp, tendsto_nhds.2 fun V hV hpV => ?_⟩
  have h2 : (V ∪ ⋃ q ∈ F \ {p}, U q) ∈ 𝓝ˢ F := by
    refine (hV.union hW).mem_nhdsSet.2 fun q hq => ?_
    by_cases hqp : q = p
    · exact Or.inl (hqp ▸ hpV)
    · exact Or.inr (mem_iUnion₂.2 ⟨q, ⟨hq, hqp⟩, (hU q).1⟩)
  filter_upwards [h h2, Ioo_mem_nhdsGT had] with t ht ht'
  rcases ht with ht | ht
  · exact ht
  · exact absurd ht (disjoint_left.1 hdis (hin (mem_image_of_mem f ht')))

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ} {s : ℝ} {ι : Type*}
  {P : PolySystem ι}

/-! ### Saddle connections as geodesics on an interval -/

lemma _root_.RationalBilliards.IsSaddleConnection.geoAt_of_mem {γ : ℝ → S₀} {v : ℂ}
    (h : IsSaddleConnection α γ v) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : GeoAt α γ v t :=
  ⟨h.interior t ht, h.mdifferentiableAt t ht, h.velocity t ht⟩

/-- **a geodesic on an open interval whose ends tend to the marked points is a saddle
connection** -/
theorem isSaddle_of_geo {G : ℝ → S₀} {v : ℂ} {L : ℝ} (hL : 0 < L) (hv : v ≠ 0)
    (hG : ∀ t ∈ Ioo 0 L, GeoAt α G v t) (h0 : Tendsto G (𝓝[>] 0) (𝓝ˢ (range p₀)))
    (h1 : Tendsto G (𝓝[<] L) (𝓝ˢ (range p₀))) :
    ∃ γ, IsSaddleConnection α γ (L * v) ∧ ∀ r ∈ Ioo (0 : ℝ) 1, γ r = G (L * r) := by
  have hc : ContinuousOn G (Ioo 0 L) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  obtain ⟨p, hp, hp0⟩ := exists_tendsto_of_nhdsSet (finite_range p₀) hL hc h0
  obtain ⟨q, hq, hq0⟩ := exists_tendsto_of_nhdsSet (finite_range p₀) (f := fun t => G (L - t)) hL
    (hc.comp (f := fun t : ℝ => L - t) (by fun_prop)
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (h1.comp (tendsto_nhdsWithin_iff.2 ⟨by
      have := ((by fun_prop : Continuous fun t : ℝ => L - t).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this, by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have : (0 : ℝ) < t := ht
      show L - t < L
      linarith⟩))
  have hq1 : Tendsto G (𝓝[<] L) (𝓝 q) := by
    have h2 : Tendsto (fun t : ℝ => L - t) (𝓝[<] L) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨by
      have := ((by fun_prop : Continuous fun t : ℝ => L - t).tendsto L).mono_left
        (nhdsWithin_le_nhds (s := Iio L))
      simpa using this, by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have : t < L := ht
      show (0 : ℝ) < L - t
      linarith⟩
    simpa [Function.comp_def] using hq0.comp h2
  classical
  let γ : ℝ → S₀ := fun r => if r ≤ 0 then p else if 1 ≤ r then q else G (L * r)
  have hγ : ∀ r ∈ Ioo (0 : ℝ) 1, γ r = G (L * r) := fun r hr => by
    simp only [γ, not_le.2 hr.1, not_le.2 hr.2, ↓reduceIte]
  have hγ0 : γ 0 = p := by simp only [γ, le_refl, ↓reduceIte]
  have hγ1 : γ 1 = q := by simp only [γ, not_le.2 (zero_lt_one (α := ℝ)), le_refl, ↓reduceIte]
  have hgeo : ∀ r ∈ Ioo (0 : ℝ) 1, GeoAt α γ (L * v) r := fun r hr => by
    have h2 : GeoAt α G v (L * r + 0) := by
      rw [add_zero]
      exact hG _ ⟨mul_pos hL hr.1, by nlinarith [hr.2]⟩
    have h3 := h2.affine
    simp only [add_zero] at h3
    refine h3.congr ?_
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with r' hr' using hγ r' hr'
  refine ⟨γ, ⟨fun r hr => ?_, by rw [hγ0]; exact hp, by rw [hγ1]; exact hq,
    fun r hr => (hgeo r hr).avoid, mul_ne_zero (by exact_mod_cast hL.ne') hv,
    fun r hr => (hgeo r hr).diff, fun r hr => (hgeo r hr).vel⟩, hγ⟩
  rcases hr.1.eq_or_lt with rfl | hr0
  · have h2 : Tendsto (fun r : ℝ => G (L * r)) (𝓝[>] 0) (𝓝 p) := by
      refine hp0.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have := ((by fun_prop : Continuous fun t : ℝ => L * t).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hL ht
    have h3 : ContinuousWithinAt γ (Ioi 0) 0 := by
      show Tendsto γ _ (𝓝 (γ 0))
      rw [hγ0]
      refine h2.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr using (hγ r hr).symm
    exact (continuousWithinAt_Ioi_iff_Ici.1 h3).mono Icc_subset_Ici_self
  rcases hr.2.eq_or_lt with rfl | hr1
  · have h2 : Tendsto (fun r : ℝ => G (L * r)) (𝓝[<] 1) (𝓝 q) := by
      refine hq1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have := ((by fun_prop : Continuous fun t : ℝ => L * t).tendsto 1).mono_left
          (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have : t < 1 := ht
        show L * t < L
        nlinarith
    have h3 : ContinuousWithinAt γ (Iio 1) 1 := by
      show Tendsto γ _ (𝓝 (γ 1))
      rw [hγ1]
      refine h2.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr using (hγ r hr).symm
    exact (continuousWithinAt_Iio_iff_Iic.1 h3).mono Icc_subset_Iic_self
  · exact (hgeo r ⟨hr0, hr1⟩).continuousAt.continuousWithinAt

lemma _root_.RationalBilliards.IsSaddleConnection.reverse {γ : ℝ → S₀} {v : ℂ}
    (h : IsSaddleConnection α γ v) : IsSaddleConnection α (fun t => γ (1 - t)) (-v) := by
  have hgeo : ∀ t ∈ Ioo (0 : ℝ) 1, GeoAt α (fun t => γ (1 - t)) (-v) t := fun t ht => by
    have h1 : GeoAt α γ v (-1 * t + 1) := h.geoAt_of_mem ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h2 := h1.affine
    push_cast at h2
    rw [neg_one_mul] at h2
    refine h2.congr (Eventually.of_forall fun t => ?_)
    show γ _ = γ _
    congr 1; ring
  refine ⟨h.continuousOn.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    ?_, ?_, fun t ht => (hgeo t ht).avoid, neg_ne_zero.2 h.ne_zero, fun t ht => (hgeo t ht).diff,
    fun t ht => (hgeo t ht).vel⟩
  · show γ (1 - 0) ∈ _; rw [sub_zero]; exact h.right
  · show γ (1 - 1) ∈ _; rw [sub_self]; exact h.left

/-- the reversed saddle connection has the same open segment -/
lemma image_one_sub {X : Type*} (γ : ℝ → X) :
    (fun t => γ (1 - t)) '' Ioo (0 : ℝ) 1 = γ '' Ioo (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩

/-- two saddle connections of the same holonomy that meet are the same, at the same time -/
theorem saddle_eqOn {γ γ' : ℝ → S₀} {v : ℂ} (h : IsSaddleConnection α γ v)
    (h' : IsSaddleConnection α γ' v) {r r' : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hr' : r' ∈ Ioo (0 : ℝ) 1)
    (he : γ r = γ' r') : EqOn γ γ' (Ioo 0 1) := by
  have key : ∀ {γ γ' : ℝ → S₀} {r r' : ℝ}, IsSaddleConnection α γ v → IsSaddleConnection α γ' v →
      r ∈ Ioo (0 : ℝ) 1 → r' ∈ Ioo (0 : ℝ) 1 → γ r = γ' r' → ¬ r < r' := by
    intro γ γ' r r' h h' hr hr' he hlt
    set δ := r' - r with hδ
    have hδ0 : 0 < δ := sub_pos.2 hlt
    have hδ1 : δ < 1 := by linarith [hr.1, hr'.2]
    have h1 : EqOn γ (fun t => γ' (t + δ)) (Ioo 0 (1 - δ)) :=
      eqOn_of_geo isOpen_Ioo isPreconnected_Ioo
        (fun t ht => h.geoAt_of_mem ⟨ht.1, by linarith [ht.2]⟩)
        (fun t ht => GeoAt.shift (h'.geoAt_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩))
        (t₀ := r) ⟨hr.1, by linarith [hr'.2]⟩ (by rw [he]; congr 1; rw [hδ]; ring)
    have h2 : Tendsto γ (𝓝[<] (1 - δ)) (𝓝 (γ (1 - δ))) :=
      (h.geoAt_of_mem (t := 1 - δ) ⟨by linarith, by linarith⟩).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have h3 : Tendsto (fun t => γ' (t + δ)) (𝓝[<] (1 - δ)) (𝓝 (γ' 1)) := by
      refine ((h'.continuousOn 1 ⟨zero_le_one, le_rfl⟩).tendsto).comp
        (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have := ((by fun_prop : Continuous fun t : ℝ => t + δ).tendsto (1 - δ)).mono_left
          (nhdsWithin_le_nhds (s := Iio (1 - δ)))
        simpa using this
      · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 - δ by linarith)] with t ht
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h4 : γ (1 - δ) = γ' 1 := by
      refine tendsto_nhds_unique (h2.congr' ?_) h3
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 - δ by linarith)] with t ht using h1 ht
    exact h.interior (1 - δ) ⟨by linarith, by linarith⟩ (h4 ▸ h'.right)
  obtain rfl : r = r' :=
    le_antisymm (not_lt.1 (key h' h hr' hr he.symm)) (not_lt.1 (key h h' hr hr' he))
  exact eqOn_of_geo isOpen_Ioo isPreconnected_Ioo (fun t ht => h.geoAt_of_mem ht)
    (fun t ht => h'.geoAt_of_mem ht) hr he

/-- **the holonomy and the open segment determine the parametrization** -/
theorem saddle_param_unique {γ γ' : ℝ → S₀} {v : ℂ} (h : IsSaddleConnection α γ v)
    (h' : IsSaddleConnection α γ' v) (he : γ '' Ioo (0 : ℝ) 1 = γ' '' Ioo (0 : ℝ) 1) :
    EqOn γ γ' (Ioo 0 1) := by
  have h1 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨r', hr', h2⟩ := (he ▸ mem_image_of_mem γ h1 : γ (1 / 2) ∈ γ' '' Ioo (0 : ℝ) 1)
  exact saddle_eqOn h h' h1 hr' h2.symm

/-! ### From trajectories to saddle connections -/

namespace Laid

variable (H : Laid P α s)

/-- along a straight segment that runs in a piece to a corner, the surface point tends to the marked
points -/
lemma tendsto_corner {i : ι} {q : ℂ} (hq : q ∈ P.obstacles i) {f : ℝ → ℂ} {l : Filter ℝ}
    (hf : Tendsto f l (𝓝 q)) (hin : ∀ᶠ t in l, f t ∈ P.piece i \ P.marked i) :
    Tendsto (fun t => H.Φ i (f t)) l (𝓝ˢ (range p₀)) :=
  (H.corner i q hq).comp (tendsto_nhdsWithin_iff.2 ⟨hf, hin⟩)

/-- **a trajectory of `P` from corner to corner is a saddle connection**: length `ℓ` and direction
`u` give the holonomy `ℓ s u`, and near its start the saddle connection is the image of the first
leg -/
theorem exists_saddle (hM : ∀ i, P.marked i = ∅) {c x : State ι} {k : ℕ} {ℓ : ℝ}
    (h : P.IsConn c k x ℓ) : 0 < ℓ ∧ ∃ γ, IsSaddleConnection α γ (ℓ * (s • c.vel)) ∧
      ∀ t ∈ Ioo 0 (P.hitTime c), γ (t / ℓ) = H.Φ c.piece (c.pos + t • c.vel) := by
  classical
  have hS := H.glued
  have hW := hS.wellFormed
  have hs := H.pos
  have hu : c.vel ≠ 0 := norm_ne_zero_iff.1 (by rw [h.norm]; exact one_ne_zero)
  obtain ⟨y, e, hy0, hyk, hy, he⟩ := exists_states hS h.enter (obstacle_not_mem hW hM h.start)
    h.orbit
  set u := c.vel with hudef
  have hbv : ∀ j ≤ k, (y j).vel = u := fun j hj => (hy j hj).2.1
  -- the flat disk at the end of a leg
  have hdisc : ∀ j, ∃ ε D, j < k →
      SideDisc P α s H.Φ (y j).piece (e j) (P.hitPoint (y j)) u ε D := by
    intro j
    by_cases hj : j < k
    · obtain ⟨a1, a2, -, -⟩ := he j hj
      obtain ⟨-, -, b2, -⟩ := hy j hj.le
      obtain ⟨ε, D, hD⟩ := H.side _ _ a1 _ a2 u ⟨_, b2, fun t h0 ht => by
        have := mem_piece_of_lt_hitTime (y j) (t := P.hitTime (y j) - t) (by linarith)
          (by linarith)
        rwa [hbv j hj.le, show (y j).pos + (P.hitTime (y j) - t) • u = P.hitPoint (y j) - t • u by
          rw [hitPoint_eq, hbv j hj.le]; module] at this⟩
      exact ⟨ε, D, fun _ => hD⟩
    · exact ⟨1, fun _ => H.Φ c.piece 0, fun h => absurd h hj⟩
  choose ε D hD using hdisc
  -- the crossing times
  let hh : ℕ → ℝ := fun j => if j ≤ k then P.hitTime (y j) else 1
  have hhj : ∀ j ≤ k, hh j = P.hitTime (y j) := fun j hj => by simp only [hh, hj, ↓reduceIte]
  have hhpos : ∀ j, 0 < hh j := fun j => by
    by_cases hj : j ≤ k
    · rw [hhj j hj]; exact (hy j hj).2.2.1
    · simp only [hh, hj, ↓reduceIte]; exact one_pos
  let τ : ℕ → ℝ := fun j => ∑ i ∈ Finset.range j, hh i
  have hτs : ∀ j, τ (j + 1) = τ j + hh j := fun j => Finset.sum_range_succ _ _
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hmono : StrictMono τ := strictMono_nat_of_lt_succ fun j => by
    rw [hτs]; linarith [hhpos j]
  have hℓ : τ (k + 1) = ℓ := by
    rw [h.len]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [hhj j hj', (hy j hj').1]
    show _ = P.hitTime (y j) * ‖(y j).vel‖
    rw [hbv j hj', h.norm, mul_one]
  have hL : 0 < ℓ := by rw [← hℓ, ← hτ0]; exact hmono (Nat.succ_pos _)
  have hfree : ∀ j ≤ k, ∀ t, 0 < t → t < hh j →
      (y j).pos + t • u ∈ P.piece (y j).piece \ P.marked (y j).piece := fun j hj t h0 ht => by
    rw [hhj j hj] at ht
    refine ⟨by have := mem_piece_of_lt_hitTime (y j) h0 ht; rwa [hbv j hj] at this, ?_⟩
    rw [hM]; simp
  -- the point of the surface at the time `t`
  let R : ℝ → S₀ → Prop := fun t z =>
    (∃ j ≤ k, τ j < t ∧ t < τ (j + 1) ∧ z = H.Φ (y j).piece ((y j).pos + (t - τ j) • u)) ∨
      ∃ j < k, t = τ (j + 1) ∧ z = D j 0
  have hRex : ∀ t, ∃ z, t ∈ Ioo 0 ℓ → R t z := fun t => by
    by_cases ht : t ∈ Ioo 0 ℓ
    · have h1 : ∃ j, t ≤ τ (j + 1) := ⟨k, by rw [hℓ]; exact ht.2.le⟩
      have h2 := Nat.find_spec h1
      have h4 : Nat.find h1 ≤ k := Nat.find_min' h1 (by rw [hℓ]; exact ht.2.le)
      have h3 : τ (Nat.find h1) < t := by
        cases hj : Nat.find h1 with
        | zero => rw [hτ0]; exact ht.1
        | succ j => exact not_le.1 (Nat.find_min h1 (by rw [hj]; exact j.lt_succ_self))
      rcases h2.lt_or_eq with h2 | h2
      · exact ⟨_, fun _ => Or.inl ⟨_, h4, h3, h2, rfl⟩⟩
      · refine ⟨_, fun _ => Or.inr ⟨_, ?_, h2, rfl⟩⟩
        refine lt_of_le_of_ne h4 fun h5 => ?_
        rw [h5, hℓ] at h2; exact ht.2.ne h2
    · exact ⟨H.Φ c.piece 0, fun h => absurd h ht⟩
  have hRu : ∀ t z z', R t z → R t z' → z = z' := by
    have hlt : ∀ {i j t}, τ i < t → t < τ (j + 1) → i ≤ j := fun h h' =>
      Nat.lt_succ_iff.1 (hmono.lt_iff_lt.1 (h.trans h'))
    rintro t z z' (⟨i, -, h1, h2, rfl⟩ | ⟨i, -, h1, rfl⟩) (⟨j, -, h3, h4, rfl⟩ | ⟨j, -, h3, rfl⟩)
    · obtain rfl : i = j := le_antisymm (hlt h1 h4) (hlt h3 h2); rfl
    · exfalso; subst h3
      have a1 := hmono.lt_iff_lt.1 h1
      have a2 := hmono.lt_iff_lt.1 h2
      omega
    · exfalso; subst h1
      have a1 := hmono.lt_iff_lt.1 h3
      have a2 := hmono.lt_iff_lt.1 h4
      omega
    · obtain rfl : i = j := by
        have := hmono.injective (h1.symm.trans h3); omega
      rfl
  choose G hG using hRex
  have hGeq : ∀ t z, t ∈ Ioo 0 ℓ → R t z → G t = z := fun t z ht h => hRu t _ _ (hG t ht) h
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hgeo : ∀ t ∈ Ioo 0 ℓ, GeoAt α G (s • u) t := by
    intro t ht
    have hnear := Ioo_mem_nhds ht.1 ht.2
    rcases hG t ht with ⟨j, hj, h1, h2, -⟩ | ⟨j, hj, h1, -⟩
    · have h3 : GeoAt α (fun t' : ℝ => H.Φ (y j).piece ((y j).pos + (t' - τ j) • u)) (s • u) t := by
        have h4 := (H.flat (y j).piece).at (w := (y j).pos) (v := u) (t := t + -τ j)
          (hfree j hj _ (by linarith) (by rw [hτs] at h2; linarith))
        simpa only [sub_eq_add_neg] using GeoAt.shift h4
      refine h3.congr ?_
      filter_upwards [Ioo_mem_nhds h1 h2, hnear] with t' ht' h0
      exact hGeq t' _ h0 (Or.inl ⟨j, hj, ht'.1, ht'.2, rfl⟩)
    · have hDc := hD j hj
      have h3 : GeoAt α (fun t' : ℝ => D j (0 + (t' - t) • u)) (s • u) t := by
        have h4 := hDc.flat.at (w := 0) (v := u) (t := t + -t)
          (by rw [add_neg_cancel, zero_smul, add_zero]; exact mem_ball_self hDc.pos)
        simpa only [sub_eq_add_neg] using GeoAt.shift h4
      refine h3.congr ?_
      have hη : 0 < min (ε j / ‖u‖) (min (hh j) (hh (j + 1))) :=
        lt_min (div_pos hDc.pos hun) (lt_min (hhpos j) (hhpos (j + 1)))
      have hsq : 0 < (u / ((e j).2 - (e j).1)).im ^ 2 := by
        have := hDc.ne; positivity
      filter_upwards [ball_mem_nhds t hη, hnear] with t' ht' h0
      rw [mem_ball, Real.dist_eq] at ht'
      have a1 := ht'.trans_le (min_le_left _ _)
      have a2 := ht'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have a3 := ht'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have a4 : ‖(t' - t) • u‖ < ε j := by
        rw [norm_smul, Real.norm_eq_abs]; exact (lt_div_iff₀ hun).1 a1
      rw [abs_lt] at a2 a3
      have hτk := hτs j
      have hτk' := hτs (j + 1)
      rw [zero_add]
      rcases lt_trichotomy t' t with h5 | h5 | h5
      · rw [(hDc.left _ a4 (by rw [im_smul_div]; nlinarith)).2.2]
        refine hGeq t' _ h0 (Or.inl ⟨j, hj.le, by linarith, by linarith, ?_⟩)
        rw [hitPoint_eq, hbv j hj.le]; congr 1
        rw [h1, hτk, hhj j hj.le]; module
      · rw [h5, sub_self, zero_smul]
        exact hGeq t _ ht (Or.inr ⟨j, hj, h1, rfl⟩)
      · rw [(hDc.right _ a4 (by rw [im_smul_div]; nlinarith)).2.2]
        refine hGeq t' _ h0 (Or.inl ⟨j + 1, hj, by linarith, by linarith, ?_⟩)
        rw [(he j hj).2.2.1, ← h1]; rfl
  -- the first and the last leg
  have hfirst : ∀ t ∈ Ioo 0 (P.hitTime c), G t = H.Φ c.piece (c.pos + t • u) := fun t ht => by
    have h1 : hh 0 = P.hitTime c := by rw [hhj 0 (Nat.zero_le _), hy0]
    have h2 : τ (0 + 1) = P.hitTime c := by rw [hτs, hτ0, h1, zero_add]
    refine hGeq t _ ⟨ht.1, ht.2.trans_le ?_⟩ (Or.inl ⟨0, Nat.zero_le _, by rw [hτ0]; exact ht.1,
      by rw [h2]; exact ht.2, by rw [hy0, hτ0, sub_zero]⟩)
    rw [← h2, ← hℓ]; exact hmono.monotone (by omega)
  have hhk : hh k = P.hitTime x := by rw [hhj k le_rfl, hyk]
  have hℓk : ℓ = τ k + P.hitTime x := by rw [← hℓ, hτs, hhk]
  have hkpos : 0 < P.hitTime x := by rw [← hhk]; exact hhpos k
  have hτk0 : 0 ≤ τ k := by rw [← hτ0]; exact hmono.monotone (Nat.zero_le _)
  have h0 : Tendsto G (𝓝[>] 0) (𝓝ˢ (range p₀)) := by
    refine (H.tendsto_corner h.start (f := fun t : ℝ => c.pos + t • u) (l := 𝓝[>] 0)
      ?_ ?_).congr' ?_
    · have := ((by fun_prop : Continuous fun t : ℝ => c.pos + t • u).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    · filter_upwards [Ioo_mem_nhdsGT h.enter] with t ht
      have := hfree 0 (Nat.zero_le _) t ht.1 (by rw [hhj 0 (Nat.zero_le _), hy0]; exact ht.2)
      rwa [hy0] at this
    · filter_upwards [Ioo_mem_nhdsGT h.enter] with t ht using (hfirst t ht).symm
  have h1 : Tendsto G (𝓝[<] ℓ) (𝓝ˢ (range p₀)) := by
    refine (H.tendsto_corner h.stop (f := fun t : ℝ => x.pos + (t - τ k) • u) (l := 𝓝[<] ℓ)
      ?_ ?_).congr' ?_
    · have := ((by fun_prop : Continuous fun t : ℝ => x.pos + (t - τ k) • u).tendsto ℓ).mono_left
        (nhdsWithin_le_nhds (s := Iio ℓ))
      rwa [hℓk, add_sub_cancel_left, show x.pos + P.hitTime x • u = P.hitPoint x by
        rw [hitPoint_eq, ← hyk, hbv k le_rfl], ← hℓk] at this
    · filter_upwards [Ioo_mem_nhdsLT (show τ k < ℓ by linarith)] with t ht
      have := hfree k le_rfl (t - τ k) (by linarith [ht.1]) (by rw [hhk]; linarith [ht.2])
      rwa [hyk] at this
    · filter_upwards [Ioo_mem_nhdsLT (show τ k < ℓ by linarith)] with t ht
      refine (hGeq t _ ⟨hτk0.trans_lt ht.1, ht.2⟩ (Or.inl ⟨k, le_rfl, ht.1, by rw [hℓ]; exact ht.2,
        by rw [hyk]⟩)).symm
  obtain ⟨γ, hγ, hγG⟩ := isSaddle_of_geo hL (smul_ne_zero hs.ne' hu) hgeo h0 h1
  refine ⟨hL, γ, hγ, fun t ht => ?_⟩
  have h2 : t < ℓ := ht.2.trans_le (by
    have h2 : τ (0 + 1) = P.hitTime c := by rw [hτs, hτ0, zero_add, hhj 0 (Nat.zero_le _), hy0]
    rw [← h2, ← hℓ]; exact hmono.monotone (by omega))
  rw [hγG _ ⟨div_pos ht.1 hL, (div_lt_one hL).2 h2⟩, mul_div_cancel₀ _ hL.ne']
  exact hfirst t ht

end Laid

end Sat18Cnt
end RationalBilliards
