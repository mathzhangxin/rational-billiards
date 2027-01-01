/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.PolygonalSurface
import RationalBilliards.Strata.ConePointChart

/-!
# The charts of the surface of a polygonal system

`IsConeChart x n ρ e`: `e` is a chart at `x` with `e x = 0`, on the points at distance less than `ρ`
from `x`, and `e ^ n` is the difference of the positions in the plane: for `n = 1` the flat chart,
in
general the chart at a cone point of angle `2 π n`.

* `exists_chart_interior`: the chart at a point inside a piece;
* `exists_chart_frontier`: the chart at a point on the boundary of the pieces.  The angles of the
  pieces around the point add up to `2 π n`.
-/

open Set Filter Topology Metric Function

namespace RationalBilliards
namespace Sat18

open PolySystem

variable {ι : Type} {S : PolySystem ι}

/-- (D) a chart at `x` whose `n`-th power is the difference of the positions in the plane -/
structure IsConeChart (x : Surf S) (n : ℕ) (ρ : ℝ) (e : OpenPartialHomeomorph (Surf S) ℂ) :
    Prop where
  pos : 0 < ρ
  ne : n ≠ 0
  /-- the points of the pieces that represent `x` are far from each other -/
  sep : ∀ q q' : Pt S, prj q = x → prj q' = x → q.1 = q'.1 → q ≠ q' → 2 * ρ < ‖q.2.1 - q'.2.1‖
  /-- the domain is the disc of radius `ρ` about `x` -/
  mem_iff : ∀ p : Pt S, prj p ∈ e.source ↔ ∃ q : Pt S, prj q = x ∧ q.1 = p.1 ∧
    ‖p.2.1 - q.2.1‖ < ρ
  /-- the power is the difference of the positions -/
  pow : ∀ p q : Pt S, prj q = x → q.1 = p.1 → ‖p.2.1 - q.2.1‖ < ρ → e (prj p) ^ n = p.2.1 - q.2.1

namespace IsConeChart

variable {x : Surf S} {n : ℕ} {ρ : ℝ} {e : OpenPartialHomeomorph (Surf S) ℂ}

lemma mem (h : IsConeChart x n ρ e) : x ∈ e.source := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  exact (h.mem_iff p).2 ⟨p, rfl, rfl, by simpa using h.pos⟩

lemma centre (h : IsConeChart x n ρ e) : e x = 0 := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  have := h.pow p p rfl rfl (by simpa using h.pos)
  rw [sub_self] at this
  exact (pow_eq_zero_iff h.ne).1 this

/-- **two charts have the same developing map up to a constant** near a common point -/
theorem compat (hS : S.IsTranslationSurface) (hU : S.SimpleCorners) [Finite ι]
    (h : IsConeChart x n ρ e) {x' : Surf S} {n' : ℕ} {ρ' : ℝ}
    {e' : OpenPartialHomeomorph (Surf S) ℂ} (h' : IsConeChart x' n' ρ' e') {w : Surf S}
    (hw : w ∈ e.source) (hw' : w ∈ e'.source) :
    ∀ᶠ y in 𝓝 w, e y ^ n - e' y ^ n' = e w ^ n - e' w ^ n' := by
  let O : Set (Pt S) := {p | ∃ p₀ q q' : Pt S, prj p₀ = w ∧ prj q = x ∧ prj q' = x' ∧ q.1 = p₀.1 ∧
    q'.1 = p₀.1 ∧ p.1 = p₀.1 ∧ ‖p₀.2.1 - q.2.1‖ < ρ ∧ ‖p₀.2.1 - q'.2.1‖ < ρ' ∧
    ‖p.2.1 - q.2.1‖ < ρ ∧ ‖p.2.1 - q'.2.1‖ < ρ'}
  have hO : IsOpen O := by
    have h1 : O = ⋃ (p₀ : Pt S) (q : Pt S) (q' : Pt S) (_ : prj p₀ = w ∧ prj q = x ∧ prj q' = x' ∧
        q.1 = p₀.1 ∧ q'.1 = p₀.1 ∧ ‖p₀.2.1 - q.2.1‖ < ρ ∧ ‖p₀.2.1 - q'.2.1‖ < ρ'),
        ({p : Pt S | p.1 = p₀.1} ∩ {p | ‖p.2.1 - q.2.1‖ < ρ}) ∩ {p | ‖p.2.1 - q'.2.1‖ < ρ'} := by
      ext p
      simp only [O, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨p₀, q, q', a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
        exact ⟨p₀, q, q', ⟨a1, a2, a3, a4, a5, a7, a8⟩, ⟨a6, a9⟩, a10⟩
      · rintro ⟨p₀, q, q', ⟨a1, a2, a3, a4, a5, a7, a8⟩, ⟨a6, a9⟩, a10⟩
        exact ⟨p₀, q, q', a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
    rw [h1]
    refine isOpen_iUnion fun p₀ => isOpen_iUnion fun q => isOpen_iUnion fun q' =>
      isOpen_iUnion fun _ => ((isClopen_piece _).isOpen.inter ?_).inter ?_
    · exact isOpen_lt (continuous_pos.sub continuous_const).norm continuous_const
    · exact isOpen_lt (continuous_pos.sub continuous_const).norm continuous_const
  have hfib : prj ⁻¹' {w} ⊆ O := by
    intro p hp
    have hp : prj p = w := hp
    obtain ⟨q, a1, a2, a3⟩ := (h.mem_iff p).1 (hp ▸ hw)
    obtain ⟨q', b1, b2, b3⟩ := (h'.mem_iff p).1 (hp ▸ hw')
    exact ⟨p, q, q', hp, a1, b1, a2, b2, rfl, a3, b3, a3, b3⟩
  filter_upwards [eventually_fibre_subset (isClosedMap_mk hS hU) hO hfib] with y hy
  obtain ⟨p, rfl⟩ := mk_surjective y
  obtain ⟨p₀, q, q', a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
      hy (show p ∈ prj ⁻¹' {prj p} from rfl)
  rw [← a1, h.pow p q a2 (a4.trans a6.symm) a9, h'.pow p q' a3 (a5.trans a6.symm) a10,
    h.pow p₀ q a2 a4 a7, h'.pow p₀ q' a3 a5 a8]
  ring

end IsConeChart

section Charts

variable (hS : S.IsTranslationSurface) (hU : S.SimpleCorners) [Finite ι]

/-! ### Inside a piece -/

include hS hU in
/-- an open set of interior points has an open image -/
lemma isOpen_mk_image {O : Set (Pt S)} (hO : IsOpen O) (h : ∀ p ∈ O, p.2.1 ∈ S.piece p.1) :
    IsOpen (prj '' O) := by
  rw [← isQuotientMap_mk.isOpen_preimage]
  have : prj ⁻¹' (prj '' O) = O := by
    ext p
    constructor
    · rintro ⟨q, hq, h1⟩; exact eq_of_mk_eq hS hU (h q hq) h1 ▸ hq
    · exact fun hp => ⟨p, hp, rfl⟩
  rwa [this]

include hS hU in
/-- **the flat chart at a point inside a piece** -/
theorem exists_chart_interior (p : Pt S) (hp : p.2.1 ∈ S.piece p.1) :
    ∃ ρ e, IsConeChart (prj p) 1 ρ e := by
  classical
  have := t2Space_surf hS hU
  obtain ⟨i, v, hv⟩ := p
  dsimp only at hp
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hS.wellFormed.isOpen i) v hp
  let ρ := ε / 2
  have hρ : 0 < ρ := half_pos hε
  have hmem : ∀ z : ℂ, ‖z‖ ≤ ρ → v + z ∈ S.piece i := fun z hz => hb (by
    rw [mem_ball_iff_norm, add_sub_cancel_left]; exact hz.trans_lt (half_lt_self hε))
  let j : closedBall (0 : ℂ) ρ → Pt S := fun z => ⟨i, v + z,
    subset_closure (hmem z (mem_closedBall_zero_iff.1 z.2))⟩
  have hj : Continuous j := continuous_sigmaMk.comp
    ((continuous_const.add continuous_subtypeVal).subtype_mk _)
  let G : ℂ → Surf S := fun z => if h : z ∈ closedBall (0 : ℂ) ρ then prj (j ⟨z, h⟩) else prj ⟨i,
      v, hv⟩
  have hGj : ∀ z (h : z ∈ closedBall (0 : ℂ) ρ), G z = prj (j ⟨z, h⟩) := fun z h =>
    dite_eq_left h
  have hG : ContinuousOn G (closedBall 0 ρ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (closedBall (0 : ℂ) ρ).domRestrict G = prj ∘ j := funext fun z => hGj z z.2
    rw [this]; exact continuous_mk.comp hj
  have hinj : InjOn G (closedBall 0 ρ) := by
    intro z hz w hw h
    rw [hGj z hz, hGj w hw] at h
    have h1 := eq_of_mk_eq hS hU (hmem z (mem_closedBall_zero_iff.1 hz)) h
    have h2 : v + z = v + w := congrArg Prod.snd (congrArg pv h1)
    exact add_left_cancel h2
  have himg : G '' ball 0 ρ = prj '' {p : Pt S | p.1 = i ∧ ‖p.2.1 - v‖ < ρ} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hGj z (ball_subset_closedBall hz)]
      refine ⟨_, ⟨rfl, ?_⟩, rfl⟩
      change ‖v + z - v‖ < ρ
      rw [add_sub_cancel_left]; exact mem_ball_zero_iff.1 hz
    · rintro ⟨⟨i', z, hz⟩, ⟨h1, h2⟩, rfl⟩
      obtain rfl : i' = i := h1
      have h3 : z - v ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 h2
      refine ⟨z - v, h3, ?_⟩
      rw [hGj _ (ball_subset_closedBall h3)]
      congr 1
      exact pv_injective (Prod.ext rfl (add_sub_cancel v z))
  have ho : IsOpen (G '' ball 0 ρ) := by
    rw [himg]
    refine isOpen_mk_image hS hU ((isClopen_piece i).isOpen.inter (isOpen_lt
      (continuous_pos.sub continuous_const).norm continuous_const)) ?_
    rintro ⟨i', z, hz⟩ ⟨h1, h2⟩
    obtain rfl : i' = i := h1
    have := hmem (z - v) (le_of_lt h2)
    rwa [add_sub_cancel] at this
  obtain ⟨e, he1, -, he3⟩ := exists_chart_of_injOn hG hinj ho
  have hrep : ∀ q : Pt S, prj q = prj ⟨i, v, hv⟩ → q = ⟨i, v, hv⟩ := fun q hq =>
    (eq_of_mk_eq hS hU hp hq.symm).symm
  refine ⟨ρ, e, hρ, one_ne_zero, fun q q' h1 h2 _ hne => ?_, fun p => ?_, fun p q h1 h2 h3 => ?_⟩
  · exact absurd ((hrep q h1).trans (hrep q' h2).symm) hne
  · rw [he1, himg]
    constructor
    · rintro ⟨⟨i', z, hz⟩, ⟨h1, h2⟩, h3⟩
      obtain rfl : i' = i := h1
      have h4 : z ∈ S.piece i' := by
        have := hmem (z - v) (le_of_lt h2)
        rwa [add_sub_cancel] at this
      obtain rfl := eq_of_mk_eq (p := ⟨i', z, hz⟩) hS hU h4 h3
      exact ⟨_, rfl, rfl, h2⟩
    · rintro ⟨q, h1, h2, h3⟩
      obtain rfl := hrep q h1
      exact ⟨p, ⟨h2.symm, h3⟩, rfl⟩
  · obtain rfl := hrep q h1
    obtain ⟨i', z, hz⟩ := p
    obtain rfl : i = i' := h2
    have h4 : z - v ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 h3
    have h5 : prj ⟨i, z, hz⟩ = G (z - v) := by
      rw [hGj _ (ball_subset_closedBall h4)]
      congr 1
      exact pv_injective (Prod.ext rfl (add_sub_cancel v z).symm)
    rw [h5, (he3 _ h4).1, pow_one]

end Charts

end Sat18
end RationalBilliards
