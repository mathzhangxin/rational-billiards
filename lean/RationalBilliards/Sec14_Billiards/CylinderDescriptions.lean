/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.Cylinders
import RationalBilliards.Sec14_Billiards.CylindersOfStructure

/-!
# The two descriptions of a cylinder agree

Tex 262–267, 5284–5293: "maximal open band of parallel closed
geodesics" that avoid the marked points.

* `Sat18.Cyl α` (`Sec14_Billiards/CylindersOfStructure.lean`): the closed geodesics, up to
  deformation through closed
  geodesics with the same vector and reversal;
* `Sat18Cnt.Cylinder α` (`Sec14_Billiards/Cylinders.lean`): the connected components of the union of
  the closed
  geodesics with a given vector, up to sign.

`cylEquiv : Sat18.Cyl α ≃ Cylinder α`, with the same circumference (`norm_cylEquiv`), and
`cylCount_eq`: `N_X(L)` is the same number in both descriptions.
-/

open Set Filter Topology Metric Dynamics Function
open scoped Manifold MatrixGroups ENNReal Real

namespace RationalBilliards
namespace Sat18Cnt

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ}

/-- a closed geodesic run once, in the sense of `Sec14_Billiards/Cylinders.lean` -/
lemma isClosedGeo_of (q : Sat18.ClosedGeo α) : IsClosedGeo α q.γ q.c where
  cont := q.geo.continuous
  notMem t := (q.geo t).avoid
  mdiff t := (q.geo t).diff
  vel t := (q.geo t).vel
  ne_zero := q.ne
  periodic := q.least.1.2
  primitive t ht h := by
    have h1 : Sat18.IsGeo α (fun s => q.γ (s + t)) q.c := by simpa using q.geo.affine 1 t
    have h2 := h1.eq_of_eq q.geo (t₀ := 0) (by simpa using h)
    have h3 := q.least.2 ⟨ht.1, fun s => congrFun h2 s⟩
    linarith [ht.2]

lemma mem_core_of (q : Sat18.ClosedGeo α) : q.γ 0 ∈ core α q.c := ⟨q.γ, isClosedGeo_of q, rfl⟩

/-- the closed geodesic through a point of `core α v` -/
lemma exists_closedGeo {v : ℂ} {x : S₀} (hx : x ∈ core α v) :
    ∃ q : Sat18.ClosedGeo α, q.c = v ∧ q.γ 0 = x := by
  obtain ⟨γ, h, rfl⟩ := hx
  refine ⟨⟨γ, v, h.ne_zero, fun t => ⟨h.notMem t, h.mdiff t, h.vel t⟩,
    ⟨one_pos, h.periodic⟩, fun T hT => ?_⟩, rfl, rfl⟩
  by_contra hlt
  exact h.primitive T ⟨hT.1, not_le.1 hlt⟩ (by have := hT.2 0; rwa [zero_add] at this)

/-- the vector of a cylinder is determined up to sign -/
lemma vec_eq_of {c c' : Cylinder α} (h : c.vec = c'.vec ∨ c.vec = -c'.vec) : c.vec = c'.vec := by
  rcases h with h | h
  · exact h
  · exact absurd (h ▸ c.pos) (not_pos_neg c'.pos)

/-- points of one component of `core α v` lie on one cylinder -/
lemma mkCyl_congr {v : ℂ} (hv : v ≠ 0) {x y : S₀} (hx : x ∈ core α v) (hy : y ∈ core α v)
    (h : y ∈ connectedComponentIn (core α v) x) : mkCyl hv hx = mkCyl hv hy := by
  refine Cylinder.ext (vec_eq_of ?_) ?_
  · rcases mkCyl_vec hv hx with h1 | h1 <;> rcases mkCyl_vec hv hy with h2 | h2 <;>
      rw [h1, h2] <;> simp
  · rw [mkCyl_band, mkCyl_band, connectedComponentIn_eq h]

/-- reversal does not change the cylinder -/
lemma mkCyl_neg {v : ℂ} (hv : v ≠ 0) {x : S₀} (hx : x ∈ core α v) (hx' : x ∈ core α (-v)) :
    mkCyl (neg_ne_zero.2 hv) hx' = mkCyl hv hx := by
  refine Cylinder.ext (vec_eq_of ?_) ?_
  · rcases mkCyl_vec hv hx with h1 | h1 <;>
      rcases mkCyl_vec (neg_ne_zero.2 hv) hx' with h2 | h2 <;> rw [h1, h2] <;> simp
  · rw [mkCyl_band, mkCyl_band, core_neg]

/-- (D) the cylinder that contains a closed geodesic -/
noncomputable def cylOf (q : Sat18.ClosedGeo α) : Cylinder α := mkCyl q.ne (mem_core_of q)

lemma cylOf_congr {q q' : Sat18.ClosedGeo α} (hc : q'.c = q.c)
    (h : q'.γ 0 ∈ connectedComponentIn (core α q.c) (q.γ 0)) : cylOf q = cylOf q' := by
  obtain ⟨γ, c, h1, h2, h3⟩ := q'
  dsimp only at hc h
  subst hc
  exact mkCyl_congr _ _ _ h

lemma cylOf_rev (q : Sat18.ClosedGeo α) : cylOf q.rev = cylOf q := by
  have h1 : q.rev.γ 0 = q.γ 0 := congrArg q.γ neg_zero
  have h2 : ∀ x (hx : x ∈ core α (-q.c)), x = q.γ 0 →
      mkCyl (neg_ne_zero.2 q.ne) hx = cylOf q := by
    rintro x hx rfl
    exact mkCyl_neg _ _ _
  exact h2 _ _ h1

/-- a deformation through closed geodesics stays in one component -/
lemma cylOf_step {q q' : Sat18.ClosedGeo α} (h : Sat18.CylStep q q') : cylOf q = cylOf q' := by
  rcases h with ⟨hc, F, hF, hg, h0, h1⟩ | rfl
  · refine cylOf_congr hc ?_
    have hσ : ContinuousOn (fun s : ℝ => F (s, 0)) (Icc 0 1) :=
      hF.comp (by fun_prop) fun s hs => ⟨hs, mem_univ _⟩
    have hsub : (fun s : ℝ => F (s, 0)) '' Icc 0 1 ⊆ core α q.c := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨b, hb, hbF⟩ := hg s hs
      simp only
      rw [← hbF 0, ← hb]; exact mem_core_of b
    have h2 := (isPreconnected_Icc.image _ hσ).subset_connectedComponentIn
      (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)) hsub
    rw [h0 0, h1 0]
    exact h2 (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one))
  · exact (cylOf_rev q).symm

/-- closed geodesics with the same vector through the points of one component are deformations of
each other -/
lemma cyl_eq_of_component {v : ℂ} {x y : S₀} (hy : y ∈ connectedComponentIn (core α v) x)
    {q q' : Sat18.ClosedGeo α} (hq : q.c = v) (hq' : q'.c = v) (hx : q.γ 0 = x) (hy' : q'.γ 0 = y) :
    Sat18.cyl q = Sat18.cyl q' := by
  have hxc : x ∈ core α v := by rw [← hx, ← hq]; exact mem_core_of q
  have hsub := connectedComponentIn_subset (core α v) x
  have key := (isPreconnected_connectedComponentIn (x := x) (F := core α v)).induction₂'
    (fun a b => ∀ q q' : Sat18.ClosedGeo α, q.c = v → q'.c = v → q.γ 0 = a → q'.γ 0 = b →
      Sat18.cyl q = Sat18.cyl q') ?_ ?_ (mem_connectedComponentIn hxc) hy
  · exact key q q' hq hq' hx hy'
  · intro a ha
    obtain ⟨g, hg, hga⟩ := exists_closedGeo (hsub ha)
    obtain ⟨r, hr, hnear⟩ := g.exists_near
    obtain ⟨e, he, hae⟩ := Sat18.exists_flatChart α (hga ▸ (g.geo 0).avoid)
    obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hae)
    have h1 : ∀ᶠ y in 𝓝 a, y ∈ e.source ∧ e y ∈ ball (e a) (min r ρ) :=
      Filter.Eventually.and (e.open_source.mem_nhds hae)
        ((e.continuousAt hae).eventually (ball_mem_nhds _ (lt_min hr hρ)))
    have h2 : ∀ᶠ y in 𝓝 a, ∀ q q' : Sat18.ClosedGeo α, q.c = v → q'.c = v → q.γ 0 = a →
        q'.γ 0 = y → Sat18.cyl q = Sat18.cyl q' := by
      filter_upwards [h1] with y ⟨hys, hyb⟩ q q' hq hq' hqa hqy
      rw [mem_ball_iff_norm] at hyb
      obtain ⟨g', a1, a2, a3⟩ := hnear (e y - e a)
        (by rw [mem_ball_zero_iff]; exact hyb.trans_le (min_le_left _ _))
      have h3 : g'.γ 0 = y := by
        rw [a2, hga, Sat18.dsp_chart he hae hb (hyb.trans_le (min_le_right _ _)), add_sub_cancel,
          e.left_inv hys]
      have hdir : ∀ {q q' : Sat18.ClosedGeo α}, q.c = q'.c → Sat18.dir q = Sat18.dir q' :=
        fun h => by rw [Sat18.dir, Sat18.dir, h]
      rw [Sat18.eq_of_unit (hqa.trans hga.symm) (hdir (hq.trans hg.symm)),
        Sat18.eq_of_unit (hqy.trans h3.symm) (hdir (hq'.trans (a1.trans hg).symm)), a3]
    refine eventually_nhdsWithin_of_eventually_nhds (h2.mono fun y h => ⟨h, ?_⟩)
    exact fun q q' h3 h4 h5 h6 => (h q' q h4 h3 h6 h5).symm
  · intro a b c _ hb _ h1 h2 q q' h3 h4 h5 h6
    obtain ⟨g, hg, hgb⟩ := exists_closedGeo (hsub hb)
    exact (h1 q g h3 hg h5 hgb).trans (h2 g q' hg h4 hgb h6)

/-- (D) from classes of closed geodesics to bands -/
noncomputable def toCylinder : Sat18.Cyl α → Cylinder α := Quot.lift cylOf fun _ _ => cylOf_step

lemma toCylinder_injective : Injective (toCylinder (α := α)) := by
  intro C C' h
  obtain ⟨q, rfl⟩ := Sat18.cyl_surjective C
  obtain ⟨q', rfl⟩ := Sat18.cyl_surjective C'
  have h' : cylOf q = cylOf q' := h
  have hcore : ∀ q' : Sat18.ClosedGeo α, q'.c = q.c → cylOf q = cylOf q' →
      Sat18.cyl q = Sat18.cyl q' := by
    intro q' hc h
    have h1 := congrArg Cylinder.band h
    rw [cylOf, cylOf, mkCyl_band, mkCyl_band, hc] at h1
    exact cyl_eq_of_component (v := q.c)
      (h1 ▸ mem_connectedComponentIn (hc ▸ mem_core_of q')) rfl hc rfl rfl
  have hv : q'.c = q.c ∨ q'.c = -q.c := by
    have h1 := congrArg Cylinder.vec h'
    rcases mkCyl_vec q.ne (mem_core_of q) with h2 | h2 <;>
      rcases mkCyl_vec q'.ne (mem_core_of q') with h3 | h3 <;>
      rw [cylOf, cylOf, h2, h3] at h1
    · exact Or.inl h1.symm
    · right; rw [h1, neg_neg]
    · right; rw [h1]
    · left; exact (neg_injective h1).symm
  rcases hv with hv | hv
  · exact hcore q' hv h'
  · rw [← Sat18.cyl_rev q']
    exact hcore q'.rev (show -q'.c = q.c by rw [hv, neg_neg]) (h'.trans (cylOf_rev q').symm)

lemma toCylinder_surjective : Surjective (toCylinder (α := α)) := by
  intro c
  obtain ⟨x, hx⟩ := c.nonempty
  obtain ⟨h1, h2⟩ := c.band_eq hx
  obtain ⟨q, hq, rfl⟩ := exists_closedGeo h1
  refine ⟨Sat18.cyl q, Cylinder.ext (vec_eq_of ?_) ?_⟩
  · show (cylOf q).vec = _ ∨ (cylOf q).vec = _
    rw [← hq]; exact mkCyl_vec _ _
  · show (cylOf q).band = _
    rw [cylOf, mkCyl_band, h2, hq]

variable (α) in
/-- **the two descriptions of the cylinders of `α` agree** -/
noncomputable def cylEquiv : Sat18.Cyl α ≃ Cylinder α :=
  Equiv.ofBijective toCylinder ⟨toCylinder_injective, toCylinder_surjective⟩

/-- the circumferences agree -/
lemma norm_cylEquiv (C : Sat18.Cyl α) : ‖(cylEquiv α C).vec‖ = ‖Sat18.cvec C‖ := by
  obtain ⟨q, rfl⟩ := Sat18.cyl_surjective C
  rw [Sat18.norm_cvec_cyl]
  show ‖(cylOf q).vec‖ = _
  rcases mkCyl_vec q.ne (mem_core_of q) with h | h <;> rw [cylOf, h]
  exact norm_neg _

/-- `N_X(L)` in both descriptions -/
lemma cylCount_eq (L : ℝ) : cylCount α L = {C : Sat18.Cyl α | ‖Sat18.cvec C‖ ≤ L}.encard := by
  have h : {c : Cylinder α | ‖c.vec‖ ≤ L} =
      cylEquiv α '' {C : Sat18.Cyl α | ‖Sat18.cvec C‖ ≤ L} := by
    ext c
    constructor
    · intro hc
      refine ⟨(cylEquiv α).symm c, ?_, Equiv.apply_symm_apply _ _⟩
      show ‖Sat18.cvec _‖ ≤ L
      rw [← norm_cylEquiv, Equiv.apply_symm_apply]; exact hc
    · rintro ⟨C, hC, rfl⟩
      show ‖_‖ ≤ L
      rw [norm_cylEquiv]; exact hC
  rw [cylCount, h, (cylEquiv α).injective.encard_image]

end Surface

end Sat18Cnt
end RationalBilliards
