/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C03_Rigidity
import RationalBilliards.Sec14_Billiards.NearbyForms

/-!
# Construction of a stratum, 4: two structures whose forms differ by a small exact form

Let `b`, `c` be translation structures on one surface with the same marked points and orders, both
with natural charts at a scale `r` (`Sat12Com.NatCharts`: disjoint cone disks of radius `10 r` at
the marked points and flat disks of radius `r` away from them).  If `ω_b = ω_c + dh` with `h = 0` at
the marked points and `|h| < r / 8`, then `b ≅ c`.  Nothing is asked on the forms near the marked
points, where the two complex structures need not be close.

* `bij_of_local`: a local homeomorphism of a compact connected space with one point whose fibre is
  one point is bijective;
* `Pr.stay`, `Pr.cmp`: the cone disks of `b` and `c` are comparable;
* `Pr.exists_zeta`: on the annulus `3 r < |w| ^ (k + 1) < 8 r` the map "straight path of `c` with
  vector `h x`" is a rotation in the root coordinates;
* **`Pr.exists_iso`**: the isomorphism: that rotation in the cone disks, straight paths elsewhere.

Nothing here uses the class of strata.  No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold
open TauCeti.RiemannSurface

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat13

set_option linter.unusedSectionVars false

/-! ## Topology -/

/-- **a local homeomorphism of a compact connected space onto itself is bijective** if the fibre of
one fixed point is one point -/
theorem bij_of_local {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [PreconnectedSpace S] {f : S → S}
    (hloc : ∀ x, ∃ φ : OpenPartialHomeomorph S S, x ∈ φ.source ∧ f =ᶠ[𝓝 x] φ) {p : S}
    (hp : f p = p) (h1 : ∀ x, f x = p → x = p) : Continuous f ∧ Function.Bijective f := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨φ, hx, h⟩ := hloc x
    exact (φ.continuousAt hx).congr h.symm
  have hn : ∀ x, map f (𝓝 x) = 𝓝 (f x) := fun x => by
    obtain ⟨φ, hx, h⟩ := hloc x
    rw [map_congr h, φ.map_nhds_eq hx, h.self_of_nhds]
  have ho : IsOpenMap f := isOpenMap_iff_nhds_le.2 fun x => (hn x).ge
  have hli : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f U := fun x => by
    obtain ⟨φ, hx, h⟩ := hloc x
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (h.and (φ.open_source.mem_nhds hx))
    exact ⟨U, hUo, hxU, fun y hy z hz e => φ.injOn (hU y hy).2 (hU z hz).2
      (by rw [← (hU y hy).1, ← (hU z hz).1, e])⟩
  refine ⟨hc, ?_, ?_⟩
  · let B : Set S := {y | ∃ x x', x ≠ x' ∧ f x = y ∧ f x' = y}
    have hBo : IsOpen B := isOpen_iff_mem_nhds.2 fun y ⟨x, x', hne, hx, hx'⟩ => by
      obtain ⟨U, V, hU, hV, hxU, hxV, hd⟩ := t2_separation hne
      have a1 : f '' U ∈ 𝓝 y := by
        rw [← hx]; exact (ho U hU).mem_nhds (mem_image_of_mem f hxU)
      have a2 : f '' V ∈ 𝓝 y := by
        rw [← hx']; exact (ho V hV).mem_nhds (mem_image_of_mem f hxV)
      filter_upwards [a1, a2] with z ⟨u, hu, e⟩ ⟨v, hv, e'⟩
      exact ⟨u, v, fun h => disjoint_left.1 hd hu (h ▸ hv), e, e'⟩
    let W : Set (S × S) := {q | ∃ U, IsOpen U ∧ InjOn f U ∧ q.1 ∈ U ∧ q.2 ∈ U}
    have hWo : IsOpen W := isOpen_iff_mem_nhds.2 fun q ⟨U, hU, hi, h1, h2⟩ => by
      filter_upwards [prod_mem_nhds (hU.mem_nhds h1) (hU.mem_nhds h2)] with q' hq'
      exact ⟨U, hU, hi, hq'.1, hq'.2⟩
    have hM : IsClosed ({q : S × S | f q.1 = f q.2} \ W) :=
      (isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd)).sdiff hWo
    have hBe : B = (fun q : S × S => f q.1) '' ({q : S × S | f q.1 = f q.2} \ W) := by
      ext y
      constructor
      · rintro ⟨x, x', hne, hx, hx'⟩
        refine ⟨(x, x'), ⟨hx.trans hx'.symm, ?_⟩, hx⟩
        rintro ⟨U, -, hi, h1, h2⟩
        exact hne (hi h1 h2 (hx.trans hx'.symm))
      · rintro ⟨⟨x, x'⟩, ⟨h1, h2⟩, h3⟩
        refine ⟨x, x', fun h => h2 ?_, h3, h1.symm.trans h3⟩
        obtain ⟨U, hU, hxU, hi⟩ := hli x
        exact ⟨U, hU, hi, hxU, by change x' ∈ U; rwa [← h]⟩
    have hBc : IsClosed B := by
      rw [hBe]
      exact (hM.isCompact.image (hc.comp continuous_fst)).isClosed
    have hBp : p ∉ B := by
      rintro ⟨x, x', hne, hx, hx'⟩
      exact hne ((h1 x hx).trans (h1 x' hx').symm)
    have hB : B = ∅ := (isClopen_iff.1 ⟨hBc, hBo⟩).resolve_right fun h => hBp (h ▸ mem_univ p)
    intro x x' h
    by_contra hne
    have : f x' ∈ B := ⟨x, x', hne, h, rfl⟩
    rw [hB] at this
    exact this
  · have h2 : IsClopen (range f) := ⟨(isCompact_range hc).isClosed, ho.isOpen_range⟩
    exact range_eq_univ.1 (h2.eq_univ ⟨p, p, hp⟩)

/-- an annulus is connected -/
lemma isPreconnected_annulus {n : ℕ} (s t : ℝ) :
    IsPreconnected {z : ℂ | s < ‖z‖ ^ n ∧ ‖z‖ ^ n < t} := by
  let J : Set ℝ := {ρ | 0 ≤ ρ ∧ s < ρ ^ n ∧ ρ ^ n < t}
  have hJ : IsPreconnected J := by
    refine OrdConnected.isPreconnected ⟨fun x hx y hy z hz => ⟨hx.1.trans hz.1, ?_, ?_⟩⟩
    · exact hx.2.1.trans_le (pow_le_pow_left₀ hx.1 hz.1 n)
    · exact (pow_le_pow_left₀ (hx.1.trans hz.1) hz.2 n).trans_lt hy.2.2
  have h1 : {z : ℂ | s < ‖z‖ ^ n ∧ ‖z‖ ^ n < t} =
      (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (J ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨(‖z‖, Complex.arg z), ⟨⟨norm_nonneg _, h2, h3⟩, mem_univ _⟩,
        Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨ρ, θ⟩, ⟨⟨h1, h2, h3⟩, -⟩, rfl⟩
      have : ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ = ρ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg h1]
      exact ⟨by rw [this]; exact h2, by rw [this]; exact h3⟩
  rw [h1]
  exact (hJ.prod isPreconnected_univ).image _ (by fun_prop)

/-! ## Charts -/

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a b c : TranslationStructure S₀ p₀ κ}

/-- the power of a natural chart is a primitive -/
lemma hd_chart {e : OpenPartialHomeomorph S₀ ℂ}
    (he : e ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 S₀ _ a.complexCharts) {k : ℕ} {R : ℝ}
    (hω : ∀ w ∈ ball (0 : ℂ) R,
      @OneForm.coeff S₀ _ a.complexCharts a.ω e w = (k + 1 : ℂ) * w ^ k)
    {y : S₀} (hy : y ∈ e.source) (hyb : ‖e y‖ < R) :
    HD (fun y => e y ^ (k + 1)) (cv a y) y := by
  obtain ⟨h1, h2⟩ := @form_apply S₀ _ a.complexCharts e he y hy
  obtain ⟨L, hL, hLv⟩ := @Sat10Top.hasMFDerivAt_real S₀ _ a.complexCharts e y h1
  have h3 := ((Cx.contMDiff_toC a y).mdifferentiableAt one_ne_zero).hasMFDerivAt
  let L' : ℂ →L[ℝ] ℂ := L
  let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Cx.toC a) y
  have h4 : HD e (L'.comp D) y := HasMFDerivAt.comp (g := fun y : Cx a => e y) y hL h3
  have h5 := hd_pow h4 (k + 1)
  have e1 : (((k + 1 : ℕ) : ℂ) * e y ^ (k + 1 - 1)) • L'.comp D = cv a y := by
    ext v
    have h6 := h2 a.ω (D v)
    rw [hω _ (mem_ball_zero_iff.2 hyb)] at h6
    have h7 : cv a y v = ((k : ℂ) + 1) * e y ^ k * L' (D v) := by
      refine (show cv a y v = _ from h6).trans ?_
      exact congrArg (fun t : ℂ => ((k : ℂ) + 1) * e y ^ k * t) (hLv (D v)).symm
    rw [h7]
    simp
  rwa [e1] at h5

variable {r : ℝ}

/-- a path in the surface stays in the cone disk of a marked point as long as its flat coordinate
is small -/
lemma stay (_ : 0 < r) (N : NatCharts c r) (i : Fin m) {q : unitInterval → S₀} (hq : Continuous q)
    {P : unitInterval → ℂ} {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 10 * r) (hb : ∀ t, ‖P t‖ ≤ s)
    (h0 : q 0 ∈ (N.c i).source) (h0' : ‖N.c i (q 0)‖ < N.R i)
    (h0'' : N.c i (q 0) ^ (κ i + 1) = P 0)
    (hP : ∀ t, ∃ Q : S₀ → ℂ, (∀ᶠ y in 𝓝 (q t), HD Q (cv c y) y) ∧
      ∀ᶠ u in 𝓝 t, P u - P t = Q (q u) - Q (q t)) (t : unitInterval) :
    q t ∈ (N.c i).source ∧ ‖N.c i (q t)‖ < N.R i ∧ N.c i (q t) ^ (κ i + 1) = P t := by
  set w := N.c i with hw
  have hn : κ i + 1 ≠ 0 := Nat.succ_ne_zero _
  have hRn := N.hRr i
  set ρ := rt (κ i) s with hρd
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hs0 _
  have hρ : ρ ^ (κ i + 1) = s := rt_pow _ hs0
  have hρR : ρ < N.R i := lt_of_pow_lt_pow_left₀ (κ i + 1) (N.hR i).le (by rw [hρ, hRn]; exact hs)
  have hct : closedBall (0 : ℂ) ρ ⊆ w.target :=
    (closedBall_subset_closedBall hρR.le).trans (N.hball i)
  set C : Set S₀ := w.symm '' closedBall 0 ρ with hC
  have hCc : IsClosed C := ((isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn
    (w.continuousOn_symm.mono hct)).isClosed
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun t => by
    obtain ⟨Q, hQ, hQP⟩ := hP t
    have h1 : ContinuousAt (fun u => P t + (Q (q u) - Q (q t))) t :=
      continuousAt_const.add ((hQ.self_of_nhds.continuousAt.comp (f := q)
        hq.continuousAt).sub continuousAt_const)
    refine h1.congr ?_
    filter_upwards [hQP] with u hu
    rw [← hu]; ring
  let G : Set unitInterval := {t | q t ∈ w.source ∧ ‖w (q t)‖ < N.R i ∧ w (q t) ^ (κ i + 1) = P t}
  have hGC : G = q ⁻¹' C ∩ (fun t => w (q t) ^ (κ i + 1) - P t) ⁻¹' {0} := by
    ext t
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨w (q t), mem_closedBall_zero_iff.2 ?_, w.left_inv h1⟩, sub_eq_zero.2 h3⟩
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) hρ0 hn).1 ?_
      rw [← norm_pow, h3, hρ]; exact hb t
    · rintro ⟨⟨z, hz, hzt⟩, h3⟩
      have hzt' := hct hz
      have h1 : w (q t) = z := by rw [← hzt, w.right_inv hzt']
      refine ⟨by rw [← hzt]; exact w.map_target hzt', ?_, sub_eq_zero.1 h3⟩
      rw [h1]; exact (mem_closedBall_zero_iff.1 hz).trans_lt hρR
  have hGc : IsClosed G := by
    rw [hGC]
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ (hCc.preimage hq) isClosed_singleton
    refine ContinuousOn.sub (ContinuousOn.pow ?_ _) hPc.continuousOn
    refine w.continuousOn.comp hq.continuousOn fun t ht => ?_
    obtain ⟨z, hz, hzt⟩ := ht
    rw [← hzt]; exact w.map_target (hct hz)
  have hGo : IsOpen G := isOpen_iff_mem_nhds.2 fun t ⟨h1, h2, h3⟩ => by
    obtain ⟨Q, hQ, hQP⟩ := hP t
    have h4 : ∀ᶠ y in 𝓝 (q t), y ∈ w.source ∧ ‖w y‖ < N.R i :=
      (w.open_source.eventually_mem h1 : ∀ᶠ y in 𝓝 (q t), y ∈ w.source).and
        ((w.continuousAt h1).norm.eventually (gt_mem_nhds h2))
    have h5 : ∀ᶠ y in 𝓝 (q t), HD (fun y => w y ^ (κ i + 1)) (cv c y) y :=
      h4.mono fun y hy => hd_chart (N.hc i) (N.hω i) hy.1 hy.2
    filter_upwards [hq.continuousAt.eventually h4, hq.continuousAt.eventually (const_of_hd h5 hQ),
      hQP] with u e1 e2 e3
    refine ⟨e1.1, e1.2, ?_⟩
    linear_combination e2 - e3 + h3
  have hG := IsClopen.eq_univ (s := G) ⟨hGc, hGo⟩ ⟨0, h0, h0', h0''⟩
  exact hG.ge (mem_univ t)

/-! ## The pair -/

/-- (D) the forms of `b` and `c` differ by `dh`, `h` zero at the marked points and small in the
scale `r` of the natural charts of both structures -/
structure Pr (b c : TranslationStructure S₀ p₀ κ) (r : ℝ) (h : S₀ → ℂ) : Prop where
  hr : 0 < r
  hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h
  hd : cv b = cv c + dm h
  h0 : ∀ i, h (p₀ i) = 0
  hs : ∀ x, ‖h x‖ < r / 8

/-- (D) the points outside the closed cone disks of radius `s` -/
def Out (N : NatCharts b r) (s : ℝ) : Set S₀ :=
  {x | ∀ i, x ∈ (N.c i).source → ‖N.c i x‖ < N.R i → s < ‖N.c i x‖ ^ (κ i + 1)}

lemma norm_lt_R (N : NatCharts b r) {i : Fin m} {z : ℂ} (h : ‖z‖ ^ (κ i + 1) < 10 * r) :
    ‖z‖ < N.R i :=
  lt_of_pow_lt_pow_left₀ (κ i + 1) (N.hR i).le (by rw [N.hRr i]; exact h)

lemma isOpen_out (N : NatCharts b r) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 10 * r) :
    IsOpen (Out N s) := by
  have h1 : (Out N s)ᶜ = ⋃ i, (N.c i).symm '' closedBall 0 (rt (κ i) s) := by
    ext x
    simp only [Out, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt, mem_iUnion]
    have hρ : ∀ i, rt (κ i) s ^ (κ i + 1) = s := fun i => rt_pow _ hs0
    have hρ0 : ∀ i, 0 ≤ rt (κ i) s := fun i => Real.rpow_nonneg hs0 _
    refine exists_congr fun i => ⟨fun ⟨h1, h2, h3⟩ => ⟨N.c i x, ?_, (N.c i).left_inv h1⟩, ?_⟩
    · refine mem_closedBall_zero_iff.2 ((pow_le_pow_iff_left₀ (norm_nonneg _) (hρ0 i)
        (Nat.succ_ne_zero (κ i))).1 ?_)
      rw [hρ]; exact h3
    · rintro ⟨z, hz, rfl⟩
      have h2 : ‖z‖ ^ (κ i + 1) ≤ s := by
        rw [← hρ i]
        exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hz) _
      have h3 := norm_lt_R N (h2.trans_lt hs)
      have h4 := N.hball i (mem_closedBall_zero_iff.2 h3.le)
      rw [(N.c i).right_inv h4]
      exact ⟨(N.c i).map_target h4, h3, h2⟩
  rw [← isClosed_compl_iff, h1]
  refine isClosed_iUnion_of_finite fun i => ?_
  refine ((isCompact_closedBall (0 : ℂ) _).image_of_continuousOn
    ((N.c i).continuousOn_symm.mono ((closedBall_subset_closedBall ?_).trans (N.hball i)))).isClosed
  refine (lt_of_pow_lt_pow_left₀ (κ i + 1) (N.hR i).le ?_).le
  rw [N.hRr i, rt_pow _ hs0]; exact hs

lemma marked_notMem_out (N : NatCharts b r) {s : ℝ} (hs0 : 0 ≤ s) (i : Fin m) :
    p₀ i ∉ Out N s := fun h => by
  have := h i (N.hp i) (by rw [N.hp0, norm_zero]; exact N.hR i)
  rw [N.hp0, norm_zero, zero_pow (Nat.succ_ne_zero _)] at this
  linarith

namespace Pr

variable {h : S₀ → ℂ} {N : NatCharts b r} {N' : NatCharts c r}

lemma symm (H : Pr b c r h) : Pr c b r fun x => -h x where
  hr := H.hr
  hh := H.hh.neg
  hd := by
    have h1 : dm (fun x => -h x) = -dm h := funext fun x => by
      have := (HD.of_contMDiffAt (H.hh x)).const_smul (-1)
      refine (this.congr (Eventually.of_forall fun y => by simp)).dm_eq.trans ?_
      change (-1 : ℂ) • dm h x = -dm h x
      module
    rw [H.hd, h1]; abel
  h0 i := by rw [H.h0, neg_zero]
  hs x := by rw [norm_neg]; exact H.hs x

/-- **the cone disks are comparable** -/
lemma cmp (H : Pr b c r h) (N : NatCharts b r) (N' : NatCharts c r) {i : Fin m} {x : S₀}
    (hx : x ∈ (N.c i).source) (hx' : ‖N.c i x‖ ^ (κ i + 1) < 8 * r) :
    x ∈ (N'.c i).source ∧ ‖N'.c i x‖ < N'.R i ∧
      N'.c i x ^ (κ i + 1) = N.c i x ^ (κ i + 1) - h x := by
  have hr := H.hr
  set z := N.c i x with hz
  have hzR := norm_lt_R N (hx'.trans (by linarith) : ‖z‖ ^ (κ i + 1) < 10 * r)
  let q : unitInterval → S₀ := fun t => (N.c i).symm (((t : ℝ) : ℂ) * z)
  have htn : ∀ t : unitInterval, ‖((t : ℝ) : ℂ) * z‖ ≤ ‖z‖ := fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
  have htt : ∀ t : unitInterval, ((t : ℝ) : ℂ) * z ∈ (N.c i).target := fun t =>
    N.hball i (mem_closedBall_zero_iff.2 ((htn t).trans hzR.le))
  have hwq : ∀ t, N.c i (q t) = ((t : ℝ) : ℂ) * z := fun t => (N.c i).right_inv (htt t)
  have hq : Continuous q := by
    refine continuousOn_univ.1 ((N.c i).continuousOn_symm.comp
      (f := fun t : unitInterval => ((t : ℝ) : ℂ) * z) ?_ fun t _ => htt t)
    fun_prop
  have hq0 : q 0 = p₀ i := by
    have : N.c i (q 0) = N.c i (p₀ i) := by rw [hwq, N.hp0]; simp
    exact (N.c i).injOn ((N.c i).map_target (htt 0)) (N.hp i) this
  have h1 := stay hr N' i hq (P := fun t => (((t : ℝ) : ℂ) * z) ^ (κ i + 1) - h (q t))
    (s := 8 * r + r / 8) (by linarith) (by linarith) (fun t => ?_) (by rw [hq0]; exact N'.hp i)
    (by rw [hq0, N'.hp0, norm_zero]; exact N'.hR i) (by simp [hq0, N'.hp0, H.h0]) (fun t => ?_) 1
  · have hq1 : q 1 = x := by simp [q, hz, (N.c i).left_inv hx]
    rw [hq1] at h1
    simpa using h1
  · refine (norm_sub_le _ _).trans (add_le_add ?_ (H.hs _).le)
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (htn t) _).trans hx'.le
  · refine ⟨fun y => N.c i y ^ (κ i + 1) - h y, ?_, Eventually.of_forall fun u => by
      simp only [hwq]⟩
    have h2 : ∀ᶠ y in 𝓝 (q t), y ∈ (N.c i).source ∧ ‖N.c i y‖ < N.R i := by
      have h3 := (N.c i).map_target (htt t)
      refine ((N.c i).open_source.eventually_mem h3 : ∀ᶠ y in 𝓝 (q t), y ∈ (N.c i).source).and
        (((N.c i).continuousAt h3).norm.eventually (gt_mem_nhds ?_))
      change ‖N.c i (q t)‖ < _
      rw [hwq]; exact (htn t).trans_lt hzR
    filter_upwards [h2] with y hy
    have h3 := (hd_chart (N.hc i) (N.hω i) hy.1 hy.2).add
      ((HD.of_contMDiffAt (H.hh y)).const_smul (-1))
    have h4 : cv b y + (-1 : ℂ) • dm h y = cv c y := by
      rw [H.hd, Pi.add_apply]; module
    rw [h4] at h3
    exact h3.congr (Eventually.of_forall fun z => by ring)

/-- the points outside the cone disks of `b` have flat disks for `c` -/
lemma far (H : Pr b c r h) (N : NatCharts b r) (N' : NatCharts c r) {x : S₀}
    (hx : x ∈ Out N (3 * r)) (i : Fin m) (h1 : x ∈ (N'.c i).source) (_ : ‖N'.c i x‖ < N'.R i) :
    2 * r ≤ ‖N'.c i x‖ ^ (κ i + 1) := by
  by_contra hcon
  push Not at hcon
  have hr := H.hr
  obtain ⟨h2, h3, h4⟩ := H.symm.cmp N' N h1 (by linarith)
  have h5 := hx i h2 h3
  rw [← norm_pow, h4] at h5
  have h6 := norm_sub_le (N'.c i x ^ (κ i + 1)) (-h x)
  rw [norm_neg, norm_pow] at h6
  linarith [H.hs x]

variable {𝓛 𝓛' : FlatLoc S₀ (range p₀)}

/-- the flat disk of `c` at such a point -/
lemma exists_disk (H : Pr b c r h) (N : NatCharts b r) (N' : NatCharts c r) (h𝓛' : IsNatural c 𝓛')
    {x : S₀} (hx : x ∈ Out N (3 * r)) : ∃ E, Dk 𝓛' x E r ∧
      ∀ w ∈ ball (0 : ℂ) r, flatDist c x (E w) ≤ ENNReal.ofReal ‖w‖ := by
  have hr := H.hr
  have hfar := H.far N N' hx
  obtain ⟨e, he, hxe, hex, heb, hω⟩ := N'.flat x hfar
  have hω' : ∀ w ∈ ball (0 : ℂ) r, @OneForm.coeff S₀ _ c.complexCharts c.ω e w =
      (((0 : ℕ) : ℂ) + 1) * w ^ 0 := fun w hw => by rw [hω w hw]; simp
  have hprim : ∀ w ∈ ball (0 : ℂ) r, ∀ᶠ y in 𝓝 (e.symm w), HD e (cv c y) y := fun w hw => by
    have h3 := e.map_target (heb hw)
    have h2 : ∀ᶠ y in 𝓝 (e.symm w), y ∈ e.source ∧ ‖e y‖ < r := by
      refine (e.open_source.eventually_mem h3 : ∀ᶠ y in 𝓝 (e.symm w), y ∈ e.source).and
        ((e.continuousAt h3).norm.eventually (gt_mem_nhds ?_))
      change ‖e (e.symm w)‖ < r
      rw [e.right_inv (heb hw)]; exact mem_ball_zero_iff.1 hw
    filter_upwards [h2] with y hy
    exact (hd_chart he hω' hy.1 hy.2).congr (Eventually.of_forall fun z => by simp)
  have hzero : e.symm 0 = x := by rw [← hex, e.left_inv hxe]
  refine ⟨e.symm, ⟨hzero, fun w hw => ?_⟩, fun w hw => ?_⟩
  · have hreg : e.symm w ∉ range p₀ := by
      rintro ⟨j, hj⟩
      let q : unitInterval → S₀ := fun t => e.symm (((1 - (t : ℝ) : ℝ) : ℂ) * w)
      have htb : ∀ t : unitInterval, ((1 - (t : ℝ) : ℝ) : ℂ) * w ∈ ball (0 : ℂ) r := fun t => by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.2.1])).trans_lt
          (mem_ball_zero_iff.1 hw)
      have hq : Continuous q := by
        refine continuousOn_univ.1 (e.continuousOn_symm.comp
          (f := fun t : unitInterval => ((1 - (t : ℝ) : ℝ) : ℂ) * w) ?_ fun t _ => heb (htb t))
        fun_prop
      have hq0 : q 0 = p₀ j := by simp [q, hj]
      have h1 := stay hr N' j hq (P := fun t => -(((t : ℝ) : ℂ) * w)) (s := r) hr.le (by linarith)
        (fun t => by
          rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (mem_ball_zero_iff.1 hw).le)
        (by rw [hq0]; exact N'.hp j) (by rw [hq0, N'.hp0, norm_zero]; exact N'.hR j)
        (by simp [hq0, N'.hp0]) (fun t => ⟨e, hprim _ (htb t), Eventually.of_forall fun u => by
          simp only [q]
          rw [e.right_inv (heb (htb u)), e.right_inv (heb (htb t))]
          push_cast; ring⟩) 1
      have hq1 : q 1 = x := by simp [q, hzero]
      rw [hq1] at h1
      have h2 := hfar j h1.1 h1.2.1
      rw [← norm_pow, h1.2.2] at h2
      simp only [Set.Icc.coe_one, Complex.ofReal_one, one_mul, norm_neg] at h2
      linarith [mem_ball_zero_iff.1 hw]
    refine Sat18Cnt.sol_of_prim h𝓛' (e.continuousAt_symm (heb hw)) hreg (P := e)
      ((hprim w hw).mono fun y hy => isPrimAt_iff.2 hy) ?_
    filter_upwards [e.open_target.mem_nhds (heb hw)] with s hs
    rw [e.right_inv hs, e.right_inv (heb hw)]
  · have := flatDist_chart_le c he heb hω' (mem_ball_zero_iff.1 hw)
    simpa [hzero] using this

/-! ## The rotation in the cone disks -/

/-- the points of the annulus -/
lemma mem_out (N : NatCharts b r) {i : Fin m} {x : S₀} (hx : x ∈ (N.c i).source)
    (hxR : ‖N.c i x‖ < N.R i) {s : ℝ} (h1 : s < ‖N.c i x‖ ^ (κ i + 1)) : x ∈ Out N s :=
  fun j hj hjR => by
    by_cases hij : i = j
    · subst hij; exact h1
    · exact absurd hjR (N.disj i j hij x hx hxR hj)

variable {E : S₀ → ℂ → S₀}

lemma ann (H : Pr b c r h) (N : NatCharts b r) (N' : NatCharts c r) (h𝓛' : IsNatural c 𝓛')
    (H₀ : Mv₀ 𝓛' (Out N (3 * r)) r E h) {i : Fin m} {x : S₀} (hx : x ∈ (N.c i).source)
    (h1 : 3 * r < ‖N.c i x‖ ^ (κ i + 1)) (h2 : ‖N.c i x‖ ^ (κ i + 1) < 8 * r) :
    x ∈ Out N (3 * r) ∧ mv E h x ∈ (N'.c i).source ∧ ‖N'.c i (mv E h x)‖ < N'.R i ∧
      N'.c i (mv E h x) ^ (κ i + 1) = N.c i x ^ (κ i + 1) := by
  have hr := H.hr
  have hxK := mem_out N hx (norm_lt_R N (by linarith)) h1
  refine ⟨hxK, ?_⟩
  obtain ⟨a1, a2, a3⟩ := H.cmp N N' hx h2
  have hD := H₀.dk x hxK
  have htb : ∀ t : unitInterval, ((t : ℝ) : ℂ) * h x ∈ ball (0 : ℂ) r := fun t => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt (by linarith [H.hs x])
  let q : unitInterval → S₀ := fun t => E x (((t : ℝ) : ℂ) * h x)
  have hq : Continuous q := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (g := E x) (f := fun t : unitInterval => ((t : ℝ) : ℂ) * h x)
      (hD.sol _ (htb t)).cont (by fun_prop)
  have hq0 : q 0 = x := by simp [q, hD.zero]
  have h3 := stay hr N' i hq (P := fun t => N'.c i x ^ (κ i + 1) + ((t : ℝ) : ℂ) * h x)
    (s := 8 * r + r / 8 + r / 8) (by linarith) (by linarith) (fun t => ?_) (by rwa [hq0])
    (by rwa [hq0]) (by simp [hq0]) (fun t => ?_) 1
  · have hq1 : q 1 = mv E h x := by simp [q, H₀.eq hxK]
    rw [hq1, a3] at h3
    simpa using h3
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [a3]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (H.hs x).le)
      rw [norm_pow]; exact h2.le
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (H.hs x).le
  · have hS := hD.sol _ (htb t)
    refine ⟨𝓛'.c (q t), hd_flat h𝓛' hS.notMem, ?_⟩
    have h4 : Tendsto (fun u : unitInterval => ((u : ℝ) : ℂ) * h x) (𝓝 t)
        (𝓝 (((t : ℝ) : ℂ) * h x)) := Continuous.tendsto (by fun_prop) t
    filter_upwards [h4.eventually hS.dev] with u hu
    change _ = 𝓛'.c (E x (((t : ℝ) : ℂ) * h x)) (E x (((u : ℝ) : ℂ) * h x)) - 𝓛'.c (q t) (q t)
    rw [hu, 𝓛'.c_self]; ring

/-- **on the annulus the straight paths are a rotation** -/
lemma exists_zeta (H : Pr b c r h) (N : NatCharts b r) (N' : NatCharts c r) (h𝓛' : IsNatural c 𝓛')
    (H₀ : Mv₀ 𝓛' (Out N (3 * r)) r E h) (i : Fin m) : ∃ ζ : ℂ, ζ ^ (κ i + 1) = 1 ∧
      ∀ x ∈ (N.c i).source, 3 * r < ‖N.c i x‖ ^ (κ i + 1) → ‖N.c i x‖ ^ (κ i + 1) < 8 * r →
        mv E h x = (N'.c i).symm (ζ * N.c i x) := by
  have hr := H.hr
  let A : Set ℂ := {z | 3 * r < ‖z‖ ^ (κ i + 1) ∧ ‖z‖ ^ (κ i + 1) < 8 * r}
  have hA : IsPreconnected A := isPreconnected_annulus _ _
  have hAt : ∀ z ∈ A, z ∈ (N.c i).target := fun z hz =>
    N.hball i (mem_closedBall_zero_iff.2 (norm_lt_R N (by linarith [hz.2])).le)
  have hA0 : ∀ z ∈ A, z ≠ 0 := fun z hz h0 => by
    have := hz.1
    rw [h0, norm_zero, zero_pow (Nat.succ_ne_zero _)] at this
    linarith
  have hann : ∀ z ∈ A, _ := fun z hz => H.ann N N' h𝓛' H₀ ((N.c i).map_target (hAt z hz))
    (by rw [(N.c i).right_inv (hAt z hz)]; exact hz.1)
    (by rw [(N.c i).right_inv (hAt z hz)]; exact hz.2)
  let v : ℂ → ℂ := fun z => N'.c i (mv E h ((N.c i).symm z)) / z
  have hvT : MapsTo v A {ζ : ℂ | ζ ^ (κ i + 1) = 1} := fun z hz => by
    have h1 := (hann z hz).2.2.2
    rw [(N.c i).right_inv (hAt z hz)] at h1
    change (N'.c i (mv E h ((N.c i).symm z)) / z) ^ (κ i + 1) = 1
    rw [div_pow, h1, div_self (pow_ne_zero _ (hA0 z hz))]
  have hfin : ({ζ : ℂ | ζ ^ (κ i + 1) = 1}).Finite := by
    refine (Polynomial.nthRoots (κ i + 1) (1 : ℂ)).toFinset.finite_toSet.subset fun ζ hζ => ?_
    simpa [Polynomial.mem_nthRoots (Nat.succ_pos (κ i))] using hζ
  have hKo := isOpen_out N (s := 3 * r) (by linarith) (by linarith)
  have hvc : ContinuousOn v A := fun z hz => by
    refine ContinuousAt.continuousWithinAt (ContinuousAt.div ?_ continuousAt_id (hA0 z hz))
    obtain ⟨b1, b2, b3, -⟩ := hann z hz
    have h2 := (H₀.dev b1 ((hKo.eventually_mem b1 : ∀ᶠ y in 𝓝 _, y ∈ Out N (3 * r)).mono
      fun y hy => Or.inl hy)).1
    exact ContinuousAt.comp (g := N'.c i) ((N'.c i).continuousAt b2)
      (ContinuousAt.comp (g := mv E h) h2 ((N.c i).continuousAt_symm (hAt z hz)))
  have hz₀ : ((rt (κ i) (5 * r) : ℝ) : ℂ) ∈ A := by
    have h1 : ‖((rt (κ i) (5 * r) : ℝ) : ℂ)‖ ^ (κ i + 1) = 5 * r := by
      rw [Complex.norm_real, Real.norm_of_nonneg
        (show 0 ≤ rt (κ i) (5 * r) from Real.rpow_nonneg (by linarith) _)]
      exact rt_pow _ (by linarith)
    exact ⟨by rw [h1]; linarith, by rw [h1]; linarith⟩
  refine ⟨v ((rt (κ i) (5 * r) : ℝ) : ℂ), hvT hz₀, fun x hx h1 h2 => ?_⟩
  have h3 := hA.constant_of_mapsTo hfin.isDiscrete hvc hvT hz₀ (⟨h1, h2⟩ : N.c i x ∈ A)
  obtain ⟨b1, b2, b3, -⟩ := H.ann N N' h𝓛' H₀ hx h1 h2
  rw [h3]
  simp only [v]
  rw [(N.c i).left_inv hx, div_mul_cancel₀ _ (hA0 _ ⟨h1, h2⟩), (N'.c i).left_inv b2]

/-! ## The isomorphism -/

/-- a map with the right flat coordinate is `C¹` and pulls the form back -/
lemma c1_of_dev (h𝓛 : IsNatural b 𝓛) (h𝓛' : IsNatural c 𝓛')
    {f : S₀ → S₀} {x : S₀} (hx : x ∉ range p₀) (hfx : f x ∉ range p₀) (hc : ContinuousAt f x)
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

lemma aff_of_dev (h𝓛 : IsNatural b 𝓛) (h𝓛' : IsNatural c 𝓛') {f : S₀ ≃ₜ S₀}
    (hp : ∀ i, f (p₀ i) = p₀ i) (hreg : ∀ x, x ∉ range p₀ → f x ∉ range p₀)
    (hd : ∀ x, x ∉ range p₀ → ∀ᶠ y in 𝓝 x, 𝓛'.c (f x) (f y) = 𝓛.c x y) :
    IsAffineHomeo b c 1 f := by
  have h1 := fun x (hx : x ∉ range p₀) => c1_of_dev h𝓛 h𝓛' hx (hreg x hx) f.continuous.continuousAt (hd x hx)
  refine ⟨hp, fun x hx => (h1 x hx).1.contMDiffWithinAt, fun z hz => ?_, fun x hx v => ?_⟩
  · have hx : f.symm z ∉ range p₀ := by
      rintro ⟨i, hi⟩
      exact hz ⟨i, by rw [← f.apply_symm_apply z, ← hi, hp]⟩
    refine (c1_of_dev h𝓛' h𝓛 hz hx f.symm.continuous.continuousAt ?_).1.contMDiffWithinAt
    filter_upwards [f.symm.continuous.continuousAt.eventually (hd _ hx)] with z' hz'
    rw [f.apply_symm_apply, f.apply_symm_apply] at hz'
    exact hz'.symm
  · rw [Matrix.one_mulVec]
    have e : c.complexCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = b.complexCovector x v :=
      congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h1 x hx).2
    rw [TranslationStructure.realCovector_def, TranslationStructure.realCovector_def, e]

/-- **structures whose forms differ by the differential of a small function are isomorphic**; away
from the cone disks the isomorphism moves a point `x` by at most `|h x|` -/
theorem exists_iso (hm : 0 < m) (H : Pr b c r h) (N : NatCharts b r) (N' : NatCharts c r) :
    ∃ f : S₀ ≃ₜ S₀, IsAffineHomeo b c 1 f ∧
      ∀ x ∈ Out N (3 * r), flatDist c x (f x) ≤ ENNReal.ofReal ‖h x‖ := by
  classical
  have hr := H.hr
  obtain ⟨𝓛, h𝓛⟩ := exists_natural b
  obtain ⟨𝓛', h𝓛'⟩ := exists_natural c
  set K := Out N (3 * r) with hK
  have hKo : IsOpen K := isOpen_out N (by linarith) (by linarith)
  have : Nonempty (ℂ → S₀) := ⟨fun _ => (inferInstance : Nonempty S₀).some⟩
  choose! E hE hEd using fun x (hx : x ∈ K) => H.exists_disk N N' h𝓛' hx
  have H₀ : Mv₀ 𝓛' K r E h := ⟨hr, hE, H.hh.continuous, fun x => by linarith [H.hs x]⟩
  choose ζ hζ hζg using H.exists_zeta N N' h𝓛' H₀
  have hζ0 : ∀ i, ζ i ≠ 0 := fun i h0 => by
    have := hζ i
    rw [h0, zero_pow (Nat.succ_ne_zero _)] at this
    exact zero_ne_one this
  have hζ1 : ∀ i, ‖ζ i‖ = 1 := fun i => by
    have := congrArg norm (hζ i)
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero _)).1 this
  let In : Fin m → S₀ → Prop := fun i x => x ∈ (N.c i).source ∧ ‖N.c i x‖ ^ (κ i + 1) < 8 * r
  have hInR : ∀ i x, In i x → ‖N.c i x‖ < N.R i := fun i x hx => norm_lt_R N (by linarith [hx.2])
  have hInu : ∀ i j x, In i x → In j x → i = j := fun i j x hi hj => by
    by_contra hij
    exact N.disj i j hij x hi.1 (hInR i x hi) hj.1 (hInR j x hj)
  let f : S₀ → S₀ := fun x => if hx : ∃ i, x ∈ (N.c i).source ∧ ‖N.c i x‖ ^ (κ i + 1) < 5 * r then
    (N'.c hx.choose).symm (ζ hx.choose * N.c hx.choose x) else mv E h x
  have fin : ∀ i x, In i x → f x = (N'.c i).symm (ζ i * N.c i x) := fun i x hi => by
    by_cases hx : ∃ i, x ∈ (N.c i).source ∧ ‖N.c i x‖ ^ (κ i + 1) < 5 * r
    · have e : hx.choose = i := hInu _ _ x ⟨hx.choose_spec.1, by linarith [hx.choose_spec.2]⟩ hi
      simp only [f, hx, ↓reduceDIte]
      rw [e]
    · simp only [f, hx, ↓reduceDIte]
      refine hζg i x hi.1 ?_ hi.2
      by_contra h1
      exact hx ⟨i, hi.1, by linarith [not_lt.1 h1]⟩
  have fout : ∀ x ∈ K, f x = mv E h x := fun x hxK => by
    by_cases hx : ∃ i, x ∈ (N.c i).source ∧ ‖N.c i x‖ ^ (κ i + 1) < 5 * r
    · obtain ⟨i, h1, h2⟩ := hx
      have hi : In i x := ⟨h1, by linarith⟩
      rw [fin i x hi, hζg i x h1 (hxK i h1 (hInR i x hi)) hi.2]
    · simp only [f, hx, ↓reduceDIte]
  have hcov : ∀ x, x ∉ K → ∃ i, In i x := fun x hx => by
    simp only [hK, Out, mem_ofPred_eq, not_forall, not_lt] at hx
    obtain ⟨i, h1, h2, h3⟩ := hx
    exact ⟨i, h1, by linarith⟩
  have hIno : ∀ i x, In i x → ∀ᶠ y in 𝓝 x, In i y := fun i x hx =>
    ((N.c i).open_source.eventually_mem hx.1 : ∀ᶠ y in 𝓝 x, y ∈ (N.c i).source).and
      ((((N.c i).continuousAt hx.1).norm.pow _).eventually (gt_mem_nhds hx.2))
  -- the rotation
  let φ : Fin m → OpenPartialHomeomorph S₀ S₀ := fun i =>
    (N.c i).trans ((Homeomorph.mulLeft₀ (ζ i) (hζ0 i)).toOpenPartialHomeomorph.trans (N'.c i).symm)
  have hφ : ∀ i x, φ i x = (N'.c i).symm (ζ i * N.c i x) := fun i x => rfl
  have hrot : ∀ i x, In i x → ζ i * N.c i x ∈ (N'.c i).target ∧ ‖ζ i * N.c i x‖ < N'.R i :=
    fun i x hx => by
      have h1 : ‖ζ i * N.c i x‖ < N'.R i := by
        rw [norm_mul, hζ1, one_mul]; exact norm_lt_R N' (by linarith [hx.2])
      exact ⟨N'.hball i (mem_closedBall_zero_iff.2 h1.le), h1⟩
  have hφs : ∀ i x, In i x → x ∈ (φ i).source := fun i x hx => by
    simp only [φ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨hx.1, mem_univ _, (hrot i x hx).1⟩
  have hfp : ∀ i, f (p₀ i) = p₀ i := fun i => by
    have hi : In i (p₀ i) := ⟨N.hp i, by
      rw [N.hp0, norm_zero, zero_pow (Nat.succ_ne_zero _)]; linarith⟩
    rw [fin i _ hi, N.hp0, mul_zero, ← N'.hp0 i, (N'.c i).left_inv (N'.hp i)]
  -- the map near a regular point
  have hreg : ∀ x, x ∉ range p₀ → f x ∉ range p₀ ∧ ContinuousAt f x ∧
      ∀ᶠ y in 𝓝 x, 𝓛'.c (f x) (f y) = 𝓛.c x y := fun x hx => by
    by_cases hxK : x ∈ K
    · have h1 : f =ᶠ[𝓝 x] mv E h := by
        filter_upwards [hKo.mem_nhds hxK] with y hy using fout y hy
      obtain ⟨h2, h3⟩ := H₀.dev hxK ((hKo.eventually_mem hxK : ∀ᶠ y in 𝓝 x, y ∈ K).mono
        fun y hy => Or.inl hy)
      refine ⟨by rw [fout x hxK]; exact H₀.notMem hxK, h2.congr h1.symm, ?_⟩
      have h4 : ∀ᶠ y in 𝓝 x, HD (fun y => 𝓛'.c x y + h y) (cv b y) y := by
        filter_upwards [hd_flat h𝓛' hx] with y hy
        rw [H.hd]
        exact hy.add (HD.of_contMDiffAt (H.hh y))
      filter_upwards [h1, h3, const_of_hd h4 (hd_flat h𝓛 hx)] with y b1 b2 b3
      rw [b1, fout x hxK, b2]
      rw [𝓛'.c_self, 𝓛.c_self] at b3
      linear_combination b3
    · obtain ⟨i, hi⟩ := hcov x hxK
      have hw0 : N.c i x ≠ 0 := fun h0 => hx ⟨i, by
        rw [← (N.c i).left_inv hi.1, h0, ← N.hp0 i, (N.c i).left_inv (N.hp i)]⟩
      obtain ⟨h1, h2⟩ := hrot i x hi
      have hu : N'.c i (f x) = ζ i * N.c i x := by rw [fin i x hi, (N'.c i).right_inv h1]
      have hfs : f x ∈ (N'.c i).source := by rw [fin i x hi]; exact (N'.c i).map_target h1
      have h3 : f =ᶠ[𝓝 x] φ i := (hIno i x hi).mono fun y hy => fin i y hy
      have h4 : ContinuousAt f x := ((φ i).continuousAt (hφs i x hi)).congr h3.symm
      have h5 : f x ∉ range p₀ := by
        rintro ⟨j, hj⟩
        by_cases hij : i = j
        · subst hij
          rw [← hj, N'.hp0] at hu
          exact mul_ne_zero (hζ0 i) hw0 hu.symm
        · refine N'.disj i j hij (f x) hfs (by rw [hu]; exact h2) (hj ▸ N'.hp j) ?_
          rw [← hj, N'.hp0, norm_zero]; exact N'.hR j
      refine ⟨h5, h4, ?_⟩
      have h6 : ∀ᶠ y in 𝓝 (f x), HD (fun y => N'.c i y ^ (κ i + 1)) (cv c y) y := by
        have e1 : ∀ᶠ y in 𝓝 (f x), y ∈ (N'.c i).source ∧ ‖N'.c i y‖ < N'.R i :=
          ((N'.c i).open_source.eventually_mem hfs : ∀ᶠ y in 𝓝 (f x), y ∈ (N'.c i).source).and
            (((N'.c i).continuousAt hfs).norm.eventually (gt_mem_nhds
              (by change ‖N'.c i (f x)‖ < _; rw [hu]; exact h2)))
        exact e1.mono fun y hy => hd_chart (N'.hc i) (N'.hω i) hy.1 hy.2
      have h7 : ∀ᶠ y in 𝓝 x, HD (fun y => N.c i y ^ (κ i + 1)) (cv b y) y :=
        (hIno i x hi).mono fun y hy => hd_chart (N.hc i) (N.hω i) hy.1 (hInR i y hy)
      filter_upwards [hIno i x hi, h4.eventually (const_of_hd h6 (hd_flat h𝓛' h5)),
        const_of_hd h7 (hd_flat h𝓛 hx)] with y b1 b2 b3
      have h8 : N'.c i (f y) = ζ i * N.c i y := by
        rw [fin i y b1, (N'.c i).right_inv (hrot i y b1).1]
      rw [h8, hu, mul_pow, mul_pow, hζ, one_mul, one_mul, 𝓛'.c_self] at b2
      rw [𝓛.c_self] at b3
      linear_combination b3 - b2
  -- the map is a homeomorphism
  have hloc : ∀ x, ∃ ψ : OpenPartialHomeomorph S₀ S₀, x ∈ ψ.source ∧ f =ᶠ[𝓝 x] ψ := fun x => by
    by_cases hx : x ∈ range p₀
    · obtain ⟨j, rfl⟩ := hx
      have hj : In j (p₀ j) := ⟨N.hp j, by
        rw [N.hp0, norm_zero, zero_pow (Nat.succ_ne_zero _)]; linarith⟩
      exact ⟨φ j, hφs j _ hj, (hIno j _ hj).mono fun y hy => fin j y hy⟩
    · obtain ⟨h1, h2, h3⟩ := hreg x hx
      refine ⟨(𝓛.c x).trans (𝓛'.c (f x)).symm, ?_, ?_⟩
      · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
        refine ⟨𝓛.mem x, ?_⟩
        rw [mem_preimage, 𝓛.c_self]
        exact 𝓛'.ball_sub _ (mem_ball_self (𝓛'.δ_pos _))
      · filter_upwards [h3, h2.eventually ((𝓛'.c (f x)).open_source.mem_nhds (𝓛'.mem _))]
          with y b1 b2
        change f y = (𝓛'.c (f x)).symm (𝓛.c x y)
        rw [← b1, (𝓛'.c (f x)).left_inv b2]
  obtain ⟨hfc, hfb⟩ := bij_of_local hloc (hfp ⟨0, hm⟩) fun x hx => by
    by_cases hxp : x ∈ range p₀
    · obtain ⟨j, rfl⟩ := hxp
      rw [hfp] at hx; exact hx
    · exact absurd ⟨_, hx.symm⟩ (hreg x hxp).1
  let F : S₀ ≃ₜ S₀ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc
  refine ⟨F, aff_of_dev h𝓛 h𝓛' hfp (fun x hx => (hreg x hx).1) fun x hx => (hreg x hx).2.2,
    fun x hx => ?_⟩
  change flatDist c x (f x) ≤ _
  rw [fout x hx, H₀.eq hx]
  exact hEd x hx _ (mem_ball_zero_iff.2 (by linarith [H.hs x]))

end Pr

end Sat19
end RationalBilliards
