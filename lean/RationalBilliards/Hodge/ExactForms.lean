/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.RelativePeriods
import RationalBilliards.Hodge.PathPrimitive

/-!
# Closed forms without periods are exact

Paper, tex 753–757, 1645–1649: `H¹(S, Σ; ℝ) = Hom(H₁(S, Σ), ℝ)`, and the arcs between zeros
generate `H₁(S, Σ)`.  In the form that is used here:

**`exists_primitive_of_arcs`**: a closed form `ξ` that vanishes near the marked points and has the
integral zero along every arc (a `C¹` path between marked points with no marked point in the
interior) is the differential of a `C¹` function that vanishes at the marked points.

The function at `x` is the integral of `ξ` along a *leg*, a `C¹` path from a marked point to `x`
(`Leg`); it does not depend on the leg (`Leg.unique`), can be continued in disks (`Leg.extend`), and
legs exist by connectedness.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold

namespace RationalBilliards
namespace Sat19Com

open Sec13 Sat11Top Sat12Com Cx Sat13

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {ξ : FF S₀}

/-- `U` is a primitive of `ξ` along the path `δ` near the time `t` -/
def GoodAt (ξ : FF S₀) (U : ℝ → ℂ) (δ : ℝ → S₀) (t : ℝ) : Prop :=
  ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ t ∧ ∃ f : S₀ → ℂ, (∀ᶠ y in 𝓝 (δ t), HD f (ξ y) y) ∧
    ∀ᶠ s in 𝓝 t, U s = f (δ s) + (U t - f (δ t))

namespace GoodAt

variable {U U' : ℝ → ℂ} {δ δ' : ℝ → S₀} {t : ℝ}

lemma congr (h : GoodAt ξ U δ t) (h1 : δ' =ᶠ[𝓝 t] δ) (h2 : U' =ᶠ[𝓝 t] U) : GoodAt ξ U' δ' t := by
  obtain ⟨hδ, f, hf, hU⟩ := h
  refine ⟨hδ.congr_of_eventuallyEq h1, f, by rw [h1.self_of_nhds]; exact hf, ?_⟩
  filter_upwards [h1, h2, hU] with s e1 e2 e3
  rw [e1, e2, e3, h1.self_of_nhds, h2.self_of_nhds]

lemma affine {a b : ℝ} (h : GoodAt ξ U δ (a * t + b)) (c d : ℂ) :
    c = 1 → GoodAt ξ (fun t => U (a * t + b) + d) (fun t => δ (a * t + b)) t := by
  rintro -
  obtain ⟨hδ, f, hf, hU⟩ := h
  have hc : ContinuousAt (fun t : ℝ => a * t + b) t := by fun_prop
  refine ⟨ContMDiffAt.comp (I' := 𝓘(ℝ)) (g := δ) (f := fun t : ℝ => a * t + b) t hδ
    (ContDiffAt.contMDiffAt (by fun_prop)), f, hf, ?_⟩
  filter_upwards [hc.eventually hU] with s hs
  rw [hs]; ring

lemma hasDerivAt (h : GoodAt ξ U δ t) : HasDerivAt U (fv ξ δ t) t := by
  obtain ⟨hδ, f, hf, hU⟩ := h
  have h1 := hasDerivAt_fv hf.self_of_nhds (hδ.mdifferentiableAt one_ne_zero)
  exact (h1.add_const _).congr_of_eventuallyEq hU

end GoodAt

/-- joining two paths that are constant near the common end -/
noncomputable def jn {Y : Type*} (a b : ℝ → Y) (t : ℝ) : Y :=
  if t ≤ 1 / 2 then a (2 * t + 0) else b (2 * t + -1)

section Join

variable {Y : Type*} {a b : ℝ → Y} {y : Y} (ha : ∀ t, 3 / 4 ≤ t → a t = y)
  (hb : ∀ t ≤ 1 / 4, b t = y)

include ha hb

lemma jn_left {t : ℝ} (ht : t < 5 / 8) : jn a b =ᶠ[𝓝 t] fun t => a (2 * t + 0) := by
  filter_upwards [Iio_mem_nhds ht] with s hs
  have hs : s < 5 / 8 := hs
  unfold jn
  split_ifs with h
  · rfl
  · rw [hb _ (by linarith), ha _ (by linarith)]

lemma jn_right {t : ℝ} (ht : 1 / 2 < t) : jn a b =ᶠ[𝓝 t] fun t => b (2 * t + -1) := by
  filter_upwards [Ioi_mem_nhds ht] with s hs
  have hs : 1 / 2 < s := hs
  unfold jn
  rw [ite_eq_right (not_le.2 hs)]

end Join

lemma goodAt_jn {U₁ U₂ : ℝ → ℂ} {δ₁ δ₂ : ℝ → S₀} {x : S₀} {a : ℂ}
    (h1 : ∀ t, GoodAt ξ U₁ δ₁ t) (h2 : ∀ t, GoodAt ξ U₂ δ₂ t) (e1 : ∀ t, 3 / 4 ≤ t → δ₁ t = x)
    (e2 : ∀ t ≤ 1 / 4, δ₂ t = x) (u1 : ∀ t, 3 / 4 ≤ t → U₁ t = a) (u2 : ∀ t ≤ 1 / 4, U₂ t = a)
    (t : ℝ) : GoodAt ξ (jn U₁ U₂) (jn δ₁ δ₂) t := by
  rcases lt_or_ge t (5 / 8) with ht | ht
  · have h := (h1 (2 * t + 0)).affine 1 0 rfl
    simp only [add_zero (U₁ _)] at h
    exact h.congr (jn_left e1 e2 ht) (jn_left u1 u2 ht)
  · have h := (h2 (2 * t + -1)).affine 1 0 rfl
    simp only [add_zero (U₂ _)] at h
    exact h.congr (jn_right e1 e2 (by linarith)) (jn_right u1 u2 (by linarith))

/-- **a leg**: a `C¹` path from a marked point to `x`, off the marked points after the start, with
the integral `a` of `ξ` along it -/
def Leg (p₀ : Fin m → S₀) (ξ : FF S₀) (i : Fin m) (x : S₀) (a : ℂ) : Prop :=
  ∃ (δ : ℝ → S₀) (U : ℝ → ℂ), (∀ t, GoodAt ξ U δ t) ∧ (∀ t ≤ 0, δ t = p₀ i ∧ U t = 0) ∧
    (∀ t, 3 / 4 ≤ t → δ t = x ∧ U t = a) ∧ ∀ t, 0 < t → δ t ∉ range p₀

lemma Leg.notMem {i : Fin m} {x : S₀} {a : ℂ} (h : Leg p₀ ξ i x a) : x ∉ range p₀ := by
  obtain ⟨δ, U, -, -, h1, h2⟩ := h
  have := h2 1 one_pos
  rwa [(h1 1 (by norm_num)).1] at this

/-- an arc between marked points -/
def Arc (p₀ : Fin m → S₀) (i j : Fin m) (δ : ℝ → S₀) : Prop :=
  ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ ∧ δ 0 = p₀ i ∧ δ 1 = p₀ j ∧ ∀ t ∈ Ioo (0 : ℝ) 1, δ t ∉ range p₀

/-- **the integral along an arc made of two legs** -/
lemma Leg.arc {i j : Fin m} {x : S₀} {a b : ℂ} (hξ : IsCl ξ) (h1 : Leg p₀ ξ i x a)
    (h2 : Leg p₀ ξ j x b) : ∃ δ, Arc p₀ i j δ ∧ fP ξ δ = a - b := by
  obtain ⟨δ₁, U₁, g1, s1, e1, n1⟩ := h1
  obtain ⟨δ₂, U₂, g2, s2, e2, n2⟩ := h2
  let δ₃ : ℝ → S₀ := fun t => δ₂ (-1 * t + 1)
  let U₃ : ℝ → ℂ := fun t => U₂ (-1 * t + 1) + (a - b)
  have g3 : ∀ t, GoodAt ξ U₃ δ₃ t := fun t => (g2 _).affine 1 (a - b) rfl
  have hd3 : ∀ t ≤ 1 / 4, δ₃ t = x := fun t ht => (e2 _ (by linarith)).1
  have hu3 : ∀ t ≤ 1 / 4, U₃ t = a := fun t ht => by
    show U₂ _ + (a - b) = a
    rw [(e2 _ (by linarith)).2]; ring
  have hg := goodAt_jn g1 g3 (fun t ht => (e1 t ht).1) hd3 (fun t ht => (e1 t ht).2) hu3
  have hsm : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (jn δ₁ δ₃) := fun t => (hg t).1
  have v0 : jn δ₁ δ₃ 0 = p₀ i ∧ jn U₁ U₃ 0 = 0 := by
    unfold jn
    rw [ite_eq_left (by norm_num), ite_eq_left (by norm_num)]
    exact s1 _ (by norm_num)
  have v1 : jn δ₁ δ₃ 1 = p₀ j ∧ jn U₁ U₃ 1 = a - b := by
    unfold jn
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    refine ⟨(s2 _ (by norm_num)).1, ?_⟩
    show U₂ _ + (a - b) = _
    rw [(s2 _ (by norm_num)).2, zero_add]
  refine ⟨jn δ₁ δ₃, ⟨hsm, v0.1, v1.1, fun t ht => ?_⟩, ?_⟩
  · unfold jn
    split_ifs with h
    · exact n1 _ (by linarith [ht.1])
    · exact n2 _ (by linarith [ht.2])
  · have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun t _ => (hg t).hasDerivAt) ((hξ.continuous_fv hsm).intervalIntegrable _ _)
    rw [v0.2, v1.2, sub_zero] at this
    exact this

/-- a disk around `x` with a primitive of `ξ` and no marked point off the centre -/
structure Dk (p₀ : Fin m → S₀) (ξ : FF S₀) (x : S₀) where
  c : OpenPartialHomeomorph S₀ ℂ
  hc : c ∈ atlas ℂ S₀
  hx : x ∈ c.source
  r : ℝ
  hr : 0 < r
  hb : ball (c x) r ⊆ c.target
  P : S₀ → ℂ
  hP : ∀ w ∈ ball (c x) r, HD P (ξ (c.symm w)) (c.symm w)
  hPc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 P x
  hn : ∀ w ∈ ball (c x) r, c.symm w ∈ range p₀ → w = c x

theorem exists_dk (p₀ : Fin m → S₀) (hξ : IsCl ξ) (x : S₀) : Nonempty (Dk p₀ ξ x) := by
  set c := chartAt ℂ x with hcd
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ _
  have hx : x ∈ c.source := mem_chart_source ℂ _
  obtain ⟨P, hPc, hP⟩ := hξ x
  have hO : (range p₀ \ {x})ᶜ ∈ 𝓝 x :=
    ((finite_range p₀).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  have hsy : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := (c.continuousAt_symm (c.map_source hx)).tendsto
    rwa [c.left_inv hx] at this
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((c.open_target.eventually_mem (c.map_source hx)).and
      ((hsy.eventually hP).and (hsy.eventually hO)))
  refine ⟨⟨c, hc, hx, r, hr, fun w hw => (hb w hw).1, P, fun w hw => (hb w hw).2.1, hPc,
    fun w hw hm => ?_⟩⟩
  have h1 : c.symm w = x := by
    by_contra hne
    exact (hb w hw).2.2 ⟨hm, hne⟩
  rw [← h1, c.right_inv (hb w hw).1]

namespace Dk

variable {x : S₀} (D : Dk p₀ ξ x)

/-- the disk as a set of points -/
noncomputable def N : Set S₀ := D.c.source ∩ D.c ⁻¹' ball (D.c x) D.r

lemma isOpen_N : IsOpen D.N := D.c.isOpen_inter_preimage isOpen_ball

lemma mem_N : x ∈ D.N := ⟨D.hx, mem_ball_self (x := D.c x) D.hr⟩

lemma hd {y : S₀} (hy : y ∈ D.N) : HD D.P (ξ y) y := by
  have := D.hP _ hy.2
  rwa [D.c.left_inv hy.1] at this

/-- a path in the disk -/
lemma good {q : ℝ → ℂ} (hq : ContDiff ℝ 1 q) (hqb : ∀ t, q t ∈ ball (D.c x) D.r) (a : ℂ) (t : ℝ) :
    GoodAt ξ (fun t => D.P (D.c.symm (q t)) + a) (fun t => D.c.symm (q t)) t := by
  have h1 := D.hb (hqb t)
  have hin : D.c.symm (q t) ∈ D.N := ⟨D.c.map_target h1, by
    show D.c (D.c.symm (q t)) ∈ ball (D.c x) D.r; rw [D.c.right_inv h1]; exact hqb t⟩
  refine ⟨(contMDiffAt_cs D.hc h1).comp t hq.contMDiff.contMDiffAt, D.P, ?_, ?_⟩
  · filter_upwards [D.isOpen_N.mem_nhds hin] with y hy using D.hd hy
  · exact Eventually.of_forall fun s => by ring

/-- **continuation in a disk** -/
lemma extend {i : Fin m} {y₁ y₂ : S₀} (h1 : y₁ ∈ D.N) (h2 : y₂ ∈ D.N) (hp : y₂ ∉ range p₀) {a : ℂ}
    (h : Leg p₀ ξ i y₁ a) : Leg p₀ ξ i y₂ (a + (D.P y₂ - D.P y₁)) := by
  have hp1 := h.notMem
  obtain ⟨δ₁, U₁, g1, s1, e1, n1⟩ := h
  obtain ⟨q, hq, hq0, hq1, hqb⟩ := Sat17.exists_disk_path h1.2 h2.2
  have g2 := D.good hq (fun t => (hqb t).1) (a - D.P y₁)
  have c0 : ∀ t ≤ 1 / 4, D.c.symm (q t) = y₁ := fun t ht => by
    rw [hq0 t ht]; exact D.c.left_inv h1.1
  have c1 : ∀ t, 1 / 2 ≤ t → D.c.symm (q t) = y₂ := fun t ht => by
    rw [hq1 t ht]; exact D.c.left_inv h2.1
  have hg := goodAt_jn g1 g2 (fun t ht => (e1 t ht).1) c0 (fun t ht => (e1 t ht).2)
    (a := a) (fun t ht => by rw [c0 t ht]; ring)
  refine ⟨_, _, hg, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · unfold jn
    rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]
    exact s1 _ (by linarith)
  · unfold jn
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
    have h3 := c1 (2 * t + -1) (by linarith)
    refine ⟨h3, ?_⟩
    show D.P (D.c.symm (q (2 * t + -1))) + (a - D.P y₁) = _
    rw [h3]; ring
  · unfold jn
    split_ifs with h
    · exact n1 _ (by linarith)
    · intro hm
      have h3 := D.hn _ (hqb _).1 hm
      by_cases hc : D.c x = D.c y₁ ∨ D.c x = D.c y₂
      · -- the centre is not marked
        have h4 : x ∉ range p₀ := by
          rcases hc with hc | hc
          · rw [D.c.injOn D.hx h1.1 hc]; exact hp1
          · rw [D.c.injOn D.hx h2.1 hc]; exact hp
        apply h4
        have h5 : D.c.symm (q (2 * t + -1)) = x := by rw [h3]; exact D.c.left_inv D.hx
        have h6 : D.c.symm (q (2 * t + -1)) ∈ range p₀ := hm
        rwa [h5] at h6
      · push Not at hc
        exact (hqb _).2 (Ne.symm hc.1) (Ne.symm hc.2) h3

/-- **the first leg**: radial paths from a marked point, where `ξ` vanishes -/
lemma start {i : Fin m} (D : Dk p₀ ξ (p₀ i)) {y : S₀} (hy : y ∈ D.N) (hp : y ∉ range p₀) :
    Leg p₀ ξ i y (D.P y - D.P (p₀ i)) := by
  let s : ℝ → ℝ := fun t => Real.smoothTransition (2 * t)
  have hs : ContDiff ℝ 1 s := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hsC : ContDiff ℝ 1 fun t => ((s t : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hs
  have hs0 : ∀ t ≤ 0, s t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hs1 : ∀ t, 1 / 2 ≤ t → s t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hsp : ∀ t, 0 < t → 0 < s t := fun t ht => Real.smoothTransition.pos_of_pos (by linarith)
  have hsl : ∀ t, s t ≤ 1 := fun t => Real.smoothTransition.le_one _
  have hsn : ∀ t, 0 ≤ s t := fun t => Real.smoothTransition.nonneg _
  let q : ℝ → ℂ := fun t => D.c (p₀ i) + (s t : ℂ) * (D.c y - D.c (p₀ i))
  have hq : ContDiff ℝ 1 q := contDiff_const.add (hsC.mul contDiff_const)
  have hne : D.c y ≠ D.c (p₀ i) := fun h => hp ⟨i, (D.c.injOn hy.1 D.hx h).symm⟩
  have hqb : ∀ t, q t ∈ ball (D.c (p₀ i)) D.r := fun t => by
    have h1 : dist (D.c y) (D.c (p₀ i)) < D.r := hy.2
    rw [dist_eq_norm] at h1
    rw [mem_ball, dist_eq_norm]
    simp only [q, add_sub_cancel_left]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hsn t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hsl t)).trans_lt h1
  have c0 : ∀ t ≤ 0, D.c.symm (q t) = p₀ i := fun t ht => by
    simp only [q, hs0 t ht, Complex.ofReal_zero, zero_mul, add_zero]
    exact D.c.left_inv D.hx
  have c1 : ∀ t, 1 / 2 ≤ t → D.c.symm (q t) = y := fun t ht => by
    simp only [q, hs1 t ht, Complex.ofReal_one, one_mul, add_sub_cancel]
    exact D.c.left_inv hy.1
  refine ⟨_, _, D.good hq hqb (-D.P (p₀ i)), fun t ht => ?_, fun t ht => ?_, fun t ht hm => ?_⟩
  · rw [c0 t ht]; exact ⟨rfl, by ring⟩
  · rw [c1 t (by linarith)]; exact ⟨rfl, by ring⟩
  · have h3 := D.hn _ (hqb t) hm
    simp only [q, add_eq_left, mul_eq_zero, Complex.ofReal_eq_zero] at h3
    rcases h3 with h3 | h3
    · exact (hsp t ht).ne' h3
    · exact hne (sub_eq_zero.1 h3)

end Dk

/-- every neighbourhood contains an unmarked point -/
lemma exists_unmarked (p₀ : Fin m → S₀) {x : S₀} {O : Set S₀} (hO : O ∈ 𝓝 x) :
    ∃ y ∈ O, y ∉ range p₀ := by
  by_contra hcon
  push Not at hcon
  set c := chartAt ℂ x
  have hx : x ∈ c.source := mem_chart_source ℂ _
  have h1 : c '' (c.source ∩ O) ∈ 𝓝 (c x) := by
    rw [← c.map_nhds_eq hx]
    exact image_mem_map (inter_mem (c.open_source.mem_nhds hx) hO)
  have h3 : (c.source ∩ O).Finite := (finite_range p₀).subset fun y hy => hcon y hy.2
  have h2 : (c '' (c.source ∩ O)).Finite := h3.image _
  exact infinite_of_mem_nhds _ h1 h2

/-- **legs exist** at every unmarked point (connectedness) -/
theorem exists_leg [Nonempty (Fin m)] (hξ : IsCl ξ) {x : S₀} (hx : x ∉ range p₀) :
    ∃ i a, Leg p₀ ξ i x a := by
  let G : Set S₀ := {x | ∀ᶠ y in 𝓝 x, y ∉ range p₀ → ∃ i a, Leg p₀ ξ i y a}
  have hop : IsOpen G := isOpen_iff_mem_nhds.2 fun x hx => eventually_eventually_nhds.2 hx
  have hcl : IsClosed G := by
    refine isClosed_iff_frequently.2 fun x hx => ?_
    obtain ⟨D⟩ := exists_dk p₀ hξ x
    obtain ⟨x', h1, h2⟩ := (hx.and_eventually (D.isOpen_N.mem_nhds D.mem_N)).exists
    have h1' : ∀ᶠ y in 𝓝 x', y ∉ range p₀ → ∃ i a, Leg p₀ ξ i y a := h1
    obtain ⟨y₁, ⟨h3, h4⟩, h5⟩ := exists_unmarked p₀ (inter_mem h1' (D.isOpen_N.mem_nhds h2))
    obtain ⟨i, a, h6⟩ := h3 h5
    show ∀ᶠ y in 𝓝 x, _
    filter_upwards [D.isOpen_N.mem_nhds D.mem_N] with y hy hp
    exact ⟨i, _, D.extend h4 hy hp h6⟩
  have hne : G.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty (Fin m)›
    obtain ⟨D⟩ := exists_dk p₀ hξ (p₀ i)
    refine ⟨p₀ i, ?_⟩
    show ∀ᶠ y in 𝓝 (p₀ i), _
    filter_upwards [D.isOpen_N.mem_nhds D.mem_N] with y hy hp
    exact ⟨i, _, D.start hy hp⟩
  have h1 : x ∈ G := by rw [IsClopen.eq_univ ⟨hcl, hop⟩ hne]; trivial
  exact h1.self_of_nhds hx

/-- **closed forms without periods are exact** -/
theorem exists_primitive_of_arcs [Nonempty (Fin m)] (hξ : ξ ∈ VF p₀)
    (h0 : ∀ i j δ, Arc p₀ i j δ → fP ξ δ = 0) :
    ∃ F : S₀ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F ∧ (∀ x, HD F (ξ x) x) ∧ ∀ i, F (p₀ i) = 0 := by
  classical
  have huniq : ∀ {i j x a b}, Leg p₀ ξ i x a → Leg p₀ ξ j x b → a = b := by
    intro i j x a b h1 h2
    obtain ⟨δ, h3, h4⟩ := h1.arc hξ.1 h2
    rw [h0 i j δ h3] at h4
    exact (sub_eq_zero.1 h4.symm)
  choose I F₀ hF₀ using fun x : {x // x ∉ range p₀} => exists_leg hξ.1 x.2
  let F : S₀ → ℂ := fun x => if h : x ∉ range p₀ then F₀ ⟨x, h⟩ else 0
  have hF : ∀ {i x a}, Leg p₀ ξ i x a → F x = a := fun {i x a} h => by
    have h1 : F x = F₀ ⟨x, h.notMem⟩ := dite_eq_left h.notMem
    rw [h1]; exact huniq (hF₀ ⟨x, h.notMem⟩) h
  have hF0 : ∀ i, F (p₀ i) = 0 := fun i => dite_eq_right (not_not.2 (mem_range_self i))
  -- the local form
  have hloc : ∀ x, ∃ P : S₀ → ℂ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 P x ∧ (HD P (ξ x) x) ∧
      F =ᶠ[𝓝 x] P := by
    intro x
    obtain ⟨D⟩ := exists_dk p₀ hξ.1 x
    by_cases hx : x ∈ range p₀
    · obtain ⟨i, rfl⟩ := hx
      -- the form vanishes near the marked point, so its primitive is constant
      have h1 : ∀ᶠ y in 𝓝 (p₀ i), D.P y - (fun _ => (0 : ℂ)) y = D.P (p₀ i) - 0 :=
        const_of_hd (η := ξ) (by
          filter_upwards [D.isOpen_N.mem_nhds D.mem_N] with y hy using D.hd hy) (by
          filter_upwards [hξ.2 i] with y hy
          rw [hy]; exact HD.const 0 y)
      have h2 : F =ᶠ[𝓝 (p₀ i)] fun _ => 0 := by
        filter_upwards [h1, D.isOpen_N.mem_nhds D.mem_N] with y h3 h4
        by_cases hy : y ∈ range p₀
        · obtain ⟨j, rfl⟩ := hy; exact hF0 j
        · rw [hF (D.start h4 hy)]
          simpa using sub_eq_zero.2 h3
      refine ⟨fun _ => 0, contMDiffAt_const, ?_, h2⟩
      rw [(hξ.2 i).self_of_nhds]; exact HD.const 0 _
    · have h1 := hF₀ ⟨x, hx⟩
      refine ⟨fun y => D.P y + (F x - D.P x), D.hPc.add contMDiffAt_const, ?_, ?_⟩
      · have := (D.hd D.mem_N).add (HD.const (F x - D.P x) x)
        rwa [add_zero] at this
      · filter_upwards [D.isOpen_N.mem_nhds D.mem_N,
          (finite_range p₀).isClosed.isOpen_compl.mem_nhds hx] with y h2 h3
        rw [hF (D.extend D.mem_N h2 h3 h1), hF h1]; ring
  refine ⟨F, fun x => ?_, fun x => ?_, hF0⟩
  · obtain ⟨P, h1, -, h3⟩ := hloc x
    exact h1.congr_of_eventuallyEq h3
  · obtain ⟨P, -, h2, h3⟩ := hloc x
    exact h2.congr h3

end Sat19Com
end RationalBilliards
