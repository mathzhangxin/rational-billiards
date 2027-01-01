/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C08_IntegralForms

/-!
# Construction of a stratum, 9: primitives on convex pieces

Let `J : ℂ → S₀` be continuous on a convex set `V`, and let `J ∘ φ` be `C¹` for `C¹` paths `φ` in
`V` (`Good J V`: a chart, or a closed polygon without its corners).  For a closed form `ζ` that
vanishes near the marked points the integrals along the images of segments are additive
(`Good.add`), so `ζ` has a primitive on `V` (`Good.sub`, `Good.near`).  In particular every point
has arbitrarily small neighbourhoods on which all these forms have primitives (`exists_nice`).

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com

set_option linter.unusedSectionVars false

/-- (D) the segment from `x` to `y`, with zero speed at the ends -/
noncomputable def sg (x y : ℂ) (t : ℝ) : ℂ := x + ((Real.smoothTransition t : ℝ) : ℂ) * (y - x)

lemma contDiff_st : ContDiff ℝ 1 fun t : ℝ => ((Real.smoothTransition t : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff

lemma contDiff_sg (x y : ℂ) : ContDiff ℝ 1 (sg x y) :=
  contDiff_const.add (contDiff_st.mul contDiff_const)

@[simp] lemma sg_zero (x y : ℂ) : sg x y 0 = x := by simp [sg]
@[simp] lemma sg_one (x y : ℂ) : sg x y 1 = y := by simp [sg]

lemma lin_mem_conv {V : Set ℂ} (hV : Convex ℝ V) {x y : ℂ} (hx : x ∈ V) (hy : y ∈ V) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) : x + (s : ℂ) * (y - x) ∈ V := by
  have h := hV hx hy (sub_nonneg.2 h1) h0 (by ring)
  have e : (1 - s) • x + s • y = x + (s : ℂ) * (y - x) := by
    simp only [Complex.real_smul]; push_cast; ring
  rwa [e] at h

lemma sg_mem {V : Set ℂ} (hV : Convex ℝ V) {x y : ℂ} (hx : x ∈ V) (hy : y ∈ V) (t : ℝ) :
    sg x y t ∈ V :=
  lin_mem_conv hV hx hy (Real.smoothTransition.nonneg t) (Real.smoothTransition.le_one t)

section

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) a map of the plane that is continuous on a convex set and maps its `C¹` paths to `C¹`
paths -/
structure Good (J : ℂ → S₀) (V : Set ℂ) : Prop where
  conv : Convex ℝ V
  cont : ContinuousOn J V
  path : ∀ φ : ℝ → ℂ, ContDiff ℝ 1 φ → (∀ t, φ t ∈ V) → ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 fun t => J (φ t)

variable {J : ℂ → S₀} {V : Set ℂ}

lemma Good.mono (G : Good J V) {W : Set ℂ} (hW : Convex ℝ W) (h : W ⊆ V) : Good J W :=
  ⟨hW, G.cont.mono h, fun φ hφ ht => G.path φ hφ fun t => h (ht t)⟩

lemma Good.seg (G : Good J V) {x y : ℂ} (hx : x ∈ V) (hy : y ∈ V) :
    IsC1Path (J x) (J y) fun t => J (sg x y t) :=
  ⟨G.path _ (contDiff_sg x y) (sg_mem G.conv hx hy), by simp, by simp⟩

/-- the integral of a closed form over two pieces of a path -/
lemma fP_split {η : FF S₀} (hη : IsCl η) {γ γ₁ γ₂ : ℝ → S₀} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (h₁ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ₁) (h₂ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ₂)
    (e1 : ∀ t < 1 / 2, γ t = γ₁ (Real.smoothTransition (4 * t)))
    (e2 : ∀ t > 1 / 4, γ t = γ₂ (Real.smoothTransition (4 * t - 2))) :
    fP η γ = fP η γ₁ + fP η γ₂ := by
  let σ₁ : ℝ → ℝ := fun t => Real.smoothTransition (4 * t)
  let σ₂ : ℝ → ℝ := fun t => Real.smoothTransition (4 * t - 2)
  have hc₁ : ContDiff ℝ 1 σ₁ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hc₂ : ContDiff ℝ 1 σ₂ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have b1 : σ₁ 0 = 0 := by simp [σ₁]
  have b1' : σ₁ (3 / 8) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have b2 : σ₂ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have b2' : σ₂ (3 / 8) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hi : ∀ a b, IntervalIntegrable (fv η γ) volume a b := fun a b =>
    (hη.continuous_fv hγ).intervalIntegrable a b
  have c1 : ∫ t in (0 : ℝ)..3 / 8, fv η γ t = fP η γ₁ := by
    have h3 := fP_comp hη h₁ hc₁ 0 (3 / 8)
    rw [b1, b1'] at h3
    rw [fP, ← h3]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    refine fv_congr ?_
    filter_upwards [Iio_mem_nhds (show t < 1 / 2 by linarith [ht.2])] with s hs using e1 s hs
  have c2 : ∫ t in (3 / 8 : ℝ)..1, fv η γ t = fP η γ₂ := by
    have h3 := fP_comp hη h₂ hc₂ (3 / 8) 1
    rw [b2, b2'] at h3
    rw [fP, ← h3]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    refine fv_congr ?_
    filter_upwards [Ioi_mem_nhds (show 1 / 4 < t by linarith [ht.1])] with s hs using e2 s hs
  rw [← c1, ← c2]
  exact (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)).symm

/-- **the integrals along segments are additive** -/
theorem Good.add (G : Good J V) (hinj : Function.Injective p₀) (a : TranslationStructure S₀ p₀ κ)
    {ζ : FF S₀} (hζ : ζ ∈ VF p₀) {x y z : ℂ} (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) :
    fP ζ (fun t => J (sg x z t)) = fP ζ (fun t => J (sg x y t)) + fP ζ fun t => J (sg y z t) := by
  let σ₁ : ℝ → ℝ := fun t => Real.smoothTransition (4 * t)
  let σ₂ : ℝ → ℝ := fun t => Real.smoothTransition (4 * t - 2)
  have hc₁ : ContDiff ℝ 1 σ₁ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hc₂ : ContDiff ℝ 1 σ₂ := Real.smoothTransition.contDiff.comp (by fun_prop)
  let φ : ℝ → ℂ := fun t => x + ((Real.smoothTransition (σ₁ t) : ℝ) : ℂ) * (y - x) +
    ((Real.smoothTransition (σ₂ t) : ℝ) : ℂ) * (z - y)
  have hφ : ContDiff ℝ 1 φ :=
    (contDiff_const.add ((contDiff_st.comp hc₁).mul contDiff_const)).add
      ((contDiff_st.comp hc₂).mul contDiff_const)
  have e1 : ∀ t < 1 / 2, φ t = sg x y (σ₁ t) := fun t ht => by
    have h : σ₂ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [φ, sg, h]
  have e2 : ∀ t > 1 / 4, φ t = sg y z (σ₂ t) := fun t ht => by
    have h : σ₁ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [φ, sg, h]
  have hφV : ∀ t, φ t ∈ V := fun t => by
    by_cases ht : t < 1 / 2
    · rw [e1 t ht]; exact sg_mem G.conv hx hy _
    · rw [e2 t (by linarith [not_lt.1 ht])]; exact sg_mem G.conv hy hz _
  have h1 := fP_split hζ.1 (G.path φ hφ hφV) (G.seg hx hy).smooth (G.seg hy hz).smooth
    (fun t ht => congrArg J (e1 t ht)) (fun t ht => congrArg J (e2 t ht))
  rw [← h1]
  -- the homotopy
  let Φ : unitInterval × ℝ → ℂ := fun q => φ q.2 + ((q.1 : ℝ) : ℂ) * (sg x z q.2 - φ q.2)
  have hΦ : Continuous Φ := by
    have a1 : Continuous fun q : unitInterval × ℝ => φ q.2 := hφ.continuous.comp continuous_snd
    have a2 : Continuous fun q : unitInterval × ℝ => sg x z q.2 :=
      (contDiff_sg x z).continuous.comp continuous_snd
    have a3 : Continuous fun q : unitInterval × ℝ => ((q.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)
    exact a1.add (a3.mul (a2.sub a1))
  have hΦV : ∀ q, Φ q ∈ V := fun q =>
    lin_mem_conv G.conv (hφV _) (sg_mem G.conv hx hz _) q.1.2.1 q.1.2.2
  have p0 : φ 0 = x := by rw [e1 0 (by norm_num)]; simp [σ₁]
  have p1 : φ 1 = z := by
    rw [e2 1 (by norm_num), show σ₂ 1 = 1 from Real.smoothTransition.one_of_one_le (by norm_num)]
    simp
  have h2 := same_of_homotopy (p₀ := p₀) (κ := κ) (G := fun q => J (Φ q))
    (G.cont.comp_continuous hΦ hΦV)
    (fun s => G.path (fun t => Φ (s, t))
      (hφ.add ((contDiff_const (c := ((s : ℝ) : ℂ))).mul ((contDiff_sg x z).sub hφ)))
      fun t => hΦV (s, t))
    (fun s => by simp [Φ, p0]) (fun s => by simp [Φ, p1])
  have h3 : (fun t => J (Φ (1, t))) = fun t => J (sg x z t) := by
    funext t; congr 1; simp [Φ]
  have h4 : (fun t => J (Φ (0, t))) = fun t => J (φ t) := by
    funext t; congr 1; simp [Φ]
  rw [h3, h4] at h2
  exact h2.fP hinj a (G.seg hx hz).smooth (G.path φ hφ hφV) hζ

lemma Good.self (G : Good J V) (hinj : Function.Injective p₀) (a : TranslationStructure S₀ p₀ κ)
    {ζ : FF S₀} (hζ : ζ ∈ VF p₀) {x : ℂ} (hx : x ∈ V) : fP ζ (fun t => J (sg x x t)) = 0 := by
  have := G.add hinj a hζ hx hx hx
  linear_combination -this

/-- the integral along a segment on whose image there is a primitive -/
lemma Good.prim (G : Good J V) {ζ : FF S₀} (hζ : IsCl ζ) {f : S₀ → ℂ} {x y : ℂ} {W : Set ℂ}
    (hW : Convex ℝ W) (hx : x ∈ V ∩ W) (hy : y ∈ V ∩ W)
    (hf : ∀ z ∈ V ∩ W, HD f (ζ (J z)) (J z)) :
    fP ζ (fun t => J (sg x y t)) = f (J y) - f (J x) := by
  have h := fP_of_prim hζ (G.seg hx.1 hy.1).smooth fun t _ =>
    hf _ (sg_mem (G.conv.inter hW) hx hy t)
  simpa using h

/-- **the integral from a base point is a primitive** along `J` -/
theorem Good.near (G : Good J V) {ζ : FF S₀} (hζ : IsCl ζ) {x : ℂ} (hx : x ∈ V) {f : S₀ → ℂ}
    (hf : ∀ᶠ y in 𝓝 (J x), HD f (ζ y) y) :
    ∀ᶠ y in 𝓝[V] x, fP ζ (fun t => J (sg x y t)) = f (J y) - f (J x) := by
  have h1 := (G.cont x hx).eventually hf
  obtain ⟨r, hr, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with y a b
  exact G.prim hζ (convex_ball x r) ⟨hx, mem_ball_self hr⟩ ⟨a, b⟩ fun z hz => h2 ⟨hz.2, hz.1⟩

/-- the inverse of a chart is good on balls -/
lemma good_symm {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) {z : ℂ} {r : ℝ}
    (hb : ball z r ⊆ c.target) : Good (S₀ := S₀) c.symm (ball z r) :=
  ⟨convex_ball z r, c.continuousOn_symm.mono hb, fun _ hφ ht t =>
    (contMDiffAt_cs hc (hb (ht t))).comp t hφ.contMDiff.contMDiffAt⟩

/-- **small neighbourhoods on which all the forms have primitives** -/
theorem exists_nice (hinj : Function.Injective p₀) (a : TranslationStructure S₀ p₀ κ) (x : S₀)
    {N : Set S₀} (hN : N ∈ 𝓝 x) : ∃ O ∈ 𝓝 x, O ⊆ N ∧
      ∀ ζ ∈ VF p₀, ∃ f : S₀ → ℂ, ∀ y ∈ O, HD f (ζ y) y := by
  set c := chartAt ℂ x with hcd
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ _
  have hx : x ∈ c.source := mem_chart_source ℂ _
  have hsy : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := (c.continuousAt_symm (c.map_source hx)).tendsto
    rwa [c.left_inv hx] at this
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((c.open_target.eventually_mem (c.map_source hx)).and (hsy.eventually hN))
  have G := good_symm hc (z := c x) (r := r) fun z hz => (hb z hz).1
  refine ⟨c.source ∩ c ⁻¹' ball (c x) r, (c.isOpen_inter_preimage isOpen_ball).mem_nhds
    ⟨hx, mem_ball_self (x := c x) hr⟩, fun y hy => ?_, fun ζ hζ => ?_⟩
  · have := (hb _ hy.2).2
    rwa [c.left_inv hy.1] at this
  · refine ⟨fun y => fP ζ fun t => c.symm (sg (c x) (c y) t), fun y hy => ?_⟩
    obtain ⟨g, -, hg⟩ := hζ.1 y
    have h1 := G.near hζ.1 hy.2 (f := g) (by rwa [c.left_inv hy.1])
    rw [isOpen_ball.nhdsWithin_eq hy.2] at h1
    have h2 := (c.continuousAt hy.1).eventually h1
    have h3 := hg.self_of_nhds.add
      (HD.const ((fP ζ fun t => c.symm (sg (c x) (c y) t)) - g y) y)
    rw [add_zero] at h3
    refine h3.congr ?_
    filter_upwards [h2, (c.isOpen_inter_preimage isOpen_ball).mem_nhds hy] with w a1 a2
    rw [G.add hinj a hζ (mem_ball_self hr) hy.2 a2.2, a1, c.left_inv hy.1, c.left_inv a2.1]
    ring

end

end Sat19
end RationalBilliards
