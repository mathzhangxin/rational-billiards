/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.AbelianStratum
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# A cone atlas is a translation structure

A cone atlas on a compact surface consists of flat charts and of charts `w ↦ w^{k+1}` at finitely
many centres. Its charts form a holomorphic atlas, since a continuous function with a holomorphic
power is holomorphic (`analyticAt_of_pow`), and it is a translation structure with zeros of order
`k` at the centres (`ConeAtlas.translationStructure`).
-/

open Set Filter Topology Dynamics
open scoped Dynamics Manifold
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface TauCeti.RiemannSurface.OneForm

namespace RationalBilliards
namespace Sat18

/-! ### Roots of holomorphic functions -/

/-- a continuous function with a nonzero differentiable power is differentiable -/
lemma differentiableAt_of_pow {f h : ℂ → ℂ} {z : ℂ} {n : ℕ} (hn : n ≠ 0) (hf : ContinuousAt f z)
    (hfh : ∀ᶠ w in 𝓝 z, f w ^ n = h w) (hh : DifferentiableAt ℂ h z) (h0 : f z ≠ 0) :
    DifferentiableAt ℂ f z := by
  have h1 : HasStrictDerivAt (fun w : ℂ => w ^ n) (n * f z ^ (n - 1)) (f z) :=
    hasStrictDerivAt_pow n (f z)
  have h2 : (n * f z ^ (n - 1) : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 hn) (pow_ne_zero _ h0)
  have h3 := h1.eventually_left_inverse h2
  have h4 : f =ᶠ[𝓝 z] h1.localInverse _ _ _ h2 ∘ h := by
    filter_upwards [hf.eventually h3, hfh] with w hw hw'
    rw [Function.comp_apply, ← hw']; exact hw.symm
  have h5 : DifferentiableAt ℂ (h1.localInverse _ _ _ h2) (h z) := by
    have := (h1.to_localInverse h2).hasDerivAt.differentiableAt
    rwa [hfh.self_of_nhds] at this
  exact (h5.comp z hh).congr_of_eventuallyEq h4

/-- **a continuous function with a holomorphic power is holomorphic** -/
theorem analyticAt_of_pow {f h : ℂ → ℂ} {z : ℂ} {n : ℕ} (hn : n ≠ 0)
    (hf : ∀ᶠ w in 𝓝 z, ContinuousAt f w) (hfh : ∀ᶠ w in 𝓝 z, f w ^ n = h w)
    (hh : AnalyticAt ℂ h z) : AnalyticAt ℂ f z := by
  rcases hh.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · refine (analyticAt_const (v := (0 : ℂ))).congr ?_
    filter_upwards [h0, hfh] with w h1 h2
    rw [h1] at h2
    exact (pow_eq_zero_iff hn).1 h2 |>.symm
  · refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      hf.self_of_nhds
    have h1 := hf.filter_mono (nhdsWithin_le_nhds (s := {z}ᶜ))
    have h2 := hfh.eventually_nhds.filter_mono (nhdsWithin_le_nhds (s := {z}ᶜ))
    have h3 := hh.eventually_analyticAt.filter_mono (nhdsWithin_le_nhds (s := {z}ᶜ))
    filter_upwards [h0, h1, h2, h3] with w a b c d
    refine differentiableAt_of_pow hn b c d.differentiableAt fun h4 => a ?_
    rw [← c.self_of_nhds, h4, zero_pow hn]

/-- (D) `e ^ n` and `e' ^ n'` differ by a constant near every common point -/
def Compat {S : Type} [TopologicalSpace S] (e e' : OpenPartialHomeomorph S ℂ) (n n' : ℕ) : Prop :=
  ∀ w, w ∈ e.source → w ∈ e'.source →
    ∀ᶠ w' in 𝓝 w, e w' ^ n - e' w' ^ n' = e w ^ n - e' w ^ n'

lemma Compat.symm {S : Type} [TopologicalSpace S] {e e' : OpenPartialHomeomorph S ℂ} {n n' : ℕ}
    (h : Compat e e' n n') : Compat e' e n' n := fun w hw hw' => by
  filter_upwards [h w hw' hw] with w' h'
  linear_combination -h'

/-- the change of coordinates is holomorphic -/
lemma analyticAt_trans {S : Type} [TopologicalSpace S] {e e' : OpenPartialHomeomorph S ℂ}
    {n n' : ℕ} (hn' : n' ≠ 0) (h : Compat e e' n n') {z : ℂ} (hz : z ∈ (e.symm ≫ₕ e').source) :
    AnalyticAt ℂ (e.symm ≫ₕ e') z := by
  have hs : (e.symm ≫ₕ e').source ∈ 𝓝 z := (e.symm ≫ₕ e').open_source.mem_nhds hz
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hz
  obtain ⟨h1, h2⟩ := hz
  have h2 : e.symm z ∈ e'.source := h2
  have h3 := h _ (e.map_target h1) h2
  have h4 := (e.continuousAt_symm h1).eventually h3
  set c := e (e.symm z) ^ n - e' (e.symm z) ^ n'
  refine analyticAt_of_pow (h := fun w => w ^ n - c) hn' ?_ ?_ (by fun_prop)
  · filter_upwards [hs] with w hw
    exact (e.symm ≫ₕ e').continuousAt hw
  · filter_upwards [h4, e.open_target.mem_nhds h1] with w hw hw'
    rw [e.right_inv hw'] at hw
    change e' (e.symm w) ^ n' = _
    rw [← hw]; ring

/-! ### Cone atlases -/

/-- (D) a cone atlas: charts centred at the points, such that the powers `z ^ n` are developing
maps: two of them differ by a constant near every common point -/
structure ConeAtlas (S : Type) [TopologicalSpace S] where
  /-- the chart at a point -/
  chart : S → OpenPartialHomeomorph S ℂ
  /-- the angle at a point is `2 π` times this number -/
  deg : S → ℕ
  deg_ne : ∀ x, deg x ≠ 0
  mem : ∀ x, x ∈ (chart x).source
  centre : ∀ x, chart x x = 0
  compat : ∀ x y w, w ∈ (chart x).source → w ∈ (chart y).source → ∀ᶠ w' in 𝓝 w,
    chart x w' ^ deg x - chart y w' ^ deg y = chart x w ^ deg x - chart y w ^ deg y

namespace ConeAtlas

variable {S : Type} [TopologicalSpace S] (H : ConeAtlas S)

/-- the atlas -/
@[implicit_reducible]
noncomputable def charted : ChartedSpace ℂ S where
  atlas := range H.chart
  chartAt := H.chart
  mem_chart_source := H.mem
  chart_mem_atlas x := mem_range_self x

/-- the developing map at a point -/
noncomputable def dev (x : S) (y : S) : ℂ := H.chart x y ^ H.deg x

lemma compat' (x y : S) : Compat (H.chart x) (H.chart y) (H.deg x) (H.deg y) := H.compat x y

/-- the charts are a holomorphic atlas -/
theorem isManifold (n : WithTop ℕ∞) : @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) n S _ H.charted := by
  let _ := H.charted
  refine isManifold_of_contDiffOn 𝓘(ℂ) n S ?_
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ z ⟨hz, -⟩
  exact ((analyticAt_trans (H.deg_ne y) (H.compat' x y) hz).contDiffAt).contDiffWithinAt

/-- the charts are a smooth atlas -/
theorem isManifold_real (n : WithTop ℕ∞) :
    @IsManifold ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) n S _ H.charted := by
  let _ := H.charted
  refine isManifold_of_contDiffOn 𝓘(ℝ, ℂ) n S ?_
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ z ⟨hz, -⟩
  exact (((analyticAt_trans (H.deg_ne y)
      (H.compat' x y) hz).contDiffAt).restrict_scalars ℝ).contDiffWithinAt

/-- a further chart whose power is a developing map is a chart of the complex structure -/
theorem mem_maximalAtlas {e : OpenPartialHomeomorph S ℂ} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x, Compat (H.chart x) e (H.deg x) n) :
    letI := H.charted
    e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S := by
  let _ := H.charted
  rw [IsManifold.mem_maximalAtlas_iff]
  rintro _ ⟨x, rfl⟩
  have key : ∀ {e e' : OpenPartialHomeomorph S ℂ} {n n' : ℕ}, n ≠ 0 → n' ≠ 0 →
      Compat e e' n n' → e.symm ≫ₕ e' ∈ contDiffGroupoid 1 𝓘(ℂ) := by
    intro e e' n n' hn hn' h
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    refine ⟨?_, ?_⟩
    · rintro z ⟨hz, -⟩
      exact ((analyticAt_trans hn' h hz).contDiffAt).contDiffWithinAt
    · rintro z ⟨hz, -⟩
      have hz : z ∈ (e.symm ≫ₕ e').target := hz
      have hz' : z ∈ (e'.symm ≫ₕ e).source := by
        rwa [← OpenPartialHomeomorph.symm_source,
          OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.symm_symm] at hz
      exact ((analyticAt_trans hn h.symm hz').contDiffAt).contDiffWithinAt
  exact ⟨key hn (H.deg_ne x) (h x).symm, key (H.deg_ne x) hn (h x)⟩

/-- the form `d (z ^ n)` -/
noncomputable def form : @TauCeti.RiemannSurface.OneForm S _ H.charted :=
  letI := H.charted
  fun x => mvfderiv 𝓘(ℂ) (H.dev x) x

/-- the form is the differential of every developing map -/
lemma form_eq {x y : S} (hy : y ∈ (H.chart x).source) :
    letI := H.charted
    H.form y = mvfderiv 𝓘(ℂ) (H.dev x) y := by
  let _ := H.charted
  have _ := H.isManifold 1
  have he : H.chart y ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S :=
    IsManifold.subset_maximalAtlas (mem_range_self y)
  change mvfderiv 𝓘(ℂ) (H.dev y) y = _
  rw [mvfderiv_eq_deriv_smul (f := H.dev y) he (H.mem y),
    mvfderiv_eq_deriv_smul (f := H.dev x) he (H.mem y)]
  congr 1
  have h1 : H.dev y ∘ (H.chart y).symm =ᶠ[𝓝 (H.chart y y)]
      fun z => (H.dev x ∘ (H.chart y).symm) z + (H.dev y y - H.dev x y) := by
    have h2 : Tendsto (H.chart y).symm (𝓝 (H.chart y y)) (𝓝 y) := by
      have := (H.chart y).continuousAt_symm ((H.chart y).map_source (H.mem y))
      rwa [ContinuousAt, (H.chart y).left_inv (H.mem y)] at this
    filter_upwards [h2.eventually (H.compat y x y (H.mem y) hy)] with z hz
    simp only [dev, Function.comp_apply]; linear_combination hz
  rw [h1.deriv_eq, deriv_add_const]

/-- the coefficient of the form in the chart `z` is `n z ^ (n - 1)` -/
lemma coeff_form (x : S) {z : ℂ} (hz : z ∈ (H.chart x).target) :
    @coeff S _ H.charted H.form (H.chart x) z = H.deg x * z ^ (H.deg x - 1) := by
  let _ := H.charted
  have _ := H.isManifold 1
  have he : H.chart x ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S :=
    IsManifold.subset_maximalAtlas (mem_range_self x)
  have h1 : coeff H.form (H.chart x) z = coeff (mvfderiv 𝓘(ℂ) (H.dev x)) (H.chart x) z := by
    rw [coeff, coeff, H.form_eq ((H.chart x).map_target hz)]
  rw [h1, coeff_mvfderiv he hz]
  have h2 : H.dev x ∘ (H.chart x).symm =ᶠ[𝓝 z] fun z => z ^ H.deg x := by
    filter_upwards [(H.chart x).open_target.mem_nhds hz] with w hw
    simp only [dev, Function.comp_apply, (H.chart x).right_inv hw]
  rw [h2.deriv_eq]; simp

/-- the coefficient of the form in a flat chart is `1` -/
lemma coeff_form_flat {e : OpenPartialHomeomorph S ℂ}
    (h : ∀ x, Compat (H.chart x) e (H.deg x) 1) {z : ℂ} (hz : z ∈ e.target) :
    @coeff S _ H.charted H.form e z = 1 := by
  let _ := H.charted
  have _ := H.isManifold 1
  have he := H.mem_maximalAtlas one_ne_zero h
  set y := e.symm z with hy
  have hys : y ∈ e.source := e.map_target hz
  have h1 : coeff H.form e z = coeff (mvfderiv 𝓘(ℂ) (H.dev y)) e z := by
    rw [coeff, coeff, H.form_eq (H.mem _)]
  rw [h1, coeff_mvfderiv he hz]
  have h2 : H.dev y ∘ e.symm =ᶠ[𝓝 z] fun w => w + (H.dev y y - z) := by
    have h3 := (e.continuousAt_symm hz).eventually (h y y (H.mem y) hys)
    filter_upwards [e.open_target.mem_nhds hz, h3] with w hw h4
    rw [pow_one, pow_one, e.right_inv hw, e.right_inv hz] at h4
    simp only [dev, Function.comp_apply]; linear_combination h4
  rw [h2.deriv_eq]; simp

lemma coeff_form_eventually (x : S) : @coeff S _ H.charted H.form (H.chart x) =ᶠ[𝓝 0]
    fun z => H.deg x * z ^ (H.deg x - 1) := by
  have h0 : (0 : ℂ) ∈ (H.chart x).target := by
    rw [← H.centre x]; exact (H.chart x).map_source (H.mem x)
  filter_upwards [(H.chart x).open_target.mem_nhds h0] with z hz using H.coeff_form x hz

lemma holomorphicAt_form (x : S) : @HolomorphicAt S _ H.charted H.form x := by
  let _ := H.charted
  change AnalyticAt ℂ (coeff H.form (H.chart x)) (H.chart x x)
  rw [H.centre]
  exact (by fun_prop : AnalyticAt ℂ (fun z : ℂ => (H.deg x : ℂ) * z ^ (H.deg x - 1)) 0).congr
    (H.coeff_form_eventually x).symm

lemma order_form (x : S) : @order S _ H.charted H.form x = ((H.deg x - 1 : ℕ) : ℤ) := by
  let _ := H.charted
  change _root_.meromorphicOrderAt (coeff H.form (H.chart x)) (H.chart x x) = _
  rw [H.centre, _root_.meromorphicOrderAt_congr
    ((H.coeff_form_eventually x).filter_mono nhdsWithin_le_nhds)]
  refine (_root_.meromorphicOrderAt_eq_int_iff (by fun_prop)).2
    ⟨fun _ => H.deg x, analyticAt_const, Nat.cast_ne_zero.2 (H.deg_ne x), ?_⟩
  filter_upwards with z
  rw [sub_zero, zpow_natCast, smul_eq_mul, mul_comm]

lemma exists_form_ne [Nonempty S] : ∃ x, H.form x ≠ 0 := by
  let _ := H.charted
  obtain ⟨x⟩ := ‹Nonempty S›
  have h0 : (0 : ℂ) ∈ (H.chart x).target := by
    rw [← H.centre x]; exact (H.chart x).map_source (H.mem x)
  obtain ⟨z, hz, hz0⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)).and
    (mem_nhdsWithin_of_mem_nhds ((H.chart x).open_target.mem_nhds h0))).exists
  refine ⟨(H.chart x).symm z, fun h => ?_⟩
  have h1 := H.coeff_form x hz0
  have h2 : coeff H.form (H.chart x) z = 0 := by rw [coeff, h]; rfl
  rw [h2] at h1
  exact mul_ne_zero (Nat.cast_ne_zero.2 (H.deg_ne x)) (pow_ne_zero _ hz) h1.symm

/-- **a compact surface with a cone atlas is a translation surface**: for marked points `p₀` that
contain the cone points of angle `> 2 π`, with a zero of order `n - 1` at a point of angle
`2 π n` -/
noncomputable def translationStructure [T2Space S] [CompactSpace S] [ConnectedSpace S] {m : ℕ}
    {p₀ : Fin m → S} {κ : Fin m → ℕ} (hinj : Function.Injective p₀)
    (hκ : ∀ i, H.deg (p₀ i) = κ i + 1) (hreg : ∀ x, x ∉ range p₀ → H.deg x = 1) :
    letI := H.charted
    haveI := H.isManifold_real ((⊤ : ℕ∞) : WithTop ℕ∞)
    TranslationStructure S p₀ κ :=
  letI := H.charted
  haveI := H.isManifold_real ((⊤ : ℕ∞) : WithTop ℕ∞)
  { complexCharts := H.charted
    isRiemannSurface := H.isManifold 1
    contMDiff_id_toComplex := contMDiff_id
    contMDiff_id_fromComplex := contMDiff_id
    ω := H.form
    holomorphic := H.holomorphicAt_form
    ne_zero := H.exists_form_ne
    divisor_eq := by
      have _ := H.isManifold 1
      ext x
      rw [coeff_divisor (fun y => (H.holomorphicAt_form y).meromorphicAt), H.order_form]
      change ((H.deg x - 1 : ℕ) : ℤ) =
        (∑ i : Fin m, (κ i : ℤ) • WeilDivisor.ofPoint (p₀ i) : WeilDivisor S) x
      rw [sum_apply]
      by_cases hx : x ∈ range p₀
      · obtain ⟨i, rfl⟩ := hx
        rw [Finset.sum_eq_single i, hκ i]
        · change _ = (κ i : ℤ) * WeilDivisor.coeff (WeilDivisor.ofPoint (p₀ i)) (p₀ i)
          simp
        · intro j _ hj
          change (κ j : ℤ) * WeilDivisor.coeff (WeilDivisor.ofPoint (p₀ j)) (p₀ i) = 0
          rw [WeilDivisor.coeff_ofPoint_of_ne (hinj.ne hj.symm), mul_zero]
        · simp
      · rw [hreg x hx]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        change (κ j : ℤ) * WeilDivisor.coeff (WeilDivisor.ofPoint (p₀ j)) x = 0
        rw [WeilDivisor.coeff_ofPoint_of_ne (fun h => hx ⟨j, h.symm⟩), mul_zero] }

end ConeAtlas

end Sat18
end RationalBilliards
