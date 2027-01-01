/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.OrbitClosure.ImageOfConesInCharts
import RationalBilliards.OrbitClosure.ConnectedOneDimension

/-!
# The measure of `M` is Lebesgue measure in the linear charts

Paper v14, tex 225–227: the orbit closure carries an "affine probability measure `μ`"; tex 749–752:
"`μ` is the affine probability measure on its unit-area locus"; tex 768–777: "`M` is locally the set
of pairs of rows in `V`".  In [EMM15, p. 2] a measure on the area-one locus is affine if the measure
of the cone `{r y | 0 < r ≤ 1, y ∈ E}` over a set is Lebesgue measure in the linear charts, up to a
constant.

* **`measure_chart`**: near every point of `M` there is a linear orbifold chart `ψ : O → M`
  (`O` open in the area-one locus of `V × V`, the fibres of `ψ` the orbits of a finite linear group
  `Δ`) and a constant `0 < c < ∞` such that every Borel set `S ⊆ ψ(O)` has the measure `c` times the
  Lebesgue measure of the cone over `{y ∈ O | ψ y ∈ S}`;
* **`orbifold_with_measure`**: the same for the paper's `M`, with one row space `V = ℝ^d` and one
  form `Ω` for all charts, `d` the dimension of every branch.

No `sorry`, no axiom of its own.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal MatrixGroups Matrix Dynamics

namespace RationalBilliards
namespace Sat22M

open Sec13 Moduli Sat19 Sat19Com Sat20U Sat21 Thm18 CoverProper

set_option linter.unusedSectionVars false

/-- a Borel set in the image of a map that is continuous on a Borel set -/
lemma measurableSet_inter_preimage {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] {f : α → β} {U : Set α}
    (hU : MeasurableSet U) (hf : ContinuousOn f U) {S : Set β} (hS : MeasurableSet S) :
    MeasurableSet (U ∩ f ⁻¹' S) := by
  have h1 : Measurable (U.domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.1 hf).measurable
  have h2 := hU.subtype_image (h1 hS)
  convert h2 using 1
  ext x
  exact ⟨fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩, by rintro ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩⟩

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {z₀ : UStr 𝔐}
  {G : DevCover (g := g) (κ := κ) μ} (H : 𝔐.CoverGeom) (hG : Setup 𝔐 G z₀)
  {ν : Measure (OrbitSrc 𝔐 z₀)}

/-- **a linear chart of `M` at the image of `p`, in a given neighbourhood of `p`** (tex 768–777) -/
theorem chart_in (p : G.Mt) {W : Set G.Mt} (hW : W ∈ 𝓝 p) :
    ∃ (O : Set (PeriodSpace G.V.dV)) (U : Set G.Mt) (ψ : PeriodSpace G.V.dV → OrbitSrc 𝔐 z₀),
      IsOpen U ∧ U ⊆ W ∧ O ⊆ G.dev '' U ∧ (∀ q ∈ U, ψ (G.dev q) = toM H hG q) ∧
      (∀ y ∈ O, O ∈ 𝓝[{y | G.V.Ωf y.1 y.2 = 1}] y) ∧ G.dev p ∈ O ∧ p ∈ U ∧
      (∀ B ∈ locGroup 𝔐 G p, ∀ y ∈ O, pm B y ∈ O) ∧
      (∀ y ∈ O, Filter.map ψ (𝓝[O] y) = 𝓝 (ψ y)) ∧
      ∀ y ∈ O, ∀ y' ∈ O, ψ y = ψ y' ↔ ∃ B ∈ locGroup 𝔐 G p, y' = pm B y := by
  classical
  have hM : Nonempty G.Mt := ⟨p⟩
  have h1 := germ_eq_iff_locGroup H p
  rw [nhds_prod_eq] at h1
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 h1
  obtain ⟨U₁, hU₁, hinj⟩ := isLocallyInjective_iff_nhds.1 G.isLocallyInjective_dev p
  obtain ⟨U, hUs, hUo, hpU⟩ := mem_nhds_iff.1
    (Filter.inter_mem (hP.and hQ) (Filter.inter_mem hU₁ hW))
  have hinjU : InjOn G.dev U := hinj.mono fun q hq => (hUs hq).2.1
  let Lo : Set (PeriodSpace G.V.dV) := {y | G.V.Ωf y.1 y.2 = 1}
  have hop : ∀ W : Set G.Mt, IsOpen W → ∀ q ∈ W, G.dev '' W ∈ 𝓝[Lo] (G.dev q) :=
    fun W hW q hq => by rw [← map_dev]; exact image_mem_map (hW.mem_nhds hq)
  have hBL : ∀ B ∈ locGroup 𝔐 G p, ∀ y, pm B y ∈ Lo ↔ y ∈ Lo := fun B hB y => by
    show G.V.Ωf (B y.1) (B y.2) = 1 ↔ _
    rw [hB.2.1]; exact Iff.rfl
  have hBt : ∀ B ∈ locGroup 𝔐 G p, ∀ y ∈ Lo, Tendsto (pm B) (𝓝[Lo] y) (𝓝[Lo] (pm B y)) :=
    fun B hB y hy => tendsto_nhdsWithin_iff.2
      ⟨((Sat22M.continuous_pm B).tendsto y).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun w hw => (hBL B hB w).2 hw⟩
  let O : Set (PeriodSpace G.V.dV) := {y | ∀ B ∈ locGroup 𝔐 G p, pm B y ∈ G.dev '' U}
  have hOU : O ⊆ G.dev '' U := fun y hy => hy 1 (one_mem _)
  have hOL : O ⊆ Lo := fun y hy => by
    obtain ⟨q, -, rfl⟩ := hOU hy; exact G.dev_area q
  have hfin := finite_locGroup H p
  have hOn : ∀ y ∈ O, O ∈ 𝓝[Lo] y := fun y hy => by
    refine (eventually_all_finite hfin).2 fun B hB => ?_
    obtain ⟨q, hq, hqy⟩ := hy B hB
    have h2 := hop U hUo q hq
    rw [hqy] at h2
    exact (hBt B hB y (hOL hy)).eventually h2
  let s : PeriodSpace G.V.dV → G.Mt := Function.invFunOn G.dev U
  have hs : ∀ q ∈ U, s (G.dev q) = q := fun q hq => hinjU.leftInvOn_invFunOn hq
  have hsm : ∀ y ∈ O, s y ∈ U ∧ G.dev (s y) = y := fun y hy => by
    obtain ⟨q, hq, rfl⟩ := hOU hy; rw [hs q hq]; exact ⟨hq, rfl⟩
  have hpO : G.dev p ∈ O := fun B hB => ⟨p, hpU, hB.1.symm⟩
  refine ⟨O, U, fun y => toM H hG (s y), hUo, fun q hq => (hUs hq).2.2, hOU,
    fun q hq => congrArg (toM H hG) (hs q hq), hOn, hpO, hpU, fun B hB y hy C hC => ?_,
    fun y hy => ?_, fun y hy y' hy' => ?_⟩
  · exact hy (C * B) (mul_mem hC hB)
  · obtain ⟨h2, h3⟩ := hsm y hy
    have h4 : 𝓝[O] y = 𝓝[Lo] y :=
      le_antisymm (nhdsWithin_mono y hOL) (nhdsWithin_le_iff.2 (hOn y hy))
    have h5 : Filter.map s (𝓝[O] y) = 𝓝 (s y) := by
      rw [h4]
      conv_lhs => rw [← h3]
      rw [← map_dev, Filter.map_map]
      refine (Filter.map_congr ?_).trans Filter.map_id
      filter_upwards [hUo.mem_nhds h2] with q hq using hs q hq
    have h6 : (fun y => toM H hG (s y)) = toM H hG ∘ s := rfl
    rw [h6, ← Filter.map_map, h5, (isOpenQuotientMap_toM H hG).map_nhds_eq]
    rfl
  · obtain ⟨h2, h3⟩ := hsm y hy
    obtain ⟨h2', h3'⟩ := hsm y' hy'
    have h4 := hPQ (hUs h2).1.1 (hUs h2').1.2
    simp only [h3, h3'] at h4
    exact (toM_eq_iff H hG).trans h4

include H hG in
/-- the measure of a Borel set of `M` is the affine measure of the surfaces over it -/
lemma meas_eq (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (hν : ν.map OrbitSrc.imm = μ.map (uproj 𝔐)) {S : Set (OrbitSrc 𝔐 z₀)} (hSm : MeasurableSet S) :
    ν S = μ (uproj 𝔐 ⁻¹' (OrbitSrc.imm '' S)) := by
  have := t2Space H hG
  have := locallyCompact H hG
  have := secondCountable H hG
  have := t2Space_uStr H
  have : PolishSpace (OrbitSrc 𝔐 z₀) := Labels.polishSpace_of_locallyCompact _
  have hc := continuous_imm H hG
  obtain ⟨hN, hN'⟩ := multiple_null H hG hμ hν
  set S' := S \ multiple 𝔐 z₀ with hS'
  have hSm' : MeasurableSet S' := hSm.diff (measurableSet_multiple H hG)
  have hinj : InjOn OrbitSrc.imm S' := by
    rintro n hn n' hn' h
    by_contra h1
    exact hn'.2 ⟨n, h, h1⟩
  have htm : MeasurableSet (OrbitSrc.imm '' S') :=
    hSm'.image_of_continuousOn_injOn hc.continuousOn hinj
  have h1 : ν S = ν S' := (measure_sdiff_null hN).symm
  have h2 : (OrbitSrc.imm ⁻¹' (OrbitSrc.imm '' S') : Set (OrbitSrc 𝔐 z₀)) = S' := by
    refine subset_antisymm ?_ (subset_preimage_image _ _)
    rintro n ⟨n', hn', h⟩
    by_cases h4 : n = n'
    · exact h4 ▸ hn'
    · exact absurd ⟨n, h.symm, h4⟩ hn'.2
  have h3 : ν S' = μ (uproj 𝔐 ⁻¹' (OrbitSrc.imm '' S')) := by
    rw [← Measure.map_apply (continuous_uproj 𝔐).measurable htm, ← hν,
      Measure.map_apply hc.measurable htm, h2]
  have h4 : μ (uproj 𝔐 ⁻¹' (OrbitSrc.imm '' multiple 𝔐 z₀)) = 0 :=
    Measure.preimage_null_of_map_null (continuous_uproj 𝔐).measurable.aemeasurable hN'
  rw [h1, h3]
  refine le_antisymm (measure_mono (preimage_mono (image_mono sdiff_subset))) ?_
  refine (measure_mono (t := uproj 𝔐 ⁻¹' (OrbitSrc.imm '' S') ∪
    uproj 𝔐 ⁻¹' (OrbitSrc.imm '' multiple 𝔐 z₀)) ?_).trans
    ((measure_union_le _ _).trans (by rw [h4, add_zero]))
  rintro x ⟨n, hn, hx⟩
  by_cases h : n ∈ multiple 𝔐 z₀
  · exact Or.inr ⟨n, h, hx⟩
  · exact Or.inl ⟨n, ⟨hn, h⟩, hx⟩

include H hG in
/-- **the measure of `M` in a linear chart** (tex 225–227, 749–756, 768–777).  The last clause says
that the chart is an inverse of the developed rows of the marked cover `M̃`: it is used for the
transition maps (`OrbitClosure/OrbifoldAtlas.lean`) -/
theorem measure_chart (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (hν : ν.map OrbitSrc.imm = μ.map (uproj 𝔐)) (n : OrbitSrc 𝔐 z₀) :
    ∃ (z : PeriodSpace G.V.dV) (Δ : Subgroup ((Fin G.V.dV → ℝ) ≃ₗ[ℝ] (Fin G.V.dV → ℝ)))
      (O : Set (PeriodSpace G.V.dV)) (ψ : PeriodSpace G.V.dV → OrbitSrc 𝔐 z₀) (c : ℝ≥0∞),
      G.V.Ωf z.1 z.2 = 1 ∧ Finite Δ ∧
      (∀ B ∈ Δ, pm B z = z ∧ ∀ u v, G.V.Ωf (B u) (B v) = G.V.Ωf u v) ∧
      O ⊆ {y | G.V.Ωf y.1 y.2 = 1} ∧ (∀ y ∈ O, O ∈ 𝓝[{y | G.V.Ωf y.1 y.2 = 1}] y) ∧ z ∈ O ∧
      (∀ B ∈ Δ, ∀ y ∈ O, pm B y ∈ O) ∧ ψ z = n ∧
      (∀ y ∈ O, Filter.map ψ (𝓝[O] y) = 𝓝 (ψ y)) ∧
      (∀ y ∈ O, ∀ y' ∈ O, ψ y = ψ y' ↔ ∃ B ∈ Δ, y' = pm B y) ∧
      (∀ y ∈ O, ∃ x : unitAreaLocus A, uproj 𝔐 x = (ψ y).imm ∧
        ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, (x : X) ∈ e.source →
        ∃ ι : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ), Function.Injective ι ∧
          ∀ N ∈ 𝓝 x, ∀ᶠ w in 𝓝[O] y, ∃ x' ∈ N, (x' : X) ∈ e.source ∧
            uproj 𝔐 x' = (ψ w).imm ∧ e (x' : X) = (ι w.1, ι w.2)) ∧
      c ≠ 0 ∧ c ≠ ⊤ ∧ (∀ S ⊆ ψ '' O, MeasurableSet S →
        ν S = c * volume {w | ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ y ∈ O, ψ y ∈ S ∧ w = r • y}) ∧
      ∀ y ∈ O, ∃ q : G.Mt, G.dev q = y ∧ ∀ᶠ r in 𝓝 q, ψ (G.dev r) = toM H hG r := by
  classical
  have := t2Space_uStr H
  obtain ⟨p, rfl⟩ := surjective_toM H hG n
  -- the surfaces over the point, with separated neighbourhoods
  have hYf := finite_uproj H (F 𝔐 G p)
  set Y := uproj 𝔐 ⁻¹' {F 𝔐 G p} with hY
  choose b hb N₀ hN₀ hloc using fun y => local_measure (𝔐 := 𝔐) hμ H p y
  obtain ⟨D, hD, hDd⟩ := hYf.t2_separation
  let N : unitAreaLocus A → Set (unitAreaLocus A) := fun y => D y ∩ interior (N₀ y)
  have hNo : ∀ y, IsOpen (N y) := fun y => (hD y).2.inter isOpen_interior
  have hyN : ∀ y, y ∈ N y := fun y => ⟨(hD y).1, mem_interior_iff_mem_nhds.2 (hN₀ y)⟩
  choose O₀ hO₀ hE using fun y => hloc y (N y) ((hNo y).mem_nhds (hyN y)) (hNo y)
    fun x hx => interior_subset hx.2
  -- near `p` all surfaces over a point lie in these neighbourhoods
  have hcov : ∀ᶠ q in 𝓝 p, ∀ x, uproj 𝔐 x = F 𝔐 G q → x ∈ ⋃ y ∈ Y, N y := by
    have ho : IsOpen (⋃ y ∈ Y, N y) := isOpen_biUnion fun y _ => hNo y
    have h1 := ((isProperMap_uproj H).isClosedMap _ ho.isClosed_compl).isOpen_compl
    have h2 : F 𝔐 G p ∈ (uproj 𝔐 '' (⋃ y ∈ Y, N y)ᶜ)ᶜ := by
      rintro ⟨x, hx, hxp⟩
      exact hx (mem_iUnion₂.2 ⟨x, hxp, hyN x⟩)
    filter_upwards [(continuous_F 𝔐 G).continuousAt.preimage_mem_nhds (h1.mem_nhds h2)]
      with q hq x hx
    by_contra h
    exact hq ⟨x, h, hx⟩
  obtain ⟨O, U, ψ, hUo, hUW, hOU, hψ, hOn, hpO, hpU, hOi, hmap, hfib⟩ := chart_in H hG p
    (hcov.and ((eventually_all_finite hYf).2 fun y _ => hO₀ y))
  have hOL : O ⊆ {y | G.V.Ωf y.1 y.2 = 1} := fun y hy => by
    obtain ⟨q, -, rfl⟩ := hOU hy; exact G.dev_area q
  have hOm : MeasurableSet O := by
    have hLc : IsClosed {y : PeriodSpace G.V.dV | G.V.Ωf y.1 y.2 = 1} :=
      isClosed_singleton.preimage (continuous_form G.V.Ωf)
    have h1 : IsOpen (Subtype.val ⁻¹' O : Set {y : PeriodSpace G.V.dV | G.V.Ωf y.1 y.2 = 1}) :=
      isOpen_iff_mem_nhds.2 fun y hy => by
        have h2 := hOn y hy
        rw [← map_nhds_subtypeVal] at h2
        exact h2
    have h2 := hLc.measurableSet.subtype_image h1.measurableSet
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hOL] at h2
  have hψc : ContinuousOn ψ O := fun y hy => (hmap y hy).le
  have hYfin : Fintype Y := hYf.fintype
  set c : ℝ≥0∞ := ∑ y ∈ hYf.toFinset, b y with hc
  have hctop : c ≠ ⊤ := ENNReal.sum_ne_top.2 fun y _ => hb y
  have key : ∀ S ⊆ ψ '' O, MeasurableSet S → ν S = c * volume (coneOn 0 (O ∩ ψ ⁻¹' S)) := by
    intro S hSO hSm
    set E := O ∩ ψ ⁻¹' S with hEd
    have hEm : MeasurableSet E := measurableSet_inter_preimage hOm hψc hSm
    have hEU : E ⊆ G.dev '' U := fun v hv => hOU hv.1
    have hEi : ∀ B ∈ locGroup 𝔐 G p, ∀ v ∈ E, pm B v ∈ E := fun B hB v hv => by
      have h1 := hOi B hB v hv.1
      refine ⟨h1, ?_⟩
      show ψ (pm B v) ∈ S
      rw [← (hfib v hv.1 _ h1).2 ⟨B, hB, rfl⟩]; exact hv.2
    have hset : uproj 𝔐 ⁻¹' (OrbitSrc.imm '' S) = ⋃ y ∈ hYf.toFinset,
        {x | x ∈ N y ∧ ∃ q ∈ U, G.dev q ∈ E ∧ uproj 𝔐 x = F 𝔐 G q} := by
      ext x
      constructor
      · rintro ⟨n, hn, hnx⟩
        obtain ⟨v, hv, rfl⟩ := hSO hn
        obtain ⟨q, hq, rfl⟩ := hOU hv
        have h1 : uproj 𝔐 x = F 𝔐 G q := by rw [← hnx, hψ q hq]; rfl
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 ((hUW hq).1 x h1)
        exact mem_iUnion₂.2 ⟨y, hYf.mem_toFinset.2 hy, hxy, q, hq, ⟨hv, hn⟩, h1⟩
      · intro h
        obtain ⟨y, -, -, q, hq, hqE, h1⟩ := mem_iUnion₂.1 h
        exact ⟨ψ (G.dev q), hqE.2, by rw [hψ q hq, h1]; rfl⟩
    have hy : ∀ y ∈ hYf.toFinset, _ := fun y hy =>
      hE y U (fun q hq => (hUW hq).2 y (hYf.mem_toFinset.1 hy)) E hEU hEm hEi
    rw [meas_eq H hG hμ hν hSm, hset, measure_biUnion_finset ?_ fun y h => (hy y h).1, hc,
      Finset.sum_mul]
    · exact Finset.sum_congr rfl fun y h => (hy y h).2
    · intro y h y' h' hne
      exact (hDd (hYf.mem_toFinset.1 h) (hYf.mem_toFinset.1 h') hne).mono
        (fun x hx => hx.1.1) fun x hx => hx.1.1
  refine ⟨G.dev p, locGroup 𝔐 G p, O, ψ, c, G.dev_area p, (finite_locGroup H p).to_subtype,
    fun B hB => ⟨hB.1, hB.2.1⟩, hOL, hOn, hpO, hOi, hψ p hpU, hmap, hfib, ?_, ?_, hctop,
    fun S hSO hSm => ?_, fun y hy => ?_⟩
  · -- the chart is linear in period charts
    intro y hy
    obtain ⟨q, hq, rfl⟩ := hOU hy
    refine ⟨G.pr q, by rw [hψ q hq]; rfl, fun e he hxe => ?_⟩
    obtain ⟨ι, hιi, hι⟩ := G.chart q e he hxe
    refine ⟨ι, hιi, fun N hN => ?_⟩
    have h2 : ∀ᶠ w in 𝓝[{y | G.V.Ωf y.1 y.2 = 1}] (G.dev q), ∃ r ∈ U, G.dev r = w ∧
        G.pr r ∈ N ∧ (G.pr r : X) ∈ e.source ∧
        e (G.pr r : X) = (ι (G.dev r).1, ι (G.dev r).2) := by
      have hc := G.pr_cont.tendsto q
      have hs : ∀ᶠ r in 𝓝 q, (G.pr r : X) ∈ e.source :=
        ((continuous_subtypeVal.tendsto _).comp hc).eventually (e.open_source.mem_nhds hxe)
      rw [← map_dev, eventually_map]
      filter_upwards [hι, hUo.mem_nhds hq, hc.eventually hN, hs] with r h3 h4 h5 h6
        using ⟨r, h4, rfl, h5, h6, h3⟩
    filter_upwards [nhdsWithin_mono _ hOL h2] with w ⟨r, hr, hrw, h5, h6, h3⟩
    subst hrw
    exact ⟨G.pr r, h5, h6, by rw [hψ r hr]; rfl, h3⟩
  · -- the measure has full support
    intro h0
    have h1 : ψ '' O ∈ 𝓝 (toM H hG p) := by
      have h2 := hmap _ hpO
      rw [hψ p hpU] at h2
      rw [← h2]
      exact image_mem_map self_mem_nhdsWithin
    have h2 := key _ interior_subset isOpen_interior.measurableSet
    rw [h0, zero_mul] at h2
    have h3 : toM H hG p ∈ ν.support := by rw [support_meas H hG hν]; trivial
    exact ((Measure.mem_support_iff_forall _).1 h3 _ (interior_mem_nhds.2 h1)).ne' h2
  · rw [key S hSO hSm]
    congr 2
    ext w
    constructor
    · rintro ⟨r, hr, hr1, y, hy, rfl⟩; exact ⟨r, hr, hr1, y, hy.1, hy.2, rfl⟩
    · rintro ⟨r, hr, hr1, y, hy, hyS, rfl⟩; exact ⟨r, hr, hr1, y, ⟨hy, hyS⟩, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := hOU hy
    exact ⟨q, rfl, eventually_of_mem (hUo.mem_nhds hq) hψ⟩

/-- **`M` is an orbifold with linear charts in which its measure is Lebesgue measure.**
Paper v14, tex 225–227 ("affine probability measure"), 749–756, 768–777; the meaning of "affine" is
that of [EMM15, p. 2].  There are one row space `V = ℝ^d` and one bilinear form `Ω` on it such that
every branch of the orbit closure is in every period chart a linear subspace of dimension `d`, and
every point `n` of `M` has a chart: a point `z` of the area-one locus `{Ω(x, y) = 1}` of `V × V`, a
finite group `Δ` of linear bijections of `V` that preserve `Ω` and fix `z`, a `Δ`-invariant open set
`O` of the locus with `z ∈ O`, and a map `ψ` with `ψ z = n`, continuous and open on `O`, whose
fibres in `O` are the orbits of `Δ`.  The chart is linear: for each `y ∈ O` there is a surface `x`
over `ψ y` such that for every period chart `e` at `x` there is an injective linear map `ι` of `V`
with: in every neighbourhood of `x`, for `w ∈ O` near `y`, there is a surface `x'` over `ψ w` in the
domain of `e` whose periods `e x'` are the image of `w` under `ι`.  The measure `ν` of `M` has in
this chart, for every Borel set `S ⊆ ψ(O)`, the value `c` times the Lebesgue measure on `V × V` of
the cone `{r y | 0 < r ≤ 1, y ∈ O, ψ y ∈ S}`, with a constant `0 < c < ∞`.

The constant `c` belongs to the chart.  The transition maps between these charts, and the relation
of their constants, are in `Sat22M.orbifold_atlas` (`OrbitClosure/OrbifoldAtlas.lean`). -/
theorem orbifold_with_measure {g m : ℕ} {κ : Fin m → ℕ} (P : StratumPt g κ)
    {μ : Measure (unitAreaLocus P.A)} (hμ : IsOrbitMeasure g κ P.x μ) {ν : Measure (MSp P)}
    (hν : ν.map OrbitSrc.imm = μ.map (uproj P.𝔐)) :
    ∃ (d : ℕ) (Om : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ),
      (∀ z 𝓕, IsBranch P.𝔐 (closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x))) z 𝓕 →
        ∀ (x : unitAreaLocus P.A), uproj P.𝔐 x = z →
        ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) P.X, (x : P.X) ∈ e.source →
          ∃ V : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ), Module.finrank ℝ V = d ∧
            e (x : P.X) ∈ complexifiedSubspace V ∧ 𝓕 = sheetF P.𝔐 e V x) ∧
      ∀ n : MSp P, ∃ (z : PeriodSpace d) (Δ : Subgroup ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)))
        (O : Set (PeriodSpace d)) (ψ : PeriodSpace d → MSp P) (c : ℝ≥0∞),
        Om z.1 z.2 = 1 ∧ Finite Δ ∧
        (∀ B ∈ Δ, pm B z = z ∧ ∀ u v, Om (B u) (B v) = Om u v) ∧
        O ⊆ {y | Om y.1 y.2 = 1} ∧ (∀ y ∈ O, O ∈ 𝓝[{y | Om y.1 y.2 = 1}] y) ∧ z ∈ O ∧
        (∀ B ∈ Δ, ∀ y ∈ O, pm B y ∈ O) ∧ ψ z = n ∧
        (∀ y ∈ O, Filter.map ψ (𝓝[O] y) = 𝓝 (ψ y)) ∧
        (∀ y ∈ O, ∀ y' ∈ O, ψ y = ψ y' ↔ ∃ B ∈ Δ, y' = pm B y) ∧
        (∀ y ∈ O, ∃ x : unitAreaLocus P.A, uproj P.𝔐 x = (ψ y).imm ∧
          ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) P.X, (x : P.X) ∈ e.source →
          ∃ ι : (Fin d → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ), Function.Injective ι ∧
            ∀ N ∈ 𝓝 x, ∀ᶠ w in 𝓝[O] y, ∃ x' ∈ N, (x' : P.X) ∈ e.source ∧
              uproj P.𝔐 x' = (ψ w).imm ∧ e (x' : P.X) = (ι w.1, ι w.2)) ∧
        c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ S ⊆ ψ '' O, MeasurableSet S →
          ν S = c * volume {w | ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ y ∈ O, ψ y ∈ S ∧ w = r • y} := by
  obtain ⟨G, hG⟩ := exists_dev P hμ
  refine ⟨G.V.dV, G.V.Ωf, fun z 𝓕 hb x hx e he hxe => dim_of_branch P hG hb x hx e he hxe,
    fun n => ?_⟩
  obtain ⟨z, Δ, O, ψ, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -⟩ :=
    measure_chart P.cover.toCoverGeom hG hμ.affine hν n
  exact ⟨z, Δ, O, ψ, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

end Sat22M
end RationalBilliards
