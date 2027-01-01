/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.IntegralPeriodMaps
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Construction of a stratum, 26: the Lebesgue measure of an integral period manifold

Paper v14, tex 757–764, 772–790.  The changes of the period charts are in `GL_d(ℤ)`, so the
Lebesgue measures of the charts agree on overlaps and define one measure on the space.

* `ext_local`, `exists_glue`: measures on a space with a countable base are determined locally, and
  compatible measures on open sets are glued;
* `IsLeb`, `exists_leb`: **the measure that is Lebesgue measure in every period chart**;
* `IsLeb.per`: it is Lebesgue measure in every integral period map (`Sat19Com.IsPer`);
* **`IsLeb.smul_sl`**: it is invariant under `SL(2, ℝ)`;
* **`IsLeb.smul_pos`**: it is homogeneous of degree `2 d` under the positive numbers;
* `IsLeb.pos`: open sets that are not empty have positive measure.

No `sorry`, no axiom.
-/

open Set Filter Topology MeasureTheory
open scoped MatrixGroups ENNReal Pointwise

namespace RationalBilliards
namespace Sat20

open Dynamics Sat19Com

/-! ### Linear maps that preserve the volume -/

section Lin

variable {d : ℕ}

instance : (volume : Measure (PeriodSpace d)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

lemma abs_det_gl (T : GZ d) : |LinearMap.det (gl d T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))| = 1 := by
  have h1 : (gl d T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
      Matrix.toLin' (T.map (Int.castRingHom ℝ)).val := by
    ext v; rfl
  have h2 : (T.map (Int.castRingHom ℝ)).val.det = ((T.val.det : ℤ) : ℝ) := by
    have := (RingHom.map_det (Int.castRingHom ℝ) T.val).symm
    exact this
  rw [h1, LinearMap.det_toLin', h2]
  have h3 : IsUnit T.val.det := (Matrix.isUnit_iff_isUnit_det _).1 T.isUnit
  rcases Int.isUnit_iff.1 h3 with h | h <;> rw [h] <;> simp

/-- integral matrices preserve the volume of the pairs of rows -/
lemma measurePreserving_pm (T : GZ d) :
    MeasurePreserving (pm (gl d T)) (volume : Measure (PeriodSpace d)) volume := by
  have h1 : MeasurePreserving (gl d T) (volume : Measure (Fin d → ℝ)) volume := by
    refine ⟨(gl d T).toContinuousLinearEquiv.continuous.measurable, ?_⟩
    have h2 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin d → ℝ))
      (f := (gl d T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) (fun h => by
        have := abs_det_gl T; rw [h] at this; simp at this)
    rw [abs_inv, abs_det_gl, inv_one, ENNReal.ofReal_one, one_smul] at h2
    exact h2
  exact h1.prod h1

lemma det_sl (B : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearMap.det (prodMatTwoRealAct (Fin d → ℝ) B) = B.det ^ d := by
  have h0 : complexifiedSubspace (⊤ : Submodule ℝ (Fin d → ℝ)) = ⊤ := by
    ext z; simp
  let e : complexifiedSubspace (⊤ : Submodule ℝ (Fin d → ℝ)) ≃ₗ[ℝ] PeriodSpace d :=
    LinearEquiv.ofTop _ h0
  have h1 := det_prodMatTwoRealActSubspace (⊤ : Submodule ℝ (Fin d → ℝ)) B
  rw [finrank_top, Module.finrank_fin_fun] at h1
  rw [← h1, ← LinearMap.det_conj _ e]
  congr 1

/-- `SL(2, ℝ)` preserves the volume of the pairs of rows -/
lemma measurePreserving_sl (h : SL(2, ℝ)) :
    MeasurePreserving (sl h) (volume : Measure (PeriodSpace d)) volume := by
  refine ⟨(prodMatTwoRealAct (Fin d → ℝ) h.val).continuous_of_finiteDimensional.measurable, ?_⟩
  have h1 : LinearMap.det (prodMatTwoRealAct (Fin d → ℝ) h.val) = 1 := by
    rw [det_sl, h.2, one_pow]
  have h2 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (PeriodSpace d))
    (f := prodMatTwoRealAct (Fin d → ℝ) h.val) (by rw [h1]; exact one_ne_zero)
  rw [h1, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at h2
  exact h2

lemma volume_pm_image (T : GZ d) (E : Set (PeriodSpace d)) :
    volume (pm (gl d T) '' E) = volume E := by
  have h1 := (measurePreserving_pm T).measure_preimage_emb
    (pmH (gl d T)).measurableEmbedding (pm (gl d T) '' E)
  rw [preimage_image_eq _ (pm_injective _)] at h1
  exact h1.symm

lemma volume_sl_image (h : SL(2, ℝ)) (E : Set (PeriodSpace d)) :
    volume (sl h '' E) = volume E := by
  have h0 : sl h '' E = sl h⁻¹ ⁻¹' E := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; rw [mem_preimage, sl_inv_smul]; exact hw
    · intro hz; exact ⟨_, hz, sl_smul_inv h z⟩
  let H : PeriodSpace d ≃ₜ PeriodSpace d :=
    { toFun := sl h⁻¹
      invFun := sl h
      left_inv := fun z => sl_smul_inv h z
      right_inv := fun z => sl_inv_smul h z
      continuous_toFun := (prodMatTwoRealAct (Fin d → ℝ) _).continuous_of_finiteDimensional
      continuous_invFun := (prodMatTwoRealAct (Fin d → ℝ) _).continuous_of_finiteDimensional }
  rw [h0]
  exact (measurePreserving_sl h⁻¹).measure_preimage_emb H.measurableEmbedding E

lemma volume_smul (c : ℝ) (hc : 0 < c) (E : Set (PeriodSpace d)) :
    volume (c • E) = ENNReal.ofReal (c ^ (2 * d)) * volume E := by
  rw [Measure.addHaar_smul, abs_of_pos (pow_pos hc _)]
  congr 3
  rw [Module.finrank_prod, Module.finrank_fin_fun, two_mul]

end Lin

/-! ### Gluing measures -/

section Glue

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X]

/-- measures that agree near every point of an open set agree on it -/
lemma ext_local {μ ν : Measure X} {O : Set X}
    (h : ∀ x ∈ O, ∃ U, IsOpen U ∧ x ∈ U ∧ μ.restrict U = ν.restrict U) :
    μ.restrict O = ν.restrict O := by
  choose! U hU hx hμ using h
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : O => U x)
    fun x => hU x x.2
  have h1 : μ.restrict (⋃ x ∈ T, U (x : X)) = ν.restrict (⋃ x ∈ T, U (x : X)) :=
    (Measure.restrict_biUnion_congr hT).2 fun x _ => hμ x x.2
  have h2 : O ⊆ ⋃ x ∈ T, U (x : X) := by
    rw [hTU]; exact fun x hxO => mem_iUnion.2 ⟨⟨x, hxO⟩, hx x hxO⟩
  have h3 := congrArg (fun m : Measure X => m.restrict O) h1
  simpa only [Measure.restrict_restrict_of_subset h2] using h3

/-- **compatible measures on the sets of a countable open cover are glued** -/
lemma exists_glue {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n)) (hc : ⋃ n, U n = univ)
    (l : ℕ → Measure X) (h : ∀ n k, (l n).restrict (U n ∩ U k) = (l k).restrict (U n ∩ U k)) :
    ∃ μ : Measure X, ∀ n, μ.restrict (U n) = (l n).restrict (U n) := by
  have hD : ∀ n, MeasurableSet (disjointed U n) :=
    fun n => MeasurableSet.disjointed (fun k => (hU k).measurableSet) n
  refine ⟨Measure.sum fun n => (l n).restrict (disjointed U n), fun k => ?_⟩
  rw [Measure.restrict_sum _ (hU k).measurableSet]
  have h1 : ∀ n, ((l n).restrict (disjointed U n)).restrict (U k) =
      ((l k).restrict (U k)).restrict (disjointed U n) := fun n => by
    rw [Measure.restrict_restrict (hU k).measurableSet, Measure.restrict_restrict (hD n)]
    have h2 : U k ∩ disjointed U n ⊆ U n ∩ U k := fun x hx => ⟨disjointed_subset U n hx.2, hx.1⟩
    have h3 := congrArg (fun m : Measure X => m.restrict (U k ∩ disjointed U n)) (h n k)
    simp only [Measure.restrict_restrict_of_subset h2] at h3
    rw [h3, inter_comm]
  simp only [h1]
  rw [← Measure.restrict_iUnion (disjoint_disjointed U) hD, iUnion_disjointed, hc,
    Measure.restrict_univ]

end Glue

/-! ### The measure -/

section Leb

variable {d : ℕ} {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [ChartedSpace (PeriodSpace d) X]

/-- (D) the Lebesgue measure of a chart, on the space -/
noncomputable def lc (e : OpenPartialHomeomorph X (PeriodSpace d)) : Measure X :=
  Measure.map e.symm (volume.restrict e.target)

omit [SecondCountableTopology X] [ChartedSpace (PeriodSpace d) X] in
lemma aemeasurable_symm (e : OpenPartialHomeomorph X (PeriodSpace d)) :
    AEMeasurable e.symm (volume.restrict e.target) :=
  e.continuousOn_symm.aemeasurable e.open_target.measurableSet

omit [SecondCountableTopology X] [ChartedSpace (PeriodSpace d) X] in
lemma lc_apply (e : OpenPartialHomeomorph X (PeriodSpace d)) {E : Set X} (hE : MeasurableSet E)
    (hs : E ⊆ e.source) : lc e E = volume (e '' E) := by
  rw [lc, Measure.map_apply_of_aemeasurable (aemeasurable_symm e) hE,
    Measure.restrict_apply' e.open_target.measurableSet, e.image_eq_target_inter_inv_preimage hs,
    inter_comm]

/-- (D) **the measure is Lebesgue measure in every period chart** -/
def IsLeb (d : ℕ) [ChartedSpace (PeriodSpace d) X] (μ : Measure X) : Prop :=
  ∀ e ∈ atlas (PeriodSpace d) X, ∀ E, MeasurableSet E → E ⊆ e.source → μ E = volume (e '' E)

variable [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

omit [SecondCountableTopology X] in
/-- two charts give the same measure near a common point -/
lemma lc_compat_near (hP : IsIntegralPeriodManifold d X A)
    {e₁ e₂ : OpenPartialHomeomorph X (PeriodSpace d)} (h₁ : e₁ ∈ atlas (PeriodSpace d) X)
    (h₂ : e₂ ∈ atlas (PeriodSpace d) X) {x : X} (hx : x ∈ e₁.source ∩ e₂.source) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ (lc e₁).restrict U = (lc e₂).restrict U := by
  obtain ⟨U, γ, hU, hxU, hUs, hγ⟩ := hP.integral_transitions e₁ e₂ h₁ h₂ x hx
  refine ⟨U, hU, hxU, Measure.ext fun E hE => ?_⟩
  have h3 : E ∩ U ⊆ e₁.source ∩ e₂.source := inter_subset_right.trans hUs
  rw [Measure.restrict_apply hE, Measure.restrict_apply hE,
    lc_apply e₁ (hE.inter hU.measurableSet) fun y hy => (h3 hy).1,
    lc_apply e₂ (hE.inter hU.measurableSet) fun y hy => (h3 hy).2,
    ← volume_pm_image γ (e₁ '' (E ∩ U)), image_image]
  congr 1
  exact image_congr fun y hy => (hγ y hy.2).symm

/-- **the Lebesgue measures of the period charts are one measure on the space** (tex 772–790) -/
theorem exists_leb (hP : IsIntegralPeriodManifold d X A) : ∃ μ : Measure X, IsLeb d μ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, fun e _ E _ _ => by rw [eq_empty_of_isEmpty E]; simp⟩
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : X => (chartAt (PeriodSpace d) x).source) fun x => (chartAt _ x).open_source
  have hcov : (⋃ x ∈ T, (chartAt (PeriodSpace d) x).source) = univ := by
    rw [hTU]; exact eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩
  have hTn : T.Nonempty := by
    obtain ⟨x⟩ := hX
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ x : x ∈ _)
    exact ⟨y, hy⟩
  obtain ⟨f, rfl⟩ := hT.exists_eq_range hTn
  rw [biUnion_range] at hcov
  let c : ℕ → OpenPartialHomeomorph X (PeriodSpace d) := fun n => chartAt _ (f n)
  have hc : ∀ n, c n ∈ atlas (PeriodSpace d) X := fun n => chart_mem_atlas _ _
  have hcomp : ∀ e₁ ∈ atlas (PeriodSpace d) X, ∀ e₂ ∈ atlas (PeriodSpace d) X,
      (lc e₁).restrict (e₁.source ∩ e₂.source) = (lc e₂).restrict (e₁.source ∩ e₂.source) :=
    fun e₁ h₁ e₂ h₂ => ext_local fun x hx => lc_compat_near hP h₁ h₂ hx
  obtain ⟨μ, hμ⟩ := exists_glue (U := fun n => (c n).source) (fun n => (c n).open_source) hcov
    (fun n => lc (c n)) fun n k => hcomp _ (hc n) _ (hc k)
  refine ⟨μ, fun e he E hE hEs => ?_⟩
  have h1 : μ.restrict e.source = (lc e).restrict e.source := ext_local fun x hx => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov ▸ mem_univ x : x ∈ _)
    have hn' : x ∈ (c n).source := hn
    refine ⟨(c n).source ∩ e.source, (c n).open_source.inter e.open_source, ⟨hn', hx⟩, ?_⟩
    rw [← hcomp _ (hc n) _ he]
    have h2 := congrArg (fun m : Measure X => m.restrict ((c n).source ∩ e.source)) (hμ n)
    simpa only [Measure.restrict_restrict_of_subset inter_subset_left] using h2
  have h2 := congrArg (fun m : Measure X => m E) h1
  simp only [Measure.restrict_apply hE, inter_eq_left.2 hEs] at h2
  rw [h2, lc_apply e hE hEs]

variable {μ : Measure X}

/-- the measure is unique -/
lemma IsLeb.unique {ν : Measure X} (h : IsLeb d μ) (h' : IsLeb d ν) : μ = ν := by
  have h1 : μ.restrict univ = ν.restrict univ := ext_local fun x _ =>
    ⟨_, (chartAt (PeriodSpace d) x).open_source, mem_chart_source _ x, Measure.ext fun E hE => by
      rw [Measure.restrict_apply hE, Measure.restrict_apply hE,
        h _ (chart_mem_atlas _ x) _ (hE.inter (chartAt _ x).open_source.measurableSet)
          inter_subset_right,
        h' _ (chart_mem_atlas _ x) _ (hE.inter (chartAt _ x).open_source.measurableSet)
          inter_subset_right]⟩
  simpa using h1

omit [SecondCountableTopology X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] in
/-- the measure in an integral period map -/
lemma IsLeb.per (h : IsLeb d μ) {f : X → PeriodSpace d} {x : X} (hf : IsPer f x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ E, MeasurableSet E → E ⊆ U → μ E = volume (f '' E) := by
  obtain ⟨e, he, hx, T, hT⟩ := hf
  obtain ⟨U, hUs, hU, hxU⟩ := _root_.mem_nhds_iff.1
    (inter_mem (e.open_source.mem_nhds hx) hT)
  refine ⟨U, hU, hxU, fun E hE hEU => ?_⟩
  rw [h e he E hE fun y hy => (hUs (hEU hy)).1, ← volume_pm_image T (e '' E), image_image]
  congr 1
  exact image_congr fun y hy => ((hUs (hEU hy)).2 : f y = _).symm

/-- **the measure is invariant under `SL(2, ℝ)`** -/
theorem IsLeb.smul_sl (hP : IsIntegralPeriodManifold d X A) (hμ : IsLeb d μ) (h : SL(2, ℝ)) :
    Measure.map (fun x : X => h • x) μ = μ := by
  have hc : ContinuousSMul SL(2, ℝ) X := hP.continuousSMul_sl2
  have hm : Measurable fun x : X => h • x := (continuous_const_smul h).measurable
  have h1 : (Measure.map (fun x : X => h • x) μ).restrict univ = μ.restrict univ := by
    refine ext_local fun x _ => ?_
    let f := chartAt (PeriodSpace d) (h⁻¹ • x)
    have hf : IsPer f (h⁻¹ • x) := isPer_chart (chart_mem_atlas _ _) (mem_chart_source _ _)
    have hf' : IsPer (ac h f) x := by
      have := hf.act hP h
      rwa [smul_inv_smul] at this
    obtain ⟨U, hU, hxU, hUe⟩ := hμ.per hf
    obtain ⟨U', hU', hxU', hUe'⟩ := hμ.per hf'
    refine ⟨U' ∩ (fun y => h⁻¹ • y) ⁻¹' U, hU'.inter (hU.preimage (continuous_const_smul _)),
      ⟨hxU', hxU⟩, Measure.ext fun E hE => ?_⟩
    set W := U' ∩ (fun y => h⁻¹ • y) ⁻¹' U with hW
    have hWm : MeasurableSet W := (hU'.inter (hU.preimage (continuous_const_smul _))).measurableSet
    rw [Measure.restrict_apply hE, Measure.restrict_apply hE, Measure.map_apply hm (hE.inter hWm)]
    have h2 : (fun x : X => h • x) ⁻¹' (E ∩ W) ⊆ U := fun y hy => by
      have : h⁻¹ • (h • y) ∈ U := hy.2.2
      rwa [inv_smul_smul] at this
    rw [hUe _ (hm (hE.inter hWm)) h2, hUe' _ (hE.inter hWm) fun y hy => hy.2.1,
      ← volume_sl_image h]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨h • y, hy, ac_smul h f y⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨f (h⁻¹ • y), ⟨h⁻¹ • y, by rw [mem_preimage, smul_inv_smul]; exact hy, rfl⟩, rfl⟩
  simpa using h1

instance : LocallyConnectedSpace {r : ℝ // 0 < r} :=
  (isOpen_Ioi (a := (0 : ℝ))).locallyConnectedSpace

instance : ConnectedSpace {r : ℝ // 0 < r} :=
  isConnected_iff_connectedSpace.1 (isConnected_Ioi (a := (0 : ℝ)))

omit [SecondCountableTopology X] in
/-- near a number `r₀` and a point the scaling is linear in one chart -/
lemma scale_near (hP : IsIntegralPeriodManifold d X A) (hμ : IsLeb d μ) (r₀ : {r : ℝ // 0 < r})
    (x : X) : ∃ N ∈ 𝓝 r₀, ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ r ∈ N, ∀ r' ∈ N, ∀ E, MeasurableSet E →
      E ⊆ W → μ (r' • E) = ENNReal.ofReal (((r' : ℝ) / r) ^ (2 * d)) * μ (r • E) := by
  have hc : ContinuousSMul {r : ℝ // 0 < r} X := hP.isQuadraticConeScaling.continuousSMul
  set e := chartAt (PeriodSpace d) (r₀ • x) with he
  have hea : e ∈ atlas (PeriodSpace d) X := chart_mem_atlas _ _
  have h1 : ∀ᶠ q : {r : ℝ // 0 < r} × X in 𝓝 r₀ ×ˢ 𝓝 x, q.1 • q.2 ∈ e.source := by
    rw [← nhds_prod_eq]
    exact (continuous_smul.tendsto (r₀, x)).eventually
      (e.open_source.mem_nhds (mem_chart_source _ _))
  obtain ⟨O, hO, O', hO', hOO⟩ := Filter.eventually_prod_iff.1 h1
  obtain ⟨N, hNO, hNo, hrN, hNc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
    inferInstance r₀ {r | O r} hO
  obtain ⟨W, hWO, hW, hxW⟩ := _root_.mem_nhds_iff.1 hO'
  have hs : ∀ r ∈ N, ∀ y ∈ W, r • y ∈ e.source := fun r hr y hy => hOO (hNO hr) (hWO hy)
  -- along `N` the coordinate is linear
  have key : ∀ y ∈ W, ∀ r ∈ N, ∀ r' ∈ N, e (r' • y) = ((r' : ℝ) / r) • e (r • y) := by
    intro y hy r hr r' hr'
    have : PreconnectedSpace N := isPreconnected_iff_preconnectedSpace.1 hNc.isPreconnected
    let F : N → PeriodSpace d := fun s => ((s.1 : ℝ))⁻¹ • e (s.1 • y)
    have hF : IsLocallyConstant F := by
      refine (IsLocallyConstant.iff_eventually_eq F).2 fun s₀ => ?_
      have h2 := hP.local_posReal_linear e hea _ (hs s₀ s₀.2 y hy)
      have h3 : Tendsto (fun s : N => s.1 * (s₀.1)⁻¹) (𝓝 s₀) (𝓝 1) := by
        have h4 : Continuous fun s : N => s.1 * (s₀.1)⁻¹ :=
          continuous_subtypeVal.mul continuous_const
        simpa using h4.tendsto s₀
      filter_upwards [h3.eventually h2] with s hs'
      have h5 := hs'.2
      rw [smul_smul, inv_mul_cancel_right] at h5
      have h6 : e (s.1 • y) = ((s.1 : ℝ) * (s₀.1 : ℝ)⁻¹) • e (s₀.1 • y) := h5
      simp only [F]
      rw [h6, smul_smul, inv_mul_cancel_left₀ s.1.2.ne']
    have h7 := hF.apply_eq_of_preconnectedSpace ⟨r', hr'⟩ ⟨r, hr⟩
    simp only [F] at h7
    rw [div_eq_mul_inv, mul_smul, ← h7, smul_inv_smul₀ r'.2.ne']
  refine ⟨N, hNo.mem_nhds hrN, W, hW, hxW, fun r hr r' hr' E hE hEW => ?_⟩
  have hm : ∀ s : {r : ℝ // 0 < r}, MeasurableSet (s • E) := fun s =>
    (Homeomorph.smul s).measurableEmbedding.measurableSet_image.2 hE
  have hsub : ∀ s ∈ N, s • E ⊆ e.source := by
    rintro s hs' _ ⟨y, hy, rfl⟩; exact hs s hs' y (hEW hy)
  rw [hμ e hea _ (hm r') (hsub r' hr'), hμ e hea _ (hm r) (hsub r hr),
    ← volume_smul _ (div_pos r'.2 r.2)]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨e (r • y), ⟨_, ⟨y, hy, rfl⟩, rfl⟩, (key y (hEW hy) r hr r' hr').symm⟩
  · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨r' • y, ⟨y, hy, rfl⟩, key y (hEW hy) r hr r' hr'⟩

/-- **the measure is homogeneous of degree `2 d`** -/
theorem IsLeb.smul_pos (hP : IsIntegralPeriodManifold d X A) (hμ : IsLeb d μ)
    (r : {r : ℝ // 0 < r}) {E : Set X} (hE : MeasurableSet E) :
    μ (r • E) = ENNReal.ofReal ((r : ℝ) ^ (2 * d)) * μ E := by
  have hc : ContinuousSMul {r : ℝ // 0 < r} X := hP.isQuadraticConeScaling.continuousSMul
  -- near a point
  have hloc : ∀ x : X, ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ E, MeasurableSet E → E ⊆ W →
      μ (r • E) = ENNReal.ofReal ((r : ℝ) ^ (2 * d)) * μ E := by
    intro x
    let H : Set {r : ℝ // 0 < r} := {r | ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ E, MeasurableSet E → E ⊆ W →
      μ (r • E) = ENNReal.ofReal ((r : ℝ) ^ (2 * d)) * μ E}
    have h1 : ∀ r₀, ∀ᶠ r in 𝓝 r₀, r ∈ H ↔ r₀ ∈ H := by
      intro r₀
      obtain ⟨N, hN, W, hW, hxW, h⟩ := scale_near hP hμ r₀ x
      have hr₀ := mem_of_mem_nhds hN
      have h2 : ∀ r ∈ N, ∀ r' ∈ N, r ∈ H → r' ∈ H := by
        rintro r hr r' hr' ⟨W', hW', hxW', h'⟩
        refine ⟨W ∩ W', hW.inter hW', ⟨hxW, hxW'⟩, fun E hE hEW => ?_⟩
        rw [h r hr r' hr' E hE (hEW.trans inter_subset_left),
          h' E hE (hEW.trans inter_subset_right), ← mul_assoc,
          ← ENNReal.ofReal_mul (by have := r.2; have := r'.2; positivity), ← mul_pow,
          div_mul_cancel₀ _ r.2.ne']
      filter_upwards [hN] with r hr using ⟨h2 r hr r₀ hr₀, h2 r₀ hr₀ r hr⟩
    have h2 : IsClopen H := by
      refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun r₀ hr₀ => ?_),
        isOpen_iff_mem_nhds.2 fun r₀ hr₀ => ?_⟩
      · filter_upwards [h1 r₀] with r hr h using hr₀ (hr.1 h)
      · filter_upwards [h1 r₀] with r hr using hr.2 hr₀
    have h3 : (1 : {r : ℝ // 0 < r}) ∈ H := ⟨univ, isOpen_univ, mem_univ x, fun E _ _ => by
      rw [one_smul]; simp⟩
    have h4 : r ∈ H := (h2.eq_univ ⟨1, h3⟩).ge (mem_univ r)
    exact h4
  have hm : Measurable fun x : X => r⁻¹ • x := (continuous_const_smul r⁻¹).measurable
  have hset : ∀ E : Set X, (fun x : X => r⁻¹ • x) ⁻¹' E = r • E := fun E => by
    ext x; rw [mem_preimage, mem_smul_set_iff_inv_smul_mem]
  have h1 : (Measure.map (fun x : X => r⁻¹ • x) μ).restrict univ =
      (ENNReal.ofReal ((r : ℝ) ^ (2 * d)) • μ).restrict univ := by
    refine ext_local fun x _ => ?_
    obtain ⟨W, hW, hxW, h⟩ := hloc x
    refine ⟨W, hW, hxW, Measure.ext fun E hE => ?_⟩
    rw [Measure.restrict_apply hE, Measure.restrict_apply hE,
      Measure.map_apply hm (hE.inter hW.measurableSet), hset, Measure.smul_apply, smul_eq_mul,
      h _ (hE.inter hW.measurableSet) inter_subset_right]
  rw [Measure.restrict_univ, Measure.restrict_univ] at h1
  have h2 := congrArg (fun m : Measure X => m E) h1
  simpa only [Measure.map_apply hm hE, hset, Measure.smul_apply, smul_eq_mul] using h2

omit [SecondCountableTopology X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] in
/-- open sets have positive measure -/
lemma IsLeb.pos (hμ : IsLeb d μ) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) : 0 < μ U := by
  obtain ⟨x, hx⟩ := hne
  let e := chartAt (PeriodSpace d) x
  have h1 := hμ e (chart_mem_atlas _ x) (U ∩ e.source)
    (hU.inter e.open_source).measurableSet inter_subset_right
  have h2 : IsOpen (e '' (U ∩ e.source)) :=
    e.isOpen_image_of_subset_source (hU.inter e.open_source) inter_subset_right
  have h3 : 0 < volume (e '' (U ∩ e.source)) :=
    h2.measure_pos _ ⟨_, mem_image_of_mem e ⟨hx, mem_chart_source _ x⟩⟩
  rw [← h1] at h3
  exact h3.trans_le (measure_mono inter_subset_left)

omit [SecondCountableTopology X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] in
/-- the measure is locally finite -/
lemma IsLeb.locallyFinite (hμ : IsLeb d μ) : IsLocallyFiniteMeasure μ := by
  refine ⟨fun x => ?_⟩
  let e := chartAt (PeriodSpace d) x
  have hx : x ∈ e.source := mem_chart_source _ x
  have h1 : IsOpen (e.source ∩ e ⁻¹' Metric.ball (e x) 1) :=
    e.isOpen_inter_preimage Metric.isOpen_ball
  refine ⟨_, h1.mem_nhds ⟨hx, Metric.mem_ball_self (x := e x) one_pos⟩, ?_⟩
  rw [hμ e (chart_mem_atlas _ x) _ h1.measurableSet inter_subset_left]
  refine (measure_mono ?_).trans_lt (measure_ball_lt_top (x := e x) (r := 1))
  rintro _ ⟨y, hy, rfl⟩; exact hy.2

end Leb

end Sat20
end RationalBilliards
