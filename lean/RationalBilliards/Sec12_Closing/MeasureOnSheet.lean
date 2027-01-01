/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec12_Closing.ConeMeasure
import RationalBilliards.Sec07_Leaves.LebesgueOnLeaves

/-!
# The affine measure on one sheet of the marked cover

`exists_sheet`: near every point `p` of the marked cover there is a sheet `O` (open, `pr` and `dev`
injective) such that for every Borel `T ⊆ O`
`μ (pr '' T) = C · vol {(r y, r x) : r ∈ J, (x, y) = dev q, q ∈ T}`,
with one constant `C < ∞` and one interval `J` around `1`.  This is the definition of an affine
invariant measure (in period charts the cone measure is a finite sum of Haar measures on the
branches `V_j × V_j`, PaperLib's `IsAffineInvariantMeasure`) read on the sheet: branches other than
the one of the sheet do not charge it.  The constant may be zero here;
`Sec12_Closing/ProductBoxRegular.lean`
chooses `p` so that it is not.  Several branches through `pr p` and proper orbit closures are
allowed.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal MatrixGroups

set_option linter.unusedSectionVars false

namespace RationalBilliards
namespace Sat9Box

open Dynamics Moduli Thm18 SectionToBox

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the cone over a set of the cover, in the coordinates `(Y, X) = (r y, r x)` -/
def coneSet (G : Cover (g := g) (κ := κ) μ) (J : Set ℝ) (T : Set G.Mt) :
    Set ((Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ)) :=
  {z | ∃ r ∈ J, ∃ q ∈ T, z = (r • (G.dev q).2, r • (G.dev q).1)}

/-- a Haar measure on `W × W`, `W = ι V`, read on `V × V` -/
lemma haar_image (V : VModel) {d : ℕ} {ι : (Fin V.dV → ℝ) →ₗ[ℝ] (Fin d → ℝ)}
    (hι : Function.Injective ι) {W : Submodule ℝ (Fin d → ℝ)} (hW : W = LinearMap.range ι)
    (ν : Measure (complexifiedSubspace W)) [ν.IsAddHaarMeasure] :
    ∃ a : ℝ≥0∞, a ≠ ∞ ∧ ∀ Z : Set ((Fin V.dV → ℝ) × (Fin V.dV → ℝ)),
      ν {c | ∃ z ∈ Z, (c : PeriodSpace d) = (ι z.2, ι z.1)} = a * volume Z := by
  let L : ((Fin V.dV → ℝ) × (Fin V.dV → ℝ)) →ₗ[ℝ] complexifiedSubspace W :=
    ((ι ∘ₗ LinearMap.snd ℝ _ _).prod (ι ∘ₗ LinearMap.fst ℝ _ _)).codRestrict _ fun z =>
      ⟨hW ▸ ⟨z.2, rfl⟩, hW ▸ ⟨z.1, rfl⟩⟩
  have hL : ∀ z, (L z : PeriodSpace d) = (ι z.2, ι z.1) := fun z => rfl
  have hbij : Function.Bijective L := by
    constructor
    · intro z z' h
      have h1 : (ι z.2, ι z.1) = (ι z'.2, ι z'.1) := by rw [← hL, ← hL, h]
      exact Prod.ext (hι (congrArg Prod.snd h1)) (hι (congrArg Prod.fst h1))
    · rintro ⟨⟨a, b⟩, ha, hb⟩
      have ha' : a ∈ LinearMap.range ι := hW ▸ ha
      have hb' : b ∈ LinearMap.range ι := hW ▸ hb
      obtain ⟨x, rfl⟩ := ha'
      obtain ⟨y, rfl⟩ := hb'
      exact ⟨(y, x), Subtype.ext rfl⟩
  let Ψ : ((Fin V.dV → ℝ) × (Fin V.dV → ℝ)) ≃L[ℝ] complexifiedSubspace W :=
    (LinearEquiv.ofBijective L hbij).toContinuousLinearEquiv
  have hH : (volume : Measure ((Fin V.dV → ℝ) × (Fin V.dV → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hH2 : (volume.map Ψ).IsAddHaarMeasure := Ψ.isAddHaarMeasure_map volume
  obtain ⟨a, -, hat, ha⟩ := haar_eq_smul ν (volume.map Ψ)
  refine ⟨a, hat, fun Z => ?_⟩
  have hm : volume.map Ψ {c | ∃ z ∈ Z, (c : PeriodSpace d) = (ι z.2, ι z.1)} =
      volume (Ψ ⁻¹' {c | ∃ z ∈ Z, (c : PeriodSpace d) = (ι z.2, ι z.1)}) :=
    Ψ.toHomeomorph.toMeasurableEquiv.map_apply (μ := volume) _
  have hpre : Ψ ⁻¹' {c | ∃ z ∈ Z, (c : PeriodSpace d) = (ι z.2, ι z.1)} = Z := by
    ext z
    constructor
    · rintro ⟨z', hz', h⟩
      have h1 : L z = L z' := Subtype.ext h
      rw [hbij.1 h1]; exact hz'
    · exact fun hz => ⟨z, hz, rfl⟩
  rw [ha, smul_apply, smul_eq_mul, hm, hpre]

set_option maxHeartbeats 1600000 in
/-- **The affine measure on a sheet** -/
theorem exists_sheet (G : Cover (g := g) (κ := κ) μ)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (p : G.Mt) :
    ∃ O : Set G.Mt, IsOpen O ∧ p ∈ O ∧ InjOn G.pr O ∧ InjOn G.dev O ∧
      ∃ (ε : ℝ) (C : ℝ≥0∞), 0 < ε ∧ ε < 1 ∧ C ≠ ∞ ∧ ∀ T ⊆ O, MeasurableSet T →
        μ (G.pr '' T) = C * volume (coneSet G (Ioo (1 - ε) (1 + ε)) T) := by
  have hPM : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := inferInstance
  have hQ : IsQuadraticConeScaling A :=
    IsIntegralPeriodManifold.isQuadraticConeScaling (d := abelianPeriodDim g m) (A := A)
  have hcs : ContinuousSMul {r : ℝ // 0 < r} X := hQ.continuousSMul
  obtain ⟨-, hprob, -, -, m', hm1, -, haff⟩ := hμ
  have := G.locallyCompactSpace_Mt
  have : PolishSpace G.Mt := Labels.polishSpace_of_locallyCompact G.Mt
  have : PolishSpace X := Labels.polishSpace_of_locallyCompact X
  set x₀ : X := (G.pr p : X) with hx₀
  have hone : ∀ x : X, (1 : {r : ℝ // 0 < r}) • x = x := one_smul _
  have hCone : ∀ q : G.Mt, (G.pr q : X) ∈ radialConeMap A '' (univ ×ˢ μ.support) := fun q =>
    ⟨(1, G.pr q), ⟨trivial, G.pr_mem q⟩, hone _⟩
  obtain ⟨e, he, hx0e, k, V, U, c, μV, -, hdim, hUo, hx0U, hUe, hc, hbranch, hmap⟩ :=
    haff x₀ (hCone p)
  obtain ⟨ι, hι, hev, -⟩ := G.chart p e he hx0e
  obtain ⟨E₀, hpE, hfE⟩ := G.dev_local p
  obtain ⟨P, hPo, hpP, hPinj⟩ := G.pr_injPatch p
  have hprX : Continuous fun q : G.Mt => (G.pr q : X) := continuous_subtypeVal.comp G.pr_cont
  -- a uniform radial interval
  have hrad : ∀ᶠ z : {r : ℝ // 0 < r} × G.Mt in 𝓝 (1, p), z.1 • (G.pr z.2 : X) ∈ U := by
    have hcont : Continuous fun z : {r : ℝ // 0 < r} × G.Mt => z.1 • (G.pr z.2 : X) :=
      continuous_fst.smul (hprX.comp continuous_snd)
    exact hcont.continuousAt.preimage_mem_nhds (hUo.mem_nhds (by
      show (1 : {r : ℝ // 0 < r}) • (G.pr p : X) ∈ U
      rw [hone]; exact hx0U))
  rw [nhds_prod_eq, eventually_prod_iff] at hrad
  obtain ⟨P₁, hP₁, P₂, hP₂, hPP⟩ := hrad
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.1 hP₁
  set ε := min ε₀ (1 / 2) with hεd
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  set Js : Set {r : ℝ // 0 < r} := {r | (r : ℝ) ∈ Ioo (1 - ε) (1 + ε)} with hJs
  have hJball : ∀ r ∈ Js, P₁ r := fun r hr => hball (by
    have h1 : |(r : ℝ) - 1| < ε := by rw [abs_lt]; constructor <;> linarith [hr.1, hr.2]
    exact (show dist r 1 = |(r : ℝ) - 1| from rfl) ▸ h1.trans_le (min_le_left _ _))
  have hOn : ({q | e (G.pr q : X) = (ι (G.dev q).1, ι (G.dev q).2)} ∩ {q | P₂ q}) ∩
      ((fun q : G.Mt => (G.pr q : X)) ⁻¹' U ∩ (E₀.source ∩ P)) ∈ 𝓝 p :=
    inter_mem (inter_mem hev hP₂) (inter_mem (hprX.continuousAt.preimage_mem_nhds
      (hUo.mem_nhds hx0U)) (inter_mem (E₀.open_source.mem_nhds hpE) (hPo.mem_nhds hpP)))
  obtain ⟨O, hOsub, hOo, hpO⟩ := mem_nhds_iff.1 hOn
  have hOe : ∀ q ∈ O, e (G.pr q : X) = (ι (G.dev q).1, ι (G.dev q).2) := fun q hq =>
    (hOsub hq).1.1
  have hOJ : ∀ q ∈ O, ∀ r ∈ Js, r • (G.pr q : X) ∈ U := fun q hq r hr =>
    hPP (hJball r hr) (hOsub hq).1.2
  have hOU : ∀ q ∈ O, (G.pr q : X) ∈ U := fun q hq => (hOsub hq).2.1
  have hOE : O ⊆ E₀.source := fun q hq => (hOsub hq).2.2.1
  have hinj : InjOn G.dev O := fun q hq q' hq' h => by
    refine E₀.injOn (hOE hq) (hOE hq') ?_
    rw [← hfE]
    exact Subtype.ext h
  have hprinj : InjOn G.pr O := hPinj.mono fun q hq => (hOsub hq).2.2.2
  -- the chart is homogeneous on the radial interval
  have h1J : (1 : {r : ℝ // 0 < r}) ∈ Js := ⟨by simpa using hε, by simpa using hε⟩
  have hJconn : IsPreconnected Js := by
    have h1 : IsPreconnected (Subtype.val '' Js : Set ℝ) := by
      have : (Subtype.val '' Js : Set ℝ) = Ioo (1 - ε) (1 + ε) := by
        ext r
        constructor
        · rintro ⟨r', hr', rfl⟩; exact hr'
        · intro hr; exact ⟨⟨r, by linarith [hr.1]⟩, hr, rfl⟩
      rw [this]; exact isPreconnected_Ioo
    have h2 : IsInducing (Subtype.val : {r : ℝ // 0 < r} → ℝ) := ⟨rfl⟩
    exact h2.isPreconnected_image.1 h1
  have hhom : ∀ q ∈ O, ∀ r ∈ Js, e (r • (G.pr q : X)) =
      ((r : ℝ) • (e (G.pr q : X)).1, (r : ℝ) • (e (G.pr q : X)).2) := by
    intro q hq r hr
    have : PreconnectedSpace Js := Subtype.preconnectedSpace hJconn
    let f : Js → PeriodSpace (abelianPeriodDim g m) := fun s =>
      ((s.1 : ℝ)⁻¹ • (e (s.1 • (G.pr q : X))).1, (s.1 : ℝ)⁻¹ • (e (s.1 • (G.pr q : X))).2)
    have hf : IsLocallyConstant f := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro s
      have h2 := hPM.local_posReal_linear e he _ (hUe (hOJ q hq s.1 s.2))
      have h3 : Tendsto (fun t : Js => t.1 * s.1⁻¹) (𝓝 s) (𝓝 1) := by
        have : Continuous fun t : Js => t.1 * s.1⁻¹ := by fun_prop
        have h4 := this.tendsto s
        rwa [mul_inv_cancel] at h4
      filter_upwards [h3.eventually h2] with t ht
      have h5 : (t.1 * s.1⁻¹) • s.1 • (G.pr q : X) = t.1 • (G.pr q : X) := by
        rw [smul_smul, inv_mul_cancel_right]
      have h6 := ht.2
      rw [h5] at h6
      have ht0 : (t.1 : ℝ) ≠ 0 := t.1.2.ne'
      have hv : ((t.1 * s.1⁻¹ : {r : ℝ // 0 < r}) : ℝ) = (t.1 : ℝ) * (s.1 : ℝ)⁻¹ := rfl
      simp only [f, h6, hv, smul_smul, inv_mul_cancel_left₀ ht0]
    have h7 := hf.apply_eq_of_preconnectedSpace ⟨r, hr⟩ ⟨1, h1J⟩
    have hr0 : (r : ℝ) ≠ 0 := r.2.ne'
    have hv1 : ((1 : {r : ℝ // 0 < r}) : ℝ) = 1 := rfl
    simp only [f, hv1, inv_one, one_smul, Prod.mk.injEq] at h7
    refine Prod.ext ?_ ?_
    · simp only
      rw [← h7.1, smul_inv_smul₀ hr0]
    · simp only
      rw [← h7.2, smul_inv_smul₀ hr0]
  -- the branches
  have hbrO : ∀ q ∈ O, ∃ i, ι (G.dev q).1 ∈ V i ∧ ι (G.dev q).2 ∈ V i := fun q hq => by
    have h1 : e (G.pr q : X) ∈ e '' (U ∩ radialConeMap A '' (univ ×ˢ μ.support)) :=
      ⟨_, ⟨hOU q hq, hCone q⟩, rfl⟩
    rw [hbranch] at h1
    obtain ⟨i, hi⟩ := mem_iUnion.1 h1.2
    rw [hOe q hq] at hi
    exact ⟨i, hi.1, hi.2⟩
  obtain ⟨i₀, hi₀⟩ := Thm18.Sat7.exists_branch G.V ι V (E₀ '' O)
    (E₀.isOpen_image_of_subset_source hOo hOE) ⟨_, p, hpO, rfl⟩ (by
      rintro _ ⟨q, hq, rfl⟩
      rw [← hfE]
      exact hbrO q hq)
  have hrank : Module.finrank ℝ (LinearMap.range ι) ≤ m' :=
    (Submodule.finrank_mono hi₀).trans (hdim i₀).le
  have hbr : ∀ j, ∃ a : ℝ≥0∞, a ≠ ∞ ∧ ∀ Z : Set ((Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ)),
      c j * μV j {x | ∃ z ∈ Z, (x : PeriodSpace _) = (ι z.2, ι z.1)} = a * volume Z := by
    intro j
    have : (μV j).IsAddHaarMeasure := (hc j).2.2
    by_cases hVj : V j = LinearMap.range ι
    · obtain ⟨a, hat, ha⟩ := haar_image G.V hι hVj (μV j)
      exact ⟨c j * a, ENNReal.mul_ne_top (hc j).2.1 hat, fun Z => by rw [ha, mul_assoc]⟩
    · refine ⟨0, ENNReal.zero_ne_top, fun Z => ?_⟩
      have hle : ¬ V j ≤ LinearMap.range ι := fun hle =>
        hVj (Submodule.eq_of_le_of_finrank_le hle (by rw [hdim j]; exact hrank))
      have hne : ((LinearMap.range ι).prod (LinearMap.range ι)).comap
          (complexifiedSubspace (V j)).subtype ≠ ⊤ := by
        intro htop
        refine hle fun x hx => ?_
        have h1 : (⟨(x, 0), hx, Submodule.zero_mem _⟩ : complexifiedSubspace (V j)) ∈
            ((LinearMap.range ι).prod (LinearMap.range ι)).comap
              (complexifiedSubspace (V j)).subtype := by rw [htop]; trivial
        exact h1.1
      rw [zero_mul, measure_mono_null (fun x hx => ?_) (Measure.addHaar_submodule (μV j) _ hne),
        mul_zero]
      obtain ⟨z, -, hz⟩ := hx
      show (x : PeriodSpace _) ∈ (LinearMap.range ι).prod (LinearMap.range ι)
      rw [hz]
      exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  choose a hat ha using hbr
  -- the radial weight of the interval
  have hw0 : radialWeightMeasure m' Js ≠ 0 := by
    have h := Thm18.Sat7.radialWeight_pos hm1 hε hε1.le
    refine fun h0 => h (measure_mono_null (fun r hr => ?_) h0)
    have h1 : |(r : ℝ) - 1| < ε := hr
    rw [abs_lt] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hwt : radialWeightMeasure m' Js ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := radialWeightMeasure m' (Iic ⟨2, two_pos⟩)) ?_
      (measure_mono fun r hr => ?_)
    · rw [radialWeightMeasure_apply_Iic hm1]; exact ENNReal.ofReal_ne_top
    · show (r : ℝ) ≤ 2
      linarith [hr.2]
  refine ⟨O, hOo, hpO, hprinj, hinj, ε, (radialWeightMeasure m' Js)⁻¹ * ∑ j, a j, hε, hε1,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hw0) (ENNReal.sum_ne_top.2 fun j _ => hat j),
    fun T hTO hT => ?_⟩
  have hJsm : MeasurableSet Js := measurable_subtypeVal measurableSet_Ioo
  have hTm : MeasurableSet (G.pr '' T) :=
    hT.image_of_measurable_injOn G.pr_cont.measurable (hprinj.mono hTO)
  set En : Set X := radialConeMap A '' (Js ×ˢ (G.pr '' T)) with hEn
  have hEU : En ⊆ U := by
    rintro _ ⟨⟨r, t⟩, ⟨hr, q, hq, rfl⟩, rfl⟩
    exact hOJ q (hTO hq) r hr
  have hEm : MeasurableSet En :=
    (radialConeHomeomorph A).measurableEmbedding.measurableSet_image.2 (hJsm.prod hTm)
  have heinj : InjOn e U := e.injOn.mono hUe
  have heEm : MeasurableSet (e '' En) :=
    hEm.image_of_continuousOn_injOn (e.continuousOn.mono (hEU.trans hUe)) (heinj.mono hEU)
  have heE : e '' En = {x | ∃ z ∈ coneSet G (Ioo (1 - ε) (1 + ε)) T, x = (ι z.2, ι z.1)} := by
    ext x
    constructor
    · rintro ⟨_, ⟨⟨r, t⟩, ⟨hr, q, hq, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨(r : ℝ), hr, q, hq, rfl⟩, ?_⟩
      show e (r • (G.pr q : X)) = _
      rw [hhom q (hTO hq) r hr, hOe q (hTO hq)]
      simp only [map_smul]
    · rintro ⟨_, ⟨r, hr, q, hq, rfl⟩, rfl⟩
      have hr0 : 0 < r := by linarith [hr.1]
      refine ⟨_, ⟨(⟨r, hr0⟩, G.pr q), ⟨hr, q, hq, rfl⟩, rfl⟩, ?_⟩
      show e ((⟨r, hr0⟩ : {r : ℝ // 0 < r}) • (G.pr q : X)) = _
      rw [hhom q (hTO hq) ⟨r, hr0⟩ hr, hOe q (hTO hq)]
      simp only [map_smul]
  set νc := homogeneousConeMeasure A m' μ with hνc
  have h1 : νc En = radialWeightMeasure m' Js * μ (G.pr '' T) := by
    have h2 : νc En = ((radialWeightMeasure m').prod μ)
        (radialConeHomeomorph A ⁻¹' (radialConeHomeomorph A '' (Js ×ˢ (G.pr '' T)))) :=
      (radialConeHomeomorph A).toMeasurableEquiv.map_apply _
    rw [h2, preimage_image_eq _ (radialConeHomeomorph A).injective, Measure.prod_prod]
  have h3 : Measure.map e (νc.restrict U) (e '' En) = νc En := by
    have hae : AEMeasurable e (νc.restrict U) :=
      (e.continuousOn.mono hUe).aemeasurable hUo.measurableSet
    rw [Measure.map_apply_of_aemeasurable hae heEm, Measure.restrict_apply' hUo.measurableSet]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨x', hx', h⟩, hxU⟩
      exact heinj (hEU hx') hxU h ▸ hx'
    · exact fun hx => ⟨⟨x, hx, rfl⟩, hEU hx⟩
  have h4 : Measure.map e (νc.restrict U) (e '' En) =
      (∑ j, a j) * volume (coneSet G (Ioo (1 - ε) (1 + ε)) T) := by
    rw [hmap, sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hemb : MeasurableEmbedding (Subtype.val : complexifiedSubspace (V j) → PeriodSpace _) :=
      MeasurableEmbedding.subtypeVal (Submodule.isClosed_of_finiteDimensional
        (complexifiedSubspace (V j))).measurableSet
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply heEm,
      inter_eq_left.2 (image_mono hEU), hemb.map_apply, ← ha j, heE]
    rfl
  rw [mul_assoc, ← h4, h3, h1, ← mul_assoc, ENNReal.inv_mul_cancel hw0 hwt, one_mul]

end Sat9Box
end RationalBilliards
