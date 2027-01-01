/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.LimitGeometry
import RationalBilliards.Sec08_Matching.InnerRegularity

/-!
# The genuine centres contain a conull Borel set

Paper, tex 2675–2705, 3359–3364.

* `measurableSet_smul_eq`: for two measurable families of measures, the second finite on the members
  of a countable cover, the set of parameters where the first is a finite multiple of the second is
  measurable;
* `cenSet`, `measurableSet_cenSet`: the Borel set of the centres with the frame conditions, formula
  (7.7) and a nonzero enlarged centered measure.
* `ae_cenSet`: it is conull for almost every label of the stage.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported

namespace RationalBilliards
namespace Sat16Disc

section Smul

variable {Ω α : Type*} [MeasurableSpace Ω] [mα : MeasurableSpace α]

/-- **"the first family is a finite multiple of the second" is a measurable condition** -/
theorem measurableSet_smul_eq {C : Set (Set α)} (hCc : C.Countable) (hCp : IsPiSystem C)
    (hCg : mα = MeasurableSpace.generateFrom C) {B : ℕ → Set α} (hBu : ⋃ n, B n = univ)
    {a b : Ω → Measure α} (ha : ∀ s ∈ C, ∀ k, Measurable fun q => a q (s ∩ B k))
    (hb : ∀ s ∈ C, ∀ k, Measurable fun q => b q (s ∩ B k))
    (ha' : ∀ k, Measurable fun q => a q (B k)) (hb' : ∀ k, Measurable fun q => b q (B k))
    (hfin : ∀ q k, b q (B k) ≠ ⊤) :
    MeasurableSet {q | ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ a q = c • b q} := by
  have := hCc.to_subtype
  have h0 : ∀ m : Measure α, (∀ k, m (B k) = 0) → m = 0 := fun m h => by
    rw [← Measure.measure_univ_eq_zero, ← hBu]
    exact measure_iUnion_null h
  have he : {q | ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ a q = c • b q} =
      ((⋂ k, {q | b q (B k) = 0}) ∩ ⋂ k, {q | a q (B k) = 0}) ∪
      ⋃ n, (({q | b q (B n) = 0}ᶜ ∩ {q | a q (B n) = ⊤}ᶜ) ∩
        ((⋂ k, {q | a q (B k) * b q (B n) = a q (B n) * b q (B k)}) ∩
          ⋂ s : C, ⋂ k, {q | a q (s.1 ∩ B k) * b q (B n) = a q (B n) * b q (s.1 ∩ B k)})) := by
    ext q
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_iInter, mem_iUnion, mem_compl_iff]
    constructor
    · rintro ⟨c, hc, h⟩
      by_cases hz : ∀ k, b q (B k) = 0
      · refine Or.inl ⟨hz, fun k => ?_⟩
        rw [h, smul_apply, hz k, smul_zero]
      · push Not at hz
        obtain ⟨n, hn⟩ := hz
        refine Or.inr ⟨n, ⟨hn, ?_⟩, fun k => ?_, fun s k => ?_⟩
        · rw [h, smul_apply, smul_eq_mul]
          exact ENNReal.mul_ne_top hc (hfin q n)
        · simp only [h, smul_apply, smul_eq_mul]; ring
        · simp only [h, smul_apply, smul_eq_mul]; ring
    · rintro (⟨h1, h2⟩ | ⟨n, ⟨h1, h2⟩, h3, h4⟩)
      · exact ⟨0, ENNReal.zero_ne_top, by rw [h0 _ h2, zero_smul]⟩
      · have hdiv : ∀ x y : ℝ≥0∞, x * b q (B n) = a q (B n) * y →
            x = a q (B n) / b q (B n) * y := fun x y h => by
          rw [← ENNReal.mul_div_cancel_right (a := x) h1 (hfin q n), h, mul_div_assoc,
            div_eq_mul_inv, div_eq_mul_inv]
          ring
        have hct : a q (B n) / b q (B n) ≠ ⊤ := ENNReal.div_ne_top h2 h1
        refine ⟨a q (B n) / b q (B n), hct, ?_⟩
        refine Measure.ext_of_generateFrom_of_cover (T := range B) hCg (countable_range B) hCp
          (by rw [sUnion_range]; exact hBu) ?_ ?_ ?_
        · rintro _ ⟨k, rfl⟩
          rw [hdiv _ _ (h3 k)]
          exact ENNReal.mul_ne_top hct (hfin q k)
        · rintro _ ⟨k, rfl⟩ s hs
          rw [smul_apply, smul_eq_mul]
          exact hdiv _ _ (h4 ⟨s, hs⟩ k)
        · rintro _ ⟨k, rfl⟩
          rw [smul_apply, smul_eq_mul]
          exact hdiv _ _ (h3 k)
  rw [he]
  have m0 : ∀ {f : Ω → ℝ≥0∞} (x : ℝ≥0∞), Measurable f → MeasurableSet {q | f q = x} := fun x hf =>
    hf (measurableSet_singleton x)
  refine ((MeasurableSet.iInter fun k => m0 0 (hb' k)).inter
    (MeasurableSet.iInter fun k => m0 0 (ha' k))).union (MeasurableSet.iUnion fun n =>
      ((m0 0 (hb' n)).compl.inter (m0 ⊤ (ha' n)).compl).inter
        ((MeasurableSet.iInter fun k => ?_).inter
          (MeasurableSet.iInter fun s => MeasurableSet.iInter fun k => ?_)))
  · exact measurableSet_eq_fun ((ha' k).mul (hb' n)) ((ha' n).mul (hb' k))
  · exact measurableSet_eq_fun ((ha s.1 s.2 k).mul (hb' n)) ((ha' n).mul (hb s.1 s.2 k))

end Smul

open Dynamics Moduli Thm18 StratumInputs StratumCharts StratumDisc2 GeomCoords CanonData Meas77
open Stage717 LabelNullMeas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

section Theta

variable {Ω M : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [TopologicalSpace M]
  [MeasurableSpace M]
  [StandardBorelSpace M] {k w : ℕ}

/-- the enlarged centered measures of a measurable leaf family are a measurable family of measures
(from the proof of `ThetaMeas.measurable_integral_theta77`) -/
theorem measurable_theta77 (L : Kernel Ω M) [IsSFiniteKernel L]
    (Ψ : Ω → (ℝ × ℝ × (Fin k → ℝ)) × (Fin w → ℝ) → M)
    (hΨ : Measurable fun p : Ω × ((ℝ × ℝ × (Fin k → ℝ)) × (Fin w → ℝ)) => Ψ p.1 p.2)
    (hinj : ∀ q, Function.Injective (Ψ q)) {φ : (Fin w → ℝ) → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable fun q => theta77 φ (Ψ q) (L q) := by
  classical
  have hΞm : Measurable fun q => extract φ ((L q).comap (Ψ q)) :=
    (ThetaMeas.measurable_extract hφ).comp (ThetaMeas.measurable_comap_family L Ψ hΨ hinj)
  have hGm : MeasurableSet {q | IsFiniteMeasureOnCompacts (extract φ ((L q).comap (Ψ q)))} := by
    have : {q | IsFiniteMeasureOnCompacts (extract φ ((L q).comap (Ψ q)))} =
        ⋂ n : ℕ, {q | extract φ ((L q).comap (Ψ q)) (Metric.closedBall 0 n) < ∞} := by
      ext q
      simp only [mem_ofPred_eq, mem_iInter, ThetaMeas.isFiniteMeasureOnCompacts_iff_ball]
    rw [this]
    exact MeasurableSet.iInter fun n => measurableSet_lt
      ((Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp hΞm)
        measurable_const
  have he : (fun q => theta77 φ (Ψ q) (L q)) =
      {q | IsFiniteMeasureOnCompacts (extract φ ((L q).comap (Ψ q)))}.piecewise
        (fun q => extract φ ((L q).comap (Ψ q))) fun _ => 0 := by
    funext q
    unfold theta77 Set.piecewise
    rfl
  rw [he]
  exact Measurable.piecewise hGm hΞm measurable_const

/-- **formula (7.7) is a measurable condition on the centre** -/
theorem measurableSet_f77 (L : Kernel Ω M) [IsSFiniteKernel L]
    (Ψ : Ω → (ℝ × ℝ × (Fin k → ℝ)) × (Fin w → ℝ) → M)
    (hΨ : Measurable fun p : Ω × ((ℝ × ℝ × (Fin k → ℝ)) × (Fin w → ℝ)) => Ψ p.1 p.2)
    (hinj : ∀ q, Function.Injective (Ψ q)) {φ : (Fin w → ℝ) → ℝ≥0∞} (hφ : Measurable φ) :
    MeasurableSet {q | ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      L q = c • ((theta77 φ (Ψ q) (L q)).prod (volume : Measure (Fin w → ℝ))).map (Ψ q)} := by
  have hΨq : ∀ q, MeasurableEmbedding (Ψ q) := fun q =>
    (hΨ.comp measurable_prodMk_left).measurableEmbedding (hinj q)
  have hΘ := measurable_theta77 L Ψ hΨ hinj hφ
  have hcm := ThetaMeas.measurable_comap_family L Ψ hΨ hinj
  -- the leaf lives on the image of the chart
  have hR : MeasurableSet {q | L q (range (Ψ q))ᶜ = 0} := by
    have hΦm : Measurable fun p : Ω × ((ℝ × ℝ × (Fin k → ℝ)) × (Fin w → ℝ)) => (p.1, Ψ p.1 p.2) :=
      measurable_fst.prodMk hΨ
    have hΦi : Function.Injective
        fun p : Ω × ((ℝ × ℝ × (Fin k → ℝ)) × (Fin w → ℝ)) => (p.1, Ψ p.1 p.2) := by
      rintro ⟨q, z⟩ ⟨q', z'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [hinj q h2]
    have h1 := (hΦm.measurableEmbedding hΦi).measurableSet_range.compl
    have h2 := Kernel.measurable_kernel_prodMk_left (κ := L) h1
    have h3 : ∀ q, Prod.mk q ⁻¹' (range fun p : Ω × ((ℝ × ℝ × (Fin k → ℝ)) × (Fin w → ℝ)) =>
        (p.1, Ψ p.1 p.2))ᶜ = (range (Ψ q))ᶜ := by
      intro q
      ext x
      simp only [mem_preimage, mem_compl_iff, mem_range, Prod.mk.injEq, not_iff_not]
      constructor
      · rintro ⟨⟨q', z⟩, rfl, h⟩; exact ⟨z, h⟩
      · rintro ⟨z, h⟩; exact ⟨(q, z), rfl, h⟩
    simp_rw [h3] at h2
    exact h2 (measurableSet_singleton 0)
  have he : {q | ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      L q = c • ((theta77 φ (Ψ q) (L q)).prod (volume : Measure (Fin w → ℝ))).map (Ψ q)} =
      {q | L q (range (Ψ q))ᶜ = 0} ∩ {q | ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ (L q).comap (Ψ q) =
        c • ((theta77 φ (Ψ q) (L q)).prod (volume : Measure (Fin w → ℝ)))} := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨c, hc, h⟩
      refine ⟨?_, c, hc, ?_⟩
      · rw [h, smul_apply, (hΨq q).map_apply]
        simp
      · conv_lhs => rw [h]
        rw [← Measure.map_smul _ (hΨq q).measurable.aemeasurable, (hΨq q).comap_map]
    · rintro ⟨h1, c, hc, h⟩
      refine ⟨c, hc, ?_⟩
      rw [← Measure.map_smul _ (hΨq q).measurable.aemeasurable, ← h, (hΨq q).map_comap]
      exact (Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 h1 |>.mono
        fun x hx => not_not.1 hx)).symm
  rw [he]
  refine hR.inter ?_
  -- rectangles
  set C₁ := piBasis (ℝ × ℝ × (Fin k → ℝ))
  set C₂ := piBasis (Fin w → ℝ)
  have s1 : IsCountablySpanning C₁ := ⟨fun _ => univ, fun _ => univ_mem_piBasis _, iUnion_const _⟩
  have s2 : IsCountablySpanning C₂ := ⟨fun _ => univ, fun _ => univ_mem_piBasis _, iUnion_const _⟩
  have hprod : ∀ q (U : Set (ℝ × ℝ × (Fin k → ℝ))) (V : Set (Fin w → ℝ)),
      (theta77 φ (Ψ q) (L q)).prod (volume : Measure (Fin w → ℝ)) (U ×ˢ V) =
        theta77 φ (Ψ q) (L q) U * volume V := fun q U V => Measure.prod_prod _ _
  have hB1 : ∀ n : ℕ, MeasurableSet (Metric.closedBall (0 : ℝ × ℝ × (Fin k → ℝ)) n) := fun n =>
    Metric.isClosed_closedBall.measurableSet
  have hB2 : ∀ n : ℕ, MeasurableSet (Metric.closedBall (0 : Fin w → ℝ) n) := fun n =>
    Metric.isClosed_closedBall.measurableSet
  refine measurableSet_smul_eq (C := image2 (· ×ˢ ·) C₁ C₂)
    (B := fun n : ℕ => Metric.closedBall (0 : ℝ × ℝ × (Fin k → ℝ)) n ×ˢ
      Metric.closedBall (0 : Fin w → ℝ) n)
    ((countable_piBasis _).image2 (countable_piBasis _) _)
    ((isPiSystem_piBasis _).prod (isPiSystem_piBasis _)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← generateFrom_prod_eq s1 s2, ← measurableSpace_eq_generateFrom_piBasis,
      ← measurableSpace_eq_generateFrom_piBasis]
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (max ‖z.1‖ ‖z.2‖)
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]; exact (le_max_left _ _).trans hn
    · rw [mem_closedBall_zero_iff]; exact (le_max_right _ _).trans hn
  · rintro _ ⟨U, hU, V, hV, rfl⟩ n
    exact (Measure.measurable_coe (((isOpen_of_mem_piBasis _ hU).measurableSet.prod
      (isOpen_of_mem_piBasis _ hV).measurableSet).inter ((hB1 n).prod (hB2 n)))).comp hcm
  · rintro _ ⟨U, hU, V, hV, rfl⟩ n
    simp only [prod_inter_prod, hprod]
    exact ((Measure.measurable_coe ((isOpen_of_mem_piBasis _ hU).measurableSet.inter
      (hB1 n))).comp hΘ).mul_const _
  · intro n
    exact (Measure.measurable_coe ((hB1 n).prod (hB2 n))).comp hcm
  · intro n
    simp only [hprod]
    exact ((Measure.measurable_coe (hB1 n)).comp hΘ).mul_const _
  · intro q n
    simp only [hprod]
    exact ENNReal.mul_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
      (isCompact_closedBall _ _).measure_lt_top.ne

end Theta

section Centre

variable {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞}

/-- **the genuine centres with nonzero rays** (tex 2675–2705, 3359–3364) -/
def cenSet (P : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (lc : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt) :
    Set I.G.Mt :=
  {q | Sat10Geom.CenterOK Pf P.D lab φ lc q ∧
    theta77 φ (PsiCL P.D lab q) (lc (lab (I.G.pr q)) (qcP Pf q)) ≠ 0}

/-- the condition of `SlicePL.GoodF` on the projections is measurable -/
lemma measurableSet_frame (P : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    (hlab : Measurable lab) (hPm : Measurable Pf) :
    MeasurableSet {q : I.G.Mt | Pf (Z0 I q) = (P.D (lab (I.G.pr q))).Mm (Z0 I q)} := by
  have h1 : Measurable fun q : I.G.Mt => Pf (Z0 I q) := hPm.comp measurable_Z0
  have h3 : Measurable fun q : I.G.Mt => (lab (I.G.pr q), Z0 I q) :=
    (hlab.comp I.G.pr_cont.measurable).prodMk measurable_Z0
  have h2 := P.measurable_Mm.comp h3
  simp only [Function.comp_def] at h2
  have h1' : ∀ i j, Measurable fun q : I.G.Mt => Pf (Z0 I q) i j := fun i j =>
    measurable_pi_iff.1 (measurable_pi_iff.1 h1 i) j
  have h2' : ∀ i j, Measurable fun q : I.G.Mt => (P.D (lab (I.G.pr q))).Mm (Z0 I q) i j :=
    fun i j => measurable_pi_iff.1 (measurable_pi_iff.1 h2 i) j
  have he : {q : I.G.Mt | Pf (Z0 I q) = (P.D (lab (I.G.pr q))).Mm (Z0 I q)} =
      ⋂ i, ⋂ j, {q | Pf (Z0 I q) i j = (P.D (lab (I.G.pr q))).Mm (Z0 I q) i j} := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i j => by rw [h], fun h => Matrix.ext h⟩
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    measurableSet_eq_fun (h1' i j) (h2' i j)

set_option maxHeartbeats 400000 in
/-- the genuine centres with nonzero rays form a Borel set -/
theorem measurableSet_cenSet (P : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    (I7 : Sec7Inputs I.G) (GD : GeomData I) (hlab : Measurable lab) (hPm : Measurable Pf)
    (hφ : Measurable φ) :
    haveI := countablyGenerated_idx GD; haveI := measurableEq_idx GD
    MeasurableSet (cenSet P Pf lab φ (lcJ I I7 (measurable_qcP hPm))) := by
  have := countablyGenerated_idx GD
  have := measurableEq_idx GD
  have := I7.standardBorel
  have := GD.stdCmp
  have hqm := measurable_qcP hPm
  have hgl : Measurable fun q : I.G.Mt => (lab (I.G.pr q), q) :=
    (hlab.comp I.G.pr_cont.measurable).prodMk measurable_id
  have hNm : MeasurableSet {q : I.G.Mt | NFrame (P.D (lab (I.G.pr q))) q} :=
    (Sat13Disc.measurableSet_nframe_param P).preimage hgl
  by_cases hne : ∃ q₀, NFrame (P.D (lab (I.G.pr q₀))) q₀
  swap
  · have h0 : cenSet P Pf lab φ (lcJ I I7 hqm) = ∅ :=
      eq_empty_of_forall_notMem fun q hq => hne ⟨q, hq.1.frame.1⟩
    rw [h0]
    exact MeasurableSet.empty
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨Ψ, hΨm, hΨi, hΨe⟩ := exists_PsiV P GD hlab hq₀
  have := isSFiniteKernel_lcJK I7 hqm
  have hgm : Measurable fun q : I.G.Mt => (lab (I.G.pr q), qcP Pf q) :=
    (hlab.comp I.G.pr_cont.measurable).prodMk hqm
  have hap : ∀ q, (lcJK I I7 hqm).comap _ hgm q = lcJ I I7 hqm (lab (I.G.pr q)) (qcP Pf q) :=
    fun q => Kernel.comap_apply _ hgm q
  have h1 := measurableSet_f77 ((lcJK I I7 hqm).comap _ hgm) Ψ hΨm hΨi hφ
  have h2 := measurable_theta77 ((lcJK I I7 hqm).comap _ hgm) Ψ hΨm hΨi hφ
  simp only [hap] at h1 h2
  have h3 : MeasurableSet {q | theta77 φ (Ψ q) (lcJ I I7 hqm (lab (I.G.pr q)) (qcP Pf q)) univ ≠
      0} := ((Measure.measurable_coe MeasurableSet.univ).comp h2) (measurableSet_singleton 0).compl
  have h4 : MeasurableSet {q : I.G.Mt | Pf (Z0 I q) = (P.D (lab (I.G.pr q))).Mm (Z0 I q)} :=
    measurableSet_frame P hlab hPm
  have h5 : cenSet P Pf lab φ (lcJ I I7 hqm) =
      ({q : I.G.Mt | NFrame (P.D (lab (I.G.pr q))) q} ∩
        {q : I.G.Mt | Pf (Z0 I q) = (P.D (lab (I.G.pr q))).Mm (Z0 I q)}) ∩
      ({q | ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ lcJ I I7 hqm (lab (I.G.pr q)) (qcP Pf q) =
        c • ((theta77 φ (Ψ q) (lcJ I I7 hqm (lab (I.G.pr q)) (qcP Pf q))).prod
          (volume : Measure (Fin (dw + 1) → ℝ))).map (Ψ q)} ∩
        {q | theta77 φ (Ψ q) (lcJ I I7 hqm (lab (I.G.pr q)) (qcP Pf q)) univ ≠ 0}) := by
    ext q
    constructor
    · rintro ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
      rw [hΨe q a1] at a3 a4
      exact ⟨⟨a1, a2⟩, a3, fun h => a4 (Measure.measure_univ_eq_zero.1 h)⟩
    · rintro ⟨⟨a1, a2⟩, a3, a4⟩
      refine ⟨⟨⟨a1, a2⟩, ?_⟩, ?_⟩
      · rw [hΨe q a1]; exact a3
      · rw [hΨe q a1]; exact fun h => a4 (Measure.measure_univ_eq_zero.2 h)
  rw [h5]
  exact (hNm.inter h4).inter (h1.inter h3)

/-- almost every centre of almost every label is genuine **with nonzero rays**: a leaf measure is
nonzero at almost every centre, and it is the image of the ray by (7.7) -/
theorem ae_cenSet (P : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    (I7 : Sec7Inputs I.G) (GD : GeomData I) (hPm : Measurable Pf) {ν : Measure (unitAreaLocus A)}
    (hL : LabelData ν lab) {S : Set (Measure (unitAreaLocus A))}
    (hP : ∀ᵐ x ∂ν, IsProbabilityMeasure (lab x)) :
    haveI := countablyGenerated_idx GD; haveI := measurableEq_idx GD
    (∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)),
      Sat10Geom.CenterOK Pf P.D lab φ (lcJ I I7 (measurable_qcP hPm)) q) →
    ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)),
      q ∈ cenSet P Pf lab φ (lcJ I I7 (measurable_qcP hPm)) := by
  have := countablyGenerated_idx GD
  have := measurableEq_idx GD
  intro h
  filter_upwards [h, hP, hL.atom] with z h1 h2 h3 hz
  filter_upwards [h1 hz, CaseMeas.ae_leaf_ne_zero
    (isFiberDisintegration_lcJ I7 (measurable_qcP hPm) (lab z)), ae_lift_lab_eq I.G lab h3]
    with q a1 a2 a3
  refine ⟨a1, fun h0 => a2 ?_⟩
  obtain ⟨c, -, hc⟩ := a1.f77
  rw [h0, Measure.zero_prod, Measure.map_zero, smul_zero, a3] at hc
  exact hc

end Centre

end Sat16Disc
end RationalBilliards
