/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PartnerMapExpansion

/-!
# A source and its corrected partner have the same ergodic label

Paper, tex 2280–2305 (Lemma 7.4: the cube coordinate is uniform), 2320–2324 ("paired points have
the same label"), 2897–2905, 3684–3689, 4281–4291.

The kernel of a patch pairs labels with the same code of the ergodic measure.  That the partner
*point*
carries that measure is a statement at almost every cube coordinate: a label determines the measure
of
almost every point of its cube, not of every one.  The coordinate of the source is uniform given its
label, the corrected partner expands on the cube (Lemma 8.5), hence almost every partner is read
with
the partner label.

* `ae_sat`: for almost every label of a patch, almost every point of its cube is read with that
  label;
* `ae_srcX`: from "almost every pair of labels, almost every coordinate" to almost every source;
* `lbl_outP`: the ergodic measure of a point that is read with a label.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat17Mix

open StageChartsV2 LabelMeas MixedCase Dynamics Moduli StratumCharts StageCodingV3 StratumDisc
  StratumDisc2 Thm18 Thm18.StratumInputs PatchCharts Sat9Mix Sat10Mix Sat11Mix Sat14Mix Sat10Inc
  GeomAtlas GeomCoords CoordData GeomCharts Sat10Inc.EnlIn Sat15Com Sat15Mix StageIncV3
  DiscreteAssembly MixedAssembly Sat11Com Sat15Disc Sat10Len CaseQFree Sat12Rel
  StageTestsV4 Sat13Disc Sat14Disc Sat14Com Sat9Box ChartRestStage StageMixedV7 StratumSkel
  Sat16Com
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {p : ℕ}

section Read

variable {G : Cover (g := g) (κ := κ) μ} {𝒱 : Type} [MeasurableSpace 𝒱] [StandardBorelSpace 𝒱] {q : ℕ}
  (R : CubeRead G 𝒱 q) {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]

lemma lawP_eq_map {Ap : Set 𝒱} (hAm : MeasurableSet Ap) {Gd : Set (unitAreaLocus A)}
    (hGd : MeasurableSet Gd) (j : ℕ) :
    lawP R ν (lab := lab) S Ap Gd j = ((stageMeas ν lab S).restrict
      (rdP R Ap j ⁻¹' outP R Ap Gd j)).map fun ω => (rdP R Ap j ω).1 := by
  have hι := measurable_rdP R hAm j
  have hO := measurableSet_outP R hAm hGd j
  rw [lawP, outerLaw, Measure.restrict_map hι hO, Measure.fst, Measure.map_map measurable_fst hι]
  rfl

/-- **for almost every label of a patch, almost every point of its cube is read with that label** -/
theorem ae_sat {Ap : Set 𝒱} (hAm : MeasurableSet Ap) {Gd : Set (unitAreaLocus A)}
    (hGd : MeasurableSet Gd) {j : ℕ}
    (hf : FlatLaw ((stageMeas ν lab S).restrict (rdP R Ap j ⁻¹' outP R Ap Gd j))
      (fun ω => (rdP R Ap j ω).1) (fun ω => (rdP R Ap j ω).2)) :
    ∀ᵐ v ∂(lawP R ν (lab := lab) S Ap Gd j),
      volume (Icc (0 : Fin q → ℝ) 1 ∩ {z | (v, z) ∉ outP R Ap Gd j}) = 0 := by
  have hι := measurable_rdP R hAm j
  have hO := measurableSet_outP R hAm hGd j
  rw [lawP_eq_map R hAm hGd]
  exact hf.saturation (measurable_fst.comp hι) (measurable_snd.comp hι) hO
    (ae_restrict_mem (hι hO))

/-- **from almost every pair of labels and almost every cube coordinate to almost every source** -/
theorem ae_srcX {Ap : Set 𝒱} (hAm : MeasurableSet Ap) {Gd : Set (unitAreaLocus A)}
    (hGd : MeasurableSet Gd) {j : ℕ}
    (hf : FlatLaw ((stageMeas ν lab S).restrict (rdP R Ap j ⁻¹' outP R Ap Gd j))
      (fun ω => (rdP R Ap j ω).1) (fun ω => (rdP R Ap j ω).2))
    (k : Kernel (ℕ × 𝒱) (ℕ × 𝒱)) [IsMarkovKernel k]
    {M : Set (((ℕ × 𝒱) × (Fin q → ℝ)) × (ℕ × 𝒱))} (hM : MeasurableSet M)
    (h : ∀ᵐ y ∂(lawP R ν (lab := lab) S Ap Gd j ⊗ₘ k),
      ∀ᵐ x ∂(volume.restrict (Icc (0 : Fin q → ℝ) 1)), ((y.1, x), y.2) ∈ M) :
    ∀ᵐ ω ∂(stageMeas ν lab S), rdP R Ap j ω ∈ outP R Ap Gd j →
      ∀ᵐ b ∂(k (rdP R Ap j ω).1), (rdP R Ap j ω, b) ∈ M := by
  have hι := measurable_rdP R hAm j
  have hO := measurableSet_outP R hAm hGd j
  have h1 := Measure.ae_ae_of_ae_compProd h
  have h2 : ∀ᵐ v ∂(lawP R ν (lab := lab) S Ap Gd j),
      ∀ᵐ x ∂(volume.restrict (Icc (0 : Fin q → ℝ) 1)), ∀ᵐ b ∂(k v), ((v, x), b) ∈ M := by
    filter_upwards [h1] with v hv
    refine (Measure.ae_ae_comm (p := fun (b : ℕ × 𝒱) (x : Fin q → ℝ) => ((v, x), b) ∈ M) ?_).1 hv
    exact ((measurable_const.prodMk measurable_snd).prodMk measurable_fst) hM
  set k' : Kernel ((ℕ × 𝒱) × (Fin q → ℝ)) (ℕ × 𝒱) := k.comap Prod.fst measurable_fst with hk'
  have hP : MeasurableSet {y : (ℕ × 𝒱) × (Fin q → ℝ) | ∀ᵐ b ∂(k y.1), (y, b) ∈ M} := by
    have h3 : Measurable fun y => k' y (Prod.mk y ⁻¹' Mᶜ) :=
      Kernel.measurable_kernel_prodMk_left hM.compl
    exact h3 (measurableSet_singleton 0)
  have h4 : ∀ᵐ y ∂((lawP R ν (lab := lab) S Ap Gd j).prod
      (volume.restrict (Icc (0 : Fin q → ℝ) 1))), ∀ᵐ b ∂(k y.1), (y, b) ∈ M :=
    (Measure.ae_prod_iff_ae_ae hP).2 h2
  have h5 : ((stageMeas ν lab S).restrict (rdP R Ap j ⁻¹' outP R Ap Gd j)).map
      (fun ω => ((rdP R Ap j ω).1, (rdP R Ap j ω).2)) = (lawP R ν (lab := lab) S Ap Gd j).prod
      (volume.restrict (Icc (0 : Fin q → ℝ) 1)) := by
    rw [lawP_eq_map R hAm hGd]; exact hf
  rw [← h5] at h4
  exact (ae_restrict_iff' (hι hO)).1 (ae_of_ae_map (f := fun ω => rdP R Ap j ω) hι.aemeasurable h4)

end Read

section Lbl

variable {I : StratumInputs 𝔐 μ}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {D : AtlasData I.G lab Wst p}
  {GD : GeomData I}
  {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {Lq : ℝ} {hLq : 0 < Lq}
  {ν : Measure (unitAreaLocus A)}
  {S : Set (Measure (unitAreaLocus A))} {Gd : Set (unitAreaLocus A)} {top : Prop}

/-- the measure of a good source is a probability measure -/
lemma prob_src {ω : unitAreaLocus A}
    (h : ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) top Wst lab 0) : IsProbabilityMeasure (lab ω) := by
  have := h.2.2.1
  rw [show I.G.pr (secAtJ I.G 0 ω) = SL2.aSL (-((0 : ℕ) : ℝ)) • ω from
    I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 h.1.1)] at this
  exact ⟨by simpa [SL2.aSL_zero] using this⟩

set_option maxHeartbeats 800000 in
/-- **the measure of a point that is read with a label** (tex 2281, 4281–4283): it is the measure of
the label, transported -/
theorem lbl_outP (H : StageSrc D GD D.hlab Pc lq hlq Bq top ν S Gd) (hp : p = dw + 1)
    {Ap : Set (ELab I p)} (hfull : Ap ⊆ (RdE D GD D.hlab Pc hlq Bq hLq).full) {j : ℕ}
    {y : (ℕ × ELab I p) × (Fin (p + 1) → ℝ)}
    (hy : y ∈ outP (RdE D GD D.hlab Pc hlq Bq hLq) Ap (GdV D Gd) j) :
    D.lbl (alC (D := D) y.1.2) = bwd j (lab (zrP (RdE D GD D.hlab Pc hlq Bq hLq) j y)) ∧
      IsProbabilityMeasure (lab (zrP (RdE D GD D.hlab Pc hlq Bq hLq) j y)) := by
  set ω := zrP (RdE D GD D.hlab Pc hlq Bq hLq) j y with hω
  have hr := (read_outP hfull hy).2
  have hG : ω ∈ GdV D Gd := hy.2.2.1
  have hs := H.hGd2 ω hG.1
  have i0 : IsProbabilityMeasure (lab ω) := prob_src (hs 0)
  refine ⟨?_, i0⟩
  have hS := sameEnl_src (D := D) (Wf := fun _ => ⊤) (hme := measurable_eMix GD D.hlab Pc
    (DmL Pc.D lq hlq Bq) hlq) (hL := hLq) (hs j) hp
  have h1 : D.lbl (alC (D := D) ((RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j ω)).1) =
      D.lbl (PlaqueAtlasT.earlyPt (atl D fun _ => ⊤) j ω).1.2 := hS.hlbl
  rw [hr] at h1
  refine h1.trans ?_
  have hu : lab (I.G.pr (secAtJ I.G j ω)) univ = 1 := (hs j).2.2.1
  have e0 : I.G.pr (secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω :=
    I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 (hs j).1.1)
  rw [early_eq (hs j).1]
  refine (D.lbl_codeOf (hs j).1.2).trans ?_
  refine (congrArg lab e0).trans ?_
  rw [e0] at hu
  have i1 : IsProbabilityMeasure (lab (SL2.aSL (-(j : ℝ)) • ω)) := ⟨hu⟩
  have i2 : IsProbabilityMeasure (bwd j (lab ω)) :=
    ⟨by rw [bwd, Measure.map_apply (measurable_aSL j) MeasurableSet.univ, preimage_univ,
      i0.measure_univ]⟩
  have h13 := congrArg D.LC.dec (hG.2 j)
  rwa [D.LC.dec_code _ i1, D.LC.dec_code _ i2] at h13

/-- the transport of measures is injective -/
lemma bwd_inj {j : ℕ} {η η' : Measure (unitAreaLocus A)} (h : bwd j η = bwd j η') : η = η' := by
  have h16 : ∀ η : Measure (unitAreaLocus A),
      (bwd j η).map (fun y => SL2.aSL (j : ℝ) • y) = η := fun η => by
    rw [bwd, Measure.map_map (continuous_const_smul _).measurable
      (continuous_const_smul _).measurable]
    convert Measure.map_id using 2
    funext x
    simp [smul_smul, SL2.aSL_mul, SL2.aSL_zero]
  rw [← h16 η, h, h16 η']

end Lbl

end Sat17Mix
end RationalBilliards
