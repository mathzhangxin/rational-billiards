/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.CasesIndependentOfChoices
import RationalBilliards.Sec07_Leaves.GeometricData

/-!
# Canonical data: one jointly measurable disintegration, `hΘm`, data read through `cn`

Tex line numbers refer to an earlier manuscript snapshot, not included here.

This file supplies the canonical replacement and the measure-theoretic tools for component-level
data.

* §1 `JointDis` (abstract): **a parametric disintegration**.  For a measurable family `λ ↦ M λ`
  of measures on a standard Borel `X`, a measurable `π : X → B` (`B` countably generated, with
  measurable diagonal) and a weight `0 < w < ∞`, Mathlib's conditional kernel of the normalized
  weighted graph measures (`Kernel.condKernel`) gives leaves `leafK (λ, b)` jointly measurable in
  `(λ, b)` (an s-finite kernel) which disintegrate `M λ` over `π` for *every* `λ` with
  `∫ w dM λ < ∞` (`isFiberDisintegration_leafK`).  Joint fiber averages `avgJ` and
  **`ae_eq_avgJ`**: a function constant on the fibers over a conull set is a.e. its average read
  at the fiber.  (No coding of the labels is needed: `Kernel.condKernel` accepts any parameter
  space once `B` is countably generated.)
* §2 the counting lift `η ↦ lift η` is measurable (`measurable_lift`); the weight `wJ`
  (`2^{-(n+1)}` on the disjointed injective patches) has `∫ wJ d(lift η) ≤ η(univ)`.
* §3 **`lcJ`**: the joint leaves of the counting lifts over `qc`; `isFiberDisintegration_lcJ` (every
  finite label), `measurable_lcJ` (joint), **`ae_lcJ_eq_smul_lcOf`** (agreement with `lcOf` up to a
  positive finite factor, uniqueness of disintegrations `CaseMeas.ae_eq_smul_pos`).
* §6 `ThetaMeas` (abstract): **`measurable_integral_theta77`**: for an s-finite kernel of leaves
  and coordinates `Ψ` jointly measurable with injective slices, `q ↦ ∫ f dΘ_q` is measurable
  (Lusin–Souslin for `(q, z) ↦ (q, Ψ q z)`).
-/

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace JointDis

set_option linter.unusedSectionVars false

variable {Λ X B : Type*} [MeasurableSpace Λ] [MeasurableSpace X] [MeasurableSpace B]

/-- the total weight `∫ w dM λ` -/
noncomputable def cw (M : Λ → Measure X) (w : X → ℝ≥0∞) (l : Λ) : ℝ≥0∞ := ∫⁻ x, w x ∂(M l)

lemma measurable_cw {M : Λ → Measure X} (hM : Measurable M) {w : X → ℝ≥0∞} (hw : Measurable w) :
    Measurable (cw M w) :=
  (Measure.measurable_lintegral hw).comp hM

/-- the normalized weighted graph measure `(cw λ)⁻¹ (π, id)_*(w M λ)` -/
noncomputable def gr (M : Λ → Measure X) (w : X → ℝ≥0∞) (π : X → B) (l : Λ) :
    Measure (B × X) :=
  (cw M w l)⁻¹ • ((M l).withDensity w).map fun x => (π x, x)

lemma gr_apply {M : Λ → Measure X} {w : X → ℝ≥0∞} {π : X → B}
    (hπ : Measurable π) (l : Λ) {E : Set (B × X)} (hE : MeasurableSet E) :
    gr M w π l E = (cw M w l)⁻¹ * ∫⁻ x, ((fun x => (π x, x)) ⁻¹' E).indicator w x ∂(M l) := by
  have hg : Measurable fun x => (π x, x) := hπ.prodMk measurable_id
  rw [gr, smul_apply, Measure.map_apply hg hE, withDensity_apply _ (hg hE),
    lintegral_indicator (hg hE), smul_eq_mul]

lemma measurable_gr {M : Λ → Measure X} (hM : Measurable M) {w : X → ℝ≥0∞} (hw : Measurable w)
    {π : X → B} (hπ : Measurable π) : Measurable (gr M w π) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have hg : Measurable fun x => (π x, x) := hπ.prodMk measurable_id
  simp_rw [gr_apply hπ _ hE]
  exact (measurable_cw hM hw).inv.mul
    ((Measure.measurable_lintegral (hw.indicator (hg hE))).comp hM)

lemma gr_univ_le {M : Λ → Measure X} {w : X → ℝ≥0∞} {π : X → B}
    (hπ : Measurable π) (l : Λ) : gr M w π l univ ≤ 1 := by
  rw [gr_apply hπ l MeasurableSet.univ, preimage_univ, indicator_univ]
  change (cw M w l)⁻¹ * cw M w l ≤ 1
  rcases eq_or_ne (cw M w l) 0 with h | h
  · simp [h]
  rcases eq_or_ne (cw M w l) ∞ with h' | h'
  · simp [h']
  rw [ENNReal.inv_mul_cancel h h']

/-- the kernel of normalized weighted graph measures -/
noncomputable def grK {M : Λ → Measure X} (hM : Measurable M) {w : X → ℝ≥0∞}
    (hw : Measurable w) {π : X → B} (hπ : Measurable π) : Kernel Λ (B × X) :=
  ⟨gr M w π, measurable_gr hM hw hπ⟩

instance {M : Λ → Measure X} (hM : Measurable M) {w : X → ℝ≥0∞}
    (hw : Measurable w) {π : X → B} (hπ : Measurable π) : IsFiniteKernel (grK hM hw hπ) :=
  ⟨⟨1, ENNReal.one_lt_top, fun l => gr_univ_le hπ l⟩⟩

section Cond

variable [StandardBorelSpace X] [Nonempty X] [MeasurableSpace.CountablyGenerated B]
  [MeasurableEq B] {M : Λ → Measure X} (hM : Measurable M) {w : X → ℝ≥0∞} (hw : Measurable w)
  {π : X → B} (hπ : Measurable π)

/-- the conditional kernel of the normalized weighted graph measures (Mathlib `condKernel`,
`X` standard Borel, `B` countably generated) -/
noncomputable def cK : Kernel (Λ × B) X := Kernel.condKernel (grK hM hw hπ)

instance : IsMarkovKernel (cK hM hw hπ) := by unfold cK; infer_instance

instance : (grK hM hw hπ).IsCondKernel (cK hM hw hπ) := by unfold cK; infer_instance

include hπ in
lemma measurableSet_offFiber : MeasurableSet {z : (Λ × B) × X | π z.2 ≠ z.1.2} :=
  (measurableSet_eq_fun (hπ.comp measurable_snd) (measurable_snd.comp measurable_fst)).compl

/-- the bad parameters: the conditional measure is not carried by the fiber -/
def badSet : Set (Λ × B) := {p | cK hM hw hπ p {x | π x ≠ p.2} ≠ 0}

lemma measurableSet_badSet : MeasurableSet (badSet hM hw hπ) := by
  have h := Kernel.measurable_kernel_prodMk_left (κ := cK hM hw hπ)
    (measurableSet_offFiber (Λ := Λ) hπ)
  exact h (measurableSet_singleton 0).compl

open Classical in
/-- **the joint leaf kernel**: `w⁻¹` times the conditional kernel, and `0` on the bad
parameters -/
noncomputable def leafK : Kernel (Λ × B) X :=
  Kernel.piecewise (measurableSet_badSet hM hw hπ) 0
    (Kernel.withDensity (cK hM hw hπ) fun _ x => (w x)⁻¹)

include hw in
lemma measurable_winv : Measurable (Function.uncurry fun (_ : Λ × B) (x : X) => (w x)⁻¹) :=
  hw.inv.comp measurable_snd

lemma isSFiniteKernel_leafK (hw0 : ∀ x, w x ≠ 0) : IsSFiniteKernel (leafK hM hw hπ) := by
  have : IsSFiniteKernel (Kernel.withDensity (cK hM hw hπ) fun _ x => (w x)⁻¹) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ x => ENNReal.inv_ne_top.2 (hw0 x)
  unfold leafK
  infer_instance

lemma leafK_apply_of_not_bad {p : Λ × B} (hp : p ∉ badSet hM hw hπ) :
    leafK hM hw hπ p = (cK hM hw hπ p).withDensity fun x => (w x)⁻¹ := by
  classical
  rw [leafK, Kernel.piecewise_apply, Kernel.withDensity_apply _ (measurable_winv hw)]
  simp only [hp, ↓reduceIte]

lemma leafK_apply_of_bad {p : Λ × B} (hp : p ∈ badSet hM hw hπ) : leafK hM hw hπ p = 0 := by
  classical
  rw [leafK, Kernel.piecewise_apply]
  simp [hp]

/-- the transverse measure of the joint disintegration at the parameter `λ` -/
noncomputable def betaJ (l : Λ) : Measure B := cw M w l • (grK hM hw hπ).fst l

/-- **The joint disintegration**: for every parameter `λ` with `∫ w dM λ < ∞`
(`0 < w < ∞`), the leaves `b ↦ leafK (λ, b)` disintegrate `M λ` over `π`. -/
theorem isFiberDisintegration_leafK (hw0 : ∀ x, w x ≠ 0) (hwt : ∀ x, w x ≠ ∞) (l : Λ)
    (hl : cw M w l ≠ ∞) :
    IsFiberDisintegration (M l) π (betaJ hM hw hπ l) fun b => leafK hM hw hπ (l, b) := by
  have := isSFiniteKernel_leafK hM hw hπ hw0
  refine ⟨hπ, fun E hE => ?_, fun E hE => ?_, fun b A hA hb => ?_⟩
  · exact (Kernel.measurable_coe _ hE).comp measurable_prodMk_left
  · set c := cw M w l with hc
    have hg : Measurable fun x => (π x, x) := hπ.prodMk measurable_id
    rcases eq_or_ne c 0 with hc0 | hc0
    · -- `M λ = 0`
      have hM0 : M l = 0 := by
        have h1 : ∀ᵐ x ∂(M l), w x = 0 := (lintegral_eq_zero_iff hw).1 hc0
        have h2 : ∀ᵐ x ∂(M l), False := h1.mono fun x hx => hw0 x hx
        exact Measure.measure_univ_eq_zero.1 (by simpa using ae_iff.1 h2)
      rw [hM0, betaJ, ← hc, hc0, zero_smul]
      simp
    -- the off-fiber set is null for the graph measure
    set S : Set (B × X) := {z | π z.2 ≠ z.1} with hS
    have hSm : MeasurableSet S :=
      (measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst).compl
    have hgr0 : gr M w π l S = 0 := by
      rw [gr_apply hπ l hSm]
      have : (fun x => (π x, x)) ⁻¹' S = ∅ := by ext x; simp [hS]
      rw [this, indicator_empty, lintegral_zero, mul_zero]
    have hdis := Kernel.disintegrate (grK hM hw hπ) (cK hM hw hπ)
    have hgrl : gr M w π l = ((grK hM hw hπ).fst ⊗ₖ cK hM hw hπ) l := by
      rw [hdis]; rfl
    have hnb : ∀ᵐ b ∂((grK hM hw hπ).fst l), (l, b) ∉ badSet hM hw hπ := by
      rw [hgrl, Kernel.compProd_apply hSm] at hgr0
      have h1 := (lintegral_eq_zero_iff
        ((Kernel.measurable_kernel_prodMk_left
          (measurableSet_offFiber (Λ := Λ) hπ)).comp measurable_prodMk_left)).1 (by
        simpa [hS] using hgr0)
      filter_upwards [h1] with b hb hbad
      exact hbad (by simpa using hb)
    have hwinv : Measurable fun x => (w x)⁻¹ := hw.inv
    have hf : Measurable fun z : B × X => E.indicator (fun x => (w x)⁻¹) z.2 :=
      (hwinv.indicator hE).comp measurable_snd
    calc M l E = ∫⁻ x, w x * E.indicator (fun x => (w x)⁻¹) x ∂(M l) := by
          rw [← lintegral_indicator_one hE]
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ E
          · simp [hx, ENNReal.mul_inv_cancel (hw0 x) (hwt x)]
          · simp [hx]
      _ = ∫⁻ x, E.indicator (fun x => (w x)⁻¹) x ∂((M l).withDensity w) := by
          rw [lintegral_withDensity_eq_lintegral_mul _ hw (hwinv.indicator hE)]
          rfl
      _ = ∫⁻ z, E.indicator (fun x => (w x)⁻¹) z.2 ∂(((M l).withDensity w).map
            fun x => (π x, x)) := by
          rw [lintegral_map hf hg]
      _ = c * ∫⁻ z, E.indicator (fun x => (w x)⁻¹) z.2 ∂(gr M w π l) := by
          rw [gr, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel hc0 hl, one_mul]
      _ = c * ∫⁻ b, ∫⁻ x, E.indicator (fun x => (w x)⁻¹) x ∂(cK hM hw hπ (l, b))
            ∂((grK hM hw hπ).fst l) := by
          rw [hgrl, Kernel.lintegral_compProd _ _ _ hf]
      _ = c * ∫⁻ b, leafK hM hw hπ (l, b) E ∂((grK hM hw hπ).fst l) := by
          congr 1
          refine lintegral_congr_ae ?_
          filter_upwards [hnb] with b hb
          rw [leafK_apply_of_not_bad hM hw hπ hb, withDensity_apply _ hE,
            lintegral_indicator hE]
      _ = ∫⁻ b, leafK hM hw hπ (l, b) E ∂(betaJ hM hw hπ l) := by
          rw [betaJ, lintegral_smul_measure, smul_eq_mul]
  · by_cases hp : (l, b) ∈ badSet hM hw hπ
    · rw [leafK_apply_of_bad hM hw hπ hp]; rfl
    · rw [leafK_apply_of_not_bad hM hw hπ hp]
      refine withDensity_absolutelyContinuous _ _ ?_
      have h0 : cK hM hw hπ (l, b) {x | π x ≠ b} = 0 := by
        by_contra h; exact hp h
      refine measure_mono_null (fun x hx => ?_) h0
      intro hxb
      exact hb (hxb ▸ hx)

lemma cK_eq_withDensity_leafK (hw0 : ∀ x, w x ≠ 0) (hwt : ∀ x, w x ≠ ∞) {p : Λ × B}
    (hp : p ∉ badSet hM hw hπ) : cK hM hw hπ p = (leafK hM hw hπ p).withDensity w := by
  rw [leafK_apply_of_not_bad hM hw hπ hp]
  have hm := withDensity_mul (cK hM hw hπ p) hw.inv hw
  have hinv : (fun x => (w x)⁻¹) = w⁻¹ := rfl
  rw [hinv, ← hm]
  have : (w⁻¹ * w) = 1 := funext fun x => by
    simp [ENNReal.inv_mul_cancel (hw0 x) (hwt x)]
  rw [this, withDensity_one]

/-- **the joint fiber average** of a function `F λ x` (with values in a real Banach space):
its integral against the conditional (probability) kernel at `(λ, b)` -/
noncomputable def avgJ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Λ → X → E) (p : Λ × B) : E :=
  ∫ x, F p.1 x ∂(cK hM hw hπ p)

/-- the joint fiber average is jointly measurable in the parameter and the fiber -/
lemma measurable_avgJ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {F : Λ → X → E}
    (hF : Measurable (Function.uncurry F)) : Measurable (avgJ hM hw hπ F) := by
  have h : MeasureTheory.StronglyMeasurable fun z : (Λ × B) × X => F z.1.1 z.2 :=
    (hF.comp (measurable_fst.fst.prodMk measurable_snd)).stronglyMeasurable
  exact (h.integral_kernel_prod_right' (κ := cK hM hw hπ)).measurable

/-- **A function constant on the fibers of `π` over a conull set is almost everywhere its joint
fiber average read at the fiber**: for a parameter `λ` with `∫ w dM λ < ∞`, if `F λ x = F λ x'`
whenever `x, x'` lie in a measurable `M λ`-conull set `G` and `π x = π x'`, then
`F λ x = avgJ F (λ, π x)` for `M λ`-almost every `x`. -/
theorem ae_eq_avgJ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (hw0 : ∀ x, w x ≠ 0)
    (hwt : ∀ x, w x ≠ ∞) (l : Λ) (hl : cw M w l ≠ ∞) {F : Λ → X → E}
    (hF : Measurable (Function.uncurry F)) {G : Set X} (hG : MeasurableSet G)
    (hG0 : M l Gᶜ = 0) (hc : ∀ x ∈ G, ∀ x' ∈ G, π x = π x' → F l x = F l x') :
    ∀ᵐ x ∂(M l), F l x = avgJ hM hw hπ F (l, π x) := by
  have D := isFiberDisintegration_leafK hM hw hπ hw0 hwt l hl
  have hFl : Measurable (F l) := hF.comp measurable_prodMk_left
  have hA : Measurable fun x => avgJ hM hw hπ F (l, π x) :=
    (measurable_avgJ hM hw hπ hF).comp (measurable_const.prodMk hπ)
  set Bd : Set X := {x | F l x ≠ avgJ hM hw hπ F (l, π x)} with hBd
  have hBdm : MeasurableSet Bd := (measurableSet_eq_fun hFl hA).compl
  -- almost every leaf is carried by `G`
  have hLG : ∀ᵐ b ∂(betaJ hM hw hπ l), leafK hM hw hπ (l, b) Gᶜ = 0 := by
    have h := D.measure_eq _ hG.compl
    rw [hG0] at h
    exact (lintegral_eq_zero_iff (D.measurable_leaf _ hG.compl)).1 h.symm
  have hLB : ∀ᵐ b ∂(betaJ hM hw hπ l), leafK hM hw hπ (l, b) Bd = 0 := by
    filter_upwards [hLG] with b hb
    by_cases hp : (l, b) ∈ badSet hM hw hπ
    · rw [leafK_apply_of_bad hM hw hπ hp]; rfl
    have hfib : cK hM hw hπ (l, b) {x | π x ≠ b} = 0 := by by_contra h; exact hp h
    have hcK := cK_eq_withDensity_leafK hM hw hπ hw0 hwt hp
    have hcG : cK hM hw hπ (l, b) Gᶜ = 0 := by
      rw [hcK]; exact withDensity_absolutelyContinuous _ _ hb
    have hLfib : leafK hM hw hπ (l, b) {x | π x ≠ b} = 0 := by
      rw [leafK_apply_of_not_bad hM hw hπ hp]
      exact withDensity_absolutelyContinuous _ _ hfib
    -- at a point of `G` over `b` the function is the average
    have key : ∀ x ∈ G, π x = b → F l x = avgJ hM hw hπ F (l, b) := by
      intro x hx hxb
      have hae : ∀ᵐ y ∂(cK hM hw hπ (l, b)), F l y = F l x := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hcG,
          measure_eq_zero_iff_ae_notMem.1 hfib] with y hyG hyb
        have hyG' : y ∈ G := by simpa using hyG
        have hyb' : π y = b := by simpa using hyb
        exact hc y hyG' x hx (hyb'.trans hxb.symm)
      have hP : IsProbabilityMeasure (cK hM hw hπ (l, b)) := inferInstance
      show F l x = ∫ y, F l y ∂(cK hM hw hπ (l, b))
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hb,
      measure_eq_zero_iff_ae_notMem.1 hLfib] with x hxG hxb
    have hxG' : x ∈ G := by simpa using hxG
    have hxb' : π x = b := by simpa using hxb
    simp only [hBd, mem_ofPred_eq, not_not]
    rw [hxb']
    exact key x hxG' hxb'
  have h0 : M l Bd = 0 := by
    rw [D.measure_eq _ hBdm]
    exact (lintegral_congr_ae hLB).trans lintegral_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
  simpa [hBd] using hx

end Cond

end JointDis
end RationalBilliards

namespace RationalBilliards
namespace Thm18
namespace CanonData

open Dynamics Moduli JointDis

set_option linter.unusedSectionVars false

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

/-! ## The counting lift as a measurable family; a weight integrable for every finite label -/

/-- the counting lift is a measurable map on the Giry space -/
lemma measurable_lift (I7 : Sec7Inputs I.G) : Measurable I.G.lift :=
  Measure.measurable_of_measurable_coe _ fun _ hE => SecCaseMeas.measurable_lift_apply I I7 hE

variable (I) in
/-- the injective patches of `exists_injCover`, chosen -/
noncomputable def patch (I7 : Sec7Inputs I.G) : ℕ → Set I.G.Mt :=
  (LabelNullMeasS.exists_injCover I I7).choose

lemma patch_spec (I7 : Sec7Inputs I.G) : (∀ n, MeasurableSet (patch I I7 n)) ∧
    ⋃ n, patch I I7 n = univ ∧ ∀ n, InjOn I.G.pr (patch I I7 n) :=
  (LabelNullMeasS.exists_injCover I I7).choose_spec

variable (I) in
/-- **the weight**: `2^{-(n+1)}` on the `n`-th disjointed injective patch -/
noncomputable def wJ (I7 : Sec7Inputs I.G) (q : I.G.Mt) : ℝ≥0∞ :=
  ∑' n, (disjointed (patch I I7) n).indicator (fun _ => (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) q

lemma measurable_wJ (I7 : Sec7Inputs I.G) : Measurable (wJ I I7) :=
  Measurable.tsum fun n =>
    measurable_const.indicator (MeasurableSet.disjointed (patch_spec I7).1 n)

lemma wJ_ne_zero (I7 : Sec7Inputs I.G) (q : I.G.Mt) : wJ I I7 q ≠ 0 := by
  have hq : q ∈ ⋃ n, disjointed (patch I I7) n := by
    rw [iUnion_disjointed, (patch_spec I7).2.1]; exact mem_univ q
  obtain ⟨n, hn⟩ := mem_iUnion.1 hq
  refine ne_of_gt (lt_of_lt_of_le ?_ (le_tsum _ n))
  rw [indicator_of_mem hn]
  exact ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _

lemma tsum_half_pow : ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) = 1 := by
  simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
    inv_inv]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

lemma wJ_le_one (I7 : Sec7Inputs I.G) (q : I.G.Mt) : wJ I I7 q ≤ 1 := by
  calc wJ I I7 q ≤ ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) :=
        tsum_le_tsum fun n => indicator_le_self' (fun _ _ => zero_le) q
    _ = 1 := tsum_half_pow

lemma wJ_ne_top (I7 : Sec7Inputs I.G) (q : I.G.Mt) : wJ I I7 q ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (wJ_le_one I7 q)

/-- a lifted set inside an injective patch has lifted mass at most the total mass -/
lemma lift_le_of_injOn (η : Measure (unitAreaLocus A)) {U : Set I.G.Mt} (hU : MeasurableSet U)
    (hinj : InjOn I.G.pr U) : I.G.lift η U ≤ η univ := by
  rw [LabelNullMeasS.lift_eq_lintegral I η hU, ← lintegral_one]
  refine lintegral_mono fun x => ?_
  have : ({p | I.G.pr p = x ∧ p ∈ U}).encard ≤ 1 := by
    rw [Set.encard_le_one_iff]
    intro a b ha hb
    exact hinj ha.2 hb.2 (ha.1.trans hb.1.symm)
  calc (({p | I.G.pr p = x ∧ p ∈ U}).encard : ℝ≥0∞) ≤ ((1 : ℕ∞) : ℝ≥0∞) :=
        ENat.toENNReal_le.2 this
    _ = 1 := ENat.toENNReal_one

/-- **the weight is integrable for the lift of every finite label**:
`∫ w d(lift η) ≤ η(univ)` -/
lemma lintegral_wJ_le (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A)) :
    ∫⁻ q, wJ I I7 q ∂(I.G.lift η) ≤ η univ := by
  have hD := MeasurableSet.disjointed (patch_spec I7).1
  unfold wJ
  rw [lintegral_tsum fun n => (measurable_const.indicator (hD n)).aemeasurable]
  simp_rw [lintegral_indicator_const (hD _)]
  calc ∑' n, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * I.G.lift η (disjointed (patch I I7) n)
      ≤ ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * η univ := by
        refine tsum_le_tsum fun n => mul_le_mul_right ?_ _
        exact lift_le_of_injOn η (hD n)
          (((patch_spec I7).2.2 n).mono (disjointed_subset _ n))
    _ = η univ := by rw [ENNReal.tsum_mul_right, tsum_half_pow, one_mul]

/-! ## The joint disintegration `lcJ` of the counting lifts -/

section LcJ

variable {B : Type} [MeasurableSpace B] [MeasurableSpace.CountablyGenerated B] [MeasurableEq B]
  {qc : I.G.Mt → B}

open Classical in
variable (I) in
/-- **the joint leaf kernel of the counting lifts** over the enlarged coset map `qc`: the
parametric disintegration (`JointDis.leafK`) of `η ↦ lift η` with the weight `wJ`, jointly
measurable in the label `η` and the coset `b`; `0` if the marked cover is empty. -/
noncomputable def lcJK (I7 : Sec7Inputs I.G) (hqc : Measurable qc) :
    Kernel (Measure (unitAreaLocus A) × B) I.G.Mt :=
  if h : Nonempty I.G.Mt then
    haveI := h
    haveI := I7.standardBorel
    leafK (measurable_lift I7) (measurable_wJ I7) hqc
  else 0

variable (I) in
/-- **the joint leaves** `lcJ η b` (builder-independent replacement of the per-label choice
`lcOf I qc η`) -/
noncomputable def lcJ (I7 : Sec7Inputs I.G) (hqc : Measurable qc)
    (η : Measure (unitAreaLocus A)) (b : B) : Measure I.G.Mt :=
  lcJK I I7 hqc (η, b)

lemma isSFiniteKernel_lcJK (I7 : Sec7Inputs I.G) (hqc : Measurable qc) :
    IsSFiniteKernel (lcJK I I7 hqc) := by
  unfold lcJK
  split_ifs
  · have := I7.standardBorel
    exact isSFiniteKernel_leafK _ _ _ (wJ_ne_zero I7)
  · infer_instance

/-- **joint measurability of the leaves** in the label and the coset -/
lemma measurable_lcJ (I7 : Sec7Inputs I.G) (hqc : Measurable qc) :
    Measurable fun p : Measure (unitAreaLocus A) × B => lcJ I I7 hqc p.1 p.2 :=
  (lcJK I I7 hqc).measurable

open Classical in
/-- the transverse measure of `lcJ` at a label -/
noncomputable def betaLc (I7 : Sec7Inputs I.G) (hqc : Measurable qc)
    (η : Measure (unitAreaLocus A)) : Measure B :=
  if h : Nonempty I.G.Mt then
    haveI := h
    haveI := I7.standardBorel
    betaJ (measurable_lift I7) (measurable_wJ I7) hqc η
  else 0

/-- **`lcJ η` disintegrates the counting lift of every finite label** over `qc` -/
theorem isFiberDisintegration_lcJ (I7 : Sec7Inputs I.G) (hqc : Measurable qc)
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η] :
    IsFiberDisintegration (I.G.lift η) qc (betaLc I7 hqc η) (lcJ I I7 hqc η) := by
  by_cases h : Nonempty I.G.Mt
  · have := I7.standardBorel
    have hfin : cw I.G.lift (wJ I I7) η ≠ ∞ :=
      ne_top_of_le_ne_top (measure_ne_top η univ) (lintegral_wJ_le I7 η)
    have := isFiberDisintegration_leafK (measurable_lift I7) (measurable_wJ I7) hqc
      (wJ_ne_zero I7) (wJ_ne_top I7) η hfin
    change IsFiberDisintegration _ _ _ fun b => lcJK I I7 hqc (η, b)
    simpa only [lcJK, betaLc, h, ↓reduceDIte] using this
  · have he : IsEmpty I.G.Mt := not_nonempty_iff.1 h
    refine ⟨hqc, fun E _ => ?_, fun E _ => by simp [Subsingleton.elim E ∅], fun b E _ _ => ?_⟩
    · simp only [lcJ, lcJK, h, ↓reduceDIte]
      simp
    · simp [Subsingleton.elim (qc ⁻¹' E) ∅]

/-- **`lcJ` agrees with the per-label choice `lcOf` up to a positive finite factor**, at almost
every point of the lift of a finite label (uniqueness of disintegrations,
`CaseMeas.ae_eq_smul_pos`, with the weight `wJ`). -/
theorem ae_lcJ_eq_smul_lcOf (I7 : Sec7Inputs I.G) (hqc : Measurable qc)
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η] :
    ∀ᵐ q ∂(I.G.lift η), ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧
      lcJ I I7 hqc η (qc q) = r • StratumInputs.lcOf I qc η (qc q) := by
  have := I7.standardBorel
  have hJ := isFiberDisintegration_lcJ I7 hqc η
  obtain ⟨β, hO⟩ := StratumInputs.lcOf_spec (I := I) ⟨_, _, hJ⟩
  exact CaseMeas.ae_eq_smul_pos hJ hO (measurable_wJ I7) (wJ_ne_zero I7) (wJ_ne_top I7)
    (ne_top_of_le_ne_top (measure_ne_top η univ) (lintegral_wJ_le I7 η))

/-- the leaves at the label of the point: measurable in the point for a measurable labelling -/
lemma measurable_lcJ_lab (I7 : Sec7Inputs I.G) (hqc : Measurable qc)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab) :
    Measurable fun q => lcJ I I7 hqc (lab (I.G.pr q)) (qc q) :=
  (measurable_lcJ I7 hqc).comp ((hlab.comp I.G.pr_cont.measurable).prodMk hqc)

end LcJ

/-! ## Component-level data through the normalized component `cn` -/

section Cn

/-- the instance package of `GeomData` used below -/
lemma countablyGenerated_cmp (GD : GeomData I) : MeasurableSpace.CountablyGenerated I.G.Cmp := by
  have := GD.stdCmp; infer_instance

end Cn

/-! ## Transfer of the frame properties to data agreeing almost everywhere; averaged data -/

end CanonData
end Thm18
end RationalBilliards

namespace RationalBilliards
namespace ThetaMeas

set_option linter.unusedSectionVars false

open Meas77 Metric
open scoped CompactlySupported

variable {Ω M : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [TopologicalSpace M]
  [MeasurableSpace M] [StandardBorelSpace M]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q] {w : ℕ}

/-- **the measures read in the coordinates form a measurable family**: for an s-finite kernel
`L` and coordinates `Ψ` jointly measurable with injective slices, `q ↦ (L q).comap (Ψ q)` is
measurable (Lusin–Souslin for the joint map `(q, z) ↦ (q, Ψ q z)`). -/
lemma measurable_comap_family (L : Kernel Ω M) [IsSFiniteKernel L]
    (Ψ : Ω → (ℝ × ℝ × Q) × (Fin w → ℝ) → M)
    (hΨ : Measurable fun p : Ω × ((ℝ × ℝ × Q) × (Fin w → ℝ)) => Ψ p.1 p.2)
    (hinj : ∀ q, Function.Injective (Ψ q)) :
    Measurable fun q => (L q).comap (Ψ q) := by
  set Φ : Ω × ((ℝ × ℝ × Q) × (Fin w → ℝ)) → Ω × M := fun p => (p.1, Ψ p.1 p.2) with hΦ
  have hΦm : Measurable Φ := measurable_fst.prodMk hΨ
  have hΦi : Function.Injective Φ := by
    rintro ⟨q, z⟩ ⟨q', z'⟩ h
    simp only [hΦ, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    rw [hinj q h2]
  have hΦe : MeasurableEmbedding Φ := hΦm.measurableEmbedding hΦi
  have hΨq : ∀ q, MeasurableEmbedding (Ψ q) := fun q =>
    (hΨ.comp measurable_prodMk_left).measurableEmbedding (hinj q)
  refine Measure.measurable_of_measurable_coe _ fun T hT => ?_
  have hS : MeasurableSet (Φ '' (univ ×ˢ T)) :=
    hΦe.measurableSet_image' (MeasurableSet.univ.prod hT)
  have he : ∀ q, (L q).comap (Ψ q) T = L q (Prod.mk q ⁻¹' (Φ '' (univ ×ˢ T))) := fun q => by
    rw [(hΨq q).comap_apply]
    congr 1
    ext x
    simp only [mem_image, mem_preimage, mem_prod, mem_univ, true_and, hΦ, Prod.mk.injEq]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨(q, z), hz, rfl, rfl⟩
    · rintro ⟨⟨q', z⟩, hz, rfl, rfl⟩; exact ⟨z, hz, rfl⟩
  simp_rw [he]
  exact Kernel.measurable_kernel_prodMk_left hS

/-- extraction is a measurable operation on the Giry space -/
lemma measurable_extract {E : Type*} [MeasurableSpace E] {φ : (Fin w → ℝ) → ℝ≥0∞}
    (hφ : Measurable φ) : Measurable fun lam : Measure (E × (Fin w → ℝ)) => extract φ lam := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have he : ∀ lam : Measure (E × (Fin w → ℝ)), extract φ lam S =
      ∫⁻ z, (Prod.fst ⁻¹' S).indicator (fun z => φ z.2) z ∂lam := fun lam => by
    rw [extract, Measure.map_apply measurable_fst hS, withDensity_apply _ (measurable_fst hS),
      lintegral_indicator (measurable_fst hS)]
  simp_rw [he]
  exact Measure.measurable_lintegral ((hφ.comp measurable_snd).indicator (measurable_fst hS))

/-- finiteness on compact sets of a measure on `ℝ × ℝ × Q` is tested on the closed balls of
integer radius -/
lemma isFiniteMeasureOnCompacts_iff_ball (ν : Measure (ℝ × ℝ × Q)) :
    IsFiniteMeasureOnCompacts ν ↔ ∀ n : ℕ, ν (closedBall 0 n) < ∞ := by
  constructor
  · intro h n; exact (isCompact_closedBall 0 (n : ℝ)).measure_lt_top
  · intro h
    refine ⟨fun K hK => ?_⟩
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact (measure_mono (hr.trans (closedBall_subset_closedBall hn))).trans_lt (h n)

/-- **the enlarged centered measures of a measurable leaf family are measurable**: for an
s-finite kernel `L` of leaves, coordinates `Ψ` jointly measurable with injective slices and a
measurable bump `φ`, `q ↦ ∫ f d(theta77 φ (Ψ q) (L q))` is measurable for every compactly
supported continuous `f` (the measurability `hΘm` of the builders). -/
theorem measurable_integral_theta77 (L : Kernel Ω M) [IsSFiniteKernel L]
    (Ψ : Ω → (ℝ × ℝ × Q) × (Fin w → ℝ) → M)
    (hΨ : Measurable fun p : Ω × ((ℝ × ℝ × Q) × (Fin w → ℝ)) => Ψ p.1 p.2)
    (hinj : ∀ q, Function.Injective (Ψ q)) {φ : (Fin w → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    (f : C_c(ℝ × ℝ × Q, ℝ)) :
    Measurable fun q => ∫ z, f z ∂(theta77 φ (Ψ q) (L q)) := by
  classical
  set Ξ : Ω → Measure (ℝ × ℝ × Q) := fun q => extract φ ((L q).comap (Ψ q)) with hΞ
  have hΞm : Measurable Ξ := (measurable_extract hφ).comp (measurable_comap_family L Ψ hΨ hinj)
  set G : Set Ω := {q | IsFiniteMeasureOnCompacts (Ξ q)} with hG
  have hGm : MeasurableSet G := by
    have : G = ⋂ n : ℕ, {q | Ξ q (closedBall 0 n) < ∞} := by
      ext q
      simp only [hG, mem_ofPred_eq, mem_iInter, isFiniteMeasureOnCompacts_iff_ball]
    rw [this]
    exact MeasurableSet.iInter fun n =>
      measurableSet_lt ((Measure.measurable_coe measurableSet_closedBall).comp hΞm)
        measurable_const
  have hfm : Measurable fun z => f z := f.continuous.measurable
  have hp : Measurable fun q => ∫⁻ z, ENNReal.ofReal (f z) ∂(Ξ q) :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hfm)).comp hΞm
  have hn : Measurable fun q => ∫⁻ z, ENNReal.ofReal (-f z) ∂(Ξ q) :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hfm.neg)).comp hΞm
  have he : (fun q => ∫ z, f z ∂(theta77 φ (Ψ q) (L q))) = G.piecewise
      (fun q => (∫⁻ z, ENNReal.ofReal (f z) ∂(Ξ q)).toReal -
        (∫⁻ z, ENNReal.ofReal (-f z) ∂(Ξ q)).toReal) fun _ => 0 := by
    funext q
    by_cases hq : q ∈ G
    · rw [piecewise_eq_of_mem _ _ _ hq]
      have hq' : IsFiniteMeasureOnCompacts (Ξ q) := hq
      have h1 : theta77 φ (Ψ q) (L q) = Ξ q := by
        unfold theta77
        split_ifs with h
        · rfl
        · exact absurd hq' h
      have hi : Integrable (fun z => f z) (Ξ q) :=
        f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
      rw [h1]
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi
    · rw [piecewise_eq_of_notMem _ _ _ hq]
      have hq' : ¬IsFiniteMeasureOnCompacts (Ξ q) := hq
      have h1 : theta77 φ (Ψ q) (L q) = 0 := by
        unfold theta77
        split_ifs with h
        · exact absurd h hq'
        · rfl
      rw [h1, integral_zero_measure]
  rw [he]
  exact Measurable.piecewise hGm ((ENNReal.measurable_toReal.comp hp).sub
    (ENNReal.measurable_toReal.comp hn)) measurable_const

end ThetaMeas
end RationalBilliards

namespace RationalBilliards
namespace Thm18
namespace CanonData

open Dynamics Moduli Meas77 ThetaMeas StratumCharts
open scoped CompactlySupported

set_option linter.unusedSectionVars false

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

/-! ## `hΘm` for the joint leaves; transfer of Lemma 7.17 between `lcOf` and `lcJ` -/

section Theta

variable {B : Type} [MeasurableSpace B] [MeasurableSpace.CountablyGenerated B] [MeasurableEq B]
  {qc : I.G.Mt → B} {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q] {w : ℕ}

/-- the enlarged centered measure is homogeneous in the leaf -/
lemma theta77_smul {E M : Type*} [TopologicalSpace E] [MeasurableSpace E] [TopologicalSpace M]
    [MeasurableSpace M] (φ : (Fin w → ℝ) → ℝ≥0∞) (Ψ : E × (Fin w → ℝ) → M) (l : Measure M)
    {r : ℝ≥0∞} (hr : r ≠ ∞) : theta77 φ Ψ (r • l) = r • theta77 φ Ψ l := by
  have he : extract φ ((r • l).comap Ψ) = r • extract φ (l.comap Ψ) := by
    rw [Measure.comap_smul, extract, extract, withDensity_smul_measure,
      Measure.map_smul _ measurable_fst.aemeasurable]
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [zero_smul, zero_smul]
    unfold theta77
    rw [Measure.comap_zero]
    have h0 : extract φ (0 : Measure (E × (Fin w → ℝ))) = 0 := by simp [extract]
    rw [h0]
    split_ifs <;> rfl
  have hiff : IsFiniteMeasureOnCompacts (r • extract φ (l.comap Ψ)) ↔
      IsFiniteMeasureOnCompacts (extract φ (l.comap Ψ)) := by
    constructor
    · intro h
      refine ⟨fun K hK => ?_⟩
      have h1 := h.lt_top_of_isCompact hK
      rw [smul_apply, smul_eq_mul] at h1
      exact ENNReal.lt_top_of_mul_ne_top_right h1.ne hr0
    · intro h
      refine ⟨fun K hK => ?_⟩
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hr.lt_top (h.lt_top_of_isCompact hK)
  unfold theta77
  rw [he]
  by_cases h : IsFiniteMeasureOnCompacts (extract φ (l.comap Ψ))
  · simp only [h, hiff.2 h, ↓reduceIte]
  · simp only [h, mt hiff.1 h, ↓reduceIte, smul_zero]

/-- the conclusion of Lemma 7.17 does not see a positive finite factor -/
lemma locSym_smul_iff (Θ : Measure (ℝ × ℝ × Q)) {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ∞) :
    LocSym (r • Θ) ↔ LocSym Θ := by
  have hg : ∀ p : ℝ × ℝ × ℝ × Q, Measurable (gAct p) := fun p =>
    (continuous_gAct_uncurry.comp (continuous_const.prodMk continuous_id)).measurable
  simp only [LocSym, fun p => Centered.preservesRay_smul_iff (ν := Θ) hr0 hr (hg p)]

/-- **Lemma 7.17 transfers between the per-label leaves `lcOf` and the joint leaves `lcJ`**, at
almost every center of a finite label. -/
theorem ae_locSym_lcJ_iff (I7 : Sec7Inputs I.G) (hqc : Measurable qc)
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η] (φ : (Fin w → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × Q) × (Fin w → ℝ) → I.G.Mt) :
    ∀ᵐ q ∂(I.G.lift η), (LocSym (theta77 φ (Ψ q) (lcJ I I7 hqc η (qc q))) ↔
      LocSym (theta77 φ (Ψ q) (StratumInputs.lcOf I qc η (qc q)))) := by
  filter_upwards [ae_lcJ_eq_smul_lcOf I7 hqc η] with q ⟨r, hr0, hr, he⟩
  rw [he, theta77_smul _ _ _ hr, locSym_smul_iff _ hr0 hr]

end Theta

end CanonData
end Thm18
end RationalBilliards
