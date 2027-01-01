/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.JointDisintegration
import RationalBilliards.Sec07_Leaves.L717_CentredCoordinates

/-!
# Lemma 7.17: the centred rays are measurable off a null set

The paper uses the rays at almost every centre ("For almost every center, use its centered ray `Θ`",
tex 2710; "The algebra is measurable in the ray", tex 2734-2739).  Here the measurability off a null
set, `Stage717.RayMeasAe`, is proved, for every label, from the good frames alone:

* **`rayMeasAe_PsiCL`**: the centred rays agree at almost every centre with a family which is Borel.

The coordinates are replaced off the good centres by those of one good centre, and the chosen leaves
`lcOf` by the jointly measurable leaves `CanonData.lcJ`, which differ from them by a measurable
factor.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Matrix CompactlySupported

set_option linter.unusedSectionVars false

namespace RationalBilliards
namespace Thm18
namespace Sat6L717

open Dynamics Moduli GeomCoords StratumInputs SheetInputs CanonData
open LabelMeas hiding GPar
open Glue18 Meas77 RaysV3 Stage717 SlicePL

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
  {D : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {η : Measure (unitAreaLocus A)}
  {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞}

/-- the recentering map is jointly measurable -/
lemma measurable_recenter {Y : Type*} [MeasurableSpace Y]
    {c x : Y → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)} (hc : Measurable c)
    (hx : Measurable x) :
    Measurable fun y => (cenG (c y).1 • (x y).1, Real.exp (-(c y).1.1) • (x y).2 + (c y).2) := by
  have h : ∀ y, (cenG (c y).1 • (x y).1, Real.exp (-(c y).1.1) • (x y).2 + (c y).2) =
      (((x y).1.1 + (c y).1.1, Real.exp (-(c y).1.1) * (x y).1.2.1 + (c y).1.2.1,
        Real.exp (-(c y).1.1) • (x y).1.2.2 + (c y).1.2.2),
        Real.exp (-(c y).1.1) • (x y).2 + (c y).2) := fun y => by rw [cenG_smul]
  have he : Measurable fun y => Real.exp (-(c y).1.1) :=
    Real.measurable_exp.comp hc.fst.fst.neg
  simp only [h]
  exact ((hx.fst.fst.add hc.fst.fst).prodMk (((he.mul hx.fst.snd.fst).add hc.fst.snd.fst).prodMk
    ((he.smul hx.fst.snd.snd).add hc.fst.snd.snd))).prodMk ((he.smul hx.snd).add hc.snd)

/-- the centred coordinates are jointly measurable -/
lemma measurable_PsiC_comp (GD : GeomData I) (D₀ : I.CoordData dw dq) {s : I.G.Mt → I.G.Mt}
    (hs : Measurable s) :
    Measurable fun xy : I.G.Mt × ((ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) =>
      PsiC D₀ (s xy.1) xy.2 := by
  have h1 : Measurable fun xy : I.G.Mt × ((ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) =>
      s xy.1 := hs.comp measurable_fst
  have h0 : Measurable fun xy : I.G.Mt × ((ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) =>
      coordsN D₀ (s xy.1) := (measurable_coordsN D₀).comp h1
  have h2 := measurable_recenter h0
    (measurable_snd (α := I.G.Mt) (β := (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)))
  have h3 := h1.prodMk h2
  have h := (measurable_PsiN_uncurry GD D₀).comp h3
  simp only [Function.comp_def] at h
  simp only [PsiC]
  exact h

/-- the centred coordinates are injective at a centre with good frames -/
lemma injective_PsiC {D₀ : I.CoordData dw dq} {p : I.G.Mt} (hp : NFrame D₀ p) :
    Function.Injective (PsiC D₀ p) := by
  intro x y h
  have h1 := hp.injective_PsiN h
  have he := (Real.exp_pos (-(coordsN D₀ p).1.1)).ne'
  refine Prod.ext (MulAction.injective _ (congrArg Prod.fst h1)) ?_
  exact smul_right_injective _ he (add_right_cancel (congrArg Prod.snd h1))

/-- **The centred rays are a measurable family off a null set** (tex 2710, 2734-2739): the field
`hΘm` of `Stage717.In717F`, for a finite label with good frames at almost every centre. -/
theorem rayMeasAe_PsiCL [IsFiniteMeasure η] (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hPm : Measurable Pf) (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hG : ∀ᵐ p ∂(I.G.lift η), SlicePL.GoodF (D η) Pf p) (hφ : Measurable φ) :
    RayMeasAe I η (qcP Pf) φ (PsiCL D lab) := by
  classical
  have := measurableEq_idx GD
  have := I7.standardBorel
  have := GD.stdCmp
  have hqm := measurable_qcP hPm
  by_cases hne : ∃ q₀, SlicePL.GoodF (D η) Pf q₀
  swap
  · have h0 : I.G.lift η = 0 := by
      rw [← ae_eq_bot, ← eventually_false_iff_eq_bot]
      exact hG.mono fun p hp => hne ⟨p, hp⟩
    refine ⟨fun _ => 0, fun f => by simp, ?_⟩
    rw [h0]
    exact ae_zero.symm ▸ eventually_bot
  obtain ⟨q₀, hq₀⟩ := hne
  set s : I.G.Mt → I.G.Mt := fun q => if SlicePL.GoodF (D η) Pf q then q else q₀ with hs
  have hsm : Measurable s :=
    Measurable.ite (measurableSet_goodF (D η) hPm) measurable_id measurable_const
  have hsg : ∀ q, SlicePL.GoodF (D η) Pf (s q) := fun q => by
    simp only [hs]
    split_ifs with h
    exacts [h, hq₀]
  have := isSFiniteKernel_lcJK I7 hqm
  have hgm : Measurable fun q : I.G.Mt => (η, qcP Pf q) := measurable_const.prodMk hqm
  have hM := fun f => ThetaMeas.measurable_integral_theta77 ((lcJK I I7 hqm).comap _ hgm)
    (fun q => PsiC (D η) (s q))
    (measurable_PsiC_comp GD (D η) hsm) (fun q => injective_PsiC (hsg q).1) hφ f
  -- the factor between the two choices of leaves
  have hJ := isFiberDisintegration_lcJ I7 hqm η
  obtain ⟨β, hO⟩ := StratumInputs.lcOf_spec (I := I) ⟨_, _, hJ⟩
  have hwm := measurable_wJ I7
  have hkJ : Measurable fun q => ∫⁻ y, wJ I I7 y ∂(lcJ I I7 hqm η (qcP Pf q)) :=
    ((Measure.measurable_lintegral hwm).comp hJ.measurable_kappa).comp hqm
  have hkO : Measurable fun q => ∫⁻ y, wJ I I7 y ∂(lcOf I (qcP Pf) η (qcP Pf q)) :=
    ((Measure.measurable_lintegral hwm).comp hO.measurable_kappa).comp hqm
  refine ⟨fun q => ((∫⁻ y, wJ I I7 y ∂(lcOf I (qcP Pf) η (qcP Pf q))) /
      ∫⁻ y, wJ I I7 y ∂(lcJ I I7 hqm η (qcP Pf q))) •
      theta77 φ (PsiC (D η) (s q)) (lcJ I I7 hqm η (qcP Pf q)), fun f => ?_, ?_⟩
  · have := (hkO.div hkJ).ennreal_toReal.mul (hM f)
    simp only [integral_smul_measure, smul_eq_mul]
    exact this
  have hwfin : ∫⁻ y, wJ I I7 y ∂(I.G.lift η) ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top η univ) (lintegral_wJ_le I7 η)
  filter_upwards [hlab, hG, ae_lcJ_eq_smul_lcOf I7 hqm η, CaseMeas.ae_leaf_ne_zero hO,
    CaseMeas.ae_lintegral_ne_top hO hwm hwfin] with q h1 h2 ⟨r, hr0, hrt, hr⟩ h3 h4
  have e1 : PsiCL D lab q = PsiC (D η) q := by
    show PsiC (D (lab (I.G.pr q))) q = _
    rw [h1]
  have e2 : s q = q := by simp only [hs, h2, ↓reduceIte]
  have hpos : ∫⁻ y, wJ I I7 y ∂(lcOf I (qcP Pf) η (qcP Pf q)) ≠ 0 := by
    intro h0
    rw [lintegral_eq_zero_iff hwm] at h0
    refine h3 (Measure.measure_univ_eq_zero.1 (measure_mono_null (fun y _ => ?_) (ae_iff.1 h0)))
    exact wJ_ne_zero I7 y
  have e3 : (∫⁻ y, wJ I I7 y ∂(lcOf I (qcP Pf) η (qcP Pf q))) /
      ∫⁻ y, wJ I I7 y ∂(lcJ I I7 hqm η (qcP Pf q)) = r⁻¹ := by
    rw [hr, lintegral_smul_measure, smul_eq_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl hr0) (Or.inl hrt), mul_assoc, ENNReal.inv_mul_cancel hpos h4, mul_one]
  have e4 : theta77 φ (PsiC (D η) q) (lcJ I I7 hqm η (qcP Pf q)) =
      r • theta77 φ (PsiC (D η) q) (lcOf I (qcP Pf) η (qcP Pf q)) := by
    rw [hr, theta77_smul φ _ _ hrt]
  show theta77 φ (PsiCL D lab q) (lcOf I (qcP Pf) η (qcP Pf q)) = _
  rw [e1, e2, e3, e4, smul_smul, ENNReal.inv_mul_cancel hr0 hrt, one_smul]

end Sat6L717
end Thm18
end RationalBilliards
