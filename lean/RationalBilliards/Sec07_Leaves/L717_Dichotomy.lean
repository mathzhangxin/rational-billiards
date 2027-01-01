/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.L717_StageInputs
import RationalBilliards.Sec07_Leaves.L717_LabelFacts

/-!
# Lemma 7.17: the dichotomy and the step `r = 1`, `α ≥ 0`

From the ergodicity of the label, formula (7.7) and the structure of the algebra (tex 2729–2732):
"The projected space … is constant almost surely, by ergodicity of `η`" (`exists_projAlg_const`,
tex 2740–2743); the multiplier `χ` of tex 2771, chosen measurably (`exists_measurable_mult`); and
"A field with `r = 1`, `α ≥ 0`" does not exist at almost every centre (tex 2804–2811).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix CompactlySupported BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace RationalBilliards
namespace Sat6L717

section Factor

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]

open Classical in
/-- the value of `F` on the leaf over `b`, read measurably -/
noncomputable def leafVal (κ : B → Measure X) (F : X → ℝ) (b : B) : ℝ :=
  (⨅ c : ℚ, if κ b {x | F x < c} ≠ 0 then ((c : ℝ) : EReal) else ⊤).toReal

open Classical in
lemma leafVal_eq {κ : B → Measure X} {F : X → ℝ} {b : B} {v : ℝ} (h0 : κ b ≠ 0)
    (h : ∀ᵐ x ∂κ b, F x = v) : leafVal κ F b = v := by
  have hmem : ∀ c : ℚ, κ b {x | F x < c} ≠ 0 ↔ v < c := by
    intro c
    constructor
    · intro hc
      by_contra hv
      refine hc (measure_mono_null (fun x hx => ?_) (ae_iff.1 h))
      intro (he : F x = v)
      have : F x < c := hx
      exact hv (he ▸ this)
    · intro hc hz
      refine h0 (Measure.measure_univ_eq_zero.1 (measure_mono_null (fun x _ => ?_)
        (measure_union_null hz (ae_iff.1 h))))
      by_cases hx : F x = v
      · exact Or.inl (show F x < c by rw [hx]; exact hc)
      · exact Or.inr hx
  have key : (⨅ c : ℚ, if κ b {x | F x < c} ≠ 0 then ((c : ℝ) : EReal) else ⊤) = (v : EReal) := by
    apply le_antisymm
    · refine le_of_forall_gt_imp_ge_of_dense fun e he => ?_
      obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_rat_btwn.1 he
      refine (iInf_le _ q).trans ?_
      have hq : κ b {x | F x < q} ≠ 0 := (hmem q).2 (EReal.coe_lt_coe_iff.1 hq1)
      rw [ite_eq_left hq]
      exact hq2.le
    · refine le_iInf fun c => ?_
      split_ifs with hc
      · exact EReal.coe_le_coe_iff.2 ((hmem c).1 hc).le
      · exact le_top
  rw [leafVal, key, EReal.toReal_coe]

open Classical in
lemma measurable_leafVal {κ : B → Measure X} (hκ : ∀ E, MeasurableSet E → Measurable fun b => κ b E)
    {F : X → ℝ} (hF : Measurable F) : Measurable (leafVal κ F) := by
  refine Measurable.ereal_toReal (Measurable.iInf fun c => ?_)
  refine Measurable.ite ?_ measurable_const measurable_const
  exact ((hκ _ (measurableSet_lt hF measurable_const)) (measurableSet_singleton 0)).compl

end Factor

section Mult

open LabelMeas hiding GPar
open StratumExp ExperimentCore StageForecastV3

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-- `χ` is the logarithmic image multiplier of the time-one map of the field `F` on `Θ` -/
def IsMult (Θ : Measure (ℝ × ℝ × Q)) (F : ℝ × ℝ × ℝ × Q) (χ : ℝ) : Prop :=
  Θ.map (gAct (fieldFlow F 1)) = ENNReal.ofReal (Real.exp (-χ)) • Θ

omit [FiniteDimensional ℝ Q] in
lemma IsMult.unique {Θ : Measure (ℝ × ℝ × Q)} [SFinite Θ] (h0 : Θ ≠ 0) {F : ℝ × ℝ × ℝ × Q}
    {χ χ' : ℝ} [SigmaFinite Θ] (h : IsMult Θ F χ) (h' : IsMult Θ F χ') : χ = χ' := by
  have e : ENNReal.ofReal (Real.exp (-χ)) • Θ = ENNReal.ofReal (Real.exp (-χ')) • Θ :=
    h.symm.trans h'
  obtain ⟨S, -, -, hS0, hSt⟩ := Measure.exists_subset_measure_lt_top (μ := Θ) MeasurableSet.univ
    (pos_iff_ne_zero.2 fun hz => h0 (Measure.measure_univ_eq_zero.1 hz))
  have e2 := congrArg (fun m : Measure (ℝ × ℝ × Q) => m S) e
  simp only [smul_apply, smul_eq_mul] at e2
  have e3 := (ENNReal.mul_left_inj hS0.ne' hSt.ne).1 e2
  rw [ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le, Real.exp_eq_exp] at e3
  linarith

omit [FiniteDimensional ℝ Q] in
lemma IsMult.image {Θ : Measure (ℝ × ℝ × Q)} {F : ℝ × ℝ × ℝ × Q} {χ : ℝ} (h : IsMult Θ F χ)
    {S : Set (ℝ × ℝ × Q)} (hS : MeasurableSet S) :
    Θ (gAct (fieldFlow F 1) '' S) = ENNReal.ofReal (Real.exp χ) * Θ S := by
  have hinv : ∀ x : ℝ × ℝ × Q, gAct (fieldFlow F (-1)) (gAct (fieldFlow F 1) x) = x :=
    fun x => SheetInputs.gAct_fieldFlow_neg F 1 x
  have hinv' : ∀ x : ℝ × ℝ × Q, gAct (fieldFlow F 1) (gAct (fieldFlow F (-1)) x) = x :=
    fun x => by simpa using SheetInputs.gAct_fieldFlow_neg F (-1) x
  have himg : gAct (fieldFlow F 1) '' S = gAct (fieldFlow F (-1)) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      show _ ∈ S
      rw [hinv]
      exact hy
    · intro hx
      exact ⟨_, hx, hinv' x⟩
  have hm : MeasurableSet (gAct (fieldFlow F 1) '' S) := by
    rw [himg]; exact measurable_gAct' _ hS
  have h1 := congrArg (fun m : Measure (ℝ × ℝ × Q) => m (gAct (fieldFlow F 1) '' S)) h
  simp only [smul_apply, smul_eq_mul] at h1
  rw [Measure.map_apply (measurable_gAct' _) hm] at h1
  have hpre : gAct (fieldFlow F 1) ⁻¹' (gAct (fieldFlow F 1) '' S) = S :=
    preimage_image_eq _ fun x y hxy => by
      have := congrArg (gAct (fieldFlow F (-1))) hxy
      rwa [hinv, hinv] at this
  rw [hpre] at h1
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, ENNReal.ofReal_one, one_mul]

omit [FiniteDimensional ℝ Q] in
/-- "The multiplier is unchanged under recentering or transport" (tex 2777) -/
lemma IsMult.conj {Θ₁ Θ₂ : Measure (ℝ × ℝ × Q)} (g : GPar Q) (hray : ray Θ₂ = g • ray Θ₁)
    {F : ℝ × ℝ × ℝ × Q} {χ : ℝ} (h : IsMult Θ₁ F χ) : IsMult Θ₂ (Top21.adF g.1 F) χ := by
  rw [smul_ray] at hray
  obtain ⟨c, hc0, hct, hc⟩ := Quotient.exact (s := raySetoid Q) hray
  have hg := measurable_gAct' g.1
  unfold IsMult
  rw [hc, Measure.map_smul _ (measurable_gAct' _).aemeasurable,
    Measure.map_map (measurable_gAct' _) hg]
  have e : (gAct (fieldFlow (Top21.adF g.1 F) 1) ∘ gAct g.1) =
      gAct g.1 ∘ gAct (fieldFlow F 1) :=
    funext fun y => Top21.gAct_fieldFlow_adF g.1 F 1 y
  rw [e, ← Measure.map_map hg (measurable_gAct' _), h, Measure.map_smul _ hg.aemeasurable,
    smul_comm]

/-- **A measurable multiplier** ("`χ` is the logarithmic image multiplier at parameter one on
each fiber", tex 2771), for a measurable family of measures and a measurable field of their ray
algebras. -/
theorem exists_measurable_mult {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    (Θ : Ω → Measure (ℝ × ℝ × Q)) [∀ x, IsFiniteMeasureOnCompacts (Θ x)]
    (hΘm : ∀ f : C_c(ℝ × ℝ × Q, ℝ), Measurable fun x => ∫ y, f y ∂(Θ x))
    {Fv : Ω → ℝ × ℝ × ℝ × Q} (hFv : Measurable Fv)
    (h : ∀ᵐ x ∂m, Θ x ≠ 0 ∧ Fv x ∈ rayAlgebra (Θ x)) :
    ∃ χ : Ω → ℝ, Measurable χ ∧ ∀ᵐ x ∂m, IsMult (Θ x) (Fv x) (χ x) := by
  classical
  obtain ⟨f, hf0, hdet⟩ := exists_determining_seq (E := ℝ × ℝ × Q)
  -- the test integrals along the field
  have hT : ∀ n, Measurable fun x => tInt (Θ x) (f n) (fieldFlow (Fv x) 1) := by
    intro n
    have h1 : Measurable (Function.uncurry fun (F : ℝ × ℝ × ℝ × Q) (x : Ω) =>
        tInt (Θ x) (f n) (fieldFlow F 1)) := by
      refine measurable_uncurry_of_continuous_of_measurable (fun x => ?_) (fun F => ?_)
      · exact (continuousOn_tInt (Θ x) (f n)).comp_continuous (continuous_fieldFlow_left 1)
          (fun F => fieldFlow_snd_fst_ne_zero F 1)
      · exact hΘm (compG (f n) (fieldFlow F 1) (fieldFlow_snd_fst_ne_zero F 1))
    exact h1.comp (hFv.prodMk measurable_id)
  have hI : ∀ n, Measurable fun x => ∫ y, f n y ∂(Θ x) := fun n => hΘm (f n)
  set Bad : Set Ω := ⋂ n, {x | ∫ y, f n y ∂(Θ x) = 0} with hBad
  have hBadm : MeasurableSet Bad := MeasurableSet.iInter fun n => hI n (measurableSet_singleton 0)
  set p : ℕ → Set Ω := fun n => {x | ∫ y, f n y ∂(Θ x) ≠ 0} ∪ Bad with hp
  have hpm : ∀ n, MeasurableSet (p n) := fun n =>
    ((hI n (measurableSet_singleton 0)).compl).union hBadm
  have hex : ∀ x, ∃ n, x ∈ p n := fun x => by
    by_cases hx : x ∈ Bad
    · exact ⟨0, Or.inr hx⟩
    · rw [hBad, mem_iInter] at hx
      push Not at hx
      obtain ⟨n, hn⟩ := hx
      exact ⟨n, Or.inl hn⟩
  refine ⟨fun x => -Real.log (tInt (Θ x) (f (Nat.find (hex x))) (fieldFlow (Fv x) 1) /
    ∫ y, f (Nat.find (hex x)) y ∂(Θ x)), ?_, ?_⟩
  · refine (Real.measurable_log.comp ?_).neg
    exact Measurable.find (f := fun n x => tInt (Θ x) (f n) (fieldFlow (Fv x) 1) /
      ∫ y, f n y ∂(Θ x)) (fun n => (hT n).div (hI n)) hpm hex
  · filter_upwards [h] with x ⟨hx0, hx⟩
    set n := Nat.find (hex x) with hn
    have hnB : x ∉ Bad := fun hB => hx0 (hdet _ 0 fun k => by
      have := mem_iInter.1 hB k
      simpa using this)
    have hn0 : ∫ y, f n y ∂(Θ x) ≠ 0 := (Nat.find_spec (hex x)).resolve_right hnB
    obtain ⟨c, hc0, hct, hc⟩ := hx 1
    have hq : tInt (Θ x) (f n) (fieldFlow (Fv x) 1) = c.toReal * ∫ y, f n y ∂(Θ x) := by
      rw [tInt, ← integral_map (φ := gAct (fieldFlow (Fv x) 1)) (f := f n)
        (measurable_gAct' _).aemeasurable (f n).continuous.aestronglyMeasurable, hc,
        integral_smul_measure, smul_eq_mul]
    unfold IsMult
    rw [hc, neg_neg, hq, mul_div_assoc, div_self hn0, mul_one,
      Real.exp_log (ENNReal.toReal_pos hc0 hct), ENNReal.ofReal_toReal hct]

end Mult

section Transfer77

open Meas77 StageForecastV3 WitnessLimits

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-- **Formula (7.7) passes to recentered coordinates of the same leaf** ((7.8): "Only a constant
Jacobian comes from `u`", tex 2706) -/
theorem h77_recenter {M : Type*} [MeasurableSpace M] {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    {Ψ₁ Ψ₂ : (ℝ × ℝ × Q) × (Fin w → ℝ) → M} (hΨ₂ : MeasurableEmbedding Ψ₂) {l : Measure M}
    (h77 : ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ l = c₀ • ((theta77 φ Ψ₁ l).prod volume).map Ψ₁)
    (g : GPar Q) (A : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ)) (hA : LinearMap.det A ≠ 0)
    (c₂ : Fin w → ℝ)
    (hsub : ∀ v u, Ψ₁ (v, u) = Ψ₂ (g • v, A u + c₂)) :
    ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ l = c₀ • ((theta77 φ Ψ₂ l).prod volume).map Ψ₂ := by
  obtain ⟨c₀, hc₀, hl⟩ := h77
  have hAm : Measurable A := (LinearMap.continuous_of_finiteDimensional A).measurable
  have hgm : Measurable (gAct g.1) := measurable_gAct' g.1
  set T : (ℝ × ℝ × Q) × (Fin w → ℝ) → (ℝ × ℝ × Q) × (Fin w → ℝ) :=
    Prod.map (gAct g.1) (fun u => A u + c₂) with hTdef
  have hAc : Measurable fun u => A u + c₂ := hAm.add_const c₂
  have hT : Measurable T := hgm.prodMap hAc
  have hΨ : Ψ₁ = Ψ₂ ∘ T := funext fun z => hsub z.1 z.2
  have hΨ₁ : Measurable Ψ₁ := by rw [hΨ]; exact hΨ₂.measurable.comp hT
  have := IsFiniteMeasureOnCompacts.smul (theta77 φ Ψ₁ l) hc₀
  have hl' : l = ((c₀ • theta77 φ Ψ₁ l).prod volume).map Ψ₁ := by
    rw [Measure.prod_smul_left, Measure.map_smul _ hΨ₁.aemeasurable]
    exact hl
  set Θ' := c₀ • theta77 φ Ψ₁ l with hΘ'
  have h := theta77_recenter φ hφ hφ1 hΨ₂ Θ' hl' g A hA (fun _ => c₂) measurable_const hsub
  set k := ENNReal.ofReal |(LinearMap.det A)⁻¹| with hk
  have hvol : (volume : Measure (Fin w → ℝ)).map (fun u => A u + c₂) = k • volume := by
    have e : (fun u => A u + c₂) = (fun u => u + c₂) ∘ A := rfl
    rw [e, ← Measure.map_map (measurable_add_const c₂) hAm,
      Real.map_linearMap_volume_pi_eq_smul_volume_pi hA, Measure.map_smul _
        (measurable_add_const c₂).aemeasurable, map_add_right_eq_self]
  refine ⟨1, ENNReal.one_ne_top, ?_⟩
  have hsf : SFinite (Θ'.map (gAct g.1)) := inferInstance
  have hpm : (Θ'.map (gAct g.1)).prod ((volume : Measure (Fin w → ℝ)).map fun u => A u + c₂) =
      (Θ'.prod volume).map T := Measure.map_prod_map Θ' volume hgm hAc
  rw [one_smul, h, Measure.prod_smul_left, ← Measure.prod_smul_right, ← hvol]
  refine hl'.trans ?_
  refine Eq.trans ?_ (congrArg (Measure.map Ψ₂) hpm.symm)
  rw [Measure.map_map hΨ₂.measurable hT, ← hΨ]

end Transfer77

end Sat6L717

namespace Thm18
namespace Sat6L717

open Dynamics Moduli GeomCoords StratumInputs Sheets717ModW SheetInputs
open _root_.RationalBilliards.Sheets717Hodge Thm18.Sheets717Scalar Thm18.Sheets717Hodge
open StageForecastV3
open LabelMeas hiding GPar
open StratumExp ExperimentCore
open Centered Units2 SectionToBox Glue18 Meas77 RaysV3 BackwardMoments
open _root_.RationalBilliards.Ray717E Thm18.Ray717E Stage717
open Sheets717 In717Repair GeomIn717 Sheets717D
open Thm18.Sheets717Atlas SlicePL Sheets717PL Sheets717Stage2
open _root_.RationalBilliards.Sheets717Scalar _root_.RationalBilliards.Sat6L717
open _root_.RationalBilliards.RayStage (fieldsB)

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

/-- the centred stage ray at `p` -/
noncomputable abbrev ThC (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (D : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (η : Measure (unitAreaLocus A))
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞) (p : I.G.Mt) : Measure (ℝ × ℝ × (Fin dq → ℝ)) :=
  theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))

/-- the ray of the coset of `p`, in the coordinates (7.7) of the coset -/
noncomputable abbrev ThN (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞) (p : I.G.Mt) : Measure (ℝ × ℝ × (Fin dq → ℝ)) :=
  theta77 φ (PsiN D p) (lcOf I (qcP Pf) η (qcP Pf p))

/-- **"The projected space is unchanged by (7.8) and by deck changes.  Since `U` acts within the
free directions, it is constant almost surely, by ergodicity of `η`"** (tex 2740-2743), for the
centred stage rays.  From the ergodicity of the horocycle flow on the label, the stage frames
and formula (7.7); no field of the algebra is assumed to exist. -/
theorem exists_projAlg_const [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η]
    (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hG : ∀ᵐ p ∂(I.G.lift η), SlicePL.GoodF (D η) Pf p) (hQK : ∀ v, (D η).ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw (D η) (Zs (D η) p) *ᵥ u) = Mw (D η) (Zs (D η) (γ • p)) *ᵥ u')
    (he : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ ((D η).e (Zs (D η) p)) =
        a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hΘm : ∀ f : C_c(ℝ × ℝ × (Fin dq → ℝ), ℝ), Measurable fun p =>
      ∫ z, f z ∂(ThC Pf D lab η φ p))
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hPidem : ∀ᵐ p ∂(I.G.lift η), Pf (Z0 I p) * Pf (Z0 I p) = Pf (Z0 I p))
    (hPeq : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ v, Pf (Z0 I p) *ᵥ v = 0 →
      Pf (Z0 I (γ • p)) *ᵥ I.G.ρ γ v = 0)
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiCL D lab p))
    (hΨc : ∀ᵐ p ∂(I.G.lift η), Continuous (PsiCL D lab p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞, lcOf I (qcP Pf) η (qcP Pf p) =
      c • ((ThC Pf D lab η φ p).prod (volume : Measure (Fin (dw + 1) → ℝ))).map
        (PsiCL D lab p)) :
    ∃ W₀ : Submodule ℝ (ℝ × ℝ), ∀ᵐ p ∂(I.G.lift η),
      (rayAlgSub (ThC Pf D lab η φ p)).map prRA = W₀ := by
  have := measurableEq_idx GD
  have h77fin := h77fin_lcOf I7 (measurable_qcP hPm) hΨc h77
  have hτd := Top36.ae_qcP_deckD Pf GD hdeck hPm hPc η hcompl hPidem hPeq
  have CF := stageCF I7 GD hdeck hPm hPc hlab hG hQK hW he φ hΘm (Top36.τdD Pf GD hdeck hPm) hτd
  refine Top21.ae_eq_projAlg_family_ae I η hgood (ThC Pf D lab η φ) hΘm (fun s => ?_)
    (fun γ => ?_)
  · filter_upwards [CF.hUfree s, h77fin, ae_uSL_of_ae η s hΨe] with p ⟨hq, Au, bu, hA, hb, hsub⟩
      hfin hemb
    unfold ThC
    rw [hq]
    refine Top21.map_prRA_eq_of_ray (g := (1 : StageForecastV3.GPar (Fin dq → ℝ))) ?_
    exact WitnessLimits.ray_theta77_recenter φ hφ hφ1 hemb hfin 1 Au hA bu hb
      (fun v u => by rw [one_smul]; exact hsub v u)
  · filter_upwards [htr_lcOf I7 (measurable_qcP hPm) (Top36.τdD Pf GD hdeck hPm) hτd γ,
      CF.hdeckN γ, h77fin, hΨe, I.ae_deck_of_ae η γ hΨe] with p
      ⟨c, hc0, hct, hl⟩ ⟨gd, Ad, bd, hA, hb, hsub⟩ hfin hemb hemb₂
    exact map_prRA_theta77_deckN φ hφ hφ1 hemb hemb₂ hfin (deckEquiv I γ) hc0 hct hl gd Ad hA
      bd hb hsub

/-- **Deck changes of the centred ray**: for every deck map, at almost every centre the centred
ray at `γ p` is the image of the one at `p` under an element of `𝒢` fixing the origin, without
shift of `h`, whose time factor is the scalar of the frame change (tex 2697-2708, 2740-2745). -/
theorem ae_ray_deck (hdeck : I.G.DeckPermutesComponents)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hF : ∀ᵐ p ∂(I.G.lift η), NFrame (D η) p) (hQK : ∀ v, (D η).ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw (D η) (Zs (D η) p) *ᵥ u) = Mw (D η) (Zs (D η) (γ • p)) *ᵥ u')
    (he : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ ((D η).e (Zs (D η) p)) =
        a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue)
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiCL D lab p))
    (h77fin : ∀ᵐ p ∂(I.G.lift η), ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ lcOf I (qcP Pf) η (qcP Pf p) =
      c₀ • ((ThC Pf D lab η φ p).prod volume).map (PsiCL D lab p))
    (htr : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      lcOf I (qcP Pf) η (qcP Pf (γ • p)) =
        c • (lcOf I (qcP Pf) η (qcP Pf p)).map (deckEquiv I γ)) (γ : I.G.Γ) :
    ∀ᵐ p ∂(I.G.lift η), (∃ (a : ℝ) (ue : Fin (dw + 1) → ℝ), a ≠ 0 ∧
        I.G.ρ γ ((D η).e (Zs (D η) p)) =
          a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue) ∧
      ∀ (a : ℝ) (ue : Fin (dw + 1) → ℝ), a ≠ 0 → I.G.ρ γ ((D η).e (Zs (D η) p)) =
          a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue →
        ∃ gd : StageForecastV3.GPar (Fin dq → ℝ),
          gd.1.1 = 0 ∧ gd.1.2.1 = a ∧ gd.1.2.2.1 = 0 ∧ gd.1.2.2.2 = 0 ∧
          ray (ThC Pf D lab η φ (γ • p)) = gd • ray (ThC Pf D lab η φ p) := by
  filter_upwards [hlab, hF, I.ae_deck_of_ae η γ hF, hW γ, he γ, hΨe, I.ae_deck_of_ae η γ hΨe,
    h77fin, htr γ] with p h1 hp hγ h4 ⟨a₀, ha₀, ue₀, hea₀⟩ h5 h6 h7 ⟨c, hc0, hct, hl⟩
  refine ⟨⟨a₀, ue₀, ha₀, hea₀⟩, fun a ue ha hea => ?_⟩
  have e1 : PsiCL D lab p = PsiC (D η) p := by
    show PsiC (D (lab (I.G.pr p))) p = _
    rw [h1]
  have e2 : PsiCL D lab (γ • p) = PsiC (D η) (γ • p) := by
    show PsiC (D (lab (I.G.pr (γ • p)))) (γ • p) = _
    rw [I.G.pr_deck, h1]
  obtain ⟨gd, Ad, bd, hA, hb, hga, hk⟩ := deck_PsiC_scal hdeck hp hγ hQK h4 ha hea
  have h8 : PsiC (D η) (γ • p) (gd • (0 : ℝ × ℝ × (Fin dq → ℝ)), Ad 0 + bd 0) =
      PsiC (D η) (γ • p) (0, 0) := by
    rw [← hk 0 0, PsiC_zero hp, PsiC_zero hγ]
  rw [e2] at h6
  have h0 : gd • (0 : ℝ × ℝ × (Fin dq → ℝ)) = 0 := congrArg Prod.fst (h6.injective h8)
  rw [GPar.smul_def] at h0
  have hr : (0 : ℝ) + gd.1.1 = 0 := congrArg (fun y => y.1) h0
  have ht : gd.1.2.1 * (0 : ℝ) + gd.1.2.2.1 = 0 := congrArg (fun y => y.2.1) h0
  have hz : Real.exp (-gd.1.1) • (0 : Fin dq → ℝ) + gd.1.2.2.2 = 0 :=
    congrArg (fun y => y.2.2) h0
  refine ⟨gd, by simpa using hr, hga, by simpa using ht, by simpa using hz, ?_⟩
  refine Top21.ray_theta77_deck φ hφ hφ1 h5 (by rw [e2]; exact h6) h7 (deckEquiv I γ) hc0 hct hl
    gd Ad hA bd hb (fun v u => ?_)
  rw [e1, e2]
  exact hk v u

/-- **The recentering between the coset ray and the centred ray** (tex 2697-2708): the ray in the
coordinates (7.7) of the coset is the image of the centred ray under the recentering at the
coordinates of the centre, and formula (7.7) holds in both. -/
theorem ray_N_of_C (I7 : Sec7Inputs I.G) {D₀ : I.CoordData dw dq} {p : I.G.Mt} {l : Measure I.G.Mt}
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1) (hp : NFrame D₀ p)
    (h77 : ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧
      l = c₀ • ((theta77 φ (PsiC D₀ p) l).prod volume).map (PsiC D₀ p)) :
    ray (theta77 φ (PsiN D₀ p) l) = cenG (coordsN D₀ p).1 • ray (theta77 φ (PsiC D₀ p) l) ∧
      ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧
        l = c₀ • ((theta77 φ (PsiN D₀ p) l).prod volume).map (PsiN D₀ p) :=
  ⟨WitnessLimits.ray_theta77_recenter φ hφ hφ1 (hp.measurableEmbedding_PsiN I7) h77
      (cenG (coordsN D₀ p).1) (Real.exp (-(coordsN D₀ p).1.1) • LinearMap.id)
      (det_smul_id_ne (Real.exp_pos _).ne') (fun _ => (coordsN D₀ p).2) measurable_const
      (fun _ _ => rfl),
    h77_recenter φ hφ hφ1 (hp.measurableEmbedding_PsiN I7) h77
      (cenG (coordsN D₀ p).1) (Real.exp (-(coordsN D₀ p).1.1) • LinearMap.id)
      (det_smul_id_ne (Real.exp_pos _).ne') (coordsN D₀ p).2 (fun _ _ => rfl)⟩

/-- a.e. constancy on the leaves of a function gives, on almost every coset, the leaf value -/
lemma ae_leafVal_eq {B : Type*} [MeasurableSpace B] {qc : I.G.Mt → B} {β : Measure B}
    {lc : B → Measure I.G.Mt} (hdis : IsFiberDisintegration (I.G.lift η) qc β lc)
    {F : I.G.Mt → ℝ} (h : ∀ᵐ p ∂(I.G.lift η), ∀ᵐ p' ∂(lc (qc p)), F p' = F p) :
    ∀ᵐ p ∂(I.G.lift η), leafVal lc F (qc p) = F p := by
  filter_upwards [h, I.ae_leaf_ne_zero hdis] with p h1 h2
  exact leafVal_eq h2 h1

/-- the coset coordinates of a centred field `(r, α, ξ, d')`: the inverse of
`ξ = e^h (B + α t)`, `ζ = e^h (D - r z)` (tex 2749-2751) -/
noncomputable def cosF (D₀ : I.CoordData dw dq) (Fc : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ))
    (r α : ℝ) (p : I.G.Mt) : ℝ × ℝ × ℝ × (Fin dq → ℝ) :=
  (r, α, Real.exp (-(coordsN D₀ p).1.1) * (Fc p).2.2.1 - α * (coordsN D₀ p).1.2.1,
    Real.exp (-(coordsN D₀ p).1.1) • (Fc p).2.2.2 + r • (coordsN D₀ p).1.2.2)

/-- **A field of the enlarged cosets over `(r, α)`**, with its multiplier: what "Choose a basis …
Each vector has a unique lift, hence its field is equivariant" (tex 2743-2745), "using the same
frame on the whole enlarged fiber" (tex 2748) and "`χ` is the logarithmic image multiplier at
parameter one on each fiber" (tex 2771) give, read against a centred field `Fc`.  An output
package (constructed by `exists_cosetField`), not a hypothesis. -/
structure CosetField (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (D₀ : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞) (Fc : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)) (r α : ℝ) where
  Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)
  hFvm : Measurable Fv
  hFv : ∀ x y, qcP Pf x = qcP Pf y → Fv x = Fv y
  hF1 : ∀ x, (Fv x).1 = r
  hFα : ∀ x, (Fv x).2.1 = α
  hFray : ∀ᵐ p ∂(I.G.lift η), Fv p ∈ rayAlgebra (ThN Pf D₀ η φ p)
  h77N : ∀ᵐ p ∂(I.G.lift η), ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ lcOf I (qcP Pf) η (qcP Pf p) =
    c₀ • ((ThN Pf D₀ η φ p).prod volume).map (PsiN D₀ p)
  hξ : ∀ᵐ p ∂(I.G.lift η), (Fc p).2.2.1 = xiCoord D₀ (fun x => (Fv x).2.2.1) α p
  hζ : ∀ᵐ p ∂(I.G.lift η), (Fc p).2.2.2 =
    Real.exp (coordsN D₀ p).1.1 • ((Fv p).2.2.2 - r • (coordsN D₀ p).1.2.2)
  χ : I.G.Mt → ℝ
  hχm : Measurable χ
  hχ : ∀ x y, qcP Pf x = qcP Pf y → χ x = χ y
  hdeckχ : ∀ᵐ p ∂(I.G.lift η), ∀ γ : I.G.Γ, χ (γ • p) = χ p
  hχdef : ∀ᵐ p ∂(I.G.lift η), ∀ T, MeasurableSet T →
    ThN Pf D₀ η φ p (GfFlow Fv 1 p '' T) =
      ENNReal.ofReal (Real.exp (χ p)) * ThN Pf D₀ η φ p T
  /-- the spatial components of the centred field under deck changes -/
  hdeckF : ∀ᵐ p ∂(I.G.lift η), ∀ γ : I.G.Γ, (Fc (γ • p)).2.2.2 = (Fc p).2.2.2 ∧
    ∀ (a : ℝ) (ue : Fin (dw + 1) → ℝ), a ≠ 0 → I.G.ρ γ (D₀.e (Zs D₀ p)) =
      a • D₀.e (Zs D₀ (γ • p)) + Mw D₀ (Zs D₀ (γ • p)) *ᵥ ue →
      (Fc (γ • p)).2.2.1 = a * (Fc p).2.2.1

/-- **The field of the enlarged cosets is constructed** (tex 2734-2748, 2771, 2777) from a
measurable centred field `Fc` which is almost everywhere the unique element of the ray algebra over
`(r, α)`: its reading in the coordinates of the coset, its factorisation through the coset, the
measurable multiplier, the deck rules, and (7.7) in the coset coordinates. -/
theorem exists_cosetField [IsProbabilityMeasure η]
    (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hG : ∀ᵐ p ∂(I.G.lift η), SlicePL.GoodF (D η) Pf p) (hQK : ∀ v, (D η).ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw (D η) (Zs (D η) p) *ᵥ u) = Mw (D η) (Zs (D η) (γ • p)) *ᵥ u')
    (he : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ ((D η).e (Zs (D η) p)) =
        a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hΘm : ∀ f : C_c(ℝ × ℝ × (Fin dq → ℝ), ℝ), Measurable fun p =>
      ∫ z, f z ∂(ThC Pf D lab η φ p))
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hPidem : ∀ᵐ p ∂(I.G.lift η), Pf (Z0 I p) * Pf (Z0 I p) = Pf (Z0 I p))
    (hPeq : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ v, Pf (Z0 I p) *ᵥ v = 0 →
      Pf (Z0 I (γ • p)) *ᵥ I.G.ρ γ v = 0)
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiCL D lab p))
    (hΨc : ∀ᵐ p ∂(I.G.lift η), Continuous (PsiCL D lab p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞, lcOf I (qcP Pf) η (qcP Pf p) =
      c • ((ThC Pf D lab η φ p).prod (volume : Measure (Fin (dw + 1) → ℝ))).map
        (PsiCL D lab p))
    (hker : ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Fin dq → ℝ),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (ThC Pf D lab η φ p) → b = 0 ∧ d = 0)
    {r α : ℝ} {Fc : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} (hFcm : Measurable Fc)
    (hFc : ∀ᵐ p ∂(I.G.lift η), Fc p ∈ rayAlgebra (ThC Pf D lab η φ p) ∧ prRA (Fc p) = (r, α) ∧
      ∀ F ∈ rayAlgebra (ThC Pf D lab η φ p), prRA F = (r, α) → F = Fc p) :
    Nonempty (CosetField Pf (D η) η φ Fc r α) := by
  have := measurableEq_idx GD
  have hqm := measurable_qcP hPm
  have h77fin := h77fin_lcOf I7 hqm hΨc h77
  have hτd := Top36.ae_qcP_deckD Pf GD hdeck hPm hPc η hcompl hPidem hPeq
  have htr := htr_lcOf I7 hqm (Top36.τdD Pf GD hdeck hPm) hτd
  obtain ⟨β, hdis⟩ := I.lcOf_spec (I.exists_fiberDis I7 η hqm)
  have hΘ0 : ∀ᵐ p ∂(I.G.lift η), ThC Pf D lab η φ p ≠ 0 :=
    I.ae_theta77_ne_zero η hdis φ _ h77
  obtain ⟨χ0, hχ0m, hχ0⟩ := exists_measurable_mult (m := I.G.lift η) (ThC Pf D lab η φ) hΘm hFcm
    (by filter_upwards [hΘ0, hFc] with p h1 h2 using ⟨h1, h2.1⟩)
  -- the same field in the coordinates of the coset
  have hN : ∀ᵐ p ∂(I.G.lift η),
      (cosF (D η) Fc r α p ∈ rayAlgebra (ThN Pf (D η) η φ p) ∧
        (∀ (b : ℝ) (d : Fin dq → ℝ), ((0 : ℝ), (0 : ℝ), b, d) ∈
          rayAlgebra (ThN Pf (D η) η φ p) → b = 0 ∧ d = 0) ∧
        IsMult (ThN Pf (D η) η φ p) (cosF (D η) Fc r α p) (χ0 p) ∧ ThN Pf (D η) η φ p ≠ 0) ∧
      ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ lcOf I (qcP Pf) η (qcP Pf p) =
        c₀ • ((ThN Pf (D η) η φ p).prod volume).map (PsiN (D η) p) := by
    filter_upwards [hlab, hG, h77fin, hFc, hχ0, hker, hΘ0] with p h1 h2 h3 ⟨h4, h4', _⟩ h5 h6 h7
    have e1 : PsiCL D lab p = PsiC (D η) p := by
      show PsiC (D (lab (I.G.pr p))) p = _
      rw [h1]
    simp only [ThC, e1] at h3 h4 h5 h6 h7
    obtain ⟨hray, h77N⟩ := ray_N_of_C I7 hφ hφ1 h2.1 h3
    have hray' : ray (theta77 φ (PsiC (D η) p) (lcOf I (qcP Pf) η (qcP Pf p))) =
        (cenG (coordsN (D η) p).1)⁻¹ • ray (ThN Pf (D η) η φ p) := by
      rw [hray, inv_smul_smul]
    have hadF : Top21.adF (cenG (coordsN (D η) p).1).1 (Fc p) = cosF (D η) Fc r α p := by
      have h8 : (Fc p).1 = r := congrArg Prod.fst h4'
      have h9 : (Fc p).2.1 = α := congrArg Prod.snd h4'
      simp only [Top21.adF, cosF, cenG, h8, h9]
    refine ⟨⟨?_, fun b d hbd => ?_, ?_, fun h0 => ?_⟩, h77N⟩
    · rw [← hadF]
      exact adF_mem_of_ray_smul _ hray h4
    · have h8 := adF_mem_of_ray_smul _ hray' hbd
      have h9 := h6 ((cenG (coordsN (D η) p).1)⁻¹.1.2.1 * b)
        (Real.exp (-(cenG (coordsN (D η) p).1)⁻¹.1.1) • d) (by
          simpa only [Top21.adF, zero_mul, sub_zero, zero_smul, add_zero] using h8)
      exact ⟨(mul_eq_zero.1 h9.1).resolve_left (cenG (coordsN (D η) p).1)⁻¹.2,
        (smul_eq_zero.1 h9.2).resolve_left (Real.exp_pos _).ne'⟩
    · rw [← hadF]
      exact h5.conj _ hray
    · rw [h0, smul_ray] at hray'
      obtain ⟨c, -, -, hc⟩ := Quotient.exact (s := raySetoid _) hray'
      rw [Measure.map_zero, smul_zero] at hc
      exact h7 hc
  -- constancy on the leaves
  have hconst : ∀ᵐ p ∂(I.G.lift η), ∀ᵐ p' ∂(lcOf I (qcP Pf) η (qcP Pf p)),
      cosF (D η) Fc r α p' = cosF (D η) Fc r α p ∧ χ0 p' = χ0 p := by
    filter_upwards [hG, hN, ae_leaf_of_ae hdis hN] with p h1 ⟨⟨h2, h3, h4, h5⟩, _⟩ h6
    filter_upwards [h6, ae_leaf_fiber hdis p] with p' ⟨⟨h7, _, h9, _⟩, _⟩ hq
    have e : ThN Pf (D η) η φ p' = ThN Pf (D η) η φ p := by
      unfold ThN
      rw [hq, SlicePL.PsiN_eq_of_qcP hPc h1 hq]
    rw [e] at h7 h9
    have hsub : cosF (D η) Fc r α p' - cosF (D η) Fc r α p ∈ rayAlgSub (ThN Pf (D η) η φ p) :=
      (rayAlgSub (ThN Pf (D η) η φ p)).sub_mem h7 h2
    have e2 : cosF (D η) Fc r α p' - cosF (D η) Fc r α p = ((0 : ℝ), (0 : ℝ),
        (cosF (D η) Fc r α p').2.2.1 - (cosF (D η) Fc r α p).2.2.1,
        (cosF (D η) Fc r α p').2.2.2 - (cosF (D η) Fc r α p).2.2.2) := by
      simp only [cosF, Prod.mk_sub_mk, sub_self]
    rw [e2] at hsub
    obtain ⟨h10, h11⟩ := h3 _ _ hsub
    have e3 : cosF (D η) Fc r α p' = cosF (D η) Fc r α p :=
      Prod.ext rfl (Prod.ext rfl (Prod.ext (sub_eq_zero.1 h10) (sub_eq_zero.1 h11)))
    rw [e3] at h9
    exact ⟨e3, h9.unique h5 h4⟩
  -- the values on the cosets
  set lc := lcOf I (qcP Pf) η with hlc
  have hcm := measurable_coordsN (D η)
  have hBm : Measurable fun p => (cosF (D η) Fc r α p).2.2.1 :=
    ((hcm.fst.fst.neg.exp).mul hFcm.snd.snd.fst).sub (hcm.fst.snd.fst.const_mul α)
  have hdm : Measurable fun p => (cosF (D η) Fc r α p).2.2.2 :=
    ((hcm.fst.fst.neg.exp).smul hFcm.snd.snd.snd).add (hcm.fst.snd.snd.const_smul r)
  have hB := ae_leafVal_eq (F := fun p => (cosF (D η) Fc r α p).2.2.1) hdis
    (hconst.mono fun p h => h.mono fun p' h' => by rw [h'.1])
  have hd : ∀ᵐ p ∂(I.G.lift η), ∀ i, leafVal lc (fun p => (cosF (D η) Fc r α p).2.2.2 i)
      (qcP Pf p) = (cosF (D η) Fc r α p).2.2.2 i :=
    ae_all_iff.2 fun i => ae_leafVal_eq (F := fun p => (cosF (D η) Fc r α p).2.2.2 i) hdis
      (hconst.mono fun p h => h.mono fun p' h' => by rw [h'.1])
  have hχ := ae_leafVal_eq (F := χ0) hdis (hconst.mono fun p h => h.mono fun p' h' => h'.2)
  set Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ) := fun p => (r, α,
    leafVal lc (fun p => (cosF (D η) Fc r α p).2.2.1) (qcP Pf p),
    fun i => leafVal lc (fun p => (cosF (D η) Fc r α p).2.2.2 i) (qcP Pf p)) with hFv
  have hFve : ∀ᵐ p ∂(I.G.lift η), Fv p = cosF (D η) Fc r α p := by
    filter_upwards [hB, hd] with p h1 h2
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext h1 (funext h2)))
  have hFvm : Measurable Fv :=
    measurable_const.prodMk (measurable_const.prodMk
      (((measurable_leafVal hdis.measurable_leaf hBm).comp hqm).prodMk
        (measurable_pi_iff.2 fun i => (measurable_leafVal hdis.measurable_leaf
          ((measurable_pi_apply i).comp hdm)).comp hqm)))
  -- deck changes
  have hdk : ∀ᵐ p ∂(I.G.lift η), ∀ γ : I.G.Γ, ((Fc (γ • p)).2.2.2 = (Fc p).2.2.2 ∧
      ∀ (a : ℝ) (ue : Fin (dw + 1) → ℝ), a ≠ 0 → I.G.ρ γ ((D η).e (Zs (D η) p)) =
        a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue →
        (Fc (γ • p)).2.2.1 = a * (Fc p).2.2.1) ∧ χ0 (γ • p) = χ0 p := by
    refine ae_all_iff.2 fun γ => ?_
    filter_upwards [ae_ray_deck hdeck hφ hφ1 hlab (hG.mono fun _ h => h.1) hQK hW he hΨe h77fin
      htr γ, hFc, I.ae_deck_of_ae η γ hFc, hχ0, I.ae_deck_of_ae η γ hχ0,
      I.ae_deck_of_ae η γ hΘ0] with p ⟨⟨a₀, ue₀, ha₀, he₀⟩, hray⟩ ⟨h1, h1', _⟩ ⟨_, _, h2⟩ h3 h4 h5
    have key : ∀ (a : ℝ) (ue : Fin (dw + 1) → ℝ), a ≠ 0 → I.G.ρ γ ((D η).e (Zs (D η) p)) =
        a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue →
        (Fc (γ • p)).2.2.2 = (Fc p).2.2.2 ∧ (Fc (γ • p)).2.2.1 = a * (Fc p).2.2.1 ∧
          χ0 (γ • p) = χ0 p := by
      intro a ue ha hea
      obtain ⟨gd, hr, hga, hb, hw, hray⟩ := hray a ue ha hea
      have h6 := h2 _ (adF_mem_of_ray_smul gd hray h1) (by rw [Top21.prRA_adF]; exact h1')
      refine ⟨?_, ?_, ?_⟩
      · rw [← h6]
        simp only [Top21.adF, hr, hw, neg_zero, Real.exp_zero, one_smul, smul_zero, add_zero]
      · rw [← h6]
        simp only [Top21.adF, hb, hga, mul_zero, sub_zero]
      · have h7 := h3.conj gd hray
        rw [h6] at h7
        exact h4.unique h5 h7
    obtain ⟨k1, -, k3⟩ := key a₀ ue₀ ha₀ he₀
    exact ⟨⟨k1, fun a ue ha hea => (key a ue ha hea).2.1⟩, k3⟩
  refine ⟨{ Fv := Fv
            hFvm := hFvm
            hFv := fun x y h => by simp only [hFv, h]
            hF1 := fun _ => rfl
            hFα := fun _ => rfl
            hFray := by filter_upwards [hFve, hN] with p h1 h2; rw [h1]; exact h2.1.1
            h77N := hN.mono fun p h => h.2
            hξ := ?_
            hζ := ?_
            χ := fun p => leafVal lc χ0 (qcP Pf p)
            hχm := (measurable_leafVal hdis.measurable_leaf hχ0m).comp hqm
            hχ := fun x y h => by simp only [h]
            hdeckχ := ?_
            hχdef := ?_
            hdeckF := hdk.mono fun p h γ => (h γ).1 }⟩
  · filter_upwards [hFve] with p h
    rw [xiCoord, h]
    simp only [cosF, sub_add_cancel]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  · filter_upwards [hFve] with p h
    rw [h]
    simp only [cosF, add_sub_cancel_right]
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  · filter_upwards [hχ, ae_all_iff.2 fun γ => I.ae_deck_of_ae η γ hχ, hdk] with p h1 h2 h3 γ
    rw [h1, h2 γ, (h3 γ).2]
  · filter_upwards [hχ, hFve, hN] with p h1 h2 h3 T hT
    rw [h1]
    have h4 := h3.1.2.2.1.image hT
    rw [← h2] at h4
    have e : (GfFlow Fv 1 p : (ℝ × ℝ × (Fin dq → ℝ)) → ℝ × ℝ × (Fin dq → ℝ)) =
        gAct (fieldFlow (Fv p) 1) := by
      funext x
      simp only [GfFlow, flowE_apply, Int.cast_one]
    rw [e]
    exact h4

/-- **The field over `(0, 1)` of the enlarged cosets, constructed.**  If the projected ray algebra
is almost surely a fixed space containing `(0, 1)`, all of `FieldZeroOneRay` follows from the stage
facts, `hker` (tex 2729-2732) and `horth` (D/C). -/
theorem exists_fieldZeroOneRay [IsProbabilityMeasure η]
    (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hG : ∀ᵐ p ∂(I.G.lift η), SlicePL.GoodF (D η) Pf p) (hQK : ∀ v, (D η).ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw (D η) (Zs (D η) p) *ᵥ u) = Mw (D η) (Zs (D η) (γ • p)) *ᵥ u')
    (he : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ ((D η).e (Zs (D η) p)) =
        a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hΘm : ∀ f : C_c(ℝ × ℝ × (Fin dq → ℝ), ℝ), Measurable fun p =>
      ∫ z, f z ∂(ThC Pf D lab η φ p))
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hPidem : ∀ᵐ p ∂(I.G.lift η), Pf (Z0 I p) * Pf (Z0 I p) = Pf (Z0 I p))
    (hPeq : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ v, Pf (Z0 I p) *ᵥ v = 0 →
      Pf (Z0 I (γ • p)) *ᵥ I.G.ρ γ v = 0)
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiCL D lab p))
    (hΨc : ∀ᵐ p ∂(I.G.lift η), Continuous (PsiCL D lab p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞, lcOf I (qcP Pf) η (qcP Pf p) =
      c • ((ThC Pf D lab η φ p).prod (volume : Measure (Fin (dw + 1) → ℝ))).map
        (PsiCL D lab p))
    (hker : ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Fin dq → ℝ),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (ThC Pf D lab η φ p) → b = 0 ∧ d = 0)
    (horth : ∀ᵐ p ∂(I.G.lift η), ∀ w ∈ WOf (D η) p, vcOf (D η) p ⬝ᵥ w = 0)
    {W₀ : Submodule ℝ (ℝ × ℝ)}
    (hW₀ : ∀ᵐ p ∂(I.G.lift η), (rayAlgSub (ThC Pf D lab η φ p)).map prRA = W₀)
    (h01 : ((0 : ℝ), (1 : ℝ)) ∈ W₀) :
    Nonempty (FieldZeroOneRay Pf (D η) η φ) := by
  obtain ⟨f, hf0, hdet⟩ := exists_determining_seq (E := ℝ × ℝ × (Fin dq → ℝ))
  obtain ⟨qe, hqe⟩ := exists_surjective_nat ℚ
  obtain ⟨Fc, hFcm, hFc⟩ := exists_measurable_field (I.G.lift η)
    (fun p F => fieldViol (ThC Pf D lab η φ p) f qe F)
    (fun F => measurable_fieldViol _ hΘm f qe F)
    (fun p => continuous_fieldViol (ThC Pf D lab η φ p) f qe)
    (fun p F => fieldViol_nonneg _ _ _ _)
    (fun p => rayAlgSub (ThC Pf D lab η φ p))
    (fun p => by ext F; exact (fieldViol_eq_zero_iff (ThC Pf D lab η φ p) f hf0 hdet hqe F).symm)
    hker hW₀ h01
  obtain ⟨C⟩ := exists_cosetField I7 GD hdeck hPm hPc hlab hG hQK hW he hφ hφ1 hΘm hcompl hPidem
    hPeq hΨe hΨc h77 hker hFcm hFc
  have hζ : ∀ᵐ p ∂(I.G.lift η), zetaN (D η) C.Fv p = ‖(D η).ιQ *ᵥ (Fc p).2.2.2‖ := by
    filter_upwards [C.hζ] with p h
    unfold zetaN
    rw [h, zero_smul, sub_zero, Matrix.mulVec_smul]
  exact ⟨{ Fv := C.Fv
           hFvm := C.hFvm
           hFv := C.hFv
           hF0 := C.hF1
           hFα := C.hFα
           hFray := C.hFray
           hker := hker_PsiC_of_PsiCL hlab hker
           h77N := C.h77N
           χ := C.χ
           hχm := C.hχm
           hχ := C.hχ
           hdeckχ := C.hdeckχ
           hχdef := C.hχdef
           hζdeck := by
             filter_upwards [hζ, ae_all_iff.2 fun γ => I.ae_deck_of_ae η γ hζ, C.hdeckF] with
               p h1 h2 h3 γ
             rw [h1, h2 γ, (h3 γ).1]
           horth := horth }⟩

/-- **The dichotomy `hcase` of `In717StageIn2` is a theorem** (tex 2734-2748): by ergodicity of
the label either almost surely no field of the ray algebra lies over `(0, 1)`, or the whole
package of a field over `(0, 1)` exists. -/
theorem hcase_of_stage [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η]
    (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hG : ∀ᵐ p ∂(I.G.lift η), SlicePL.GoodF (D η) Pf p) (hQK : ∀ v, (D η).ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw (D η) (Zs (D η) p) *ᵥ u) = Mw (D η) (Zs (D η) (γ • p)) *ᵥ u')
    (he : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ ((D η).e (Zs (D η) p)) =
        a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hΘm : ∀ f : C_c(ℝ × ℝ × (Fin dq → ℝ), ℝ), Measurable fun p =>
      ∫ z, f z ∂(ThC Pf D lab η φ p))
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hPidem : ∀ᵐ p ∂(I.G.lift η), Pf (Z0 I p) * Pf (Z0 I p) = Pf (Z0 I p))
    (hPeq : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ v, Pf (Z0 I p) *ᵥ v = 0 →
      Pf (Z0 I (γ • p)) *ᵥ I.G.ρ γ v = 0)
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiCL D lab p))
    (hΨc : ∀ᵐ p ∂(I.G.lift η), Continuous (PsiCL D lab p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞, lcOf I (qcP Pf) η (qcP Pf p) =
      c • ((ThC Pf D lab η φ p).prod (volume : Measure (Fin (dw + 1) → ℝ))).map
        (PsiCL D lab p))
    (hker : ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Fin dq → ℝ),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (ThC Pf D lab η φ p) → b = 0 ∧ d = 0)
    (horth : ∀ᵐ p ∂(I.G.lift η), ∀ w ∈ WOf (D η) p, vcOf (D η) p ⬝ᵥ w = 0) :
    (∀ᵐ p ∂(I.G.lift η), ∀ F ∈ rayAlgebra (ThC Pf D lab η φ p),
      prRA F ≠ ((0 : ℝ), (1 : ℝ))) ∨ Nonempty (FieldZeroOneRay Pf (D η) η φ) := by
  obtain ⟨W₀, hW₀⟩ := exists_projAlg_const I7 GD hdeck hPm hPc hlab hG hQK hW he hφ hφ1 hΘm
    hcompl hPidem hPeq hgood hΨe hΨc h77
  by_cases h01 : ((0 : ℝ), (1 : ℝ)) ∈ W₀
  · exact Or.inr (exists_fieldZeroOneRay I7 GD hdeck hPm hPc hlab hG hQK hW he hφ hφ1 hΘm hcompl
      hPidem hPeq hΨe hΨc h77 hker horth hW₀ h01)
  · left
    filter_upwards [hW₀] with p hp F hF hFe
    refine h01 ?_
    rw [← hp, ← hFe]
    exact Submodule.mem_map_of_mem (p := rayAlgSub (ThC Pf D lab η φ p)) hF

/-! ### The everywhere form of `hdeckχ` -/

/-- the points where the coset projection behaves under all deck maps (a condition on the
normalized component): deck-saturated, and saturated by enlarged cosets -/
def TPf (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) : Set I.G.Mt :=
  {p | ∀ γ' γ : I.G.Γ, Pf (Z0 I (γ' • p)) * Pf (Z0 I (γ' • p)) = Pf (Z0 I (γ' • p)) ∧
    Pf (Z0 I (γ • γ' • p)) * (Top35.ρM γ * (1 - Pf (Z0 I (γ' • p)))) = 0}

lemma Z0_deck (γ : I.G.Γ) (p : I.G.Mt) :
    Z0 I (γ • p) = SL2.aSL (nrm I (γ • p) - nrm I p) • γ • Z0 I p := by
  rw [Z0, Z0, I.G.deck_comm γ (SL2.aSL (nrm I p)) p, smul_smul, SL2.aSL_mul, sub_add_cancel]

/-- two points of one enlarged coset have the same component and the same normalization -/
lemma comp_nrm_deck_of_qcP (hdeck : I.G.DeckPermutesComponents) {p q : I.G.Mt}
    (hq : I.G.comp (Z0 I q) = I.G.comp (Z0 I p)) (γ : I.G.Γ) :
    nrm I (γ • q) - nrm I q = nrm I (γ • p) - nrm I p ∧
      I.G.comp (Z0 I (γ • q)) = I.G.comp (Z0 I (γ • p)) := by
  have h1 := hdeck γ _ _ hq
  have hn : ∀ x : I.G.Mt, nrm I (γ • Z0 I x) = nrm I (γ • x) - nrm I x := fun x => by
    rw [Z0, I.G.deck_comm, nrm_aSL]
  have h2 : nrm I (γ • q) - nrm I q = nrm I (γ • p) - nrm I p := by
    rw [← hn q, ← hn p]
    exact Top35.nrm_eq_of_comp h1
  refine ⟨h2, ?_⟩
  rw [Z0_deck, Z0_deck, h2, I.G.comp_a, I.G.comp_a, h1]

/-- **On `TPf` the deck action descends to the enlarged cosets everywhere** (tex 2675-2678: the
planes are carried to each other by the deck maps) -/
theorem qcP_deck_congr (hdeck : I.G.DeckPermutesComponents)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q') {p q : I.G.Mt} (hp : p ∈ TPf Pf)
    (hq : qcP Pf q = qcP Pf p) (γ : I.G.Γ) : qcP Pf (γ • q) = qcP Pf (γ • p) := by
  have hc : I.G.comp (Z0 I q) = I.G.comp (Z0 I p) := congrArg Prod.fst hq
  have hP : Pf (Z0 I q) = Pf (Z0 I p) := hPc _ _ hc
  have hx : Pf (Z0 I p) *ᵥ (I.G.dev (Z0 I q)).1 = Pf (Z0 I p) *ᵥ (I.G.dev (Z0 I p)).1 := by
    have h := congrArg Prod.snd hq
    simp only [qcP] at h
    rw [hP] at h
    exact h
  obtain ⟨hn, hc'⟩ := comp_nrm_deck_of_qcP hdeck hc γ
  have hdev : ∀ x : I.G.Mt, (I.G.dev (Z0 I (γ • x))).1 =
      Real.exp (nrm I (γ • x) - nrm I x) • (Top35.ρM γ *ᵥ (I.G.dev (Z0 I x)).1) := fun x => by
    rw [Z0_deck, I.G.dev_aSL, I.G.dev_deck, Top35.ρM_mulVec]
  refine Prod.ext hc' ?_
  show Pf (Z0 I (γ • q)) *ᵥ (I.G.dev (Z0 I (γ • q))).1 =
    Pf (Z0 I (γ • p)) *ᵥ (I.G.dev (Z0 I (γ • p))).1
  rw [hPc _ _ hc', hdev q, hdev p, hn, Matrix.mulVec_smul, Matrix.mulVec_smul]
  congr 1
  have h2 : Pf (Z0 I (γ • p)) * (Top35.ρM γ * (1 - Pf (Z0 I p))) = 0 := by
    simpa only [one_smul] using (hp 1 γ).2
  have h3 := congrArg (fun M => M *ᵥ ((I.G.dev (Z0 I q)).1 - (I.G.dev (Z0 I p)).1)) h2
  simp only [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_sub, hx, sub_self] at h3
  refine sub_eq_zero.1 (Eq.trans ?_ h3)
  abel

lemma smul_mem_TPf {p : I.G.Mt} (hp : p ∈ TPf Pf) (γ : I.G.Γ) : γ • p ∈ TPf Pf :=
  fun γ' γ'' => by
    have h := hp (γ' * γ) γ''
    simpa only [mul_smul] using h

/-- `TPf` is a union of enlarged cosets -/
lemma mem_TPf_of_qcP (hdeck : I.G.DeckPermutesComponents)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q') {p q : I.G.Mt} (hp : p ∈ TPf Pf)
    (hq : qcP Pf q = qcP Pf p) : q ∈ TPf Pf := fun γ' γ => by
  have hc : I.G.comp (Z0 I q) = I.G.comp (Z0 I p) := congrArg Prod.fst hq
  have h1 := (comp_nrm_deck_of_qcP hdeck hc γ').2
  have h2 := (comp_nrm_deck_of_qcP hdeck h1 γ).2
  rw [hPc _ _ h1, hPc _ _ h2]
  exact hp γ' γ

lemma measurableSet_TPf (hPm : Measurable Pf) : MeasurableSet (TPf Pf) := by
  have := I.G.countΓ
  have hZ : ∀ γ : I.G.Γ, Measurable fun p : I.G.Mt => Pf (Z0 I (γ • p)) := fun γ =>
    hPm.comp (measurable_Z0.comp (I.G.deck_cont γ).measurable)
  have hZ2 : ∀ γ γ' : I.G.Γ, Measurable fun p : I.G.Mt => Pf (Z0 I (γ • γ' • p)) := fun γ γ' => by
    have h := hZ (γ * γ')
    simpa only [mul_smul] using h
  have e : TPf Pf = ⋂ (γ' : I.G.Γ) (γ : I.G.Γ),
      {p : I.G.Mt | Pf (Z0 I (γ' • p)) * Pf (Z0 I (γ' • p)) = Pf (Z0 I (γ' • p))} ∩
        {p : I.G.Mt | Pf (Z0 I (γ • γ' • p)) * (Top35.ρM γ * (1 - Pf (Z0 I (γ' • p)))) = 0} := by
    ext p
    simp [TPf]
  rw [e]
  refine MeasurableSet.iInter fun γ' => MeasurableSet.iInter fun γ => ?_
  refine (measurableSet_eq_fun (measurable_matrix_mul (hZ γ') (hZ γ')) (hZ γ')).inter ?_
  exact measurableSet_eq_fun (measurable_matrix_mul (hZ2 γ γ') (measurable_matrix_mul
    measurable_const (measurable_const.sub (hZ γ')))) measurable_const

/-- **The everywhere form of "The multiplier is unchanged under recentering or transport" can be
arranged** (tex 2777).  From a multiplier that is constant on enlarged cosets and deck invariant
almost everywhere, a multiplier that is measurable, constant on enlarged cosets **everywhere** and
deck invariant **everywhere**, equal to the first almost everywhere: put `0` outside a measurable
conull set that is a union of cosets and of deck orbits.  So the everywhere-quantified hypotheses
`hχ`, `hdeckχ` of `Sheets717PL` and `Sheets717ModW` are satisfiable as soon as their
almost-everywhere forms are. -/
theorem exists_chi_everywhere (hdeck : I.G.DeckPermutesComponents) (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hPidem : ∀ᵐ p ∂(I.G.lift η), Pf (Z0 I p) * Pf (Z0 I p) = Pf (Z0 I p))
    (hPeq : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ v, Pf (Z0 I p) *ᵥ v = 0 →
      Pf (Z0 I (γ • p)) *ᵥ I.G.ρ γ v = 0)
    {χ : I.G.Mt → ℝ} (hχm : Measurable χ) (hχ : ∀ x y, qcP Pf x = qcP Pf y → χ x = χ y)
    (hdeckχ : ∀ᵐ p ∂(I.G.lift η), ∀ γ : I.G.Γ, χ (γ • p) = χ p) :
    ∃ χ' : I.G.Mt → ℝ, Measurable χ' ∧ (∀ x y, qcP Pf x = qcP Pf y → χ' x = χ' y) ∧
      (∀ (γ : I.G.Γ) x, χ' (γ • x) = χ' x) ∧ ∀ᵐ p ∂(I.G.lift η), χ' p = χ p := by
  classical
  have := I.G.countΓ
  set E : Set I.G.Mt := TPf Pf ∩ {p | ∀ γ : I.G.Γ, χ (γ • p) = χ p} with hE
  have hEm : MeasurableSet E := by
    refine (measurableSet_TPf hPm).inter ?_
    have e : {p : I.G.Mt | ∀ γ : I.G.Γ, χ (γ • p) = χ p} = ⋂ γ : I.G.Γ, {p | χ (γ • p) = χ p} := by
      ext p; simp
    rw [e]
    exact MeasurableSet.iInter fun γ =>
      measurableSet_eq_fun (hχm.comp (I.G.deck_cont γ).measurable) hχm
  have hEd : ∀ (γ : I.G.Γ) x, x ∈ E → γ • x ∈ E := fun γ x hx => by
    refine ⟨smul_mem_TPf hx.1 γ, fun γ' => ?_⟩
    rw [← mul_smul, hx.2, hx.2]
  have hEc : ∀ x y, qcP Pf x = qcP Pf y → y ∈ E → x ∈ E := fun x y h hy => by
    refine ⟨mem_TPf_of_qcP hdeck hPc hy.1 h, fun γ => ?_⟩
    rw [hχ _ _ (qcP_deck_congr hdeck hPc hy.1 h γ), hy.2 γ, hχ _ _ h]
  refine ⟨E.indicator χ, hχm.indicator hEm, fun x y h => ?_, fun γ x => ?_, ?_⟩
  · by_cases hy : y ∈ E
    · rw [indicator_of_mem hy, indicator_of_mem (hEc x y h hy), hχ x y h]
    · rw [indicator_of_notMem hy, indicator_of_notMem fun hx => hy (hEc y x h.symm hx)]
  · by_cases hx : x ∈ E
    · rw [indicator_of_mem hx, indicator_of_mem (hEd γ x hx), hx.2 γ]
    · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx (by
        simpa only [inv_smul_smul] using hEd γ⁻¹ _ h)]
  · filter_upwards [hdeckχ, ae_all_iff.2 fun γ' => I.ae_deck_of_ae η γ' hPidem,
      ae_all_iff.2 fun γ' => I.ae_deck_of_ae η γ' (ae_all_iff.2 hPeq)] with p h1 h2 h3
    refine indicator_of_mem (s := E) ⟨fun γ' γ => ⟨h2 γ', ?_⟩, h1⟩ χ
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Top35.ρM_mulVec]
    refine h3 γ' γ _ ?_
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, h2 γ', sub_self,
      Matrix.zero_mulVec]

/-! ### The step "A field with `r = 1`, `α ≥ 0`" on the pinned sheets -/

section OnePos

variable (I) in
/-- **(5.4) with its uniform rate** (tex 1855-1864: "Uniformly in `j` there are constants
`C, c, δ > 0` … Summation gives the simultaneous assertion for all sufficiently large `l` almost
surely").  `Cover.YperpEventually` lets the rate depend on the point; the step `r = 1`, `α ≥ 0`
of Lemma 7.17 needs one rate for almost every point. -/
def YperpUnif (η : Measure (unitAreaLocus A)) (κr : ℝ) : Prop :=
  ∀ᵐ y ∂(I.G.lift η), ∃ C : ℝ, ∀ᶠ l : ℕ in atTop, ∀ w : Fin I.G.V.dV → ℝ,
    I.G.V.Ωf w (I.G.dev y).2 = 0 →
      Real.exp (-(2 * (l : ℝ))) * I.G.harmQ (SL2.aSL (-(l : ℝ)) • y) w ≤
        (C * Real.exp (-(κr * l))) ^ 2 * I.G.harmQ y w

lemma YperpUnif.eventually {κr : ℝ} (hκ : 0 < κr) (h : YperpUnif I η κr) :
    ∀ᵐ y ∂(I.G.lift η), I.G.YperpEventually y :=
  h.mono fun _ ⟨C, hC⟩ => ⟨C, κr, hκ, hC⟩

/-- the Hodge bound of `ξ_j` decays at half the rate of (5.4) ("`|ξ_j|` decays exponentially at
compact returns, by (5.4)", tex 2754-2755) -/
theorem tendsto_exp_e0C {v : I.G.Mt → Fin I.G.V.dV → ℝ} {ξ0 : I.G.Mt → ℝ} {y : I.G.Mt} {κr C : ℝ}
    (hκ : 0 < κr) (hev : ∀ᶠ l : ℕ in atTop, ∀ w : Fin I.G.V.dV → ℝ,
      I.G.V.Ωf w (I.G.dev y).2 = 0 →
        Real.exp (-(2 * (l : ℝ))) * I.G.harmQ (SL2.aSL (-(l : ℝ)) • y) w ≤
          (C * Real.exp (-(κr * l))) ^ 2 * I.G.harmQ y w)
    (hperp : I.G.V.Ωf (v y) (I.G.dev y).2 = 0) :
    Tendsto (fun j : ℕ => Real.exp (κr / 2 * j) * e0C v ξ0 j y) atTop (𝓝 0) := by
  set w := W0 v ξ0 y
  have hw : I.G.V.Ωf w (I.G.dev y).2 = 0 := by
    simp only [w, W0, map_smul, LinearMap.smul_apply, hperp, smul_zero]
  have hlim : Tendsto (fun l : ℕ => |C| * Real.exp (-(κr / 2 * l)) *
      Real.sqrt (I.G.harmQ y w)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun l : ℕ => Real.exp (-(κr / 2 * l))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hκ))))
      simpa [Function.comp_def] using this
    simpa using (h1.const_mul |C|).mul_const (Real.sqrt (I.G.harmQ y w))
  refine squeeze_zero' (Eventually.of_forall fun l =>
    mul_nonneg (Real.exp_pos _).le (e0C_nonneg l y)) ?_ hlim
  filter_upwards [hev] with l hl
  have hl' := hl w hw
  have he : Real.exp (-(l : ℝ)) = Real.sqrt (Real.exp (-(2 * (l : ℝ)))) := by
    rw [show -(2 * (l : ℝ)) = -(l : ℝ) + -(l : ℝ) by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  have h2 : e0C v ξ0 l y ≤ |C| * Real.exp (-(κr * l)) * Real.sqrt (I.G.harmQ y w) := by
    rw [e0C, he, ← Real.sqrt_mul (Real.exp_pos _).le]
    calc Real.sqrt (Real.exp (-(2 * (l : ℝ))) * I.G.harmQ (SL2.aSL (-(l : ℝ)) • y) w)
        ≤ Real.sqrt ((C * Real.exp (-(κr * l))) ^ 2 * I.G.harmQ y w) := Real.sqrt_le_sqrt hl'
      _ = |C| * Real.exp (-(κr * l)) * Real.sqrt (I.G.harmQ y w) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos _)]
  calc Real.exp (κr / 2 * l) * e0C v ξ0 l y
      ≤ Real.exp (κr / 2 * l) * (|C| * Real.exp (-(κr * l)) * Real.sqrt (I.G.harmQ y w)) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = |C| * (Real.exp (κr / 2 * l) * Real.exp (-(κr * l))) * Real.sqrt (I.G.harmQ y w) := by
        ring
    _ = |C| * Real.exp (-(κr / 2 * l)) * Real.sqrt (I.G.harmQ y w) := by
        rw [← Real.exp_add]; congr 3; ring

lemma zetaOne_aSL (D₀ : I.CoordData dw dq) {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)}
    (hFv : ∀ x y, qcP Pf x = qcP Pf y → Fv x = Fv y) (k : ℤ) (s : ℝ) (q : I.G.Mt) :
    zetaOne D₀ Fv k (SL2.aSL s • q) = Real.exp s * zetaOne D₀ Fv k q := by
  simp only [zetaOne, SheetInputs.coordsN_aSL, hFv _ _ (SlicePL.qcP_aSL s q), norm_smul,
    Real.norm_eq_abs, Real.abs_exp]
  rw [Real.exp_add]
  ring

lemma measurable_zetaOne (D₀ : I.CoordData dw dq) {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)}
    (hFvm : Measurable Fv) (k : ℤ) : Measurable (zetaOne D₀ Fv k) := by
  have hc := measurable_coordsN D₀
  have hmv : Measurable fun y => D₀.ιQ *ᵥ ((Fv y).2.2.2 - (coordsN D₀ y).1.2.2) :=
    (continuous_const.matrix_mulVec continuous_id).measurable.comp
      (hFvm.snd.snd.snd.sub hc.fst.snd.snd)
  exact (hc.fst.fst.exp.smul hmv).norm

/-- **The sheets of a field with `r = 1` on the pinned maps** (tex 2766-2768, 2779-2801, 2809-2811),
for `ξ₀ = e^h (B + α t)`: outside a set `Eᶜ` that is null for all `η̃_j`, the inner sheets of the
atlas carry the data `OneSheetF`, for either sign of `α`. -/
theorem exists_oneSheets {hP : ProperModDeck I.G} [IsProbabilityMeasure η] (𝒜 : SheetAtlas I.G)
    (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q') (hV : 0 < I.G.V.dV)
    {D₀ : I.CoordData dw dq} (hG : ∀ᵐ p ∂(I.G.lift η), SlicePL.GoodF D₀ Pf p)
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw D₀ (Zs D₀ p) *ᵥ u) = Mw D₀ (Zs D₀ (γ • p)) *ᵥ u')
    (he : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ (D₀.e (Zs D₀ p)) =
        a • D₀.e (Zs D₀ (γ • p)) + Mw D₀ (Zs D₀ (γ • p)) *ᵥ ue)
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hPidem : ∀ᵐ p ∂(I.G.lift η), Pf (Z0 I p) * Pf (Z0 I p) = Pf (Z0 I p))
    (hPeq : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ v, Pf (Z0 I p) *ᵥ v = 0 →
      Pf (Z0 I (γ • p)) *ᵥ I.G.ρ γ v = 0)
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (horth : ∀ᵐ p ∂(I.G.lift η), ∀ w ∈ WOf D₀ p, vcOf D₀ p ⬝ᵥ w = 0)
    {α : ℝ} {Fc : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} (C : CosetField Pf D₀ η φ Fc 1 α) :
    ∃ (E : Set I.G.Mt) (χ' : I.G.Mt → ℝ), MeasurableSet E ∧
      (∀ j : ℕ, rhoLift I.G η j Eᶜ = 0) ∧
      (∀ x ∈ E, I.G.pr x ∈ I.G.good ∧ x ∈ deckComplete I.G ∧ GoodF D₀ Pf x) ∧ Measurable χ' ∧
      ∀ i : 𝒜.ι, ∃ S : OneSheetF hP η (PLone D₀ Pf C.Fv)
        (xiOne D₀ (fun x => (C.Fv x).2.2.1) α) (zetaOne D₀ C.Fv)
        (xiCoord D₀ (fun x => (C.Fv x).2.2.1) α) (zetaOne D₀ C.Fv 0)
        (e0C (vhOf D₀) (xiCoord D₀ (fun x => (C.Fv x).2.2.1) α)) α χ' χ',
        𝒜.In i ∩ E ⊆ S.sheet.I ∧ S.sheet.I ⊆ E := by
  classical
  have := measurableEq_idx GD
  obtain ⟨β, hdis⟩ := I.lcOf_spec (I.exists_fiberDis I7 η (measurable_qcP hPm))
  set B : I.G.Mt → ℝ := fun x => (C.Fv x).2.2.1 with hBdef
  set ξs := xiCoord D₀ B α with hξs
  have hBc : ∀ x y, qcP Pf x = qcP Pf y → B x = B y := fun x y h => by
    simp only [hBdef, C.hFv x y h]
  have hvc : ∀ x y, qcP Pf x = qcP Pf y → vcOf D₀ x = vcOf D₀ y :=
    fun _ _ h => vcOf_eq_of_qcP D₀ h
  have hF : ∀ᵐ p ∂(I.G.lift η), NFrame D₀ p := hG.mono fun _ h => h.1
  -- the coefficient is equivariant modulo `W`
  have heq0 : ∀ᵐ p ∂(I.G.lift η), p ∈ eqvModW (WOf D₀) (vcOf D₀) fun p => (Fc p).2.2.1 := by
    filter_upwards [StratumCharts.ae_lift_of_ae I.G η hgood,
      ae_all_iff.2 fun γ => I.ae_deck_of_ae η γ hF, ae_all_iff.2 he, C.hdeckF] with p h1 h2 h3 h4
    refine mem_eqvModW_stage h1 (fun γ => (h2 γ).complete0)
      (fun γ => e_ne_zero_of_full _ (h2 γ).2.1) fun γ => ?_
    obtain ⟨a, ha, ue, h⟩ := h3 γ
    exact ⟨a, ue, h, (h4 γ).2 a ue ha h⟩
  have heq : ∀ᵐ p ∂(I.G.lift η), p ∈ eqvModW (WOf D₀) (vcOf D₀) ξs :=
    ae_mem_eqvModW_congr (C.hξ.mono fun _ h => h.symm) heq0
  -- `‖ζ‖` is deck invariant
  have hζ1 : ∀ᵐ p ∂(I.G.lift η), zetaOne D₀ C.Fv 0 p = ‖D₀.ιQ *ᵥ (Fc p).2.2.2‖ := by
    filter_upwards [C.hζ] with p h
    unfold zetaOne
    rw [h, one_smul, Matrix.mulVec_smul]
  have hζd : ∀ᵐ p ∂(I.G.lift η), ∀ γ : I.G.Γ,
      zetaOne D₀ C.Fv 0 (γ • p) = zetaOne D₀ C.Fv 0 p := by
    filter_upwards [hζ1, ae_all_iff.2 fun γ => I.ae_deck_of_ae η γ hζ1, C.hdeckF] with p h1 h2 h3 γ
    rw [h1, h2 γ, (h3 γ).1]
  -- the set `E`
  have back : ∀ (n : ℕ) (p : I.G.Mt), SL2.aSL (-(n : ℝ)) • SL2.aSL (n : ℝ) • p = p :=
    fun n p => by rw [← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
  have f2 : ∀ (s : ℝ) (p : I.G.Mt), I.G.pr p ∈ I.G.good → I.G.pr (SL2.aSL s • p) ∈ I.G.good :=
    fun s p h => by rw [I.G.pr_smul]; exact (I.G.smul_mem_good_iff _ _).2 h
  have f3 : ∀ (s : ℝ) (p : I.G.Mt), p ∈ deckComplete I.G → SL2.aSL s • p ∈ deckComplete I.G :=
    fun s p h γ => by
      show I.G.comp (γ • SL2.aSL s • p) ∈ I.G.completeC
      rw [I.G.deck_comm]
      exact comp_aSL_complete (h γ) s
  have f4 : ∀ (s : ℝ) (p : I.G.Mt), GoodF D₀ Pf p → GoodF D₀ Pf (SL2.aSL s • p) :=
    fun s p h => goodF_of_comp_Z0 hPc (by rw [Z0_aSL]) h
  have f5 : ∀ (s : ℝ) (p : I.G.Mt), p ∈ eqvModW (WOf D₀) (vcOf D₀) ξs →
      SL2.aSL s • p ∈ eqvModW (WOf D₀) (vcOf D₀) ξs :=
    fun s p h => aSL_mem_eqvModW_xiCoord D₀ hBc α (WOf_aSL D₀) hvc s h
  have f6 : ∀ (s : ℝ) (p : I.G.Mt), (∀ w ∈ WOf D₀ p, vcOf D₀ p ⬝ᵥ w = 0) →
      ∀ w ∈ WOf D₀ (SL2.aSL s • p), vcOf D₀ (SL2.aSL s • p) ⬝ᵥ w = 0 :=
    fun s p h w hw => by
      rw [WOf_aSL] at hw
      rw [vcOf_eq_of_qcP D₀ (SlicePL.qcP_aSL (Pf := Pf) s p)]
      exact h w hw
  have f7 : ∀ (s : ℝ) (p : I.G.Mt),
      (∀ γ : I.G.Γ, zetaOne D₀ C.Fv 0 (γ • p) = zetaOne D₀ C.Fv 0 p) →
      ∀ γ : I.G.Γ, zetaOne D₀ C.Fv 0 (γ • SL2.aSL s • p) = zetaOne D₀ C.Fv 0 (SL2.aSL s • p) :=
    fun s p h γ => by
      rw [I.G.deck_comm, zetaOne_aSL D₀ C.hFv, zetaOne_aSL D₀ C.hFv, h γ]
  obtain ⟨E, hEm, hE, hEP⟩ := exists_E_of_ae_flow
    (P := fun p => p ∈ TN D₀ ∧ (I.G.pr p ∈ I.G.good ∧ p ∈ deckComplete I.G ∧ GoodF D₀ Pf p) ∧
      p ∈ eqvModW (WOf D₀) (vcOf D₀) ξs ∧ (∀ w ∈ WOf D₀ p, vcOf D₀ p ⬝ᵥ w = 0) ∧
      ∀ γ : I.G.Γ, zetaOne D₀ C.Fv 0 (γ • p) = zetaOne D₀ C.Fv 0 p)
    (by
      filter_upwards [ae_mem_TN hW hF, StratumCharts.ae_lift_of_ae I.G η hgood,
        ae_deckComplete I η hcompl, hG, heq, horth, hζd] with p h1 h2 h3 h4 h5 h6 h7
      exact ⟨h1, ⟨h2, h3, h4⟩, h5, h6, h7⟩)
    (fun n p ⟨h1, ⟨h2, h3, h4⟩, h5, h6, h7⟩ => by
      have g1 := aSL_mem_TN (-(n : ℝ)) _ h1
      have g2 := f2 (-(n : ℝ)) _ h2
      have g3 := f3 (-(n : ℝ)) _ h3
      have g4 := f4 (-(n : ℝ)) _ h4
      have g5 := f5 (-(n : ℝ)) _ h5
      have g6 := f6 (-(n : ℝ)) _ h6
      have g7 := f7 (-(n : ℝ)) _ h7
      rw [back] at g1 g2 g3 g4 g5 g6 g7
      exact ⟨g1, ⟨g2, g3, g4⟩, g5, g6, g7⟩)
  -- the multiplier, regular everywhere
  obtain ⟨χ', hχ'm, hχ'c, hχ'd, hχ'e⟩ := exists_chi_everywhere hdeck hPm hPc hPidem hPeq C.hχm
    C.hχ C.hdeckχ
  have hχ'def : ∀ᵐ p ∂(I.G.lift η), ∀ T, MeasurableSet T →
      ThN Pf D₀ η φ p (GfFlow C.Fv 1 p '' T) =
        ENNReal.ofReal (Real.exp (χ' p)) * ThN Pf D₀ η φ p T := by
    filter_upwards [C.hχdef, hχ'e] with p h1 h2
    rw [h2]
    exact h1
  -- the Hodge generator along the forward orbit
  have hmem : ∀ x ∈ E, ∀ j : ℕ, SL2.aSL (j : ℝ) • x ∈ eqvGood (vhOf D₀) ξs := fun x hx j =>
    mem_eqvGood_of_minimal (T := TN D₀) (fun γ p hp => smul_mem_TN γ p hp)
      (fun γ p hp => rho_mem_WOf_of_TW γ p hp.1) (fun q _ => vhOf_cls D₀ q)
      (fun _ hq => vhOf_min D₀ (nframe_of_mem_TN hq)) (aSL_mem_TN _ _ (hEP x hx).1)
      (f5 _ _ (hEP x hx).2.2.1)
  have hξa : ∀ (j : ℕ) (x : I.G.Mt), ξs (SL2.aSL (j : ℝ) • x) = Real.exp (j : ℝ) * ξs x :=
    fun j x => xiCoord_aSL D₀ hBc α _ x
  have hxiC : ∀ x ∈ E, ∀ j : ℕ, |xiC (vhOf D₀) ξs j x| =
      |ξs x| * ‖vhOf D₀ (SL2.aSL (j : ℝ) • x)‖ := fun x hx j => by
    rw [xiC, xi0Q, indicator_of_mem (hmem x hx j), hξa, ← mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_mul, abs_mul, abs_norm]
  -- the sheets
  have hsheet : ∀ i : 𝒜.ι, ∃ S : OneSheetF hP η (PLone D₀ Pf C.Fv) (xiOne D₀ B α)
      (zetaOne D₀ C.Fv) ξs (zetaOne D₀ C.Fv 0) (e0C (vhOf D₀) ξs) α χ' χ',
      𝒜.In i ∩ E ⊆ S.sheet.I ∧ S.sheet.I ⊆ E := by
    intro i
    obtain ⟨L, hL, hOL⟩ := 𝒜.cpt i
    obtain ⟨C₁, hC₁, hle⟩ := xi_le_C (hP := hP) (v := vhOf D₀) (ξ0 := ξs) hL
    obtain ⟨κ₁, hκ₁, hang⟩ := hangle_of_orth (W := WOf D₀) (vc := vcOf D₀) (S := 𝒜.In i ∩ E)
      fun x hx w hw => (hEP x hx.2).2.2.2.1 w hw
    have hbound : ∀ x ∈ 𝒜.In i ∩ E, ∀ j : ℕ, |xiOne D₀ B α j x| ≤
        (κ₁ + 1) * C₁ * e0C (vhOf D₀) ξs j (retBack hP j x) := by
      intro x hx j
      have h1 : ‖D₀.e (Zs D₀ x)‖ ≤ ‖vcOf D₀ x‖ :=
        norm_e_le_vcOf D₀ (nframe_of_mem_TN (hEP x hx.2).1).complete0
      have h2 : ‖vcOf D₀ (SL2.aSL (j : ℝ) • x)‖ ≤ κ₁ * ‖vhOf D₀ (SL2.aSL (j : ℝ) • x)‖ :=
        angle_of_class (WOf_aSL D₀) hvc (vhOf_cls D₀ _) (hang x hx)
      rw [hvc _ _ (SlicePL.qcP_aSL (j : ℝ) x)] at h2
      have h3 := hle j x (hOL (𝒜.sub i hx.1))
      rw [hxiC x hx.2 j] at h3
      have h4 : 0 ≤ e0C (vhOf D₀) ξs j (retBack hP j x) := e0C_nonneg _ _
      calc |xiOne D₀ B α j x| = |ξs x| * ‖D₀.e (Zs D₀ x)‖ := by
            rw [xiOne, abs_mul, abs_norm]
        _ ≤ |ξs x| * (κ₁ * ‖vhOf D₀ (SL2.aSL (j : ℝ) • x)‖) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
        _ = κ₁ * (|ξs x| * ‖vhOf D₀ (SL2.aSL (j : ℝ) • x)‖) := by ring
        _ ≤ κ₁ * (C₁ * e0C (vhOf D₀) ξs j (retBack hP j x)) :=
            mul_le_mul_of_nonneg_left h3 hκ₁
        _ ≤ (κ₁ + 1) * C₁ * e0C (vhOf D₀) ξs j (retBack hP j x) := by
            nlinarith [mul_nonneg hC₁.le h4]
    refine ⟨{ C := (κ₁ + 1) * C₁
              C_pos := mul_pos (by linarith) hC₁
              sheet := atlasOneSheet (hP := hP) 𝒜 i
                (e := fun j y => (κ₁ + 1) * C₁ * e0C (vhOf D₀) ξs j y) C.hF1 C.hFα
                (fun _ => rfl) hBc ((𝒜.mIn i).inter hEm) (fun x hx => (hEP x hx.2).2.1)
                (fun x hx j h => ?_) (fun x hx j => ?_) hbound I7 GD hPm hPc hG hdis φ
                (fun p => PsiN D₀ p) (ae_of_all _ fun _ => rfl)
                (C.h77N.mono fun p ⟨c, _, hc⟩ => ⟨c, hc⟩) C.hFvm C.hFv hχ'm hχ'c hχ'd hχ'def
              zeta_nonneg := fun _ _ _ => norm_nonneg _ },
      fun x hx => ⟨hx.1, hx⟩, fun x hx => hx.2.2⟩
    · -- `ne_of`
      obtain ⟨γ, hγ⟩ := exists_deck_retBack (hP := hP) (j := j) (hEP x hx.2).2.1.1
      intro h0
      have hN := nframe_of_mem_TN (hEP x hx.2).1
      have he0 : D₀.e (Zs D₀ x) ≠ 0 := by
        rw [← vcOf_eq_e_Zs D₀ hN.complete0 (e_ne_zero_of_full D₀ hN.2.1)]
        exact vcOf_ne_zero D₀ hV x
      have hx0 : ξs x = 0 := (mul_eq_zero.1 h0).resolve_right (norm_ne_zero_iff.2 he0)
      have h1 := (hmem x hx.2 j).2 γ
      rw [hξa, hx0, mul_zero, zero_smul, hγ] at h1
      exact h ((smul_eq_zero.1 h1).resolve_right (vhOf_ne_zero D₀ hV _))
    · -- `zeta_le`
      obtain ⟨γ, hγ⟩ := exists_deck_retBack (hP := hP) (j := j) (hEP x hx.2).2.1.1
      have h7 := f7 (j : ℝ) x (hEP x hx.2).2.2.2.2 γ
      show zetaOne D₀ C.Fv 0 x ≤ Real.exp (-(j : ℝ)) * zetaOne D₀ C.Fv 0 (retBack hP j x)
      rw [← hγ, h7, zetaOne_aSL D₀ C.hFv, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, one_mul]
  exact ⟨E, χ', hEm, hE, fun x hx => (hEP x hx).2.1, hχ'm, hsheet⟩

/-- **`FieldOnePosDataD` is constructed on the pinned sheets** (tex 2743-2771, 2779-2780,
2804-2811): for a field over `(1, α)` of the enlarged cosets, the maps `P_L = a_{-L} g_L`, the
chart-normalized `ξ`, `ζ`, the multiplier, and finitely many atlas sheets covering the conull
part of every compact set, for the coefficient `ξ₀ = e^h (B + α t)` (almost everywhere the
coefficient of the centred field).  Hypotheses besides the stage facts: `horth` (D/C) and (5.4)
with its uniform rate. -/
theorem exists_oneData {hP : ProperModDeck I.G} [IsProbabilityMeasure η] (𝒜 : SheetAtlas I.G)
    (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q') (hV : 0 < I.G.V.dV)
    {D₀ : I.CoordData dw dq} (hG : ∀ᵐ p ∂(I.G.lift η), SlicePL.GoodF D₀ Pf p)
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw D₀ (Zs D₀ p) *ᵥ u) = Mw D₀ (Zs D₀ (γ • p)) *ᵥ u')
    (he : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ (D₀.e (Zs D₀ p)) =
        a • D₀.e (Zs D₀ (γ • p)) + Mw D₀ (Zs D₀ (γ • p)) *ᵥ ue)
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hPidem : ∀ᵐ p ∂(I.G.lift η), Pf (Z0 I p) * Pf (Z0 I p) = Pf (Z0 I p))
    (hPeq : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ v, Pf (Z0 I p) *ᵥ v = 0 →
      Pf (Z0 I (γ • p)) *ᵥ I.G.ρ γ v = 0)
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (horth : ∀ᵐ p ∂(I.G.lift η), ∀ w ∈ WOf D₀ p, vcOf D₀ p ⬝ᵥ w = 0)
    {κr : ℝ} (hκ : 0 < κr) (hY : YperpUnif I η κr)
    {α : ℝ} {Fc : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} (C : CosetField Pf D₀ η φ Fc 1 α) :
    Nonempty (I.FieldOnePosDataD hP η α (xiCoord D₀ (fun x => (C.Fv x).2.2.1) α)) := by
  classical
  obtain ⟨E, χ', hEm, hE, hEg, hχ'm, hsheet⟩ := exists_oneSheets (hP := hP) 𝒜 I7 GD hdeck hPm hPc
    hV hG hW he hcompl hPidem hPeq hgood horth C
  set B : I.G.Mt → ℝ := fun x => (C.Fv x).2.2.1 with hBdef
  set ξs := xiCoord D₀ B α with hξs
  have hF : ∀ᵐ p ∂(I.G.lift η), NFrame D₀ p := hG.mono fun _ h => h.1
  choose S hS using hsheet
  have hξm : Measurable ξs := measurable_xiCoord D₀ C.hFvm.snd.snd.fst α
  exact ⟨{ κr := κr / 2
           hκr := half_pos hκ
           P := PLone D₀ Pf C.Fv
           ξ := xiOne D₀ B α
           ζn := zetaOne D₀ C.Fv
           hξm := fun j => measurable_xiOne GD D₀ C.hFvm.snd.snd.fst α j
           hζnm := measurable_zetaOne D₀ C.hFvm
           χ := χ'
           χ0 := χ'
           hχ0 := hχ'm
           ζ0n := zetaOne D₀ C.Fv 0
           hζ0 := measurable_zetaOne D₀ C.hFvm 0
           e := e0C (vhOf D₀) ξs
           he := measurable_e0C (measurable_vhOf GD D₀) hξm
           hdec := by
             filter_upwards [hY, hF] with y ⟨C₂, h1⟩ h2
             exact tendsto_exp_e0C hκ h1 (omega_vhOf D₀ h2)
           G₀ := E
           hG₀ := fun j => by
             rw [← Measure.map_apply (measurable_projRet hP j) hEm.compl,
               map_projRet hP η hgood j, ← rhoLift_natCast]
             exact hE j
           hsheets := fun K hK => by
             obtain ⟨F, hFc⟩ := 𝒜.cover K hK
             refine ⟨F.card, fun k => S (F.equivFin.symm k).1, ?_⟩
             rintro x ⟨hxK, hxE⟩
             obtain ⟨i, hiF, hxi⟩ := mem_iUnion₂.1 (hFc ⟨hxK, (hEg x hxE).1⟩)
             refine mem_iUnion.2 ⟨F.equivFin ⟨i, hiF⟩, ?_⟩
             show x ∈ (S (F.equivFin.symm (F.equivFin ⟨i, hiF⟩)).1).sheet.I
             rw [Equiv.symm_apply_apply]
             exact (hS i).1 ⟨hxi, hxE⟩ }⟩

end OnePos

section OnePosEnd

/-- the end of the step "A field with `r = 1`, `α ≥ 0`" (tex 2807-2811), for any coefficient that
does not vanish almost everywhere: the multiplier is trivial, and a fixed mass would reach a fixed
sheet with `0 < |ξ_J| → 0` (with `ξ₀ ≠ 0` a.e. as a hypothesis) -/
theorem false_of_oneData {η : Measure (unitAreaLocus A)} [SigmaFinite (I.G.lift η)]
    (hm0 : I.G.lift η ≠ 0) {α : ℝ} (hα : 0 ≤ α) {ξ0 : I.G.Mt → ℝ} (hξ0 : Measurable ξ0)
    (hξ0ne : ∀ᵐ p ∂(I.G.lift η), ξ0 p ≠ 0) (D : I.FieldOnePosDataB η α ξ0) : False := by
  have he : ∀ j, Measurable (Glue18.eOne D.e D.ζ0n j) := fun j =>
    (D.he j).add (measurable_const.mul (continuous_abs.measurable.comp D.hζ0))
  have hdm : ∀ L j, Measurable (Glue18.dispOne α D.ξ D.ζn L j) := fun L j =>
    (measurable_const.mul (continuous_abs.measurable.comp (D.hξm _))).add
      (measurable_const.mul (D.hζnm _))
  have hdec : ∀ᵐ y ∂(I.G.lift η), Tendsto (fun j => Glue18.eOne D.e D.ζ0n j y) atTop (𝓝 0) := by
    filter_upwards [D.hdec] with y hy
    refine Meas77.tendsto_eOne' ?_
    have hk : Tendsto (fun j : ℕ => Real.exp (-(D.κr * j))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop D.hκr)
    have := hk.mul hy
    simp only [zero_mul] at this
    refine this.congr fun j => ?_
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have h0 := ae_chi_eq_zero_L (I.G.lift η) D.φ D.ρ D.q D.hq 1 D.P D.χ D.χ0 D.hχ0
    (Glue18.dispOne α D.ξ D.ζn) hdm (Glue18.eOne D.e D.ζ0n) he hdec D.hret (fun C hC => by
      obtain ⟨N, S, hS⟩ := D.hsheets C hC
      exact ⟨N, fun i => (S i).toMultSheet, hS⟩)
  exact false_of_field_one_nonneg_L (I.G.lift η) hm0 D.φ D.ρ D.q D.hq D.P D.ξ D.ζn D.hξm ξ0
    D.ζ0n hξ0 D.hζ0 D.e D.he hα D.hκr hξ0ne D.hdec D.hret (fun C hC => by
      obtain ⟨N, S, hS⟩ := D.hsheets C hC
      exact ⟨N, fun i => (S i).toOneSheet D.hχ0 h0, hS⟩)

/-- **Step "A field with `r = 1`, `α ≥ 0`" of Lemma 7.17 for the centred stage rays** (tex
2804-2811): no measurable field is almost everywhere the unique element of the ray algebra over
`(1, α)`, `α ≥ 0`.  Everything about the field, its lifts and its sheets is constructed; the
hypotheses are the stage facts, the atlas (G), `hker` (tex 2729-2732), `horth` (D/C), (5.4) with
its uniform rate, Lemma 7.3 (`h73`, E) and the averages of `η` (`hgen`). -/
theorem no_field_one_pos {hP : ProperModDeck I.G} [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η] [IsFiniteMeasure μ] (𝒜 : SheetAtlas I.G)
    (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hG : ∀ᵐ p ∂(I.G.lift η), SlicePL.GoodF (D η) Pf p) (hQK : ∀ v, (D η).ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw (D η) (Zs (D η) p) *ᵥ u) = Mw (D η) (Zs (D η) (γ • p)) *ᵥ u')
    (he : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ ((D η).e (Zs (D η) p)) =
        a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hΘm : ∀ f : C_c(ℝ × ℝ × (Fin dq → ℝ), ℝ), Measurable fun p =>
      ∫ z, f z ∂(ThC Pf D lab η φ p))
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hPidem : ∀ᵐ p ∂(I.G.lift η), Pf (Z0 I p) * Pf (Z0 I p) = Pf (Z0 I p))
    (hPeq : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ v, Pf (Z0 I p) *ᵥ v = 0 →
      Pf (Z0 I (γ • p)) *ᵥ I.G.ρ γ v = 0)
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiCL D lab p))
    (hΨc : ∀ᵐ p ∂(I.G.lift η), Continuous (PsiCL D lab p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞, lcOf I (qcP Pf) η (qcP Pf p) =
      c • ((ThC Pf D lab η φ p).prod (volume : Measure (Fin (dw + 1) → ℝ))).map
        (PsiCL D lab p))
    (hker : ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Fin dq → ℝ),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (ThC Pf D lab η φ p) → b = 0 ∧ d = 0)
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good) (hsupp : η (μ.support)ᶜ = 0)
    (horth : ∀ᵐ p ∂(I.G.lift η), ∀ w ∈ WOf (D η) p, vcOf (D η) p ⬝ᵥ w = 0)
    {κr : ℝ} (hκ : 0 < κr) (hY : YperpUnif I η κr)
    (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z))
    (h73 : ∀ s : ℝ, s ≠ 0 → ∀ z ∈ I.G.V.K, ∀ R : I.G.RelTransDomain z,
      η.map (fun x => SL2.aSL s • R.map x) ≠ η)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hgen : ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂η) / T) atTop (𝓝 (∫ x, f x ∂μ)))
    {α : ℝ} (hα : 0 ≤ α) {Fc : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} (hFcm : Measurable Fc)
    (hFc : ∀ᵐ p ∂(I.G.lift η), Fc p ∈ rayAlgebra (ThC Pf D lab η φ p) ∧ prRA (Fc p) = (1, α) ∧
      ∀ F ∈ rayAlgebra (ThC Pf D lab η φ p), prRA F = (1, α) → F = Fc p) : False := by
  have := measurableEq_idx GD
  have := I7.standardBorel
  have := I.isLocallyFiniteMeasure_lift I7 η
  have hqm := measurable_qcP hPm
  have hF : ∀ᵐ p ∂(I.G.lift η), NFrame (D η) p := hG.mono fun _ h => h.1
  have h77fin := h77fin_lcOf I7 hqm hΨc h77
  obtain ⟨β, hdis⟩ := I.lcOf_spec (I.exists_fiberDis I7 η hqm)
  obtain ⟨C⟩ := exists_cosetField I7 GD hdeck hPm hPc hlab hG hQK hW he hφ hφ1 hΘm hcompl hPidem
    hPeq hΨe hΨc h77 hker hFcm hFc
  obtain ⟨Dt⟩ := exists_oneData (hP := hP) 𝒜 I7 GD hdeck hPm hPc (dV_pos_of_prob hsupp) hG hW he
    hcompl hPidem hPeq hgood horth hκ hY C
  have hslice : ∀ᵐ p ∂(I.G.lift η), ∀ F : ℝ × ℝ × ℝ × (Fin dq → ℝ), F.1 = 1 →
      F ∈ rayAlgebra (ThC Pf D lab η φ p) →
        ThC Pf D lab η φ p {x | F.2.1 * x.2.1 + F.2.2.1 = 0} = 0 := by
    filter_upwards [ae_slice_null_one I hR η h73 hgood hC hdis (ThC Pf D lab η φ) (PsiCL D lab)
      (Top37.measurable_PsiCL GD D lab) h77, hag1_PsiCL hlab hF hQK (ThC Pf D lab η φ)] with
      p h1 h2 F hF1 hFa
    exact h1 F hF1 hFa (h2 F hF1 hFa)
  have hne : ∀ᵐ p ∂(I.G.lift η), (Fc p).2.2.1 ≠ 0 :=
    ae_coef_ne_zero_one I η hdis φ hφ hφ1 (PsiCL D lab) hΨe h77fin (hcen_PsiCL hlab hF)
      (hrec_PsiCL I7 GD hPm hPc hlab hG) hker hslice Fc hFcm
      (hFc.mono fun p hp => ⟨hp.1, hp.2.1⟩)
  refine false_of_oneData (lift_ne_zero_of_prob η hsupp) hα
    (measurable_xiCoord (D η) C.hFvm.snd.snd.fst α) ?_ (Dt.toB hgood hgen)
  filter_upwards [hne, C.hξ] with p h1 h2
  rwa [← h2]

/-- **The field `hdataPos` of the Lemma 7.17 bundles is a theorem** under the hypotheses of
`no_field_one_pos`: there is no such field, so the data asked for one are given vacuously. -/
theorem hdataPos_of_stage {hP : ProperModDeck I.G} [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η] [IsFiniteMeasure μ] (𝒜 : SheetAtlas I.G)
    (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hG : ∀ᵐ p ∂(I.G.lift η), SlicePL.GoodF (D η) Pf p) (hQK : ∀ v, (D η).ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw (D η) (Zs (D η) p) *ᵥ u) = Mw (D η) (Zs (D η) (γ • p)) *ᵥ u')
    (he : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ ((D η).e (Zs (D η) p)) =
        a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hΘm : ∀ f : C_c(ℝ × ℝ × (Fin dq → ℝ), ℝ), Measurable fun p =>
      ∫ z, f z ∂(ThC Pf D lab η φ p))
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hPidem : ∀ᵐ p ∂(I.G.lift η), Pf (Z0 I p) * Pf (Z0 I p) = Pf (Z0 I p))
    (hPeq : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ v, Pf (Z0 I p) *ᵥ v = 0 →
      Pf (Z0 I (γ • p)) *ᵥ I.G.ρ γ v = 0)
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiCL D lab p))
    (hΨc : ∀ᵐ p ∂(I.G.lift η), Continuous (PsiCL D lab p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞, lcOf I (qcP Pf) η (qcP Pf p) =
      c • ((ThC Pf D lab η φ p).prod (volume : Measure (Fin (dw + 1) → ℝ))).map
        (PsiCL D lab p))
    (hker : ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Fin dq → ℝ),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (ThC Pf D lab η φ p) → b = 0 ∧ d = 0)
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good) (hsupp : η (μ.support)ᶜ = 0)
    (horth : ∀ᵐ p ∂(I.G.lift η), ∀ w ∈ WOf (D η) p, vcOf (D η) p ⬝ᵥ w = 0)
    {κr : ℝ} (hκ : 0 < κr) (hY : YperpUnif I η κr)
    (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z))
    (h73 : ∀ s : ℝ, s ≠ 0 → ∀ z ∈ I.G.V.K, ∀ R : I.G.RelTransDomain z,
      η.map (fun x => SL2.aSL s • R.map x) ≠ η)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hgen : ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂η) / T) atTop (𝓝 (∫ x, f x ∂μ))) :
    ∀ α : ℝ, 0 ≤ α → ∀ Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ), Measurable Fv →
      (∀ᵐ p ∂(I.G.lift η), Fv p ∈ rayAlgebra (theta77 φ (PsiCL D lab p)
          (lcOf I (qcP Pf) η (qcP Pf p))) ∧ prRA (Fv p) = (1, α) ∧
        ∀ F ∈ rayAlgebra (theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))),
          prRA F = (1, α) → F = Fv p) →
      Nonempty (I.FieldOnePosDataD hP η α fun p => (Fv p).2.2.1) :=
  fun α hα Fv hFvm hFv => (no_field_one_pos (hP := hP) 𝒜 I7 GD hdeck hPm hPc hlab hG hQK hW he hφ
    hφ1 hΘm hcompl hPidem hPeq hΨe hΨc h77 hker hgood hsupp horth hκ hY hR h73 hC hgen hα hFvm
    hFv).elim

end OnePosEnd

end Sat6L717
end Thm18
end RationalBilliards
