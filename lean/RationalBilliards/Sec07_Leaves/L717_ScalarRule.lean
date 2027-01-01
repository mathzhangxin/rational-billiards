/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.L717_ScalarClass
import RationalBilliards.Sec07_Leaves.CanonicalProjections

/-!
# Lemma 7.17: the scalar rule for the coefficient of the field over `(0, 1)`

"The projected space is unchanged by (7.8) and by deck changes. … Each vector has a unique lift,
hence its field is equivariant" (tex 2740–2745): if the ray of the measure at `y` is the image of
the ray at `x` under an element `(r₀, a, 0, w₀)` of `𝒢`, the coefficient is multiplied by `a`
(`xi0Ray_of_ray_smul`); hence the rule for the centred rays under a deck change.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix CompactlySupported BoundedContinuousFunction

namespace RationalBilliards
namespace Sheets717Scalar

set_option linter.unusedSectionVars false

/-! ### 1. The coefficient `xi0Ray` under an element of `𝒢` -/

section Abstract

open RayStage StageForecastV3 Meas77 StratumExp ExperimentCore

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q]

/-- a field of the ray algebra of `Θ₁` is carried by `g` to a field of the ray algebra of any
measure whose ray is `g • ray Θ₁` -/
theorem adF_mem_of_ray_smul {Θ₁ Θ₂ : Measure (ℝ × ℝ × Q)} (g : GPar Q)
    (hray : ray Θ₂ = g • ray Θ₁) {F : ℝ × ℝ × ℝ × Q} (hF : F ∈ rayAlgebra Θ₁) :
    Top21.adF g.1 F ∈ rayAlgebra Θ₂ := by
  rw [smul_ray] at hray
  obtain ⟨c, hc0, hct, hc⟩ := Quotient.exact (s := raySetoid Q) hray
  have hmem := Top21.adF_mem_rayAlgebra (g := g.1) hF
  rw [← Top21.rayAlgebra_smul _ hc0 hct, ← hc] at hmem
  exact hmem

/-- the same for the fields over `(0, 1)` -/
theorem adF_mem_fieldsB {Θ₁ Θ₂ : Measure (ℝ × ℝ × Q)} (g : GPar Q)
    (hray : ray Θ₂ = g • ray Θ₁) {F : ℝ × ℝ × ℝ × Q} (hF : F ∈ fieldsB Θ₁) :
    Top21.adF g.1 F ∈ fieldsB Θ₂ :=
  ⟨adF_mem_of_ray_smul g hray hF.1, hF.2⟩

open Classical in
/-- if there is no field over `(0, 1)`, `xi0Ray` is `0` -/
theorem xi0Ray_eq_zero_of_empty {Θ : Ω → Measure (ℝ × ℝ × Q)} {x : Ω}
    (h : ∀ F, F ∉ fieldsB (Θ x)) : xi0Ray Θ x = 0 := by
  have hno : ∀ c : ℚ, x ∉ setLt Θ (c : ℝ) := fun c ⟨F, hF, _⟩ => h F hF
  unfold xi0Ray
  simp only [hno, ↓reduceIte, iInf_top, EReal.toReal_top]

open Classical in
/-- if two fields over `(0, 1)` have different coefficients, the coefficients fill the line and
`xi0Ray` is `0` -/
theorem xi0Ray_eq_zero_of_two {Θ : Ω → Measure (ℝ × ℝ × Q)}
    [∀ x, IsFiniteMeasureOnCompacts (Θ x)] {x : Ω} {F₁ F₂ : ℝ × ℝ × ℝ × Q}
    (h₁ : F₁ ∈ fieldsB (Θ x)) (h₂ : F₂ ∈ fieldsB (Θ x)) (hne : F₁.2.2.1 ≠ F₂.2.2.1) :
    xi0Ray Θ x = 0 := by
  have hall : ∀ c : ℚ, x ∈ setLt Θ (c : ℝ) := by
    intro c
    set s : ℝ := ((c : ℝ) - 1 - F₁.2.2.1) / (F₂.2.2.1 - F₁.2.2.1) with hs
    have hd : F₂.2.2.1 - F₁.2.2.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have hmem : F₁ + s • (F₂ - F₁) ∈ rayAlgSub (Θ x) :=
      (rayAlgSub (Θ x)).add_mem h₁.1
        ((rayAlgSub (Θ x)).smul_mem s ((rayAlgSub (Θ x)).sub_mem h₂.1 h₁.1))
    obtain ⟨r₁, α₁, b₁, d₁⟩ := F₁
    obtain ⟨r₂, α₂, b₂, d₂⟩ := F₂
    have e₁ := h₁.2
    have e₂ := h₂.2
    simp only [mem_ofPred_eq, prRA_apply, Prod.mk.injEq] at e₁ e₂
    obtain ⟨rfl, rfl⟩ := e₁
    obtain ⟨rfl, rfl⟩ := e₂
    refine ⟨_, ⟨hmem, ?_⟩, ?_⟩
    · simp only [mem_ofPred_eq, prRA_apply, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk,
        sub_self, smul_zero, add_zero]
    · show b₁ + s • (b₂ - b₁) < (c : ℝ)
      have : b₁ + s • (b₂ - b₁) = (c : ℝ) - 1 := by
        rw [hs, smul_eq_mul]
        simp only at hd
        field_simp
        ring
      rw [this]
      linarith
  have key : (⨅ c : ℚ, if x ∈ setLt Θ c then (((c : ℝ) : EReal)) else ⊤) = ⊥ := by
    refine (EReal.eq_bot_iff_forall_lt _).2 fun y => ?_
    obtain ⟨q, hq⟩ := exists_rat_lt y
    refine lt_of_le_of_lt (iInf_le _ q) ?_
    simp only [hall q, ↓reduceIte]
    exact EReal.coe_lt_coe_iff.2 hq
  unfold xi0Ray
  rw [key, EReal.toReal_bot]

open Classical in
/-- `xi0Ray` at `x` depends on the measure at `x` only -/
theorem xi0Ray_congr {Θ Θ' : Ω → Measure (ℝ × ℝ × Q)} {x : Ω} (h : Θ x = Θ' x) :
    xi0Ray Θ x = xi0Ray Θ' x := by
  have hc : ∀ c : ℝ, x ∈ setLt Θ c ↔ x ∈ setLt Θ' c := fun c => by
    show (fieldsB (Θ x) ∩ _).Nonempty ↔ (fieldsB (Θ' x) ∩ _).Nonempty
    rw [h]
  unfold xi0Ray
  simp only [hc]

/-- **The scalar rule, abstract form**: if the ray at `y` is the image of the ray at `x` under an
element `g` of `𝒢` whose time translation vanishes, then `xi0Ray` at `y` is the time factor of
`g` times `xi0Ray` at `x`.  No hypothesis on the kernel: where the coefficient is not unique, or
where no field over `(0, 1)` exists, both sides are `0`. -/
theorem xi0Ray_of_ray_smul {Θ : Ω → Measure (ℝ × ℝ × Q)}
    [∀ x, IsFiniteMeasureOnCompacts (Θ x)] {x y : Ω} (g : GPar Q) (hg : g.1.2.2.1 = 0)
    (hray : ray (Θ y) = g • ray (Θ x)) :
    xi0Ray Θ y = g.1.2.1 * xi0Ray Θ x := by
  have hray' : ray (Θ x) = g⁻¹ • ray (Θ y) := by rw [hray, inv_smul_smul]
  have hB : ∀ F : ℝ × ℝ × ℝ × Q, (Top21.adF g.1 F).2.2.1 = g.1.2.1 * F.2.2.1 := fun F => by
    simp only [Top21.adF, hg, mul_zero, sub_zero]
  have hB' : ∀ F : ℝ × ℝ × ℝ × Q, F ∈ fieldsB (Θ y) →
      (Top21.adF (g⁻¹).1 F).2.2.1 = (g⁻¹).1.2.1 * F.2.2.1 - (g⁻¹).1.2.2.1 := fun F hF => by
    have e := hF.2
    obtain ⟨r, α, b, d⟩ := F
    simp only [mem_ofPred_eq, prRA_apply, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp only [Top21.adF, one_mul]
  by_cases h0 : ∃ F, F ∈ fieldsB (Θ x)
  · obtain ⟨F, hF⟩ := h0
    by_cases hu : ∀ F' ∈ fieldsB (Θ x), F'.2.2.1 = F.2.2.1
    · rw [xi0Ray_eq hF rfl hu]
      refine xi0Ray_eq (adF_mem_fieldsB g hray hF) (hB F) fun G hG => ?_
      have h1 := hu _ (adF_mem_fieldsB g⁻¹ hray' hG)
      have h2 := hu _ (adF_mem_fieldsB g⁻¹ hray' (adF_mem_fieldsB g hray hF))
      rw [hB' G hG] at h1
      rw [hB' _ (adF_mem_fieldsB g hray hF), hB F] at h2
      have h3 : (g⁻¹).1.2.1 * G.2.2.1 = (g⁻¹).1.2.1 * (g.1.2.1 * F.2.2.1) := by linarith
      exact mul_left_cancel₀ (g⁻¹).2 h3
    · push Not at hu
      obtain ⟨F', hF', hne⟩ := hu
      rw [xi0Ray_eq_zero_of_two hF' hF hne, mul_zero]
      refine xi0Ray_eq_zero_of_two (adF_mem_fieldsB g hray hF') (adF_mem_fieldsB g hray hF) ?_
      rw [hB, hB]
      exact fun h => hne (mul_left_cancel₀ g.2 h)
  · push Not at h0
    rw [xi0Ray_eq_zero_of_empty h0, mul_zero]
    exact xi0Ray_eq_zero_of_empty fun G hG => h0 _ (adF_mem_fieldsB g⁻¹ hray' hG)

end Abstract

end Sheets717Scalar

namespace Thm18
namespace Sheets717Scalar

/-! ### 2. Deck changes of the coordinates, with the time factor named -/

section Deck

open Dynamics Moduli GeomCoords StratumInputs StageForecastV3 LabelMeas StratumExp ExperimentCore
open Centered Units2 SectionToBox Glue18 Meas77 RaysV3 BackwardMoments
open _root_.RationalBilliards.Ray717E Thm18.Ray717E SheetInputs Stage717
open _root_.RationalBilliards.Sheets717Scalar

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- **`Stage717.deck_PsiN` with the time factor of the element of `𝒢` named** (same proof, the
scalar `a` and the free part `u_e` of the frame change given): the deck change acts on the time
coordinate of (7.7) by `t ↦ e^{r} a t + const` with `r = nrm (γ p) - nrm p`.  Hypotheses as in
`Stage717.deck_PsiN` (G: `hdeck`; D: `hp`, `hγ`, `hQK`, `hW`, `hea`). -/
theorem deck_PsiN_scal (hdeck : I.G.DeckPermutesComponents) {D : I.CoordData dw dq} {p : I.G.Mt}
    {γ : I.G.Γ} (hp : NFrame D p) (hγ : NFrame D (γ • p)) (hQK : ∀ v, D.ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ u, ∃ u', I.G.ρ γ (Mw D (Zs D p) *ᵥ u) = Mw D (Zs D (γ • p)) *ᵥ u')
    {a : ℝ} (ha : a ≠ 0) {ue : Fin (dw + 1) → ℝ}
    (hea : I.G.ρ γ (D.e (Zs D p)) = a • D.e (Zs D (γ • p)) + Mw D (Zs D (γ • p)) *ᵥ ue) :
    ∃ (gd : StageForecastV3.GPar (Fin dq → ℝ))
      (Ad : (Fin (dw + 1) → ℝ) →ₗ[ℝ] (Fin (dw + 1) → ℝ))
      (bd : ℝ × ℝ × (Fin dq → ℝ) → Fin (dw + 1) → ℝ),
      LinearMap.det Ad ≠ 0 ∧ Measurable bd ∧
      gd.1.2.1 = Real.exp (nrm I (γ • p) - nrm I p) * a ∧
      ∀ v u, γ • PsiN D p (v, u) = PsiN D (γ • p) (gd • v, Ad u + bd v) := by
  obtain ⟨Tw, hTw⟩ := exists_mat_of_forall
    ((I.G.ρ γ).toLinearMap ∘ₗ (Mw D (Zs D p)).mulVecLin) (Mw D (Zs D (γ • p))).mulVecLin hW
  have hρM : ∀ u, I.G.ρ γ (Mw D (Zs D p) *ᵥ u) = Mw D (Zs D (γ • p)) *ᵥ (Tw *ᵥ u) := fun u => by
    simpa only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearEquiv.coe_toLinearMap]
      using hTw u
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = nrm I (γ • p) - nrm I p := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp r := ⟨_, rfl⟩
  have hE0 : E ≠ 0 := hE ▸ (Real.exp_pos r).ne'
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = coordsN D p := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = coordsN D (γ • p) := ⟨_, rfl⟩
  have hdet : Tw.det ≠ 0 := by
    have hinj : Function.Injective Tw.mulVec := fun u u' huu => by
      refine Mw_injective D hp.full_Zs ((I.G.ρ γ).injective ?_)
      rw [hρM, hρM, huu]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)).ne_zero
  obtain ⟨gd, hgda, hgd⟩ : ∃ gd : StageForecastV3.GPar (Fin dq → ℝ), gd.1.2.1 = E * a ∧
      ∀ v : ℝ × ℝ × (Fin dq → ℝ), gd • v = (v.1 + -r, E * a * v.2.1 + (c1.1.2.1 - E * a * c0.1.2.1),
        E • v.2.2 + (c1.1.2.2 - E • c0.1.2.2)) := by
    let g0 : StageForecastV3.GPar (Fin dq → ℝ) :=
      ⟨(-r, E * a, c1.1.2.1 - E * a * c0.1.2.1, c1.1.2.2 - E • c0.1.2.2), mul_ne_zero hE0 ha⟩
    refine ⟨g0, rfl, fun v => (GPar.smul_def g0 v).trans ?_⟩
    simp only [g0, gAct, neg_neg, ← hE]
  refine ⟨gd, (E • Tw).mulVecLin,
    fun v => c1.2 - E • (c0.1.2.1 • ue + Tw *ᵥ c0.2) + (E * v.2.1) • ue, ?_, by fun_prop,
    by rw [hgda, hE, hr], ?_⟩
  · rw [Matrix.det_mulVecLin, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hE0) hdet
  rintro ⟨h, t, z⟩ u
  rw [hgd]
  simp only [Matrix.mulVecLin_apply]
  refine I.G.eq_of_dev_fst_eq (RayStage.comp_PsiN_complete hγ _) ?_ ?_
  · -- components
    rw [hdeck γ _ _ (hp.psiN_apply h t z u).1, (hγ.psiN_apply _ _ _ _).1]
    have h1 : I.G.comp (SL2.aSL h • Zs D p) = I.G.comp (SL2.aSL h • Z0 I p) := by
      rw [I.G.comp_a, I.G.comp_a, hp.comp_Zs]
    rw [hdeck γ _ _ h1, I.G.comp_a, hγ.comp_Zs, ← I.G.comp_a, Z0, Z0,
      I.G.deck_comm γ (SL2.aSL h), I.G.deck_comm γ (SL2.aSL (nrm I p)) p, smul_smul, smul_smul,
      SL2.aSL_mul, SL2.aSL_mul]
    congr 3
    rw [hr]; ring
  · -- first rows
    have hxp : (I.G.dev (Zs D p)).1 = (I.G.dev (Z0 I p)).1 -
        (c0.1.2.1 • D.e (Zs D p) + D.ιQ *ᵥ c0.1.2.2 + Mw D (Zs D p) *ᵥ c0.2) := by
      rw [← Z_cz, hp.Z_Zs, hc0, cz_coordsN, hp.dev_Zs, cOf, StratumInputs.CoordData.Mm,
        Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    have hxγ : (I.G.dev (Zs D (γ • p))).1 = (I.G.dev (Z0 I (γ • p))).1 -
        (c1.1.2.1 • D.e (Zs D (γ • p)) + D.ιQ *ᵥ c1.1.2.2 + Mw D (Zs D (γ • p)) *ᵥ c1.2) := by
      rw [← Z_cz, hγ.Z_Zs, hc1, cz_coordsN, hγ.dev_Zs, cOf, StratumInputs.CoordData.Mm,
        Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    have hx0 : (I.G.dev (Z0 I (γ • p))).1 = E • I.G.ρ γ (I.G.dev (Z0 I p)).1 := by
      rw [dev_Z0, dev_Z0, I.G.dev_deck, map_smul, smul_smul, hE, ← Real.exp_add, hr,
        sub_add_cancel]
    have hQ : ∀ v, I.G.ρ γ (D.ιQ *ᵥ v) = D.ιQ *ᵥ v := fun v => I.G.ρ_K γ _ (hQK v)
    have hEh : Real.exp h = Real.exp (h + -r) * E := by
      rw [hE, ← Real.exp_add]; congr 1; ring
    rw [I.G.dev_deck, (hp.psiN_apply h t z u).2, (hγ.psiN_apply _ _ _ _).2, hxp, hxγ, hx0, hEh,
      Matrix.smul_mulVec]
    have key := deck_alg (I.G.ρ γ).toLinearMap D.ιQ.mulVecLin (Mw D (Zs D p)).mulVecLin
      (Mw D (Zs D (γ • p))).mulVecLin Tw.mulVecLin hQ hρM hea (Real.exp (h + -r)) E t
      c0.1.2.1 c1.1.2.1 (I.G.dev (Z0 I p)).1 z c0.1.2.2 c1.1.2.2 u c0.2 c1.2
    simp only [Matrix.mulVecLin_apply, LinearEquiv.coe_toLinearMap] at key
    exact key

/-- **`Stage717.deck_PsiC` with the element of `𝒢` named**: for the centred coordinates the deck
change acts on the time coordinate by `t ↦ a t` exactly, with `a` the scalar of the frame change
(the factor `e^{r}` of `deck_PsiN_scal` is absorbed by the two recenterings, and the origin goes
to the origin).  Hypotheses as in `Stage717.deck_PsiC`. -/
theorem deck_PsiC_scal (hdeck : I.G.DeckPermutesComponents) {D : I.CoordData dw dq} {p : I.G.Mt}
    {γ : I.G.Γ} (hp : NFrame D p) (hγ : NFrame D (γ • p)) (hQK : ∀ v, D.ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ u, ∃ u', I.G.ρ γ (Mw D (Zs D p) *ᵥ u) = Mw D (Zs D (γ • p)) *ᵥ u')
    {a : ℝ} (ha : a ≠ 0) {ue : Fin (dw + 1) → ℝ}
    (hea : I.G.ρ γ (D.e (Zs D p)) = a • D.e (Zs D (γ • p)) + Mw D (Zs D (γ • p)) *ᵥ ue) :
    ∃ (gd : StageForecastV3.GPar (Fin dq → ℝ))
      (Ad : (Fin (dw + 1) → ℝ) →ₗ[ℝ] (Fin (dw + 1) → ℝ))
      (bd : ℝ × ℝ × (Fin dq → ℝ) → Fin (dw + 1) → ℝ),
      LinearMap.det Ad ≠ 0 ∧ Measurable bd ∧ gd.1.2.1 = a ∧
      ∀ v u, γ • PsiC D p (v, u) = PsiC D (γ • p) (gd • v, Ad u + bd v) := by
  obtain ⟨g, Ad, bd, hA, hb, hga, hk⟩ := deck_PsiN_scal hdeck hp hγ hQK hW ha hea
  set a₁ := Real.exp (-(coordsN D p).1.1)
  set a₂ := Real.exp (-(coordsN D (γ • p)).1.1)
  have ha₂ : a₂ ≠ 0 := (Real.exp_pos _).ne'
  refine ⟨(cenG (coordsN D (γ • p)).1)⁻¹ * g * cenG (coordsN D p).1, (a₂⁻¹ * a₁) • Ad,
    fun v => a₂⁻¹ • (Ad (coordsN D p).2 + bd (cenG (coordsN D p).1 • v) - (coordsN D (γ • p)).2),
    ?_, ?_, ?_, fun v u => deck_of_recenter (fun x => γ • x) g _ _ Ad bd ha₂ _ _ hk
      (fun _ _ => rfl) (fun _ _ => rfl) v u⟩
  · rw [LinearMap.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (inv_ne_zero ha₂) (Real.exp_pos _).ne')) hA
  · have hg : Measurable fun v : ℝ × ℝ × (Fin dq → ℝ) => cenG (coordsN D p).1 • v :=
      measurable_gAct' _
    exact ((measurable_const.add (hb.comp hg)).sub_const _).const_smul a₂⁻¹
  · show (Real.exp (- -nrm I (γ • p)))⁻¹ * g.1.2.1 * Real.exp (- -nrm I p) = a
    rw [hga, neg_neg, neg_neg, Real.exp_sub]
    have h1 := (Real.exp_pos (nrm I (γ • p))).ne'
    have h2 := (Real.exp_pos (nrm I p)).ne'
    field_simp

end Deck

/-! ### 3. The scalar rule for `xi0Ray` of the centred rays -/

section Rule

open Dynamics Moduli GeomCoords StratumInputs StageForecastV3 LabelMeas StratumExp ExperimentCore
open Centered Units2 SectionToBox Glue18 Meas77 RaysV3 BackwardMoments
open _root_.RationalBilliards.Ray717E Thm18.Ray717E SheetInputs Stage717
open _root_.RationalBilliards.Sheets717Scalar Sheets717ModW

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- on a full frame the scalar direction does not vanish -/
lemma e_ne_zero_of_full (D : I.CoordData dw dq) {q : I.G.Mt} (hq : D.Full q) : D.e q ≠ 0 := by
  intro h0
  have h1 : D.Z q *ᵥ (Pi.single (Sum.inr (Sum.inl ())) (1 : ℝ)) = D.e q := by
    rw [Matrix.mulVec_single_one]
    rfl
  have h2 := D.Lm_Z_mulVec hq (Pi.single (Sum.inr (Sum.inl ())) (1 : ℝ))
  rw [h1, h0, Matrix.mulVec_zero] at h2
  have h3 := congrFun h2 (Sum.inr (Sum.inl ()))
  simp at h3

/-- **The scalar rule at a point** (tex 2744–2745, "Each vector has a unique lift, hence its field
is equivariant"): if the frame change under the deck map `γ` at `p` is
`ρ_γ e(p) = a e(γ p) + M_W u_e` with `a ≠ 0`, then the coefficient of the field over `(0, 1)` of
the centred rays satisfies `xi0Ray(γ p) = a · xi0Ray(p)`, whatever the free part `u_e`. Hypotheses:
`hdeck` (G); `hp`, `hγ`, `hQK`, `hW`, `hea` (D, as in `Stage717.deck_PsiC`); `hemb`, `hemb₂` (G:
the centred charts are measurable embeddings); `h77` ((7.7) at `p` with a finite constant); `hl₂`
(the leaf at `γ p` is a positive finite multiple of the deck image of the leaf at `p`:
`In717Repair.ae_leaf_transport_sigma`); `hΘp`, `hΘγ` name the two rays.  No hypothesis on the
kernel of the ray algebra and none on the existence of a field. -/
theorem xi0Ray_deck_PsiC (hdeck : I.G.DeckPermutesComponents) {D : I.CoordData dw dq}
    {Θ : I.G.Mt → Measure (ℝ × ℝ × (Fin dq → ℝ))} [∀ x, IsFiniteMeasureOnCompacts (Θ x)]
    {p : I.G.Mt} {γ : I.G.Γ}
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    {l l₂ : Measure I.G.Mt}
    (hΘp : Θ p = theta77 φ (PsiC D p) l) (hΘγ : Θ (γ • p) = theta77 φ (PsiC D (γ • p)) l₂)
    (hp : NFrame D p) (hγ : NFrame D (γ • p)) (hQK : ∀ v, D.ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ u, ∃ u', I.G.ρ γ (Mw D (Zs D p) *ᵥ u) = Mw D (Zs D (γ • p)) *ᵥ u')
    {a : ℝ} (ha : a ≠ 0) {ue : Fin (dw + 1) → ℝ}
    (hea : I.G.ρ γ (D.e (Zs D p)) = a • D.e (Zs D (γ • p)) + Mw D (Zs D (γ • p)) *ᵥ ue)
    (hemb : MeasurableEmbedding (PsiC D p)) (hemb₂ : MeasurableEmbedding (PsiC D (γ • p)))
    (h77 : ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ l = c₀ • ((theta77 φ (PsiC D p) l).prod volume).map (PsiC D p))
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) (hl₂ : l₂ = c • l.map (deckEquiv I γ)) :
    RayStage.xi0Ray Θ (γ • p) = a * RayStage.xi0Ray Θ p := by
  obtain ⟨gd, Ad, bd, hA, hb, hga, hk⟩ := deck_PsiC_scal hdeck hp hγ hQK hW ha hea
  have h1 : PsiC D (γ • p) (gd • (0 : ℝ × ℝ × (Fin dq → ℝ)), Ad 0 + bd 0) =
      PsiC D (γ • p) (0, 0) := by
    rw [← hk 0 0, PsiC_zero hp, PsiC_zero hγ]
  have h0 : gd • (0 : ℝ × ℝ × (Fin dq → ℝ)) = 0 := congrArg Prod.fst (hemb₂.injective h1)
  rw [GPar.smul_def] at h0
  have ht : gd.1.2.1 * (0 : ℝ) + gd.1.2.2.1 = 0 := congrArg (fun y => y.2.1) h0
  have hgb : gd.1.2.2.1 = 0 := by simpa using ht
  have hray : ray (Θ (γ • p)) = gd • ray (Θ p) := by
    rw [hΘp, hΘγ]
    exact Top21.ray_theta77_deck φ hφ hφ1 hemb hemb₂ h77 (deckEquiv I γ) hc0 hct hl₂ gd Ad hA bd
      hb (fun v u => hk v u)
  rw [xi0Ray_of_ray_smul gd hgb hray, hga]

variable {η : Measure (unitAreaLocus A)} {D : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {B : Type} [MeasurableSpace B] {qc : I.G.Mt → B}

/-- **The scalar rule for the stage, almost everywhere** (for scalars `a ≠ 0`): for every deck map
`γ`, at almost every centre, `xi0Ray(γ p) = a · xi0Ray(p)` for every scalar `a ≠ 0` and free part
`u_e` of the frame change. Hypotheses: `hdeck` (G); `hlab`, `hF`, `hQK`, `hW`; `hΨe` (G: charts are
measurable embeddings a.e.); `h77fin`; `htr` (the leaves are carried to each other by the deck maps
up to a positive finite factor, `In717Repair.ae_leaf_transport_sigma`). -/
theorem hsc_PsiCL (hdeck : I.G.DeckPermutesComponents)
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hF : ∀ᵐ p ∂(I.G.lift η), NFrame (D η) p) (hQK : ∀ v, (D η).ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw (D η) (Zs (D η) p) *ᵥ u) = Mw (D η) (Zs (D η) (γ • p)) *ᵥ u')
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiCL D lab p))
    (h77fin : ∀ᵐ p ∂(I.G.lift η), ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ lcOf I qc η (qc p) =
      c₀ • ((theta77 φ (PsiCL D lab p) (lcOf I qc η (qc p))).prod volume).map (PsiCL D lab p))
    (htr : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      lcOf I qc η (qc (γ • p)) = c • (lcOf I qc η (qc p)).map (deckEquiv I γ))
    (γ : I.G.Γ) :
    ∀ᵐ p ∂(I.G.lift η), ∀ (a : ℝ) (ue : Fin (dw + 1) → ℝ), a ≠ 0 →
      I.G.ρ γ ((D η).e (Zs (D η) p)) =
        a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue →
      RayStage.xi0Ray (fun q => theta77 φ (PsiCL D lab q) (lcOf I qc η (qc q))) (γ • p) =
        a * RayStage.xi0Ray (fun q => theta77 φ (PsiCL D lab q) (lcOf I qc η (qc q))) p := by
  filter_upwards [hlab, hF, I.ae_deck_of_ae η γ hF, hW γ, hΨe, I.ae_deck_of_ae η γ hΨe, h77fin,
    htr γ] with p h1 h2 h3 h4 h5 h6 h7 ⟨c, hc0, hct, hl⟩ a ue ha hea
  have e1 : PsiCL D lab p = PsiC (D η) p := by
    show PsiC (D (lab (I.G.pr p))) p = _
    rw [h1]
  have e2 : PsiCL D lab (γ • p) = PsiC (D η) (γ • p) := by
    show PsiC (D (lab (I.G.pr (γ • p)))) (γ • p) = _
    rw [I.G.pr_deck, h1]
  rw [e1] at h5 h7
  rw [e2] at h6
  refine xi0Ray_deck_PsiC hdeck φ hφ hφ1
    (Θ := fun q => theta77 φ (PsiCL D lab q) (lcOf I qc η (qc q))) ?_ ?_ h2 h3 hQK h4 ha hea h5
    h6 h7 hc0 hct hl
  · show theta77 φ (PsiCL D lab p) _ = _
    rw [e1]
  · show theta77 φ (PsiCL D lab (γ • p)) _ = _
    rw [e2]

/-- **Almost every point lies in `eqvModW` for the stage frames and `ξ₀ = xi0Ray` of the centred
rays** (by `hsc_PsiCL`). Further hypotheses: `hgood` (D), `he`. Completeness and `e ≠ 0` are
derived from the frame conditions `hF` (`NFrame.complete0`, `e_ne_zero_of_full`). -/
theorem ae_mem_eqvModW_xi0Ray (hdeck : I.G.DeckPermutesComponents)
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hF : ∀ᵐ p ∂(I.G.lift η), NFrame (D η) p) (hQK : ∀ v, (D η).ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw (D η) (Zs (D η) p) *ᵥ u) = Mw (D η) (Zs (D η) (γ • p)) *ᵥ u')
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiCL D lab p))
    (h77fin : ∀ᵐ p ∂(I.G.lift η), ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ lcOf I qc η (qc p) =
      c₀ • ((theta77 φ (PsiCL D lab p) (lcOf I qc η (qc p))).prod volume).map (PsiCL D lab p))
    (htr : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      lcOf I qc η (qc (γ • p)) = c • (lcOf I qc η (qc p)).map (deckEquiv I γ))
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (he : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ ((D η).e (Zs (D η) p)) =
        a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue) :
    ∀ᵐ p ∂(I.G.lift η), p ∈ eqvModW (WOf (D η)) (vcOf (D η))
      (RayStage.xi0Ray fun q => theta77 φ (PsiCL D lab q) (lcOf I qc η (qc q))) := by
  have hc : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), I.G.comp (Z0 I (γ • p)) ∈ I.G.completeC :=
    fun γ => (I.ae_deck_of_ae η γ hF).mono fun _ hp => hp.complete0
  have hne : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), (D η).e (Z0 I (γ • p)) ≠ 0 :=
    fun γ => (I.ae_deck_of_ae η γ hF).mono fun _ hp => e_ne_zero_of_full _ hp.2.1
  filter_upwards [StratumCharts.ae_lift_of_ae I.G η hgood, ae_all_iff.2 hc, ae_all_iff.2 hne,
    ae_all_iff.2 he,
    ae_all_iff.2 (hsc_PsiCL hdeck φ hφ hφ1 hlab hF hQK hW hΨe h77fin htr)] with p h1 h2 h2' h3 h4
  refine mem_eqvModW_stage h1 h2 h2' fun γ => ?_
  obtain ⟨a, ha, ue, h⟩ := h3 γ
  exact ⟨a, ue, h, h4 γ a ue ha h⟩

/-- **The exact deck equivariance of `xi0Ray · v_h` for the Hodge generator**, for `ξ₀ = xi0Ray`
of the centred rays and the representative `v_h` of least Hodge norm of the chart generator modulo
`W` on a deck-invariant set `T ⊆ TW` of full measure (`hcls`, `hmin`: D, definition of `v_h`). -/
theorem hξeq_xi0Ray (hdeck : I.G.DeckPermutesComponents)
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hF : ∀ᵐ p ∂(I.G.lift η), NFrame (D η) p) (hQK : ∀ v, (D η).ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw (D η) (Zs (D η) p) *ᵥ u) = Mw (D η) (Zs (D η) (γ • p)) *ᵥ u')
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiCL D lab p))
    (h77fin : ∀ᵐ p ∂(I.G.lift η), ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ lcOf I qc η (qc p) =
      c₀ • ((theta77 φ (PsiCL D lab p) (lcOf I qc η (qc p))).prod volume).map (PsiCL D lab p))
    (htr : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      lcOf I qc η (qc (γ • p)) = c • (lcOf I qc η (qc p)).map (deckEquiv I γ))
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (he : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ ((D η).e (Zs (D η) p)) =
        a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue)
    {vh : I.G.Mt → Fin I.G.V.dV → ℝ}
    {T : Set I.G.Mt} (hT : ∀ (γ : I.G.Γ) p, p ∈ T → γ • p ∈ T) (hTW : T ⊆ TW (D η))
    (hTη : ∀ᵐ p ∂(I.G.lift η), p ∈ T)
    (hcls : ∀ q ∈ T, vh q - vcOf (D η) q ∈ WOf (D η) q)
    (hmin : ∀ q ∈ T, ∀ w ∈ WOf (D η) q, I.G.harmQ q (vh q) ≤ I.G.harmQ q (vh q + w))
    (γ : I.G.Γ) :
    ∀ᵐ p ∂(I.G.lift η),
      RayStage.xi0Ray (fun q => theta77 φ (PsiCL D lab q) (lcOf I qc η (qc q))) (γ • p) •
          vh (γ • p) =
        RayStage.xi0Ray (fun q => theta77 φ (PsiCL D lab q) (lcOf I qc η (qc q))) p •
          I.G.ρ γ (vh p) :=
  hξeq_of_modW hT (fun γ p hp => rho_mem_WOf_of_TW γ p (hTW hp)) hcls hmin hTη
    (ae_mem_eqvModW_xi0Ray hdeck φ hφ hφ1 hlab hF hQK hW hΨe h77fin htr hgood he) γ

/-! ### 4. The leaf facts in the form of the stage, and `hξeq` at the level of the builder -/

open In717Repair in
/-- the leaves of the enlarged disintegration are carried to each other by the deck maps, up to
a positive finite factor (the step `htr` of `Ray717E.In717E.lemma717Given`, stated alone) -/
theorem htr_lcOf [IsFiniteMeasure η] (I7 : Sec7Inputs I.G) [MeasurableEq B] (hqc : Measurable qc)
    (τd : I.G.Γ → B ≃ᵐ B) (hτd : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), qc (γ • p) = τd γ (qc p))
    (γ : I.G.Γ) :
    ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      lcOf I qc η (qc (γ • p)) = c • (lcOf I qc η (qc p)).map (deckEquiv I γ) := by
  have := I7.standardBorel
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨β, hdis⟩ := I.lcOf_spec (I.exists_fiberDis I7 η hqc)
  exact ae_leaf_transport_sigma hdis (deckEquiv I γ) (map_lift_deckEquiv η γ) (τd γ) (hτd γ)

/-- (7.7) with a finite constant at almost every centre (the step `h77fin` of
`Ray717E.In717E.lemma717Given`, stated alone) -/
theorem h77fin_lcOf [IsFiniteMeasure η] (I7 : Sec7Inputs I.G) [MeasurableEq B]
    (hqc : Measurable qc) {n w : ℕ} {φ : (Fin w → ℝ) → ℝ≥0∞}
    {Ψ : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt}
    (hΨc : ∀ᵐ p ∂(I.G.lift η), Continuous (Ψ p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lcOf I qc η (qc p) = c • ((theta77 φ (Ψ p) (lcOf I qc η (qc p))).prod
        (volume : Measure (Fin w → ℝ))).map (Ψ p)) :
    ∀ᵐ p ∂(I.G.lift η), ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ lcOf I qc η (qc p) =
      c₀ • ((theta77 φ (Ψ p) (lcOf I qc η (qc p))).prod volume).map (Ψ p) := by
  have := I7.standardBorel
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨β, hdis⟩ := I.lcOf_spec (I.exists_fiberDis I7 η hqc)
  have hrad : ∀ᵐ p ∂(I.G.lift η), ∀ K, IsCompact K → lcOf I qc η (qc p) K ≠ ∞ := by
    filter_upwards [F77.ae_comp_of_ae_base hdis (F77.ae_isLocallyFiniteMeasure_leaf' hdis)]
      with p hp K hK
    exact hK.measure_lt_top.ne
  exact ae_h77_fin hΨc hrad h77

/-- **The same from the data of a stage**: for `ξ₀ = xi0Ray` of the centred rays over the enlarged
cosets `qcP Pf` and the Hodge generator `v_h`. Hypotheses: `I7`, `GD`, `hdeck` (G); `hPm`, `hPc`,
`hlab`, `hG`, `hQK`, `hW`, `he`, `hPidem`, `hPeq`: D; `hcompl`: E, Lemma 7.2 a.s.; `hgood`: D), the
chart facts in the form of `Stage717.In717F.lemma717Given` (`hΨe`, `hΨc`: G; `h77`: E, (7.7)), and
the definition of `v_h` on a deck-invariant set `T ⊆ TW` of full measure (`hcls`, `hmin`: D). -/
theorem hξeq_stage_xi0Ray [IsFiniteMeasure η] (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents)
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hG : ∀ᵐ p ∂(I.G.lift η), SlicePL.GoodF (D η) Pf p) (hQK : ∀ v, (D η).ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw (D η) (Zs (D η) p) *ᵥ u) = Mw (D η) (Zs (D η) (γ • p)) *ᵥ u')
    (he : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ ((D η).e (Zs (D η) p)) =
        a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue)
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hPidem : ∀ᵐ p ∂(I.G.lift η), Pf (Z0 I p) * Pf (Z0 I p) = Pf (Z0 I p))
    (hPeq : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ v, Pf (Z0 I p) *ᵥ v = 0 →
      Pf (Z0 I (γ • p)) *ᵥ I.G.ρ γ v = 0)
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiCL D lab p))
    (hΨc : ∀ᵐ p ∂(I.G.lift η), Continuous (PsiCL D lab p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞, lcOf I (qcP Pf) η (qcP Pf p) =
      c • ((theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))).prod
        (volume : Measure (Fin (dw + 1) → ℝ))).map (PsiCL D lab p))
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    {vh : I.G.Mt → Fin I.G.V.dV → ℝ}
    {T : Set I.G.Mt} (hT : ∀ (γ : I.G.Γ) p, p ∈ T → γ • p ∈ T) (hTW : T ⊆ TW (D η))
    (hTη : ∀ᵐ p ∂(I.G.lift η), p ∈ T)
    (hcls : ∀ q ∈ T, vh q - vcOf (D η) q ∈ WOf (D η) q)
    (hmin : ∀ q ∈ T, ∀ w ∈ WOf (D η) q, I.G.harmQ q (vh q) ≤ I.G.harmQ q (vh q + w))
    (γ : I.G.Γ) :
    ∀ᵐ p ∂(I.G.lift η),
      RayStage.xi0Ray (fun q => theta77 φ (PsiCL D lab q) (lcOf I (qcP Pf) η (qcP Pf q)))
          (γ • p) • vh (γ • p) =
        RayStage.xi0Ray (fun q => theta77 φ (PsiCL D lab q) (lcOf I (qcP Pf) η (qcP Pf q))) p •
          I.G.ρ γ (vh p) := by
  have := measurableEq_idx GD
  exact hξeq_xi0Ray hdeck φ hφ hφ1 hlab (hG.mono fun _ h => h.1) hQK hW hΨe
    (h77fin_lcOf I7 (measurable_qcP hPm) hΨc h77)
    (htr_lcOf I7 (measurable_qcP hPm) (Top36.τdD Pf GD hdeck hPm)
      (Top36.ae_qcP_deckD Pf GD hdeck hPm hPc η hcompl hPidem hPeq))
    hgood he hT hTW hTη hcls hmin γ

/-! ### 5. The coefficient along the diagonal flow (for a fixed coordinate datum) -/

/-- at a centre of label `η` the coefficient of the stage rays (`PsiCL`, datum of the label of
the centre) is the coefficient of the rays of the fixed datum `D η` -/
theorem xi0Ray_PsiCL_eq_of_lab (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞) {p : I.G.Mt}
    (h1 : lab (I.G.pr p) = η) :
    RayStage.xi0Ray (fun q => theta77 φ (PsiCL D lab q) (lcOf I qc η (qc q))) p =
      RayStage.xi0Ray (fun q => theta77 φ (PsiC (D η) q) (lcOf I qc η (qc q))) p := by
  refine xi0Ray_congr ?_
  show theta77 φ (PsiC (D (lab (I.G.pr p))) p) _ = _
  rw [h1]

end Rule

/-! ### 6. The builder with the scalar rule proved -/

section Builder

open Dynamics Moduli GeomCoords StratumInputs StageForecastV3 LabelMeas StratumExp ExperimentCore
open Centered Units2 SectionToBox Glue18 Meas77 RaysV3 BackwardMoments
open _root_.RationalBilliards.Ray717E Thm18.Ray717E SheetInputs Stage717
open Sheets717 In717Repair GeomIn717 Sheets717D Sheets717ModW

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ}

open Classical in
/-- the chart generator of the stage frames is measurable -/
lemma measurable_vcOf {dw dq : ℕ} (D : I.CoordData dw dq) : Measurable (vcOf D) := by
  have he : Measurable fun x => D.e (Z0 I x) := D.measurable_e.comp measurable_Z0
  show Measurable fun x => if D.e (Z0 I x) = 0 then (fun _ => (1 : ℝ)) else D.e (Z0 I x)
  exact Measurable.ite (he (measurableSet_singleton 0)) measurable_const he

end Builder

end Sheets717Scalar
end Thm18
end RationalBilliards
