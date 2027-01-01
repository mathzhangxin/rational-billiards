/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec02_Criterion.ErgodicDecomposition
import RationalBilliards.Sec07_Leaves.LateReturns
import RationalBilliards.Sec12_Closing.ClosingSetting

/-!
# Lemma 5.6 and Lemma 7.2 for almost every label

(5.4) holds eventually at every lift of almost every point (`ae_yperp_of_inputs`, Lemma 5.6),
`Λ_ℓ > 0` for `1 ≤ ℓ ≤ n` (`Λ_pos`, Theorem 1.11), and almost every label lives on complete
components with one branch (`ae_label_good_complete`). Also the sheets of Lemma 7.17 for a field
with `r = 1`. Paper: tex 646, 2839, 2681–2683.
-/

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli SectionToBox AssemblyLambda

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

namespace StratumInputs

open LabelMeas

variable (I : StratumInputs 𝔐 μ)

/-- **`Λ_ℓ > 0` for `1 ≤ ℓ ≤ n`** (Theorem 1.11: `Λ_ℓ = λ_2 + ⋯ + λ_{ℓ+1}` and the exponents
`λ_2, …, λ_{n+1}` of the top half of the spectrum on `B` are positive): the hypotheses `hΛ`
(`0 < ℓ < n`) and `hΛ'` (`1 ≤ k ≤ n`) of the producers of Sections 9–11. -/
theorem Λ_pos [IsProbabilityMeasure μ] {l : ℕ} (hl0 : 0 < l) (hl : 2 * l ≤ I.G.V.N - 2) :
    0 < I.Λ l := by
  obtain ⟨hp0, htop1, -⟩ := I.kzI.top
  have hp := I.le_p
  rw [Λ_eq_psum, sub_pos]
  unfold psum
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin I.kzI.spec.p)),
      0 ≤ if (i : ℕ) < l + 1 then I.kzI.spec.χ i else 0 := by
    intro i _
    split_ifs with hi
    · exact (I.χ_pos i (by omega)).le
    · exact le_rfl
  have h1p : 1 < I.kzI.spec.p := by omega
  have hsub : ({⟨0, hp0⟩, ⟨1, h1p⟩} : Finset (Fin I.kzI.spec.p)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hnn i hi)
  have hne : (⟨0, hp0⟩ : Fin I.kzI.spec.p) ≠ ⟨1, h1p⟩ := by simp [Fin.ext_iff]
  rw [Finset.sum_pair hne] at hle
  have h0 : (0 : ℕ) < l + 1 := by omega
  have h1 : (1 : ℕ) < l + 1 := by omega
  simp only [h0, h1, ↓reduceIte, htop1] at hle
  have := I.χ_pos ⟨1, h1p⟩ (by simp; omega)
  linarith

/-- **(5.4) at every lift of `ν`-almost every point** (`hyν`, tex 1856–1863), from the hypotheses
of Theorem 1.10 and the listed inputs: `ae_yperpEventually` (Lemma 5.6 almost surely) over the
class `{(a_{-s})_* ν : s ≥ 0}` with the moment bound (2.2) (`sysmoment`, input `hlen`), the rates
`Λ_b` for `b ≤ N - 2` and `0` above (`NormRates` from `normRates_backwardClass_of_oseledets`,
inputs `FI`, `O`), the good locus from the heights (input `hmb`); the case
`dim B + dim K = 0` directly (the contraction hypothesis is trivial).  Same glue as
`ae_complete_of_inputs`; inputs classified there. -/
theorem ae_yperp_of_inputs [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (FI : FlatInputs I.G) (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) :
    ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.YperpEventually p := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  have hgoodν := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  by_cases hdr : 1 ≤ I.G.V.N - 2 + I.G.V.r
  swap
  · -- `dim B + dim K = 0`: the contraction hypothesis holds trivially (as in
    -- `ae_complete_of_dim_zero`)
    have : IsEmpty (Fin (I.G.V.N - 2 + I.G.V.r)) := ⟨fun i => by have := i.2; omega⟩
    have hext : ∀ (h : SL(2, ℝ)) (x : unitAreaLocus A),
        extNormSq 1 (I.G.relCocycle.M h x) = 0 := by
      intro h x
      have hempty : {r : ℝ | ∃ P : Matrix (Fin (I.G.V.N - 2 + I.G.V.r)) (Fin 1) ℝ,
          gramDet P = 1 ∧ r = gramDet (I.G.relCocycle.M h x * P)} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun r ⟨P, hP, _⟩ => ?_
        have h0 : gramDet P = 0 := by
          rw [gramDet, Matrix.det_unique]
          simp [Matrix.mul_apply]
        rw [h0] at hP
        exact zero_ne_one hP
      unfold extNormSq
      rw [hempty, Real.sSup_empty]
    filter_upwards [hgoodν] with x hx p hp
    have hsec : I.G.YperpEventually (I.G.sec x) :=
      I.G.yperpEventually_of_contraction hrow hx one_pos le_rfl
        (Eventually.of_forall fun l => by rw [hext, Real.sqrt_zero]; positivity)
    obtain ⟨γ, hγ⟩ := I.G.fiber (I.G.sec x) p (by rw [I.G.pr_sec x hx.2, hp])
      (by rw [I.G.pr_sec x hx.2]; exact hx.1)
    rw [← hγ]
    exact I.G.yperpEventually_deck γ hsec
  let F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun a => 𝔐.height hg hκ a.1
  have hF : ∀ a : 𝔐.excludedLoci x₀, IsRegularHeight a.1 (F a) := fun a =>
    𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  choose Cb hCb hH using fun a : 𝔐.excludedLoci x₀ => hheight a.1 a.2
  obtain ⟨C, hC, hCs⟩ := BackwardMoments.sysmoment hg hκ 𝔐 hlen ν hsys ν ENNReal.one_ne_top
    (by rw [one_smul])
  let Λ' : ℕ → ℝ := fun b => if b ≤ I.G.V.N - 2 then I.Λ b else 0
  have hΛ' : ∀ b, 0 ≤ Λ' b := fun b => by
    by_cases hb : b ≤ I.G.V.N - 2
    · simp only [Λ', hb, ↓reduceIte]; exact I.Λ_nonneg hb
    · simp only [Λ', hb, ↓reduceIte, le_refl]
  have hΛ0 : Λ' 0 < 1 := by
    simp only [Λ', Nat.zero_le, ↓reduceIte, I.Λ_zero, zero_lt_one]
  have hΛ1 : Λ' 1 < 1 := by
    by_cases h1 : 1 ≤ I.G.V.N - 2
    · simp only [Λ', h1, ↓reduceIte]; exact I.Λ_one_lt
    · simp only [Λ', h1, ↓reduceIte, zero_lt_one]
  have hnorm := RelCocycle.normRates_congr (Λ := I.Λ) (Λ' := Λ') _ _
    (fun b hb => by simp only [Λ', hb, ↓reduceIte])
    (Cover.normRates_backwardClass_of_oseledets I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F
      hF ⟨∅, Or.inl rfl⟩ O ν hU hgoodν Cb hCb (fun j a => hH a j))
  have h0 : SL2.aSL 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [SL2.aSL, SL2.a]
  have hνν : backwardClass ν ν := ⟨0, le_rfl, by
    have e : (fun x : unitAreaLocus A => SL2.aSL (-0) • x) = id :=
      funext fun x => by rw [neg_zero, h0, one_smul]; rfl
    rw [e, Measure.map_id]⟩
  exact I.ae_yperpEventually hg hκ (backwardClass ν)
    (fun ρ h => backwardClass_prob measurable_smul_unitArea ν h)
    (fun ρ h s => backwardClass_map measurable_smul_unitArea h (Nat.cast_nonneg s)) hC
    (by rintro ρ ⟨s, hs, rfl⟩; exact hCs s hs) Λ' hΛ' hnorm hΛ0 hΛ1 hdr hrow ν hνν hgoodν

end StratumInputs

end Thm18

namespace Glue18

/-- **Constant Jacobian in the free coordinate.**  For a fibered map
`(x, u) ↦ (g x, M u + b x)` with `M` linear invertible, the image of `Θ ⊗ du` is
`|det M|⁻¹ (g_* Θ) ⊗ du`. -/
theorem map_prod_fibered_affine {E : Type*} [MeasurableSpace E] {w : ℕ} (Θ : Measure E)
    [SFinite Θ] {g : E → E} (hg : Measurable g) (M : (Fin w → ℝ) ≃ₗ[ℝ] (Fin w → ℝ))
    {b : E → Fin w → ℝ} (hb : Measurable b) :
    (Θ.prod (volume : Measure (Fin w → ℝ))).map (fun p => (g p.1, M p.2 + b p.1)) =
      ENNReal.ofReal |(LinearMap.det (M : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ)))⁻¹| •
        (Θ.map g).prod volume := by
  have hMc : Continuous (M : (Fin w → ℝ) → (Fin w → ℝ)) :=
    (M : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ)).continuous_of_finiteDimensional
  have hMm : Measurable (M : (Fin w → ℝ) → (Fin w → ℝ)) := hMc.measurable
  have hT1 : Measurable fun p : E × (Fin w → ℝ) => (p.1, M p.2 + b p.1) :=
    measurable_fst.prodMk ((hMm.comp measurable_snd).add (hb.comp measurable_fst))
  have hdet : LinearMap.det (M : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ)) ≠ 0 :=
    (LinearEquiv.isUnit_det' M).ne_zero
  set c := ENNReal.ofReal |(LinearMap.det (M : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ)))⁻¹|
  have step1 : (Θ.prod (volume : Measure (Fin w → ℝ))).map
      (fun p => (p.1, M p.2 + b p.1)) = c • Θ.prod volume := by
    ext S hS
    rw [Measure.map_apply hT1 hS, _root_.smul_apply, smul_eq_mul,
      Measure.prod_apply (hT1 hS), Measure.prod_apply hS, ← lintegral_const_mul' _ _
        ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    have e : Prod.mk x ⁻¹' ((fun p : E × (Fin w → ℝ) => (p.1, M p.2 + b p.1)) ⁻¹' S) =
        (M : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ)) ⁻¹' ((· + b x) ⁻¹' (Prod.mk x ⁻¹' S)) := by
      ext u; simp
    rw [e, MeasureTheory.Measure.addHaar_preimage_linearMap _ hdet,
      measure_preimage_add_right]
  have hT2 : (fun p : E × (Fin w → ℝ) => (g p.1, M p.2 + b p.1)) =
      Prod.map g id ∘ fun p => (p.1, M p.2 + b p.1) := rfl
  rw [hT2, ← Measure.map_map (hg.prodMap measurable_id) hT1, step1, Measure.map_smul,
    ← Measure.map_prod_map Θ volume hg measurable_id, Measure.map_id]
  exact (hg.prodMap measurable_id).aemeasurable

section Sheets

open StratumSym2

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [TopologicalSpace Y] [MeasurableSpace Y]
  [MeasurableSpace Z]

/-- the horizontal displacement `|f_α(L)| |ξ_j| + |f_{-1}(L)| ζ_j` of `g_L` at index `j` -/
noncomputable def dispOne (α : ℝ) (ξ ζn : ℤ → Z → ℝ) (L : ℤ) (j : ℕ) (x : Z) : ℝ :=
  |fInt α L| * |ξ (j : ℤ) x| + |fInt (-1) L| * ζn (j : ℤ) x

/-- the same displacement for spatial components indexed by `ℕ` -/
noncomputable def dispNeg (α : ℝ) (ξ ζn : ℕ → Z → ℝ) (L : ℤ) (j : ℕ) (x : Z) : ℝ :=
  |fInt α L| * |ξ j x| + |fInt (-1) L| * ζn j x

/-- the size `e_j + e^{-j} |ζ_0|` of the spatial components -/
noncomputable def eOne (e : ℕ → Ω → ℝ) (ζ0n : Ω → ℝ) (j : ℕ) (y : Ω) : ℝ :=
  e j y + Real.exp (-(j : ℝ)) * |ζ0n y|

omit [MeasurableSpace Ω] [MeasurableSpace Z] in
private lemma disp_le_aux {a b x z e E0 c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : |x| ≤ e)
    (hz : z ≤ c * E0) (hc : 0 < c) :
    a * |x| + b * z ≤ (a + b) * (e + c * |E0|) := by
  have he : 0 ≤ e := (abs_nonneg _).trans hx
  have hE : 0 ≤ c * |E0| := by positivity
  have hz' : z ≤ c * |E0| := hz.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc.le)
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hz' hb]

omit [MeasurableSpace Ω] [MeasurableSpace Z] in
lemma dispOne_le {α : ℝ} {ξ ζn : ℤ → Z → ℝ} {e : ℕ → Ω → ℝ}
    {ζ0n : Ω → ℝ} {L : ℤ} {j : ℕ} {x : Z} {y : Ω} (hξ : |ξ (j : ℤ) x| ≤ e j y)
    (hζ : ζn (j : ℤ) x ≤ Real.exp (-(j : ℝ)) * ζ0n y) :
    dispOne α ξ ζn L j x ≤ (|fInt α L| + |fInt (-1) L|) * eOne e ζ0n j y :=
  disp_le_aux (abs_nonneg _) (abs_nonneg _) hξ hζ (Real.exp_pos _)

omit [MeasurableSpace Ω] [MeasurableSpace Z] in
lemma dispNeg_le {α : ℝ} {ξ ζn : ℕ → Z → ℝ} {e : ℕ → Ω → ℝ}
    {ζ0n : Ω → ℝ} {L : ℤ} {j : ℕ} {x : Z} {y : Ω} (hξ : |ξ j x| ≤ e j y)
    (hζ : ζn j x ≤ Real.exp (-(j : ℝ)) * ζ0n y) :
    dispNeg α ξ ζn L j x ≤ (|fInt α L| + |fInt (-1) L|) * eOne e ζ0n j y :=
  disp_le_aux (abs_nonneg _) (abs_nonneg _) hξ hζ (Real.exp_pos _)

omit [MeasurableSpace Ω] in
/-- formula (7.10) with a multiplier that vanishes on the sheet off a null set is (7.10) with
`χ = 0` -/
lemma setLIntegral_exp_eq_of_null (ρj : Measure Z) {I E : Set Z} (hE : MeasurableSet E)
    (hEI : E ⊆ I) {χ : Z → ℝ} {χ0 : Ω → ℝ} {qj : Z → Ω} (hchi : ∀ x ∈ I, χ x = χ0 (qj x))
    (hnull : ρj (I ∩ qj ⁻¹' {y | χ0 y ≠ 0}) = 0) (L : ℝ) :
    ∫⁻ x in E, ENNReal.ofReal (Real.exp (χ x * L)) ∂ρj = ρj E := by
  rw [← setLIntegral_one]
  refine setLIntegral_congr_fun_ae hE ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hxE
  have hc : χ x = 0 := by
    rw [hchi x (hEI hxE)]
    by_contra hne
    exact hx ⟨hEI hxE, hne⟩
  simp [hc]

/-- **One inner sheet for a field with `r = 1`, `α ≥ 0`, with formula (7.10) in full** (F11):
`OneSheet` with the field `PL` (which states (7.10) with trivial multiplier `χ = 0`, a
conclusion of the step "The multiplier is trivial") replaced by (7.10) with the logarithmic
multiplier `χ` (G: "`η̃_{j+L}(g_L E) = ∫_E e^{χ L} dη̃_j`", tex 2763–2779), the invariance of the
multiplier `chi_eq` (G: "The multiplier is unchanged under recentering or transport", tex
2781–2782) and `O_le` (D: an injective sheet has mass at most one for the counting lift of a
probability measure).  All other fields as in `OneSheet`. -/
structure OneSheetM (η : Measure Ω) (φ : ℕ → Ω → Y) (ρ : ℤ → Measure Z) (q : ℕ → Z → Ω)
    (P : ℤ → Z → Z) (ξ ζn : ℤ → Z → ℝ) (ξ0 ζ0n : Ω → ℝ) (e : ℕ → Ω → ℝ) (α : ℝ)
    (χ : Z → ℝ) (χ0 : Ω → ℝ) where
  U : Set Y
  I : Set Z
  O : Set Z
  measurableSet_I : MeasurableSet I
  measurableSet_O : MeasurableSet O
  lift_apply : ∀ (j : ℕ) (E : Set Ω), MeasurableSet E →
    ρ j (I ∩ q j ⁻¹' E) = η (E ∩ φ j ⁻¹' U)
  finite_O : ∀ J : ℕ, ρ J O ≠ ∞
  O_le : ∀ k : ℤ, ρ k O ≤ 1
  δ : ℝ
  δ_pos : 0 < δ
  margin : ∀ (L : ℤ) (j : ℕ), ∀ x ∈ I,
    |fInt α L| * |ξ j x| + |fInt (-1) L| * ζn j x < δ → P L x ∈ O
  PLm : ∀ (L : ℤ) (j : ℕ), 0 ≤ (j : ℤ) + L → ∀ E : Set Z, MeasurableSet E → E ⊆ I →
    ρ ((j : ℤ) + L) (P L '' E) = ∫⁻ x in E, ENNReal.ofReal (Real.exp (χ x * L)) ∂ρ j
  chi_eq : ∀ j : ℕ, ∀ x ∈ I, χ x = χ0 (q j x)
  PLξ : ∀ (L : ℤ) (j : ℕ), 0 ≤ (j : ℤ) + L → ∀ x ∈ I,
    ξ ((j : ℤ) + L) (P L x) = Real.exp (α * L) * ξ j x
  ne_of : ∀ j : ℕ, ∀ x ∈ I, ξ0 (q j x) ≠ 0 → ξ j x ≠ 0
  zeta_le : ∀ j : ℕ, ∀ x ∈ I, ζn j x ≤ Real.exp (-(j : ℝ)) * ζ0n (q j x)
  xi_le : ∀ j : ℕ, ∀ x ∈ I, |ξ j x| ≤ e j (q j x)

namespace OneSheetM

variable {η : Measure Ω} {φ : ℕ → Ω → Y} {ρ : ℤ → Measure Z} {q : ℕ → Z → Ω}
  {P : ℤ → Z → Z} {ξ ζn : ℤ → Z → ℝ} {ξ0 ζ0n : Ω → ℝ} {e : ℕ → Ω → ℝ} {α : ℝ}
  {χ : Z → ℝ} {χ0 : Ω → ℝ}

/-- the multiplier sheet of the step "The multiplier is trivial" -/
noncomputable def toMultSheet (S : OneSheetM η φ ρ q P ξ ζn ξ0 ζ0n e α χ χ0) :
    MultSheet η φ ρ q 1 P χ χ0 (dispOne α ξ ζn) (eOne e ζ0n) where
  U := S.U
  I := S.I
  O := S.O
  measurableSet_I := S.measurableSet_I
  lift_apply := S.lift_apply
  O_le := S.O_le
  δ := S.δ
  δ_pos := S.δ_pos
  margin := fun L j x hx h => S.margin L j x hx h
  PL := fun L j h E hE hEI => by
    simpa only [one_mul] using S.PLm L j (by simpa only [one_mul] using h) E hE hEI
  chi_eq := S.chi_eq
  Dd := fun L => |fInt α L| + |fInt (-1) L|
  disp_le := fun L j x hx => dispOne_le (S.xi_le j x hx) (S.zeta_le j x hx)

/-- with a trivial multiplier almost surely, formula (7.10) holds in the form of `OneSheet` -/
noncomputable def toOneSheet (S : OneSheetM η φ ρ q P ξ ζn ξ0 ζ0n e α χ χ0)
    (hχ0 : Measurable χ0) (h0 : ∀ᵐ y ∂η, χ0 y = 0) : OneSheet η φ ρ q P ξ ζn ξ0 ζ0n e α where
  U := S.U
  I := S.I
  O := S.O
  measurableSet_I := S.measurableSet_I
  measurableSet_O := S.measurableSet_O
  lift_apply := S.lift_apply
  finite_O := S.finite_O
  δ := S.δ
  δ_pos := S.δ_pos
  margin := S.margin
  PL := fun L j h E hE hEI => by
    rw [S.PLm L j h E hE hEI]
    refine setLIntegral_exp_eq_of_null _ hE hEI (S.chi_eq j) ?_ _
    rw [S.lift_apply j {y | χ0 y ≠ 0} ((measurableSet_singleton 0).compl.preimage hχ0)]
    exact measure_mono_null inter_subset_left (ae_iff.1 h0)
  PLξ := S.PLξ
  ne_of := S.ne_of
  zeta_le := S.zeta_le
  xi_le := S.xi_le

end OneSheetM

/-- **One inner sheet for a field with `r = 1`, `α < 0`, with formula (7.10) in full** (F11):
`NegSheet` with `PL` (formula (7.10) with `χ = 0`) replaced by (7.10) with the multiplier `χ`
for all integers `L` (G: tex 2763–2779), `chi_eq` (G: "The multiplier is unchanged under
recentering or transport"), `O_le` (D), and the counting lifts and maps `P_L` indexed by all of
`ℤ` (the step "The multiplier is trivial" uses `L` of either sign).  The other fields as in
`NegSheet`. -/
structure NegSheetM {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (η : Measure Ω)
    (φ : ℕ → Ω → Y) (ρ : ℤ → Measure Z) (q : ℕ → Z → Ω) (P : ℤ → Z → Z) (ξ ζn : ℕ → Z → ℝ)
    (ζ0n : Ω → ℝ) (e : ℕ → Ω → ℝ) (α : ℝ) (π : Z → X) (ηX : ℕ → Measure X) (qinf : Z → X)
    (Snull : Set X) (χ : Z → ℝ) (χ0 : Ω → ℝ) where
  U : Set Y
  I : Set Z
  O : Set Z
  measurableSet_I : MeasurableSet I
  lift_apply : ∀ (j : ℕ) (E : Set Ω), MeasurableSet E →
    ρ j (I ∩ q j ⁻¹' E) = η (E ∩ φ j ⁻¹' U)
  O_le : ∀ k : ℤ, ρ k O ≤ 1
  δ : ℝ
  δ_pos : 0 < δ
  margin : ∀ (L : ℤ) (j : ℕ), ∀ x ∈ I,
    |fInt α L| * |ξ j x| + |fInt (-1) L| * ζn j x < δ → P L x ∈ O
  PLm : ∀ (L : ℤ) (j : ℕ), 0 ≤ (j : ℤ) + L → ∀ E : Set Z, MeasurableSet E → E ⊆ I →
    ρ ((j : ℤ) + L) (P L '' E) = ∫⁻ x in E, ENNReal.ofReal (Real.exp (χ x * L)) ∂ρ j
  chi_eq : ∀ j : ℕ, ∀ x ∈ I, χ x = χ0 (q j x)
  proj : ∀ k : ℕ, ∀ B : Set X, MeasurableSet B → ρ k (O ∩ π ⁻¹' B) ≤ ηX k B
  lim : ∀ j : ℕ, ∀ x ∈ I, |ξ j x| / |α| + ζn j x < δ →
    Tendsto (fun L : ℕ => π (P L x)) atTop (𝓝 (qinf x))
  lim_mem : ∀ j : ℕ, ∀ x ∈ I, |ξ j x| / |α| + ζn j x < δ → qinf x ∈ Snull
  zeta_le : ∀ j : ℕ, ∀ x ∈ I, ζn j x ≤ Real.exp (-(j : ℝ)) * ζ0n (q j x)
  xi_le : ∀ j : ℕ, ∀ x ∈ I, |ξ j x| ≤ e j (q j x)

namespace NegSheetM

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {η : Measure Ω}
  {φ : ℕ → Ω → Y} {ρ : ℤ → Measure Z} {q : ℕ → Z → Ω} {P : ℤ → Z → Z} {ξ ζn : ℕ → Z → ℝ}
  {ζ0n : Ω → ℝ} {e : ℕ → Ω → ℝ} {α : ℝ} {π : Z → X} {ηX : ℕ → Measure X} {qinf : Z → X}
  {Snull : Set X} {χ : Z → ℝ} {χ0 : Ω → ℝ}

/-- the multiplier sheet of the step "The multiplier is trivial" -/
noncomputable def toMultSheet
    (S : NegSheetM η φ ρ q P ξ ζn ζ0n e α π ηX qinf Snull χ χ0) :
    MultSheet η φ ρ q 1 P χ χ0 (dispNeg α ξ ζn) (eOne e ζ0n) where
  U := S.U
  I := S.I
  O := S.O
  measurableSet_I := S.measurableSet_I
  lift_apply := S.lift_apply
  O_le := S.O_le
  δ := S.δ
  δ_pos := S.δ_pos
  margin := fun L j x hx h => S.margin L j x hx h
  PL := fun L j h E hE hEI => by
    simpa only [one_mul] using S.PLm L j (by simpa only [one_mul] using h) E hE hEI
  chi_eq := S.chi_eq
  Dd := fun L => |fInt α L| + |fInt (-1) L|
  disp_le := fun L j x hx => dispNeg_le (S.xi_le j x hx) (S.zeta_le j x hx)

/-- with a trivial multiplier almost surely, the sheet is a `NegSheet` -/
noncomputable def toNegSheet (S : NegSheetM η φ ρ q P ξ ζn ζ0n e α π ηX qinf Snull χ χ0)
    (hχ0 : Measurable χ0) (h0 : ∀ᵐ y ∂η, χ0 y = 0) :
    NegSheet η φ (fun k : ℕ => ρ k) q (fun L : ℕ => P L) ξ ζn ζ0n e α π ηX qinf Snull where
  U := S.U
  I := S.I
  O := S.O
  measurableSet_I := S.measurableSet_I
  lift_apply := S.lift_apply
  δ := S.δ
  δ_pos := S.δ_pos
  margin := fun j L _ x hx h => S.margin L j x hx (by exact_mod_cast h)
  PL := fun j L _ F hF hFI => by
    have h := S.PLm L j (by positivity) F hF hFI
    push_cast
    rw [h]
    refine setLIntegral_exp_eq_of_null _ hF hFI (S.chi_eq j) ?_ _
    rw [S.lift_apply j {y | χ0 y ≠ 0} ((measurableSet_singleton 0).compl.preimage hχ0)]
    exact measure_mono_null inter_subset_left (ae_iff.1 h0)
  proj := S.proj
  lim := S.lim
  lim_mem := S.lim_mem
  zeta_le := S.zeta_le
  xi_le := S.xi_le

end NegSheetM

end Sheets

end Glue18

namespace Thm18

open Dynamics Moduli SectionToBox ExperimentCore Glue18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace StratumInputs

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

open LabelMeas in
/-- **The single-branch locus and Lemma 7.2 for almost every label**: the good locus is conull and
the lifts are complete for `ν`-almost every label of any labelling, from the hypotheses of Theorem
1.10 and the listed inputs (`ae_good_of_heights`, `ae_complete_of_inputs`, `ν = ∫ lab z dν`). -/
theorem ae_label_good_complete (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    [𝔐.CoverFacts]
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (FI : FlatInputs I.G) (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hL : IsLabelling ν lab) :
    ∀ᵐ z ∂ν, (∀ᵐ x ∂(lab z), x ∈ I.G.good) ∧
      ∀ᵐ x ∂(lab z), ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC := by
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  have hgoodν := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  have hcomplν := I.ae_complete_of_inputs hg hκ x₀ hμ herg hsupp hdec hdich huniq hlen FI O hrow
    ν hU hsys hheight hgoodν
  have hbind := eq_bind_of_isLabel ν hU lab hL.2
  exact (ae_ae_of_bind ν lab hL.1 hbind hgoodν).and (ae_ae_of_bind ν lab hL.1 hbind hcomplν)

end StratumInputs
end Thm18
end RationalBilliards
