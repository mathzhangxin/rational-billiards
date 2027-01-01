/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.PencilAtVisit

/-!
# The tails at the visits of Lemma 11.5 on the stratum

For the measures `(a_{-s})_* ν`: Lemma 5.5 backward in degree one (`invTail_stratum`), and
Proposition 5.3 (iii) with the decaying lift bounded outside the bad events (`liftTail_stratum`,
tex 1738–1751).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat8Rel

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StratumRel RelFlat RelFlat.RelBundle StratumInputs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **`InvTail` on the stratum** (Lemma 5.5 backward in degree one with Lemma 5.6, tex 1808-1830):
the hypotheses are those of `Thm18.relTailsUp_stratum`; `1 ≤ dim 𝓑` holds since `r ≥ 1`. -/
theorem invTail_stratum {𝔐 : SurfaceModel g κ A} [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hdr : 1 ≤ I.G.V.N - 2 + I.G.V.r) :
    InvTail I.G ν := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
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
  have hΛΛ' : ∀ b ≤ I.G.V.N - 2, I.Λ b = Λ' b := fun b hb => by simp only [Λ', hb, ↓reduceIte]
  have hnorm := RelCocycle.normRates_congr (Λ := I.Λ) (Λ' := Λ') _ _ hΛΛ'
    (Cover.normRates_backwardClass_of_oseledets I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F
      hF ⟨∅, Or.inl rfl⟩ O ν hU hgood Cb hCb (fun j a => hH a j))
  have hstep := I.stepTails_backwardClass hg hκ ν ⟨C, hC, hCs⟩
  have h0 : Λ' 0 < 1 := by
    simp only [Λ', Nat.zero_le, ↓reduceIte, I.Λ_zero]; exact one_pos
  have h1 : Λ' 1 < 1 := by
    by_cases h : 1 ≤ I.G.V.N - 2
    · simp only [Λ', h, ↓reduceIte]; exact I.Λ_one_lt
    · simp only [Λ', h, ↓reduceIte]; exact one_pos
  obtain ⟨δ, C', c', hδ, hc', hbd⟩ := I.G.relCocycle.ext_norm_one_contraction
    measurable_smul_unitArea (backwardClass ν)
    (fun ρ h => backwardClass_prob measurable_smul_unitArea ν h)
    (fun ρ h s => backwardClass_map measurable_smul_unitArea h (Nat.cast_nonneg s)) Λ' hΛ'
    hnorm hstep h0 h1 hdr
  intro ε hε
  refine ⟨C', c', hc', fun l J => ?_⟩
  have hJ : backwardClass ν (ν.map fun x => SL2.aSL (-(J : ℝ)) • x) :=
    ⟨(J : ℝ), Nat.cast_nonneg _, rfl⟩
  have := backwardClass_prob measurable_smul_unitArea ν hJ
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono ?_ (measure_ne_top _ _)).trans (hbd l _ hJ))
  intro x hx
  have hx' : Real.exp (2 * ((1 + ε) * l)) <
    extNormSq 1 (I.G.relCocycle.M (SL2.aSL (-(l : ℝ))) x) := hx
  refine (Real.lt_sqrt (Real.exp_pos _).le).2 (lt_of_le_of_lt ?_ hx')
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat]
  refine Real.exp_le_exp.2 ?_
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  nlinarith

section Lift

open Cover.FlatBundle CD2

lemma tsum_geom {a r : ℝ} (ha : 0 ≤ a) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, ENNReal.ofReal (a * r ^ k) = ENNReal.ofReal (a / (1 - r)) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left a), tsum_mul_left,
    tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

/-- **the decaying lift outside the bad events** (proof of Proposition 5.3 (iii), at the point
itself): the case `L = 0` of `L57R.frob_le_of_good`, for the lift in place of the slope -/
lemma lift_le_of_good {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k) {i : ℕ}
    (hi : i ≤ I.G.V.N - 2) {x : unitAreaLocus A} (hx : x ∈ I.G.good) {e η κ' : ℝ}
    (hβκ : η + κ' < 0)
    (hsh : ∀ k : ℕ, Real.log (1 + entrySum (I.G.relCocycle.stepC x k)) ≤ e + η * k)
    (hA : ∀ (k : ℕ) (v : Fin i → ℝ),
      ((Abw FI k (τB FI x) * frS FI i (Fl i hi (τB FI x)).1) *ᵥ v) ⬝ᵥ
          ((Abw FI k (τB FI x) * frS FI i (Fl i hi (τB FI x)).1) *ᵥ v) ≤
        Real.exp (2 * e + 2 * (k * κ')) *
          (((Abw FI 0 (τB FI x) * frS FI i (Fl i hi (τB FI x)).1) *ᵥ v) ⬝ᵥ
            ((Abw FI 0 (τB FI x) * frS FI i (Fl i hi (τB FI x)).1) *ᵥ v))) (v : Fin i → ℝ) :
    eucl (I.G.relCocycle.lift x (I.canonFrames FI Fl i x) *ᵥ v) ≤
      Real.sqrt I.G.V.r * (Real.exp (2 * e) / (1 - Real.exp (η + κ'))) *
        eucl (I.canonFrames FI Fl i x *ᵥ v) := by
  set q := Real.exp (η + κ') with hq
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 hβκ
  have hseg : ∀ l, segProd (I.G.relCocycle.stepA x) 0 l = I.G.balCocycle (SL2.aSL (-(l : ℝ))) x :=
    fun l => by rw [RelCocycle.segProd_stepA', Cover.relCocycle_A]
  have h := L57R.kerCoord_sq_le (I.G.relCocycle.stepA x) (I.G.relCocycle.stepC x)
    (I.canonFrames FI Fl i x) 0 (Q := Real.exp (2 * e)) (q := q) (Real.exp_pos _).le
    (Real.exp_pos _).le hq1 (fun k v => ?_) v
  · have e0 : segProd (I.G.relCocycle.stepA x) 0 0 = 1 := segProd_zero _ _
    rw [kerCoord, Finset.sum_range_zero, add_zero, e0, Matrix.one_mulVec] at h
    have h1 : 0 ≤ 1 - q := by linarith
    rw [eucl, eucl, ← Real.sqrt_sq (div_nonneg (Real.exp_pos (2 * e)).le h1),
      ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt h
  -- one term of the series
  rw [Nat.zero_add]
  set w := segProd (I.G.relCocycle.stepA x) 0 k *ᵥ (I.canonFrames FI Fl i x *ᵥ v)
  have h1 := RelPrefix58.eucl_mulVec_le (I.G.relCocycle.stepC x k) w
  have h2 : entrySum (I.G.relCocycle.stepC x k) ≤ Real.exp (e + η * k) := by
    have h3 := Real.exp_le_exp.2 (hsh k)
    rw [Real.exp_log (by linarith [entrySum_nonneg (I.G.relCocycle.stepC x k)])] at h3
    linarith
  have h4 : w ⬝ᵥ w ≤ Real.exp (2 * e + 2 * (k * κ')) *
      ((segProd (I.G.relCocycle.stepA x) 0 0 *ᵥ (I.canonFrames FI Fl i x *ᵥ v)) ⬝ᵥ
        (segProd (I.G.relCocycle.stepA x) 0 0 *ᵥ (I.canonFrames FI Fl i x *ᵥ v))) := by
    simp only [w, hseg]
    rw [L57R.dot_balCocycle_canon I FI Fl hi hx, L57R.dot_balCocycle_canon I FI Fl hi hx]
    exact hA k v
  have h5 : √(w ⬝ᵥ w) ≤ Real.exp (e + k * κ') *
      √((segProd (I.G.relCocycle.stepA x) 0 0 *ᵥ (I.canonFrames FI Fl i x *ᵥ v)) ⬝ᵥ
        (segProd (I.G.relCocycle.stepA x) 0 0 *ᵥ (I.canonFrames FI Fl i x *ᵥ v))) := by
    have e1 : Real.exp (2 * e + 2 * (k * κ')) = Real.exp (e + k * κ') ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [e1] at h4
    refine (Real.sqrt_le_sqrt h4).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  calc _ ≤ entrySum (I.G.relCocycle.stepC x k) * √(w ⬝ᵥ w) := h1
    _ ≤ Real.exp (e + η * k) * (Real.exp (e + k * κ') *
          √((segProd (I.G.relCocycle.stepA x) 0 0 *ᵥ (I.canonFrames FI Fl i x *ᵥ v)) ⬝ᵥ
            (segProd (I.G.relCocycle.stepA x) 0 0 *ᵥ (I.canonFrames FI Fl i x *ᵥ v)))) :=
        mul_le_mul h2 h5 (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ = _ := by
        rw [hq, ← Real.exp_natCast_mul, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

set_option maxHeartbeats 1600000 in
/-- **`LiftTail` on the stratum** (Proposition 5.3 (iii), tex 1738-1751: "The entire lift has norm
at most `C_ξ e^{ξL}` outside mass `O_ξ(e^{-c_ξ L})`"), for the canonical frames of the plane `F_n`
and uniformly over the earlier laws `ρ_J`: the proof of `L57R.tail_holds` at the point itself, with
the contraction tails of `backward_opNorm_of_oseledets`, whose constants do not depend on the law.
`Fl` is the canonical flag of every `ρ_J` (part of `FlagE`). -/
theorem liftTail_stratum {𝔐 : SurfaceModel g κ A} [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (hFl : ∀ j : ℕ, I.IsCanonFlag FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl) (i : ℕ)
    (hi : i ≤ (I.G.V.N - 2) / 2) : LiftTail I.G ν (I.canonFrames FI Fl i) := by
  intro ξ hξ
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · refine ⟨0, 1, one_pos, fun L J => ?_⟩
    have hempty : {x | ∃ v : Fin 0 → ℝ, 0 * Real.exp (ξ * L) *
        eucl (I.canonFrames FI Fl 0 x *ᵥ v) <
          eucl (I.G.relCocycle.lift x (I.canonFrames FI Fl 0 x) *ᵥ v)} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun x ⟨v, hlt⟩ => ?_
      have h0 : I.G.relCocycle.lift x (I.canonFrames FI Fl 0 x) *ᵥ v = 0 := by
        ext a; simp [Matrix.mulVec, dotProduct]
      rw [h0, zero_mul, zero_mul] at hlt
      simp [eucl] at hlt
    rw [hempty, measure_empty]
    exact zero_le
  have hi' : i ≤ I.G.V.N - 2 := hi.trans (Nat.div_le_self _ _)
  set lam := I.Λ i - I.Λ (i - 1) with hlamdef
  have hlam : 0 < lam := by
    have := L57R.Λ_lt_succ I (l := i - 1) (by omega)
    rw [Nat.sub_add_cancel hi0] at this
    linarith
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  let F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun a => 𝔐.height hg hκ a.1
  have hF : ∀ a : 𝔐.excludedLoci x₀, IsRegularHeight a.1 (F a) := fun a =>
    𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  choose Cb hCb hH using fun a : 𝔐.excludedLoci x₀ => hheight a.1 a.2
  set η := lam / 4 with hη
  obtain ⟨C₂, c₂, hc₂, hT⟩ := backward_opNorm_of_oseledets I FI hg hκ x₀ hμ herg hsupp hdec hdich
    huniq F hF ⟨∅, Or.inl rfl⟩ O i hi0 hi' Cb hCb (ε := η) (by positivity)
  obtain ⟨Cs, hCs, hCss⟩ := BackwardMoments.sysmoment hg hκ 𝔐 hlen ν hsys ν ENNReal.one_ne_top
    (by rw [one_smul])
  obtain ⟨C₁, c₁, hc₁, hS⟩ := I.stepTails_backwardClass hg hκ ν ⟨Cs, hCs, hCss⟩
  set ξ' := ξ / 2 with hξ'
  set κ' := I.Λ (i - 1) - I.Λ i + η with hκ'
  have hlam' : I.Λ (i - 1) - I.Λ i = -lam := by rw [hlamdef]; ring
  have hβκ : η + κ' < 0 := by rw [hκ', hlam', hη]; linarith
  set q := Real.exp (η + κ') with hq
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 hβκ
  set K0 : ℝ := (81 : ℝ) ^ (I.G.V.N - 2) with hK0
  have hK0pos : 0 < K0 := by positivity
  have hlogK0 : 0 ≤ Real.log K0 := Real.log_nonneg (one_le_pow₀ (by norm_num))
  set a0 := Real.log K0 + 2 * lam + 1 with ha0
  have ha0pos : 0 < a0 := by linarith
  set δ := 2 * ξ' / a0 with hδ
  have hδpos : 0 < δ := by positivity
  set C₁' := max C₁ 0
  set C₂' := max C₂ 0
  have hC₁' : 0 ≤ C₁' := le_max_right _ _
  have hC₂' : 0 ≤ C₂' := le_max_right _ _
  have hr1 : Real.exp (-(c₁ * η)) < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 < c₁ * η := mul_pos hc₁ (by positivity)
    linarith)
  have hr2 : Real.exp (-c₂) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hd1 : 0 < 1 - Real.exp (-(c₁ * η)) := by linarith
  have hd2 : 0 < 1 - Real.exp (-c₂) := by linarith
  set D₁ := C₁' / (1 - Real.exp (-(c₁ * η))) with hD₁
  set D₂ := C₂' * Real.exp c₂ / (1 - Real.exp (-c₂)) with hD₂
  have hD₁0 : 0 ≤ D₁ := by positivity
  have hD₂0 : 0 ≤ D₂ := by positivity
  set Ca := Real.sqrt I.G.V.r * (1 / (1 - q)) with hCa
  have hCa0 : 0 ≤ Ca := mul_nonneg (Real.sqrt_nonneg _) (div_nonneg zero_le_one (by linarith))
  refine ⟨Ca + (D₁ + D₂), min (c₁ * ξ') (c₂ * δ),
    lt_min (mul_pos hc₁ (by positivity)) (mul_pos hc₂ hδpos), fun L J => ?_⟩
  -- the law `ρ_J` and its lift
  set νJ : Measure (unitAreaLocus A) := ν.map fun x => SL2.aSL (-(J : ℝ)) • x with hνJ
  have hsm : ∀ h : SL(2, ℝ), Measurable fun x : unitAreaLocus A => h • x := fun h =>
    measurable_smul_unitArea h
  have hJcl : backwardClass ν νJ := ⟨(J : ℝ), Nat.cast_nonneg _, rfl⟩
  have hJp : IsProbabilityMeasure νJ := backwardClass_prob measurable_smul_unitArea ν hJcl
  have hmap : ∀ s : ℕ, (νJ.map fun x => SL2.aSL (-(s : ℝ)) • x) =
      ν.map fun x => SL2.aSL (-((J + s : ℕ) : ℝ)) • x := by
    intro s
    rw [hνJ, Measure.map_map (hsm _) (hsm _)]
    congr 1; funext x
    change SL2.aSL (-(s : ℝ)) • SL2.aSL (-(J : ℝ)) • x = _
    rw [smul_smul, SL2.aSL_mul, Nat.cast_add]
    congr 2; ring
  have hJgood : ∀ᵐ x ∂νJ, x ∈ I.G.good := by
    refine (ae_map_iff (hsm _).aemeasurable (Sheets717.measurableSet_good (G := I.G))).2 ?_
    exact hgood.mono fun x hx => (I.G.smul_mem_good_iff _ _).2 hx
  obtain ⟨hρp, hρU, hρH⟩ := tauLift_props FI F (fun a => (hF a).lsc.measurable) Cb νJ
    (map_uSL_back hU J) hJgood (fun s a => by rw [hmap s]; exact hH a (J + s))
  obtain ⟨hFm, hπ, hFU, -, -, -⟩ := hFl J
  set M := ⌊δ * L⌋₊ with hM
  set Sh : ℕ → Set (unitAreaLocus A) := fun k =>
    {x | ξ' * L + η * k < Real.log (1 + entrySum (I.G.relCocycle.stepC x k))} with hSh
  set Ez : ℕ → Set (bSub FI i) := fun l => {z | ∃ v : Fin i → ℝ,
      Real.exp (2 * l * (I.Λ (i - 1) - I.Λ i + η)) * ((frS FI i z.1 *ᵥ v) ⬝ᵥ
        (frS FI i z.1 *ᵥ v)) <
      (cocB FI (SL2.aSL (-(l : ℝ))) (piB FI i z.1) *ᵥ (frS FI i z.1 *ᵥ v)) ⬝ᵥ
        (cocB FI (SL2.aSL (-(l : ℝ))) (piB FI i z.1) *ᵥ (frS FI i z.1 *ᵥ v))} with hEz
  have hA0 : ∀ ω : Cover.FlatBundle FI 0, ∀ w, (Abw FI 0 ω *ᵥ w) ⬝ᵥ (Abw FI 0 ω *ᵥ w) = w ⬝ᵥ w := by
    intro ω w
    have h1 : Abw FI 0 ω = 1 := by
      rw [Abw, Nat.cast_zero, neg_zero, SL2.aSL_zero]; exact cocB_one FI ω
    rw [h1, Matrix.one_mulVec]
  have hsub : {x | ∃ v : Fin i → ℝ, (Ca + (D₁ + D₂)) * Real.exp (ξ * L) *
      eucl (I.canonFrames FI Fl i x *ᵥ v) <
        eucl (I.G.relCocycle.lift x (I.canonFrames FI Fl i x) *ᵥ v)} ⊆
      (I.G.good)ᶜ ∪ (⋃ k, Sh k) ∪ ⋃ k, (fun x => Fl i hi' (τB FI x)) ⁻¹' Ez (M + k) := by
    rintro x ⟨v, hlt⟩
    by_contra hB
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_compl_iff, not_or, not_not,
      not_exists, Set.mem_preimage] at hB
    obtain ⟨⟨hxg, hsh⟩, hct⟩ := hB
    have hsh' : ∀ k : ℕ, Real.log (1 + entrySum (I.G.relCocycle.stepC x k)) ≤
        ξ' * L + η * k := fun k => not_lt.1 (hsh k)
    have hA : ∀ (k : ℕ) (v : Fin i → ℝ),
        ((Abw FI k (τB FI x) * frS FI i (Fl i hi' (τB FI x)).1) *ᵥ v) ⬝ᵥ
            ((Abw FI k (τB FI x) * frS FI i (Fl i hi' (τB FI x)).1) *ᵥ v) ≤
          Real.exp (2 * (ξ' * L) + 2 * (k * κ')) *
            (((Abw FI 0 (τB FI x) * frS FI i (Fl i hi' (τB FI x)).1) *ᵥ v) ⬝ᵥ
              ((Abw FI 0 (τB FI x) * frS FI i (Fl i hi' (τB FI x)).1) *ᵥ v)) := by
      intro k v
      have hdot0 := dot_self_nonneg'' ((Abw FI 0 (τB FI x) *
        frS FI i (Fl i hi' (τB FI x)).1) *ᵥ v)
      rcases Nat.lt_or_ge k M with hk | hk
      · have h1 := Abw_bwd FI (τB FI x) 0 k (frS FI i (Fl i hi' (τB FI x)).1 *ᵥ v)
        simp only [Matrix.mulVec_mulVec, Nat.zero_add] at h1
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ hdot0)
        rw [← hK0, ← Real.exp_log hK0pos, ← Real.exp_natCast_mul]
        refine Real.exp_le_exp.2 ?_
        have hkM : (k : ℝ) ≤ δ * L := by
          have := Nat.floor_le (a := δ * L) (by positivity)
          exact (Nat.cast_le.2 hk.le).trans this
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hka : (k : ℝ) * a0 ≤ 2 * ξ' * L := by
          calc (k : ℝ) * a0 ≤ δ * L * a0 := mul_le_mul_of_nonneg_right hkM ha0pos.le
            _ = 2 * ξ' * L := by rw [hδ]; field_simp
        rw [hκ', hη, hlam']
        nlinarith
      · have h1 := hct (k - M)
        rw [Nat.add_sub_cancel' hk] at h1
        simp only [hEz, Set.mem_ofPred_eq, not_exists, not_lt] at h1
        have h2 := h1 v
        rw [hπ i hi'] at h2
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA0]
        refine h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (dot_self_nonneg'' _))
        have : 0 ≤ ξ' * L := by positivity
        rw [hκ']
        nlinarith
    have hb := lift_le_of_good I FI Fl hi' hxg hβκ hsh' hA v
    refine absurd hlt (not_lt.2 (hb.trans ?_))
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have e1 : Real.sqrt I.G.V.r * (Real.exp (2 * (ξ' * L)) / (1 - q)) =
        Ca * Real.exp (ξ * L) := by
      have : 2 * (ξ' * L) = ξ * L := by rw [hξ']; ring
      rw [this, hCa]; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hgood0 : νJ (I.G.good)ᶜ = 0 := ae_iff.1 hJgood
  have hShk : ∀ k : ℕ, νJ (Sh k) ≤
      ENNReal.ofReal (C₁' * Real.exp (-(c₁ * (ξ' * L))) * Real.exp (-(c₁ * η)) ^ k) := by
    intro k
    set f : unitAreaLocus A → unitAreaLocus A := fun x => SL2.aSL (-(k : ℝ)) • x
    set T := {y : unitAreaLocus A | ξ' * L + η * k <
      Real.log (1 + entrySum (I.G.relCocycle.C (SL2.aSL (-1)) y))}
    have hST : Sh k = f ⁻¹' T := rfl
    have hbc : backwardClass ν (νJ.map f) :=
      backwardClass_map measurable_smul_unitArea hJcl (Nat.cast_nonneg k)
    have ht0 : 0 ≤ ξ' * L + η * k := by positivity
    have h1 := hS (νJ.map f) hbc _ ht0
    have hprob : IsProbabilityMeasure (νJ.map f) :=
      backwardClass_prob measurable_smul_unitArea ν hbc
    calc νJ (Sh k) ≤ νJ.map f T := by
          rw [hST]; exact Measure.le_map_apply (measurable_smul_unitArea _).aemeasurable T
      _ = ENNReal.ofReal ((νJ.map f).real T) := (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (C₁ * Real.exp (-c₁ * (ξ' * L + η * k))) := ENNReal.ofReal_le_ofReal h1
      _ ≤ ENNReal.ofReal (C₁' * Real.exp (-(c₁ * (ξ' * L))) * Real.exp (-(c₁ * η)) ^ k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
          have e : -c₁ * (ξ' * L + η * k) = -(c₁ * (ξ' * L)) + k * -(c₁ * η) := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hCtk : ∀ k : ℕ, νJ ((fun x => Fl i hi' (τB FI x)) ⁻¹' Ez (M + k)) ≤
      ENNReal.ofReal (C₂' * Real.exp (-(c₂ * M)) * Real.exp (-c₂) ^ k) := by
    intro k
    have hp1 : IsProbabilityMeasure ((νJ.map (τB FI)).map (Fl i hi')) :=
      (Measure.isProbabilityMeasure_map_iff (hFm i hi').aemeasurable).2 hρp
    have hmz : ((νJ.map (τB FI)).map (Fl i hi')).map (fun z => piB FI i z.1) = νJ.map (τB FI) := by
      have hpm : Measurable fun z : bSub FI i => piB FI i z.1 :=
        (continuous_piB FI i).measurable.comp measurable_subtypeVal
      rw [Measure.map_map hpm (hFm i hi')]
      have : (fun z : bSub FI i => piB FI i z.1) ∘ Fl i hi' = id := funext (hπ i hi')
      rw [this, Measure.map_id]
    have h1 := hT (M + k) (νJ.map (τB FI)) hρp hρU hρH ((νJ.map (τB FI)).map (Fl i hi')) hp1
      (hFU i hi') hmz
    have hcomp : (νJ.map (τB FI)).map (Fl i hi') = νJ.map fun x => Fl i hi' (τB FI x) :=
      Measure.map_map (hFm i hi') (measurable_τB FI)
    calc νJ ((fun x => Fl i hi' (τB FI x)) ⁻¹' Ez (M + k)) ≤
          (νJ.map fun x => Fl i hi' (τB FI x)) (Ez (M + k)) :=
          Measure.le_map_apply ((hFm i hi').comp (measurable_τB FI)).aemeasurable _
      _ = ((νJ.map (τB FI)).map (Fl i hi')) (Ez (M + k)) := by rw [hcomp]
      _ = ENNReal.ofReal (((νJ.map (τB FI)).map (Fl i hi')).real (Ez (M + k))) :=
          (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (C₂ * Real.exp (-c₂ * ((M + k : ℕ) : ℝ))) :=
          ENNReal.ofReal_le_ofReal h1
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
          have e : -c₂ * ((M + k : ℕ) : ℝ) = -(c₂ * M) + k * -c₂ := by push_cast; ring
          rw [e]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hsumSh : νJ (⋃ k, Sh k) ≤ ENNReal.ofReal (C₁' * Real.exp (-(c₁ * (ξ' * L))) /
      (1 - Real.exp (-(c₁ * η)))) := by
    refine (measure_iUnion_le _).trans ((tsum_le_tsum hShk).trans_eq ?_)
    exact tsum_geom (by positivity) (Real.exp_pos _).le hr1
  have hsumCt : νJ (⋃ k, (fun x => Fl i hi' (τB FI x)) ⁻¹' Ez (M + k)) ≤
      ENNReal.ofReal (C₂' * Real.exp (-(c₂ * M)) / (1 - Real.exp (-c₂))) := by
    refine (measure_iUnion_le _).trans ((tsum_le_tsum hCtk).trans_eq ?_)
    exact tsum_geom (by positivity) (Real.exp_pos _).le hr2
  set c := min (c₁ * ξ') (c₂ * δ) with hc
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have he1 : Real.exp (-(c₁ * (ξ' * L))) ≤ Real.exp (-c * L) := Real.exp_le_exp.2 (by
    have := min_le_left (c₁ * ξ') (c₂ * δ)
    nlinarith)
  have he2 : Real.exp (-(c₂ * M)) ≤ Real.exp c₂ * Real.exp (-c * L) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : δ * L < M + 1 := Nat.lt_floor_add_one _
    have := min_le_right (c₁ * ξ') (c₂ * δ)
    nlinarith
  have k1 : C₁' * Real.exp (-(c₁ * (ξ' * L))) / (1 - Real.exp (-(c₁ * η))) ≤
      D₁ * Real.exp (-c * L) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he1 hC₁') hd1.le).trans
      (le_of_eq ?_)
    rw [hD₁]; ring
  have k2 : C₂' * Real.exp (-(c₂ * M)) / (1 - Real.exp (-c₂)) ≤ D₂ * Real.exp (-c * L) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he2 hC₂') hd2.le).trans
      (le_of_eq ?_)
    rw [hD₂]; ring
  refine (measure_mono hsub).trans (((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add hgood0.le hsumSh)) hsumCt)).trans ?_)
  rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((add_le_add k1 k2).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end Lift

end Sat8Rel
end RationalBilliards
