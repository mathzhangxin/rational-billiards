/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.IncidenceSectionMap

/-!
# Lemma 9.2 with a label measure for each visit

For each prescribed `j` one integrates "against the conditional outer-label subprobability measure
given `η`. The mass of this subprobability measure is at most one" (tex 3658, 3668–3672):
`IncPinnedJ.hinc`, the incidence estimate of Lemma 9.2 from the density and the terminal bounds at
each visit.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat6Inc

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3

variable {K : DiscreteConstants} {p₀ : ℝ} {S : Skeleton K p₀} {𝒜 : Type} [MeasurableSpace 𝒜]
  {p d : ℕ}

/-! ## 2. A label measure for each visit -/

variable (S)

/-- **The incidence inputs of Lemma 9.2 with a label measure for each visit** (tex 3651–3673): the
conditional outer-label measure depends on the visit, `L j ζ` ("For each prescribed `j`, `T` and
pair of charts, integrate first over the earlier section at a fixed plaque label … Integrate it
against the conditional outer-label subprobability measure given `η`", tex 3658, 3669–3672). -/
structure IncPinnedJ (N : ℕ) (Irt γ lam : ℝ) (pl : ℕ → S.X → 𝒜 × (Fin p → ℝ))
    (F : 𝒜 → S.𝒯 → (Ep p →ₗ[ℝ] Vd d)) (ε C₁ : ℝ) where
  hεγ : ε ≤ γ
  hrate : Irt ≤ ((p + 1 : ℕ) : ℝ) + lam
  hinj : ∀ j, ∀ ω ∈ S.Ret N j, Function.Injective (F (pl j ω).1 (S.retMat j ω))
  R : ℝ
  hterm : ∀ j, ∀ ω ∈ S.Ret N j,
    ‖(Real.exp (-(j : ℝ)))⁻¹ • F (pl j ω).1 (S.retMat j ω) (cone1 (pl j ω).2)‖ ≤ R
  cn : 𝒜 → ℝ≥0∞
  c : ℝ≥0∞
  hc : ∀ a, cn a ≤ c
  /-- (D) the conditional outer-label measure at the visit `j` given the ergodic label -/
  L : ℕ → S.Ξ → Measure 𝒜
  hL : ∀ j, ∀ᵐ ζ ∂S.P, L j ζ univ ≤ 1
  hdens : ∀ j, ∀ᵐ ζ ∂S.P, ∀ Fs : Set S.X, MeasurableSet Fs →
    S.ρc ζ (S.Ret N j ∩ Fs) ≤
      ∫⁻ a, cn a * sectionMeasure volume (lsec p) (hitSec S N j pl Fs a) ∂(L j ζ)
  hCinc : c * volume (Metric.closedBall (0 : Ep p) R) * ENNReal.ofReal C₁ ≤ ENNReal.ofReal K.Cinc

variable {S}

/-- the skeleton in which only the visit `j₀` is retained (and nothing succeeds) -/
def onlyAt (S : Skeleton K p₀) (j₀ : ℕ) : Skeleton K p₀ :=
  { S with
    s := fun _ _ _ => 0
    hs := fun _ _ => measurable_const
    hs01 := fun _ _ _ => ⟨le_rfl, zero_le_one⟩
    Ret := fun N j => {ω | j = j₀} ∩ S.Ret N j
    hRet := fun N j => (MeasurableSet.const _).inter (S.hRet N j)
    hsRet := fun _ _ _ h => absurd h (lt_irrefl _)
    hmsg_out := fun N j j' ω hω => S.hmsg_out N j j' ω ⟨hω.1.2, hω.2.2⟩
    hmsg_init := fun N j ω hω => S.hmsg_init N j ω hω.2
    hret_init := fun N j ω hω => S.hret_init N j ω hω.2
    hs_le := fun N ζ j ω _ => by simp }

/-- **Lemma 9.2 from the inputs**: the field `hinc` of the experiment, for almost every label
simultaneously for all matrices and times. "Countability of the marked matrices and times gives the
simultaneous assertion" (tex 3673–3674). -/
theorem IncPinnedJ.hinc {N : ℕ} {Irt γ lam : ℝ} {pl : ℕ → S.X → 𝒜 × (Fin p → ℝ)}
    {F : 𝒜 → S.𝒯 → (Ep p →ₗ[ℝ] Vd d)} {ε C₁ : ℝ} (D : IncPinnedJ S N Irt γ lam pl F ε C₁)
    (hC₁ : 0 < C₁) (hJac : ∀ j, ∀ ω ∈ S.Ret N j,
      Real.exp ((lam - ε) * j) ≤ C₁ * secJac (F (pl j ω).1 (S.retMat j ω))) :
    ∀ᵐ ζ ∂S.P, ∀ (T : S.𝒯) (j : ℕ),
      S.ρc ζ (S.Ret N j ∩ S.retMat j ⁻¹' {T}) ≤
        ENNReal.ofReal (K.Cinc * Real.exp (-((Irt - γ) * j))) := by
  have key : ∀ j₀ : ℕ, ∀ᵐ ζ ∂S.P, ∀ T : S.𝒯,
      S.ρc ζ (S.Ret N j₀ ∩ S.retMat j₀ ⁻¹' {T}) ≤
        ENNReal.ofReal (K.Cinc * Real.exp (-((Irt - γ) * j₀))) := by
    intro j₀
    let D₀ : IncPinned (onlyAt S j₀) N Irt γ lam pl F :=
      { ε := ε
        hεγ := D.hεγ
        hrate := D.hrate
        hinj := fun j ω hω => D.hinj j ω hω.2
        C₁ := C₁
        hC₁ := hC₁
        hJac := fun j ω hω => hJac j ω hω.2
        R := D.R
        hterm := fun j ω hω => D.hterm j ω hω.2
        cn := D.cn
        c := D.c
        hc := D.hc
        L := D.L j₀
        hL := D.hL j₀
        hdens := fun j => by
          by_cases hj : j = j₀
          · subst hj
            refine (D.hdens j).mono fun ζ hζ Fs hFs => ?_
            have e1 : (onlyAt S j).Ret N j = S.Ret N j := by simp [onlyAt]
            have e2 : ∀ a, hitSec (onlyAt S j) N j pl Fs a = hitSec S N j pl Fs a := by
              intro a
              simp only [hitSec, e1]
              rfl
            rw [e1]
            simp only [e2]
            exact hζ Fs hFs
          · refine Eventually.of_forall fun ζ Fs _ => ?_
            have e1 : (onlyAt S j₀).Ret N j = ∅ := by simp [onlyAt, hj]; rfl
            rw [e1, empty_inter, measure_empty]
            exact zero_le
        hCinc := D.hCinc }
    refine D₀.hinc.mono fun ζ hζ T => ?_
    have h := hζ T j₀
    have e1 : (onlyAt S j₀).Ret N j₀ = S.Ret N j₀ := by simp [onlyAt]
    rw [e1] at h
    exact h
  filter_upwards [ae_all_iff.2 key] with ζ hζ T j
  exact hζ j T

end Sat6Inc
end RationalBilliards
