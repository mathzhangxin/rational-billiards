/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.ExceptionalPairs
import RationalBilliards.Sec09_Counting.StagePlaneData

/-!
# The row frames at `k = 2n` for the partners of the matching cell

`planeData_of_rowFramesSc`: the plane data of the packing step of Section 9 at `k = 2n` from the
row frames of the partners in the matching cell of the source (tex 3808–3822).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal

namespace RationalBilliards
namespace Sat6Row

open ExperimentCore StratumDisc DiscreteAssembly StageTestsV4 StageIncV3 GridAtStage

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- **Row frames for the partners in `Sc`** (tex 3808–3822); `hκ` and `htrP` are asked for
`a ∈ Sc N j ω` instead of `a ∈ S.Suc N j ω`. -/
structure RowFramesSc (S : Skeleton K p₀) (h : ℕ) (lamJ γ : ℝ) (yP : S.Pt → Fin K.d → ℝ)
    (Good : ℕ → ℕ → S.X → Prop) (Sc : ℕ → ℕ → S.X → Set S.Pt) where
  hlam : lamJ = 1
  s : ℕ
  hm : K.m = s + 1
  Sf : Matrix (Fin K.d) (Fin s) ℝ
  hSf : Sf.transpose * Sf = 1
  Q₀ : Matrix (Fin K.d) (Fin K.m) ℝ
  hQ₀ : Q₀.transpose * Q₀ = 1
  φ : ℕ → ℕ → S.X → (Fin K.d → ℝ) →ₗ[ℝ] ℝ
  Cx : ℝ
  κ₀ : ℝ
  d₀ : ℝ
  Crad : ℝ
  hφy : ∀ N j ω, Good N j ω → φ N j ω (S.y N j ω) = 1
  hφS : ∀ N j ω, Good N j ω → ∀ c, φ N j ω (Sf *ᵥ c) = 0
  hCx : 0 ≤ Cx
  hφb : ∀ N j ω, Good N j ω → ∀ u, |φ N j ω u| ≤ Cx * eucl u
  /-- (G) "by pairing with `x_i` in the common patch" (tex 3815–3816) -/
  hκ : ∀ N j ω a, Good N j ω → a ∈ Sc N j ω → κ₀ ≤ φ N j ω (yP a)
  hd₀ : 0 < d₀
  htrP : ∀ N j ω a, Good N j ω → a ∈ Sc N j ω →
    d₀ ≤ eucl (yP a - Sf *ᵥ (Sf.transpose *ᵥ yP a))
  htr : ∀ N j ω, Good N j ω → d₀ ≤ eucl (S.y N j ω - Sf *ᵥ (Sf.transpose *ᵥ S.y N j ω))
  hfix : ∀ N j ω, Good N j ω → S.A (S.out N j (j + h) ω) * Sf = Sf
  hAy : ∀ N j ω, Good N j ω →
    eucl (S.A (S.out N j (j + h) ω) *ᵥ S.y N j ω) ≤ Crad * Real.exp (-(h : ℝ))
  hκ₀ : 0 < κ₀
  hκτ : Cx * Real.exp (-(6 * h)) ≤ κ₀ / 2
  hrowC : 4 * Real.exp (-(6 * h)) / κ₀ ≤ K.C₀ * K.ρb * Real.exp (-(4 * h))
  hg1 : Real.exp (-(6 * h)) / d₀ ≤ 1 / 2
  hg2 : 2 * (K.C * Real.exp h) ^ 2 * (Real.exp (-(6 * h)) / d₀) ≤ 1
  hJ : Crad / d₀ ≤ K.KJ * Real.exp (γ * h)

/-- **`PlaneData` at `k = 2n` from the row frames of the partners in `Sc`**: `hSc` says that, for
the kernel of a message, almost every partner that succeeds for a candidate with this message lies
in the set `Sc` of the candidate. -/
theorem planeData_of_rowFramesSc {S : Skeleton K p₀} {h : ℕ} {lamJ γ : ℝ}
    {yP : S.Pt → Fin K.d → ℝ} {Good : ℕ → ℕ → S.X → Prop} {Sc : ℕ → ℕ → S.X → Set S.Pt}
    (Gp : ChartGridPin S h)
    (Fr : ∀ ζ : S.Ξ, RowFramesSc S h lamJ γ yP
      (fun N j ω => ω ∈ S.Lab ζ ∧ retGood S h Good N j ω) Sc)
    (hSc : ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ ω,
      (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
        a ∈ S.Suc N j ω → a ∈ Sc N j ω)
    (hgood : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → Good N j ω)
    (hrow : ∀ ζ N j ω a, ω ∈ S.Lab ζ → retGood S h Good N j ω → a ∈ S.Suc N j ω →
      ∃ (t : ℝ) (c : Fin (Fr ζ).s → ℝ),
        eucl (yP a - t • S.y N j ω - (Fr ζ).Sf *ᵥ c) ≤ Real.exp (-(6 * h))) :
    PlaneData S h lamJ γ := by
  intro N ζ j m T hT _
  filter_upwards [hSc N ζ j m] with a haS hsuc
  have hG : ∀ ω ∈ T, ω ∈ S.Lab ζ ∧ retGood S h Good N j ω := fun ω hω =>
    ⟨(hT ω hω).1.1.1, hgood N j ω (hT ω hω).1.1.2 (hT ω hω).1.2, (hT ω hω).1.1.2,
      (hT ω hω).1.2⟩
  have hs : ∀ ω ∈ T, a ∈ Sc N j ω := fun ω hω => haS ω (hT ω hω) (hsuc ω hω)
  have hl : lamJ = 1 := (Fr ζ).hlam
  subst hl
  exact Disc38Repair.planeData_list_of_rowtest S h γ (Fr ζ).hm (Fr ζ).Sf (Fr ζ).hSf (Fr ζ).Q₀
    (Fr ζ).hQ₀ yP
    N j T a (fun ω hω => hrow ζ N j ω a (hG ω hω).1 (hG ω hω).2 (hsuc ω hω)) ((Fr ζ).φ N j)
    (fun ω hω => (Fr ζ).hφy N j ω (hG ω hω)) (fun ω hω => (Fr ζ).hφS N j ω (hG ω hω))
    (Fr ζ).hCx (fun ω hω => (Fr ζ).hφb N j ω (hG ω hω))
    (fun ω hω => (Fr ζ).hκ N j ω a (hG ω hω) (hs ω hω)) (Fr ζ).hd₀
    (fun ⟨ω, hω⟩ => (Fr ζ).htrP N j ω a (hG ω hω) (hs ω hω))
    (fun ω hω => (Fr ζ).htr N j ω (hG ω hω)) K.hC
    (fun ω hω v => nsq_A_le Gp ⟨(hG ω hω).2.2.1, (hG ω hω).2.2.2⟩ v)
    (fun ω hω v => nsq_le_A Gp ⟨(hG ω hω).2.2.1, (hG ω hω).2.2.2⟩ v)
    (fun ω hω => (Fr ζ).hfix N j ω (hG ω hω)) (fun ω hω => (Fr ζ).hAy N j ω (hG ω hω))
    (Fr ζ).hκ₀ (Fr ζ).hκτ (Fr ζ).hrowC (Fr ζ).hg1 (Fr ζ).hg2 (Fr ζ).hJ

end Sat6Row
end RationalBilliards
