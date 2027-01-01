/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.LiftedCylinders
import RationalBilliards.Sec15_LShape.Rates

/-!
# Lemma 15.14 (cyclic covers) for polygonal surfaces, from the probability of `χ(γ) = 0`

For a finite family of values `χ_j` on the sides, `p` prime, such that `χ_j` vanishes on the core
curve of each cylinder for the same proportion `β` of the `j` (`HasProb`): the identity
`𝔼 Φ_{Z_χ}(R) = p β Φ_Z(R) + (1 - β)/p² · Φ_Z(R/p)` (`cyclic_average`, tex 6116–6151), and
"Consequently" (tex 6126–6128): if all `Φ_{Z_χ}` converge at rate `r`, so does `Φ_Z`
(`convergesAtRate_of_covers`). `HasProb` for the nonzero classes of `H¹(Z; 𝔽_p)` is proved in
`Sec15_LShape/CohomologyClasses.lean` and `Sec15_LShape/CoreCurveNonzero.lean`.
-/

open Set Filter Asymptotics

namespace RationalBilliards
namespace PolySystem

variable {ι : Type*} {S : PolySystem ι} {p : ℕ}

lemma count_mono [Finite ι] (hS : S.IsTranslationSurface) {R R' : ℝ} (h : R ≤ R') :
    S.count R ≤ S.count R' :=
  ncard_le_ncard (fun _ hF a ha => (hF a ha).trans h) (finite_familiesUpTo' hS R')

variable (S) in
/-- (D) `Φ_Z(R) = N_Z(R)/R²` (tex 6068–6071) -/
noncomputable def rate (R : ℝ) : ℝ := (S.count R : ℝ) / R ^ 2

variable [hp : Fact p.Prime] {J : Type*} [Fintype J]

variable (S) in
/-- (D) **the proportion of the classes that vanish on a core curve is `β`, for every cylinder**
(tex 6131–6136) -/
def HasProb (χ : J → ι → ℂ × ℂ → ZMod p) (β : ℝ) : Prop :=
  ∀ F : S.Family, ({j | Vanishes (χ j) F}.ncard : ℝ) = β * Fintype.card J

/-- double counting -/
private lemma sum_ncard {α : Type*} {U : Set α} (hU : U.Finite) (V : J → α → Prop) {b : ℝ}
    (hV : ∀ F, ({j | V j F}.ncard : ℝ) = b) :
    ∑ j, ({F | V j F ∧ F ∈ U}.ncard : ℝ) = b * U.ncard := by
  classical
  have h1 : ∀ j, ({F | V j F ∧ F ∈ U}.ncard : ℝ) =
      ∑ F ∈ hU.toFinset, if V j F then (1 : ℝ) else 0 := fun j => by
    rw [Finset.sum_boole, ← ncard_coe_finset]
    congr 2
    ext F
    simp [and_comm]
  have h2 : ∀ F, (∑ j, if V j F then (1 : ℝ) else 0) = b := fun F => by
    rw [← hV F, Finset.sum_boole, ← ncard_coe_finset]
    congr 2
    ext j
    simp
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [h2, Finset.sum_const, nsmul_eq_mul]
  rw [ncard_eq_toFinset_card U hU, mul_comm]

/-- **The average over the covers** (tex 6121–6125, 6149–6151) -/
theorem cyclic_average [Finite ι] [Nonempty J] (hS : S.IsTranslationSurface)
    {χ : J → ι → ℂ × ℂ → ZMod p} (hχ : ∀ j, S.IsCochain (χ j)) {β : ℝ} (hβ : S.HasProb χ β) {R : ℝ}
    (hR : 0 < R) : (∑ j, (S.cyclicCover (χ j)).rate R) / Fintype.card J =
      p * β * S.rate R + (1 - β) / (p : ℝ) ^ 2 * S.rate (R / p) := by
  have hJ : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h1 := sum_ncard (finite_familiesUpTo' hS R) (fun j F => Vanishes (χ j) F) hβ
  have h2 := sum_ncard (finite_familiesUpTo' hS (R / p)) (fun j F => ¬ Vanishes (χ j) F)
    (b := (1 - β) * Fintype.card J) fun F => by
      have h3 := ncard_add_ncard_compl {j | Vanishes (χ j) F}
      have h4 : ({j | Vanishes (χ j) F}ᶜ).ncard = {j | ¬ Vanishes (χ j) F}.ncard := rfl
      rw [h4, Nat.card_eq_fintype_card] at h3
      have h5 : ({j | Vanishes (χ j) F}.ncard : ℝ) + {j | ¬ Vanishes (χ j) F}.ncard =
        Fintype.card J := by exact_mod_cast h3
      rw [hβ F] at h5
      linear_combination h5
  have h3 : ∑ j, ((S.cyclicCover (χ j)).count R : ℝ) =
      p * (β * Fintype.card J * S.count R) + (1 - β) * Fintype.card J * S.count (R / p) := by
    unfold count
    rw [← h1, ← h2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact_mod_cast count_cyclicCover hS (hχ j) R
  unfold rate
  rw [← Finset.sum_div, h3]
  field_simp

/-- **Lemma 15.14, "Consequently"** (tex 6126–6128, 6153–6178), for polygonal surfaces: if
`Φ_{Z_χ}` converges at rate `r` for every `χ` of the family, then `Φ_Z` converges at rate `r` -/
theorem convergesAtRate_of_covers [Finite ι] [Nonempty J] (hS : S.IsTranslationSurface)
    {χ : J → ι → ℂ × ℂ → ZMod p} (hχ : ∀ j, S.IsCochain (χ j)) {h : ℕ} (hh : 2 ≤ h)
    (hβ : S.HasProb χ (((p : ℝ) ^ (2 * h - 1) - 1) / ((p : ℝ) ^ (2 * h) - 1))) {ρ : ℝ → ℝ}
    (hρ : ∀ t, 1 ≤ t → 0 < ρ t ∧ ρ t ≤ 1)
    (hc : ∀ j, ConvergesAtRate (S.cyclicCover (χ j)).rate (majorant ρ)) :
    ConvergesAtRate S.rate (majorant ρ) := by
  refine convergesAtRate_of_cyclic_average hρ (Φχ := fun j => (S.cyclicCover (χ j)).rate)
    hp.out.two_le hh (fun R hR => cyclic_average hS hχ hβ hR) hc fun a b ha => ?_
  refine ⟨S.count b / a ^ 2, fun R hR => ?_⟩
  have hR0 : 0 < R := ha.trans_le hR.1
  have h1 : (S.count R : ℝ) ≤ S.count b := by exact_mod_cast count_mono hS hR.2
  unfold rate
  rw [abs_of_nonneg (by positivity)]
  gcongr
  exact hR.1

end PolySystem
end RationalBilliards
