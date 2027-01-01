/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec05_Proposition53_Lemma56
import RationalBilliards.Sec12_Closing.PropositionsFromStages

/-!
# Propositions 9.8, 10.3 and 11.1 for the points of a stratum

The three exclusion statements of the paper, for every orbit closure of every stratum and every
measure `ν` with the hypotheses of Theorem 1.10, with no further premise.

* `Setting.atLaw`: the setting with the Borel section `M → M̃` chosen for the measure `ν`;
* `Setting.StageData`: a labelling of `ν` by ergodic labels (Definition 2.4) and a canonical flag
  (Proposition 5.3) with the conull set of Lemma 5.7; it exists (`exists_stageData`);
* `Setting.prop_9_8` (tex 4071–4074), `Setting.prop_10_3` (tex 4478–4482), `Setting.prop_11_1`
  (tex 4503–4512).

The three statements speak of exceptional labels.  By Theorem 1.10 there are none (`ν = μ`), and the
paper argues by contradiction; so in the end the statements concern no label, and no example of a
label satisfying their hypotheses can be given.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- (D) the same setting, with the Borel section `M → M̃` (the fundamental domain) chosen for `ν`:
almost every point of `ν` and of the earlier laws has a neighbourhood on which the section is
continuous.  The strata, the cover, the periods and the norms do not change. -/
noncomputable def atLaw (ν : Measure (unitAreaLocus S.P.A)) : Setting g κ :=
  { S with T := S.T.forLaw ν }

variable {S} in
theorem Initial.atLaw {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν) :
    (S.atLaw ν).Initial ν := ⟨h.prob, h.carried, h.uInv, h.sys, h.height⟩

/-- (D) **the data of the stages** of Section 7.4 for `ν` (tex 2440–2505): a labelling `z ↦ η_z` of
`ν` by its ergodic labels (Definition 2.4) and a flag `F_0 ⊂ … ⊂ F_{2n}` that is the canonical flag
of `ν` and of all earlier laws `(a_{-j})_* ν` and for which the bounds of Lemma 5.7 hold almost
surely under each of these laws -/
structure StageData (ν : Measure (unitAreaLocus S.P.A)) where
  lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)
  isLab : IsLabelling ν lab
  Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k
  flag : FlagE S.I S.FI ν Kc (Γm S.I) (Γp S.I) Fl

/-- **the data of the stages exist** -/
theorem exists_stageData {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν) :
    Nonempty (S.StageData ν) := by
  have := S.coverFacts
  have := h.prob
  have hRS : L57R.RowSplit S.I.G := S.T.hRS
  obtain ⟨hKc, hexh⟩ := Kc_spec (g := g) (κ := κ) (A := S.P.A)
  obtain ⟨lab, hlabm, hlab, -⟩ := Labels.exists_label_unitAreaLocus ν h.uInv
  obtain ⟨Fl, hCF, hFlj, hRj⟩ := EarlierLaws.exists_flag_rdGood_earlier S.I S.FI S.hg S.hκ S.x₀
    S.hμ.affine S.hμ.ergodic S.hμ.support S.hdich S.huniq (Sat6.hlen S.P.𝔐) S.hmb S.osel
    (fun q => (hRS.harm_y q).le) ν h.carried h.uInv h.sys h.height Kc (Γm S.I) (Γp S.I)
    (fun Fl hFl => l57Inputs_of S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support S.hdich
      S.huniq S.I S.FI S.osel ν h.uInv h.ae_good h.height Fl hFl Kc hKc hexh
      (L57R.l57Rest_of_inputs S.I S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support S.hdich
        S.huniq (Sat6.hlen S.P.𝔐) hRS S.FI S.osel ν h.uInv h.sys h.height h.ae_good Fl hFl Kc))
    (fun j Fl hFl => Top38D.l57Est_earlier S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support
      S.hdich S.huniq (Sat6.hlen S.P.𝔐) S.I hRS S.FI S.osel ν h.carried h.uInv h.sys h.height
      h.ae_good Kc hKc hexh j Fl hFl)
  exact ⟨⟨lab, ⟨hlabm, hlab⟩, Fl, hCF, hFlj, hRj⟩⟩

variable {S} {ν : Measure (unitAreaLocus S.P.A)} (D : S.StageData ν)

namespace StageData

/-- (D) `n = dim B / 2`, the number of positive exponents of `B` -/
noncomputable abbrev n (_D : S.StageData ν) : ℕ := S.dimB / 2

/-- (D) `η` is an exceptional label (tex 990–1000) -/
abbrev Exc (_D : S.StageData ν) (η : Measure (unitAreaLocus S.P.A)) : Prop :=
  BackwardMoments.IsExceptional id S.μ η

/-- (D) `s(η) = dim S(η)`, `S(η) ⊂ K` the connected stabilizer of `η` under relative translations
(Definition 7.4) -/
noncomputable abbrev dimStab (_D : S.StageData ν) (η : Measure (unitAreaLocus S.P.A)) : ℕ :=
  Module.finrank ℝ (S.I.relStab η)

/-- (D) **the section hypothesis at the positive stage `ℓ`** (tex 2457–2482): flat volume of the
sections of `η` along `span(y, Ê_ℓ, S(η))` -/
def SecPos (ℓ : ℕ) (η : Measure (unitAreaLocus S.P.A)) : Prop :=
  S.I.SecAt (S.I.gWpos S.FI D.Fl (S.I.Gd57 S.FI Kc (Γm S.I) (Γp S.I) D.Fl) ℓ η) η

/-- (D) **the section hypothesis at the negative stage `k`** (tex 2492–2499): flat volume along
`π⁻¹ F_k^⊥ ∩ y^⊥` -/
def SecNeg (k : ℕ) (η : Measure (unitAreaLocus S.P.A)) : Prop :=
  S.I.SecAt (S.I.gWneg S.FI D.Fl (S.I.Gd57 S.FI Kc (Γm S.I) (Γp S.I) D.Fl) k η) η

/-- (D) at the positive stage `ℓ` the group `J_x ⊂ ℝ × Q` of the centred conditional measure is
discrete at almost every center of `η` (the first case of Corollary 7.15) -/
def DiscretePos (ℓ : ℕ) (η : Measure (unitAreaLocus S.P.A)) : Prop :=
  S.I.CaseAt (S.I.DiscC ((S.I.Dpos S.FI Kc (Γm S.I) (Γp S.I) D.Fl (D.dimStab η) ℓ η).zetaU η)) η

/-- (D) the same at the negative stage `k` -/
def DiscreteNeg (k : ℕ) (η : Measure (unitAreaLocus S.P.A)) : Prop :=
  S.I.CaseAt (S.I.DiscC ((S.I.Dneg S.FI Kc (Γm S.I) (Γp S.I) D.Fl k η).zetaU η)) η

/-- (D) at the positive stage `ℓ` the identity component of `J_x` is a line with both projections
nonzero, at almost every center of `η` (the mixed case of Corollary 7.15) -/
def MixedPos (ℓ : ℕ) (η : Measure (unitAreaLocus S.P.A)) : Prop :=
  S.I.CaseAt (S.I.MixC ((S.I.Dpos S.FI Kc (Γm S.I) (Γp S.I) D.Fl (D.dimStab η) ℓ η).zetaU η)) η

end StageData

/-- the record of inputs of Theorem 1.10 at `ν` -/
private noncomputable def inp (S : Setting g κ) {ν : Measure (unitAreaLocus S.P.A)}
    [IsProbabilityMeasure ν] (h : S.Initial ν) : Inputs38X₀ S.hg S.hκ S.P.𝔐 S.x₀ S.μ S.hμ.affine
      S.hμ.ergodic S.hμ.support ν h.carried h.uInv h.sys h.height := ⟨S.T⟩

/-- **Proposition 9.8 (The discrete case is excluded)** (tex 4071–4074): "At every stage
`1 ≤ k ≤ 2n` of Section 7.4, the group `J_x` cannot be discrete on a set of exceptional labels of
positive mass."

`ν` satisfies the hypotheses of Theorem 1.10.  The stages of Section 7.4 are the positive stages
`0 ≤ ℓ < n` (the stage adds the direction of the exponent `λ_{ℓ+1}`) and the negative stages
`1 ≤ k ≤ n`; a label is at a stage if the section hypothesis of the stage holds, and at the negative
stages `S(η) = K` (Section 11 comes before them).  `D` is any choice of the data of the stages; they
exist, `(S.atLaw ν).exists_stageData h.atLaw`. -/
theorem prop_9_8 (h : S.Initial ν) (D : (S.atLaw ν).StageData ν) :
    (∀ ℓ < D.n, ∀ᵐ z ∂ν, D.Exc (D.lab z) → D.SecPos ℓ (D.lab z) → ¬ D.DiscretePos ℓ (D.lab z)) ∧
    ∀ k, 1 ≤ k → k ≤ D.n → ∀ᵐ z ∂ν, D.Exc (D.lab z) →
      (S.atLaw ν).I.relStab (D.lab z) = (S.atLaw ν).I.G.V.K → D.SecNeg k (D.lab z) →
        ¬ D.DiscreteNeg k (D.lab z) := by
  have := h.prob
  obtain ⟨h1, h2⟩ := (inp S h).prop98
  refine ⟨fun ℓ hℓ => ?_, fun k hk1 hk => h2 D.lab D.isLab D.Fl D.flag k hk1 hk⟩
  have h3 := ae_all_iff.2 fun s => h1 D.lab D.isLab D.Fl D.flag s ℓ hℓ
  filter_upwards [h3] with z hz hex hsec
  exact hz _ ⟨hex, rfl⟩ hsec

/-- **Proposition 10.3 (The mixed case is excluded)** (tex 4478–4482): "At every positive stage
`0 ≤ ℓ < n`, the mixed alternative of Corollary 7.15 cannot hold on a set of exceptional labels of
positive mass." -/
theorem prop_10_3 (h : S.Initial ν) (D : (S.atLaw ν).StageData ν) :
    ∀ ℓ < D.n, ∀ᵐ z ∂ν, D.Exc (D.lab z) → D.SecPos ℓ (D.lab z) → ¬ D.MixedPos ℓ (D.lab z) := by
  have := h.prob
  intro ℓ hℓ
  have h3 := ae_all_iff.2 fun s => (inp S h).prop103 D.lab D.isLab D.Fl D.flag s ℓ hℓ
  filter_upwards [h3] with z hz hex hsec
  exact hz _ ⟨hex, rfl⟩ hsec

/-- **Proposition 11.1 (Relative directions)** (tex 4503–4512): "Suppose that there is section
volume at the stage `D = span(x, y, Ê_n, S)` … Then `S = K` almost surely", for the exceptional
labels; the earlier labels `(a_{-j})_* η` have section volume at the transported stage by
equivariance. -/
theorem prop_11_1 (h : S.Initial ν) (D : (S.atLaw ν).StageData ν) :
    ∀ᵐ z ∂ν, D.Exc (D.lab z) → D.SecPos D.n (D.lab z) →
      (S.atLaw ν).I.relStab (D.lab z) = (S.atLaw ν).I.G.V.K := by
  have := h.prob
  exact (inp S h).prop111 D.lab D.isLab D.Fl D.flag

end Setting

end Sat21
end RationalBilliards
