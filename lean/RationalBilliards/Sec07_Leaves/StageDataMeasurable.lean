/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.CaseIndependentOfFrame
import RationalBilliards.Sec05_Flags.EarlierLaws
import RationalBilliards.Sec05_Flags.SecondRowOnStratum

/-!
# Stage data chosen measurably from the label

"We can use orthonormal frames of `Q` selected from the label" (tex 2538–2541): the cases of a
stage do not depend on the choice of its data, for almost every label (`ae_map_caseAt_iff_Dneg`); a
property of almost every point holds almost surely for almost every label (`ae_map_goodLabels`);
Lemma 5.7 under the earlier laws (`l57Est_earlier`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18
namespace Top38D

open Dynamics Moduli Centered Units2 StratumInputs StratumInputs.CoordData CaseMeas CaseQFree
open Top10

set_option linter.unusedSectionVars false

/-! ### Null measurability of a case set from an almost sure equivalence -/

/-- `{P ∧ Q'}` is null measurable if `{P ∧ Q}` is and `Q' ↔ Q` almost everywhere on `P`. -/
theorem nm_case_congr {α : Type*} [MeasurableSpace α] {m : Measure α} {P Q Q' : α → Prop}
    (h : NullMeasurableSet {x | P x ∧ Q x} m) (hQ : ∀ᵐ x ∂m, P x → (Q' x ↔ Q x)) :
    NullMeasurableSet {x | P x ∧ Q' x} m := by
  refine h.congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hQ] with x hx
  constructor
  · intro hx'
    have hx'' : P x ∧ Q x := hx'
    exact show P x ∧ Q' x from ⟨hx''.1, (hx hx''.1).2 hx''.2⟩
  · intro hx'
    have hx'' : P x ∧ Q' x := hx'
    exact show P x ∧ Q x from ⟨hx''.1, (hx hx''.1).1 hx''.2⟩

/-- `{(P ∧ Q') ∧ Q'}` is null measurable if `{P ∧ Q}` is and `Q' ↔ Q` almost everywhere on
`P` (the form asked by a closing theorem whose stage class already contains the case). -/
theorem nm_case_congr_self {α : Type*} [MeasurableSpace α] {m : Measure α} {P Q Q' : α → Prop}
    (h : NullMeasurableSet {x | P x ∧ Q x} m) (hQ : ∀ᵐ x ∂m, P x → (Q' x ↔ Q x)) :
    NullMeasurableSet {x | (P x ∧ Q' x) ∧ Q' x} m := by
  refine (nm_case_congr h hQ).congr
    (Filter.eventuallyEqSet_iff.2 (Eventually.of_forall fun x => ?_))
  constructor
  · intro hx'
    have hx'' : P x ∧ Q' x := hx'
    exact show (P x ∧ Q' x) ∧ Q' x from ⟨hx'', hx''.2⟩
  · intro hx'
    have hx'' : (P x ∧ Q' x) ∧ Q' x := hx'
    exact show P x ∧ Q' x from hx''.1

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

/-! ### The good labels, for the law of the labels -/

/-- **A property of `ν`-almost every point holds almost surely for almost every label, with
respect to the law `ν.map lab` of the labels** (`CaseMeas.exists_goodLabels` restated; the set of
good labels found there is Giry measurable).  Hypotheses (D): the labelling is measurable,
`ν = ∫ lab dν`, the labels are almost surely finite. -/
theorem ae_map_goodLabels {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    (hbind : ν = ν.bind lab) (hprob : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z))
    {Rp : unitAreaLocus A → Prop} (hRν : ∀ᵐ x ∂ν, Rp x) :
    ∀ᵐ η ∂(ν.map lab), IsFiniteMeasure η ∧ ∀ᵐ x ∂η, Rp x := by
  obtain ⟨Gd, hGd, hGd0, hGdη⟩ := exists_goodLabels hlab hbind hprob hRν
  have hae : ∀ᵐ η ∂(ν.map lab), η ∈ Gd := by
    rw [ae_iff]
    change (ν.map lab) Gdᶜ = 0
    rw [Measure.map_apply hlab hGd.compl]
    exact ae_iff.1 hGd0
  exact hae.mono hGdη

section StageData

variable (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-! ### Stage data -/

/-- **(D) Coordinate data of the positive stage `ℓ` for the labels of `ν`** (tex 2401–2405,
2457–2482, (7.3); "We can use orthonormal frames of `Q` selected from the label", tex 2538–2541): a
function `Dl` of the label such that, for almost every label `η` (law `ν.map lab`) with
`dim S(η) = s`, `Dl η` is frame-free coordinate data of the stage (`CaseQFree.PosDataQ`: `ι_Q`
frames a complement of `S(η)` in `K`, `(y, A)` frames `W_ℓ = span(y, S(η), Ê_ℓ)`,
`e ∈ W_{ℓ+1} \ W_ℓ` at almost every center, the stage direction has zero `Q` coordinate). No
property is asked at the other labels, and no particular choice of frames is fixed. It is satisfied
by the jointly Borel family `CanonPlanes.DposC` (`Top38D.posStageData_DposC`, file
`Top38StageDataC`) and by the pinned data `Dpos`. -/
def PosStageData (ν : Measure (unitAreaLocus A))
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (s ℓ : ℕ)
    (Dl : Measure (unitAreaLocus A) → I.CoordData (s + ℓ) (I.G.V.r - s)) : Prop :=
  ∀ᵐ η ∂(ν.map lab), Module.finrank ℝ (I.relStab η) = s →
    PosDataQ FI Fl Kc Γm Γp s ℓ η (Dl η)

/-- **(D) Coordinate data of the negative stage `k` for the labels of `ν`** (tex 2492–2499): a
function `Dl` of the label such that `Dl η` is the paper's coordinate data
(`StratumInputs.NegData`: `(y, A)` frames `W_k^- = (ℝy + Ê_k)^{⊥_Ω}`, `e ∈ W_{k-1}^- \ W_k^-`,
`Q = 0`) for almost every label `η` (law `ν.map lab`).  It is satisfied by the jointly measurable
family `Top38D.DnegC` (`Top38D.negStageData_DnegC`, file `Top38StageDataC`) and by the pinned data
`Dneg`. -/
def NegStageData (ν : Measure (unitAreaLocus A))
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (k : ℕ)
    (Dl : Measure (unitAreaLocus A) → I.CoordData (I.dwn k) 0) : Prop :=
  ∀ᵐ η ∂(ν.map lab), I.NegData FI Kc Γm Γp Fl k η (Dl η)

/-! ### Per label: the case, the deck relation and the frame facts do not depend on the choice -/

/-- **The discrete and the mixed case of frame-free positive data are those of `Dpos`** at a label
(finite, reading predicate and Lemma 7.2 almost surely, `dim S(η) = s`) under the section
hypothesis: `CaseQFree.caseAt_posQ_iff` with the paper's data, which exist (`posData_exists`).
Hypotheses: `I7`, `hR` (G); `hFl` (D); `hgap` (Theorem 3.1); `hRd`, `hcompl`; `hs`, `hℓ`, `hD` (D);
`hsec` (the section hypothesis). -/
theorem caseAt_iff_Dpos (I7 : Sec7Inputs I.G) (hFl : ∀ k hk, Measurable (Fl k hk))
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {s ℓ : ℕ}
    (hs : Module.finrank ℝ (I.relStab η) = s) (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {D : I.CoordData (s + ℓ) (I.G.V.r - s)} (hD : PosDataQ FI Fl Kc Γm Γp s ℓ η D)
    (hsec : I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η) :
    (I.CaseAt (I.DiscC (D.zetaU η)) η ↔
        I.CaseAt (I.DiscC ((I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU η)) η) ∧
      (I.CaseAt (I.MixC (D.zetaU η)) η ↔
        I.CaseAt (I.MixC ((I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU η)) η) :=
  caseAt_posQ_iff FI Fl Kc Γm Γp I7 hR hgap η hRd hcompl hs hℓ hD
    (posDataQ_of_posData FI Fl Kc Γm Γp hs
      (I.Dpos_spec FI Kc Γm Γp (I.posData_exists I7 Fl hFl hR hgap η hRd hs hℓ))) hsec

/-- **The discrete case of the paper's negative data is that of `Dneg`** at a label
(`CaseQFree.caseAll_neg_iff` twice; the paper's data exist, `negData_exists`).  Hypotheses as
in `caseAt_iff_Dpos`, with `1 ≤ k ≤ n`. -/
theorem caseAt_iff_Dneg (I7 : Sec7Inputs I.G) (hFl : ∀ k hk, Measurable (Fl k hk))
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2)
    {D : I.CoordData (I.dwn k) 0} (hD : I.NegData FI Kc Γm Γp Fl k η D)
    (hsec : I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η) :
    I.CaseAt (I.DiscC (D.zetaU η)) η ↔
      I.CaseAt (I.DiscC ((I.Dneg FI Kc Γm Γp Fl k η).zetaU η)) η :=
  (caseAll_neg_iff FI Fl Kc Γm Γp I7 hFl hR hgap η hRd hcompl hk1 hkn hD hsec).symm.trans
    (caseAll_neg_iff FI Fl Kc Γm Γp I7 hFl hR hgap η hRd hcompl hk1 hkn
      (I.Dneg_spec FI Kc Γm Γp (I.negData_exists I7 Fl hFl hR hgap η hRd hk1 hkn)) hsec)

/-! ### For the law of the labels -/

/-- **The cases of stage data and of `Dpos` agree at almost every label** (law of the labels):
`caseAt_iff_Dpos` at the good labels.  Hypotheses: `I7`, `hR` (G); `hFl` (D); `hgap`; `hgoodL`
(reading predicate and Lemma 7.2 for almost every label, `ae_map_goodLabels`); `hℓ` (D); `hDl` (D:
`PosStageData`). -/
theorem ae_map_caseAt_iff_Dpos (I7 : Sec7Inputs I.G) (hFl : ∀ k hk, Measurable (Fl k hk))
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hgoodL : ∀ᵐ η ∂(ν.map lab), IsFiniteMeasure η ∧ ∀ᵐ x ∂η,
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x ∧
        ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {Dl : Measure (unitAreaLocus A) → I.CoordData (s + ℓ) (I.G.V.r - s)}
    (hDl : PosStageData FI Fl Kc Γm Γp ν lab s ℓ Dl) :
    ∀ᵐ η ∂(ν.map lab), Module.finrank ℝ (I.relStab η) = s →
      I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η →
      (I.CaseAt (I.DiscC ((Dl η).zetaU η)) η ↔
          I.CaseAt (I.DiscC ((I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU η)) η) ∧
        (I.CaseAt (I.MixC ((Dl η).zetaU η)) η ↔
          I.CaseAt (I.MixC ((I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU η)) η) := by
  have hDl' : ∀ᵐ η ∂(ν.map lab), Module.finrank ℝ (I.relStab η) = s →
      PosDataQ FI Fl Kc Γm Γp s ℓ η (Dl η) := hDl
  filter_upwards [hgoodL, hDl'] with η hη hD hs hsec
  obtain ⟨hfin, hRc⟩ := hη
  exact caseAt_iff_Dpos FI Fl Kc Γm Γp I7 hFl hR hgap η (hRc.mono fun _ h => h.1)
    (hRc.mono fun _ h => h.2) hs hℓ (hD hs) hsec

/-- **The discrete cases of negative stage data and of `Dneg` agree at almost every label**
(law of the labels; `caseAt_iff_Dneg` at the good labels). -/
theorem ae_map_caseAt_iff_Dneg (I7 : Sec7Inputs I.G) (hFl : ∀ k hk, Measurable (Fl k hk))
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hgoodL : ∀ᵐ η ∂(ν.map lab), IsFiniteMeasure η ∧ ∀ᵐ x ∂η,
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x ∧
        ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2)
    {Dl : Measure (unitAreaLocus A) → I.CoordData (I.dwn k) 0}
    (hDl : NegStageData FI Fl Kc Γm Γp ν lab k Dl) :
    ∀ᵐ η ∂(ν.map lab), I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η →
      (I.CaseAt (I.DiscC ((Dl η).zetaU η)) η ↔
        I.CaseAt (I.DiscC ((I.Dneg FI Kc Γm Γp Fl k η).zetaU η)) η) := by
  have hDl' : ∀ᵐ η ∂(ν.map lab), I.NegData FI Kc Γm Γp Fl k η (Dl η) := hDl
  filter_upwards [hgoodL, hDl'] with η hη hD hsec
  obtain ⟨hfin, hRc⟩ := hη
  exact caseAt_iff_Dneg FI Fl Kc Γm Γp I7 hFl hR hgap η (hRc.mono fun _ h => h.1)
    (hRc.mono fun _ h => h.2) hk1 hkn hD hsec

end StageData

/-! ### Lemma 5.7 under the earlier laws -/

/-- **The estimates of Lemma 5.7 under the earlier laws**: the hypotheses of Theorem
1.10 pass to the earlier law (`EarlierLaws.thm18Hyps_earlier`), so `Top10.l57Inputs_of` and
`L57R.l57Rest_of_inputs` apply to it with a flag canonical for it. The constants of the field
`tail` may depend on `j` (the paper has them uniform in `j`, tex 1740–1751; the uniformity is not
used). Hypotheses: those of Theorem 1.10, `hdich`, `huniq`, `hlen`, `hRS`, `O` (as at the top
level), `hgoodν` (E: `ae_good_of_heights`), the compact exhaustion (D). -/
theorem l57Est_earlier [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (I : StratumInputs 𝔐 μ) (hRS : L57R.RowSplit I.G) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgoodν : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (Kc : ℕ → Set (unitAreaLocus A)) (hKc : ∀ n, IsCompact (Kc n))
    (hexh : ∀ K : Set (unitAreaLocus A), IsCompact K → ∃ n, K ⊆ Kc n) (j : ℕ)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (hFl : I.IsCanonFlag FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl) :
    EarlierLaws.L57Est I FI Fl Kc (Top10.Γm I) (Top10.Γp I)
      (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) := by
  obtain ⟨-, h2, h3, h4⟩ :=
    EarlierLaws.thm18Hyps_earlier I hg hκ x₀ hsupp ν hνM hU hsys hheight j
  have hgj := EarlierLaws.ae_good_earlier I ν hgoodν (-(j : ℝ))
  have H := l57Inputs_of hg hκ x₀ hμ herg hsupp hdich huniq I FI O
    (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) h2 hgj h4 Fl hFl Kc hKc hexh
    (L57R.l57Rest_of_inputs I hg hκ x₀ hμ herg hsupp hdich huniq hlen hRS FI O
      (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) h2 h3 h4 hgj Fl hFl Kc)
  exact ⟨H.ext, H.vol, H.tail⟩

end Top38D
end Thm18
end RationalBilliards
