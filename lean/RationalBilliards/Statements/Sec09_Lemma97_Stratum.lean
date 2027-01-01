/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec09_Lemma92
import RationalBilliards.Statements.Sec09_Lemma97

/-!
# Lemma 9.7 for the points of a stratum

* `Setting.RetGrp`, `Setting.retG`: the countable group of the matrices of the flat transport, and
  the return matrix from time `-j` to time zero in it;
* `Setting.VisitData`: the messages, the retention and the success probabilities at the visits of
  the points of a stratum; `VisitData.toVisits`: with the actual return matrices they are visits in
  the sense of `Averaged.Visits`;
* `Setting.lemma_9_7` (tex 3951–3990): the averaged counting for these visits, with the three
  assumptions of the paper;
* `Setting.lemma_9_7_incidence`: the assumption (i) is a theorem at the stages of Section 9, with
  the rate of Lemma 9.2.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10 Sat22
  Sat10Inc StageCodingV3 StratumCharts StratumDisc2 Averaged Averaged.Visits

/-- the labels are concentrated on their atoms at almost every label (for the law of the labels) -/
theorem ae_map_atom {Z : Type} [MeasurableSpace Z] (LC : GeomAtlas.LabelCode Z) {ν : Measure Z}
    {lab : Z → Measure Z} (hm : Measurable lab) (hprob : ∀ᵐ z ∂ν, IsProbabilityMeasure (lab z))
    (hbind : ν = ν.bind lab) (hatom : ∀ᵐ z ∂ν, ∀ᵐ w ∂(lab z), lab w = lab z) :
    ∀ᵐ ζ ∂(ν.map lab), ∀ᵐ w ∂ζ, lab w = ζ := by
  classical
  set A : Set (Measure Z) := {ζ | ζ univ = 1} with hA
  have hAm : MeasurableSet A :=
    Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton 1)
  let K : ProbabilityTheory.Kernel (Measure Z) Z :=
    ⟨fun ζ => if ζ ∈ A then ζ else 0, Measurable.ite hAm measurable_id measurable_const⟩
  have hKA : ∀ ζ ∈ A, K ζ = ζ := fun ζ hζ => ite_eq_left hζ
  have hK : ProbabilityTheory.IsFiniteKernel K := ⟨1, ENNReal.one_lt_top, fun ζ => by
    by_cases hζ : ζ ∈ A
    · rw [hKA ζ hζ]; exact le_of_eq hζ
    · have e : K ζ = 0 := ite_eq_right hζ
      rw [e]; simp⟩
  set B : Set (Measure Z × Z) := {q | LC.code (lab q.2) = LC.code q.1 ∧ lab q.2 ∈ A} with hB
  have hBm : MeasurableSet B :=
    (measurableSet_eq_fun (LC.hcode.comp (hm.comp measurable_snd))
      (LC.hcode.comp measurable_fst)).inter
      ((hm.comp measurable_snd) hAm)
  have hGm : MeasurableSet (A ∩ {ζ | K ζ (Prod.mk ζ ⁻¹' Bᶜ) = 0}) :=
    hAm.inter (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hBm.compl
      (measurableSet_singleton 0))
  have hp2 := ae_ae_of_bind ν lab hm hbind hprob
  have key : ∀ᵐ ζ ∂(ν.map lab), ζ ∈ A ∩ {ζ | K ζ (Prod.mk ζ ⁻¹' Bᶜ) = 0} := by
    refine (ae_map_iff hm.aemeasurable hGm).2 ?_
    filter_upwards [hprob, hatom, hp2] with z h1 h2 h3
    have hz : lab z ∈ A := measure_univ
    refine ⟨hz, ?_⟩
    show K (lab z) _ = 0
    rw [hKA _ hz]
    refine measure_mono_null (fun w hw => ?_) (ae_iff.1 (h2.and h3))
    exact fun hc => hw ⟨congrArg LC.code hc.1, hc.2.measure_univ⟩
  filter_upwards [key] with ζ ⟨h1, h2⟩
  have h2' : K ζ (Prod.mk ζ ⁻¹' Bᶜ) = 0 := h2
  rw [hKA ζ h1] at h2'
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2'] with w hw
  obtain ⟨h3, h4⟩ : (ζ, w) ∈ B := not_not.1 hw
  have e := congrArg LC.dec h3
  rwa [LC.dec_code _ ⟨h4⟩, LC.dec_code _ ⟨h1⟩] at e

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ}

/-- (D) **the countable group of the matrices of the flat transport** on `V` between marked points
("the possible matrices come from the countable deck system", tex 3230–3231) -/
def RetGrp (S : Setting g κ) : Type := ↥(S.I.G.ρ).range

variable (S : Setting g κ)

noncomputable instance : Group S.RetGrp := inferInstanceAs (Group ↥(S.I.G.ρ).range)

instance : MeasurableSpace S.RetGrp := ⊤

instance : MeasurableSingletonClass S.RetGrp := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

instance : Countable S.RetGrp := (S.I.G.ρ).rangeRestrict_surjective.countable

/-- (D) **the return matrix `T_j`** (tex 3655, 3959): the transport from time `-j` to time zero read
in the marked lifts of `a_{-j} Y` and `Y`, as an element of the group -/
noncomputable def retG (j : ℕ) (Y : unitAreaLocus S.P.A) : S.RetGrp :=
  (S.I.G.ρ).rangeRestrict (γret S.I.G j Y)⁻¹

/-- `retG` is the matrix `retT` of Lemma 9.2 -/
theorem toMatrix_retG (j : ℕ) (Y : unitAreaLocus S.P.A) :
    LinearMap.toMatrix' (S.retG j Y).1.toLinearMap = S.retT j Y := rfl

/-- `retG` and `retT` separate the same points -/
theorem retG_eq_iff {j : ℕ} {Y Y' : unitAreaLocus S.P.A} :
    S.retG j Y = S.retG j Y' ↔ S.retT j Y = S.retT j Y' := by
  rw [← S.toMatrix_retG, ← S.toMatrix_retG]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  exact Subtype.ext (LinearEquiv.toLinearMap_injective (LinearMap.toMatrix'.injective h))

theorem measurable_retG (j : ℕ) : Measurable (S.retG j) := by
  let _ : MeasurableSpace S.I.G.Γ := ⊤
  have h1 : Measurable fun Y : unitAreaLocus S.P.A => γret S.I.G j Y :=
    (S.I.G.measurable_deckElt _).comp (continuous_const_smul _).measurable
  have h2 : Measurable fun γ : S.I.G.Γ => (show S.RetGrp from (S.I.G.ρ).rangeRestrict γ⁻¹) :=
    measurable_from_top
  exact h2.comp h1

/-- (D) **the data at the visits of the points of a stratum**, for one `N`: for the source `Y` and
the index `j`
* `msg j Y`: the message;
* `ret j Y`: the pre-draw retention probability, zero on excluded sources (tex 3997–3998);
* `q j Y`: the probability `q_j^suc` of a successful partner. -/
structure VisitData (Msg : Type*) [MeasurableSpace Msg] where
  msg : ℕ → unitAreaLocus S.P.A → Msg
  hmsg : ∀ j, Measurable (msg j)
  ret : ℕ → unitAreaLocus S.P.A → ℝ
  hret : ∀ j, Measurable (ret j)
  ret01 : ∀ j Y, ret j Y ∈ Icc (0 : ℝ) 1
  q : ℕ → unitAreaLocus S.P.A → ℝ
  hq : ∀ j, Measurable (q j)
  q01 : ∀ j Y, q j Y ∈ Icc (0 : ℝ) 1

variable {S} in
/-- (D) the visits with the actual return matrices.  In `Averaged.Visits` the matrix at `j'` is the
block matrix times the matrix at `j`, so the entry at `j` is `T_j⁻¹`, the transport from time zero
to time `-j`; the block from `j` to `j'` is `T_{j'}⁻¹ T_j`, the transport from `-j` to `-j'`
(`VisitData.toVisits_block`).  A matrix and its inverse determine each other, so the counts and the
masses are those of the paper. -/
noncomputable def VisitData.toVisits {Msg : Type*} [MeasurableSpace Msg] (V : S.VisitData Msg) :
    Visits (unitAreaLocus S.P.A) S.RetGrp Msg where
  T j Y := (S.retG j Y)⁻¹
  hT j := (measurable_from_top (f := fun t : S.RetGrp => t⁻¹)).comp (S.measurable_retG j)
  msg := V.msg
  hmsg := V.hmsg
  ret := V.ret
  hret := V.hret
  ret01 := V.ret01
  q := V.q
  hq := V.hq
  q01 := V.q01

variable {S} in
/-- the block matrix is that of the transport between the two visits: `γint S.I.G j j'` is the deck
element of the transport from time `-j'` to time `-j` -/
theorem VisitData.toVisits_block {Msg : Type*} [MeasurableSpace Msg] (V : S.VisitData Msg)
    (j j' : ℕ) (Y : unitAreaLocus S.P.A) :
    (V.toVisits.out j j' Y).1 = (S.I.G.ρ).rangeRestrict (γint S.I.G j j' Y) := by
  show (S.retG j' Y)⁻¹ * ((S.retG j Y)⁻¹)⁻¹ = _
  have e : ∀ i, (S.retG i Y)⁻¹ = (S.I.G.ρ).rangeRestrict (γret S.I.G i Y) := fun i => by
    show ((S.I.G.ρ).rangeRestrict (γret S.I.G i Y)⁻¹)⁻¹ = _
    rw [map_inv, inv_inv]
  rw [e, e, γret_cocycle S.I.G j j' Y, map_mul]
  exact mul_inv_cancel_right _ _

variable {S} {ν : Measure (unitAreaLocus S.P.A)} {Msg Pt : Type*} [MeasurableSpace Msg]
  [Countable Msg] [MeasurableSingletonClass Msg]

/-- (D) **the assertion of Lemma 9.7** for the visits `V` of a class `𝒱`: (9.3) with a constant
`C_h'` independent of `N` and of the visits, and the lower bound of the `liminf`; `p₀ = ν(E)`,
`a = (I₀ - γ) - (R₀ + 2γ)`, `b = max(0, B + γ - (I₀ - γ))` -/
def AveragedBound (ν : Measure (unitAreaLocus S.P.A)) (E : Set (unitAreaLocus S.P.A))
    (I₀ R₀ γ B : ℝ) (h : ℕ) (𝒱 : Set (S.VisitData Msg)) : Prop :=
  (∃ Ch : ℝ, 0 < Ch ∧ ∀ (N : ℕ), ∀ V ∈ 𝒱,
    (ν E).toReal * (((I₀ - γ) - (R₀ + 2 * γ)) * h - Real.log 2) * (N / h : ℕ) ≤
      2 * (((I₀ - γ) - (R₀ + 2 * γ)) + max 0 (B + γ - (I₀ - γ))) *
          (N * (mean (V.toVisits.l ν E) N + mean (V.toVisits.r ν E) N)) +
        (ν E).toReal * Real.log (Ch / (ν E).toReal)) ∧
  ∀ V : ℕ → S.VisitData Msg, (∀ N, V N ∈ 𝒱) →
    (ν E).toReal * (((I₀ - γ) - (R₀ + 2 * γ)) - Real.log 2 / h) /
        (2 * (((I₀ - γ) - (R₀ + 2 * γ)) + max 0 (B + γ - (I₀ - γ)))) ≤
      liminf (fun N => mean ((V N).toVisits.l ν E) N + mean ((V N).toVisits.r ν E) N) atTop

/-- **Lemma 9.7 (Averaged counting) for the points of a stratum** (tex 3951–3990).

`ν` satisfies the hypotheses of Theorem 1.10, `D.lab z` is the ergodic label of `z`, `E` is the
terminal event, `p₀ = ν(E)`.  The sources are the points `Y`; the matrices are the actual return
matrices `T_j(Y)` (`VisitData.toVisits`); the messages, the retention and the success probabilities
are those of `V`.  Assumptions, at almost every label, with the constants of the paper:

* (i) `Mass`: "At each label, the mass for any specified pair `(j, T)` on the retained hits is at
  most `C e^{-(I₀-γ)j}`", with one of finitely many patches in the description (`patch`);
* (ii) `Ordinary`, `Gap`: the bounds for the block matrix and the next message jointly;
* (iii) `Init`: the bound at the initialization, with `C_*` (`Cs`) independent of `N`.

They are hypotheses here as in the paper; (i) is a theorem at the stages of Section 9
(`lemma_9_7_incidence`).  The assertion is `AveragedBound`: (9.3) and the last sentence.

Differences: those of `Sat21.lemma_9_7`: "`ah > log 2`" is not asked, `B ≥ 0` is. -/
theorem lemma_9_7 (h : S.Initial ν) (D : S.StageData ν) {E : Set (unitAreaLocus S.P.A)}
    (hE : MeasurableSet E) (hp : ν E ≠ 0) (patch : Msg → Pt) {I₀ R₀ γ B C : ℝ} {κ' h' : ℕ}
    (hγ : 0 < γ) (hgap : 3 * γ < I₀ - R₀) (hB : 0 ≤ B) (hC : 0 < C) (hh : 0 < h')
    (hlarge : ∀ l : ℕ, h' ≤ l → C * (1 + l) ^ κ' ≤ Real.exp (γ * l)) (Cs : ℝ) :
    AveragedBound ν E I₀ R₀ γ B h' {V : S.VisitData Msg |
      Mass (ν.map D.lab) id E patch C (I₀ - γ) V.toVisits ∧
      Ordinary (ν.map D.lab) E D.lab C κ' (R₀ + γ) h' V.toVisits ∧
      Gap (ν.map D.lab) E D.lab C κ' B h' V.toVisits ∧
      Init (ν.map D.lab) E D.lab Cs κ' B V.toVisits} := by
  have := h.prob
  have hL := labelData_of_isLabelling ν h.uInv D.lab D.isLab
  have hP : (ν.map D.lab) univ ≤ 1 := by
    rw [Measure.map_apply hL.meas MeasurableSet.univ, preimage_univ, measure_univ]
  have hbind : ν = (ν.map D.lab).bind id := by
    rw [Measure.bind_map hL.meas.aemeasurable aemeasurable_id]
    exact hL.bind
  have hlab : ∀ᵐ ζ ∂(ν.map D.lab), ∀ᵐ ω ∂(id ζ), D.lab ω = ζ :=
    ae_map_atom (GeomAtlas.labelCode_unitAreaLocus (g := g) (κ := κ) (A := S.P.A)) hL.meas
      (D.isLab.2.mono fun z hz => hz.1) hL.bind hL.atom
  have hp' : 0 < (ν E).toReal := ENNReal.toReal_pos hp (measure_ne_top _ _)
  refine ⟨?_, fun V hV => ?_⟩
  · obtain ⟨Ch, h0, H⟩ := Sat21.lemma_9_7 (𝔊 := S.RetGrp) (Msg := Msg) hP aemeasurable_id
      (measure_univ (μ := ν)).le hbind hlab hE hp' patch hγ hgap hB hC hh hlarge Cs
    exact ⟨Ch, h0, fun N V hV => H N V.toVisits hV.1 hV.2.1 hV.2.2.1 hV.2.2.2⟩
  · exact lemma_9_7_liminf (𝔊 := S.RetGrp) (Msg := Msg) hP aemeasurable_id
      (measure_univ (μ := ν)).le hbind hlab hE hp' patch hγ hgap hB hC hh hlarge Cs
      (fun N => (V N).toVisits) (fun N => (hV N).1) (fun N => (hV N).2.1) (fun N => (hV N).2.2.1)
      fun N => (hV N).2.2.2

/-- **(i) from a bound of the masses of the matrices at almost every label**: if the mass of every
matrix on `Ret j` is at most `C₀ e^{-i₀ j}` at the labels with the property `Sec`, and the points of
`E` have such labels, then (i) holds for retained hits in `Ret j` -/
theorem mass_of_incidence (h : S.Initial ν) (D : S.StageData ν) {E : Set (unitAreaLocus S.P.A)}
    (hE : MeasurableSet E) {Sec : Measure (unitAreaLocus S.P.A) → Prop}
    (hES : ∀ᵐ z ∂ν, z ∈ E → Sec (D.lab z)) {Ret : ℕ → Set (unitAreaLocus S.P.A)}
    (hRm : ∀ j, MeasurableSet (Ret j)) {C₀ C i₀ : ℝ} (hC : C₀ ≤ C)
    (hinc : ∀ᵐ z ∂ν, Sec (D.lab z) → ∀ (j : ℕ) (T : Matrix (Fin S.I.G.V.dV) (Fin S.I.G.V.dV) ℝ),
      D.lab z {Y | Y ∈ Ret j ∧ S.retT j Y = T} ≤ ENNReal.ofReal (C₀ * Real.exp (-(i₀ * j)))) :
    ∀ᵐ ζ ∂(ν.map D.lab), ∀ (j : ℕ) (t : S.RetGrp),
      ζ (E ∩ {Y | Y ∈ Ret j ∧ (S.retG j Y)⁻¹ = t}) ≤ ENNReal.ofReal (C * Real.exp (-(i₀ * j))) := by
  have := h.prob
  have hL := labelData_of_isLabelling ν h.uInv D.lab D.isLab
  have hTm : ∀ (j : ℕ) (t : S.RetGrp), MeasurableSet (E ∩ {Y | Y ∈ Ret j ∧ (S.retG j Y)⁻¹ = t}) :=
    fun j t => hE.inter ((hRm j).inter
      (((measurable_from_top (f := fun t : S.RetGrp => t⁻¹)).comp (S.measurable_retG j))
        (measurableSet_singleton t)))
  refine ae_all_iff.2 fun j => ae_all_iff.2 fun t => ?_
  refine (ae_map_iff hL.meas.aemeasurable
    (measurableSet_le (Measure.measurable_coe (hTm j t)) measurable_const)).2 ?_
  filter_upwards [hinc, hL.atom, ae_ae_of_bind ν D.lab hL.meas hL.bind hES] with z h1 h2 h3
  by_cases hz : Sec (D.lab z)
  · by_cases ht : ∃ Y₀, (S.retG j Y₀)⁻¹ = t
    · obtain ⟨Y₀, rfl⟩ := ht
      refine (measure_mono fun Y hY => ?_).trans ((h1 hz j (S.retT j Y₀)).trans
        (ENNReal.ofReal_le_ofReal (by gcongr)))
      exact ⟨hY.2.1, S.retG_eq_iff.1 (inv_injective hY.2.2)⟩
    · have e : E ∩ {Y | Y ∈ Ret j ∧ (S.retG j Y)⁻¹ = t} = ∅ :=
        eq_empty_iff_forall_notMem.2 fun Y hY => ht ⟨Y, hY.2.2⟩
      rw [e, measure_empty]
      exact zero_le
  · have e : D.lab z (E ∩ {Y | Y ∈ Ret j ∧ (S.retG j Y)⁻¹ = t}) = 0 := by
      refine measure_mono_null inter_subset_left (measure_eq_zero_iff_ae_notMem.2 ?_)
      filter_upwards [h2, h3] with w h4 h5 hw
      exact hz (h4 ▸ h5 hw)
    rw [e]
    exact zero_le

/-- (D) the visits of the points of a stratum with retained hits in the sets `Ret j` and with the
bounds (ii), (iii) of Lemma 9.7 -/
def Counted (D : S.StageData ν) (E : Set (unitAreaLocus S.P.A))
    (Ret : ℕ → Set (unitAreaLocus S.P.A)) (Msg : Type*) [MeasurableSpace Msg] (C : ℝ) (κ' : ℕ)
    (R B Cs : ℝ) (h' : ℕ) : Set (S.VisitData Msg) :=
  {V | (∀ j Y, V.ret j Y ≠ 0 → Y ∈ Ret j) ∧
    Ordinary (ν.map D.lab) E D.lab C κ' R h' V.toVisits ∧
    Gap (ν.map D.lab) E D.lab C κ' B h' V.toVisits ∧ Init (ν.map D.lab) E D.lab Cs κ' B V.toVisits}

/-- `lemma_9_7` with (i) from the masses of the matrices -/
theorem averagedBound_of_incidence (h : S.Initial ν) (D : S.StageData ν)
    {E : Set (unitAreaLocus S.P.A)} (hE : MeasurableSet E) (hp : ν E ≠ 0)
    {Sec : Measure (unitAreaLocus S.P.A) → Prop} (hES : ∀ᵐ z ∂ν, z ∈ E → Sec (D.lab z))
    {Ret : ℕ → Set (unitAreaLocus S.P.A)} (hRm : ∀ j, MeasurableSet (Ret j))
    {I₀ R₀ γ B C₀ C : ℝ} {κ' h' : ℕ}
    (hinc : ∀ᵐ z ∂ν, Sec (D.lab z) → ∀ (j : ℕ) (T : Matrix (Fin S.I.G.V.dV) (Fin S.I.G.V.dV) ℝ),
      D.lab z {Y | Y ∈ Ret j ∧ S.retT j Y = T} ≤
        ENNReal.ofReal (C₀ * Real.exp (-((I₀ - γ) * j))))
    (hγ : 0 < γ) (hgap : 3 * γ < I₀ - R₀) (hB : 0 ≤ B) (hC : 0 < C) (hC₀ : C₀ ≤ C) (hh : 0 < h')
    (hlarge : ∀ l : ℕ, h' ≤ l → C * (1 + l) ^ κ' ≤ Real.exp (γ * l)) (Cs : ℝ) :
    AveragedBound ν E I₀ R₀ γ B h' (Counted D E Ret Msg C κ' (R₀ + γ) B Cs h') := by
  have hm := mass_of_incidence h D hE hES hRm hC₀ hinc
  have hsub : ∀ V ∈ Counted D E Ret Msg C κ' (R₀ + γ) B Cs h',
      Mass (ν.map D.lab) id E (fun _ : Msg => ()) C (I₀ - γ) V.toVisits ∧
      Ordinary (ν.map D.lab) E D.lab C κ' (R₀ + γ) h' V.toVisits ∧
      Gap (ν.map D.lab) E D.lab C κ' B h' V.toVisits ∧
      Init (ν.map D.lab) E D.lab Cs κ' B V.toVisits := fun V hV => by
    refine ⟨?_, hV.2⟩
    filter_upwards [hm] with ζ hζ j t p
    refine le_trans (measure_mono ?_) (hζ j t)
    rintro Y ⟨hYE, hYr, hYt, -⟩
    exact ⟨hYE, hV.1 j Y hYr, hYt⟩
  obtain ⟨⟨Ch, h0, h1⟩, h2⟩ := lemma_9_7 h D hE hp (fun _ : Msg => ()) hγ hgap hB hC hh hlarge Cs
  exact ⟨⟨Ch, h0, fun N V hV => h1 N V (hsub V hV)⟩, fun V hV => h2 V fun N => hsub _ (hV N)⟩

/-- **Lemma 9.7 at the stages of Section 9, with the rate of Lemma 9.2** (tex 3951–3990, 3624–3674):
the assumption (i) holds, with `I₀ = D_* + Λ`, at the retained visits of Lemma 9.2.

For every `γ > 0` and every loss `δ > 0` there are sets `Ret j` with `ν(Ret j)ᶜ ≤ δ` for every `j`
and a constant `C₀`, such that for every terminal event `E` of positive mass whose points have
labels with section volume at the stage, the assertion of Lemma 9.7 (`AveragedBound`) holds for all
visits with retained hits in the sets `Ret j` which satisfy (ii) and (iii) (`Counted`), with a
constant `C ≥ C₀`:

* positive stages `0 ≤ ℓ ≤ n` (`ℓ = n`: the stage of Section 11), at labels with
  `dim S(η) = s`: `I₀ = 2 + s + ℓ + Λ_ℓ`;
* negative stages `1 ≤ k ≤ n`: `I₀ = dim V - k + Λ_k`.

(ii) and (iii), the counts of the messages, are hypotheses, as in the paper; they are derived from
the forecasts only at a stage at which `J_x` is discrete, mixed or relative, and no such label
exists in the end (Propositions 9.8, 10.3, 11.1).  The labels are not assumed exceptional, so the
statement is not vacuous. -/
theorem lemma_9_7_incidence (h : S.Initial ν) (D : S.StageData ν) {γ : ℝ} (hγ : 0 < γ) {δ : ℝ≥0∞}
    (hδ : δ ≠ 0) :
    (∀ ℓ ≤ D.n, ∃ (Ret : ℕ → Set (unitAreaLocus S.P.A)) (C₀ : ℝ), (∀ j, MeasurableSet (Ret j)) ∧
      (∀ j, ν (Ret j)ᶜ ≤ δ) ∧ ∀ (s : ℕ) (E : Set (unitAreaLocus S.P.A)), MeasurableSet E →
        ν E ≠ 0 → (∀ᵐ z ∂ν, z ∈ E → D.SecPos ℓ (D.lab z) ∧ D.dimStab (D.lab z) = s) →
        ∀ (Msg : Type) [MeasurableSpace Msg] [Countable Msg] [MeasurableSingletonClass Msg]
          (R₀ B C Cs : ℝ) (κ' h' : ℕ), 3 * γ < ((2 + s + ℓ : ℕ) : ℝ) + S.Λ ℓ - R₀ → 0 ≤ B →
          0 < C → C₀ ≤ C → 0 < h' → (∀ l : ℕ, h' ≤ l → C * (1 + l) ^ κ' ≤ Real.exp (γ * l)) →
          AveragedBound ν E (((2 + s + ℓ : ℕ) : ℝ) + S.Λ ℓ) R₀ γ B h'
            (Counted D E Ret Msg C κ' (R₀ + γ) B Cs h')) ∧
    ∀ k, 1 ≤ k → k ≤ D.n → ∃ (Ret : ℕ → Set (unitAreaLocus S.P.A)) (C₀ : ℝ),
      (∀ j, MeasurableSet (Ret j)) ∧ (∀ j, ν (Ret j)ᶜ ≤ δ) ∧
      ∀ (E : Set (unitAreaLocus S.P.A)), MeasurableSet E → ν E ≠ 0 →
        (∀ᵐ z ∂ν, z ∈ E → D.SecNeg k (D.lab z)) →
        ∀ (Msg : Type) [MeasurableSpace Msg] [Countable Msg] [MeasurableSingletonClass Msg]
          (R₀ B C Cs : ℝ) (κ' h' : ℕ), 3 * γ < ((S.I.G.V.dV - k : ℕ) : ℝ) + S.Λ k - R₀ → 0 ≤ B →
          0 < C → C₀ ≤ C → 0 < h' → (∀ l : ℕ, h' ≤ l → C * (1 + l) ^ κ' ≤ Real.exp (γ * l)) →
          AveragedBound ν E (((S.I.G.V.dV - k : ℕ) : ℝ) + S.Λ k) R₀ γ B h'
            (Counted D E Ret Msg C κ' (R₀ + γ) B Cs h') := by
  obtain ⟨hpos, hneg⟩ := lemma_9_2 h D hγ hδ
  refine ⟨fun ℓ hℓ => ?_, fun k hk1 hk => ?_⟩
  · obtain ⟨Ret, C₀, h1, h2, h3⟩ := hpos ℓ hℓ
    refine ⟨Ret, C₀, h1, h2, fun s E hE hp hES Msg _ _ _ R₀ B C Cs κ' h' hgap hB hC hC₀ hh hl => ?_⟩
    refine averagedBound_of_incidence h D hE hp
      (Sec := fun η => D.SecPos ℓ η ∧ D.dimStab η = s) hES h1 ?_ hγ hgap hB hC hC₀ hh hl Cs
    filter_upwards [h3] with z hz hsec j T
    have h4 := hz hsec.1 j T
    rwa [hsec.2] at h4
  · obtain ⟨Ret, C₀, h1, h2, h3⟩ := hneg k hk1 hk
    exact ⟨Ret, C₀, h1, h2, fun E hE hp hES Msg _ _ _ R₀ B C Cs κ' h' hgap hB hC hC₀ hh hl =>
      averagedBound_of_incidence h D hE hp (Sec := D.SecNeg k) hES h1 h3 hγ hgap hB hC hC₀ hh hl
        Cs⟩

end Setting

end Sat21
end RationalBilliards
