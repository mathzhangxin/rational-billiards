/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.DiscreteAssembly

/-!
# Lemma 9.7: averaged counting

* `Averaged.Visits`: the return matrices, the messages, the pre-draw retention probabilities and
  the success probabilities of the partners at the visits, for one `N`;
* `Averaged.Mass`, `Averaged.Ordinary`, `Averaged.Gap`, `Averaged.Init`: the assumptions (i)–(iii)
  of the lemma;
* `lemma_9_7` (tex 3951–3987): the inequality (9.3); `lemma_9_7_liminf` (tex 3988–3990): the lower
  bound of the mean loss.

For the points of a stratum see `Setting.lemma_9_7` (`Statements/Sec09_Lemma97_Stratum`).

The tree of histories of the paper's proof (tex 4010–4035) is built in the proof; it is not an
assumption.

No `sorry`, no axiom.
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace RationalBilliards
namespace Sat21

open DiscreteAssembly

namespace Averaged

/-- (D) **the visits of the sources**, for one `N`: at the index `j`, for the source `ω`,
* `T j ω`: the exact return matrix, an element of a countable group;
* `msg j ω`: the message (a countable set of messages);
* `ret j ω`: the pre-draw retention probability, "set to zero on excluded sources" (tex 3997–3998);
* `q j ω`: the probability `q_j^suc` of a successful partner. -/
structure Visits (Ω 𝔊 Msg : Type*) [MeasurableSpace Ω] [MeasurableSpace 𝔊] [MeasurableSpace Msg]
    where
  T : ℕ → Ω → 𝔊
  hT : ∀ j, Measurable (T j)
  msg : ℕ → Ω → Msg
  hmsg : ∀ j, Measurable (msg j)
  ret : ℕ → Ω → ℝ
  hret : ∀ j, Measurable (ret j)
  ret01 : ∀ j ω, ret j ω ∈ Icc (0 : ℝ) 1
  q : ℕ → Ω → ℝ
  hq : ∀ j, Measurable (q j)
  q01 : ∀ j ω, q j ω ∈ Icc (0 : ℝ) 1

variable {Ω Ξ 𝔊 Msg Pt : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace 𝔊]
  [MeasurableSpace Msg]

namespace Visits

/-- (D) `s_j`: "the pre-draw retention probability times `q_j^suc`" (tex 3997) -/
def s (V : Visits Ω 𝔊 Msg) (j : ℕ) (ω : Ω) : ℝ := V.ret j ω * V.q j ω

/-- (D) the retained hits at the index `j` -/
def Ret (V : Visits Ω 𝔊 Msg) (j : ℕ) : Set Ω := {ω | V.ret j ω ≠ 0}

/-- (D) `l_j`: the mass of `E` "lost to source restrictions at `j`" (tex 3953) -/
noncomputable def l (V : Visits Ω 𝔊 Msg) (ρ : Measure Ω) (E : Set Ω) (j : ℕ) : ℝ :=
  ∫ ω in E, (1 - V.ret j ω) ∂ρ

/-- (D) `r_j`: "the joint mass of remaining sources in `E` and unsuccessful partners" (tex 3954) -/
noncomputable def r (V : Visits Ω 𝔊 Msg) (ρ : Measure Ω) (E : Set Ω) (j : ℕ) : ℝ :=
  ∫ ω in E, V.ret j ω * (1 - V.q j ω) ∂ρ

/-- (D) the bar: "arithmetic means over `1 ≤ j ≤ N`" (tex 3955) -/
noncomputable def mean (x : ℕ → ℝ) (N : ℕ) : ℝ := (∑ j ∈ Finset.Icc 1 N, x j) / N

variable [Group 𝔊]

/-- (D) the outcome of the block from `j` to `j'`: the block matrix and the next message jointly;
the return matrix at `j'` is the block matrix times the return matrix at `j` -/
def out (V : Visits Ω 𝔊 Msg) (j j' : ℕ) (ω : Ω) : 𝔊 × Msg := (V.T j' ω * (V.T j ω)⁻¹, V.msg j' ω)

/-- (D) the candidates, at one label `ζ`, for the current message `m` and the outcome `o` of the
block of length `n` from `j` -/
def Cand (V : Visits Ω 𝔊 Msg) (E : Set Ω) (lab : Ω → Ξ) (ζ : Ξ) (j n : ℕ) (m : Msg)
    (o : 𝔊 × Msg) : Set Ω :=
  {ω | ω ∈ E ∧ lab ω = ζ ∧ ω ∈ V.Ret j ∧ ω ∈ V.Ret (j + n) ∧ V.msg j ω = m ∧ V.out j (j + n) ω = o}

end Visits

open Visits

/-- **(i)** (tex 3959–3961): "At each label, the mass for any specified pair `(j, T)` on the
retained hits is at most `C e^{-(I₀-γ)j}`. Here and below one of finitely many patches is included
in the description": `patch m` is the patch named by the message `m`; `i₀ = I₀ - γ`. -/
def Mass (P : Measure Ξ) (ρc : Ξ → Measure Ω) (E : Set Ω) (patch : Msg → Pt) (C i₀ : ℝ)
    (V : Visits Ω 𝔊 Msg) : Prop :=
  ∀ᵐ ζ ∂P, ∀ (j : ℕ) (T : 𝔊) (p : Pt),
    ρc ζ (E ∩ {ω | ω ∈ V.Ret j ∧ V.T j ω = T ∧ patch (V.msg j ω) = p}) ≤
      ENNReal.ofReal (C * Real.exp (-(i₀ * j)))

variable [Group 𝔊]

/-- **(ii), an ordinary step** (tex 3962–3965): "the sum of the suprema in Lemma 9.3 is at most
`C (1+h)^q e^{(R₀+γ)h}`": the sum over the outcomes `o` of the supremum `d_o` of `q_j^suc` over the
candidates, at each label and for each current message; `κ` is the exponent `q` of the paper. -/
def Ordinary (P : Measure Ξ) (E : Set Ω) (lab : Ω → Ξ) (C : ℝ) (κ : ℕ) (R : ℝ) (h : ℕ)
    (V : Visits Ω 𝔊 Msg) : Prop :=
  ∀ᵐ ζ ∂P, ∀ (j : ℕ) (m : Msg),
    ∑' o, ⨆ ω ∈ V.Cand E lab ζ j h m o, ENNReal.ofReal (V.q j ω) ≤
      ENNReal.ofReal (C * (1 + h) ^ κ * Real.exp (R * h))

/-- **(ii), a gap** (tex 3965–3966): "Across a gap of length `l > h`, the unweighted number of
outcomes is at most `C (1+l)^q e^{Bl}`." -/
def Gap (P : Measure Ξ) (E : Set Ω) (lab : Ω → Ξ) (C : ℝ) (κ : ℕ) (B : ℝ) (h : ℕ)
    (V : Visits Ω 𝔊 Msg) : Prop :=
  ∀ᵐ ζ ∂P, ∀ (j n : ℕ) (m : Msg), h < n →
    (({o | (V.Cand E lab ζ j n m o).Nonempty}).encard : ℝ≥0∞) ≤
      ENNReal.ofReal (C * (1 + n) ^ κ * Real.exp (B * n))

omit [Group 𝔊] in
/-- **(iii)** (tex 3967–3968): "For initialization at index `l` the corresponding bound is
`C_* (1+l)^q e^{Bl}`": the number of pairs of the first return matrix and the message there. -/
def Init (P : Measure Ξ) (E : Set Ω) (lab : Ω → Ξ) (Cs : ℝ) (κ : ℕ) (B : ℝ)
    (V : Visits Ω 𝔊 Msg) : Prop :=
  ∀ᵐ ζ ∂P, ∀ n : ℕ,
    (((fun ω => (V.T n ω, V.msg n ω)) '' {ω | ω ∈ E ∧ lab ω = ζ ∧ ω ∈ V.Ret n}).encard : ℝ≥0∞) ≤
      ENNReal.ofReal (Cs * (1 + n) ^ κ * Real.exp (B * n))

/-! ### The tree of histories -/

section Tree

variable (V : Visits Ω 𝔊 Msg) (E : Set Ω) (lab : Ω → Ξ)

omit [Group 𝔊] in
lemma s_mem (j : ℕ) (ω : Ω) : V.s j ω ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (V.ret01 j ω).1 (V.q01 j ω).1,
    (mul_le_of_le_one_left (V.q01 j ω).1 (V.ret01 j ω).2).trans (V.q01 j ω).2⟩

omit [Group 𝔊] in
lemma s_le_q (j : ℕ) (ω : Ω) : V.s j ω ≤ V.q j ω :=
  mul_le_of_le_one_left (V.q01 j ω).1 (V.ret01 j ω).2

omit [Group 𝔊] in
lemma measurable_s (j : ℕ) : Measurable (V.s j) := (V.hret j).mul (V.hq j)

/-- the weight of an outcome of a step which is not the initialization -/
noncomputable def stepW (h : ℕ) (ζ : Ξ) (j n : ℕ) (m : Msg) (o : 𝔊 × Msg) : ℝ≥0∞ :=
  if n = h then ⨆ ω ∈ V.Cand E lab ζ j h m o, ENNReal.ofReal (V.q j ω)
  else {o | (V.Cand E lab ζ j n m o).Nonempty}.indicator 1 o

/-- the edge weights at the label `ζ`; an entry of a history is the return matrix and the message
at a one -/
noncomputable def edgeW (r h : ℕ) {L : ℕ} (σ : Fin L → Bool) (ζ : Ξ) (t : Fin (ones σ).card)
    (pre : Fin t → 𝔊 × Msg) (p : 𝔊 × Msg) : ℝ≥0∞ :=
  if ht : (t : ℕ) = 0 then
    ((fun ω => (V.T (oneSite σ r h t) ω, V.msg (oneSite σ r h t) ω)) ''
      {ω | ω ∈ E ∧ lab ω = ζ ∧ ω ∈ V.Ret (oneSite σ r h t)}).indicator 1 p
  else
    stepW V E lab h ζ (oneSite σ r h (prv t)) (stepLen r h σ t)
      (pre ⟨t - 1, Nat.sub_lt (Nat.pos_of_ne_zero ht) one_pos⟩).2
      (p.1 * (pre ⟨t - 1, Nat.sub_lt (Nat.pos_of_ne_zero ht) one_pos⟩).1⁻¹, p.2)

omit [Group 𝔊] in
/-- the history of a source: the return matrices and the messages at the ones -/
def hist (V : Visits Ω 𝔊 Msg) (r h : ℕ) {L : ℕ} (σ : Fin L → Bool) (ω : Ω)
    (t : Fin (ones σ).card) : 𝔊 × Msg := (V.T (oneSite σ r h t) ω, V.msg (oneSite σ r h t) ω)

omit [Group 𝔊] in
lemma measurable_hist (r h : ℕ) {L : ℕ} (σ : Fin L → Bool) :
    Measurable fun ω => hist V r h σ ω :=
  measurable_pi_iff.2 fun _ => (V.hT _).prodMk (V.hmsg _)

/-- the set where all ones of the pattern are retained hits -/
def allRet (V : Visits Ω 𝔊 Msg) (r h : ℕ) {L : ℕ} (σ : Fin L → Bool) : Set Ω :=
  ⋂ t : Fin (ones σ).card, V.Ret (oneSite σ r h t)

omit [Group 𝔊] in
lemma measurableSet_allRet (r h : ℕ) {L : ℕ} (σ : Fin L → Bool) :
    MeasurableSet (allRet V r h σ) :=
  MeasurableSet.iInter fun _ => (V.hret _) (measurableSet_singleton (0 : ℝ)).compl

omit [MeasurableSpace Ξ] in
/-- "Outgoing weights sum to at most the ordinary bound, or the gap bound with unit weights.
Initialization has the stated separate cost." (tex 4022–4024) -/
lemma tsum_edgeW_le {r h : ℕ} (hh : 0 < h) {L : ℕ} (σ : Fin L → Bool) (ζ : Ξ)
    {Minit Mgap : ℕ → ℝ≥0∞} {Mord : ℝ≥0∞}
    (h1 : ∀ j m, ∑' o, ⨆ ω ∈ V.Cand E lab ζ j h m o, ENNReal.ofReal (V.q j ω) ≤ Mord)
    (h2 : ∀ j n m, h < n → (({o | (V.Cand E lab ζ j n m o).Nonempty}).encard : ℝ≥0∞) ≤ Mgap n)
    (h3 : ∀ n, (((fun ω => (V.T n ω, V.msg n ω)) ''
      {ω | ω ∈ E ∧ lab ω = ζ ∧ ω ∈ V.Ret n}).encard : ℝ≥0∞) ≤ Minit n)
    (t : Fin (ones σ).card) (pre : Fin t → 𝔊 × Msg) :
    ∑' p, edgeW V E lab r h σ ζ t pre p ≤ stepBound r h σ Minit Mgap Mord t := by
  by_cases ht : (t : ℕ) = 0
  · simp only [edgeW, stepBound, ht, ↓reduceDIte, ↓reduceIte, stepLen_zero σ ht]
    rw [DiscreteExperiment.tsum_indicator_one]
    exact h3 _
  · obtain ⟨c, hc⟩ : ∃ c, c = pre ⟨t - 1, Nat.sub_lt (Nat.pos_of_ne_zero ht) one_pos⟩ := ⟨_, rfl⟩
    simp only [edgeW, stepBound, ht, ↓reduceDIte, ↓reduceIte]
    rw [← hc]
    have e := ((Equiv.mulRight c.1⁻¹).prodCongr (Equiv.refl Msg)).tsum_eq
      (fun o => stepW V E lab h ζ (oneSite σ r h (prv t)) (stepLen r h σ t) c.2 o)
    refine (le_of_eq e).trans ?_
    by_cases hs : stepLen r h σ t = h
    · simp only [stepW, hs, ↓reduceIte]
      exact h1 _ _
    · simp only [stepW, hs, ↓reduceIte]
      rw [DiscreteExperiment.tsum_indicator_one]
      exact h2 _ _ _ (lt_stepLen σ hh ht hs)

omit [MeasurableSpace Ξ] in
/-- "The product of edge weights therefore bounds the integrand along the history" (tex 4015–4018):
"For every ordinary edge in such a history, bound the factor at its starting site by the
corresponding `d_o`. All other factors are at most one. Each site is used at most once." -/
lemma integrand_le (r h : ℕ) {L : ℕ} (σ : Fin L → Bool) (ζ : Ξ) {ω : Ω} (hω : lab ω = ζ)
    (hE : ω ∈ E) :
    ENNReal.ofReal (∏ i, (if σ i then V.s (r + i * h) ω else 1 - V.s (r + i * h) ω)) ≤
      (allRet V r h σ).indicator (fun ω => ∏ t, edgeW V E lab r h σ ζ t
        (fun u => hist V r h σ ω ⟨u, u.2.trans t.2⟩) (hist V r h σ ω t)) ω := by
  by_cases hG : ω ∈ allRet V r h σ
  · rw [Set.indicator_of_mem hG]
    have hG' : ∀ u, ω ∈ V.Ret (oneSite σ r h u) := Set.mem_iInter.1 hG
    set W : Fin (ones σ).card → ℝ≥0∞ := fun t => edgeW V E lab r h σ ζ t
        (fun u => hist V r h σ ω ⟨u, u.2.trans t.2⟩) (hist V r h σ ω t) with hW
    have hsucc : ∀ t : Fin (ones σ).card, (t : ℕ) ≠ 0 →
        W t = stepW V E lab h ζ (oneSite σ r h (prv t)) (stepLen r h σ t)
          (V.msg (oneSite σ r h (prv t)) ω)
          (V.out (oneSite σ r h (prv t)) (oneSite σ r h (prv t) + stepLen r h σ t) ω) := by
      intro t ht
      rw [← oneSite_eq_add σ (r := r) (h := h) ht]
      simp only [hW, edgeW, ht, ↓reduceDIte]
      rfl
    have hcand : ∀ t : Fin (ones σ).card, (t : ℕ) ≠ 0 →
        ω ∈ V.Cand E lab ζ (oneSite σ r h (prv t)) (stepLen r h σ t)
          (V.msg (oneSite σ r h (prv t)) ω)
          (V.out (oneSite σ r h (prv t)) (oneSite σ r h (prv t) + stepLen r h σ t) ω) := by
      intro t ht
      refine ⟨hE, hω, hG' _, ?_, rfl, rfl⟩
      rw [← oneSite_eq_add σ (r := r) (h := h) ht]
      exact hG' t
    set S := Finset.univ.filter fun t : Fin (ones σ).card => (t : ℕ) ≠ 0 ∧ stepLen r h σ t = h
      with hS
    have h1 := integrand_le_prod_starts σ (fun i : Fin L => V.s (r + i * h) ω)
      (fun i => s_mem V _ ω) S fun t ht => (Finset.mem_filter.1 ht).2.1
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_prod_of_nonneg fun t _ => (s_mem V _ ω).1]
    have hord : ∀ t ∈ S, ENNReal.ofReal (V.s (r + (onePos σ (prv t) : ℕ) * h) ω) ≤ W t := by
      intro t htS
      obtain ⟨ht0, hts⟩ := (Finset.mem_filter.1 htS).2
      have hc := hcand t ht0
      rw [hsucc t ht0]
      rw [hts] at hc ⊢
      simp only [stepW, ↓reduceIte]
      exact (ENNReal.ofReal_le_ofReal (s_le_q V _ ω)).trans
        (le_iSup₂ (f := fun ω' (_ : ω' ∈ V.Cand E lab ζ (oneSite σ r h (prv t)) h _ _) =>
          ENNReal.ofReal (V.q (oneSite σ r h (prv t)) ω')) ω hc)
    have hone : ∀ t ∉ S, 1 ≤ W t := by
      intro t htS
      by_cases ht0 : (t : ℕ) = 0
      · simp only [hW, edgeW, ht0, ↓reduceDIte]
        rw [Set.indicator_of_mem]
        · exact le_rfl
        · exact ⟨ω, ⟨hE, hω, hG' t⟩, rfl⟩
      · have hts : stepLen r h σ t ≠ h := fun e =>
          htS (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht0, e⟩)
        rw [hsucc t ht0]
        simp only [stepW, hts, ↓reduceIte]
        rw [Set.indicator_of_mem]
        · exact le_rfl
        · exact ⟨ω, hcand t ht0⟩
    exact (Finset.prod_le_prod hord).trans
      (Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ S) fun t _ ht => hone t ht)
  · obtain ⟨t, ht⟩ : ∃ t, ω ∉ V.Ret (oneSite σ r h t) := by
      by_contra hcon
      push Not at hcon
      exact hG (Set.mem_iInter.2 hcon)
    have ht' : V.ret (oneSite σ r h t) ω = 0 := not_not.1 ht
    have hs0 : V.s (r + (onePos σ t : ℕ) * h) ω = 0 := by
      show V.ret (oneSite σ r h t) ω * _ = 0
      rw [ht', zero_mul]
    rw [Finset.prod_eq_zero (Finset.mem_univ (onePos σ t))
      (by rw [apply_onePos σ t]; simpa using hs0), ENNReal.ofReal_zero]
    exact zero_le

omit [Group 𝔊] in
/-- "Matrix composition fixes the last return matrix, so incidence bounds the conditional mass of
that history by `C e^{-i₀ j}` in the original measure" (tex 4018–4020) -/
lemma mass_hist_le {μ : Measure Ω} {patch : Msg → Pt} {C i₀ : ℝ}
    (hm : ∀ (j : ℕ) (T : 𝔊) (p : Pt),
      μ (E ∩ {ω | ω ∈ V.Ret j ∧ V.T j ω = T ∧ patch (V.msg j ω) = p}) ≤
        ENNReal.ofReal (C * Real.exp (-(i₀ * j))))
    (r h : ℕ) {L : ℕ} (σ : Fin L → Bool) (hne : (ones σ).Nonempty)
    (η : Fin (ones σ).card → 𝔊 × Msg) :
    μ (E ∩ allRet V r h σ ∩ (fun ω => hist V r h σ ω) ⁻¹' {η}) ≤
      ENNReal.ofReal (C * Real.exp (-(i₀ * lastSite r h σ))) := by
  set tl : Fin (ones σ).card := ⟨(ones σ).card - 1, Nat.sub_lt (Finset.card_pos.2 hne) one_pos⟩
  refine (measure_mono ?_).trans (hm (lastSite r h σ) (η tl).1 (patch (η tl).2))
  rintro ω ⟨⟨hE, hG⟩, hη⟩
  have hη' : hist V r h σ ω = η := hη
  rw [← oneSite_last σ hne]
  refine ⟨hE, Set.mem_iInter.1 hG tl, ?_, ?_⟩
  · rw [← hη']; rfl
  · rw [← hη']; rfl

end Tree

end Averaged

open Averaged Averaged.Visits

variable {Ω Ξ 𝔊 Msg Pt : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace 𝔊]
  [MeasurableSpace Msg] [Group 𝔊]

/-- **Lemma 9.7 (Averaged counting)** (tex 3951–3987), the inequality **(9.3)**.

"Fix a terminal event `E` of positive mass `p₀` in one terminal chart. Let `l_j` denote its mass
lost to source restrictions at `j`, and let `r_j` denote the joint mass of remaining sources in `E`
and unsuccessful partners […]. Assume the following [`Mass`, `Ordinary`, `Gap`, `Init`], uniformly
in the ergodic label, for a lower incidence rate `I₀` and an ordinary description rate `R₀` with
`I₀ > R₀ ≥ 0`. […] Take `0 < 3γ < I₀ - R₀` and write `i₀ = I₀ - γ`, `a = i₀ - (R₀ + 2γ) > 0`,
`b = max(0, B + γ - i₀)`. Take `h` so large that `C (1+l)^q ≤ e^{γl}` for `l ≥ h` […]. For
`L = ⌊N/h⌋ ≥ 1` […], with `C_h'` independent of `L, N` but allowed to depend on the fine choices,
`p₀ (ah - log 2) L ≤ 2 (a+b) N (l̄ + r̄) + p₀ log (C_h' / p₀)`."

The ergodic labels: `P` is their law and `ρc ζ` the source measure at the label `ζ`; `ρ` is the
mixture; `lab ω` is the label of `ω`.  The constants: `C, B, q (= κ), h` and `C_*` come first, then
`C_h'`, then the visits `V`, which may depend on `N`.

Differences.  "`ah > log 2`" is not used for the inequality, so it is not asked here (it makes the
left side positive), and neither is `R₀ ≥ 0`; `B ≥ 0` is asked ("One can increase `B, q`").  The
return matrices are the elements of any countable group.  `L ≥ 1` is not asked. -/
theorem lemma_9_7 [Countable 𝔊] [MeasurableSingletonClass 𝔊] [Countable Msg]
    [MeasurableSingletonClass Msg] {P : Measure Ξ} (hP : P univ ≤ 1) {ρc : Ξ → Measure Ω}
    (hρc : AEMeasurable ρc P) {ρ : Measure Ω} (hρ1 : ρ univ ≤ 1) (hρ : ρ = P.bind ρc)
    {lab : Ω → Ξ} (hlab : ∀ᵐ ζ ∂P, ∀ᵐ ω ∂(ρc ζ), lab ω = ζ) {E : Set Ω} (hE : MeasurableSet E)
    (hp : 0 < (ρ E).toReal) (patch : Msg → Pt) {I₀ R₀ γ B C : ℝ} {κ h : ℕ}
    (hγ : 0 < γ) (hgap : 3 * γ < I₀ - R₀) (hB : 0 ≤ B) (hC : 0 < C) (hh : 0 < h)
    (hlarge : ∀ l : ℕ, h ≤ l → C * (1 + l) ^ κ ≤ Real.exp (γ * l)) (Cs : ℝ) :
    ∃ Ch : ℝ, 0 < Ch ∧ ∀ (N : ℕ) (V : Visits Ω 𝔊 Msg),
      Mass P ρc E patch C (I₀ - γ) V → Ordinary P E lab C κ (R₀ + γ) h V →
      Gap P E lab C κ B h V → Init P E lab Cs κ B V →
      (ρ E).toReal * (((I₀ - γ) - (R₀ + 2 * γ)) * h - Real.log 2) * (N / h : ℕ) ≤
        2 * (((I₀ - γ) - (R₀ + 2 * γ)) + max 0 (B + γ - (I₀ - γ))) *
            (N * (mean (V.l ρ E) N + mean (V.r ρ E) N)) +
          (ρ E).toReal * Real.log (Ch / (ρ E).toReal) := by
  classical
  have : IsFiniteMeasure ρ := ⟨hρ1.trans_lt ENNReal.one_lt_top⟩
  -- the polynomial factor of the initialization
  obtain ⟨C₁, hC₁, hinit⟩ : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ l : ℕ,
      Cs * (1 + l) ^ κ * Real.exp (B * l) ≤ C₁ * Real.exp ((B + γ) * l) := by
    set K : ℝ := max C⁻¹ ((1 + h) ^ κ) with hK
    have hK0 : 0 < K := lt_max_of_lt_left (by positivity)
    have hpoly : ∀ l : ℕ, (1 + (l : ℝ)) ^ κ ≤ K * Real.exp (γ * l) := by
      intro l
      rcases le_total h l with hl | hl
      · calc (1 + (l : ℝ)) ^ κ = C⁻¹ * (C * (1 + l) ^ κ) := by field_simp
          _ ≤ K * Real.exp (γ * l) :=
            mul_le_mul (le_max_left _ _) (hlarge l hl) (by positivity) hK0.le
      · have hl' : (l : ℝ) ≤ h := by exact_mod_cast hl
        calc (1 + (l : ℝ)) ^ κ ≤ (1 + h) ^ κ := by gcongr
          _ ≤ K * 1 := by rw [mul_one]; exact le_max_right _ _
          _ ≤ K * Real.exp (γ * l) := by
            gcongr; exact Real.one_le_exp (by positivity)
    refine ⟨max 1 (|Cs| * K), le_max_left _ _, fun l => ?_⟩
    calc Cs * (1 + l) ^ κ * Real.exp (B * l)
        ≤ |Cs| * (K * Real.exp (γ * l)) * Real.exp (B * l) := by
          gcongr
          · exact le_abs_self _
          · exact hpoly l
      _ = |Cs| * K * Real.exp ((B + γ) * l) := by
          rw [add_mul, add_comm, Real.exp_add]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  set C₀ : ℝ := max C 1 with hC₀
  have hC₀0 : 0 < C₀ := lt_max_of_lt_left hC
  set b : ℝ := max 0 (B + γ - (I₀ - γ)) with hb
  refine ⟨C₀ * C₁ * Real.exp ((((I₀ - γ) - (R₀ + 2 * γ)) + b) * h), by positivity, ?_⟩
  intro N V h1 h2 h3 h4
  -- the exceptional labels are removed
  obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null
    (ae_iff.1 (hlab.and (h1.and (h2.and (h3.and h4)))))
  have hgood : ∀ ζ ∉ Z, _ := fun ζ hζ => by
    by_contra hcon
    exact hζ (hZ hcon)
  have hZae : ∀ᵐ ζ ∂P, ζ ∉ Z := measure_eq_zero_iff_ae_notMem.1 hZ0
  set ρ' : Ξ → Measure Ω := fun ζ => if ζ ∈ Z then 0 else ρc ζ with hρ'
  have hae : ρ' =ᵐ[P] ρc := by
    filter_upwards [hZae] with ζ hζ
    simp only [hρ', hζ, ↓reduceIte]
  have hρe : ρ = P.bind ρ' := by rw [hρ]; exact (Measure.bind_congr_right hae).symm
  -- the mean loss
  have hloss : ∑ j ∈ Finset.Icc 1 N, ∫ ω in E, (1 - V.s j ω) ∂ρ =
      N * (mean (V.l ρ E) N + mean (V.r ρ E) N) := by
    have e : ∀ j, ∫ ω in E, (1 - V.s j ω) ∂ρ = V.l ρ E j + V.r ρ E j := by
      intro j
      rw [Visits.l, Visits.r, ← integral_add]
      · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [Visits.s]; ring
      · exact Integrable.of_mem_Icc 0 1 (measurable_const.sub (V.hret j)).aemeasurable
          (Eventually.of_forall fun ω =>
            ⟨by linarith [(V.ret01 j ω).2], by linarith [(V.ret01 j ω).1]⟩)
      · refine Integrable.of_mem_Icc 0 1
          ((V.hret j).mul (measurable_const.sub (V.hq j))).aemeasurable
          (Eventually.of_forall fun ω => ⟨mul_nonneg (V.ret01 j ω).1
            (by linarith [(V.q01 j ω).2]), ?_⟩)
        exact (mul_le_of_le_one_left (by linarith [(V.q01 j ω).2]) (V.ret01 j ω).2).trans
          (by linarith [(V.q01 j ω).1])
    simp only [e]
    rw [Finset.sum_add_distrib, mean, mean]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp
  rw [← hloss]
  refine averaged_counting_of_labels P hP ρ' (hρc.congr hae.symm) ρ hρe hE hp N h hh V.s
    (measurable_s V) (s_mem V) (O := 𝔊 × Msg) (i₀ := I₀ - γ) (rate := R₀ + 2 * γ) (β := B + γ)
    hC₀0 hC₁ (by positivity) (by linarith) ?_
    (fun l => ENNReal.ofReal (Cs * (1 + l) ^ κ * Real.exp (B * l)))
    (fun l => if h < l then ENNReal.ofReal (C * (1 + l) ^ κ * Real.exp (B * l)) else 0)
    (ENNReal.ofReal (C * (1 + h) ^ κ * Real.exp ((R₀ + γ) * h))) ?_ ?_
    (fun l => ENNReal.ofReal_le_ofReal (hinit l)) ?_
  · have e : (ρ E).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (subset_univ E)).trans hρ1)
      simpa using this
    calc (ρ E).toReal ≤ 1 * 1 := by simpa using e
      _ ≤ C₀ * C₁ := mul_le_mul (le_max_right _ _) hC₁ zero_le_one hC₀0.le
  · refine ENNReal.ofReal_le_ofReal ?_
    calc C * (1 + h) ^ κ * Real.exp ((R₀ + γ) * h)
        ≤ Real.exp (γ * h) * Real.exp ((R₀ + γ) * h) := by gcongr; exact hlarge h le_rfl
      _ = _ := by rw [← Real.exp_add]; ring_nf
  · intro l
    split_ifs with hl
    · refine ENNReal.ofReal_le_ofReal ?_
      calc C * (1 + l) ^ κ * Real.exp (B * l) ≤ Real.exp (γ * l) * Real.exp (B * l) := by
            gcongr; exact hlarge l hl.le
        _ = _ := by rw [← Real.exp_add]; ring_nf
    · exact zero_le
  · intro r _ σ hne
    refine ⟨allRet V r h σ, fun ω => hist V r h σ ω,
      fun ζ t pre p => if ζ ∈ Z then 0 else edgeW V E lab r h σ ζ t pre p,
      measurableSet_allRet V r h σ, measurable_hist V r h σ, ?_, ?_, ?_⟩
    · intro ζ t pre
      by_cases hζ : ζ ∈ Z
      · simp only [hζ, ↓reduceIte, tsum_zero, zero_le]
      · simp only [hζ, ↓reduceIte]
        obtain ⟨-, -, g2, g3, g4⟩ := hgood ζ hζ
        exact tsum_edgeW_le V E lab hh σ ζ g2
          (fun j n m hn => by simp only [hn, ↓reduceIte]; exact g3 j n m hn) g4 t pre
    · intro ζ
      by_cases hζ : ζ ∈ Z
      · simp only [hρ', hζ, ↓reduceIte]
        exact ae_iff.2 rfl
      · simp only [hρ', hζ, ↓reduceIte]
        filter_upwards [(hgood ζ hζ).1] with ω hω hωE
        exact integrand_le V E lab r h σ ζ hω hωE
    · filter_upwards [hZae] with ζ hζ η
      simp only [hρ', hζ, ↓reduceIte]
      refine (mass_hist_le V E (hgood ζ hζ).2.1 r h σ hne η).trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      exact le_max_left _ _

/-- **Lemma 9.7, the last sentence** (tex 3988–3990): "In particular `liminf_{N→∞} (l̄ + r̄)` is at
least `p₀ (a - log(2)/h) / (2 (a+b))`."  `V N` are the visits for the parameter `N`; the bounds
(i)–(iii) hold for every `N` with the same constants (`C_*` is "independent of `N`"). -/
theorem lemma_9_7_liminf [Countable 𝔊] [MeasurableSingletonClass 𝔊] [Countable Msg]
    [MeasurableSingletonClass Msg] {P : Measure Ξ} (hP : P univ ≤ 1) {ρc : Ξ → Measure Ω}
    (hρc : AEMeasurable ρc P) {ρ : Measure Ω} (hρ1 : ρ univ ≤ 1) (hρ : ρ = P.bind ρc)
    {lab : Ω → Ξ} (hlab : ∀ᵐ ζ ∂P, ∀ᵐ ω ∂(ρc ζ), lab ω = ζ) {E : Set Ω} (hE : MeasurableSet E)
    (hp : 0 < (ρ E).toReal) (patch : Msg → Pt) {I₀ R₀ γ B C : ℝ} {κ h : ℕ}
    (hγ : 0 < γ) (hgap : 3 * γ < I₀ - R₀) (hB : 0 ≤ B) (hC : 0 < C) (hh : 0 < h)
    (hlarge : ∀ l : ℕ, h ≤ l → C * (1 + l) ^ κ ≤ Real.exp (γ * l)) (Cs : ℝ)
    (V : ℕ → Visits Ω 𝔊 Msg) (h1 : ∀ N, Mass P ρc E patch C (I₀ - γ) (V N))
    (h2 : ∀ N, Ordinary P E lab C κ (R₀ + γ) h (V N)) (h3 : ∀ N, Gap P E lab C κ B h (V N))
    (h4 : ∀ N, Init P E lab Cs κ B (V N)) :
    (ρ E).toReal * (((I₀ - γ) - (R₀ + 2 * γ)) - Real.log 2 / h) /
        (2 * (((I₀ - γ) - (R₀ + 2 * γ)) + max 0 (B + γ - (I₀ - γ)))) ≤
      liminf (fun N => mean ((V N).l ρ E) N + mean ((V N).r ρ E) N) atTop := by
  have : IsFiniteMeasure ρ := ⟨hρ1.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨Ch, -, H⟩ :=
    lemma_9_7 (𝔊 := 𝔊) (Msg := Msg) hP hρc hρ1 hρ hlab hE hp patch hγ hgap hB hC hh hlarge Cs
  set x : ℕ → ℝ := fun N => mean ((V N).l ρ E) N + mean ((V N).r ρ E) N with hx
  have hl : ∀ N j, 0 ≤ (V N).l ρ E j := fun N j =>
    integral_nonneg fun ω => sub_nonneg.2 ((V N).ret01 j ω).2
  have hr : ∀ N j, 0 ≤ (V N).r ρ E j := fun N j =>
    integral_nonneg fun ω => mul_nonneg ((V N).ret01 j ω).1 (sub_nonneg.2 ((V N).q01 j ω).2)
  have hx0 : ∀ N, 0 ≤ x N := fun N => add_nonneg
    (div_nonneg (Finset.sum_nonneg fun j _ => hl N j) (Nat.cast_nonneg _))
    (div_nonneg (Finset.sum_nonneg fun j _ => hr N j) (Nat.cast_nonneg _))
  -- the mean loss is bounded
  have hbd : ∀ N, x N ≤ 2 * (ρ E).toReal := by
    have hc : ∀ (f : Ω → ℝ), (∀ ω, f ω ≤ 1) → (∀ ω, 0 ≤ f ω) → ∫ ω in E, f ω ∂ρ ≤ (ρ E).toReal := by
      intro f hf hf0
      by_cases hi : IntegrableOn f E ρ
      · refine (integral_mono hi (integrable_const (1 : ℝ)) hf).trans_eq ?_
        rw [integral_const, smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ]
      · rw [integral_undef hi]; exact hp.le
    have hm : ∀ (y : ℕ → ℝ) (N : ℕ), (∀ j, y j ≤ (ρ E).toReal) → mean y N ≤ (ρ E).toReal := by
      intro y N hy
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp [mean]
      · rw [mean, div_le_iff₀ (by exact_mod_cast hN)]
        refine (Finset.sum_le_sum fun j _ => hy j).trans_eq ?_
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, mul_comm]
    intro N
    have k1 := hm ((V N).l ρ E) N fun j => hc _
      (fun ω => by linarith [((V N).ret01 j ω).1]) fun ω => sub_nonneg.2 ((V N).ret01 j ω).2
    have k2 := hm ((V N).r ρ E) N fun j => hc _
      (fun ω => (mul_le_of_le_one_left (sub_nonneg.2 ((V N).q01 j ω).2) ((V N).ret01 j ω).2).trans
        (by linarith [((V N).q01 j ω).1]))
      fun ω => mul_nonneg ((V N).ret01 j ω).1 (sub_nonneg.2 ((V N).q01 j ω).2)
    simp only [hx]; linarith
  have hab : 0 < ((I₀ - γ) - (R₀ + 2 * γ)) + max 0 (B + γ - (I₀ - γ)) := by
    have := le_max_left 0 (B + γ - (I₀ - γ)); linarith
  have key := liminf_mean_loss_ge hh hp hab x hx0 fun N _ => H N (V N) (h1 N) (h2 N) (h3 N) (h4 N)
  refine le_of_forall_pos_le_add fun ε hε => sub_le_iff_le_add.1 ?_
  exact le_liminf_of_le (IsBoundedUnder.isCoboundedUnder_ge
    (isBoundedUnder_of ⟨2 * (ρ E).toReal, hbd⟩)) (key ε hε)

end Sat21
end RationalBilliards

