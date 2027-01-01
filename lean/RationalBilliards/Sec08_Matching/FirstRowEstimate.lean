/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.InfoBudget
import RationalBilliards.Basic.OccupiedCells
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# The first row estimate (Lemma 8.2, abstract form)

For a probability space `(Ω, ρ)` with a filtration of histories `F j`, cells `C j` with values
in a finite type `𝒞`, one finite record `B` and hit events `H j`, this file compares the law of
`(C j, V j)` on `H j` with `Unif ⊗ law of V j`, where the data `V j = v j (B ·) ·` is a function
of the record and of the history.

* `TVLe.lintegral_le`: total variation controls integrals of `[0, 1]`-valued functions (layer
  cake formula); `TVLe.bind`, `TVLe.compProd`: it does not increase under Markov kernels.
* `HistoryTV F ρ H C ε`: the hypothesis that the law of `(C, history)` on `H` is within `ε` of
  `Unif ⊗ law of the history`, phrased with `F`-measurable test functions.
* `sum_setLIntegral_cell_record`, `tvLe_cell_data`: one index of Lemma 8.2.  Conditionally on
  `F`, the joint law of `(C, B)` is within `condDep` of the product of its marginals; integrating
  an `F`-measurable weight against the conditional laws and using `HistoryTV` for the weight
  averaged over `B` gives the error `∫_H condDep + ε`.
* `first_row_estimate`: summing over `j < n` and using the information budget `info_budget`,
  the total error is at most `sqrt (n log|𝔅| / 2) + ∑ ε j`.
* `TVLe.prod_compProd`, `prod_compProd_comap_snd`: adjoining data drawn from the `V`-coordinate
  by a Markov kernel preserves the estimate.
-/

open MeasureTheory Set
open scoped ENNReal

namespace RationalBilliards

/-- total variation controls integrals of `[0,1]`-valued functions -/
theorem TVLe.lintegral_le {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {e : ℝ≥0∞}
    (h : TVLe μ ν e) {g : X → ℝ≥0∞} (hg : Measurable g) (hg1 : ∀ x, g x ≤ 1) :
    ∫⁻ x, g x ∂μ ≤ ∫⁻ x, g x ∂ν + e := by
  rw [lintegral_eq_lintegral_measure_ofReal_le μ hg.aemeasurable,
    lintegral_eq_lintegral_measure_ofReal_le ν hg.aemeasurable]
  calc ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t ≤ g x}
      ≤ ∫⁻ t in Ioi (0 : ℝ), (ν {x | ENNReal.ofReal t ≤ g x} +
          (Ioc (0 : ℝ) 1).indicator (fun _ => e) t) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        by_cases ht1 : t ≤ 1
        · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, ht1⟩)]
          exact (h _ (measurableSet_le measurable_const hg)).1
        · have hempty : {x | ENNReal.ofReal t ≤ g x} = ∅ := by
            refine eq_empty_of_forall_notMem fun x hx => ?_
            have hx' : ENNReal.ofReal t ≤ g x := hx
            have h1 : ENNReal.ofReal t ≤ 1 := hx'.trans (hg1 x)
            rw [ENNReal.ofReal_le_one] at h1
            exact ht1 h1
          rw [hempty, measure_empty]
          exact zero_le
    _ = (∫⁻ t in Ioi (0 : ℝ), ν {x | ENNReal.ofReal t ≤ g x}) + e := by
        rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Ioc),
          lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          setLIntegral_const]
        have : Ioc (0 : ℝ) 1 ∩ Ioi 0 = Ioc 0 1 := inter_eq_left.2 fun t ht => ht.1
        rw [this, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]

/-- the "history comparison" hypothesis: the law of `(C, history)` on the hit event is within
`ε` of `Unif ⊗ law of the history` — expressed with `F`-measurable test functions -/
def HistoryTV {Ω 𝒞 : Type*} {m0 : MeasurableSpace Ω} [Fintype 𝒞] (F : MeasurableSpace Ω)
    (ρ : Measure[m0] Ω) (H : Set Ω) (C : Ω → 𝒞) (ε : ℝ≥0∞) : Prop :=
  ∀ g : 𝒞 → Ω → ℝ≥0∞, (∀ c, Measurable[F] (g c)) → (∀ c ω, g c ω ≤ 1) →
    (∑ c, ∫⁻ ω in H ∩ C ⁻¹' {c}, g c ω ∂ρ ≤
        (Fintype.card 𝒞 : ℝ≥0∞)⁻¹ * ∑ c, ∫⁻ ω in H, g c ω ∂ρ + ε) ∧
    ((Fintype.card 𝒞 : ℝ≥0∞)⁻¹ * ∑ c, ∫⁻ ω in H, g c ω ∂ρ ≤
        ∑ c, ∫⁻ ω in H ∩ C ⁻¹' {c}, g c ω ∂ρ + ε)

/-- weighted sums against two real vectors of equal total mass differ by at most half the
`ℓ¹` distance, for weights in `[0, 1]` -/
private lemma sum_mul_ofReal_le {α : Type*} [Fintype α] (w : α → ℝ≥0∞) (hw : ∀ a, w a ≤ 1)
    (r r' : α → ℝ) (hsum : ∑ a, r a = ∑ a, r' a) :
    ∑ a, w a * ENNReal.ofReal (r a) ≤
      ∑ a, w a * ENNReal.ofReal (r' a) + ENNReal.ofReal ((∑ a, |r a - r' a|) / 2) := by
  have h1 : (∑ a, |r a - r' a|) / 2 = ∑ a, max (r a - r' a) 0 := by
    have h2 : ∀ a, max (r a - r' a) 0 = (|r a - r' a| + (r a - r' a)) / 2 := by
      intro a
      rcases le_total 0 (r a - r' a) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
    simp only [h2]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, sub_self,
      add_zero]
  rw [h1, ENNReal.ofReal_sum_of_nonneg fun a _ => le_max_right _ _, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h3 : ENNReal.ofReal (r a) ≤
      ENNReal.ofReal (r' a) + ENNReal.ofReal (max (r a - r' a) 0) :=
    (ENNReal.ofReal_le_ofReal (by linarith [le_max_left (r a - r' a) 0])).trans
      ENNReal.ofReal_add_le
  calc w a * ENNReal.ofReal (r a)
      ≤ w a * (ENNReal.ofReal (r' a) + ENNReal.ofReal (max (r a - r' a) 0)) := by gcongr
    _ = w a * ENNReal.ofReal (r' a) + w a * ENNReal.ofReal (max (r a - r' a) 0) := mul_add _ _ _
    _ ≤ w a * ENNReal.ofReal (r' a) + ENNReal.ofReal (max (r a - r' a) 0) := by
        gcongr
        exact mul_le_of_le_one_left' (hw a)

section CellData

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {ρ : Measure[m0] Ω}

/-- splitting an integral along the level sets of a finite-valued random variable -/
private lemma setLIntegral_eq_sum_inter_preimage {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {X : Ω → α} (hX : Measurable X) (G : Set Ω) (f : Ω → ℝ≥0∞) :
    ∫⁻ ω in G, f ω ∂ρ = ∑ a, ∫⁻ ω in G ∩ X ⁻¹' {a}, f ω ∂ρ := by
  have hm : ∀ a, MeasurableSet (X ⁻¹' {a}) := fun a => hX (measurableSet_singleton a)
  have hd : Pairwise (Function.onFun Disjoint fun a => X ⁻¹' {a}) := fun a b hab =>
    Disjoint.preimage X (disjoint_singleton.2 hab)
  have hU : ⋃ a, X ⁻¹' {a} = univ := by
    ext ω
    simp
  have h : ρ.restrict G = Measure.sum fun a => ρ.restrict (G ∩ X ⁻¹' {a}) := by
    rw [← Measure.restrict_univ (μ := ρ.restrict G), ← hU, Measure.restrict_iUnion hd hm]
    congr 1
    funext a
    rw [Measure.restrict_restrict (hm a), inter_comm]
  rw [h, lintegral_sum_measure, tsum_fintype]

variable [IsProbabilityMeasure ρ]

/-- the defining property of the conditional probability, with an `F`-measurable weight -/
private lemma setLIntegral_mul_condProb {F : MeasurableSpace Ω} (hF : F ≤ m0) {H : Set Ω}
    (hH : MeasurableSet[F] H) {g : Ω → ℝ≥0∞} (hg : Measurable[F] g) (hg1 : ∀ ω, g ω ≤ 1)
    {E : Set Ω} (hE : MeasurableSet[m0] E) :
    ∫⁻ ω in H, g ω * ENNReal.ofReal (condProb F ρ E ω) ∂ρ = ∫⁻ ω in H ∩ E, g ω ∂ρ := by
  set f : Ω → ℝ := fun ω => (g ω).toReal with hf
  have hfm : StronglyMeasurable[F] f := hg.ennreal_toReal.stronglyMeasurable
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => ENNReal.toReal_nonneg
  have hgf : ∀ ω, g ω = ENNReal.ofReal (f ω) := fun ω =>
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hg1 ω))).symm
  have hf1 : ∀ ω, f ω ≤ 1 := fun ω => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (hg1 ω)
    simpa using this
  have hfi : Integrable f ρ := Integrable.of_bound (hfm.mono hF).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hf0 ω)]; exact hf1 ω)
  have hind : f * E.indicator (fun _ => (1 : ℝ)) = E.indicator f := by
    funext ω
    by_cases h : ω ∈ E <;> simp [h]
  have hfEi : Integrable (f * E.indicator (fun _ => (1 : ℝ))) ρ := by
    rw [hind]
    exact hfi.indicator hE
  have hpull : ρ[f * E.indicator (fun _ => (1 : ℝ)) | F] =ᵐ[ρ] f * condProb F ρ E :=
    condExp_mul_of_stronglyMeasurable_left hfm hfEi ((integrable_const 1).indicator hE)
  have hreal : ∫ ω in H, f ω * condProb F ρ E ω ∂ρ = ∫ ω in H ∩ E, f ω ∂ρ := by
    calc ∫ ω in H, f ω * condProb F ρ E ω ∂ρ
        = ∫ ω in H, (ρ[f * E.indicator (fun _ => (1 : ℝ)) | F]) ω ∂ρ := by
          refine setIntegral_congr_ae (hF _ hH) ?_
          filter_upwards [hpull] with ω hω _
          rw [hω]
          rfl
      _ = ∫ ω in H, (f * E.indicator (fun _ => (1 : ℝ))) ω ∂ρ := setIntegral_condExp hF hfEi hH
      _ = ∫ ω in H ∩ E, f ω ∂ρ := by
          rw [hind, integral_indicator hE, Measure.restrict_restrict hE, inter_comm]
  calc ∫⁻ ω in H, g ω * ENNReal.ofReal (condProb F ρ E ω) ∂ρ
      = ∫⁻ ω in H, ENNReal.ofReal (f ω * condProb F ρ E ω) ∂ρ := by
        refine lintegral_congr fun ω => ?_
        rw [ENNReal.ofReal_mul (hf0 ω), ← hgf]
    _ = ENNReal.ofReal (∫ ω in H, f ω * condProb F ρ E ω ∂ρ) := by
        refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
        · exact (integrable_condExp.congr hpull).restrict
        · filter_upwards [ae_restrict_of_ae (condProb_nonneg (μ := ρ) F E)] with ω hω
          exact mul_nonneg (hf0 ω) hω
    _ = ENNReal.ofReal (∫ ω in H ∩ E, f ω ∂ρ) := by rw [hreal]
    _ = ∫⁻ ω in H ∩ E, ENNReal.ofReal (f ω) ∂ρ :=
        ofReal_integral_eq_lintegral_ofReal hfi.restrict (ae_of_all _ hf0)
    _ = ∫⁻ ω in H ∩ E, g ω ∂ρ := by simp only [← hgf]

variable {𝒞 𝔅 : Type*} [Fintype 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
  [Fintype 𝔅] [MeasurableSpace 𝔅] [MeasurableSingletonClass 𝔅]

/-- **one index of Lemma 8.2, test function form**: for `F`-measurable weights `w c b` with
values in `[0, 1]`, the mean of `w C B` on the hit event is within `∫_H condDep + ε` of the mean
of `w c B` with `c` drawn uniformly and independently. -/
theorem sum_setLIntegral_cell_record (F : MeasurableSpace Ω) (hF : F ≤ m0) {H : Set Ω}
    (hH : MeasurableSet[F] H) (C : Ω → 𝒞) (hC : Measurable[m0] C) (B : Ω → 𝔅)
    (hB : Measurable[m0] B) {ε : ℝ≥0∞} (hhist : HistoryTV F ρ H C ε) (w : 𝒞 → 𝔅 → Ω → ℝ≥0∞)
    (hw : ∀ c b, Measurable[F] (w c b)) (hw1 : ∀ c b ω, w c b ω ≤ 1) :
    (∑ c, ∑ b, ∫⁻ ω in H ∩ (C ⁻¹' {c} ∩ B ⁻¹' {b}), w c b ω ∂ρ ≤
      (Fintype.card 𝒞 : ℝ≥0∞)⁻¹ * ∑ c, ∑ b, ∫⁻ ω in H ∩ B ⁻¹' {b}, w c b ω ∂ρ +
        (ENNReal.ofReal (∫ ω in H, condDep F ρ C B ω ∂ρ) + ε)) ∧
    ((Fintype.card 𝒞 : ℝ≥0∞)⁻¹ * ∑ c, ∑ b, ∫⁻ ω in H ∩ B ⁻¹' {b}, w c b ω ∂ρ ≤
      ∑ c, ∑ b, ∫⁻ ω in H ∩ (C ⁻¹' {c} ∩ B ⁻¹' {b}), w c b ω ∂ρ +
        (ENNReal.ofReal (∫ ω in H, condDep F ρ C B ω ∂ρ) + ε)) := by
  classical
  have hCm : ∀ c, MeasurableSet[m0] (C ⁻¹' {c}) := fun c => hC (measurableSet_singleton c)
  have hBm : ∀ b, MeasurableSet[m0] (B ⁻¹' {b}) := fun b => hB (measurableSet_singleton b)
  have hw0 : ∀ c b, Measurable[m0] (w c b) := fun c b => (hw c b).mono hF le_rfl
  have hcp : ∀ E, Measurable[m0] fun ω => ENNReal.ofReal (condProb F ρ E ω) := fun E =>
    (measurable_condProb hF E).ennreal_ofReal
  have hcpF : ∀ E, Measurable[F] fun ω => ENNReal.ofReal (condProb F ρ E ω) := fun E =>
    ENNReal.measurable_ofReal.comp stronglyMeasurable_condExp.measurable
  -- almost surely the conditional laws are probability vectors with the right marginals
  have hae : ∀ᵐ ω ∂ρ, (∀ c, 0 ≤ condProb F ρ (C ⁻¹' {c}) ω) ∧
      (∀ b, 0 ≤ condProb F ρ (B ⁻¹' {b}) ω) ∧ ∑ c, condProb F ρ (C ⁻¹' {c}) ω = 1 ∧
      ∑ b, condProb F ρ (B ⁻¹' {b}) ω = 1 ∧
      ∀ c, ∑ b, condProb F ρ (C ⁻¹' {c} ∩ B ⁻¹' {b}) ω = condProb F ρ (C ⁻¹' {c}) ω := by
    filter_upwards [ae_isPmf_condProb (μ := ρ) hF hC, ae_isPmf_condProb (μ := ρ) hF hB,
      ae_all_iff.2 fun c => sum_condProb_inter_preimage (μ := ρ) F hB (hCm c)] with ω h1 h2 h3
    exact ⟨h1.1, h2.1, h1.2, h2.2, h3⟩
  -- the three integrands
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : Ω → ℝ≥0∞, Φ = fun ω => ∑ c, ∑ b,
      w c b ω * ENNReal.ofReal (condProb F ρ (C ⁻¹' {c} ∩ B ⁻¹' {b}) ω) := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : Ω → ℝ≥0∞, Ψ = fun ω => ∑ c, ∑ b, w c b ω *
      ENNReal.ofReal (condProb F ρ (C ⁻¹' {c}) ω * condProb F ρ (B ⁻¹' {b}) ω) := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : 𝒞 → Ω → ℝ≥0∞, g = fun c ω =>
      min (∑ b, w c b ω * ENNReal.ofReal (condProb F ρ (B ⁻¹' {b}) ω)) 1 := ⟨_, rfl⟩
  have hgm : ∀ c, Measurable[F] (g c) := fun c => by
    rw [hgdef]
    exact (Finset.measurable_sum _ fun b _ => (hw c b).mul (hcpF _)).min measurable_const
  have hg1 : ∀ c ω, g c ω ≤ 1 := fun c ω => by
    rw [hgdef]
    exact min_le_right _ _
  have hgae : ∀ᵐ ω ∂ρ, ∀ c,
      g c ω = ∑ b, w c b ω * ENNReal.ofReal (condProb F ρ (B ⁻¹' {b}) ω) := by
    filter_upwards [hae] with ω ⟨_, h2, _, h4, _⟩ c
    rw [hgdef]
    refine min_eq_left ?_
    calc ∑ b, w c b ω * ENNReal.ofReal (condProb F ρ (B ⁻¹' {b}) ω)
        ≤ ∑ b, ENNReal.ofReal (condProb F ρ (B ⁻¹' {b}) ω) :=
          Finset.sum_le_sum fun b _ => mul_le_of_le_one_left' (hw1 c b ω)
      _ = ENNReal.ofReal (∑ b, condProb F ρ (B ⁻¹' {b}) ω) :=
          (ENNReal.ofReal_sum_of_nonneg fun b _ => h2 b).symm
      _ = 1 := by rw [h4, ENNReal.ofReal_one]
  have hmeas : ∀ c b E, Measurable[m0] fun ω =>
      w c b ω * ENNReal.ofReal (condProb F ρ E ω) := fun c b E => (hw0 c b).mul (hcp E)
  have hΦ : ∑ c, ∑ b, ∫⁻ ω in H ∩ (C ⁻¹' {c} ∩ B ⁻¹' {b}), w c b ω ∂ρ =
      ∫⁻ ω in H, Φ ω ∂ρ := by
    simp only [hΦdef]
    calc ∑ c, ∑ b, ∫⁻ ω in H ∩ (C ⁻¹' {c} ∩ B ⁻¹' {b}), w c b ω ∂ρ
        = ∑ c, ∑ b, ∫⁻ ω in H,
            w c b ω * ENNReal.ofReal (condProb F ρ (C ⁻¹' {c} ∩ B ⁻¹' {b}) ω) ∂ρ :=
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
            (setLIntegral_mul_condProb hF hH (hw c b) (hw1 c b) ((hCm c).inter (hBm b))).symm
      _ = ∑ c, ∫⁻ ω in H, ∑ b,
            w c b ω * ENNReal.ofReal (condProb F ρ (C ⁻¹' {c} ∩ B ⁻¹' {b}) ω) ∂ρ :=
          Finset.sum_congr rfl fun c _ => Eq.symm (lintegral_finsetSum _ fun b _ => hmeas c b _)
      _ = _ := Eq.symm (lintegral_finsetSum _ fun c _ =>
          Finset.measurable_sum _ fun b _ => hmeas c b _)
  have hZ : ∑ c, ∫⁻ ω in H, g c ω ∂ρ = ∑ c, ∑ b, ∫⁻ ω in H ∩ B ⁻¹' {b}, w c b ω ∂ρ := by
    refine Finset.sum_congr rfl fun c _ => ?_
    calc ∫⁻ ω in H, g c ω ∂ρ
        = ∫⁻ ω in H, ∑ b, w c b ω * ENNReal.ofReal (condProb F ρ (B ⁻¹' {b}) ω) ∂ρ :=
          lintegral_congr_ae (ae_restrict_of_ae (hgae.mono fun ω h => h c))
      _ = ∑ b, ∫⁻ ω in H, w c b ω * ENNReal.ofReal (condProb F ρ (B ⁻¹' {b}) ω) ∂ρ :=
          lintegral_finsetSum _ fun b _ => hmeas c b _
      _ = _ := Finset.sum_congr rfl fun b _ =>
          setLIntegral_mul_condProb hF hH (hw c b) (hw1 c b) (hBm b)
  have hgm0 : ∀ c, Measurable[m0] fun ω =>
      g c ω * ENNReal.ofReal (condProb F ρ (C ⁻¹' {c}) ω) := fun c =>
    ((hgm c).mono hF le_rfl).mul (hcp _)
  have hΨ : ∑ c, ∫⁻ ω in H ∩ C ⁻¹' {c}, g c ω ∂ρ = ∫⁻ ω in H, Ψ ω ∂ρ := by
    simp only [hΨdef]
    calc ∑ c, ∫⁻ ω in H ∩ C ⁻¹' {c}, g c ω ∂ρ
        = ∑ c, ∫⁻ ω in H, g c ω * ENNReal.ofReal (condProb F ρ (C ⁻¹' {c}) ω) ∂ρ :=
          Finset.sum_congr rfl fun c _ =>
            (setLIntegral_mul_condProb hF hH (hgm c) (hg1 c) (hCm c)).symm
      _ = ∫⁻ ω in H, ∑ c, g c ω * ENNReal.ofReal (condProb F ρ (C ⁻¹' {c}) ω) ∂ρ :=
          Eq.symm (lintegral_finsetSum _ fun c _ => hgm0 c)
      _ = _ := by
          refine lintegral_congr_ae (ae_restrict_of_ae ?_)
          filter_upwards [hgae, hae] with ω hω ⟨h1, _, _, _, _⟩
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hω c, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [ENNReal.ofReal_mul (h1 c)]
          ring
  have hpt : ∀ᵐ ω ∂ρ, Φ ω ≤ Ψ ω + ENNReal.ofReal (condDep F ρ C B ω) ∧
      Ψ ω ≤ Φ ω + ENNReal.ofReal (condDep F ρ C B ω) := by
    filter_upwards [hae] with ω ⟨_, _, _, h4, h5⟩
    have hsum : ∑ x : 𝒞 × 𝔅, condProb F ρ (C ⁻¹' {x.1} ∩ B ⁻¹' {x.2}) ω =
        ∑ x : 𝒞 × 𝔅, condProb F ρ (C ⁻¹' {x.1}) ω * condProb F ρ (B ⁻¹' {x.2}) ω := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [h5, ← Finset.mul_sum, h4, mul_one]
    have a1 := sum_mul_ofReal_le (fun x : 𝒞 × 𝔅 => w x.1 x.2 ω) (fun x => hw1 _ _ _) _ _ hsum
    have a2 := sum_mul_ofReal_le (fun x : 𝒞 × 𝔅 => w x.1 x.2 ω) (fun x => hw1 _ _ _) _ _
      hsum.symm
    simp only [Fintype.sum_prod_type] at a1 a2
    have e : ∑ c, ∑ b, |condProb F ρ (C ⁻¹' {c}) ω * condProb F ρ (B ⁻¹' {b}) ω -
        condProb F ρ (C ⁻¹' {c} ∩ B ⁻¹' {b}) ω| =
        ∑ c, ∑ b, |condProb F ρ (C ⁻¹' {c} ∩ B ⁻¹' {b}) ω -
          condProb F ρ (C ⁻¹' {c}) ω * condProb F ρ (B ⁻¹' {b}) ω| :=
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => abs_sub_comm _ _
    rw [e] at a2
    rw [hΦdef, hΨdef]
    exact ⟨a1, a2⟩
  have hD : ∫⁻ ω in H, ENNReal.ofReal (condDep F ρ C B ω) ∂ρ =
      ENNReal.ofReal (∫ ω in H, condDep F ρ C B ω ∂ρ) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_condDep hF hC hB).restrict
      (ae_of_all _ fun ω => condDep_nonneg F ω)).symm
  have hDm : Measurable[m0] fun ω => ENNReal.ofReal (condDep F ρ C B ω) :=
    (measurable_condDep hF).ennreal_ofReal
  obtain ⟨k1, k2⟩ := hhist g hgm hg1
  rw [hΨ, hZ] at k1 k2
  rw [hΦ]
  constructor
  · calc ∫⁻ ω in H, Φ ω ∂ρ
        ≤ ∫⁻ ω in H, (Ψ ω + ENNReal.ofReal (condDep F ρ C B ω)) ∂ρ :=
          lintegral_mono_ae (ae_restrict_of_ae (hpt.mono fun ω h => h.1))
      _ = ∫⁻ ω in H, Ψ ω ∂ρ + ENNReal.ofReal (∫ ω in H, condDep F ρ C B ω ∂ρ) := by
          rw [lintegral_add_right _ hDm, hD]
      _ ≤ _ := by
          rw [← add_assoc, add_right_comm]
          gcongr
  · calc _ ≤ ∫⁻ ω in H, Ψ ω ∂ρ + ε := k2
      _ ≤ ∫⁻ ω in H, (Φ ω + ENNReal.ofReal (condDep F ρ C B ω)) ∂ρ + ε := by
          exact add_le_add (lintegral_mono_ae (ae_restrict_of_ae (hpt.mono fun ω h => h.2)))
            le_rfl
      _ = _ := by
          rw [lintegral_add_right _ hDm, hD, add_assoc]

/-- **one index of Lemma 8.2**: the law of `(C, V)` on the hit event is within
`∫_H condDep + ε` of `Unif ⊗ law of V` -/
theorem tvLe_cell_data {Ω 𝒞 𝔅 𝒱 : Type*} (F : MeasurableSpace Ω) {m0 : MeasurableSpace Ω}
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] [Fintype 𝒞] [Nonempty 𝒞] [DecidableEq 𝒞]
    [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞] [Fintype 𝔅] [DecidableEq 𝔅]
    [MeasurableSpace 𝔅] [MeasurableSingletonClass 𝔅] [MeasurableSpace 𝒱] (hF : F ≤ m0)
    {H : Set Ω} (hH : MeasurableSet[F] H) (C : Ω → 𝒞) (hC : Measurable C) (B : Ω → 𝔅)
    (hB : Measurable B) (v : 𝔅 → Ω → 𝒱) (hv : ∀ b, Measurable[F] (v b)) {ε : ℝ≥0∞}
    (hhist : HistoryTV F ρ H C ε) :
    TVLe ((ρ.restrict H).map fun ω => (C ω, v (B ω) ω))
      ((unifFin 𝒞).prod ((ρ.restrict H).map fun ω => v (B ω) ω))
      (ENNReal.ofReal (∫ ω in H, condDep F ρ C B ω ∂ρ) + ε) := by
  intro A hA
  have hH0 : MeasurableSet[m0] H := hF _ hH
  have hCm : ∀ c, MeasurableSet[m0] (C ⁻¹' {c}) := fun c => hC (measurableSet_singleton c)
  have hBm : ∀ b, MeasurableSet[m0] (B ⁻¹' {b}) := fun b => hB (measurableSet_singleton b)
  have hV : Measurable[m0] fun ω => v (B ω) ω := by
    intro T hT
    have hpre : (fun ω => v (B ω) ω) ⁻¹' T = ⋃ b, (B ⁻¹' {b} ∩ (v b) ⁻¹' T) := by
      ext ω
      simp
    rw [hpre]
    exact MeasurableSet.iUnion fun b => (hBm b).inter (hF _ (hv b hT))
  have hCV : Measurable[m0] fun ω => (C ω, v (B ω) ω) := hC.prodMk hV
  obtain ⟨w, hwdef⟩ : ∃ w : 𝒞 → 𝔅 → Ω → ℝ≥0∞, w = fun c b =>
      ((v b) ⁻¹' (Prod.mk c ⁻¹' A)).indicator 1 := ⟨_, rfl⟩
  have hw : ∀ c b, Measurable[F] (w c b) := fun c b => by
    rw [hwdef]
    have h1 : Measurable[F] (1 : Ω → ℝ≥0∞) := @measurable_const _ _ _ F 1
    exact Measurable.indicator h1 (hv b (measurable_prodMk_left hA))
  have hw1 : ∀ c b ω, w c b ω ≤ 1 := fun c b ω => by
    rw [hwdef]
    by_cases h : ω ∈ (v b) ⁻¹' (Prod.mk c ⁻¹' A) <;> simp [h]
  have hL : ((ρ.restrict H).map fun ω => (C ω, v (B ω) ω)) A =
      ∑ c, ∑ b, ∫⁻ ω in H ∩ (C ⁻¹' {c} ∩ B ⁻¹' {b}), w c b ω ∂ρ := by
    rw [Measure.map_apply hCV hA, ← lintegral_indicator_one (hCV hA),
      setLIntegral_eq_sum_inter_preimage hC]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [setLIntegral_eq_sum_inter_preimage hB]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [inter_assoc]
    refine setLIntegral_congr_fun (hH0.inter ((hCm c).inter (hBm b))) fun ω hω => ?_
    obtain ⟨-, rfl, rfl⟩ := hω
    rw [hwdef]
    rfl
  have hR : ((unifFin 𝒞).prod ((ρ.restrict H).map fun ω => v (B ω) ω)) A =
      (Fintype.card 𝒞 : ℝ≥0∞)⁻¹ * ∑ c, ∑ b, ∫⁻ ω in H ∩ B ⁻¹' {b}, w c b ω ∂ρ := by
    rw [Measure.prod_apply hA, unifFin, lintegral_smul_measure, lintegral_count, tsum_fintype,
      smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Measure.map_apply hV (measurable_prodMk_left hA),
      ← lintegral_indicator_one (hV (measurable_prodMk_left hA)),
      setLIntegral_eq_sum_inter_preimage hB]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine setLIntegral_congr_fun (hH0.inter (hBm b)) fun ω hω => ?_
    obtain ⟨-, rfl⟩ := hω
    rw [hwdef]
    rfl
  rw [hL, hR]
  exact sum_setLIntegral_cell_record F hF hH C hC B hB hhist w hw hw1

end CellData

/-- **Lemma 8.2, abstract form (one residue class)**: summing over the indices `j < n` of a
class, with the history filtration `F j`, the cells `C j` (measurable for `F (j + 1)`) and one
finite record `B`, the laws of `(C j, V j)` on the hit events `H j` are within `e j` of
`Unif ⊗ law of V j`, with total error at most `sqrt (n log|𝔅| / 2) + ∑ ε j`. -/
theorem first_row_estimate {Ω 𝒞 𝔅 : Type*} {m0 : MeasurableSpace Ω} (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] [Fintype 𝒞] [Nonempty 𝒞] [DecidableEq 𝒞] [MeasurableSpace 𝒞]
    [MeasurableSingletonClass 𝒞] [Fintype 𝔅] [Nonempty 𝔅] [DecidableEq 𝔅] [MeasurableSpace 𝔅]
    [MeasurableSingletonClass 𝔅] (n : ℕ) (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (hFle : ∀ j, F j ≤ m0) (H : ℕ → Set Ω) (hH : ∀ j, MeasurableSet[F j] (H j))
    (C : ℕ → Ω → 𝒞) (hC : ∀ j, Measurable[F (j + 1)] (C j)) (B : Ω → 𝔅) (hB : Measurable B)
    (𝒱 : ℕ → Type*) [∀ j, MeasurableSpace (𝒱 j)] (v : ∀ j, 𝔅 → Ω → 𝒱 j)
    (hv : ∀ j b, Measurable[F j] (v j b)) (ε : ℕ → ℝ≥0∞)
    (hhist : ∀ j, HistoryTV (F j) ρ (H j) (C j) (ε j)) :
    ∃ e : ℕ → ℝ≥0∞,
      (∀ j, TVLe ((ρ.restrict (H j)).map fun ω => (C j ω, v j (B ω) ω))
        ((unifFin 𝒞).prod ((ρ.restrict (H j)).map fun ω => v j (B ω) ω)) (e j)) ∧
      ∑ j ∈ Finset.range n, e j ≤
        ENNReal.ofReal (Real.sqrt (n * Real.log (Fintype.card 𝔅) / 2)) +
          ∑ j ∈ Finset.range n, ε j := by
  have hC0 : ∀ j, Measurable (C j) := fun j => (hC j).mono (hFle _) le_rfl
  refine ⟨fun j => ENNReal.ofReal (∫ ω in H j, condDep (F j) ρ (C j) B ω ∂ρ) + ε j, fun j =>
    tvLe_cell_data (F j) ρ (hFle j) (hH j) (C j) (hC0 j) B hB (v j) (hv j) (hhist j), ?_⟩
  rw [Finset.sum_add_distrib,
    ← ENNReal.ofReal_sum_of_nonneg fun j _ => integral_nonneg fun ω => condDep_nonneg _ ω]
  gcongr
  refine (Finset.sum_le_sum fun j _ => ?_).trans (info_budget ρ n F hFmono hFle C hC B hB)
  exact setIntegral_le_integral (integrable_condDep (hFle j) (hC0 j) hB)
    (ae_of_all _ fun ω => condDep_nonneg _ ω)

/-! ### Adjoining data drawn by a Markov kernel -/

open scoped ProbabilityTheory

/-- total variation does not increase when the same Markov kernel is adjoined to both
measures -/
theorem TVLe.compProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ ν : Measure X}
    [SFinite μ] [SFinite ν] {e : ℝ≥0∞} (h : TVLe μ ν e) (K : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel K] : TVLe (μ ⊗ₘ K) (ν ⊗ₘ K) e := by
  intro E hE
  rw [Measure.compProd_apply hE, Measure.compProd_apply hE]
  have hm : Measurable fun x => K x (Prod.mk x ⁻¹' E) :=
    ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hE
  exact ⟨h.lintegral_le hm fun x => prob_le_one, h.symm.lintegral_le hm fun x => prob_le_one⟩

/-- adjoining to a product measure `π ⊗ lam` data drawn by a kernel from the second coordinate
gives, after reassociation, the product of `π` with `lam ⊗ₘ κ` -/
theorem prod_compProd_comap_snd {𝒞 𝒱 𝒲 : Type*} [MeasurableSpace 𝒞] [MeasurableSpace 𝒱]
    [MeasurableSpace 𝒲] (π : Measure 𝒞) [SFinite π] (lam : Measure 𝒱) [SFinite lam]
    (κ : ProbabilityTheory.Kernel 𝒱 𝒲) [ProbabilityTheory.IsSFiniteKernel κ] :
    (π.prod lam) ⊗ₘ (κ.comap Prod.snd measurable_snd) =
      (π.prod (lam ⊗ₘ κ)).map MeasurableEquiv.prodAssoc.symm := by
  ext E hE
  have hE' : MeasurableSet (MeasurableEquiv.prodAssoc.symm ⁻¹' E : Set (𝒞 × 𝒱 × 𝒲)) :=
    MeasurableEquiv.measurable _ hE
  rw [Measure.compProd_apply hE, Measure.map_apply (MeasurableEquiv.measurable _) hE,
    Measure.prod_apply hE',
    lintegral_prod _ (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hE).aemeasurable]
  refine lintegral_congr fun c => ?_
  rw [Measure.compProd_apply (measurable_prodMk_left hE')]
  rfl

/-- adjoining data drawn by a Markov kernel from `V` preserves the estimate: if the law `ν` of
`(C, V)` is within `e` of `Unif ⊗ lam`, then the law of `((C, V), W)`, with `W` drawn from
`κ V`, is within `e` of (the reassociation of) `Unif ⊗ (lam ⊗ₘ κ)` -/
theorem TVLe.prod_compProd {𝒞 𝒱 𝒲 : Type*} [Fintype 𝒞] [Nonempty 𝒞] [MeasurableSpace 𝒞]
    [MeasurableSingletonClass 𝒞] [MeasurableSpace 𝒱] [MeasurableSpace 𝒲]
    {ν : Measure (𝒞 × 𝒱)} [SFinite ν] {lam : Measure 𝒱} [SFinite lam] {e : ℝ≥0∞}
    (h : TVLe ν ((unifFin 𝒞).prod lam) e) (κ : ProbabilityTheory.Kernel 𝒱 𝒲)
    [ProbabilityTheory.IsMarkovKernel κ] :
    TVLe (ν ⊗ₘ (κ.comap Prod.snd measurable_snd))
      (((unifFin 𝒞).prod (lam ⊗ₘ κ)).map MeasurableEquiv.prodAssoc.symm) e := by
  rw [← prod_compProd_comap_snd]
  exact h.compProd _

end RationalBilliards
