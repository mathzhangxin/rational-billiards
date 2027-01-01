/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.DiscreteExcluded
import RationalBilliards.Sec10_Mixed.TestsAndCosts
import RationalBilliards.Sec09_Counting.PatternBound
import RationalBilliards.Sec09_Counting.WeightedCount

/-!
# Proposition 9.8: assembling the counting data of the discrete case

Section 9 combines the lemmas of Sections 8 and 9 into the hypotheses of the averaged counting
lemma (Lemma 9.7). Here this is done for an abstract matching experiment
(`DiscreteExperiment.toLabelCounting`), with Lemma 9.7 for weights at one fixed ergodic label
(`averaged_counting_of_labels`), and the contradiction of Proposition 9.8 in the paper's order of
choices (`no_discrete_experiments`).
-/

open MeasureTheory Matrix

namespace RationalBilliards

namespace DiscreteAssembly

variable {Ω : Type*} [MeasurableSpace Ω]

/-- one label: partition by the countably many histories, on the set `G` where the integrand can
be positive -/
theorem setLIntegral_le_of_histories_ae {Hist : Type*} [Countable Hist] [MeasurableSpace Hist]
    [MeasurableSingletonClass Hist] (μ : Measure Ω) {E G : Set Ω}
    (hG : MeasurableSet G) (g : Ω → ENNReal) (hist : Ω → Hist) (hhist : Measurable hist)
    (W : Hist → ENNReal) (c : ENNReal)
    (hW : ∀ᵐ ω ∂μ, ω ∈ E → g ω ≤ G.indicator (fun ω => W (hist ω)) ω)
    (hmass : ∀ η, μ (E ∩ G ∩ hist ⁻¹' {η}) ≤ c) :
    ∫⁻ ω in E, g ω ∂μ ≤ c * ∑' η, W η := by
  have hWm : Measurable W := measurable_of_countable W
  calc ∫⁻ ω in E, g ω ∂μ
      ≤ ∫⁻ ω in E, G.indicator (fun ω => W (hist ω)) ω ∂μ :=
        setLIntegral_mono_ae ((hWm.comp hhist).indicator hG).aemeasurable hW
    _ = ∫⁻ ω in E ∩ G, W (hist ω) ∂μ := by
        rw [lintegral_indicator hG, Measure.restrict_restrict hG, Set.inter_comm]
    _ = ∫⁻ η, W η ∂((μ.restrict (E ∩ G)).map hist) := (lintegral_map hWm hhist).symm
    _ = ∑' η, W η * (μ.restrict (E ∩ G)).map hist {η} := lintegral_countable' W
    _ ≤ ∑' η, W η * c := tsum_le_tsum fun η => by
        gcongr
        rw [Measure.map_apply hhist (measurableSet_singleton η),
          Measure.restrict_apply (hhist (measurableSet_singleton η)), Set.inter_comm]
        exact hmass η
    _ = c * ∑' η, W η := by rw [ENNReal.tsum_mul_right, mul_comm]

/-- **the bound for one pattern, conditionally on the ergodic label** (step "A bound for one
pattern" of Lemma 9.7).  The source measure is the mixture `ρ = ∫ ρc ζ dP(ζ)` of the conditional
source measures given the label (`P` the subprobability law of the labels).  At each label `ζ`
the edge weights `D ζ` may depend on the label ("All suprema are at one fixed label"); the
integrand is dominated by the product of the edge weights along the history on the set `G`
(all ones retained) and vanishes off `G`; each history has conditional mass at most `c`.
Then `w_σ ≤ c ∏ M`: "Multiply the resulting bound by `C e^{-i₀ j}` and integrate the conditional
integral over labels.  The right side is uniform, so no measurability of maximizing candidates
across labels is needed." -/
theorem patWeight_le_of_labels {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (hP : P Set.univ ≤ 1) (ρc : Ξ → Measure Ω) (hρc : AEMeasurable ρc P) (ρ : Measure Ω)
    [IsFiniteMeasure ρ] (hρ : ρ = P.bind ρc) {E : Set Ω} (hE : MeasurableSet E) {L : ℕ}
    (s : Fin L → Ω → ℝ) (hs : ∀ i, Measurable (s i)) (hs01 : ∀ i ω, s i ω ∈ Set.Icc (0 : ℝ) 1)
    (σ : Fin L → Bool) {O : Type*} [Countable O] [MeasurableSpace O]
    [MeasurableSingletonClass O] (k : ℕ) {G : Set Ω} (hG : MeasurableSet G)
    (hist : Ω → Fin k → O) (hhist : Measurable hist)
    (D : Ξ → (t : Fin k) → (Fin t → O) → O → ENNReal) (M : Fin k → ENNReal)
    (hD : ∀ ζ t pre, ∑' o, D ζ t pre o ≤ M t)
    (hpt : ∀ ζ, ∀ᵐ ω ∂(ρc ζ), ω ∈ E →
      ENNReal.ofReal (∏ i, (if σ i then s i ω else 1 - s i ω)) ≤
        G.indicator (fun ω => ∏ t : Fin k, D ζ t (fun u => hist ω ⟨u, u.2.trans t.2⟩)
          (hist ω t)) ω)
    (c : ENNReal) (hmass : ∀ᵐ ζ ∂P, ∀ η, ρc ζ (E ∩ G ∩ hist ⁻¹' {η}) ≤ c) :
    ENNReal.ofReal (patWeight ρ E s σ) ≤ c * ∏ t, M t := by
  set f : Ω → ℝ := fun ω => ∏ i, (if σ i then s i ω else 1 - s i ω) with hf_def
  have hfac : ∀ i ω, (if σ i then s i ω else 1 - s i ω) ∈ Set.Icc (0 : ℝ) 1 := by
    intro i ω
    have := hs01 i ω
    split_ifs
    · exact this
    · exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => Finset.prod_nonneg fun i _ => (hfac i ω).1
  have hf1 : ∀ ω, f ω ≤ 1 := fun ω =>
    Finset.prod_le_one₀ (fun i _ => (hfac i ω).1) fun i _ => (hfac i ω).2
  have hmeas : Measurable f := by
    refine Finset.measurable_prod _ fun i _ => ?_
    by_cases h : σ i = true
    · simpa [h] using hs i
    · have h' : σ i = false := by simpa using h
      simp only [h', Bool.false_eq_true, ↓reduceIte]
      exact measurable_const.sub (hs i)
  have hint : Integrable f (ρ.restrict E) := Integrable.of_mem_Icc 0 1 hmeas.aemeasurable
    (Filter.Eventually.of_forall fun ω => ⟨hf0 ω, hf1 ω⟩)
  -- one label
  have hone : ∀ ζ, (∀ η, ρc ζ (E ∩ G ∩ hist ⁻¹' {η}) ≤ c) →
      ∫⁻ ω in E, ENNReal.ofReal (f ω) ∂(ρc ζ) ≤ c * ∏ t, M t := by
    intro ζ hm
    refine (setLIntegral_le_of_histories_ae (ρc ζ) hG (fun ω => ENNReal.ofReal (f ω)) hist hhist
      (fun η => ∏ t : Fin k, D ζ t (fun u => η ⟨u, u.2.trans t.2⟩) (η t)) c (hpt ζ) hm).trans ?_
    gcongr
    exact tsum_tree_le k (D ζ) M (hD ζ)
  calc ENNReal.ofReal (patWeight ρ E s σ)
      = ∫⁻ ω in E, ENNReal.ofReal (f ω) ∂ρ :=
        ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hf0)
    _ = ∫⁻ ω, E.indicator (fun ω => ENNReal.ofReal (f ω)) ω ∂ρ := (lintegral_indicator hE _).symm
    _ ≤ ∫⁻ ζ, ∫⁻ ω, E.indicator (fun ω => ENNReal.ofReal (f ω)) ω ∂(ρc ζ) ∂P := by
        rw [hρ]; exact Measure.lintegral_bind_le _ P hρc
    _ = ∫⁻ ζ, ∫⁻ ω in E, ENNReal.ofReal (f ω) ∂(ρc ζ) ∂P := by
        simp_rw [lintegral_indicator hE]
    _ ≤ ∫⁻ _ζ, c * ∏ t, M t ∂P := lintegral_mono_ae (hmass.mono fun ζ hm => hone ζ hm)
    _ = (c * ∏ t, M t) * P Set.univ := lintegral_const _
    _ ≤ (c * ∏ t, M t) * 1 := by gcongr
    _ = c * ∏ t, M t := mul_one _

/-- **Lemma 9.7 (averaged counting) with edge weights at one fixed label.**  the edge weights `D ζ`
of the tree of histories depend on the ergodic label `ζ` and the masses of the histories are
conditional on the label, on the set `G` off which the integrand vanishes. -/
theorem averaged_counting_of_labels {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ)
    (hP : P Set.univ ≤ 1) (ρc : Ξ → Measure Ω) (hρc : AEMeasurable ρc P) (ρ : Measure Ω)
    [IsFiniteMeasure ρ] (hρ : ρ = P.bind ρc) {E : Set Ω} (hE : MeasurableSet E)
    (hp : 0 < (ρ E).toReal) (N h : ℕ)
    (hh : 0 < h) (s : ℕ → Ω → ℝ) (hs : ∀ j, Measurable (s j))
    (hs01 : ∀ j ω, s j ω ∈ Set.Icc (0 : ℝ) 1)
    {O : Type*} [Countable O] [MeasurableSpace O] [MeasurableSingletonClass O]
    {i₀ rate β C₀ C₁ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 1 ≤ C₁) (hβ : 0 ≤ β) (hrate : rate < i₀)
    (hpC : (ρ E).toReal ≤ C₀ * C₁)
    (Minit Mgap : ℕ → ENNReal) (Mord : ENNReal)
    (hMord : Mord ≤ ENNReal.ofReal (Real.exp (rate * h)))
    (hMgap : ∀ l, Mgap l ≤ ENNReal.ofReal (Real.exp (β * l)))
    (hMinit : ∀ l, Minit l ≤ ENNReal.ofReal (C₁ * Real.exp (β * l)))
    (hyp : ∀ r ∈ Finset.Icc 1 h, ∀ σ : Fin (N / h) → Bool, (ones σ).Nonempty →
      ∃ (G : Set Ω) (hist : Ω → Fin (ones σ).card → O)
        (D : Ξ → (t : Fin (ones σ).card) → (Fin t → O) → O → ENNReal),
        MeasurableSet G ∧ Measurable hist ∧
        (∀ ζ t pre, ∑' o, D ζ t pre o ≤ stepBound r h σ Minit Mgap Mord t) ∧
        (∀ ζ, ∀ᵐ ω ∂(ρc ζ), ω ∈ E →
          ENNReal.ofReal (∏ i, (if σ i then s (r + i * h) ω else 1 - s (r + i * h) ω)) ≤
            G.indicator (fun ω => ∏ t, D ζ t (fun u => hist ω ⟨u, u.2.trans t.2⟩)
              (hist ω t)) ω) ∧
        (∀ᵐ ζ ∂P, ∀ η, ρc ζ (E ∩ G ∩ hist ⁻¹' {η}) ≤
          ENNReal.ofReal (C₀ * Real.exp (-(i₀ * lastSite r h σ))))) :
    (ρ E).toReal * ((i₀ - rate) * h - Real.log 2) * (N / h : ℕ) ≤
      2 * ((i₀ - rate) + max 0 (β - i₀)) * ∑ j ∈ Finset.Icc 1 N, ∫ ω in E, (1 - s j ω) ∂ρ +
        (ρ E).toReal * Real.log
          (C₀ * C₁ * Real.exp (((i₀ - rate) + max 0 (β - i₀)) * h) / (ρ E).toReal) := by
  have hC₁0 : (0 : ℝ) < C₁ := by linarith
  refine averaged_counting ρ hE hp N h hh s hs hs01 (Cs := C₀ * C₁) (a := i₀ - rate)
    (b := max 0 (β - i₀)) (by positivity) (by linarith) (le_max_left _ _)
    (fun r σ => (lastSite (min r h) h σ : ℝ)) (fun r σ => ?_) fun r hr σ => ?_
  · exact_mod_cast lastSite_le σ (min_le_right r h)
  · have hrh : min r h = r := min_eq_left (Finset.mem_Icc.1 hr).2
    simp only [hrh]
    by_cases hne : (ones σ).Nonempty
    · obtain ⟨G, hist, D, hG, hhist, hD, hpt, hmass⟩ := hyp r hr σ hne
      have h1 := patWeight_le_of_labels P hP ρc hρc ρ hρ hE (fun i : Fin (N / h) => s (r + i * h))
        (fun i => hs _) (fun i ω => hs01 _ ω) σ _ hG hist hhist D _ hD hpt _ hmass
      have h2 := prod_stepBound_le σ (r := r) hh hC₁ hβ hMord hMgap hMinit hne
      have h3 : ENNReal.ofReal (patWeight ρ E (fun i : Fin (N / h) => s (r + i * h)) σ) ≤
          ENNReal.ofReal (C₀ * Real.exp (-(i₀ * lastSite r h σ)) *
            (C₁ * Real.exp (rate * (adjOnes σ * h) +
              β * (lastSite r h σ - adjOnes σ * h)))) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        exact h1.trans (by gcongr)
      have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
      refine h4.trans ?_
      have hg : (adjOnes σ : ℝ) * h ≤ lastSite r h σ := by
        exact_mod_cast adjOnes_mul_le_lastSite σ r hh hne
      rw [mul_mul_mul_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have h5 : (β - i₀) * ((lastSite r h σ : ℝ) - adjOnes σ * h) ≤
          max 0 (β - i₀) * ((lastSite r h σ : ℝ) - adjOnes σ * h) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
      linarith
    · have hpw : patWeight ρ E (fun i : Fin (N / h) => s (r + i * h)) σ ≤ (ρ E).toReal := by
        rw [← sum_patWeight ρ hE (fun i : Fin (N / h) => s (r + i * h)) (fun i => hs _)
          fun i ω => hs01 _ ω]
        exact Finset.single_le_sum
          (f := fun σ => patWeight ρ E (fun i : Fin (N / h) => s (r + i * h)) σ)
          (fun τ _ => patWeight_nonneg ρ _ (fun i ω => hs01 _ ω) τ) (Finset.mem_univ σ)
      have hl : lastSite r h σ = 0 := by simp [lastSite, hne]
      rw [adjOnes_eq_zero_of_ones_eq_empty σ hne, hl]
      simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, neg_zero, add_zero, Real.exp_zero,
        mul_one]
      exact hpw.trans hpC

/-- the mean loss at the parameter `N`: `N⁻¹ ∑_{j ≤ N} ∫_E (1 - s_j^N) dρ`, i.e. `l̄ + r̄` (the
success indicators may depend on `N`, through the integers (8.x) and the first-row grid) -/
noncomputable def meanLossN {X : Type*} [MeasurableSpace X] (ρ : Measure X) (E : Set X)
    (s : ℕ → ℕ → X → ℝ) (N : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 N, ∫ ω in E, (1 - s N j ω) ∂ρ) / N

/-- **The counting data of Lemma 9.7, conditionally on the ergodic label**, at incidence rate `I`,
description rate `R` and slack `γ`: the hypotheses of `averaged_counting_of_labels` with lower
incidence rate `I - γ` and ordinary rate `R + 2γ`, for every `N` (the success indicators `s N j`
may depend on `N`), the choice of `h` after `γ` (`hlog`), and mean losses below the budget along
arbitrarily large `N` (`hbudget`). The edge weights may depend on the label, as in the paper. -/
structure LabelCounting (I R γ : ℝ) where
  /-- the space of sources -/
  X : Type
  [mX : MeasurableSpace X]
  /-- the source measure -/
  ρ : Measure X
  [fin : IsFiniteMeasure ρ]
  /-- the ergodic labels -/
  Ξ : Type
  [mΞ : MeasurableSpace Ξ]
  /-- the law of the labels -/
  P : Measure Ξ
  hP : P Set.univ ≤ 1
  /-- the conditional source measures given the label -/
  ρc : Ξ → Measure X
  hρc : AEMeasurable ρc P
  hρ : ρ = P.bind ρc
  /-- the terminal event -/
  E : Set X
  hE : MeasurableSet E
  hp : 0 < (ρ E).toReal
  /-- the block length -/
  h : ℕ
  hh : 0 < h
  /-- success indicators at the visits, for the parameter `N` -/
  s : ℕ → ℕ → X → ℝ
  hs : ∀ N j, Measurable (s N j)
  hs01 : ∀ N j ω, s N j ω ∈ Set.Icc (0 : ℝ) 1
  /-- the entries of the histories -/
  O : Type
  [cO : Countable O]
  [mO : MeasurableSpace O]
  [sO : MeasurableSingletonClass O]
  β : ℝ
  C₀ : ℝ
  C₁ : ℝ
  hC₀ : 0 < C₀
  hC₁ : 1 ≤ C₁
  hβ : 0 ≤ β
  hpC : (ρ E).toReal ≤ C₀ * C₁
  Minit : ℕ → ENNReal
  Mgap : ℕ → ENNReal
  Mord : ENNReal
  hMord : Mord ≤ ENNReal.ofReal (Real.exp ((R + 2 * γ) * h))
  hMgap : ∀ l, Mgap l ≤ ENNReal.ofReal (Real.exp (β * l))
  hMinit : ∀ l, Minit l ≤ ENNReal.ofReal (C₁ * Real.exp (β * l))
  hyp : ∀ N : ℕ, ∀ r ∈ Finset.Icc 1 h, ∀ σ : Fin (N / h) → Bool, (ones σ).Nonempty →
      ∃ (G : Set X) (hist : X → Fin (ones σ).card → O)
        (D : Ξ → (t : Fin (ones σ).card) → (Fin t → O) → O → ENNReal),
        MeasurableSet G ∧ Measurable hist ∧
        (∀ ζ t pre, ∑' o, D ζ t pre o ≤ stepBound r h σ Minit Mgap Mord t) ∧
        (∀ ζ, ∀ᵐ ω ∂(ρc ζ), ω ∈ E →
          ENNReal.ofReal (∏ i, (if σ i then s N (r + i * h) ω else 1 - s N (r + i * h) ω)) ≤
            G.indicator (fun ω => ∏ t, D ζ t (fun u => hist ω ⟨u, u.2.trans t.2⟩)
              (hist ω t)) ω) ∧
        (∀ᵐ ζ ∂P, ∀ η, ρc ζ (E ∩ G ∩ hist ⁻¹' {η}) ≤
          ENNReal.ofReal (C₀ * Real.exp (-((I - γ) * lastSite r h σ))))
  /-- the order of choices: `h` large after `γ` -/
  hlog : Real.log 2 / h < (I - R - 3 * γ) / 2
  /-- arbitrarily small averaged loss -/
  hbudget : ∃ᶠ N : ℕ in Filter.atTop, meanLossN ρ E s N <
    (ρ E).toReal * (I - R - 3 * γ) / (8 * ((I - R - 3 * γ) + max 0 (β - (I - γ))))

attribute [instance] LabelCounting.mX LabelCounting.fin LabelCounting.mΞ LabelCounting.cO
  LabelCounting.mO LabelCounting.sO

/-- **The counting data cannot exist when the incidence rate exceeds the description rate by more
than `3γ`**: Lemma 9.7 with label-dependent weights (`averaged_counting_of_labels`) and the order
of choices (`averaged_contradiction'`). -/
theorem LabelCounting.false {I R γ : ℝ} (hgap : 3 * γ < I - R) (C : LabelCounting I R γ) :
    False := by
  have hrate : R + 2 * γ < I - γ := by linarith
  have hineq : ∀ N : ℕ, 1 ≤ N →
      (C.ρ C.E).toReal * ((I - R - 3 * γ) * C.h - Real.log 2) * (N / C.h : ℕ) ≤
        2 * ((I - R - 3 * γ) + max 0 (C.β - (I - γ))) * (N * meanLossN C.ρ C.E C.s N) +
          (C.ρ C.E).toReal * Real.log (C.C₀ * C.C₁ *
            Real.exp (((I - R - 3 * γ) + max 0 (C.β - (I - γ))) * C.h) /
              (C.ρ C.E).toReal) := by
    intro N hN
    have h := averaged_counting_of_labels C.P C.hP C.ρc C.hρc C.ρ C.hρ C.hE C.hp N C.h C.hh
      (C.s N) (C.hs N) (C.hs01 N) C.hC₀ C.hC₁ C.hβ hrate C.hpC C.Minit C.Mgap C.Mord C.hMord
      C.hMgap C.hMinit (C.hyp N)
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hN)
    have e1 : I - γ - (R + 2 * γ) = I - R - 3 * γ := by ring
    have hNx : (N : ℝ) * meanLossN C.ρ C.E C.s N =
        ∑ j ∈ Finset.Icc 1 N, ∫ ω in C.E, (1 - C.s N j ω) ∂C.ρ := by
      rw [meanLossN]
      field_simp
    rw [hNx]
    rw [e1] at h
    exact h
  have hx : ∀ N, 0 ≤ meanLossN C.ρ C.E C.s N := by
    intro N
    refine div_nonneg (Finset.sum_nonneg fun j _ => ?_) (Nat.cast_nonneg N)
    exact setIntegral_nonneg C.hE fun ω _ => by linarith [(C.hs01 N j ω).2]
  exact averaged_contradiction' C.hh C.hp (by linarith) (le_max_left _ _) C.hlog
    (meanLossN C.ρ C.E C.s) hx (Filter.eventually_atTop.2 ⟨1, hineq⟩) C.hbudget

/-! ### The ordinary step: Remark 9.5, Lemma 9.4 and Lemma 9.3 -/

section Ordinary

variable {d m : ℕ}

/-- **Remark 9.5 at one candidate.**  `Pᵢ` is an orthonormal frame of the plane `Rᵢ` on which the
Jacobian bound is known, `Pᵢ + Nᵢ = Q G` a frame of the reference plane `R` (graph of `Nᵢ` over
`Rᵢ`, `Q` an orthonormal frame of `R`), `‖A‖ ≤ a`, `‖A⁻¹‖ ≤ b`, `‖Nᵢ‖ ≤ η` and `a b η ≤ 1`
("`e^{2h} u` sufficiently small").  Then `Jac_m(A|_R) ≤ 2^m Jac_m(A|_{Rᵢ})`: "Thus the change of
plane costs only a fixed factor."  (`gramDet_graph_le` and the change of frame.) -/
theorem jac_ref_plane_le (A : Matrix (Fin d) (Fin d) ℝ) (Q Pi Ni : Matrix (Fin d) (Fin m) ℝ)
    (G : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.transpose * Q = 1) (hPi : Pi.transpose * Pi = 1)
    (hPN : Pi.transpose * Ni = 0) {a b η J : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 ≤ η)
    (hA : ∀ v : Fin d → ℝ, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ a ^ 2 * (v ⬝ᵥ v))
    (hAinv : ∀ v : Fin d → ℝ, v ⬝ᵥ v ≤ b ^ 2 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)))
    (hN : ∀ w : Fin m → ℝ, (Ni *ᵥ w) ⬝ᵥ (Ni *ᵥ w) ≤ η ^ 2 * (w ⬝ᵥ w))
    (habη : a * b * η ≤ 1) (hgraph : Pi + Ni = Q * G)
    (hJ : Real.sqrt (gramDet (A * Pi)) ≤ J) :
    Real.sqrt (gramDet (A * Q)) ≤ 2 ^ m * J := by
  obtain ⟨h1, h2⟩ := gramDet_graph_le A Pi Ni hPi hPN ha hb hη hA hAinv hN
  rw [hgraph, ← Matrix.mul_assoc, gramDet_mul_right] at h1
  rw [hgraph, gramDet_mul_right] at h2
  have hQ1 : gramDet Q = 1 := by rw [gramDet, hQ, Matrix.det_one]
  rw [hQ1, mul_one] at h2
  have hpos := gramDet_nonneg (A * Q)
  have hfac : (1 + a * b * η) ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h3 : gramDet (A * Q) ≤ (2 : ℝ) ^ (2 * m) * gramDet (A * Pi) := by
    calc gramDet (A * Q) ≤ G.det ^ 2 * gramDet (A * Q) := le_mul_of_one_le_left hpos h2
      _ ≤ (1 + a * b * η) ^ (2 * m) * gramDet (A * Pi) := h1
      _ ≤ (2 : ℝ) ^ (2 * m) * gramDet (A * Pi) :=
          mul_le_mul_of_nonneg_right hfac (gramDet_nonneg _)
  have hJ0 : 0 ≤ J := (Real.sqrt_nonneg _).trans hJ
  calc Real.sqrt (gramDet (A * Q)) ≤ Real.sqrt ((2 : ℝ) ^ (2 * m) * gramDet (A * Pi)) :=
        Real.sqrt_le_sqrt h3
    _ = 2 ^ m * Real.sqrt (gramDet (A * Pi)) := by
        rw [Real.sqrt_mul (by positivity), pow_mul,
          show ((2 : ℝ) ^ 2) ^ m = (2 ^ m) ^ 2 by rw [← pow_mul, ← pow_mul, mul_comm],
          Real.sqrt_sq (by positivity)]
    _ ≤ 2 ^ m * J := mul_le_mul_of_nonneg_left hJ (by positivity)

/-- **The row-packing inputs at one candidate** (Section 9.2, "The discrete case with `k < 2n`"
and "The first discrete step"), with `L = e^h A` the second-row map, bin scale `ρ_b`, reference
point `b` and orthonormal frame `Q` of the reference plane `R`:
* the inverse bound `‖v‖ ≤ C ‖L v‖` ("On the compact patches `‖e^{-h}A_i‖ + ‖L_i^{-1}‖ ≤ C`");
* the radius bound `‖y - b‖ ≤ C₀ ρ_b` ("Current row membership gives the radius bound in the
  whole patch");
* the forward bound `‖L‖ ≤ C e^{2h}` ("`‖L_i‖ ≤ C e^{2h}`");
* the distance to the plane: `dist(y, b + R) ≤ C₀ ρ_b e^{-4h}` ("Since `y_i ∈ D_i` and `b ∈ R`, this
  also bounds the distance to the packing plane, up to a compact factor");
* the data of Remark 9.5: an orthonormal frame `Pᵢ` of the plane `Rᵢ` where the Jacobian bound
  `Jac_m(A|_{Rᵢ}) ≤ K_J e^{(-λ_J + γ) h}` holds ("Require `Jac(A_i|_{D_i}) ≪ e^{(-Λ+ε)h}` at good
  blocks"; at `k = 2n`: "`Jac_{s+1}(A_i|_{R_i}) ≪ e^{-h}`"), with `R` the graph `Pᵢ + Nᵢ = Q G`
  of a small map (`gap(Rᵢ, R) ≤ u` with `e^{2h} u` small: "The two graph cells give
  `gap(D_i, R) ≪ c D_j + c_r d`"; at `k = 2n`: "`R_i = ℝ y_i + S` has gap `O(e^{-6h})` to `R`")
  and the norm bounds of `A`. -/
def PackRow (ρb C C₀ K lamJ γ h : ℝ) (Q : Matrix (Fin d) (Fin m) ℝ) (b : Fin d → ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℝ) : Prop :=
  (∀ v : Fin d → ℝ, v ⬝ᵥ v ≤ C ^ 2 * (((Real.exp h • A) *ᵥ v) ⬝ᵥ ((Real.exp h • A) *ᵥ v))) ∧
  (y - b) ⬝ᵥ (y - b) ≤ (C₀ * ρb) ^ 2 ∧
  (∀ v : Fin d → ℝ, ((Real.exp h • A) *ᵥ v) ⬝ᵥ ((Real.exp h • A) *ᵥ v) ≤
      (C * Real.exp (2 * h)) ^ 2 * (v ⬝ᵥ v)) ∧
  (∃ w : Fin m → ℝ, (b + Q *ᵥ w - y) ⬝ᵥ (b + Q *ᵥ w - y) ≤ (C₀ * ρb * Real.exp (-(4 * h))) ^ 2) ∧
  ∃ (Pi Ni : Matrix (Fin d) (Fin m) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (an bn η : ℝ),
    Pi.transpose * Pi = 1 ∧ Pi.transpose * Ni = 0 ∧ 0 ≤ an ∧ 0 ≤ bn ∧ 0 ≤ η ∧
    (∀ v : Fin d → ℝ, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ an ^ 2 * (v ⬝ᵥ v)) ∧
    (∀ v : Fin d → ℝ, v ⬝ᵥ v ≤ bn ^ 2 * ((A *ᵥ v) ⬝ᵥ (A *ᵥ v))) ∧
    (∀ w : Fin m → ℝ, (Ni *ᵥ w) ⬝ᵥ (Ni *ᵥ w) ≤ η ^ 2 * (w ⬝ᵥ w)) ∧
    an * bn * η ≤ 1 ∧ Pi + Ni = Q * G ∧
    Real.sqrt (gramDet (A * Pi)) ≤ K * Real.exp ((-lamJ + γ) * h)

/-- **The continuation convention at two candidates** (Convention 7.1, as used in the proof of
Lemma 9.4): if the test sets `{z ∈ b + R : ‖L (z - y)‖ ≤ a₀ ρ_b}` of two candidates share a
point, their matrices agree: "By Convention 7.1 the actual transport at `(x_c, z)` in these fixed
frames is `A_i`.  Thus all indices at `z` have the same matrix `A`." -/
def PackCont (ρb a₀ h : ℝ) (Q : Matrix (Fin d) (Fin m) ℝ) (b : Fin d → ℝ)
    (A A' : Matrix (Fin d) (Fin d) ℝ) (y y' : Fin d → ℝ) : Prop :=
  ∀ w : Fin m → ℝ,
    ((Real.exp h • A) *ᵥ (b + Q *ᵥ w - y)) ⬝ᵥ ((Real.exp h • A) *ᵥ (b + Q *ᵥ w - y)) ≤
      (a₀ * ρb) ^ 2 →
    ((Real.exp h • A') *ᵥ (b + Q *ᵥ w - y')) ⬝ᵥ ((Real.exp h • A') *ᵥ (b + Q *ᵥ w - y')) ≤
      (a₀ * ρb) ^ 2 → Real.exp h • A = Real.exp h • A'

/-- **The discrete matrix count** (Section 9.2, (9.x) `eq:discretecost`): "Remark 9.5 and
Lemma 9.4 give a logarithmic cost for the matrix of at most `(D_* - Λ + ε) h + O(1)`", here with
packing dimension `m` and Jacobian rate `λ_J`: a finite list of candidates with distinct matrices
satisfying the packing inputs has at most `2^d (2(C₀ + C a₀)/a₀)^m 2^m K e^{(m - λ_J + γ) h}`
elements. -/
theorem pack_card_le {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (A : ι → Matrix (Fin d) (Fin d) ℝ) (y : ι → Fin d → ℝ) {ρb a₀ C C₀ K lamJ γ h : ℝ}
    (hρb : 0 < ρb) (ha₀ : 0 < a₀) (ha₀' : 2 * a₀ < 1) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hK : 0 < K)
    (hinj : Set.InjOn A S) (hlate : C * C₀ * Real.exp (-(2 * h)) ≤ a₀ / 2)
    (hdata : ∃ (Q : Matrix (Fin d) (Fin m) ℝ) (b : Fin d → ℝ), Q.transpose * Q = 1 ∧
      (∀ i ∈ S, PackRow ρb C C₀ K lamJ γ h Q b (A i) (y i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, PackCont ρb a₀ h Q b (A i) (A j) (y i) (y j)) :
    (S.card : ℝ) ≤ 2 ^ d * (2 * (C₀ + C * a₀) / a₀) ^ m * (2 ^ m * K) *
      Real.exp (((m : ℝ) - lamJ + γ) * h) := by
  obtain ⟨Q, b, hQ, hrow, hcont⟩ := hdata
  refine MixedCase.mixed_matrix_count S A y Q hQ b (K := 2 ^ m * K) (Λ := lamJ) (ε := γ) hρb ha₀
    ha₀' hC hC₀ (by positivity) ?_ (fun i hi => (hrow i hi).1) (fun i hi => (hrow i hi).2.1)
    (fun i hi => ?_) ?_ (fun i hi j hj => hcont i hi j hj)
  · intro i hi j hj hij e
    apply hij
    apply hinj hi hj
    have e1 := congrArg Prod.fst e
    simp only at e1
    have := congrArg (fun M => (Real.exp h)⁻¹ • M) e1
    simpa [smul_smul, inv_mul_cancel₀ (Real.exp_pos h).ne'] using this
  · -- "`‖L_i (p_i - y_i)‖ ≤ C C₀ ρ_b e^{-2h} ≤ a₀ ρ_b / 2`"
    obtain ⟨w, hw⟩ := (hrow i hi).2.2.2.1
    refine ⟨w, ((hrow i hi).2.2.1 _).trans ?_⟩
    have h0 : 0 ≤ C * Real.exp (2 * h) := mul_nonneg hC (Real.exp_pos _).le
    have h1 : 0 ≤ C₀ * ρb * Real.exp (-(4 * h)) := by positivity
    have e : C * Real.exp (2 * h) * (C₀ * ρb * Real.exp (-(4 * h))) =
        C * C₀ * Real.exp (-(2 * h)) * ρb := by
      have : Real.exp (2 * h) * Real.exp (-(4 * h)) = Real.exp (-(2 * h)) := by
        rw [← Real.exp_add]; ring_nf
      calc C * Real.exp (2 * h) * (C₀ * ρb * Real.exp (-(4 * h)))
          = C * C₀ * (Real.exp (2 * h) * Real.exp (-(4 * h))) * ρb := by ring
        _ = C * C₀ * Real.exp (-(2 * h)) * ρb := by rw [this]
    calc (C * Real.exp (2 * h)) ^ 2 * ((b + Q *ᵥ w - y i) ⬝ᵥ (b + Q *ᵥ w - y i))
        ≤ (C * Real.exp (2 * h)) ^ 2 * (C₀ * ρb * Real.exp (-(4 * h))) ^ 2 :=
          mul_le_mul_of_nonneg_left hw (sq_nonneg _)
      _ = (C * C₀ * Real.exp (-(2 * h)) * ρb) ^ 2 := by rw [← mul_pow, e]
      _ ≤ (a₀ * ρb / 2) ^ 2 := by
          have h2 : 0 ≤ C * C₀ * Real.exp (-(2 * h)) * ρb := by
            rw [← e]; exact mul_nonneg h0 h1
          refine pow_le_pow_left₀ h2 ?_ 2
          calc C * C₀ * Real.exp (-(2 * h)) * ρb ≤ a₀ / 2 * ρb :=
                mul_le_mul_of_nonneg_right hlate hρb.le
            _ = a₀ * ρb / 2 := by ring
  · intro i hi
    obtain ⟨Pi, Ni, G, an, bn, η, hPi, hPN, han, hbn, hη, hA, hAinv, hN, habη, hgr, hJ⟩ :=
      (hrow i hi).2.2.2.2
    have := jac_ref_plane_le (A i) Q Pi Ni G hQ hPi hPN han hbn hη hA hAinv hN habη hgr hJ
    calc Real.sqrt (gramDet (A i * Q)) ≤ 2 ^ m * (K * Real.exp ((-lamJ + γ) * h)) := this
      _ = 2 ^ m * K * Real.exp ((-lamJ + γ) * h) := by ring

/-- the fiber count: a finite set with at most `X` elements in each set on which `φ` is constant
and at most `Y` elements in each set on which `φ` is injective has at most `X Y` elements -/
theorem card_le_of_fibers {ι β : Type*} [DecidableEq ι] [DecidableEq β] (U : Finset ι)
    (φ : ι → β) {X Y : ℝ} (hX0 : 0 ≤ X)
    (hX : ∀ U' ⊆ U, (∀ i ∈ U', ∀ j ∈ U', φ i = φ j) → (U'.card : ℝ) ≤ X)
    (hY : ∀ U' ⊆ U, Set.InjOn φ U' → (U'.card : ℝ) ≤ Y) : (U.card : ℝ) ≤ X * Y := by
  classical
  -- a section of `φ` over its image
  have hsec : ∀ b ∈ U.image φ, ∃ i ∈ U, φ i = b := fun b hb => by
    simpa using Finset.mem_image.1 hb
  choose g hgU hgφ using hsec
  set U₀ := (U.image φ).attach.image fun b => g b.1 b.2 with hU₀
  have hU₀U : U₀ ⊆ U := by
    intro i hi
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hi
    exact hgU _ _
  have hinj : Set.InjOn φ U₀ := by
    intro i hi j hj e
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨b', _, rfl⟩ := Finset.mem_image.1 hj
    rw [hgφ, hgφ] at e
    have : b = b' := Subtype.ext e
    rw [this]
  have hcard₀ : U₀.card = (U.image φ).card := by
    rw [hU₀, Finset.card_image_of_injOn, Finset.card_attach]
    intro b _ b' _ e
    have := congrArg φ e
    simp only [hgφ] at this
    exact Subtype.ext this
  have himg : ((U.image φ).card : ℝ) ≤ Y := by rw [← hcard₀]; exact hY U₀ hU₀U hinj
  -- the fibers
  have hfib : ∀ b ∈ U.image φ, ((U.filter fun i => φ i = b).card : ℝ) ≤ X := fun b _ =>
    hX _ (Finset.filter_subset _ _) fun i hi j hj => by
      rw [(Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hj).2]
  have hsum : (U.card : ℝ) = ∑ b ∈ U.image φ, ((U.filter fun i => φ i = b).card : ℝ) := by
    rw [Finset.card_eq_sum_card_image φ U]
    push_cast
    rfl
  rw [hsum]
  calc ∑ b ∈ U.image φ, ((U.filter fun i => φ i = b).card : ℝ)
      ≤ ∑ _b ∈ U.image φ, X := Finset.sum_le_sum hfib
    _ = (U.image φ).card * X := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Y * X := by
        have hY0 : (0 : ℝ) ≤ (U.image φ).card := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right himg hX0
    _ = X * Y := mul_comm _ _

/-- **The ordinary successor count, through Lemma 9.3.**  `κ` is the common partner distribution
of a message, `CandS` the candidates with that message, `out ω` the outcome of a candidate (its
block matrix and next message), `φ` the matrix of an outcome and `Suc ω` the success set.  If, for
every finite list of candidates with distinct outcomes all succeeding with one partner, at most
`X` of them share a matrix ("For each matrix allowed by the row estimate there are `O(1+h)` next
scale indices.  Lemma 9.6 gives `O(1)` choices of each next graph cell per index") and at most
`Y` have distinct matrices (the row packing count), then the sum over outcomes of the suprema of
the success probabilities is at most `X Y`: "Lemma 9.3 therefore applies with
`M = C (1+h)^q exp((R₀ + ε) h)`". -/
theorem ordinary_tsum_le {X Pt O β : Type*} [MeasurableSpace Pt] (κ : Measure Pt)
    [IsFiniteMeasure κ] (hκ : κ Set.univ ≤ 1) (CandS : Set X) (out : X → O)
    (Suc : X → Set Pt) (hSuc : ∀ ω, MeasurableSet (Suc ω)) (φ : O → β) {Xr Yr : ℝ}
    (hX0 : 0 ≤ Xr) (hY0 : 0 ≤ Yr)
    (hX : ∀ S : Finset X, (∀ ω ∈ S, ω ∈ CandS) → Set.InjOn out S →
      (∀ ω ∈ S, ∀ ω' ∈ S, φ (out ω) = φ (out ω')) →
      ∀ᵐ a ∂κ, (∀ ω ∈ S, a ∈ Suc ω) → (S.card : ℝ) ≤ Xr)
    (hY : ∀ S : Finset X, (∀ ω ∈ S, ω ∈ CandS) → Set.InjOn (fun ω => φ (out ω)) S →
      ∀ᵐ a ∂κ, (∀ ω ∈ S, a ∈ Suc ω) → (S.card : ℝ) ≤ Yr) :
    ∑' o, ⨆ c : {ω // ω ∈ CandS ∧ out ω = o}, κ (Suc c.1) ≤ ENNReal.ofReal (Xr * Yr) := by
  classical
  have hw := weighted_count κ (Cand := fun o => {ω // ω ∈ CandS ∧ out ω = o})
    (fun o c => Suc c.1) (fun o c => hSuc _) ⌊Xr * Yr⌋₊ ?_
  · refine hw.trans ?_
    calc (⌊Xr * Yr⌋₊ : ENNReal) * κ Set.univ ≤ (⌊Xr * Yr⌋₊ : ENNReal) * 1 := by gcongr
      _ = ENNReal.ofReal (⌊Xr * Yr⌋₊ : ℝ) := by rw [mul_one, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (Xr * Yr) :=
          ENNReal.ofReal_le_ofReal (Nat.floor_le (mul_nonneg hX0 hY0))
  intro J c
  set cand : J → X := fun o => (c o).1 with hcand
  have hcout : ∀ o, out (cand o) = o.1 := fun o => (c o).2.2
  have hcinj : Function.Injective cand := fun o o' e => by
    have := congrArg out e
    rw [hcout, hcout] at this
    exact Subtype.ext this
  have hcC : ∀ o, cand o ∈ CandS := fun o => (c o).2.1
  have hcardU : ∀ U : Finset J, (U.image cand).card = U.card := fun U =>
    Finset.card_image_of_injective U hcinj
  have hae : ∀ᵐ a ∂κ, ∀ U : Finset J,
      ((∀ o ∈ U, ∀ o' ∈ U, φ o.1 = φ o'.1) → (∀ ω ∈ U.image cand, a ∈ Suc ω) →
        ((U.image cand).card : ℝ) ≤ Xr) ∧
      (Set.InjOn (fun o : J => φ o.1) U → (∀ ω ∈ U.image cand, a ∈ Suc ω) →
        ((U.image cand).card : ℝ) ≤ Yr) := by
    rw [ae_all_iff]
    intro U
    have hmem : ∀ ω ∈ U.image cand, ω ∈ CandS := fun ω hω => by
      obtain ⟨o, _, rfl⟩ := Finset.mem_image.1 hω
      exact hcC o
    have hinjout : Set.InjOn out (U.image cand : Set X) := by
      intro ω hω ω' hω' e
      obtain ⟨o, _, rfl⟩ := Finset.mem_image.1 hω
      obtain ⟨o', _, rfl⟩ := Finset.mem_image.1 hω'
      rw [hcout, hcout] at e
      rw [Subtype.ext e]
    have h1 : ∀ᵐ a ∂κ, (∀ o ∈ U, ∀ o' ∈ U, φ o.1 = φ o'.1) → (∀ ω ∈ U.image cand, a ∈ Suc ω) →
        ((U.image cand).card : ℝ) ≤ Xr := by
      by_cases hc : ∀ o ∈ U, ∀ o' ∈ U, φ o.1 = φ o'.1
      · refine (hX _ hmem hinjout ?_).mono fun a ha _ => ha
        intro ω hω ω' hω'
        obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hω
        obtain ⟨o', ho', rfl⟩ := Finset.mem_image.1 hω'
        rw [hcout, hcout]
        exact hc o ho o' ho'
      · exact Filter.Eventually.of_forall fun a h => absurd h hc
    have h2 : ∀ᵐ a ∂κ, Set.InjOn (fun o : J => φ o.1) U →
        (∀ ω ∈ U.image cand, a ∈ Suc ω) → ((U.image cand).card : ℝ) ≤ Yr := by
      by_cases hc : Set.InjOn (fun o : J => φ o.1) U
      · refine (hY _ hmem ?_).mono fun a ha _ => ha
        intro ω hω ω' hω' e
        obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hω
        obtain ⟨o', ho', rfl⟩ := Finset.mem_image.1 hω'
        simp only [hcout] at e
        rw [hc ho ho' e]
      · exact Filter.Eventually.of_forall fun a h => absurd h hc
    filter_upwards [h1, h2] with a ha1 ha2
    exact ⟨ha1, ha2⟩
  filter_upwards [hae] with a ha
  set Ua := Finset.univ.filter fun o : J => a ∈ Suc (cand o) with hUa
  have hset : {o : J | a ∈ Suc (c o).1} = (Ua : Set J) := by
    ext o
    simp [hUa, hcand]
  rw [hset, Set.encard_coe_eq_coe_finsetCard]
  have hsuc : ∀ U' ⊆ Ua, ∀ ω ∈ U'.image cand, a ∈ Suc ω := fun U' hU' ω hω => by
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hω
    exact (Finset.mem_filter.1 (hU' ho)).2
  have hcard : (Ua.card : ℝ) ≤ Xr * Yr := by
    refine card_le_of_fibers Ua (fun o : J => φ o.1) hX0 (fun U' hU' hc => ?_)
      (fun U' hU' hc => ?_)
    · rw [← hcardU]
      exact (ha U').1 hc (hsuc U' hU')
    · rw [← hcardU]
      exact (ha U').2 hc (hsuc U' hU')
  have : Ua.card ≤ ⌊Xr * Yr⌋₊ := Nat.le_floor hcard
  exact_mod_cast this

end Ordinary

/-! ### Bookkeeping on the ones of a pattern -/

section Sites

variable {L : ℕ} (σ : Fin L → Bool)

/-- the site (index) of the `t`-th one for offset `r` and step `h` -/
def oneSite (r h : ℕ) (t : Fin (ones σ).card) : ℕ := r + (onePos σ t : ℕ) * h

/-- the previous one -/
def prv {k : ℕ} (t : Fin k) : Fin k := ⟨t - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩

lemma onePos_prv_lt {t : Fin (ones σ).card} (ht : (t : ℕ) ≠ 0) :
    (onePos σ (prv t) : ℕ) < onePos σ t :=
  (onePos σ).strictMono (Fin.lt_def.2 (by simp only [prv]; omega))

/-- the step reaching the `t`-th one starts at the previous one -/
lemma oneSite_eq_add {r h : ℕ} {t : Fin (ones σ).card} (ht : (t : ℕ) ≠ 0) :
    oneSite σ r h t = oneSite σ r h (prv t) + stepLen r h σ t := by
  have hlt := onePos_prv_lt σ ht
  simp only [oneSite, stepLen, ht, ↓reduceIte, prv] at hlt ⊢
  rw [Nat.sub_mul]
  have : (onePos σ ⟨t - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩ : ℕ) * h ≤
      (onePos σ t : ℕ) * h := Nat.mul_le_mul_right h hlt.le
  omega

/-- the initialization reaches the first one from the origin -/
lemma stepLen_zero {r h : ℕ} {t : Fin (ones σ).card} (ht : (t : ℕ) = 0) :
    stepLen r h σ t = oneSite σ r h t := by
  simp [stepLen, oneSite, ht]

/-- a step which is neither the initialization nor ordinary is a gap of length `> h` -/
lemma lt_stepLen {r h : ℕ} (hh : 0 < h) {t : Fin (ones σ).card} (ht : (t : ℕ) ≠ 0)
    (hne : stepLen r h σ t ≠ h) : h < stepLen r h σ t := by
  have hlt := onePos_prv_lt σ ht
  simp only [stepLen, ht, ↓reduceIte, prv] at hlt hne ⊢
  obtain ⟨e, he⟩ : ∃ e, (onePos σ t : ℕ) - (onePos σ ⟨t - 1, lt_of_le_of_lt (Nat.sub_le _ _)
      t.2⟩ : ℕ) = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hlt)).symm⟩
  rw [he] at hne ⊢
  rcases e with _ | e
  · simp at hne
  · nlinarith

/-- the last one is at the last site -/
lemma oneSite_last {r h : ℕ} (hne : (ones σ).Nonempty) :
    oneSite σ r h ⟨(ones σ).card - 1, Nat.sub_lt (Finset.card_pos.2 hne) one_pos⟩ =
      lastSite r h σ := by
  have hk : 0 < (ones σ).card := Finset.card_pos.2 hne
  have hlast : (ones σ).orderEmbOfFin rfl ⟨(ones σ).card - 1, Nat.sub_lt hk (Nat.succ_pos 0)⟩ =
      (ones σ).max' hne := Finset.orderEmbOfFin_last rfl hk
  simp only [oneSite, lastSite, hne, ↓reduceDIte, onePos, hlast]

/-- **"Each site is used at most once"**: for a set `T` of steps other than the initialization,
the integrand of the pattern is at most the product of the success indicators at the starting
sites of the steps in `T` (all factors are in `[0, 1]`, and distinct steps start at distinct
ones). -/
lemma integrand_le_prod_starts (x : Fin L → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (T : Finset (Fin (ones σ).card)) (hT : ∀ t ∈ T, (t : ℕ) ≠ 0) :
    ∏ i, (if σ i then x i else 1 - x i) ≤ ∏ t ∈ T, x (onePos σ (prv t)) := by
  classical
  have hfac : ∀ i, (if σ i then x i else 1 - x i) ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    have := hx i
    split_ifs
    · exact this
    · exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have hinj : Set.InjOn (fun t => onePos σ (prv t)) T := by
    intro t ht t' ht' e
    have e1 := (onePos σ).injective e
    have e2 := congrArg Fin.val e1
    simp only [prv] at e2
    have := hT t ht
    have := hT t' ht'
    exact Fin.ext (by omega)
  set Img := T.image fun t => onePos σ (prv t) with hImg
  have hsub : Img ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_sdiff hsub]
  have h1 : ∏ i ∈ Finset.univ \ Img, (if σ i then x i else 1 - x i) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => (hfac i).1) fun i _ => (hfac i).2
  have h2 : ∏ i ∈ Img, (if σ i then x i else 1 - x i) = ∏ t ∈ T, x (onePos σ (prv t)) := by
    rw [hImg, Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp [apply_onePos σ (prv t)]
  have h3 : 0 ≤ ∏ i ∈ Img, (if σ i then x i else 1 - x i) :=
    Finset.prod_nonneg fun i _ => (hfac i).1
  calc (∏ i ∈ Finset.univ \ Img, (if σ i then x i else 1 - x i)) *
        ∏ i ∈ Img, (if σ i then x i else 1 - x i)
      ≤ 1 * ∏ i ∈ Img, (if σ i then x i else 1 - x i) := mul_le_mul_of_nonneg_right h1 h3
    _ = ∏ t ∈ T, x (onePos σ (prv t)) := by rw [one_mul, h2]

end Sites

/-! ### The matching experiment of the discrete case -/

/-- **The constants of the discrete experiment, fixed before the block length `h`** ("Only the
charts, frame bounds and coarse partition enter the per-step constant `C`").  `d`: dimension of the
second-row space; `m`: dimension of the packing plane (`D_*` for `k < 2n`, `s + 1` for `k = 2n`);
`B`, `q`: the dimensional gap/initialization rate and polynomial degree ("One can increase `B, q`
using dimension alone"); `ρb, a₀, C, C₀`: the bin scale and the packing constants of Lemma 9.4;
`KJ`: the constant in the Jacobian bound on the planes `Rᵢ`; `Crest`: the constant in the count of
next messages per matrix; `Cinc`: the incidence constant of Lemma 9.2; `Cgap`: the constant of
the gap count.  (The initialization constant `C_*` may depend on the fine choices made after `h`;
it is a field of `DiscreteExperiment`.) -/
structure DiscreteConstants where
  d : ℕ
  m : ℕ
  B : ℝ
  q : ℕ
  ρb : ℝ
  a₀ : ℝ
  C : ℝ
  C₀ : ℝ
  KJ : ℝ
  Crest : ℝ
  Cinc : ℝ
  Cgap : ℝ
  hB : 0 ≤ B
  hρb : 0 < ρb
  ha₀ : 0 < a₀
  ha₀' : 2 * a₀ < 1
  hC : 0 ≤ C
  hC₀ : 0 ≤ C₀
  hKJ : 0 < KJ
  hCrest : 0 ≤ Crest
  hCinc : 0 < Cinc

/-- the constant of the discrete matrix count (`pack_card_le`) -/
noncomputable def DiscreteConstants.Kpack (K : DiscreteConstants) : ℝ :=
  2 ^ K.d * (2 * (K.C₀ + K.C * K.a₀) / K.a₀) ^ K.m * (2 ^ K.m * K.KJ)

lemma DiscreteConstants.Kpack_nonneg (K : DiscreteConstants) : 0 ≤ K.Kpack := by
  have h1 : 0 ≤ 2 * (K.C₀ + K.C * K.a₀) / K.a₀ :=
    div_nonneg (mul_nonneg zero_le_two (add_nonneg K.hC₀ (mul_nonneg K.hC K.ha₀.le))) K.ha₀.le
  unfold DiscreteConstants.Kpack
  have := K.hKJ
  positivity

/-- **The matching experiment of the discrete case at block length `h`** (Sections 8–9 of the
paper), with the objects the paper counts and, as fields, only (D) definitions of the objects,
conclusions of earlier statements in the form of the Lean theorems that prove them, and (G)
geometric inputs.  Parameters: the constants `K` (fixed before `h`), the incidence rate `I`, the
Jacobian rate `lamJ` on the planes `Rᵢ` (`Λ` for `k < 2n`, `1` for `k = 2n`), the slack `γ`, the
mass `p₀` of the terminal event and the loss budget `bud`. -/
structure DiscreteExperiment (K : DiscreteConstants) (I lamJ γ p₀ bud : ℝ) (h : ℕ) where
  /-- (D) the sources (terminal samples with their backward trajectories, Definition 9.1(a)) -/
  X : Type
  [mX : MeasurableSpace X]
  /-- (D) "the original terminal probability measure `ρ`" -/
  ρ : Measure X
  [fin : IsFiniteMeasure ρ]
  /-- (D) the exact ergodic labels and their law: "Condition on one original ergodic label" -/
  Ξ : Type
  [mΞ : MeasurableSpace Ξ]
  P : Measure Ξ
  hP : P Set.univ ≤ 1
  /-- (D) the conditional source (sub)probability measures given the label, `ρ = ∫ ρc ζ dP` -/
  ρc : Ξ → Measure X
  hρc : AEMeasurable ρc P
  hρ : ρ = P.bind ρc
  /-- (D) the sources carrying the label `ζ`; `ρc ζ` lives on them -/
  Lab : Ξ → Set X
  hLab : ∀ ζ, ∀ᵐ ω ∂(ρc ζ), ω ∈ Lab ζ
  /-- (D) "Fix a terminal event `E` of positive mass `p₀` in one terminal chart" -/
  E : Set X
  hE : MeasurableSet E
  hpE : (ρ E).toReal = p₀
  /-- (D) `s N j` = "the pre-draw retention probability times `q_j^suc`, set to zero on excluded
  sources" (at the parameter `N`) -/
  s : ℕ → ℕ → X → ℝ
  hs : ∀ N j, Measurable (s N j)
  hs01 : ∀ N j ω, s N j ω ∈ Set.Icc (0 : ℝ) 1
  /-- (D) the retained visits at index `j` (Definition 9.1(b): "a hit in a selected patch
  satisfying the source restrictions"); `s` vanishes off them -/
  Ret : ℕ → ℕ → Set X
  hRet : ∀ N j, MeasurableSet (Ret N j)
  hsRet : ∀ N j ω, 0 < s N j ω → ω ∈ Ret N j
  /-- (D) messages (Definition 9.1(c)), outcomes (Definition 9.1(e)) and return matrices; `𝒯`
  is the countable deck group of transport matrices in the fixed charts -/
  Msg : Type
  O : Type
  [cO : Countable O]
  [mO : MeasurableSpace O]
  [sO : MeasurableSingletonClass O]
  𝒯 : Type
  [cT : Countable 𝒯]
  [mT : MeasurableSpace 𝒯]
  [sT : MeasurableSingletonClass 𝒯]
  [mulT : Mul 𝒯]
  /-- (D) the message at a visit -/
  msg : ℕ → ℕ → X → Msg
  /-- (D) the outcome from the visit `j` to the visit `j'`: "the ordered pair of the exact
  intervening flat matrix and the next message" -/
  out : ℕ → ℕ → ℕ → X → O
  /-- (D) the initialization at a first visit of index `l`: "send the initial cells outright and
  subdivide the two terminal rows at scale `O(e^{-2l})` to specify the first matrix" -/
  init : ℕ → ℕ → X → O
  /-- (D) the message and the matrix recorded in an outcome -/
  msgOf : O → Msg
  mat : O → 𝒯
  /-- (D) the transport matrix from time `-j` to time zero -/
  retMat : ℕ → X → 𝒯
  hout : ∀ N j j', Measurable (out N j j')
  hinit : ∀ N j, Measurable (init N j)
  hretm : ∀ j, Measurable (retMat j)
  /-- (D) the outcome records the next message -/
  hmsg_out : ∀ N j j', ∀ ω ∈ Ret N j ∩ Ret N j', msg N j' ω = msgOf (out N j j' ω)
  hmsg_init : ∀ N j, ∀ ω ∈ Ret N j, msg N j ω = msgOf (init N j ω)
  /-- (D) the initialization specifies the first return matrix -/
  hret_init : ∀ N j, ∀ ω ∈ Ret N j, retMat j ω = mat (init N j ω)
  /-- (G) "Matrix composition fixes the last return matrix": transport from `-j'` to `0` is the
  transport from `-j` to `0` composed with the intervening flat matrix -/
  hret_out : ∀ N j j', ∀ ω ∈ Ret N j ∩ Ret N j', retMat j' ω = retMat j ω * mat (out N j j' ω)
  /-- (D) the partner labels, the common kernel of a message at a fixed label ("For fixed times
  and patches the message therefore specifies a single partner distribution whenever the original
  label is fixed") and the success sets (Definition 9.1(d)) -/
  Pt : Type
  [mPt : MeasurableSpace Pt]
  κ : ℕ → Ξ → ℕ → Msg → Measure Pt
  [κfin : ∀ N ζ j m, IsFiniteMeasure (κ N ζ j m)]
  hκ : ∀ N ζ j m, κ N ζ j m Set.univ ≤ 1
  Suc : ℕ → ℕ → X → Set Pt
  hSuc : ∀ N j ω, MeasurableSet (Suc N j ω)
  /-- (D) `s ≤ q_j^suc`, the probability of the success set "computed with the prescribed kernel
  for that candidate's message" -/
  hs_le : ∀ N ζ j, ∀ ω ∈ Lab ζ, ENNReal.ofReal (s N j ω) ≤ κ N ζ j (msg N j ω) (Suc N j ω)
  /-- **Lemma 9.2** (`incidence_ae`, with `q ζ T j` the conditional mass of the retained hits at
  `j` with return matrix `T`): "the conditional mass of each prescribed matrix from time `-j` to
  time zero is `O(exp(-(D_* + Λ - ε) j))` for almost every ergodic label.  The bound holds
  simultaneously for all such matrices and integer times." (`I = D_* + Λ`, `ε = γ`) -/
  hinc : ∀ N, ∀ᵐ ζ ∂P, ∀ (T : 𝒯) (j : ℕ),
    ρc ζ (Ret N j ∩ retMat j ⁻¹' {T}) ≤ ENNReal.ofReal (K.Cinc * Real.exp (-((I - γ) * j)))
  /-- +(G) **gaps** ("Gaps and parameters": Lemma 9.4 with `R = V`, `l` in place of `h`, and the
  plane-cell counts): "Across a gap of length `l > h`, the unweighted number of outcomes is at most
  `C (1+l)^q e^{B l}`" (for the current message, at a fixed label) -/
  hgapc : ∀ N ζ j l m, h < l →
    {o | ∃ ω ∈ Lab ζ ∩ Ret N j ∩ Ret N (j + l), msg N j ω = m ∧ out N j (j + l) ω = o}.encard ≤
      ENNReal.ofReal (K.Cgap * (1 + l) ^ K.q * Real.exp (K.B * l))
  /-- +(G) **initialization**: "For initialization at index `l` the corresponding bound is
  `C_* (1+l)^q e^{B l}`" ("This costs the same linear rate, plus a fixed parameter cost once");
  "Only `C_*` may depend on the eventual fine widths, and it must be independent of `N`" -/
  Cinit : ℝ
  hinitc : ∀ N ζ l,
    {o | ∃ ω ∈ Lab ζ ∩ Ret N l, init N l ω = o}.encard ≤
      ENNReal.ofReal (Cinit * (1 + l) ^ K.q * Real.exp (K.B * l))
  /-- (D) the block matrix of an outcome and the second row at a visit -/
  A : O → Matrix (Fin K.d) (Fin K.d) ℝ
  y : ℕ → ℕ → X → Fin K.d → ℝ
  /-- **Lemma 9.6** + (G) smooth graph coordinates ("Successor planes", "Ordinary successor
  count"): for a fixed partner and a fixed block matrix, "For each matrix allowed by the row
  estimate there are `O(1+h)` next scale indices.  Lemma 9.6 gives `O(1)` choices of each next
  graph cell per index.  The fixed coarse first-row partition contributes a constant." -/
  hrest : ∀ N ζ j m (S : Finset X),
    (∀ ω ∈ S, ω ∈ Lab ζ ∩ Ret N j ∩ Ret N (j + h) ∧ msg N j ω = m) →
    Set.InjOn (out N j (j + h)) S →
    (∀ ω ∈ S, ∀ ω' ∈ S, A (out N j (j + h) ω) = A (out N j (j + h) ω')) →
    ∀ᵐ a ∂(κ N ζ j m), (∀ ω ∈ S, a ∈ Suc N j ω) → (S.card : ℝ) ≤ K.Crest * (1 + h)
  /-- (G) + (Lemma 8.8, the forecasts, through success) **the row-packing inputs** for a finite
  list of candidates with distinct matrices, all successful with one partner ("Consider a finite
  list of candidates successful with this partner"): a common reference plane and point, the inputs
  `PackRow` at each candidate and the continuation convention `PackCont` ("Set `ρ_b = 1` and choose
  one source as reference, with `b = y_0` and `R = D_0`") -/
  hpack : ∀ N ζ j m (S : Finset X),
    (∀ ω ∈ S, ω ∈ Lab ζ ∩ Ret N j ∩ Ret N (j + h) ∧ msg N j ω = m) →
    Set.InjOn (fun ω => A (out N j (j + h) ω)) S →
    ∀ᵐ a ∂(κ N ζ j m), (∀ ω ∈ S, a ∈ Suc N j ω) →
      ∃ (Q : Matrix (Fin K.d) (Fin K.m) ℝ) (b : Fin K.d → ℝ), Q.transpose * Q = 1 ∧
        (∀ ω ∈ S, PackRow K.ρb K.C K.C₀ K.KJ lamJ γ h Q b (A (out N j (j + h) ω))
          (y N j ω)) ∧
        ∀ ω ∈ S, ∀ ω' ∈ S, PackCont K.ρb K.a₀ h Q b (A (out N j (j + h) ω))
          (A (out N j (j + h) ω')) (y N j ω) (y N j ω')
  /-- (Lemma 8.8, Remark 8.6, Lemma 8.5 and Convention 8.x "small averaged loss") + (G: the compact
  restrictions) **the averaged loss**: "Choose the compact bounds and coarse patches to meet their
  share of this budget … Choose the forecasts in Lemma 8.8 to the tolerances required by this `h`,
  and finally take `N` large." -/
  hbudget : ∃ᶠ N : ℕ in Filter.atTop, meanLossN ρ E s N < bud

attribute [instance] DiscreteExperiment.mX DiscreteExperiment.fin DiscreteExperiment.mΞ
  DiscreteExperiment.cO DiscreteExperiment.mO DiscreteExperiment.sO DiscreteExperiment.cT
  DiscreteExperiment.mT DiscreteExperiment.sT DiscreteExperiment.mulT DiscreteExperiment.mPt
  DiscreteExperiment.κfin

/-! ### Rates of the counts -/

/-- a count `c (1+l)^q e^{B l}` with `c ≤ e^{γ l}` is at most `e^{(B + q + γ) l}` ("Take `h` so
large that `C (1+l)^q ≤ e^{γ l}` for `l ≥ h`"; the factor `(1+l)^q ≤ e^{q l}` only increases `B` by
a dimensional constant: "One can increase `B, q` using dimension alone") -/
lemma count_rate_le {c B γ l : ℝ} (q : ℕ) (hl : 0 ≤ l) (hc : c ≤ Real.exp (γ * l)) :
    c * (1 + l) ^ q * Real.exp (B * l) ≤ Real.exp ((B + q + γ) * l) := by
  have h1 : (1 + l) ^ q ≤ Real.exp (q * l) := by
    rw [← Real.exp_one_rpow, ← Real.rpow_natCast]
    calc (1 + l) ^ (q : ℝ) ≤ (Real.exp l) ^ (q : ℝ) :=
          Real.rpow_le_rpow (by linarith) (by linarith [Real.add_one_le_exp l]) (Nat.cast_nonneg q)
      _ = Real.exp 1 ^ ((q : ℝ) * l) := by
          rw [← Real.exp_one_rpow, ← Real.rpow_mul (Real.exp_pos 1).le, mul_comm]
  have h0 : 0 ≤ (1 + l) ^ q := by positivity
  calc c * (1 + l) ^ q * Real.exp (B * l)
      ≤ Real.exp (γ * l) * Real.exp (q * l) * Real.exp (B * l) := by
        gcongr
    _ = Real.exp ((B + q + γ) * l) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf

namespace DiscreteExperiment

open Classical

variable {K : DiscreteConstants} {I lamJ γ p₀ bud : ℝ} {h : ℕ}
  (Z : DiscreteExperiment K I lamJ γ p₀ bud h)

/-- the candidates at a visit `j` with message `m` at the label `ζ`, retained at `j` and `j + h` -/
def CandSet (N : ℕ) (ζ : Z.Ξ) (j : ℕ) (m : Z.Msg) : Set Z.X :=
  {ω | ω ∈ Z.Lab ζ ∩ Z.Ret N j ∩ Z.Ret N (j + h) ∧ Z.msg N j ω = m}

/-- the weight `d_o` of an ordinary edge: "let `d_o` be the supremum of `q_j^suc` over its
candidates" (at a fixed label and message) -/
noncomputable def dOrd (N : ℕ) (ζ : Z.Ξ) (j : ℕ) (m : Z.Msg) (o : Z.O) : ENNReal :=
  ⨆ c : {ω // ω ∈ Z.CandSet N ζ j m ∧ Z.out N j (j + h) ω = o}, Z.κ N ζ j m (Z.Suc N j c.1)

/-- the realized outcomes across a gap -/
def GapSet (N : ℕ) (ζ : Z.Ξ) (j l : ℕ) (m : Z.Msg) : Set Z.O :=
  {o | ∃ ω ∈ Z.Lab ζ ∩ Z.Ret N j ∩ Z.Ret N (j + l), Z.msg N j ω = m ∧ Z.out N j (j + l) ω = o}

/-- the realized initializations -/
def InitSet (N : ℕ) (ζ : Z.Ξ) (l : ℕ) : Set Z.O :=
  {o | ∃ ω ∈ Z.Lab ζ ∩ Z.Ret N l, Z.init N l ω = o}

/-- **the ordinary successor count** (Lemma 9.3 with the row packing count of `pack_card_le` and
the count `hrest` of next messages per matrix) -/
theorem tsum_dOrd_le (hlate : K.C * K.C₀ * Real.exp (-(2 * (h : ℝ))) ≤ K.a₀ / 2) (N : ℕ)
    (ζ : Z.Ξ) (j : ℕ) (m : Z.Msg) :
    ∑' o, Z.dOrd N ζ j m o ≤ ENNReal.ofReal (K.Crest * (1 + h) *
      (K.Kpack * Real.exp (((K.m : ℝ) - lamJ + γ) * h))) := by
  refine ordinary_tsum_le (Z.κ N ζ j m) (Z.hκ N ζ j m) (Z.CandSet N ζ j m) (Z.out N j (j + h))
    (Z.Suc N j) (Z.hSuc N j) Z.A (by have := K.hCrest; positivity)
    (mul_nonneg K.Kpack_nonneg (Real.exp_pos _).le) (fun S hS hinj hc => ?_) fun S hS hinj => ?_
  · exact Z.hrest N ζ j m S hS hinj hc
  · filter_upwards [Z.hpack N ζ j m S hS hinj] with a ha hsuc
    have := pack_card_le (m := K.m) S (fun ω => Z.A (Z.out N j (j + h) ω)) (Z.y N j)
      (h := (h : ℝ)) K.hρb K.ha₀ K.ha₀' K.hC K.hC₀ K.hKJ hinj hlate (ha hsuc)
    unfold DiscreteConstants.Kpack
    exact this

/-- the histories of a pattern: at the `t`-th one, the outcome reaching it (the initialization
for `t = 0`) and the return matrix there ("Partition the positive integrand by the histories of
messages and intervening matrices at the ones, including the initial matrix") -/
noncomputable def hist (N r : ℕ) {L : ℕ} (σ : Fin L → Bool) (ω : Z.X) (t : Fin (ones σ).card) :
    Z.O × Z.𝒯 :=
  (if (t : ℕ) = 0 then Z.init N (oneSite σ r h t) ω
    else Z.out N (oneSite σ r h (prv t)) (oneSite σ r h t) ω, Z.retMat (oneSite σ r h t) ω)

/-- the edge weights at the label `ζ`: the realized initializations (unit weights), the
weights `d_o` on ordinary edges, the realized outcomes across gaps (unit weights); a weight is
zero unless the matrix entry is the composition of the previous one with the outcome's matrix -/
noncomputable def Dw (N r : ℕ) {L : ℕ} (σ : Fin L → Bool) (ζ : Z.Ξ) (t : Fin (ones σ).card)
    (pre : Fin t → Z.O × Z.𝒯) (p : Z.O × Z.𝒯) : ENNReal :=
  if ht : (t : ℕ) = 0 then
    (if p.2 = Z.mat p.1 then (Z.InitSet N ζ (oneSite σ r h t)).indicator 1 p.1 else 0)
  else
    if p.2 = (pre ⟨t - 1, Nat.sub_lt (Nat.pos_of_ne_zero ht) one_pos⟩).2 * Z.mat p.1 then
      (if stepLen r h σ t = h then
        Z.dOrd N ζ (oneSite σ r h (prv t))
          (Z.msgOf (pre ⟨t - 1, Nat.sub_lt (Nat.pos_of_ne_zero ht) one_pos⟩).1) p.1
      else (Z.GapSet N ζ (oneSite σ r h (prv t)) (stepLen r h σ t)
          (Z.msgOf (pre ⟨t - 1, Nat.sub_lt (Nat.pos_of_ne_zero ht) one_pos⟩).1)).indicator 1 p.1)
    else 0

lemma tsum_fst {α β : Type*} (g : α → β) (v : α → ENNReal) :
    ∑' p : α × β, (if p.2 = g p.1 then v p.1 else 0) = ∑' a, v a := by
  rw [tsum_prod']
  exact tsum_congr fun a => tsum_ite_eq (g a) (fun _ => v a)

lemma tsum_indicator_one {α : Type*} (S : Set α) :
    ∑' a, S.indicator (1 : α → ENNReal) a = S.encard := by
  rw [← tsum_subtype S (1 : α → ENNReal)]
  exact ENNReal.tsum_set_one S

/-- the gap and initialization rate `β = B + q + γ` -/
noncomputable def βr : ℝ := K.B + K.q + γ

/-- the step bounds of Lemma 9.7 (ii)–(iii) in the form of `stepBound` -/
noncomputable def Minit (Ci : ℝ) (l : ℕ) : ENNReal :=
  ENNReal.ofReal (max 1 Ci * Real.exp (βr (K := K) (γ := γ) * l))

noncomputable def Mgap (l : ℕ) : ENNReal := ENNReal.ofReal (Real.exp (βr (K := K) (γ := γ) * l))

noncomputable def Mord : ENNReal :=
  ENNReal.ofReal (K.Crest * (1 + h) * (K.Kpack * Real.exp (((K.m : ℝ) - lamJ + γ) * h)))

/-- **the outgoing weights at each node sum to at most the step bound**: "At each node, restricting
to the given prefix only removes candidates.  Outgoing weights sum to at most the ordinary bound,
or the gap bound with unit weights.  Initialization has the stated separate cost." -/
theorem tsum_Dw_le (hh : 0 < h) (hγ : 0 ≤ γ) (hgapC : K.Cgap ≤ Real.exp (γ * h))
    (hlate : K.C * K.C₀ * Real.exp (-(2 * (h : ℝ))) ≤ K.a₀ / 2)
    (N r : ℕ) {L : ℕ} (σ : Fin L → Bool) (ζ : Z.Ξ) (t : Fin (ones σ).card)
    (pre : Fin t → Z.O × Z.𝒯) :
    ∑' p, Z.Dw N r σ ζ t pre p ≤
      stepBound r h σ (Minit (K := K) (γ := γ) Z.Cinit) (Mgap (K := K) (γ := γ))
        (Mord (K := K) (lamJ := lamJ) (γ := γ) (h := h)) t := by
  by_cases ht : (t : ℕ) = 0
  · have e : ∑' p, Z.Dw N r σ ζ t pre p =
        ∑' o, (Z.InitSet N ζ (oneSite σ r h t)).indicator (1 : Z.O → ENNReal) o := by
      unfold Dw
      simp only [ht, ↓reduceDIte]
      exact tsum_fst Z.mat _
    rw [e, tsum_indicator_one]
    simp only [stepBound, ht, ↓reduceIte, stepLen_zero σ ht]
    refine (Z.hinitc N ζ (oneSite σ r h t)).trans (ENNReal.ofReal_le_ofReal ?_)
    set l : ℝ := ((oneSite σ r h t : ℕ) : ℝ)
    have hl : 0 ≤ l := Nat.cast_nonneg _
    have h1 := count_rate_le (c := 1) (B := K.B) (γ := γ) K.q hl
      (by rw [Real.one_le_exp_iff]; positivity)
    have h2 : Z.Cinit * (1 + l) ^ K.q * Real.exp (K.B * l) ≤
        max 1 Z.Cinit * ((1 + l) ^ K.q * Real.exp (K.B * l)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one (le_max_left _ _)))
    unfold βr
    simpa using h1
  · obtain ⟨q, hq⟩ : ∃ q, q = pre ⟨t - 1, Nat.sub_lt (Nat.pos_of_ne_zero ht) one_pos⟩ :=
      ⟨_, rfl⟩
    have e1 : ∀ p, Z.Dw N r σ ζ t pre p = if p.2 = q.2 * Z.mat p.1 then
        (if stepLen r h σ t = h then
          Z.dOrd N ζ (oneSite σ r h (prv t)) (Z.msgOf q.1) p.1
          else (Z.GapSet N ζ (oneSite σ r h (prv t)) (stepLen r h σ t)
            (Z.msgOf q.1)).indicator 1 p.1) else 0 := by
      intro p
      rw [Dw]
      simp only [ht, ↓reduceDIte]
      rw [← hq]
    have e : ∑' p, Z.Dw N r σ ζ t pre p =
        ∑' o, (if stepLen r h σ t = h then
          Z.dOrd N ζ (oneSite σ r h (prv t)) (Z.msgOf q.1) o
          else (Z.GapSet N ζ (oneSite σ r h (prv t)) (stepLen r h σ t)
            (Z.msgOf q.1)).indicator 1 o) := by
      rw [tsum_congr e1]
      exact tsum_fst (fun o => q.2 * Z.mat o) (fun o => if stepLen r h σ t = h then
          Z.dOrd N ζ (oneSite σ r h (prv t)) (Z.msgOf q.1) o
          else (Z.GapSet N ζ (oneSite σ r h (prv t)) (stepLen r h σ t)
            (Z.msgOf q.1)).indicator 1 o)
    rw [e]
    by_cases hs : stepLen r h σ t = h
    · simp only [hs, ↓reduceIte, stepBound, ht]
      exact Z.tsum_dOrd_le hlate N ζ _ _
    · simp only [hs, ↓reduceIte, stepBound, ht]
      rw [tsum_indicator_one]
      have hlt := lt_stepLen σ hh ht hs
      refine (Z.hgapc N ζ _ _ _ hlt).trans (ENNReal.ofReal_le_ofReal ?_)
      unfold βr
      refine count_rate_le K.q (Nat.cast_nonneg _) (hgapC.trans (Real.exp_le_exp.2 ?_))
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlt.le) hγ

/-- the set where all ones of the pattern are retained visits -/
def Gset (N r : ℕ) {L : ℕ} (σ : Fin L → Bool) : Set Z.X :=
  ⋂ t : Fin (ones σ).card, Z.Ret N (oneSite σ r h t)

lemma measurableSet_Gset (N r : ℕ) {L : ℕ} (σ : Fin L → Bool) :
    MeasurableSet (Z.Gset N r σ) :=
  MeasurableSet.iInter fun _ => Z.hRet N _

lemma measurable_hist (N r : ℕ) {L : ℕ} (σ : Fin L → Bool) :
    Measurable (fun ω => Z.hist N r σ ω) := by
  refine measurable_pi_iff.2 fun t => ?_
  by_cases ht : (t : ℕ) = 0
  · simp only [hist, ht, ↓reduceIte]
    exact (Z.hinit N _).prodMk (Z.hretm _)
  · simp only [hist, ht, ↓reduceIte]
    exact (Z.hout N _ _).prodMk (Z.hretm _)

/-- the weight of the realized edge, for a step other than the initialization -/
lemma Dw_hist_succ (N r : ℕ) {L : ℕ} (σ : Fin L → Bool) (ζ : Z.Ξ) {ω : Z.X}
    (hG : ω ∈ Z.Gset N r σ) {t : Fin (ones σ).card} (ht : (t : ℕ) ≠ 0) :
    Z.Dw N r σ ζ t (fun u => Z.hist N r σ ω ⟨u, u.2.trans t.2⟩) (Z.hist N r σ ω t) =
      if stepLen r h σ t = h then
        Z.dOrd N ζ (oneSite σ r h (prv t)) (Z.msg N (oneSite σ r h (prv t)) ω)
          (Z.out N (oneSite σ r h (prv t)) (oneSite σ r h t) ω)
      else (Z.GapSet N ζ (oneSite σ r h (prv t)) (stepLen r h σ t)
          (Z.msg N (oneSite σ r h (prv t)) ω)).indicator 1
          (Z.out N (oneSite σ r h (prv t)) (oneSite σ r h t) ω) := by
  have hG' : ∀ u, ω ∈ Z.Ret N (oneSite σ r h u) := Set.mem_iInter.1 hG
  obtain ⟨q, hq⟩ : ∃ q, q = Z.hist N r σ ω (prv t) := ⟨_, rfl⟩
  have hq2 : q.2 = Z.retMat (oneSite σ r h (prv t)) ω := by rw [hq]; rfl
  have hq1 : Z.msgOf q.1 = Z.msg N (oneSite σ r h (prv t)) ω := by
    rw [hq]
    by_cases h0 : ((prv t : Fin (ones σ).card) : ℕ) = 0
    · simp only [hist, h0, ↓reduceIte]
      exact (Z.hmsg_init N _ ω (hG' _)).symm
    · simp only [hist, h0, ↓reduceIte]
      exact (Z.hmsg_out N _ _ ω ⟨hG' _, hG' _⟩).symm
  have hcons : (Z.hist N r σ ω t).2 = q.2 * Z.mat (Z.hist N r σ ω t).1 := by
    rw [hq2]
    simp only [hist, ht, ↓reduceIte]
    exact Z.hret_out N _ _ ω ⟨hG' _, hG' _⟩
  have hpre : Z.hist N r σ ω ⟨(t : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩ = q := by
    rw [hq]; rfl
  have hfst : (Z.hist N r σ ω t).1 = Z.out N (oneSite σ r h (prv t)) (oneSite σ r h t) ω := by
    simp only [hist, ht, ↓reduceIte]
  rw [Dw]
  simp only [ht, ↓reduceDIte]
  rw [hpre]
  simp only [hcons, ↓reduceIte]
  rw [hq1, hfst]

/-- the weight of the realized initialization -/
lemma Dw_hist_zero (N r : ℕ) {L : ℕ} (σ : Fin L → Bool) (ζ : Z.Ξ) {ω : Z.X}
    (hG : ω ∈ Z.Gset N r σ) {t : Fin (ones σ).card} (ht : (t : ℕ) = 0) :
    Z.Dw N r σ ζ t (fun u => Z.hist N r σ ω ⟨u, u.2.trans t.2⟩) (Z.hist N r σ ω t) =
      (Z.InitSet N ζ (oneSite σ r h t)).indicator 1 (Z.init N (oneSite σ r h t) ω) := by
  have hG' : ∀ u, ω ∈ Z.Ret N (oneSite σ r h u) := Set.mem_iInter.1 hG
  have hfst : (Z.hist N r σ ω t).1 = Z.init N (oneSite σ r h t) ω := by
    simp only [hist, ht, ↓reduceIte]
  have hcons : (Z.hist N r σ ω t).2 = Z.mat (Z.hist N r σ ω t).1 := by
    rw [hfst]
    exact Z.hret_init N _ ω (hG' t)
  rw [Dw]
  simp only [ht, ↓reduceDIte]
  simp only [hcons, ↓reduceIte]
  rw [hfst]

/-- **the integrand is dominated by the product of the edge weights along the history** ("For
every ordinary edge in such a history, bound the factor at its starting site by the
corresponding `d_o`.  All other factors are at most one.  Each site is used at most once.  The
product of edge weights therefore bounds the integrand along the history."), and it vanishes
off the set where all the ones are retained -/
theorem integrand_le_weights (N r : ℕ) {L : ℕ} (σ : Fin L → Bool) (ζ : Z.Ξ) :
    ∀ᵐ ω ∂(Z.ρc ζ), ω ∈ Z.E →
      ENNReal.ofReal (∏ i, (if σ i then Z.s N (r + i * h) ω else 1 - Z.s N (r + i * h) ω)) ≤
        (Z.Gset N r σ).indicator (fun ω => ∏ t, Z.Dw N r σ ζ t
          (fun u => Z.hist N r σ ω ⟨u, u.2.trans t.2⟩) (Z.hist N r σ ω t)) ω := by
  filter_upwards [Z.hLab ζ] with ω hω _
  by_cases hG : ω ∈ Z.Gset N r σ
  · rw [Set.indicator_of_mem hG]
    have hG' : ∀ u, ω ∈ Z.Ret N (oneSite σ r h u) := Set.mem_iInter.1 hG
    set T := Finset.univ.filter fun t : Fin (ones σ).card => (t : ℕ) ≠ 0 ∧ stepLen r h σ t = h
      with hT
    have h1 := integrand_le_prod_starts σ (fun i : Fin L => Z.s N (r + i * h) ω)
      (fun i => Z.hs01 N _ ω) T fun t ht => (Finset.mem_filter.1 ht).2.1
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_prod_of_nonneg fun t _ => (Z.hs01 N _ ω).1]
    -- the ordinary edges
    have hord : ∀ t ∈ T, ENNReal.ofReal (Z.s N (r + (onePos σ (prv t) : ℕ) * h) ω) ≤
        Z.Dw N r σ ζ t (fun u => Z.hist N r σ ω ⟨u, u.2.trans t.2⟩) (Z.hist N r σ ω t) := by
      intro t htT
      obtain ⟨ht0, hts⟩ := (Finset.mem_filter.1 htT).2
      rw [Z.Dw_hist_succ N r σ ζ hG ht0]
      simp only [hts, ↓reduceIte]
      have hsite := oneSite_eq_add σ (r := r) (h := h) ht0
      rw [hts] at hsite
      have hcand : ω ∈ Z.CandSet N ζ (oneSite σ r h (prv t))
          (Z.msg N (oneSite σ r h (prv t)) ω) ∧
          Z.out N (oneSite σ r h (prv t)) (oneSite σ r h (prv t) + h) ω =
            Z.out N (oneSite σ r h (prv t)) (oneSite σ r h t) ω := by
        refine ⟨⟨⟨⟨hω, hG' _⟩, ?_⟩, rfl⟩, by rw [hsite]⟩
        rw [← hsite]
        exact hG' t
      calc ENNReal.ofReal (Z.s N (r + (onePos σ (prv t) : ℕ) * h) ω)
          ≤ Z.κ N ζ (oneSite σ r h (prv t)) (Z.msg N (oneSite σ r h (prv t)) ω)
              (Z.Suc N (oneSite σ r h (prv t)) ω) := Z.hs_le N ζ _ ω hω
        _ ≤ _ := le_iSup (fun c : {ω' // ω' ∈ Z.CandSet N ζ (oneSite σ r h (prv t))
              (Z.msg N (oneSite σ r h (prv t)) ω) ∧ Z.out N (oneSite σ r h (prv t))
              (oneSite σ r h (prv t) + h) ω' = Z.out N (oneSite σ r h (prv t))
              (oneSite σ r h t) ω} =>
              Z.κ N ζ (oneSite σ r h (prv t)) (Z.msg N (oneSite σ r h (prv t)) ω)
                (Z.Suc N (oneSite σ r h (prv t)) c.1)) ⟨ω, hcand⟩
    -- the other edges have weight one
    have hone : ∀ t ∉ T, 1 ≤
        Z.Dw N r σ ζ t (fun u => Z.hist N r σ ω ⟨u, u.2.trans t.2⟩) (Z.hist N r σ ω t) := by
      intro t htT
      have hnot : ¬ ((t : ℕ) ≠ 0 ∧ stepLen r h σ t = h) := fun hc =>
        htT (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
      by_cases ht0 : (t : ℕ) = 0
      · rw [Z.Dw_hist_zero N r σ ζ hG ht0, Set.indicator_of_mem]
        · exact le_rfl
        · exact ⟨ω, ⟨hω, hG' t⟩, rfl⟩
      · have hts : stepLen r h σ t ≠ h := fun e => hnot ⟨ht0, e⟩
        have hsite := oneSite_eq_add σ (r := r) (h := h) ht0
        rw [Z.Dw_hist_succ N r σ ζ hG ht0]
        simp only [hts, ↓reduceIte]
        rw [Set.indicator_of_mem]
        · exact le_rfl
        · refine ⟨ω, ⟨⟨hω, hG' _⟩, ?_⟩, rfl, ?_⟩
          · rw [← hsite]; exact hG' t
          · rw [← hsite]
    calc ∏ t ∈ T, ENNReal.ofReal (Z.s N (r + (onePos σ (prv t) : ℕ) * h) ω)
        ≤ ∏ t ∈ T, Z.Dw N r σ ζ t (fun u => Z.hist N r σ ω ⟨u, u.2.trans t.2⟩)
            (Z.hist N r σ ω t) := Finset.prod_le_prod hord
      _ ≤ ∏ t, Z.Dw N r σ ζ t (fun u => Z.hist N r σ ω ⟨u, u.2.trans t.2⟩)
            (Z.hist N r σ ω t) :=
          Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ T)
            fun t _ htT => hone t htT
  · -- some one is not retained, so its success indicator vanishes
    obtain ⟨t, ht⟩ : ∃ t, ω ∉ Z.Ret N (oneSite σ r h t) := by
      by_contra hcon
      push Not at hcon
      exact hG (Set.mem_iInter.2 hcon)
    have hs0 : Z.s N (r + (onePos σ t : ℕ) * h) ω = 0 := by
      have h0 := (Z.hs01 N (r + (onePos σ t : ℕ) * h) ω).1
      by_contra hne
      exact ht (Z.hsRet N _ ω (lt_of_le_of_ne h0 (Ne.symm hne)))
    have hprod : ∏ i, (if σ i then Z.s N (r + i * h) ω else 1 - Z.s N (r + i * h) ω) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (onePos σ t)) (by rw [apply_onePos σ t]; simpa using hs0)
    rw [hprod, ENNReal.ofReal_zero]
    exact zero_le

/-- **the mass of a history** ("Matrix composition fixes the last return matrix, so incidence
bounds the conditional mass of that history by `C e^{-i₀ j}` in the original measure, even if
the pattern has later zeros.  We never normalize by the probability of a history."): Lemma 9.2 at
the last one -/
theorem history_mass_le (N r : ℕ) {L : ℕ} (σ : Fin L → Bool) (hne : (ones σ).Nonempty) :
    ∀ᵐ ζ ∂Z.P, ∀ η, Z.ρc ζ (Z.E ∩ Z.Gset N r σ ∩ (fun ω => Z.hist N r σ ω) ⁻¹' {η}) ≤
      ENNReal.ofReal (max K.Cinc p₀ * Real.exp (-((I - γ) * lastSite r h σ))) := by
  filter_upwards [Z.hinc N] with ζ hζ η
  set tl : Fin (ones σ).card := ⟨(ones σ).card - 1, Nat.sub_lt (Finset.card_pos.2 hne) one_pos⟩
  have hsub : Z.E ∩ Z.Gset N r σ ∩ (fun ω => Z.hist N r σ ω) ⁻¹' {η} ⊆
      Z.Ret N (lastSite r h σ) ∩ Z.retMat (lastSite r h σ) ⁻¹' {(η tl).2} := by
    rintro ω ⟨⟨_, hG⟩, hη⟩
    have hη' : Z.hist N r σ ω = η := hη
    rw [← oneSite_last σ hne]
    refine ⟨Set.mem_iInter.1 hG tl, ?_⟩
    show Z.retMat (oneSite σ r h tl) ω = (η tl).2
    rw [← hη']
    rfl
  refine (measure_mono hsub).trans ((hζ (η tl).2 (lastSite r h σ)).trans ?_)
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- **The assembly: the experiment gives the counting data of Lemma 9.7** at incidence rate `I`
and description rate `R₀ = m - λ_J`, once `h` is large: the polynomial overhead of the ordinary
count is absorbed (`hord`, from `MixedCase.poly_exp_absorb`), the gap constant is absorbed
(`hgapC`: "Take `h` so large that `C (1+l)^q ≤ e^{γ l}` for `l ≥ h`") and `log 2 / h < a / 2`
(`hlog`), and the loss budget is `p₀ a / (8 (a + b))` (`hbud`). -/
noncomputable def toLabelCounting (hh : 0 < h) (hγ : 0 < γ) (hp₀ : 0 < p₀)
    (hord : K.Crest * K.Kpack * (1 + h) * Real.exp (((K.m : ℝ) - lamJ + γ) * h) ≤
      Real.exp (((K.m : ℝ) - lamJ + 2 * γ) * h))
    (hgapC : K.Cgap ≤ Real.exp (γ * h))
    (hlate : K.C * K.C₀ * Real.exp (-(2 * (h : ℝ))) ≤ K.a₀ / 2)
    (hlog : Real.log 2 / h < (I - ((K.m : ℝ) - lamJ) - 3 * γ) / 2)
    (hbud : bud = p₀ * (I - ((K.m : ℝ) - lamJ) - 3 * γ) /
      (8 * ((I - ((K.m : ℝ) - lamJ) - 3 * γ) + max 0 ((K.B + K.q + γ) - (I - γ))))) :
    LabelCounting I ((K.m : ℝ) - lamJ) γ where
  X := Z.X
  ρ := Z.ρ
  Ξ := Z.Ξ
  P := Z.P
  hP := Z.hP
  ρc := Z.ρc
  hρc := Z.hρc
  hρ := Z.hρ
  E := Z.E
  hE := Z.hE
  hp := by rw [Z.hpE]; exact hp₀
  h := h
  hh := hh
  s := Z.s
  hs := Z.hs
  hs01 := Z.hs01
  O := Z.O × Z.𝒯
  β := βr (K := K) (γ := γ)
  C₀ := max K.Cinc p₀
  C₁ := max 1 Z.Cinit
  hC₀ := lt_of_lt_of_le K.hCinc (le_max_left _ _)
  hC₁ := le_max_left _ _
  hβ := by unfold βr; have := K.hB; positivity
  hpC := by
    rw [Z.hpE]
    calc p₀ ≤ max K.Cinc p₀ := le_max_right _ _
      _ = max K.Cinc p₀ * 1 := (mul_one _).symm
      _ ≤ max K.Cinc p₀ * max 1 Z.Cinit :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (le_trans hp₀.le (le_max_right _ _))
  Minit := Minit (K := K) (γ := γ) Z.Cinit
  Mgap := Mgap (K := K) (γ := γ)
  Mord := Mord (K := K) (lamJ := lamJ) (γ := γ) (h := h)
  hMord := by
    unfold Mord
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hord)
    ring
  hMgap := fun l => le_rfl
  hMinit := fun l => le_rfl
  hyp := fun N r _ σ hne =>
    ⟨Z.Gset N r σ, fun ω => Z.hist N r σ ω, Z.Dw N r σ, Z.measurableSet_Gset N r σ,
      Z.measurable_hist N r σ, fun ζ t pre => Z.tsum_Dw_le hh hγ.le hgapC hlate N r σ ζ t pre,
      fun ζ => Z.integrand_le_weights N r σ ζ, Z.history_mass_le N r σ hne⟩
  hlog := hlog
  hbudget := by
    refine Z.hbudget.mono fun N hN => lt_of_lt_of_eq hN ?_
    rw [Z.hpE]
    exact hbud

end DiscreteExperiment

/-! ### Proposition 9.8 -/

/-- **The order of choices** ("Fix `E`, `p₀` and the dimensional constants `B, q`.  Choose `γ` as
above and set the budget for `l̄ + r̄` below `p₀ a / (8 (a + b))`.  Choose the compact bounds and
coarse patches to meet their share of this budget.  Next take `h` large enough for the
fixed-block estimates, the polynomial overhead and `log(2)/h < a/2`.  Choose the forecasts in
Lemma 8.8 to the tolerances required by this `h`, and finally take `N` large.  The resulting
budget contradicts (9.x)."): if the incidence rate `I` exceeds the description rate `m - λ_J`,
the discrete experiments cannot exist for all these choices. -/
theorem no_discrete_experiments {I lamJ : ℝ} {m : ℕ} (hgap : (m : ℝ) - lamJ < I) {p₀ : ℝ}
    (hp₀ : 0 < p₀)
    (hexp : ∀ γ > 0, ∃ (B : ℝ) (q : ℕ), ∀ bud > 0, ∃ K : DiscreteConstants,
      K.m = m ∧ K.B = B ∧ K.q = q ∧
      ∀ᶠ h : ℕ in Filter.atTop, Nonempty (DiscreteExperiment K I lamJ γ p₀ bud h)) :
    False := by
  set R : ℝ := (m : ℝ) - lamJ with hR
  set γ : ℝ := (I - R) / 6 with hγdef
  have hγ : 0 < γ := by rw [hγdef]; linarith
  obtain ⟨B, q, hBq⟩ := hexp γ hγ
  set a : ℝ := I - R - 3 * γ with ha
  have ha0 : 0 < a := by rw [ha, hγdef]; linarith
  set b : ℝ := max 0 ((B + q + γ) - (I - γ)) with hb
  have hb0 : 0 ≤ b := le_max_left _ _
  set bud : ℝ := p₀ * a / (8 * (a + b)) with hbud
  have hbud0 : 0 < bud := by rw [hbud]; positivity
  obtain ⟨K, hKm, hKB, hKq, hev⟩ := hBq bud hbud0
  have e1 : ∀ᶠ h : ℕ in Filter.atTop, 0 < h := Filter.eventually_gt_atTop 0
  have e2 := MixedCase.poly_exp_absorb (C := K.Crest * K.Kpack) (R := (K.m : ℝ) - lamJ) hγ
  have e3 : ∀ᶠ h : ℕ in Filter.atTop, K.Cgap ≤ Real.exp (γ * h) := by
    obtain ⟨n, hn⟩ := exists_nat_ge (K.Cgap / γ)
    refine Filter.eventually_atTop.2 ⟨n, fun h hh => ?_⟩
    have h1 : K.Cgap ≤ γ * h := by
      have : K.Cgap / γ ≤ h := hn.trans (by exact_mod_cast hh)
      rwa [div_le_iff₀ hγ, mul_comm] at this
    linarith [Real.add_one_le_exp (γ * h)]
  have e4 : ∀ᶠ h : ℕ in Filter.atTop, Real.log 2 / h < a / 2 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.log 2 / a)
    refine Filter.eventually_atTop.2 ⟨n + 1, fun h hh => ?_⟩
    have hh' : (n : ℝ) + 1 ≤ h := by exact_mod_cast hh
    have hpos : (0 : ℝ) < h := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [div_lt_iff₀ hpos]
    have : 2 * Real.log 2 / a < h := by linarith
    rw [div_lt_iff₀ ha0] at this
    linarith
  have e5 : ∀ᶠ h : ℕ in Filter.atTop, K.C * K.C₀ * Real.exp (-(2 * (h : ℝ))) ≤ K.a₀ / 2 := by
    have ht : Filter.Tendsto (fun h : ℕ => K.C * K.C₀ * Real.exp (-(2 * (h : ℝ))))
        Filter.atTop (nhds (K.C * K.C₀ * 0)) := by
      refine (Real.tendsto_exp_atBot.comp ?_).const_mul _
      refine Filter.tendsto_neg_atTop_atBot.comp ?_
      exact (tendsto_natCast_atTop_atTop).const_mul_atTop two_pos
    rw [mul_zero] at ht
    exact ht.eventually (ge_mem_nhds (by have := K.ha₀; linarith))
  obtain ⟨h, hh, hord, hgapC, hlate, hlog, ⟨Z⟩⟩ :=
    (e1.and (e2.and (e3.and (e5.and (e4.and hev))))).exists
  have hKR : (K.m : ℝ) - lamJ = R := by rw [hKm]
  have hbud' : bud = p₀ * (I - ((K.m : ℝ) - lamJ) - 3 * γ) /
      (8 * ((I - ((K.m : ℝ) - lamJ) - 3 * γ) + max 0 ((K.B + K.q + γ) - (I - γ)))) := by
    rw [hKR, hKB, hKq]
  have hord' : K.Crest * K.Kpack * (1 + h) * Real.exp (((K.m : ℝ) - lamJ + γ) * h) ≤
      Real.exp (((K.m : ℝ) - lamJ + 2 * γ) * h) := hord
  have hlog' : Real.log 2 / h < (I - ((K.m : ℝ) - lamJ) - 3 * γ) / 2 := by rw [hKR]; exact hlog
  have hgap' : 3 * γ < I - ((K.m : ℝ) - lamJ) := by rw [hKR, hγdef]; linarith
  exact (Z.toLabelCounting hh hγ hp₀ hord' hgapC hlate hlog' hbud').false hgap'

/-- the packing dimension at the positive stage `ℓ` (`k = 2n - ℓ`): `s + 1` at the first
discrete step `k = 2n` ("Taking `b = y'`, `ρ_b = 1` and `m = s + 1` in Lemma 9.4"),
`D_* = 2 + ℓ + s` for `0 < ℓ` ("`b = y_0` and `R = D_0`") -/
def discPackDim (s ℓ : ℕ) : ℕ := if ℓ = 0 then s + 1 else 2 + ℓ + s

/-- the Jacobian rate on the planes `Rᵢ`: `1` at `k = 2n` ("`Jac_{s+1}(A_i|_{R_i}) ≪ e^{-h}`"),
`Λ_ℓ` otherwise ("Require `Jac(A_i|_{D_i}) ≪ e^{(-Λ+ε)h}` at good blocks") -/
noncomputable def discJacRate (Λ : ℕ → ℝ) (ℓ : ℕ) : ℝ := if ℓ = 0 then 1 else Λ ℓ

/-- the incidence rate `D_* + Λ` (`D_* = 2 + ℓ + s` at the positive stage `ℓ`):
"By (9.x) the incidence rate is `I₀ = D_* + Λ`" -/
noncomputable def discIncRate (s : ℕ) (Λ : ℕ → ℝ) (ℓ : ℕ) : ℝ := (2 + ℓ + s : ℕ) + Λ ℓ

/-- "Its excess over `R₀` is `2Λ_k > 0` for `k < 2n`, and `2` for `k = 2n`." -/
theorem disc_rate_gap (s : ℕ) (Λ : ℕ → ℝ) (hΛ0 : Λ 0 = 0) (ℓ : ℕ) :
    discIncRate s Λ ℓ - ((discPackDim s ℓ : ℝ) - discJacRate Λ ℓ) =
      if ℓ = 0 then 2 else 2 * Λ ℓ := by
  unfold discIncRate discPackDim discJacRate
  split_ifs with h
  · subst h; rw [hΛ0]; push_cast; ring
  · push_cast; ring

end DiscreteAssembly

end RationalBilliards
