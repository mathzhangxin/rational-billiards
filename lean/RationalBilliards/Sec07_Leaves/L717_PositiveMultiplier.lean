/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.F77_EnlargedMeasures
import RationalBilliards.Basic.CompactGoodSets

/-!
# Lemma 7.17, a field with `r = 1`, for the counting lift

The counting lift of a label to the marked cover (tex 2184–2186) is locally finite and in general
infinite. The mass arguments of Section 7.5 are made for events of finite mass: late returns
(`ReturnsL`, from Corollary 4.5) and returns to one sheet with mass bounded below
(`exists_sheet_frequently_massL`). They exclude the fields with `r = 1`, `α < 0`
(`StratumInputs.false_of_field_one_neg_B`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

namespace RationalBilliards
namespace In717Repair

/-- Cesàro lower bound ⇒ frequent lower bound (with a margin). -/
theorem frequently_gt_of_cesaro_ev {a : ℕ → ℝ} {c ε : ℝ}
    (havg : ∀ᶠ n : ℕ in atTop, c < (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, a j) (hε : 0 < ε) :
    ∃ᶠ j in atTop, c - ε < a j := by
  rw [Filter.frequently_atTop]
  intro N
  by_contra h
  push Not at h
  set S : ℝ := ∑ j ∈ Finset.range N, a j
  set D : ℝ := |S - N * (c - ε)|
  obtain ⟨n, hn, hnN⟩ := (havg.and (eventually_ge_atTop (N + ⌈D / ε⌉₊ + 1))).exists
  have hNn : N ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hnD : D < n * ε := by
    have h1 : D / ε ≤ ⌈D / ε⌉₊ := Nat.le_ceil _
    have h2 : ((⌈D / ε⌉₊ : ℕ) : ℝ) + 1 ≤ n := by
      have : ⌈D / ε⌉₊ + 1 ≤ n := by omega
      exact_mod_cast this
    have h3 : D / ε < n := by linarith
    rwa [div_lt_iff₀ hε] at h3
  have hsplit := Finset.sum_range_add_sum_Ico a hNn
  have hIco : ∑ j ∈ Finset.Ico N n, a j ≤ ((n : ℝ) - N) * (c - ε) := by
    have := Finset.sum_le_card_nsmul (Finset.Ico N n) a (c - ε)
      (fun j hj => h j (Finset.mem_Ico.1 hj).1)
    rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hNn] at this
    exact this
  have hlt : ∑ j ∈ Finset.range n, a j < n * c := by
    have hSD : S - N * (c - ε) ≤ D := le_abs_self _
    rw [← hsplit]
    nlinarith
  have : (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, a j < c := by
    rw [inv_mul_lt_iff₀ hn0]; exact hlt
  linarith

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [TopologicalSpace Y] [MeasurableSpace Z]

/-- **Late returns of events of finite mass** (the localized form of "the projected backward
averages of `η`", Corollary 4.5, for a possibly infinite but σ-finite measure `m`): for every
event `A` of finite mass and every `ε > 0` there is a compact set `C` of the sheet space such
that the Cesàro averages of the masses of the parts of `A` sent into `C` by `φ j` eventually
exceed `m A - ε`.  The compact set is chosen after the event (on the marked cover an event far
out in the cover returns near its own deck translate of the window). -/
def ReturnsL (m : Measure Ω) (φ : ℕ → Ω → Y) : Prop :=
  ∀ A : Set Ω, MeasurableSet A → m A ≠ ∞ → ∀ ε : ℝ, 0 < ε → ∃ C : Set Y, IsCompact C ∧
    ∀ᶠ n : ℕ in atTop, (m A).toReal - ε <
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (m (A ∩ φ j ⁻¹' C)).toReal

omit [TopologicalSpace Y] in
/-- **Late returns with mass bounded below in one sheet, for an event of finite mass** (the
measure is σ-finite; tex 2782–2784). -/
theorem exists_sheet_frequently_massL (m : Measure Ω) (φ : ℕ → Ω → Y) {A : Set Ω}
    (hA0 : m A ≠ 0) (hAt : m A ≠ ∞) {C : Set Y}
    (hret : ∀ᶠ n : ℕ in atTop, (m A).toReal - (m A).toReal / 2 <
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (m (A ∩ φ j ⁻¹' C)).toReal)
    {N : ℕ} (U : Fin N → Set Y) (hcov : C ⊆ ⋃ i, U i) :
    ∃ i : Fin N, ∃ m₀ : ℝ≥0∞, 0 < m₀ ∧ ∃ᶠ j in atTop, m₀ ≤ m (A ∩ φ j ⁻¹' U i) := by
  set M : ℝ := (m A).toReal with hM
  have hM0 : 0 < M := ENNReal.toReal_pos hA0 hAt
  have hfreq := frequently_gt_of_cesaro_ev hret (ε := M / 4) (by positivity)
  have hfin : ∀ j (i : Fin N), m (A ∩ φ j ⁻¹' U i) ≠ ∞ := fun j i =>
    ne_top_of_le_ne_top hAt (measure_mono inter_subset_left)
  have hsheet : ∀ j, M - M / 2 - M / 4 < (m (A ∩ φ j ⁻¹' C)).toReal →
      ∃ i : Fin N, M / 4 / N ≤ (m (A ∩ φ j ⁻¹' U i)).toReal := by
    intro j hj
    have hsub : A ∩ φ j ⁻¹' C ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin N)), A ∩ φ j ⁻¹' U i := by
      rintro x ⟨hx1, hx2⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx2)
      exact mem_biUnion (Finset.mem_univ i) ⟨hx1, hi⟩
    have h3 : (m (A ∩ φ j ⁻¹' C)).toReal ≤
        ∑ i ∈ (Finset.univ : Finset (Fin N)), (m (A ∩ φ j ⁻¹' U i)).toReal := by
      rw [← ENNReal.toReal_sum fun i _ => hfin j i]
      refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => hfin j i) ?_
      exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    have hN : (Finset.univ : Finset (Fin N)).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty] at h3
      linarith
    have hN0 : (0 : ℝ) < N := by
      have : 0 < N := by
        obtain ⟨i, -⟩ := hN
        exact Fin.pos i
      exact_mod_cast this
    obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le hN (f := fun _ => M / 4 / N)
      (g := fun i => (m (A ∩ φ j ⁻¹' U i)).toReal) (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ hN0.ne']
        linarith)
    exact ⟨i, hi⟩
  have hfreq' : ∃ᶠ j in atTop, ∃ i : Fin N, M / 4 / N ≤ (m (A ∩ φ j ⁻¹' U i)).toReal :=
    hfreq.mono fun j hj => hsheet j hj
  obtain ⟨i, hi⟩ : ∃ i : Fin N, ∃ᶠ j in atTop, M / 4 / N ≤ (m (A ∩ φ j ⁻¹' U i)).toReal := by
    by_contra hcon
    push Not at hcon
    have hev : ∀ᶠ j in atTop, ∀ i : Fin N, ¬ M / 4 / N ≤ (m (A ∩ φ j ⁻¹' U i)).toReal :=
      eventually_all.2 fun i => (hcon i).mono fun j hj => not_le.2 hj
    obtain ⟨j, ⟨i', hi'⟩, hj⟩ := (hfreq'.and_eventually hev).exists
    exact hj i' hi'
  have hpos : 0 < M / 4 / N := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
    positivity
  refine ⟨i, ENNReal.ofReal (M / 4 / N), ENNReal.ofReal_pos.2 hpos, hi.mono fun j hj => ?_⟩
  exact ENNReal.ofReal_le_of_le_toReal hj

/-- the bad event of positive mass contains an event of finite positive mass -/
theorem exists_finite_sub (m : Measure Ω) [SigmaFinite m] {S : Set Ω} (hS : MeasurableSet S)
    (h0 : m S ≠ 0) : ∃ A ⊆ S, MeasurableSet A ∧ m A ≠ 0 ∧ m A ≠ ∞ := by
  obtain ⟨A, hAm, hAS, hpos, hlt⟩ :=
    Measure.exists_subset_measure_lt_top hS (pos_iff_ne_zero.2 h0)
  exact ⟨A, hAS, hAm, hpos.ne', hlt.ne⟩

omit [TopologicalSpace Y] in
/-- decay in probability on an event of finite mass -/
theorem tendsto_measure_lt_abs_on (m : Measure Ω) {A : Set Ω} (hA : MeasurableSet A)
    (hAt : m A ≠ ∞) (e : ℕ → Ω → ℝ) (he : ∀ j, Measurable (e j))
    (hlim : ∀ᵐ x ∂m, Tendsto (fun j => e j x) atTop (𝓝 0)) {δ' : ℝ} (hδ' : 0 < δ') :
    Tendsto (fun j => m (A ∩ {x | δ' < |e j x|})) atTop (𝓝 0) := by
  have : IsFiniteMeasure (m.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hAt.lt_top⟩
  have h := StratumSym2.tendsto_measure_lt_abs (m.restrict A) e he (ae_restrict_of_ae hlim) hδ'
  refine h.congr fun j => ?_
  rw [Measure.restrict_apply' hA, inter_comm]

open StratumSym2 in
/-- **"The multiplier is trivial" for a σ-finite measure with localized returns** (tex 2781–2788).
Same proof: an event of positive mass where one sign of `χ_0` is bounded away from zero; now an
event `A₀` of finite positive mass inside it (σ-finiteness), its late returns (`hret`, the
localized Corollary 4.5) in one inner sheet, decay in probability on `A₀`, then
`false_of_multiplier_sign`.  The sheets `MultSheet` are those of the original lemma, for the
measure `m` itself. -/
theorem ae_chi_eq_zero_L (m : Measure Ω) [SigmaFinite m] (φ : ℕ → Ω → Y)
    (ρ : ℤ → Measure Z) (q : ℕ → Z → Ω) (hq : ∀ j, Measurable (q j)) (r : ℤ) (P : ℤ → Z → Z)
    (χ : Z → ℝ) (χ0 : Ω → ℝ) (hχ0 : Measurable χ0) (disp : ℤ → ℕ → Z → ℝ)
    (hdm : ∀ L j, Measurable (disp L j)) (e : ℕ → Ω → ℝ) (he : ∀ j, Measurable (e j))
    (hdec : ∀ᵐ y ∂m, Tendsto (fun j => e j y) atTop (𝓝 0)) (hret : ReturnsL m φ)
    (hsheets : ∀ C : Set Y, IsCompact C → ∃ (N : ℕ)
      (S : Fin N → MultSheet m φ ρ q r P χ χ0 disp e), C ⊆ ⋃ i, (S i).U) :
    ∀ᵐ y ∂m, χ0 y = 0 := by
  by_contra hcon
  have hpos : m {y | χ0 y ≠ 0} ≠ 0 := fun h0 => hcon (ae_iff.2 (by simpa using h0))
  obtain ⟨σ, n, hσ, hM⟩ : ∃ σ : ℤ, ∃ n : ℕ, (σ = 1 ∨ σ = -1) ∧
      m {y | 1 / ((n : ℝ) + 1) ≤ (σ : ℝ) * χ0 y} ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hpos (measure_mono_null (fun y hy => ?_) (measure_iUnion_null fun n =>
      measure_union_null (hall 1 n (Or.inl rfl)) (hall (-1) n (Or.inr rfl))))
    have hy' : χ0 y ≠ 0 := hy
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hy')
    refine mem_iUnion.2 ⟨n, ?_⟩
    rcases le_or_gt 0 (χ0 y) with h | h
    · left
      show 1 / ((n : ℝ) + 1) ≤ ((1 : ℤ) : ℝ) * χ0 y
      rw [abs_of_nonneg h] at hn; push_cast; linarith
    · right
      show 1 / ((n : ℝ) + 1) ≤ ((-1 : ℤ) : ℝ) * χ0 y
      rw [abs_of_neg h] at hn; push_cast; linarith
  set c : ℝ := 1 / ((n : ℝ) + 1) with hcdef
  have hc0 : 0 < c := Nat.one_div_pos_of_nat
  have hA₁m : MeasurableSet {y | c ≤ (σ : ℝ) * χ0 y} :=
    measurableSet_le measurable_const (measurable_const.mul hχ0)
  obtain ⟨A₀, hA₀s, hA₀m, hA₀0, hA₀t⟩ := exists_finite_sub m hA₁m hM
  obtain ⟨C, hCc, hCret⟩ := hret A₀ hA₀m hA₀t _ (half_pos (ENNReal.toReal_pos hA₀0 hA₀t))
  obtain ⟨N, S, hS⟩ := hsheets C hCc
  obtain ⟨i, m₀, hm₀, hfreq⟩ := exists_sheet_frequently_massL m φ hA₀0 hA₀t hCret
    (fun i => (S i).U) hS
  set Si := S i
  refine false_of_multiplier_sign ρ r P χ (fun _ => Si.I) (fun _ => Si.O)
    (fun j => Si.I ∩ q j ⁻¹' A₀) disp (fun _ => Si.measurableSet_I)
    (fun j => Si.measurableSet_I.inter (hq j hA₀m)) hdm (δ := Si.δ) (fun k _ => Si.O_le k)
    (fun L j => Si.margin L j) (fun L j h E hE hEI => Si.PL L j h E hE hEI) hc0 σ
    (fun j x hx => by rw [Si.chi_eq j x hx.1]; exact hA₀s hx.2)
    {j | m₀ ≤ m (A₀ ∩ φ j ⁻¹' Si.U)} hfreq hm₀ ?_ ?_
  · intro j hj
    have e1 : Si.I ∩ q j ⁻¹' A₀ ∩ Si.I = Si.I ∩ q j ⁻¹' A₀ := by
      rw [inter_comm, ← inter_assoc, inter_self]
    rw [e1, Si.lift_apply j A₀ hA₀m]
    exact hj
  · intro L ε hε
    have hδ := Si.δ_pos
    have hT := tendsto_measure_lt_abs_on m hA₀m hA₀t (fun j y => Si.Dd L * e j y)
      (fun j => measurable_const.mul (he j))
      (hdec.mono fun y hy => by simpa using hy.const_mul (Si.Dd L)) (half_pos hδ)
    filter_upwards [(tendsto_order.1 hT).2 ε hε] with j hj _
    have hBm : MeasurableSet (A₀ ∩ {y | Si.δ / 2 < Si.Dd L * e j y}) :=
      hA₀m.inter (measurableSet_lt measurable_const (measurable_const.mul (he j)))
    calc ρ j (Si.I ∩ q j ⁻¹' A₀ ∩ Si.I ∩ {x | Si.δ ≤ disp L j x})
        ≤ ρ j (Si.I ∩ q j ⁻¹' (A₀ ∩ {y | Si.δ / 2 < Si.Dd L * e j y})) := by
          refine measure_mono fun x hx => ⟨hx.1.1.1, hx.1.1.2, ?_⟩
          have h1 : Si.δ ≤ disp L j x := hx.2
          have h2 := Si.disp_le L j x hx.1.2
          show Si.δ / 2 < Si.Dd L * e j (q j x)
          linarith
      _ = m ((A₀ ∩ {y | Si.δ / 2 < Si.Dd L * e j y}) ∩ φ j ⁻¹' Si.U) :=
          Si.lift_apply j _ hBm
      _ ≤ m (A₀ ∩ {y | Si.δ / 2 < |Si.Dd L * e j y|}) := measure_mono fun y hy => by
          have h1 : Si.δ / 2 < Si.Dd L * e j y := hy.1.2
          exact ⟨hy.1.1, lt_of_lt_of_le h1 (le_abs_self _)⟩
      _ ≤ ε := hj.le

open StratumSym2 in
/-- **Lemma 7.17, "A field with `r = 1`, `α ≥ 0`", for a σ-finite measure with localized returns**
(tex 2804–2811): same proof on an event of finite positive mass inside `{ξ_0 ≠ 0, ‖ζ_0‖ ≤ M}`. -/
theorem false_of_field_one_nonneg_L (m : Measure Ω) [SigmaFinite m] (hm : m ≠ 0)
    (φ : ℕ → Ω → Y) (ρ : ℤ → Measure Z) (q : ℕ → Z → Ω)
    (hq : ∀ j, Measurable (q j)) (P : ℤ → Z → Z) (ξ ζn : ℤ → Z → ℝ)
    (hξm : ∀ j, Measurable (ξ j)) (ξ0 ζ0n : Ω → ℝ) (hξ0 : Measurable ξ0)
    (hζ0 : Measurable ζ0n) (e : ℕ → Ω → ℝ) (he : ∀ j, Measurable (e j)) {α κ : ℝ}
    (hα : 0 ≤ α) (hκ : 0 < κ) (hξ0ne : ∀ᵐ y ∂m, ξ0 y ≠ 0)
    (hdec : ∀ᵐ y ∂m, Tendsto (fun j : ℕ => Real.exp (κ * j) * e j y) atTop (𝓝 0))
    (hret : ReturnsL m φ)
    (hsheets : ∀ C : Set Y, IsCompact C → ∃ (N : ℕ)
      (S : Fin N → OneSheet m φ ρ q P ξ ζn ξ0 ζ0n e α), C ⊆ ⋃ i, (S i).U) : False := by
  have hpos : m {y | ξ0 y ≠ 0} ≠ 0 := by
    intro h0
    have h1 : m {y | ξ0 y ≠ 0}ᶜ = 0 := by
      have h2 : m {y | ¬ ξ0 y ≠ 0} = 0 := ae_iff.1 hξ0ne
      exact h2
    exact hm (Measure.measure_univ_eq_zero.1 (measure_mono_null (fun y _ => by
      by_cases hy : ξ0 y ≠ 0
      · exact Or.inl hy
      · exact Or.inr hy) (measure_union_null h0 h1)))
  obtain ⟨M, hM⟩ : ∃ M : ℕ, m ({y | ξ0 y ≠ 0} ∩ {y | ζ0n y ≤ M}) ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hpos (measure_mono_null (fun y hy => ?_) (measure_iUnion_null hall))
    obtain ⟨M, hM⟩ := exists_nat_ge (ζ0n y)
    exact mem_iUnion.2 ⟨M, hy, hM⟩
  have hA₁m : MeasurableSet ({y | ξ0 y ≠ 0} ∩ {y | ζ0n y ≤ M}) :=
    ((measurableSet_singleton 0).compl.preimage hξ0).inter (measurableSet_le hζ0 measurable_const)
  obtain ⟨A₀, hA₀s, hA₀m, hA₀0, hA₀t⟩ := exists_finite_sub m hA₁m hM
  obtain ⟨C, hCc, hCret⟩ := hret A₀ hA₀m hA₀t _ (half_pos (ENNReal.toReal_pos hA₀0 hA₀t))
  obtain ⟨N, S, hS⟩ := hsheets C hCc
  obtain ⟨i, m₀, hm₀, hfreq⟩ := exists_sheet_frequently_massL m φ hA₀0 hA₀t hCret
    (fun i => (S i).U) hS
  set Si := S i
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, Real.exp (-(J : ℝ)) * M < Si.δ := by
    have h1 : Tendsto (fun J : ℕ => Real.exp (-(J : ℝ)) * M) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).mul_const (M : ℝ)
      simpa [Function.comp_def] using this
    exact ((tendsto_order.1 h1).2 _ Si.δ_pos).exists
  refine false_of_field_one_nonneg ρ hα P ξ ζn Si.I Si.O (fun j => Si.I ∩ q j ⁻¹' A₀) J
    Si.measurableSet_I Si.measurableSet_O (fun j => Si.measurableSet_I.inter (hq j hA₀m)) hξm
    (M := M) (Cξ := 1) hκ (Nat.cast_nonneg M)
    (fun j x hx => Si.ne_of j x hx.1 (hA₀s hx.2).1)
    (fun j x hx => (Si.zeta_le j x hx.1).trans
      (mul_le_mul_of_nonneg_left (hA₀s hx.2).2 (Real.exp_pos _).le))
    {j | m₀ ≤ m (A₀ ∩ φ j ⁻¹' Si.U)} hfreq hm₀ ?_ ?_ hJ
    (fun L j => Si.margin L j) (fun L j h E hE hEI => Si.PL L j h E hE hEI)
    (fun L j h => Si.PLξ L j h) (Si.finite_O J)
  · intro j hj
    have e1 : Si.I ∩ q j ⁻¹' A₀ ∩ Si.I = Si.I ∩ q j ⁻¹' A₀ := by
      rw [inter_comm, ← inter_assoc, inter_self]
    rw [e1, Si.lift_apply j A₀ hA₀m]
    exact hj
  · intro ε hε
    have hT := tendsto_measure_lt_abs_on m hA₀m hA₀t (fun j y => Real.exp (κ * j) * e j y)
      (fun j => measurable_const.mul (he j)) hdec one_pos
    filter_upwards [(tendsto_order.1 hT).2 ε hε] with j hj _
    have hBm : MeasurableSet (A₀ ∩ {y | 1 < Real.exp (κ * j) * e j y}) :=
      hA₀m.inter (measurableSet_lt measurable_const (measurable_const.mul (he j)))
    calc ρ j (Si.I ∩ q j ⁻¹' A₀ ∩ Si.I ∩ {x | 1 * Real.exp (-κ * j) < |ξ j x|})
        ≤ ρ j (Si.I ∩ q j ⁻¹' (A₀ ∩ {y | 1 < Real.exp (κ * j) * e j y})) := by
          refine measure_mono fun x hx => ⟨hx.1.1.1, hx.1.1.2, ?_⟩
          have h1 : 1 * Real.exp (-κ * j) < e j (q j x) :=
            lt_of_lt_of_le hx.2 (Si.xi_le j x hx.1.2)
          show 1 < Real.exp (κ * j) * e j (q j x)
          have h2 : Real.exp (κ * j) * Real.exp (-κ * j) = 1 := by
            rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
          calc (1 : ℝ) = Real.exp (κ * j) * (1 * Real.exp (-κ * j)) := by rw [one_mul, h2]
            _ < Real.exp (κ * j) * e j (q j x) :=
                mul_lt_mul_of_pos_left h1 (Real.exp_pos _)
      _ = m ((A₀ ∩ {y | 1 < Real.exp (κ * j) * e j y}) ∩ φ j ⁻¹' Si.U) :=
          Si.lift_apply j _ hBm
      _ ≤ m (A₀ ∩ {y | 1 < |Real.exp (κ * j) * e j y|}) := measure_mono fun y hy => by
          have h1 : 1 < Real.exp (κ * j) * e j y := hy.1.2
          exact ⟨hy.1.1, lt_of_lt_of_le h1 (le_abs_self _)⟩
      _ ≤ ε := hj.le

open StratumSym2 in
/-- **Lemma 7.17, "A field with `r = 1`, `α < 0`", for a σ-finite measure with localized returns**
(tex 2813–2830): same proof on an event of finite positive mass inside `{‖ζ_0‖ ≤ M}`; the final
step (Lusin, bounded convergence, `ExperimentCore.false_of_field_one_neg_lusin`) is unchanged: it
only uses the finite measures `ηX k` downstairs and one injective sheet. -/
theorem false_of_field_one_neg_L {X : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [BorelSpace Z] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (m : Measure Ω) [SigmaFinite m] (hm : m ≠ 0)
    (φ : ℕ → Ω → Y) (ρ : ℕ → Measure Z) (q : ℕ → Z → Ω)
    (hq : ∀ j, Measurable (q j)) (P : ℕ → Z → Z) (hP : ∀ L, Measurable (P L))
    (ξ ζn : ℕ → Z → ℝ) (hξm : ∀ j, Measurable (ξ j)) (hζ : ∀ j x, 0 ≤ ζn j x)
    (ζ0n : Ω → ℝ) (hζ0 : Measurable ζ0n) (e : ℕ → Ω → ℝ) (he : ∀ j, Measurable (e j))
    {α : ℝ} (hα : α < 0) (π : Z → X) (hπ : Measurable π) (μ : Measure X) [IsFiniteMeasure μ]
    [μ.OuterRegular] (ηX : ℕ → Measure X) [∀ k, IsFiniteMeasure (ηX k)]
    (qinf : Z → X) (hqinf : Measurable qinf) (Snull : Set X) (hnull : μ Snull = 0)
    (hdec : ∀ᵐ y ∂m, Tendsto (fun j => e j y) atTop (𝓝 0))
    (havg : ∀ j : ℕ, ∀ ψ : CompactlySupportedContinuousMap X ℝ, (∀ x, 0 ≤ ψ x) →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ L ∈ Finset.range n, ∫ x, ψ x ∂(ηX (j + (L + 1))))
        atTop (𝓝 (∫ x, ψ x ∂μ)))
    (hret : ReturnsL m φ)
    (hsheets : ∀ C : Set Y, IsCompact C → ∃ (N : ℕ)
      (S : Fin N → NegSheet m φ ρ q P ξ ζn ζ0n e α π ηX qinf Snull), C ⊆ ⋃ i, (S i).U) :
    False := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, m {y | ζ0n y ≤ M} ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hm (Measure.measure_univ_eq_zero.1 (measure_mono_null (fun y _ => ?_)
      (measure_iUnion_null hall)))
    obtain ⟨M, hM⟩ := exists_nat_ge (ζ0n y)
    exact mem_iUnion.2 ⟨M, hM⟩
  have hA₁m : MeasurableSet {y | ζ0n y ≤ M} := measurableSet_le hζ0 measurable_const
  obtain ⟨A₀, hA₀s, hA₀m, hA₀0, hA₀t⟩ := exists_finite_sub m hA₁m hM
  obtain ⟨C, hCc, hCret⟩ := hret A₀ hA₀m hA₀t _ (half_pos (ENNReal.toReal_pos hA₀0 hA₀t))
  obtain ⟨N, S, hS⟩ := hsheets C hCc
  obtain ⟨i, m₀, hm₀, hfreq⟩ := exists_sheet_frequently_massL m φ hA₀0 hA₀t hCret
    (fun i => (S i).U) hS
  set Si := S i
  have hα0 : 0 < |α| := abs_pos.2 hα.ne
  set δ' : ℝ := Si.δ * |α| / 4 with hδ'
  have hδ'0 : 0 < δ' := by rw [hδ']; have := Si.δ_pos; positivity
  have hT := tendsto_measure_lt_abs_on m hA₀m hA₀t e he hdec hδ'0
  have hζev : ∀ᶠ j : ℕ in atTop, Real.exp (-(j : ℝ)) * M < Si.δ / 2 := by
    have h1 : Tendsto (fun J : ℕ => Real.exp (-(J : ℝ)) * M) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).mul_const (M : ℝ)
      simpa [Function.comp_def] using this
    exact (tendsto_order.1 h1).2 _ (half_pos Si.δ_pos)
  obtain ⟨j, hjRet, hjT, hjζ⟩ :=
    (hfreq.and_eventually (((tendsto_order.1 hT).2 m₀ hm₀).and hζev)).exists
  set E₀ : Set Z := Si.I ∩ q j ⁻¹' A₀ ∩ {x | |ξ j x| < 2 * δ'} with hE₀
  have hE₀m : MeasurableSet E₀ :=
    (Si.measurableSet_I.inter (hq j hA₀m)).inter
      (measurableSet_lt (continuous_abs.measurable.comp (hξm j)) measurable_const)
  have hbase : ρ j (Si.I ∩ q j ⁻¹' A₀) = m (A₀ ∩ φ j ⁻¹' Si.U) := Si.lift_apply j A₀ hA₀m
  have hbad : ρ j ((Si.I ∩ q j ⁻¹' A₀) \ E₀) < m₀ := by
    have hBm : MeasurableSet (A₀ ∩ {y | δ' < e j y}) :=
      hA₀m.inter (measurableSet_lt measurable_const (he j))
    calc ρ j ((Si.I ∩ q j ⁻¹' A₀) \ E₀)
        ≤ ρ j (Si.I ∩ q j ⁻¹' (A₀ ∩ {y | δ' < e j y})) := by
          refine measure_mono fun x hx => ⟨hx.1.1, hx.1.2, ?_⟩
          have h1 : ¬ |ξ j x| < 2 * δ' := fun h => hx.2 ⟨hx.1, h⟩
          have h2 := Si.xi_le j x hx.1.1
          show δ' < e j (q j x)
          linarith
      _ = m ((A₀ ∩ {y | δ' < e j y}) ∩ φ j ⁻¹' Si.U) := Si.lift_apply j _ hBm
      _ ≤ m (A₀ ∩ {y | δ' < |e j y|}) := measure_mono fun y hy => by
          have h1 : δ' < e j y := hy.1.2
          exact ⟨hy.1.1, lt_of_lt_of_le h1 (le_abs_self _)⟩
      _ < m₀ := hjT
  have hE0 : ρ j E₀ ≠ 0 := by
    intro h0
    have h1 : ρ j (Si.I ∩ q j ⁻¹' A₀) ≤ ρ j E₀ + ρ j ((Si.I ∩ q j ⁻¹' A₀) \ E₀) := by
      calc ρ j (Si.I ∩ q j ⁻¹' A₀) ≤ ρ j (E₀ ∪ ((Si.I ∩ q j ⁻¹' A₀) \ E₀)) :=
            measure_mono fun x hx => by
              by_cases hxE : x ∈ E₀
              · exact Or.inl hxE
              · exact Or.inr ⟨hx, hxE⟩
        _ ≤ _ := measure_union_le _ _
    rw [h0, zero_add, hbase] at h1
    exact absurd (lt_of_le_of_lt (hjRet.trans h1) hbad) (lt_irrefl _)
  have hEtop : ρ j E₀ ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (inter_subset_left : E₀ ⊆ _))
    rw [hbase]
    exact ne_top_of_le_ne_top hA₀t (measure_mono inter_subset_left)
  have hEδ : ∀ x ∈ E₀, |ξ j x| / |α| + ζn j x < Si.δ := by
    intro x hx
    have h1 : |ξ j x| / |α| < Si.δ / 2 := by
      rw [div_lt_iff₀ hα0]
      have : |ξ j x| < 2 * δ' := hx.2
      have e2 : 2 * δ' = Si.δ / 2 * |α| := by rw [hδ']; ring
      linarith
    have h2 : ζn j x ≤ Real.exp (-(j : ℝ)) * M :=
      (Si.zeta_le j x hx.1.1).trans
        (mul_le_mul_of_nonneg_left (hA₀s hx.1.2) (Real.exp_pos _).le)
    linarith
  exact ExperimentCore.false_of_field_one_neg_lusin ρ μ ηX π hπ hα P hP qinf hqinf (ξ j) (ζn j)
    Si.I Si.O E₀ j Snull (hζ j) hE₀m (fun x hx => hx.1.1) hE0 hEtop hEδ
    (fun L hL => Si.margin j L hL) (fun L hL => Si.PL j L hL) Si.proj (havg j)
    (fun x hx => Si.lim j x hx.1.1 (hEδ x hx)) hnull
    (fun x hx => Si.lim_mem j x hx.1.1 (hEδ x hx))

/-- **One inner sheet for the field `r = 0`, `α = 1`, with the endpoints projected downstairs**.
The fields `U … chi_eq, PLξ, zeta_le, xi_le` are the geometry of the sheets. The returned endpoints
are measured downstairs, where the paper does this step ("Project and return this image to index
zero. It projects injectively from the sheet, and the diagonal map is bijective. Restrict the
endpoints to a fixed compact set at cost less than half this mass. By (7.9) and a finite atlas, the
fixed probability measure `η` would give mass bounded below to `{0 < |ξ_0| ≤ C e^{-2j}}`", tex
2794–2799):
* `qd j` (G) is "project and return to index zero", landing downstairs (in `Ωd`, carrying the label
  `ηd`); `proj_d` (D/G): the sheet "projects injectively", so its counting-lift mass is at most the
  `ηd`-mass of the projected endpoints;
* `ξ0d` (G) is `|ξ_0|` read at the projected endpoint, in the compact endpoint frames of the finite
  atlas; `ne_of` (G, upstairs) and `ne_d` (G, downstairs): "the scalar class is transported as a
  class", so `ξ_j ≠ 0` iff `ξ_0 ≠ 0` at the returned endpoint;
* `xi0_d` (G): formula (7.9) "In compact endpoint frames we also have `|ξ_0| ≤ C e^{2j} |ξ_j|`",
  for compact sets of endpoints downstairs. -/
structure ZeroOneSheetD {Ωd : Type*} [TopologicalSpace Ωd] [MeasurableSpace Ωd] (m : Measure Ω)
    (ηd : Measure Ωd) (φ : ℕ → Ω → Y) (ρ : ℤ → Measure Z) (q : ℕ → Z → Ω) (qd : ℕ → Z → Ωd)
    (P : ℤ → Z → Z) (ξ ζn : ℕ → Z → ℝ) (ξ0 ζ0n : Ω → ℝ) (ξ0d : Ωd → ℝ) (e : ℕ → Ω → ℝ)
    (χ : Z → ℝ) (χ0 : Ω → ℝ) where
  U : Set Y
  I : Set Z
  O : Set Z
  measurableSet_I : MeasurableSet I
  I_subset_O : I ⊆ O
  lift_apply : ∀ (j : ℕ) (E : Set Ω), MeasurableSet E →
    ρ j (I ∩ q j ⁻¹' E) = m (E ∩ φ j ⁻¹' U)
  O_le : ∀ k : ℤ, ρ k O ≤ 1
  δ : ℝ
  δ_pos : 0 < δ
  margin : ∀ (L : ℤ) (j : ℕ), ∀ x ∈ I,
    |RationalBilliards.fInt 1 L| * |ξ j x| + |RationalBilliards.fInt 0 L| * ζn j x < δ → P L x ∈ O
  PLm : ∀ (L : ℤ) (j : ℕ) (E : Set Z), MeasurableSet E → E ⊆ I →
    ρ j (P L '' E) = ∫⁻ x in E, ENNReal.ofReal (Real.exp (χ x * L)) ∂ρ j
  chi_eq : ∀ j : ℕ, ∀ x ∈ I, χ x = χ0 (q j x)
  PLξ : ∀ (L : ℤ) (j : ℕ), ∀ x ∈ I, ξ j (P L x) = Real.exp L * ξ j x
  ne_of : ∀ j : ℕ, ∀ x ∈ I, ξ0 (q j x) ≠ 0 → ξ j x ≠ 0
  ne_d : ∀ j : ℕ, ∀ x ∈ O, ξ j x ≠ 0 → ξ0d (qd j x) ≠ 0
  zeta_le : ∀ j : ℕ, ∀ x ∈ I, ζn j x ≤ Real.exp (-(j : ℝ)) * ζ0n (q j x)
  xi_le : ∀ j, ∀ x ∈ I, |ξ j x| ≤ e j (q j x)
  proj_d : ∀ j : ℕ, ∀ F ⊆ O, ρ j F ≤ ηd (qd j '' F)
  xi0_d : ∀ K : Set Ωd, IsCompact K → ∃ C : ℝ, ∀ j : ℕ, ∀ x ∈ O, qd j x ∈ K →
    |ξ0d (qd j x)| ≤ C * Real.exp (2 * j) * |ξ j x|

namespace ZeroOneSheetD

variable {Ωd : Type*} [TopologicalSpace Ωd] [MeasurableSpace Ωd] {m : Measure Ω}
  {ηd : Measure Ωd} {φ : ℕ → Ω → Y} {ρ : ℤ → Measure Z} {q : ℕ → Z → Ω} {qd : ℕ → Z → Ωd}
  {P : ℤ → Z → Z} {ξ ζn : ℕ → Z → ℝ} {ξ0 ζ0n : Ω → ℝ} {ξ0d : Ωd → ℝ} {e : ℕ → Ω → ℝ}
  {χ : Z → ℝ} {χ0 : Ω → ℝ}

/-- the multiplier sheet (with `r = 0`) of the step "The multiplier is trivial" -/
noncomputable def toMultSheet (S : ZeroOneSheetD m ηd φ ρ q qd P ξ ζn ξ0 ζ0n ξ0d e χ χ0) :
    StratumSym2.MultSheet m φ ρ q 0 P χ χ0 (Meas77.dispZero ξ ζn) (Glue18.eOne e ζ0n) where
  U := S.U
  I := S.I
  O := S.O
  measurableSet_I := S.measurableSet_I
  lift_apply := S.lift_apply
  O_le := S.O_le
  δ := S.δ
  δ_pos := S.δ_pos
  margin := fun L j x hx h => S.margin L j x hx h
  PL := fun L j _ E hE hEI => by
    simpa only [zero_mul, add_zero] using S.PLm L j E hE hEI
  chi_eq := S.chi_eq
  Dd := fun L => |RationalBilliards.fInt 1 L| + |RationalBilliards.fInt 0 L|
  disp_le := fun L j x hx => Meas77.dispZero_le (S.xi_le j x hx) (S.zeta_le j x hx)

end ZeroOneSheetD

/-- **Lemma 7.17, field `r = 0`, `α = 1`: "Hence `ξ_0 = 0` almost surely", for the σ-finite
counting lift, with the endpoints projected downstairs** (tex 2781–2799).  First the multiplier is
trivial (`ae_chi_eq_zero_L`); then, on an event `A₀` of finite positive mass inside
`{ξ_0 ≠ 0, ‖ζ_0‖ ≤ M}`, late returns in one sheet (localized Corollary 4.5), decay in probability
on `A₀` ((5.3)), the compact set of endpoints downstairs from the tightness of the finite label
`ηd` (proved: inner regularity), and the mass contradiction `false_of_field_zero_one` run
downstairs. -/
theorem ae_xi0_eq_zero_D {Ωd : Type*} [TopologicalSpace Ωd] [T2Space Ωd] [MeasurableSpace Ωd]
    [BorelSpace Ωd] (m : Measure Ω) [SigmaFinite m] (ηd : Measure Ωd) [IsFiniteMeasure ηd]
    [ηd.InnerRegularCompactLTTop] (φ : ℕ → Ω → Y) (ρ : ℤ → Measure Z) (q : ℕ → Z → Ω)
    (hq : ∀ j, Measurable (q j)) (qd : ℕ → Z → Ωd) (P : ℤ → Z → Z) (ξ ζn : ℕ → Z → ℝ)
    (hξm : ∀ j, Measurable (ξ j)) (hζnm : ∀ j, Measurable (ζn j)) (ξ0 ζ0n : Ω → ℝ)
    (hξ0 : Measurable ξ0) (hζ0 : Measurable ζ0n) (ξ0d : Ωd → ℝ) (hξ0d : Measurable ξ0d)
    (e : ℕ → Ω → ℝ) (he : ∀ j, Measurable (e j))
    (hdec : ∀ᵐ y ∂m, Tendsto (fun j => e j y) atTop (𝓝 0)) (χ : Z → ℝ) (χ0 : Ω → ℝ)
    (hχ0 : Measurable χ0) (hret : ReturnsL m φ)
    (hsheets : ∀ C : Set Y, IsCompact C → ∃ (N : ℕ)
      (S : Fin N → ZeroOneSheetD m ηd φ ρ q qd P ξ ζn ξ0 ζ0n ξ0d e χ χ0), C ⊆ ⋃ i, (S i).U) :
    ∀ᵐ y ∂m, ξ0 y = 0 := by
  -- the multiplier is trivial
  have he' : ∀ j, Measurable (Glue18.eOne e ζ0n j) := fun j =>
    (he j).add (measurable_const.mul (continuous_abs.measurable.comp hζ0))
  have hdm : ∀ L j, Measurable (Meas77.dispZero ξ ζn L j) := fun L j =>
    (measurable_const.mul (continuous_abs.measurable.comp (hξm _))).add
      (measurable_const.mul (hζnm _))
  have h0 := ae_chi_eq_zero_L m φ ρ q hq 0 P χ χ0 hχ0 (Meas77.dispZero ξ ζn) hdm
    (Glue18.eOne e ζ0n) he' (hdec.mono fun y hy => Meas77.tendsto_eOne' hy) hret
    (fun C hC => by
      obtain ⟨N, S, hS⟩ := hsheets C hC
      exact ⟨N, fun i => (S i).toMultSheet, hS⟩)
  by_contra hcon
  have hpos : m {y | ξ0 y ≠ 0} ≠ 0 := fun h0 => hcon (ae_iff.2 (by simpa using h0))
  obtain ⟨M, hM⟩ : ∃ M : ℕ, m ({y | ξ0 y ≠ 0} ∩ {y | ζ0n y ≤ M}) ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hpos (measure_mono_null (fun y hy => ?_) (measure_iUnion_null hall))
    obtain ⟨M, hM⟩ := exists_nat_ge (ζ0n y)
    exact mem_iUnion.2 ⟨M, hy, hM⟩
  have hA₁m : MeasurableSet ({y | ξ0 y ≠ 0} ∩ {y | ζ0n y ≤ M}) :=
    ((measurableSet_singleton 0).compl.preimage hξ0).inter (measurableSet_le hζ0 measurable_const)
  obtain ⟨A₀, hA₀s, hA₀m, hA₀0, hA₀t⟩ := exists_finite_sub m hA₁m hM
  obtain ⟨C, hCc, hCret⟩ := hret A₀ hA₀m hA₀t _ (half_pos (ENNReal.toReal_pos hA₀0 hA₀t))
  obtain ⟨N, S, hS⟩ := hsheets C hCc
  obtain ⟨i, m₀, hm₀, hfreq⟩ := exists_sheet_frequently_massL m φ hA₀0 hA₀t hCret
    (fun i => (S i).U) hS
  set Si := S i
  obtain ⟨K, hK, -, hKm⟩ := SheetsScales.exists_compact_good ηd (P := fun _ => True)
    (Eventually.of_forall fun _ => trivial) hm₀.ne'
  obtain ⟨Cx, hCx⟩ := Si.xi0_d K hK
  have hPL : ∀ (L : ℤ) (j : ℕ) (E : Set Z), MeasurableSet E → E ⊆ Si.I →
      ρ j (P L '' E) = ρ j E := fun L j E hE hEI => by
    rw [Si.PLm L j E hE hEI]
    refine Glue18.setLIntegral_exp_eq_of_null _ hE hEI (Si.chi_eq j) ?_ _
    rw [Si.lift_apply j {y | χ0 y ≠ 0} ((measurableSet_singleton 0).compl.preimage hχ0)]
    exact measure_mono_null inter_subset_left (ae_iff.1 h0)
  refine false_of_field_zero_one (fun k : ℕ => ρ k) ηd P ξ ζn qd ξ0d (fun _ => Si.I)
    (fun _ => Si.O) (fun j => Si.I ∩ q j ⁻¹' A₀) K (fun _ => Si.measurableSet_I)
    (fun j => Si.measurableSet_I.inter (hq j hA₀m)) hξm hξ0d (M := M) (C := Cx) Si.δ_pos
    (fun j x hx => Si.ne_of j x hx.1 (hA₀s hx.2).1)
    (fun j x hx => (Si.zeta_le j x hx.1).trans
      (mul_le_mul_of_nonneg_left (hA₀s hx.2).2 (Real.exp_pos _).le))
    {j | m₀ ≤ m (A₀ ∩ φ j ⁻¹' Si.U)} hfreq (m₀ := m₀) ?_ ?_
    (fun L j => Si.margin L j) hPL
    (fun L j => Si.PLξ L j) (fun j => Si.proj_d j) hKm (fun j x hx hk => hCx j x hx hk)
    (fun j x hx h => Si.ne_d j x hx h)
  · intro j hj
    have e1 : Si.I ∩ q j ⁻¹' A₀ ∩ Si.I = Si.I ∩ q j ⁻¹' A₀ := by
      rw [inter_comm, ← inter_assoc, inter_self]
    show m₀ ≤ ρ j (Si.I ∩ q j ⁻¹' A₀ ∩ Si.I)
    rw [e1, Si.lift_apply j A₀ hA₀m]
    exact hj
  · intro δ' hδ' ε hε
    have hT := tendsto_measure_lt_abs_on m hA₀m hA₀t e he hdec hδ'
    filter_upwards [(tendsto_order.1 hT).2 ε hε] with j hj _
    have hBm : MeasurableSet (A₀ ∩ {y | δ' < e j y}) :=
      hA₀m.inter (measurableSet_lt measurable_const (he j))
    show ρ j (Si.I ∩ q j ⁻¹' A₀ ∩ Si.I ∩ {x | δ' < |ξ j x|}) ≤ ε
    calc ρ j (Si.I ∩ q j ⁻¹' A₀ ∩ Si.I ∩ {x | δ' < |ξ j x|})
        ≤ ρ j (Si.I ∩ q j ⁻¹' (A₀ ∩ {y | δ' < e j y})) := by
          refine measure_mono fun x hx => ⟨hx.1.1.1, hx.1.1.2, ?_⟩
          exact lt_of_lt_of_le hx.2 (Si.xi_le j x hx.1.2)
      _ = m ((A₀ ∩ {y | δ' < e j y}) ∩ φ j ⁻¹' Si.U) := Si.lift_apply j _ hBm
      _ ≤ m (A₀ ∩ {y | δ' < |e j y|}) := measure_mono fun y hy => by
          have h1 : δ' < e j y := hy.1.2
          exact ⟨hy.1.1, lt_of_lt_of_le h1 (le_abs_self _)⟩
      _ ≤ ε := hj.le

section LeafTransport

section FinI2

variable {X : Type*}

/-- finite intersections of a family of sets -/
private def finI2 (𝒞 : Set (Set X)) : Set (Set X) :=
  range fun s : Finset 𝒞 => ⋂ i ∈ s, (i : Set X)

private lemma countable_finI2 {𝒞 : Set (Set X)} (h : 𝒞.Countable) : (finI2 𝒞).Countable := by
  have : Countable 𝒞 := h.to_subtype
  exact countable_range _

private lemma subset_finI2 (𝒞 : Set (Set X)) : 𝒞 ⊆ finI2 𝒞 := fun E hE =>
  ⟨{⟨E, hE⟩}, by simp⟩

private lemma isPiSystem_finI2 (𝒞 : Set (Set X)) : IsPiSystem (finI2 𝒞) := by
  classical
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ -
  exact ⟨s ∪ t, Finset.set_biInter_inter s t _⟩

private lemma measurableSet_of_mem_finI2 [MeasurableSpace X] {𝒞 : Set (Set X)}
    (h : ∀ E ∈ 𝒞, MeasurableSet E) {E : Set X} (hE : E ∈ finI2 𝒞) : MeasurableSet E := by
  obtain ⟨s, rfl⟩ := hE
  exact Finset.measurableSet_biInter s fun i _ => h i i.2

end FinI2

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]

variable {m : Measure X} {π : X → B} {β : Measure B} {κ : B → Measure X}

/-- the normalized leaf mass `κ_b(E) / κ_b(X)` -/
private noncomputable def nrmL (κ : B → Measure X) (E : Set X) (b : B) : ℝ≥0∞ :=
  κ b E / κ b univ

private lemma measurable_nrmL (h : IsFiberDisintegration m π β κ) {E : Set X}
    (hE : MeasurableSet E) : Measurable (nrmL κ E) :=
  (h.measurable_leaf E hE).div (h.measurable_leaf univ MeasurableSet.univ)

private lemma setLIntegral_nrmL [MeasurableSingletonClass B] [IsFiniteMeasure m]
    (h : IsFiberDisintegration m π β κ) {E : Set X} (hE : MeasurableSet E) {A : Set B}
    (hA : MeasurableSet A) :
    ∫⁻ x in π ⁻¹' A, nrmL κ E (π x) ∂m = m (E ∩ π ⁻¹' A) := by
  classical
  have hπ := h.measurable_proj
  have hκ := h.measurable_kappa
  have hbind : m = β.bind κ := Measure.ext fun S hS => by
    rw [Measure.bind_apply hS hκ.aemeasurable, h.measure_eq S hS]
  have hfin : ∀ᵐ b ∂β, κ b univ ≠ ⊤ := by
    refine ae_lt_top (h.measurable_leaf univ MeasurableSet.univ) ?_ |>.mono fun b hb => hb.ne
    rw [← h.measure_eq univ MeasurableSet.univ]
    exact measure_ne_top m univ
  have hconc : ∀ b, ∀ᵐ x ∂(κ b), π x = b := by
    intro b
    have h0 : κ b (π ⁻¹' {b}ᶜ) = 0 :=
      h.fiber b _ (measurableSet_singleton b).compl (by simp)
    rw [ae_iff]
    simpa [preimage, mem_compl_iff] using h0
  have hf : Measurable ((π ⁻¹' A).indicator fun x => nrmL κ E (π x)) :=
    ((measurable_nrmL h hE).comp hπ).indicator (hπ hA)
  rw [← lintegral_indicator (hπ hA)]
  conv_lhs => rw [hbind]
  rw [Measure.lintegral_bind hκ.aemeasurable (hf.aemeasurable)]
  have hin : ∀ b, ∫⁻ x, (π ⁻¹' A).indicator (fun x => nrmL κ E (π x)) x ∂(κ b) =
      A.indicator (fun b => nrmL κ E b * κ b univ) b := by
    intro b
    rw [lintegral_congr_ae ((hconc b).mono fun x hx => by
      show (π ⁻¹' A).indicator (fun x => nrmL κ E (π x)) x = A.indicator (nrmL κ E) b
      rw [indicator_apply, indicator_apply, mem_preimage, hx])]
    rw [lintegral_const]
    by_cases hb : b ∈ A <;> simp [indicator, hb]
  simp_rw [hin]
  rw [lintegral_indicator hA, ← h.setLIntegral_leaf hE hA]
  refine setLIntegral_congr_fun_ae hA (hfin.mono fun b hb _ => ?_)
  unfold nrmL
  by_cases h0 : κ b univ = 0
  · have : κ b E = 0 := measure_mono_null (subset_univ _) h0
    simp [h0, this]
  · exact ENNReal.div_mul_cancel h0 hb

private lemma ae_eq_nrmL [MeasurableSingletonClass B] [IsFiniteMeasure m]
    (h : IsFiberDisintegration m π β κ) {E : Set X} (hE : MeasurableSet E) {G : B → ℝ≥0∞}
    (hG : Measurable G)
    (hint : ∀ A, MeasurableSet A → ∫⁻ x in π ⁻¹' A, G (π x) ∂m = m (E ∩ π ⁻¹' A)) :
    ∀ᵐ x ∂m, G (π x) = nrmL κ E (π x) := by
  have hπ := h.measurable_proj
  have key : G =ᵐ[m.map π] nrmL κ E := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hG (measurable_nrmL h hE)
      fun A hA _ => ?_
    rw [setLIntegral_map hA hG hπ, setLIntegral_map hA (measurable_nrmL h hE) hπ, hint A hA,
      setLIntegral_nrmL h hE hA]
  exact ae_of_ae_map hπ.aemeasurable key

/-- the leaf masses of a disintegration of a finite measure are a.e. nonzero and finite -/
private lemma ae_mass_pos_fin [IsFiniteMeasure m] (h : IsFiberDisintegration m π β κ) :
    ∀ᵐ x ∂m, κ (π x) univ ≠ 0 ∧ κ (π x) univ ≠ ⊤ := by
  have hn := h.measurable_leaf univ MeasurableSet.univ
  have hA0 : MeasurableSet {b | κ b univ = 0} := hn (measurableSet_singleton 0)
  have hAt : MeasurableSet {b | κ b univ = ⊤} := hn (measurableSet_singleton ⊤)
  have h0 : m (π ⁻¹' {b | κ b univ = 0}) = 0 := by
    rw [← univ_inter (π ⁻¹' _), ← h.setLIntegral_leaf MeasurableSet.univ hA0]
    exact (setLIntegral_eq_zero_iff hA0 hn).2 (Eventually.of_forall fun b hb => hb)
  have hβ : β {b | κ b univ = ⊤} = 0 := by
    have hne : ∫⁻ b, κ b univ ∂β ≠ ⊤ := by
      rw [← h.measure_eq univ MeasurableSet.univ]
      exact measure_ne_top m univ
    have := ae_lt_top hn hne
    rw [ae_iff] at this
    simpa [lt_top_iff_ne_top] using this
  have ht : m (π ⁻¹' {b | κ b univ = ⊤}) = 0 := by
    rw [← univ_inter (π ⁻¹' _), ← h.setLIntegral_leaf MeasurableSet.univ hAt]
    exact setLIntegral_measure_zero _ _ hβ
  have e0 := measure_eq_zero_iff_ae_notMem.1 h0
  have et := measure_eq_zero_iff_ae_notMem.1 ht
  filter_upwards [e0, et] with x hx hx'
  exact ⟨hx, hx'⟩

/-- **Transport of the leaves between two finite measures**: if `σ` maps the finite measure `m₁`
(disintegrated by `κ₁`) to the finite measure `m₂` (disintegrated by `κ₂`) and is covered,
`m₁`-almost surely, by a measurable equivalence `τ` of the labels, then for `m₁`-almost every `x`
the leaf `κ₂` at `π (σ x)` is a positive finite multiple of `σ_* κ₁_{π x}`. -/
theorem ae_leaf_transport₂ [MeasurableSingletonClass B] [MeasurableSpace.CountablyGenerated X]
    {m₁ m₂ : Measure X} [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] {β₁ β₂ : Measure B}
    {κ₁ κ₂ : B → Measure X} (h₁ : IsFiberDisintegration m₁ π β₁ κ₁)
    (h₂ : IsFiberDisintegration m₂ π β₂ κ₂) (σ : X ≃ᵐ X) (hσ : m₁.map σ = m₂)
    (τ : B ≃ᵐ B) (hπσ : ∀ᵐ x ∂m₁, π (σ x) = τ (π x)) :
    ∀ᵐ x ∂m₁, ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ κ₂ (π (σ x)) = c • (κ₁ (π x)).map σ := by
  classical
  have hπ := h₁.measurable_proj
  have hσinv : ∀ S, MeasurableSet S → m₁ (σ ⁻¹' S) = m₂ S := fun S hS => by
    rw [← Measure.map_apply σ.measurable hS, hσ]
  have hσae : ∀ {P : X → Prop}, (∀ᵐ x ∂m₂, P x) → ∀ᵐ x ∂m₁, P (σ x) := by
    intro P hP
    have : ∀ᵐ x ∂(m₁.map σ), P x := by rw [hσ]; exact hP
    exact ae_of_ae_map σ.measurable.aemeasurable this
  have hπσ' : ∀ᵐ x ∂m₁, τ.symm (π (σ x)) = π x := hπσ.mono fun x hx => by
    rw [hx, MeasurableEquiv.symm_apply_apply]
  have hstep : ∀ E, MeasurableSet E →
      ∀ᵐ x ∂m₁, nrmL κ₂ E (π (σ x)) = nrmL κ₁ (σ ⁻¹' E) (π x) := by
    intro E hE
    have hG : Measurable fun b => nrmL κ₂ E (τ b) := (measurable_nrmL h₂ hE).comp τ.measurable
    have h1 := ae_eq_nrmL h₁ (σ.measurable hE) hG fun A hA => by
      set A' := τ.symm ⁻¹' A with hA'
      have hA'm : MeasurableSet A' := τ.symm.measurable hA
      have hH : Measurable ((π ⁻¹' A').indicator fun x => nrmL κ₂ E (π x)) :=
        ((measurable_nrmL h₂ hE).comp hπ).indicator (hπ hA'm)
      calc ∫⁻ x in π ⁻¹' A, nrmL κ₂ E (τ (π x)) ∂m₁
          = ∫⁻ x, (π ⁻¹' A').indicator (fun x => nrmL κ₂ E (π x)) (σ x) ∂m₁ := by
            rw [← lintegral_indicator (hπ hA)]
            refine lintegral_congr_ae ((hπσ.and hπσ').mono fun x ⟨hx, hx'⟩ => ?_)
            show (π ⁻¹' A).indicator (fun x => nrmL κ₂ E (τ (π x))) x =
              (π ⁻¹' A').indicator (fun x => nrmL κ₂ E (π x)) (σ x)
            rw [indicator_apply, indicator_apply, mem_preimage, mem_preimage, hA', mem_preimage,
              hx', hx]
        _ = ∫⁻ x, (π ⁻¹' A').indicator (fun x => nrmL κ₂ E (π x)) x ∂m₂ := by
            rw [← lintegral_map hH σ.measurable, hσ]
        _ = m₂ (E ∩ π ⁻¹' A') := by
            rw [lintegral_indicator (hπ hA'm), setLIntegral_nrmL h₂ hE hA'm]
        _ = m₁ (σ ⁻¹' E ∩ π ⁻¹' A) := by
            rw [← hσinv _ (hE.inter (hπ hA'm)), preimage_inter]
            refine measure_congr ?_
            filter_upwards [hπσ'] with x hx
            simp only [mem_inter_iff, mem_preimage, hA', hx]
    filter_upwards [h1, hπσ] with x hx hx'
    rw [hx', hx]
  set 𝒞 := finI2 (MeasurableSpace.countableGeneratingSet X)
  have hm𝒞 : ∀ E ∈ 𝒞, MeasurableSet E := fun E hE => measurableSet_of_mem_finI2
    (fun F hF => MeasurableSpace.measurableSet_countableGeneratingSet hF) hE
  have hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom 𝒞 := by
    apply le_antisymm
    · conv_lhs => rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := X)]
      exact MeasurableSpace.generateFrom_mono (subset_finI2 _)
    · exact MeasurableSpace.generateFrom_le hm𝒞
  have hall : ∀ᵐ x ∂m₁, ∀ E ∈ 𝒞, nrmL κ₂ E (π (σ x)) = nrmL κ₁ (σ ⁻¹' E) (π x) := by
    rw [ae_ball_iff (countable_finI2 MeasurableSpace.countable_countableGeneratingSet)]
    exact fun E hE => hstep E (hm𝒞 E hE)
  filter_upwards [hall, ae_mass_pos_fin h₁, hσae (ae_mass_pos_fin h₂)] with x hx ⟨h0, ht⟩
    ⟨h0', ht'⟩
  set a := κ₂ (π (σ x)) univ
  set d := κ₁ (π x) univ
  refine ⟨a / d, (ENNReal.div_pos h0' ht).ne', ENNReal.div_ne_top ht' h0, ?_⟩
  have : IsFiniteMeasure (κ₂ (π (σ x))) := ⟨lt_top_iff_ne_top.2 ht'⟩
  refine ext_of_generate_finite 𝒞 hgen (isPiSystem_finI2 _) (fun E hE => ?_) ?_
  · have e := hx E hE
    unfold nrmL at e
    rw [smul_apply, Measure.map_apply σ.measurable (hm𝒞 E hE), smul_eq_mul]
    calc κ₂ (π (σ x)) E = a * (κ₂ (π (σ x)) E / a) := (ENNReal.mul_div_cancel h0' ht').symm
      _ = a * (κ₁ (π x) (σ ⁻¹' E) / d) := by rw [e]
      _ = a / d * κ₁ (π x) (σ ⁻¹' E) := by simp only [div_eq_mul_inv]; ring
  · rw [smul_apply, Measure.map_apply σ.measurable MeasurableSet.univ, smul_eq_mul,
      preimage_univ]
    calc κ₂ (π (σ x)) univ = a := rfl
      _ = a / d * d := (ENNReal.div_mul_cancel h0 ht).symm

/-- the image of a measure with density under a measurable equivalence -/
theorem map_withDensity_equiv (μ : Measure X) (σ : X ≃ᵐ X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map σ = (μ.map σ).withDensity (f ∘ σ.symm) := by
  ext E hE
  rw [Measure.map_apply σ.measurable hE, withDensity_apply _ (σ.measurable hE),
    withDensity_apply _ hE, setLIntegral_map hE (hf.comp σ.symm.measurable) σ.measurable]
  simp

/-- weighting a disintegrated measure by a density weights every leaf by the same density -/
theorem isFiberDisintegration_withDensity (h : IsFiberDisintegration m π β κ) {w : X → ℝ≥0∞}
    (hw : Measurable w) :
    IsFiberDisintegration (m.withDensity w) π β (fun b => (κ b).withDensity w) where
  measurable_proj := h.measurable_proj
  measurable_leaf E hE := by
    simp_rw [withDensity_apply _ hE, ← lintegral_indicator hE]
    exact (Measure.measurable_lintegral (hw.indicator hE)).comp h.measurable_kappa
  measure_eq E hE := by
    have hbind : m = β.bind κ := Measure.ext fun S hS => by
      rw [Measure.bind_apply hS h.measurable_kappa.aemeasurable, h.measure_eq S hS]
    simp_rw [withDensity_apply _ hE]
    rw [hbind, ← lintegral_indicator hE,
      Measure.lintegral_bind h.measurable_kappa.aemeasurable (hw.indicator hE).aemeasurable]
    refine lintegral_congr fun b => ?_
    rw [lintegral_indicator hE]
  fiber b A hA hb := by
    rw [withDensity_apply _ (h.measurable_proj hA)]
    exact setLIntegral_measure_zero _ _ (h.fiber b A hA hb)

/-- a density that is positive and finite everywhere can be cancelled -/
theorem withDensity_cancel {μ ν : Measure X} {v : X → ℝ≥0∞} (hv : Measurable v)
    (h0 : ∀ x, v x ≠ 0) (ht : ∀ x, v x ≠ ∞) (h : μ.withDensity v = ν.withDensity v) : μ = ν := by
  have key : ∀ ρ : Measure X, ρ = (ρ.withDensity v).withDensity v⁻¹ := fun ρ => by
    rw [← withDensity_mul ρ hv hv.inv]
    have : v * v⁻¹ = 1 := funext fun x => ENNReal.mul_inv_cancel (h0 x) (ht x)
    rw [this, withDensity_one]
  rw [key μ, key ν, h]

/-- **Transport of the leaves of a disintegration of a σ-finite measure** (measure theory behind
"Use one version on each fiber and take the common conull set for the countably many deck maps",
tex 2701–2704): if a measurable equivalence `σ` preserves the σ-finite measure `m` and is covered,
almost surely, by a measurable equivalence `τ` of the labels, then for almost every `x` the leaf at
`π (σ x)` is a positive finite multiple of `σ_* κ_{π x}`.  The leaves may be infinite.  Proof:
weight `m` by a positive integrable density `w` (σ-finiteness) and the image by `w ∘ σ⁻¹`; both are
finite and disintegrated by the weighted leaves, `σ` maps one to the other (`ae_leaf_transport₂`),
and the densities cancel (`withDensity_cancel`). -/
theorem ae_leaf_transport_sigma [MeasurableSingletonClass B]
    [MeasurableSpace.CountablyGenerated X] [SigmaFinite m] (h : IsFiberDisintegration m π β κ)
    (σ : X ≃ᵐ X) (hσ : m.map σ = m) (τ : B ≃ᵐ B) (hπσ : ∀ᵐ x ∂m, π (σ x) = τ (π x)) :
    ∀ᵐ x ∂m, ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ κ (π (σ x)) = c • (κ (π x)).map σ := by
  obtain ⟨g, hgpos, hgm, hgint⟩ := exists_pos_lintegral_lt_of_sigmaFinite m one_ne_zero
  set w : X → ℝ≥0∞ := fun x => (g x : ℝ≥0∞) with hwdef
  have hw : Measurable w := hgm.coe_nnreal_ennreal
  have hw0 : ∀ x, w x ≠ 0 := fun x => ENNReal.coe_ne_zero.2 (hgpos x).ne'
  have hwt : ∀ x, w x ≠ ∞ := fun x => ENNReal.coe_ne_top
  set v : X → ℝ≥0∞ := w ∘ σ.symm with hvdef
  have hv : Measurable v := hw.comp σ.symm.measurable
  have hσs : m.map σ.symm = m := by
    conv_lhs => rw [← hσ]
    rw [Measure.map_map σ.symm.measurable σ.measurable]
    have : (σ.symm ∘ σ) = id := funext fun x => σ.symm_apply_apply x
    rw [this, Measure.map_id]
  have hfin₁ : IsFiniteMeasure (m.withDensity w) := isFiniteMeasure_withDensity (ne_top_of_lt hgint)
  have hfin₂ : IsFiniteMeasure (m.withDensity v) := by
    refine isFiniteMeasure_withDensity ?_
    have : ∫⁻ x, v x ∂m = ∫⁻ x, w x ∂m := by
      conv_rhs => rw [← hσs]
      rw [lintegral_map hw σ.symm.measurable]
      rfl
    rw [this]; exact ne_top_of_lt hgint
  have hσ₁₂ : (m.withDensity w).map σ = m.withDensity v := by
    rw [map_withDensity_equiv m σ hw, hσ]
  have hac₁ : m.withDensity w ≪ m := withDensity_absolutelyContinuous _ _
  have hac : m ≪ m.withDensity w :=
    withDensity_absolutelyContinuous' hw.aemeasurable (Eventually.of_forall hw0)
  have key := ae_leaf_transport₂ (isFiberDisintegration_withDensity h hw)
    (isFiberDisintegration_withDensity h hv) σ hσ₁₂ τ (hac₁.ae_le hπσ)
  filter_upwards [hac.ae_le key] with x ⟨c, hc0, hct, hx⟩
  refine ⟨c, hc0, hct, withDensity_cancel hv (fun y => hw0 _) (fun y => hwt _) ?_⟩
  rw [hx, map_withDensity_equiv _ σ hw, withDensity_smul_measure]

end LeafTransport

end In717Repair

namespace Thm18
namespace StratumInputs

open Dynamics Moduli LabelMeas SectionToBox ExperimentCore StratumExp Glue18 Meas77
  BackwardMoments In717Repair

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

variable (I : StratumInputs 𝔐 μ)

/-- **The data of the step "A field with `r = 1`, `α ≥ 0`" for the (infinite, σ-finite) counting
lift**: Corollary 4.5 is used through `hret`, a statement downstairs (integrals against the
counting lift would be meaningless for an infinite measure). It is replaced by `hret` (Corollary
4.5, "the projected backward averages of `η`", read on events of finite mass of the cover,
`In717Repair.ReturnsL`; G: "properness of the finite cover", tex 2782–2784). The sheets are
`OneSheetM`, for the counting lift itself (their masses are bounded by `O_le`, not by a total
mass). -/
structure FieldOnePosDataB (η : Measure (unitAreaLocus A)) (α : ℝ) (ξ0 : I.G.Mt → ℝ) where
  κr : ℝ
  hκr : 0 < κr
  Y : Type
  Z : Type
  [tY : TopologicalSpace Y]
  [mY : MeasurableSpace Y]
  [mZ : MeasurableSpace Z]
  φ : ℕ → I.G.Mt → Y
  ρ : ℤ → Measure Z
  q : ℕ → Z → I.G.Mt
  hq : ∀ j, Measurable (q j)
  P : ℤ → Z → Z
  ξ : ℤ → Z → ℝ
  ζn : ℤ → Z → ℝ
  hξm : ∀ j, Measurable (ξ j)
  hζnm : ∀ j, Measurable (ζn j)
  χ : Z → ℝ
  χ0 : I.G.Mt → ℝ
  hχ0 : Measurable χ0
  ζ0n : I.G.Mt → ℝ
  hζ0 : Measurable ζ0n
  e : ℕ → I.G.Mt → ℝ
  he : ∀ j, Measurable (e j)
  hdec : ∀ᵐ y ∂(I.G.lift η), Tendsto (fun j : ℕ => Real.exp (κr * j) * e j y) atTop (𝓝 0)
  hret : ReturnsL (I.G.lift η) φ
  hsheets : ∀ C : Set Y, IsCompact C → ∃ (N : ℕ)
    (S : Fin N → Glue18.OneSheetM (I.G.lift η) φ ρ q P ξ ζn ξ0 ζ0n e α χ χ0),
    C ⊆ ⋃ i, (S i).U

attribute [instance] FieldOnePosDataB.tY FieldOnePosDataB.mY FieldOnePosDataB.mZ

/-- **The data of the step "A field with `r = 1`, `α < 0`" for the counting lift**, with Corollary
4.5 in the form `hret` (as in `FieldOnePosDataB`). The downstairs data `μX, ηX, havg` (finite
measures) are unchanged. -/
structure FieldOneNegDataB (η : Measure (unitAreaLocus A)) (α : ℝ) where
  Y : Type
  Z : Type
  X' : Type
  [tY : TopologicalSpace Y]
  [mY : MeasurableSpace Y]
  [mZ : MeasurableSpace Z]
  [tZ : TopologicalSpace Z]
  [pZ : PolishSpace Z]
  [bZ : BorelSpace Z]
  [tX : TopologicalSpace X']
  [t2X : T2Space X']
  [lcX : LocallyCompactSpace X']
  [scX : SecondCountableTopology X']
  [mX : MeasurableSpace X']
  [bX : BorelSpace X']
  φ : ℕ → I.G.Mt → Y
  ρ : ℤ → Measure Z
  q : ℕ → Z → I.G.Mt
  hq : ∀ j, Measurable (q j)
  P : ℤ → Z → Z
  hP : ∀ L : ℕ, Measurable (P L)
  ξ : ℕ → Z → ℝ
  ζn : ℕ → Z → ℝ
  hξm : ∀ j, Measurable (ξ j)
  hζnm : ∀ j, Measurable (ζn j)
  χ : Z → ℝ
  χ0 : I.G.Mt → ℝ
  hχ0 : Measurable χ0
  hζ : ∀ j x, 0 ≤ ζn j x
  ζ0n : I.G.Mt → ℝ
  hζ0 : Measurable ζ0n
  e : ℕ → I.G.Mt → ℝ
  he : ∀ j, Measurable (e j)
  π : Z → X'
  hπ : Measurable π
  μX : Measure X'
  [fμX : IsFiniteMeasure μX]
  [oμX : μX.OuterRegular]
  ηX : ℕ → Measure X'
  [fηX : ∀ k, IsFiniteMeasure (ηX k)]
  qinf : Z → X'
  hqinf : Measurable qinf
  Snull : Set X'
  hnull : μX Snull = 0
  hdec : ∀ᵐ y ∂(I.G.lift η), Tendsto (fun j => e j y) atTop (𝓝 0)
  havg : ∀ j : ℕ, ∀ ψ : CompactlySupportedContinuousMap X' ℝ, (∀ x, 0 ≤ ψ x) →
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ L ∈ Finset.range n, ∫ x, ψ x ∂(ηX (j + (L + 1))))
      atTop (𝓝 (∫ x, ψ x ∂μX))
  hret : ReturnsL (I.G.lift η) φ
  hsheets : ∀ C : Set Y, IsCompact C → ∃ (N : ℕ)
    (S : Fin N → Glue18.NegSheetM (I.G.lift η) φ ρ q P ξ ζn ζ0n e α π ηX qinf Snull χ χ0),
    C ⊆ ⋃ i, (S i).U

attribute [instance] FieldOneNegDataB.tY FieldOneNegDataB.mY FieldOneNegDataB.mZ
  FieldOneNegDataB.tZ FieldOneNegDataB.pZ FieldOneNegDataB.bZ FieldOneNegDataB.tX
  FieldOneNegDataB.t2X FieldOneNegDataB.lcX FieldOneNegDataB.scX FieldOneNegDataB.mX
  FieldOneNegDataB.bX FieldOneNegDataB.fμX FieldOneNegDataB.oμX FieldOneNegDataB.fηX

/-- **"A field with `r = 1`, `α < 0`" on the stratum, for the σ-finite counting lift**. -/
theorem false_of_field_one_neg_B (η : Measure (unitAreaLocus A)) [SigmaFinite (I.G.lift η)]
    (hm0 : I.G.lift η ≠ 0) {α : ℝ} (hα : α < 0) (D : I.FieldOneNegDataB η α) : False := by
  have he : ∀ j, Measurable (Glue18.eOne D.e D.ζ0n j) := fun j =>
    (D.he j).add (measurable_const.mul (continuous_abs.measurable.comp D.hζ0))
  have hdm : ∀ L j, Measurable (Glue18.dispNeg α D.ξ D.ζn L j) := fun L j =>
    (measurable_const.mul (continuous_abs.measurable.comp (D.hξm _))).add
      (measurable_const.mul (D.hζnm _))
  have h0 := ae_chi_eq_zero_L (I.G.lift η) D.φ D.ρ D.q D.hq 1 D.P D.χ D.χ0 D.hχ0
    (Glue18.dispNeg α D.ξ D.ζn) hdm (Glue18.eOne D.e D.ζ0n) he
    (D.hdec.mono fun y hy => Meas77.tendsto_eOne' hy) D.hret (fun C hC => by
      obtain ⟨N, S, hS⟩ := D.hsheets C hC
      exact ⟨N, fun i => (S i).toMultSheet, hS⟩)
  exact false_of_field_one_neg_L (I.G.lift η) hm0 D.φ (fun k : ℕ => D.ρ k) D.q D.hq
    (fun L : ℕ => D.P L) D.hP D.ξ D.ζn D.hξm D.hζ D.ζ0n D.hζ0 D.e D.he hα D.π D.hπ D.μX D.ηX
    D.qinf D.hqinf D.Snull D.hnull D.hdec D.havg D.hret (fun C hC => by
      obtain ⟨N, S, hS⟩ := D.hsheets C hC
      exact ⟨N, fun i => (S i).toNegSheet D.hχ0 h0, hS⟩)

end StratumInputs
end Thm18

namespace Thm18
namespace StratumInputs

open Dynamics Moduli LabelMeas SectionToBox ExperimentCore StratumExp Glue18 Meas77
  BackwardMoments In717Repair

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

variable (I : StratumInputs 𝔐 μ)

/-- **There is no field with `r = 1`, `α < 0`, for the σ-finite counting lift** (data
`FieldOneNegDataB`). -/
theorem ae_h1negB (η : Measure (unitAreaLocus A))
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q] (Θ : I.G.Mt → Measure (ℝ × ℝ × Q))
    [∀ p, IsFiniteMeasureOnCompacts (Θ p)]
    (hΘm : ∀ f : C_c(ℝ × ℝ × Q, ℝ), Measurable fun p => ∫ z, f z ∂(Θ p))
    (hW : ∃ W₀ : Submodule ℝ (ℝ × ℝ), ∀ᵐ p ∂(I.G.lift η), (rayAlgSub (Θ p)).map prRA = W₀)
    (hker : ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Q),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (Θ p) → b = 0 ∧ d = 0)
    [SigmaFinite (I.G.lift η)] (hm0 : I.G.lift η ≠ 0)
    (hdata : ∀ α : ℝ, α < 0 → ∀ Fv : I.G.Mt → ℝ × ℝ × ℝ × Q, Measurable Fv →
      (∀ᵐ p ∂(I.G.lift η), Fv p ∈ rayAlgebra (Θ p) ∧ prRA (Fv p) = (1, α) ∧
        ∀ F ∈ rayAlgebra (Θ p), prRA F = (1, α) → F = Fv p) →
      Nonempty (I.FieldOneNegDataB η α)) :
    ∀ᵐ p ∂(I.G.lift η), ∀ (α b : ℝ) (d : Q), α < 0 →
      ((1 : ℝ), α, b, d) ∉ rayAlgebra (Θ p) := by
  obtain ⟨φ, hφ0, hdet⟩ := exists_determining_seq (E := ℝ × ℝ × Q)
  obtain ⟨qe, hqe⟩ := exists_surjective_nat ℚ
  obtain ⟨W₀, hW⟩ := hW
  have key := ae_forall_not_mem_of_measurable_field (I.G.lift η)
    (fun p F => fieldViol (Θ p) φ qe F) (fun F => measurable_fieldViol Θ hΘm φ qe F)
    (fun p => continuous_fieldViol (Θ p) φ qe) (fun p F => fieldViol_nonneg _ _ _ _)
    (fun p => rayAlgSub (Θ p))
    (fun p => by ext F; exact (fieldViol_eq_zero_iff (Θ p) φ hφ0 hdet hqe F).symm) hker hW
    {v | v.1 = 1 ∧ v.2 < 0} ?_
  · filter_upwards [key] with p hp α b d hα hF
    exact hp _ hF ⟨rfl, hα⟩
  · rintro ⟨v1, α⟩ ⟨hv1, hα⟩ Fv hFvm hFv
    simp only at hv1 hα
    subst hv1
    obtain ⟨D⟩ := hdata α hα Fv hFvm hFv
    exact I.false_of_field_one_neg_B η hm0 hα D

end StratumInputs
end Thm18

end RationalBilliards
