/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.GrowthWalk

/-!
# Existence of a `U`-invariant lift of a `U`-invariant measure

The paper says: "Obtain a `U`-invariant measure on complete flags of `B` over `ρ` by averaging
over intervals and using compactness of the fibers."  This file formalizes this
Krylov–Bogolyubov argument for a bundle `π : Z → Ω` whose total space carries a proper height
function which is constant on the fibers (`GrowthSetup.exists_invariant_lift`).

Let `ρ` be a `U`-invariant probability measure on `Ω` with finite mean height and `ν₀` any
probability measure on `Z` projecting to `ρ`.  The averages
`ν_n = n⁻¹ ∫_0^n (u_s)_* ν₀ ds` (`GrowthSetup.avg`) have the following properties.

* They project to `ρ` (`map_avg`), as `ρ` is `U`-invariant and `π` is equivariant.
* Hence they all have the same mean height (`lintegral_f_avg`), and by Markov's inequality
  they are tight, the height function being proper.
* They are almost invariant: `|∫ h ∘ u_t dν_n - ∫ h dν_n| ≤ 2 |t| ‖h‖ / n` for bounded
  continuous `h` (`abs_integral_avg_sub_le`).

By Prokhorov's theorem the averages have a limit along an ultrafilter, and this limit is a
`U`-invariant probability measure projecting to `ρ`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards

/-- the uniform probability measure on `(0, n]` -/
private noncomputable def unifIoc (n : ℕ) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) n)

private lemma isProbabilityMeasure_unifIoc {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (unifIoc n) := by
  constructor
  rw [unifIoc, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    smul_eq_mul, ENNReal.ofReal_natCast]
  refine ENNReal.inv_mul_cancel ?_ (ENNReal.natCast_ne_top n)
  exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'

namespace GrowthSetup

variable {Z ι : Type*} [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction SL(2, ℝ) Z] (G : GrowthSetup Z ι)

/-- the average `n⁻¹ ∫_0^n (u_s)_* ν₀ ds` of the measure `ν₀` along the unipotent flow -/
private noncomputable def avg (ν₀ : Measure Z) (n : ℕ) : Measure Z :=
  ((unifIoc n).prod ν₀).map fun p : ℝ × Z => SL2.uSL p.1 • p.2

include G in
private lemma isProbabilityMeasure_avg (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] {n : ℕ}
    (hn : 1 ≤ n) : IsProbabilityMeasure (avg ν₀ n) := by
  have := isProbabilityMeasure_unifIoc hn
  exact (Measure.isProbabilityMeasure_map_iff G.act_cont_u.measurable.aemeasurable).2
    inferInstance

/-! ### Almost invariance of the averages -/

include G in
/-- integrals for the averaged measure, as interval integrals -/
private lemma integral_avg (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] {n : ℕ} (hn : 1 ≤ n)
    (h : BoundedContinuousFunction Z ℝ) :
    ∫ z, h z ∂(avg ν₀ n) = (n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..n, ∫ z, h (SL2.uSL s • z) ∂ν₀ := by
  have := isProbabilityMeasure_unifIoc hn
  rw [avg, integral_map G.act_cont_u.measurable.aemeasurable
    h.continuous.aestronglyMeasurable]
  have hint : Integrable (fun p : ℝ × Z => h (SL2.uSL p.1 • p.2)) ((unifIoc n).prod ν₀) :=
    (integrable_const ‖h‖).mono'
      (h.continuous.measurable.comp G.act_cont_u.measurable).aestronglyMeasurable
      (ae_of_all _ fun p => h.norm_coe_le_norm _)
  rw [integral_prod _ hint, unifIoc, integral_smul_measure,
    intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
  simp [ENNReal.toReal_inv]

include G in
/-- The averages are almost invariant under the unipotent flow. -/
private lemma abs_integral_avg_sub_le (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] {n : ℕ}
    (hn : 1 ≤ n) (h : BoundedContinuousFunction Z ℝ) (t : ℝ) :
    |∫ z, h (SL2.uSL t • z) ∂(avg ν₀ n) - ∫ z, h z ∂(avg ν₀ n)| ≤ 2 * |t| * ‖h‖ / n := by
  set φ : ℝ → ℝ := fun s => ∫ z, h (SL2.uSL s • z) ∂ν₀ with hφ
  have hφb : ∀ s, ‖φ s‖ ≤ ‖h‖ := fun s => by
    refine (norm_integral_le_of_norm_le_const (C := ‖h‖)
      (ae_of_all _ fun z => h.norm_coe_le_norm _)).trans ?_
    simp
  have hφm : StronglyMeasurable φ :=
    StronglyMeasurable.integral_prod_right (f := fun (s : ℝ) (z : Z) => h (SL2.uSL s • z))
      (h.continuous.measurable.comp G.act_cont_u.measurable).stronglyMeasurable
  have hφi : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b => by
    rw [intervalIntegrable_iff]
    exact Measure.integrableOn_of_bounded (M := ‖h‖) measure_Ioc_lt_top.ne
      hφm.aestronglyMeasurable (ae_of_all _ hφb)
  have h1 := G.integral_avg ν₀ hn h
  have h2 := G.integral_avg ν₀ hn
    (h.compContinuous ⟨fun z => SL2.uSL t • z, G.act_cont (SL2.uSL t)⟩)
  have h2' : ∫ z, h (SL2.uSL t • z) ∂(avg ν₀ n) = (n : ℝ)⁻¹ * ∫ s in t..(t + n), φ s := by
    have e := intervalIntegral.integral_comp_add_left (a := 0) (b := (n : ℝ)) φ t
    rw [add_zero] at e
    rw [← e]
    refine h2.trans ?_
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, hφ,
      ← mul_smul, SL2.uSL_mul]
  rw [h2', h1, ← mul_sub,
    intervalIntegral.integral_interval_sub_interval_comm (hφi _ _) (hφi _ _) (hφi _ _)]
  have e1 : |∫ s in t..0, φ s| ≤ ‖h‖ * |t| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := 0)
      (f := φ) (C := ‖h‖) (fun s _ => hφb s)
    simpa using this
  have e2 : |∫ s in (t + n)..n, φ s| ≤ ‖h‖ * |t| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t + n) (b := n)
      (f := φ) (C := ‖h‖) (fun s _ => hφb s)
    simpa using this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_mul, abs_inv, Nat.abs_cast, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hn0.le)
  calc |(∫ s in t..0, φ s) - ∫ s in (t + n)..n, φ s|
      ≤ |∫ s in t..0, φ s| + |∫ s in (t + n)..n, φ s| := abs_sub _ _
    _ ≤ 2 * |t| * ‖h‖ := by linarith

/-! ### The projection and the mean height of the averages -/

variable {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [MulAction SL(2, ℝ) Ω]

include G in
/-- The averages of a lift of a `U`-invariant measure `ρ` project to `ρ`. -/
private lemma map_avg (hΩ : ∀ g : SL(2, ℝ), Measurable fun x : Ω => g • x)
    (π : Z → Ω) (hπ : Continuous π) (hπ_eq : ∀ (g : SL(2, ℝ)) (z : Z), π (g • z) = g • π z)
    (ρ : Measure Ω) (hρ : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ)
    (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hν₀ : ν₀.map π = ρ) {n : ℕ} (hn : 1 ≤ n) :
    (avg ν₀ n).map π = ρ := by
  have := isProbabilityMeasure_unifIoc hn
  ext B hB
  rw [Measure.map_apply hπ.measurable hB, avg,
    Measure.map_apply G.act_cont_u.measurable (hπ.measurable hB),
    Measure.prod_apply (G.act_cont_u.measurable (hπ.measurable hB))]
  have key : ∀ s : ℝ, ν₀ (Prod.mk s ⁻¹'
      ((fun p : ℝ × Z => SL2.uSL p.1 • p.2) ⁻¹' (π ⁻¹' B))) = ρ B := fun s => by
    have e : Prod.mk s ⁻¹' ((fun p : ℝ × Z => SL2.uSL p.1 • p.2) ⁻¹' (π ⁻¹' B)) =
        π ⁻¹' ((fun x : Ω => SL2.uSL s • x) ⁻¹' B) := by
      ext z
      simp [hπ_eq]
    rw [e, ← Measure.map_apply hπ.measurable (hΩ _ hB), hν₀, ← Measure.map_apply (hΩ _) hB,
      hρ]
  simp [key]

include G in
/-- The averages have the mean height of `ρ`. -/
private lemma lintegral_f_avg (hΩ : ∀ g : SL(2, ℝ), Measurable fun x : Ω => g • x)
    (π : Z → Ω) (hπ : Continuous π) (hπ_eq : ∀ (g : SL(2, ℝ)) (z : Z), π (g • z) = g • π z)
    (fΩ : Ω → ℝ≥0∞) (hfΩ : Measurable fΩ) (hf : ∀ z, G.f G.a₀ z = fΩ (π z))
    (ρ : Measure Ω) (hρ : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ)
    (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hν₀ : ν₀.map π = ρ) {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ z, G.f G.a₀ z ∂(avg ν₀ n) = ∫⁻ x, fΩ x ∂ρ := by
  have e := G.map_avg hΩ π hπ hπ_eq ρ hρ ν₀ hν₀ hn
  rw [← e, lintegral_map hfΩ hπ.measurable]
  simp only [hf]

/-! ### The invariant lift -/

/-- **Existence of a `U`-invariant lift.**  Let `π : Z → Ω` be a continuous equivariant map,
`ρ` a `U`-invariant probability measure on `Ω` with finite mean height, and `ν₀` any lift of `ρ`
to `Z`.  Then there is a `U`-invariant probability measure on `Z` projecting to `ρ`. -/
theorem exists_invariant_lift (hΩ : ∀ g : SL(2, ℝ), Measurable fun x : Ω => g • x)
    (π : Z → Ω) (hπ : Continuous π) (hπ_eq : ∀ (g : SL(2, ℝ)) (z : Z), π (g • z) = g • π z)
    (fΩ : Ω → ℝ≥0∞) (hfΩ : Measurable fΩ) (hf : ∀ z, G.f G.a₀ z = fΩ (π z))
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (hρ : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) (hρf : ∫⁻ x, fΩ x ∂ρ ≠ ∞)
    (ν₀ : Measure Z) [IsProbabilityMeasure ν₀] (hν₀ : ν₀.map π = ρ) :
    ∃ ν : Measure Z, IsProbabilityMeasure ν ∧
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) ∧ ν.map π = ρ := by
  have h1 : ∀ k : ℕ, 1 ≤ k + 1 := fun k => Nat.le_add_left 1 k
  have hprob : ∀ k : ℕ, IsProbabilityMeasure (avg ν₀ (k + 1)) := fun k =>
    G.isProbabilityMeasure_avg ν₀ (h1 k)
  set μs : ℕ → ProbabilityMeasure Z := fun k => ⟨avg ν₀ (k + 1), hprob k⟩ with hμsdef
  have hμs : ∀ k, (μs k : Measure Z) = avg ν₀ (k + 1) := fun _ => rfl
  have hfm : Measurable (G.f G.a₀) := by
    have e : G.f G.a₀ = fΩ ∘ π := funext hf
    rw [e]
    exact hfΩ.comp hπ.measurable
  -- tightness, from Markov's inequality and the properness of the height function
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure Z) : Measure Z) | μ ∈ Set.range μs} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    rcases eq_or_ne ε ∞ with rfl | hεtop
    · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
    set I : ℝ≥0∞ := ∫⁻ x, fΩ x ∂ρ with hI
    set L : ℝ≥0∞ := I / ε + 1 with hL
    have hLtop : L ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top hρf hε.ne', ENNReal.one_ne_top⟩
    have hL0 : L ≠ 0 := (lt_of_lt_of_le zero_lt_one le_add_self).ne'
    have hIL : I ≤ L * ε := by
      rw [hL, add_mul, ENNReal.div_mul_cancel hε.ne' hεtop]
      exact le_self_add
    refine ⟨{z | G.f G.a₀ z ≤ L}, G.f_proper L hLtop, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    have hcompl : {z | G.f G.a₀ z ≤ L}ᶜ ⊆ {z | L ≤ G.f G.a₀ z} := fun z hz => by
      have hz' : ¬ G.f G.a₀ z ≤ L := hz
      exact (not_le.1 hz').le
    have hmark := mul_meas_ge_le_lintegral (μ := avg ν₀ (k + 1)) hfm L
    rw [G.lintegral_f_avg hΩ π hπ hπ_eq fΩ hfΩ hf ρ hρ ν₀ hν₀ (h1 k)] at hmark
    rw [hμs k]
    exact (measure_mono hcompl).trans ((ENNReal.mul_le_mul_iff_right hL0 hLtop).1 (hmark.trans hIL))
  -- a limit along an ultrafilter
  have hcomp := isCompact_closure_of_isTightMeasureSet htight
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hmem : closure (Set.range μs) ∈ 𝒰.map μs := by
    rw [Ultrafilter.mem_map]
    exact Filter.mem_of_superset Filter.univ_mem fun k _ =>
      subset_closure (Set.mem_range_self k)
  obtain ⟨μlim, -, hlim'⟩ := hcomp.ultrafilter_le_nhds' (𝒰.map μs) hmem
  have hlim : Tendsto μs (𝒰 : Filter ℕ) (𝓝 μlim) := hlim'
  refine ⟨(μlim : Measure Z), inferInstance, fun t => ?_, ?_⟩
  · -- invariance of the limit
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun h => ?_
    rw [integral_map (G.act_cont _).measurable.aemeasurable h.continuous.aestronglyMeasurable]
    set ht : BoundedContinuousFunction Z ℝ :=
      h.compContinuous ⟨fun z => SL2.uSL t • z, G.act_cont (SL2.uSL t)⟩ with hht
    have hhtcoe : ∀ z, ht z = h (SL2.uSL t • z) := fun _ => rfl
    have hlimh := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) h
    have hlimt := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) ht
    have hzero : Tendsto (fun k : ℕ => 2 * |t| * ‖h‖ / ((k + 1 : ℕ) : ℝ)) (𝒰 : Filter ℕ)
        (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (2 * |t| * ‖h‖)).comp
        (tendsto_add_atTop_nat 1)).mono_left h𝒰
    have hdiff : ∫ z, ht z ∂(μlim : Measure Z) - ∫ z, h z ∂(μlim : Measure Z) = 0 := by
      refine abs_eq_zero.1 (le_antisymm
        (le_of_tendsto_of_tendsto' (hlimt.sub hlimh).abs hzero fun k => ?_) (abs_nonneg _))
      rw [hμs k]
      simp only [hhtcoe]
      exact G.abs_integral_avg_sub_le ν₀ (h1 k) h t
    simp only [hhtcoe] at hdiff
    linarith
  · -- the projection of the limit
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun h => ?_
    rw [integral_map hπ.measurable.aemeasurable h.continuous.aestronglyMeasurable]
    set hp : BoundedContinuousFunction Z ℝ := h.compContinuous ⟨π, hπ⟩ with hhp
    have hhpcoe : ∀ z, hp z = h (π z) := fun _ => rfl
    have hlimp := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) hp
    have hconst : ∀ k, ∫ z, hp z ∂(μs k : Measure Z) = ∫ x, h x ∂ρ := fun k => by
      have e := G.map_avg hΩ π hπ hπ_eq ρ hρ ν₀ hν₀ (h1 k)
      rw [hμs k, ← e,
        integral_map hπ.measurable.aemeasurable h.continuous.aestronglyMeasurable]
      rfl
    simp only [hconst] at hlimp
    have := tendsto_nhds_unique hlimp tendsto_const_nhds
    simp only [hhpcoe] at this
    exact this

end GrowthSetup

end RationalBilliards
