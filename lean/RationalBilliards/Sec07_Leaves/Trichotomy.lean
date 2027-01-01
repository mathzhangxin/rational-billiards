/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Closed subgroups of Euclidean spaces: lines, discreteness, and the trichotomy

Section 7 of the paper considers the closed group `J` of translations of `ℝ ⊕ Q` (the scalar line
plus a Euclidean space `Q`) preserving a measure up to scalar.  This file contains the elementary
structure theory of closed subgroups of finite-dimensional real vector spaces used there.

* `lineal J` is the largest linear subspace contained in an additive subgroup `J` (for a closed
  subgroup of a finite-dimensional space this is the identity component).
* `line_mem_of_tendsto_zero`: if a closed subgroup contains nonzero elements `v n → 0` whose
  directions converge to `u`, then `ℝ u ⊆ J`, because the integer multiples `⌊t / ‖v n‖⌋ • v n`
  converge to `t • u`.
* `discreteAtZero_iff_lineal_eq_bot`: a closed subgroup of a finite-dimensional space is discrete
  at zero iff it contains no line (compactness of the unit sphere).
* `trichotomy`, `trichotomy_cases` (Corollary 7.15): if `J ⊆ ℝ × Q` is closed and `J ∩ Q` is
  discrete at zero, then `lineal J` is zero, the scalar line, or a line `ℝ (1, q)` with `q ≠ 0`.
  Indeed the first projection is injective on `lineal J`: a vector `(0, q) ∈ lineal J` with
  `q ≠ 0` would give arbitrarily small nonzero elements `(0, t • q)` of `J ∩ Q`.
-/

namespace RationalBilliards

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- the largest linear subspace contained in an additive subgroup (for a closed subgroup of a
finite-dimensional space this is its identity component) -/
def lineal (J : AddSubgroup E) : Submodule ℝ E where
  carrier := {v | ∀ t : ℝ, t • v ∈ J}
  add_mem' := by
    intro a b ha hb t
    rw [smul_add]
    exact J.add_mem (ha t) (hb t)
  zero_mem' := by
    intro t
    rw [smul_zero]
    exact J.zero_mem
  smul_mem' := by
    intro c v hv t
    rw [smul_smul]
    exact hv _

lemma mem_lineal {J : AddSubgroup E} {v : E} : v ∈ lineal J ↔ ∀ t : ℝ, t • v ∈ J := Iff.rfl

lemma lineal_le (J : AddSubgroup E) : ((lineal J : Set E)) ⊆ J := by
  intro v hv
  have h := mem_lineal.1 hv 1
  rwa [one_smul] at h

/-- a subgroup is discrete at zero -/
def DiscreteAtZero (J : AddSubgroup E) : Prop := ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ J, ‖v‖ < ε → v = 0

/-- **small elements generate lines**: if a closed subgroup contains nonzero elements `v n → 0`
whose directions `v n / ‖v n‖` converge to `u`, then the whole line `ℝ u` lies in the subgroup -/
theorem line_mem_of_tendsto_zero (J : AddSubgroup E) (hJ : IsClosed (J : Set E)) {v : ℕ → E}
    (hv : ∀ n, v n ∈ J) (hv0 : ∀ n, v n ≠ 0) (hlim : Filter.Tendsto v Filter.atTop (nhds 0))
    {u : E} (hu : Filter.Tendsto (fun n => (‖v n‖)⁻¹ • v n) Filter.atTop (nhds u)) :
    u ∈ lineal J := by
  rw [mem_lineal]
  intro t
  have hnorm : Tendsto (fun n => ‖v n‖) atTop (𝓝 0) := by
    simpa using hlim.norm
  have hpos : ∀ n, 0 < ‖v n‖ := fun n => norm_pos_iff.2 (hv0 n)
  -- the coefficients `⌊t / ‖v n‖⌋ * ‖v n‖` converge to `t`
  have hc : Tendsto (fun n => (⌊t / ‖v n‖⌋ : ℝ) * ‖v n‖) atTop (𝓝 t) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hnorm
    have hr := hpos n
    have h1 := Int.floor_le (t / ‖v n‖)
    have h2 := Int.lt_floor_add_one (t / ‖v n‖)
    have h3 : t / ‖v n‖ * ‖v n‖ = t := div_mul_cancel₀ t hr.ne'
    have h4 := mul_nonneg (sub_nonneg.2 h1) hr.le
    have h5 := mul_nonneg (sub_nonneg.2 h2.le) hr.le
    rw [Real.dist_eq, abs_le]
    constructor <;> nlinarith
  have key : Tendsto (fun n => (⌊t / ‖v n‖⌋ : ℤ) • v n) atTop (𝓝 (t • u)) := by
    refine (hc.smul hu).congr fun n => ?_
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hpos n).ne', mul_one, Int.cast_smul_eq_zsmul]
  exact hJ.mem_of_tendsto key (Eventually.of_forall fun n => J.zsmul_mem (hv n) _)

/-- a closed subgroup of a finite-dimensional space is discrete at zero iff it contains no line -/
theorem discreteAtZero_iff_lineal_eq_bot [FiniteDimensional ℝ E] (J : AddSubgroup E)
    (hJ : IsClosed (J : Set E)) : DiscreteAtZero J ↔ lineal J = ⊥ := by
  constructor
  · rintro ⟨ε, hε, h⟩
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    by_contra hv0
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have ht : 0 < ε / (2 * ‖v‖) := by positivity
    have h1 := h ((ε / (2 * ‖v‖)) • v) (mem_lineal.1 hv _) (by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      have h2 : ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp
      rw [h2]
      linarith)
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact ht.ne' h2
    · exact hv0 h2
  · intro hbot
    by_contra hnd
    have hex : ∀ n : ℕ, ∃ v ∈ J, ‖v‖ < 1 / ((n : ℝ) + 1) ∧ v ≠ 0 := by
      intro n
      by_contra hcon
      apply hnd
      refine ⟨1 / ((n : ℝ) + 1), by positivity, fun v hv hlt => ?_⟩
      by_contra hne
      exact hcon ⟨v, hv, hlt, hne⟩
    choose v hvJ hvlt hv0 using hex
    have hlim : Tendsto v atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => (hvlt n).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hsph : ∀ n, (‖v n‖)⁻¹ • v n ∈ Metric.sphere (0 : E) 1 := by
      intro n
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv0 n))]
    obtain ⟨u, hu, φ, hφ, hφlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hsph
    have hmem := line_mem_of_tendsto_zero J hJ (v := v ∘ φ) (fun n => hvJ _) (fun n => hv0 _)
      (hlim.comp hφ.tendsto_atTop) hφlim
    rw [hbot, Submodule.mem_bot] at hmem
    rw [mem_sphere_zero_iff_norm, hmem, norm_zero] at hu
    exact zero_ne_one hu

section Trichotomy

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- if `J ∩ Q` is discrete at zero, then the first projection is injective on `lineal J` -/
theorem eq_zero_of_mem_lineal_of_fst_eq_zero (J : AddSubgroup (ℝ × Q))
    (hdisc : ∃ ε : ℝ, 0 < ε ∧ ∀ q : Q, ((0 : ℝ), q) ∈ J → ‖q‖ < ε → q = 0)
    {p : ℝ × Q} (hp : p ∈ lineal J) (hp1 : p.1 = 0) : p = 0 := by
  obtain ⟨ε, hε, h⟩ := hdisc
  obtain ⟨a, q⟩ := p
  have ha : a = 0 := hp1
  subst ha
  suffices hq : q = 0 by rw [hq]; rfl
  by_contra hq0
  have hn : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have ht : 0 < ε / (2 * ‖q‖) := by positivity
  have hmem : ((0 : ℝ), (ε / (2 * ‖q‖)) • q) ∈ J := by
    have h1 := mem_lineal.1 hp (ε / (2 * ‖q‖))
    rwa [Prod.smul_mk, smul_zero] at h1
  have h1 := h _ hmem (by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    have h2 : ε / (2 * ‖q‖) * ‖q‖ = ε / 2 := by field_simp
    rw [h2]
    linarith)
  rcases smul_eq_zero.1 h1 with h2 | h2
  · exact ht.ne' h2
  · exact hq0 h2

set_option linter.unusedVariables false in
/-- **Trichotomy (Corollary 7.15 of the paper).**  Let `J` be a closed subgroup of `ℝ × Q` whose
intersection with `Q` is discrete at zero.  Then the largest subspace contained in `J` has
dimension at most one and meets `Q` trivially: it is zero, the scalar line, or a line with both
projections nonzero. -/
theorem trichotomy [FiniteDimensional ℝ Q]
    (J : AddSubgroup (ℝ × Q)) (hJ : IsClosed (J : Set (ℝ × Q)))
    (hdisc : ∃ ε : ℝ, 0 < ε ∧ ∀ q : Q, ((0 : ℝ), q) ∈ J → ‖q‖ < ε → q = 0) :
    Module.finrank ℝ (lineal J) ≤ 1 ∧ ∀ p ∈ lineal J, p.1 = 0 → p = 0 := by
  have hinj : ∀ p ∈ lineal J, p.1 = 0 → p = 0 := fun p hp hp1 =>
    eq_zero_of_mem_lineal_of_fst_eq_zero J hdisc hp hp1
  refine ⟨?_, hinj⟩
  have hf : Function.Injective ((LinearMap.fst ℝ ℝ Q).comp (lineal J).subtype) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (hinj x.1 x.2 hx)
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rwa [Module.finrank_self] at h

/-- the three cases, explicitly -/
theorem trichotomy_cases [FiniteDimensional ℝ Q]
    (J : AddSubgroup (ℝ × Q)) (hJ : IsClosed (J : Set (ℝ × Q)))
    (hdisc : ∃ ε : ℝ, 0 < ε ∧ ∀ q : Q, ((0 : ℝ), q) ∈ J → ‖q‖ < ε → q = 0) :
    lineal J = ⊥ ∨ (lineal J = Submodule.span ℝ {((1 : ℝ), (0 : Q))}) ∨
      ∃ q : Q, q ≠ 0 ∧ lineal J = Submodule.span ℝ {((1 : ℝ), q)} := by
  have hinj : ∀ p ∈ lineal J, p.1 = 0 → p = 0 := (trichotomy J hJ hdisc).2
  by_cases hbot : lineal J = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hp1 : p.1 ≠ 0 := fun h => hp0 (hinj p hp h)
  obtain ⟨q, hq⟩ : ∃ q : Q, q = p.1⁻¹ • p.2 := ⟨_, rfl⟩
  have hmem : ((1 : ℝ), q) ∈ lineal J := by
    have h1 := (lineal J).smul_mem p.1⁻¹ hp
    have h2 : p.1⁻¹ • p = ((1 : ℝ), q) := by
      rw [hq]
      ext
      · simp [hp1]
      · simp
    rwa [h2] at h1
  have hspan : lineal J = Submodule.span ℝ {((1 : ℝ), q)} := by
    apply le_antisymm
    · intro p' hp'
      have h1 : p' - p'.1 • ((1 : ℝ), q) ∈ lineal J :=
        (lineal J).sub_mem hp' ((lineal J).smul_mem _ hmem)
      have h2 := hinj _ h1 (by simp)
      rw [Submodule.mem_span_singleton]
      exact ⟨p'.1, (sub_eq_zero.1 h2).symm⟩
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 hmem
  by_cases hq0 : q = 0
  · left
    rw [hspan, hq0]
  · exact Or.inr ⟨q, hq0, hspan⟩

end Trichotomy

end RationalBilliards
