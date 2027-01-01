/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.OrbitClosure.Theorems
import RationalBilliards.OrbitClosure.NullSets

/-!
# Theorem 1.11 on the paper's `M`

Paper v14, tex 494–505: "For every affine invariant manifold `M` as above, the Lyapunov spectrum of
the Kontsevich–Zorich cocycle on `𝒱_a` with respect to `a_t` and `μ` is simple"; tex 749–756: `M` is
the source of the immersion into the stratum, `μ` a measure on it, and "local computations are
carried out on a finite manifold cover of `M` given by a normal torsion-free level structure with
labelled zeros; measures on `M` are lifted to it by counting sheets with orbifold multiplicity".

`Main.theorem_1_11` states the theorem for the level cover, for almost every point and a measurable
choice of marked surfaces.  Here it is stated for `ν`-almost every point of `M` and **every** lift
of it, with the same exponents:

* (D) `SimpleAt`: the condition of `Sat21.SimpleWith` at one point of the level cover;
* `ae_stratum`, `ae_M`: a property of almost every point of the level cover holds, for almost every
  point of `M`, at all points of the level cover over it;
* **`theorem_1_11_M`**.
-/

open Set Filter Topology MeasureTheory Dynamics
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat22M

open Moduli Sat19 Sat21 Sat20U Sec13 Sat19Com Thm18 CoverProper

section General

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- (D) **the numbers `χ` are the exponents at `x` in period charts, each with multiplicity one**:
the condition of `Sat21.SimpleWith` at the point `x`.  In every period chart `e` at `x` the affine
manifold has a tangent space `V`, and there is a full flag `V ∩ ker = F₀ ⊂ F₁ ⊂ ⋯ ⊂ F_{2n+2} = V`
over the relative directions, such that every vector of `F_{j+1}` outside `F_j` has the exponent
`χ (2 n + 1 - j)` in absolute cohomology -/
def SimpleAt (A : X → ℝ) [IsAbelianStratum g κ A] (μ : Measure (unitAreaLocus A)) {n : ℕ}
    (χ : Fin (2 * n + 2) → ℝ) (x : unitAreaLocus A) : Prop :=
  ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, (x : X) ∈ e.source →
    ∃ (V : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ))
      (F : Fin (2 * n + 3) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)),
      KZ.IsTangentSpace A μ.support e (x : X) V ∧
      F 0 = V ⊓ KZ.relDirections A e (x : X) ∧ F (Fin.last _) = V ∧ Monotone F ∧
      (∀ j, Module.finrank ℝ (F j) = Module.finrank ℝ (F 0) + (j : ℕ)) ∧
      ∀ (j : Fin (2 * n + 2)) (v : Fin (abelianPeriodDim g m) → ℝ),
        v ∈ F j.succ → v ∉ F j.castSucc →
          KZ.HasForwardExponent A e (x : X) v (χ (Fin.rev j))

/-- a property of the stratum that holds at the image of almost every point of the level cover holds
almost everywhere for the image of the measure (no measurability is needed: the measure is carried
by a countable union of compact sets) -/
lemma ae_stratum [IsFiniteMeasure μ] (H : 𝔐.CoverGeom) {Q : UStr 𝔐 → Prop}
    (h : ∀ᵐ x ∂μ, Q (uproj 𝔐 x)) : ∀ᵐ z ∂(μ.map (uproj 𝔐)), Q z := by
  have hT := t2Space_uStr H
  have hpol := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  set E := (toMeasurable μ {x | ¬ Q (uproj 𝔐 x)})ᶜ with hEd
  have hE : ∀ x ∈ E, Q (uproj 𝔐 x) := fun x hx =>
    by_contra fun h1 => hx (subset_toMeasurable _ _ h1)
  have hEm : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hE0 : μ Eᶜ = 0 := by rw [hEd, compl_compl, measure_toMeasurable]; exact h
  have hK : ∀ k : ℕ, ∃ K ⊆ E, IsCompact K ∧ μ (E \ K) < ((k : ℝ≥0∞) + 1)⁻¹ := fun k =>
    hEm.exists_isCompact_sdiff_lt (measure_ne_top _ _) (by simp)
  choose K hKE hKc hKm using hK
  have h1 : μ (⋃ k, K k)ᶜ = 0 := by
    have h2 : μ (E \ ⋃ k, K k) = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (a := (ε : ℝ≥0∞)) (by exact_mod_cast hε.ne')
      rw [zero_add]
      refine ((measure_mono (sdiff_subset_sdiff_right (subset_iUnion K k))).trans
        (hKm k).le).trans (le_trans ?_ hk.le)
      exact ENNReal.inv_le_inv.2 le_self_add
    refine measure_mono_null (t := Eᶜ ∪ (E \ ⋃ k, K k)) (fun x hx => ?_)
      (measure_union_null hE0 h2)
    by_cases h3 : x ∈ E
    · exact Or.inr ⟨h3, hx⟩
    · exact Or.inl h3
  have h2 : MeasurableSet (uproj 𝔐 '' ⋃ k, K k) := by
    rw [image_iUnion]
    exact MeasurableSet.iUnion fun k =>
      ((hKc k).image (continuous_uproj 𝔐)).isClosed.measurableSet
  have h3 : ∀ᵐ z ∂(μ.map (uproj 𝔐)), z ∈ uproj 𝔐 '' ⋃ k, K k :=
    (ae_map_iff (continuous_uproj 𝔐).measurable.aemeasurable h2).2
      (measure_mono_null (compl_subset_compl.2 (subset_preimage_image _ _)) h1)
  filter_upwards [h3] with z hz
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  exact hE x (hKE k hk)

/-- the exponents of the Hodge norm do not depend on the point of the marked cover over `x` -/
lemma hodge_all_lifts (C : CovDat (mkData 𝔐) μ) {x : unitAreaLocus A} (hx : Sat19Br.Sng C.mc x)
    {p : C.mc.Mt} (hp : C.mc.pr p = x) {ι : Type*} {χ : ι → ℝ}
    (h : (∀ a : Fin C.mc.V₀.N → ℝ, a ≠ 0 → ∃ i, Tendsto (fun k : ℕ =>
        Real.log (Sat19St.nq C (SL2.aSL k • p) a) / k) atTop (𝓝 (χ i))) ∧
      ∀ i, ∃ a : Fin C.mc.V₀.N → ℝ, a ≠ 0 ∧ Tendsto (fun k : ℕ =>
        Real.log (Sat19St.nq C (SL2.aSL k • p) a) / k) atTop (𝓝 (χ i)))
    {q : C.mc.Mt} (hq : C.mc.pr q = x) :
    (∀ a : Fin C.mc.V₀.N → ℝ, a ≠ 0 → ∃ i, Tendsto (fun k : ℕ =>
        Real.log (Sat19St.nq C (SL2.aSL k • q) a) / k) atTop (𝓝 (χ i))) ∧
      ∀ i, ∃ a : Fin C.mc.V₀.N → ℝ, a ≠ 0 ∧ Tendsto (fun k : ℕ =>
        Real.log (Sat19St.nq C (SL2.aSL k • q) a) / k) atTop (𝓝 (χ i)) := by
  obtain ⟨γ, rfl⟩ := hx.fib hp hq
  have h1 : ∀ (k : ℕ) (b : Fin C.mc.V₀.N → ℝ),
      Sat19St.nq C (SL2.aSL k • γ • p) (Sat19St.rA C γ b) = Sat19St.nq C (SL2.aSL k • p) b :=
    fun k b => by rw [← C.mc.deck_comm, Sat19St.nq_deck]
  have hinj : Function.Injective (Sat19St.rA C γ) := by
    refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
    by_contra hne
    have h2 := Sat19St.nq_pos C (SL2.aSL (0 : ℕ) • p) hne
    rw [← h1, hb] at h2
    have h3 := Sat19St.nq_smul C (SL2.aSL (0 : ℕ) • γ • p) 0 0
    rw [zero_smul, abs_zero, zero_mul] at h3
    exact h2.ne' h3
  have hsurj := LinearMap.injective_iff_surjective.1 hinj
  constructor
  · intro a ha
    obtain ⟨b, rfl⟩ := hsurj a
    obtain ⟨i, hi⟩ := h.1 b fun hb => ha (by rw [hb, map_zero])
    exact ⟨i, by simpa only [h1] using hi⟩
  · intro i
    obtain ⟨b, hb, hi⟩ := h.2 i
    exact ⟨Sat19St.rA C γ b, fun h2 => hb (hinj (by rw [h2, map_zero])),
      by simpa only [h1] using hi⟩

end General

variable {g m : ℕ} {κ : Fin m → ℕ}

/-- a property of almost every point of the level cover holds, for almost every point of `M`, at all
points of the level cover over it -/
theorem ae_M (P : StratumPt g κ) {μ : Measure (unitAreaLocus P.A)}
    (hμ : IsOrbitMeasure g κ P.x μ) {ν : Measure (MSp P)}
    (hν : ν.map OrbitSrc.imm = μ.map (uproj P.𝔐)) {Q : unitAreaLocus P.A → Prop}
    (hQ : ∀ᵐ x ∂μ, Q x) : ∀ᵐ n ∂ν, ∀ x ∈ μ.support, uproj P.𝔐 x = n.imm → Q x := by
  obtain ⟨G, hG⟩ := exists_dev P hμ
  have H := P.cover.toCoverGeom
  have hprob := hμ.affine.isProbabilityMeasure
  have h1 := ae_stratum (𝔐 := P.𝔐) (Q := fun z => ∀ x ∈ μ.support, uproj P.𝔐 x = z → Q x) H
    (ae_partner hμ.affine H hG.prop hQ)
  rw [← hν] at h1
  exact ae_of_ae_map (continuous_imm H hG).measurable.aemeasurable h1

/-- **Theorem 1.11 (Simplicity) on `M`** (tex 494–505, 749–756).  `ν` is the affine measure on `M`.
There is one list `1 = χ 0 > χ 1 > ⋯ > χ (2 n + 1) = -1`, symmetric, of `2 n + 2 = dim 𝒱_a` numbers
such that for `ν`-almost every point `X` of `M`

* there are marked surfaces `p` over `X` (`C.mc` is the marked cover of the orbit closure,
  constructed), and for **every** one the Hodge norm of every nonzero class of `𝒱_a` grows along
  `a_t p` at one of the rates `χ i`, and each `χ i` is the rate of a nonzero class;
* at **every** point `x` of the level cover over `X` that lies in the orbit closure, the `χ i` are
  the exponents in period charts, with a full flag of the tangent space (`SimpleAt`).

As in `Main.theorem_1_11` the rates of the Hodge norm are along the times `k = 0, 1, 2, …`, and
those in period charts along the times at which the geodesic returns. -/
theorem theorem_1_11_M (P : StratumPt g κ) (ho : IsOrdinary g κ) {μ : Measure (unitAreaLocus P.A)}
    (hμ : IsOrbitMeasure g κ P.x μ) {ν : Measure (MSp P)}
    (hν : ν.map OrbitSrc.imm = μ.map (uproj P.𝔐)) :
    ∃ (n : ℕ) (χ : Fin (2 * n + 2) → ℝ), StrictAnti χ ∧ χ 0 = 1 ∧ (∀ i, χ (Fin.rev i) = -χ i) ∧
      ∃ C : CovDat (mkData P.𝔐) μ, 2 * n + 2 = C.mc.V₀.N ∧
        ∀ᵐ X ∂ν, (∃ p : C.mc.Mt, uproj P.𝔐 (C.mc.pr p) = X.imm) ∧
          (∀ p : C.mc.Mt, uproj P.𝔐 (C.mc.pr p) = X.imm →
            (∀ a : Fin C.mc.V₀.N → ℝ, a ≠ 0 → ∃ i, Tendsto (fun k : ℕ =>
              Real.log (Sat19St.nq C (SL2.aSL k • p) a) / k) atTop (𝓝 (χ i))) ∧
            ∀ i, ∃ a : Fin C.mc.V₀.N → ℝ, a ≠ 0 ∧ Tendsto (fun k : ℕ =>
              Real.log (Sat19St.nq C (SL2.aSL k • p) a) / k) atTop (𝓝 (χ i))) ∧
          ∀ x ∈ μ.support, uproj P.𝔐 x = X.imm →
            SimpleAt (g := g) (m := m) (κ := κ) P.A μ χ x := by
  obtain ⟨n, χ, h1, h2, h3, h4, C, σ, h5, -, hσ, h6⟩ :=
    Sat21.theorem_1_11 ho.1 ho.2 P.𝔐 hμ.affine hμ.ergodic
  refine ⟨n, χ, h1, h2, h3, C, h5, ?_⟩
  have h7 := h6.and (Sat19Br.ae_sng C.mc hμ.affine)
  have h8 : ∀ᵐ x ∂μ, ∀ p : C.mc.Mt, C.mc.pr p = x →
      (∀ a : Fin C.mc.V₀.N → ℝ, a ≠ 0 → ∃ i, Tendsto (fun k : ℕ =>
        Real.log (Sat19St.nq C (SL2.aSL k • p) a) / k) atTop (𝓝 (χ i))) ∧
      ∀ i, ∃ a : Fin C.mc.V₀.N → ℝ, a ≠ 0 ∧ Tendsto (fun k : ℕ =>
        Real.log (Sat19St.nq C (SL2.aSL k • p) a) / k) atTop (𝓝 (χ i)) :=
    h7.mono fun x hx p hp => hodge_all_lifts C hx.2 (hσ x hx.2.1) hx.1 hp
  have h9 : ∀ᵐ X ∂ν, ∃ p : C.mc.Mt, uproj P.𝔐 (C.mc.pr p) = X.imm := by
    refine Eventually.of_forall fun X => ?_
    obtain ⟨G, hG⟩ := exists_dev P hμ
    obtain ⟨p, rfl⟩ := surjective_toM P.cover.toCoverGeom hG X
    obtain ⟨q, hq⟩ := C.mc.pr_surj _ (G.pr_mem p)
    exact ⟨q, congrArg (uproj P.𝔐) hq⟩
  have h4' : ∀ᵐ x ∂μ, SimpleAt (g := g) (m := m) (κ := κ) P.A μ χ x := h4
  filter_upwards [h9, ae_M P hμ hν h8, ae_M P hμ hν h4'] with X a1 a2 a3
  exact ⟨a1, fun p hp => a2 _ (C.mc.pr_mem p) hp p rfl, a3⟩

end Sat22M
end RationalBilliards
