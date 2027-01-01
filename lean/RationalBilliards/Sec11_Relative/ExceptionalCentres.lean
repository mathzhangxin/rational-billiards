/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.InitialLaws

/-!
# The exceptional centres of Lemma 11.6

The upper bounds in the proof of Lemma 11.6 hold off a set of centres of small measure: those where
the transport by `a_R` is large in degree `i` (`badA`), the start shear is large (`badU`), or the
transported splitting is not contracted (`badS`); `Exc115InC.bad` is their union. Paper: tex
4758–4759, 4752–4754, 4701–4702.
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

namespace RationalBilliards
namespace RelCocyclePin

/-! ## 1. Bad centers defined from a transport cocycle -/

section Bad

variable {Zc : Type*} {d : ℕ}

/-- **centers whose transport `a_R` is large in degree `i`**: the exterior norm of degree `i`
of `Tr(a_R, z)` exceeds `thr` (the exceptional set of the degree `d₀ - 1` bound of Lemma 5.5 at
time `R`) -/
def badA (Tr : SL(2, ℝ) → Zc → Matrix (Fin d) (Fin d) ℝ) (i : ℕ) (R thr : ℝ) : Set Zc :=
  {z | thr < Real.sqrt (extNormSq i (Tr (SL2.aSL R) z))}

/-- **centers with a large start shear**: for some `σ ∈ [-1, 1]` the exterior norm of degree
`i` of `Tr(u_σ, z)` exceeds `thr` (the exceptional set of the bounded-time shear at the start,
Lemma 5.2) -/
def badU (Tr : SL(2, ℝ) → Zc → Matrix (Fin d) (Fin d) ℝ) (i : ℕ) (thr : ℝ) : Set Zc :=
  {z | ∃ σ ∈ Icc (-1 : ℝ) 1, thr < Real.sqrt (extNormSq i (Tr (SL2.uSL σ) z))}

/-- **centers where the transported splitting is not contracted**: for some coefficient `θ`
with `‖θ‖ ≤ Cθ` the vector `Tr(a_R, z) Sc(z) θ` is longer than `thr` (the exceptional set of
the bound `‖T_R S^{[j]}‖_J ≤ e^{-(λ_n - ε)R}` derived from the prefix estimate, Lemma 5.8) -/
def badS (Tr : SL(2, ℝ) → Zc → Matrix (Fin d) (Fin d) ℝ) {q : ℕ}
    (Sc : Zc → Matrix (Fin d) (Fin q) ℝ) (Cθ R thr : ℝ) : Set Zc :=
  {z | ∃ θ : Fin q → ℝ, eucl θ ≤ Cθ ∧ thr < eucl (Tr (SL2.aSL R) z *ᵥ (Sc z *ᵥ θ))}

/-- the Gram determinant of a unit frame transported by a product of two matrices is bounded by
the product of the squared exterior norms (Cauchy–Binet, `gramDet_mul_le_extNormSq`) -/
lemma gramDet_mul_mul_le {i : ℕ} (Ta Tu : Matrix (Fin d) (Fin d) ℝ)
    (Mc : Matrix (Fin d) (Fin i) ℝ) (hMc : gramDet Mc = 1) {a u : ℝ}
    (hA : Real.sqrt (extNormSq i Ta) ≤ a) (hU : Real.sqrt (extNormSq i Tu) ≤ u) :
    gramDet (Ta * Tu * Mc) ≤ (a * u) ^ 2 := by
  have hA2 : extNormSq i Ta ≤ a ^ 2 := by
    rw [← Real.sq_sqrt (extNormSq_nonneg Ta)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hA 2
  have hU2 : extNormSq i Tu ≤ u ^ 2 := by
    rw [← Real.sq_sqrt (extNormSq_nonneg Tu)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hU 2
  rw [Matrix.mul_assoc]
  calc gramDet (Ta * (Tu * Mc)) ≤ extNormSq i Ta * gramDet (Tu * Mc) :=
        gramDet_mul_le_extNormSq _ _
    _ ≤ extNormSq i Ta * (extNormSq i Tu * gramDet Mc) :=
        mul_le_mul_of_nonneg_left (gramDet_mul_le_extNormSq _ _) (extNormSq_nonneg _)
    _ ≤ a ^ 2 * (u ^ 2 * 1) := by
        rw [hMc]
        exact mul_le_mul hA2 (by rw [mul_one, mul_one]; exact hU2)
          (by rw [mul_one]; exact extNormSq_nonneg _) (sq_nonneg _)
    _ = (a * u) ^ 2 := by ring

lemma div_mem_Icc {s hl : ℝ} (hhl : 0 < hl) (hs : s ∈ Icc (-hl) hl) :
    s / hl ∈ Icc (-1 : ℝ) 1 :=
  ⟨by rw [le_div_iff₀ hhl]; linarith [hs.1], by rw [div_le_iff₀ hhl]; linarith [hs.2]⟩

end Bad

/-! ## 3. Lemma 11.5 at a visit with the transports pinned to a cocycle -/

section Exc

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StratumRel RelDirections StageRelV6 StageRelV7
  MixedCase RelForecastTests RelFlat

variable {g : ℕ} {mS : ℕ} {κ : Fin mS → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g mS)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **`Exc115InB` with the transports pinned to a cocycle along an action on the centers**. `B`
carries all fields of `Exc115InB` (same classification and quotes there); the other fields pin its
transports `B.T` and add the objects from which the exceptional sets of the upper bounds of Lemma
11.6 are **defined** (`Exc115InC.bad`):
* `act, hact` (D): the action of `SL(2, ℝ)` on the centers (on the stratum: on the base or the
  marked cover);
* `Tr, hTr` (D/G): the transport of the relative bundle along the action, a cocycle
  (`A(gh, Z) = A(g, hZ) A(h, Z)`);
* `hT` (D): **the transports of Lemma 11.5 are the cocycle along `a_R u_s`, `R = L m`**
  ("`‖(⋀^{d₀} A(a_R u_s, Z)) W(s)‖_J`", tex 4701–4702);
* `qS, Sc` (D): the splitting operator `𝒫 S^{[j]}` at a center ("Use `S^{[j]}` with image `C_j`",
  tex 4746–4747; "Removing the actual `y` coordinate by the projection `𝒫` to `𝓑`", tex 4755–4756);
  `Cθ` (D): the bound of its coefficients ("`‖θ‖ ≪ 1`", tex 4769);
* `thrA, thrU` (D): the thresholds of the degree `d₀ - 1` bound at time `R` and of the start shear
  ("by the degree `d₀` bound of Lemma 5.5 and the bounded-time shear at the start, allowing
  `e^{εR}` distortion for the latter by the systole moment", tex 4730–4733); nonnegative. -/
structure Exc115InC {G : Cover (g := g) (κ := κ) μ} (RW : RelWalk G) (BL : BaseLaw RW)
    (Λ Dl η' : ℝ) (L m d i : ℕ) : Type 1 where
  B : Exc115InB RW BL Λ Dl η' L m d i
  act : SL(2, ℝ) → B.Z → B.Z
  hact : ∀ g h z, act (g * h) z = act g (act h z)
  Tr : SL(2, ℝ) → B.Z → Matrix (Fin d) (Fin d) ℝ
  hTr : ∀ g h z, Tr (g * h) z = Tr g (act h z) * Tr h z
  hT : ∀ z s, B.T z s = Tr (SL2.aSL ((L : ℝ) * m) * SL2.uSL s) z
  qS : ℕ
  Sc : B.Z → Matrix (Fin d) (Fin qS) ℝ
  Cθ : ℝ
  thrA : ℝ
  thrU : ℝ
  hthrA : 0 ≤ thrA
  hthrU : 0 ≤ thrU

namespace Exc115InC

variable {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW} {Λ Dl η' : ℝ}
  {L m d i : ℕ}

/-- **the exceptional centers of the upper bounds of Lemma 11.6**, defined from the pinned
cocycle (no free data): large degree `i` norm of `Tr(a_R)` (Lemma 5.5), large start shear
(Lemma 5.2), non-contracted splitting `Tr(a_R) Sc` (Lemma 5.8), at `R = L m` -/
noncomputable def bad (EI : Exc115InC RW BL Λ Dl η' L m d i) (lam ε : ℝ) : Set EI.B.Z :=
  badA EI.Tr i ((L : ℝ) * m) EI.thrA ∪ badU EI.Tr i EI.thrU ∪
    badS EI.Tr EI.Sc EI.Cθ ((L : ℝ) * m) (Real.exp (-(lam - ε) * (L * m)))

/-- a measurable hull of the exceptional centers (same mass) -/
noncomputable def bc (EI : Exc115InC RW BL Λ Dl η' L m d i) (lam ε : ℝ) : Set EI.B.Z :=
  toMeasurable EI.B.ν (EI.bad lam ε)

lemma measurableSet_bc (EI : Exc115InC RW BL Λ Dl η' L m d i) (lam ε : ℝ) :
    MeasurableSet (EI.bc lam ε) :=
  measurableSet_toMeasurable _ _

lemma bad_subset_bc (EI : Exc115InC RW BL Λ Dl η' L m d i) (lam ε : ℝ) :
    EI.bad lam ε ⊆ EI.bc lam ε :=
  subset_toMeasurable _ _

/-- the mass of the hull is at most the sum of the masses of the three exceptional sets -/
lemma measure_bc_le (EI : Exc115InC RW BL Λ Dl η' L m d i) (lam ε : ℝ) :
    EI.B.ν (EI.bc lam ε) ≤ EI.B.ν (badA EI.Tr i ((L : ℝ) * m) EI.thrA) +
      EI.B.ν (badU EI.Tr i EI.thrU) +
      EI.B.ν (badS EI.Tr EI.Sc EI.Cθ ((L : ℝ) * m) (Real.exp (-(lam - ε) * (L * m)))) := by
  rw [bc, measure_toMeasurable, bad]
  exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)

end Exc115InC

end Exc

/-- the rows of `Rt` whose center is not in `B` -/
def rt0 {α β : Type*} (Rt : Set α) (ctr : α → β) (B : Set β) : Set α := Rt ∩ ctr ⁻¹' Bᶜ

end RelCocyclePin

end RationalBilliards
