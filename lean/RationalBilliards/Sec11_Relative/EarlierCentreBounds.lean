/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec05_Flags.MarkedFrame
import RationalBilliards.Sec11_Relative.PencilAtVisit

/-!
# The two bounds at the earlier centre, uniform over the visits

Paper, Section 11.5 (tex 4745–4749): "Use `S^{[j]}` with image `C_j` and the fixed terminal cutoff.
A uniform moment controls its norm at the earlier center", and Section 11.6 (tex 4861–4862): "using
compact lift slopes". Here they are proved, with **one constant for all visits** and the loss at
**every** visit, for the terminal law `ρ`.

* `SplitBd`, `exists_splitBd`: `‖S^{[j]}‖ ≤ C` at `a_{-j} Y` off `ρ`-mass `ε`, for all `j` and all
  terminal choices of size at most `M` (tex 1995–2002, (5.9), in the form of a uniform tail).  From
  (5.10) (`RelPrefixTail`) at one fixed `R` and the backward norm of the cocycle over the last `R`
  steps (`Sat8Rel.InvTail`, Lemma 5.5); the finitely many visits `j < R` by the Hodge bound;
* `LiftBd`, `exists_liftBd`: the slope of the lifted plane `Ê_n` at `a_{-j} Y` (tex 1743–1752,
  Proposition 5.3 (iii), `Sat8Rel.LiftTail` at one fixed length).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat11Com

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4 RelLists76
open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageMixRelV9
  RelCocyclePin CocyclePinS Pencils115 RelFlat RelPrefix58 Cor59Alg

/-! ## Two general lemmas -/

/-- a finite measure of a superlevel set is small beyond some level -/
theorem exists_level {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsFiniteMeasure ρ]
    {f : Ω → ℝ} (hf : Measurable f) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ T : ℕ, ρ {x | (T : ℝ) < f x} ≤ ε := by
  have h1 : Tendsto (fun T : ℕ => ρ {x | (T : ℝ) < f x}) atTop
      (𝓝 (ρ (⋂ T : ℕ, {x | (T : ℝ) < f x}))) := by
    refine tendsto_measure_iInter_atTop
      (fun T => (measurableSet_lt measurable_const hf).nullMeasurableSet) ?_
      ⟨0, measure_ne_top _ _⟩
    intro a b hab x hx
    exact lt_of_le_of_lt (Nat.cast_le.2 hab : (a : ℝ) ≤ b) hx
  have h2 : ⋂ T : ℕ, {x | (T : ℝ) < f x} = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨T, hT⟩ := exists_nat_gt (f x)
    exact absurd (mem_iInter.1 hx T) (not_lt.2 hT.le)
  rw [h2, measure_empty] at h1
  exact (h1.eventually (ge_mem_nhds (pos_iff_ne_zero.2 hε))).exists

/-- an exponential tail is below `ε` at one length -/
theorem exists_length (C : ℝ) {c : ℝ} (hc : 0 < c) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ R : ℕ, ENNReal.ofReal (C * Real.exp (-c * R)) ≤ ε := by
  have h1 : Tendsto (fun R : ℕ => C * Real.exp (-c * R)) atTop (𝓝 (C * 0)) := by
    refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
    exact tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
  rw [mul_zero] at h1
  have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
  rw [ENNReal.ofReal_zero] at h2
  exact (h2.eventually (ge_mem_nhds (pos_iff_ne_zero.2 hε))).exists

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-! ## The prefix distortion at the earlier centre -/

/-- **the terminal points `Y` at which `‖S^{[j]}‖ ≤ C` at the earlier point `a_{-j} Y`** (tex
4747–4748), in the dual Hodge norm of the class there -/
def SplitBd (G : Cover (g := g) (κ := κ) μ) {n : ℕ}
    (P : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ)
    (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
    (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ) (C : ℝ) (j : ℕ) :
    Set (unitAreaLocus A) :=
  {Y | ∀ b : Fin n → ℝ, NY G P Hc Kc j Y b ≤ C * qY G P j Y b}

variable (G : Cover (g := g) (κ := κ) μ) {n : ℕ}
  (P : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ)

/-- the Hodge bound for the transport of the plane over `l` steps (`RelPrefix58.eucl_GY_le` for a
cover) -/
lemma eucl_GY_le' (Y : unitAreaLocus A) (l : ℕ) (v : Fin n → ℝ) :
    eucl (GY G P l Y *ᵥ v) ≤ KS G ^ l * eucl (GY G P 0 Y *ᵥ v) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have e : GY G P (l + 1) Y = G.relCocycle.stepA Y l * GY G P l Y := by
      rw [GY, GY, segProd_succ, zero_add, Matrix.mul_assoc]
    rw [e, ← Matrix.mulVec_mulVec, pow_succ]
    refine (eucl_stepA_le G Y _ _).trans ?_
    calc KS G * eucl (GY G P l Y *ᵥ v)
        ≤ KS G * (KS G ^ l * eucl (GY G P 0 Y *ᵥ v)) :=
          mul_le_mul_of_nonneg_left ih (by linarith [KS_one_le G])
      _ = _ := by ring

/-- the terminal splitting is bounded by the terminal class -/
lemma termV_le {Hc : Matrix (Fin n) (Fin n) ℝ} {Kc : Matrix (Fin G.V.r) (Fin n) ℝ} {M : ℝ}
    {Y : unitAreaLocus A} (hP : 0 < gramDet (P Y)) (b : Fin n → ℝ)
    (h1 : eucl (P Y *ᵥ (Hc *ᵥ b)) ≤ M * qY G P 0 Y b) (h2 : eucl (Kc *ᵥ b) ≤ M * qY G P 0 Y b) :
    eucl (termV G P Hc Kc Y b) ≤ (1 + 2 * M) * qY G P 0 Y b := by
  have h0 : GY G P 0 Y = P Y := by rw [GY]; exact Matrix.one_mul _
  have h3 : eucl (yv G.V.Jb (P Y) b) = qY G P 0 Y b := by
    rw [eucl, yv_dot_self G.V.Jb_orth hP, qY, h0]
  rw [termV]
  refine (eucl_append_le _ _).trans ?_
  have h4 := eucl_add_le (yv G.V.Jb (P Y) b) (P Y *ᵥ (Hc *ᵥ b))
  linarith

/-- the norm of the splitting after `i + l` steps from its norm after `i` steps -/
lemma NY_add_le (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
    (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ) (Y : unitAreaLocus A) (i l : ℕ)
    (b : Fin n → ℝ) :
    NY G P Hc Kc (i + l) Y b ≤
      Real.sqrt (extNormSq 1 (G.relCocycle.M (SL2.aSL (-(l : ℝ)))
        (SL2.aSL (-(i : ℝ)) • Y))) * NY G P Hc Kc i Y b := by
  have e : G.relCocycle.M (SL2.aSL (-((i + l : ℕ) : ℝ))) Y =
      G.relCocycle.M (SL2.aSL (-(l : ℝ))) (SL2.aSL (-(i : ℝ)) • Y) *
        G.relCocycle.M (SL2.aSL (-(i : ℝ))) Y := by
    rw [← RelCocycle.M_mul, SL2.aSL_mul]
    congr 2; push_cast; ring
  rw [NY, e, ← Matrix.mulVec_mulVec]
  exact Sat8Rel.eucl_mulVec_le_ext _ _

/-- the norm of the cocycle over `l` backward steps is measurable -/
lemma measurable_normM (l : ℕ) : Measurable fun x : unitAreaLocus A =>
    Real.sqrt (extNormSq 1 (G.relCocycle.M (SL2.aSL (-(l : ℝ))) x)) := by
  exact Real.continuous_sqrt.measurable.comp ((measurable_extNormSq _ 1).comp
    (CocyclePinS.measurable_relM G.relCocycle _))

/-- **(5.9) as a tail bound, uniform over the visits** (Lemma 5.8, relative row; tex 1995–2002, used
at tex 4747–4749): for every `ε` there is one constant `C` such that for every terminal choice of
size at most `M` and **every** `j`, `‖S^{[j]}‖ ≤ C` at `a_{-j} Y` off `ρ`-mass `ε`.
Order: `C` after
`M, ε`, before the terminal choice and before `j` -/
theorem exists_splitBd {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {χ : ℝ}
    (HS : RelPrefixTail G P ρ χ) (HI : Sat8Rel.InvTail G ρ) {M : ℝ} (hM : 0 ≤ M) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Hc : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
      (Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin n) ℝ),
      (∀ Y b, eucl (P Y *ᵥ (Hc Y *ᵥ b)) ≤ M * qY G P 0 Y b ∧
        eucl (Kc Y *ᵥ b) ≤ M * qY G P 0 Y b) →
      ∀ j : ℕ, ρ (SplitBd G P Hc Kc C j)ᶜ ≤ ε := by
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨C₁, c₁, hc₁, h1⟩ := HS.2 M hM 1 one_pos
  obtain ⟨C₂, c₂, hc₂, h2⟩ := HI 1 one_pos
  obtain ⟨R₁, hR₁⟩ := exists_length C₁ hc₁ hε2
  obtain ⟨R₂, hR₂⟩ := exists_length C₂ hc₂ hε2
  obtain ⟨R, hR⟩ : ∃ R, R = max R₁ R₂ := ⟨_, rfl⟩
  have hmono : ∀ {C c : ℝ} {R₀ : ℕ}, 0 < c → R₀ ≤ R →
      ENNReal.ofReal (C * Real.exp (-c * R₀)) ≤ ε / 2 →
      ENNReal.ofReal (C * Real.exp (-c * R)) ≤ ε / 2 := by
    intro C c R₀ hc hle h
    rcases le_total C 0 with h0 | h0
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h0 (Real.exp_pos _).le)]
      exact bot_le
    · refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 ?_) h0)) h
      have : (R₀ : ℝ) ≤ R := Nat.cast_le.2 hle
      nlinarith
  have hA := hmono hc₁ (hR ▸ le_max_left _ _) hR₁
  have hB := hmono hc₂ (hR ▸ le_max_right _ _) hR₂
  -- the visits before `R`
  choose T hT using fun j : ℕ => exists_level ρ (measurable_normM G j) hε
  set T' : ℝ := ∑ j ∈ Finset.range R, (T j : ℝ) with hT'
  have hT0 : 0 ≤ T' := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hK1 := KS_one_le G
  set Ca : ℝ := Real.exp (2 * R) * Real.exp ((χ + 1) * R) with hCa
  set Cb : ℝ := T' * ((1 + 2 * M) * KS G ^ R) with hCb
  have hCa0 : 0 ≤ Ca := by positivity
  have hCb0 : 0 ≤ Cb := by positivity
  refine ⟨Ca + Cb, add_nonneg hCa0 hCb0, fun Hc Kc hcorr j => ?_⟩
  have hq0 : ∀ i Y (b : Fin n → ℝ), 0 ≤ qY G P i Y b := fun _ _ _ => Real.sqrt_nonneg _
  have hN0 : ∀ i Y (b : Fin n → ℝ), 0 ≤ NY G P Hc Kc i Y b := fun _ _ _ => eucl_nonneg _
  by_cases hj : R ≤ j
  · -- (5.10) at `R` and the last `R` steps
    set S1 := {Y | ∃ b : Fin n → ℝ,
      Real.exp ((χ + 1) * R) * qY G P j Y b < NY G P Hc Kc (j - R) Y b}
    set S2 := {x : unitAreaLocus A | Real.exp (2 * ((1 + 1) * R)) <
      extNormSq 1 (G.relCocycle.M (SL2.aSL (-(R : ℝ))) x)}
    have hsub : (SplitBd G P Hc Kc (Ca + Cb) j)ᶜ ⊆
        S1 ∪ (fun x => SL2.aSL (-((j - R : ℕ) : ℝ)) • x) ⁻¹' S2 := by
      intro Y hY
      by_contra hno
      rw [mem_union, not_or] at hno
      obtain ⟨n1, n2⟩ := hno
      refine hY fun b => ?_
      have n1' : NY G P Hc Kc (j - R) Y b ≤ Real.exp ((χ + 1) * R) * qY G P j Y b :=
        not_lt.1 fun h => n1 ⟨b, h⟩
      have n2' : Real.sqrt (extNormSq 1 (G.relCocycle.M (SL2.aSL (-(R : ℝ)))
          (SL2.aSL (-((j - R : ℕ) : ℝ)) • Y))) ≤ Real.exp (2 * R) := by
        refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, (not_lt.1 n2).trans (le_of_eq ?_)⟩
        rw [sq, ← Real.exp_add]; exact congrArg Real.exp (by ring)
      have h3 := NY_add_le G P Hc Kc Y (j - R) R b
      rw [Nat.sub_add_cancel hj] at h3
      refine h3.trans ?_
      calc _ ≤ Real.exp (2 * R) * (Real.exp ((χ + 1) * R) * qY G P j Y b) :=
            mul_le_mul n2' n1' (hN0 _ _ _) (Real.exp_pos _).le
        _ = Ca * qY G P j Y b := by rw [hCa]; ring
        _ ≤ (Ca + Cb) * qY G P j Y b :=
            mul_le_mul_of_nonneg_right (by linarith) (hq0 _ _ _)
    calc ρ (SplitBd G P Hc Kc (Ca + Cb) j)ᶜ
        ≤ ρ S1 + ρ ((fun x => SL2.aSL (-((j - R : ℕ) : ℝ)) • x) ⁻¹' S2) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ε / 2 + ε / 2 := by
          refine add_le_add ((h1 Hc Kc hcorr j R hj).trans hA) ?_
          exact (Measure.le_map_apply (measurable_smul_unitArea _).aemeasurable _).trans
            ((h2 R (j - R)).trans hB)
      _ = ε := ENNReal.add_halves ε
  · -- the finitely many visits before `R`
    rw [not_le] at hj
    set S1 := {x : unitAreaLocus A | (T j : ℝ) <
      Real.sqrt (extNormSq 1 (G.relCocycle.M (SL2.aSL (-(j : ℝ))) x))}
    have hsub : (SplitBd G P Hc Kc (Ca + Cb) j)ᶜ ⊆ {Y | ¬ 0 < gramDet (P Y)} ∪ S1 := by
      intro Y hY
      by_contra hno
      rw [mem_union, not_or] at hno
      obtain ⟨n1, n2⟩ := hno
      have hP : 0 < gramDet (P Y) := not_not.1 n1
      refine hY fun b => ?_
      have h3 := NY_add_le G P Hc Kc Y 0 j b
      rw [zero_add, Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul] at h3
      have h4 : NY G P Hc Kc 0 Y b ≤ (1 + 2 * M) * qY G P 0 Y b := by
        rw [NY, Nat.cast_zero, neg_zero, SL2.aSL_zero, RelCocycle.M_one, Matrix.one_mulVec]
        exact termV_le G P hP b (hcorr Y b).1 (hcorr Y b).2
      have h5 : qY G P 0 Y b ≤ KS G ^ j * qY G P j Y b :=
        sqrt_qf_le G.V.Jb_orth (GY_pos' G P hP 0) (GY_pos' G P hP j) (by positivity)
          (fun v => eucl_GY_le' G P Y j v) b
      have h6 : KS G ^ j ≤ KS G ^ R := pow_le_pow_right₀ hK1 hj.le
      have h7 : (T j : ℝ) ≤ T' := Finset.single_le_sum (f := fun j => (T j : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.2 hj)
      have hq := hq0 j Y b
      have h8 : NY G P Hc Kc 0 Y b ≤ (1 + 2 * M) * KS G ^ R * qY G P j Y b := by
        refine h4.trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_right h6 hq)) ?_
        positivity
      refine h3.trans ?_
      calc _ ≤ T' * ((1 + 2 * M) * KS G ^ R * qY G P j Y b) :=
            mul_le_mul ((not_lt.1 n2).trans h7) h8 (hN0 _ _ _) hT0
        _ = Cb * qY G P j Y b := by rw [hCb]; ring
        _ ≤ (Ca + Cb) * qY G P j Y b := mul_le_mul_of_nonneg_right (by linarith) hq
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [ae_iff.1 HS.1, zero_add]
    exact hT j

/-! ## The slope of the lifted plane at the earlier centre -/

/-- **the points at which the decaying lift `Ê_n` has slope at most `C`** ("compact lift slopes",
tex 4861; the kernel coordinate of the lift is the series (5.3), `RelCocycle.lift`) -/
def LiftBd (C : ℝ) : Set (unitAreaLocus A) :=
  {x | ∀ v : Fin n → ℝ, eucl (G.relCocycle.lift x (P x) *ᵥ v) ≤ C * eucl (P x *ᵥ v)}

/-- **Proposition 5.3 (iii) as a tail bound, uniform over the visits** (tex 1743–1752): for every
`ε` there is one constant `C` such that for **every** `j`, `Ê_n` has slope at most `C` at `a_{-j} Y`
off `ρ`-mass `ε` -/
theorem exists_liftBd {ρ : Measure (unitAreaLocus A)} (LT : Sat8Rel.LiftTail G ρ P) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      ρ ((fun x : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • x) ⁻¹' (LiftBd G P C)ᶜ) ≤ ε := by
  obtain ⟨C, c, hc, h⟩ := LT 1 one_pos
  obtain ⟨L, hL⟩ := exists_length C hc hε
  refine ⟨max (C * Real.exp (1 * L)) 0, le_max_right _ _, fun j => ?_⟩
  refine le_trans (measure_mono (preimage_mono ?_))
    ((Measure.le_map_apply (measurable_smul_unitArea _).aemeasurable _).trans ((h L j).trans hL))
  intro x hx
  simp only [LiftBd, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hx
  obtain ⟨v, hv⟩ := hx
  exact ⟨v, lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) (eucl_nonneg _)) hv⟩

variable {G P}

/-- the kernel coordinate of a vector of `Ê_n + K` is controlled by the vector, with the slope -/
lemma eucl_ker_le {C : ℝ} (hC : 0 ≤ C) {x : unitAreaLocus A} (hx : x ∈ LiftBd G P C)
    (c : Fin n → ℝ) (z : Fin G.V.r → ℝ) :
    eucl z ≤ (1 + C) * eucl (hatFrame G.relCocycle x (P x) *ᵥ c + Fin.append 0 z) := by
  set w := hatFrame G.relCocycle x (P x) *ᵥ c + Fin.append (0 : Fin (G.V.N - 2) → ℝ) z with hw
  have h1 : w = Fin.append (P x *ᵥ c) (G.relCocycle.lift x (P x) *ᵥ c + z) := by
    funext i
    rw [hw, Pi.add_apply]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
      simp [hatFrame, Matrix.mulVec, dotProduct]
  have h2 : eucl w ^ 2 = eucl (P x *ᵥ c) ^ 2 +
      eucl (G.relCocycle.lift x (P x) *ᵥ c + z) ^ 2 := by
    rw [eucl_sq, eucl_sq, eucl_sq, h1]
    simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have h0 := eucl_nonneg w
  have h3 : eucl (P x *ᵥ c) ≤ eucl w :=
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (eucl (G.relCocycle.lift x (P x) *ᵥ c + z))]) h0
      |>.2
  have h4 : eucl (G.relCocycle.lift x (P x) *ᵥ c + z) ≤ eucl w :=
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (eucl (P x *ᵥ c))]) h0 |>.2
  have h5 : z = (G.relCocycle.lift x (P x) *ᵥ c + z) + -(G.relCocycle.lift x (P x) *ᵥ c) := by abel
  have h6 := eucl_add_le (G.relCocycle.lift x (P x) *ᵥ c + z) (-(G.relCocycle.lift x (P x) *ᵥ c))
  rw [← h5] at h6
  have h7 : eucl (-(G.relCocycle.lift x (P x) *ᵥ c)) = eucl (G.relCocycle.lift x (P x) *ᵥ c) := by
    simp [eucl]
  have h8 := hx c
  have h9 := mul_le_mul_of_nonneg_left h3 hC
  rw [h7] at h6
  linarith

open Sat10Rel Sat6RelGraph in
/-- **the field `PairGeo.hang` from the slope of `Ê_n`** (tex 4861: "in the bounded direct sum of
`D`, `Q` and an absolute complement, using compact lift slopes"): at a label whose plane `D` lies
between `P₊` and `P₊ + K`, with a point `p` of its plaque at which the chart is bounded with its
inverse by `C_X` and the lifted plane has slope at most `C`, the planes `D` and `Q = K ⊖ (D ∩ K)`
have angle bounded by `C_X (1 + C) C_X` -/
theorem hang_of_lift {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ s : ℕ}
    (Pl : PlaqueAtlas G Wf p₁) {K : DiscreteConstants} (hd : K.d = G.V.dV) {a : ℕ × Pl.𝒜}
    (hs : Module.finrank ℝ (relQnat G Pl hd a) = Module.finrank ℝ G.V.K - s)
    {Pd : Submodule ℝ (En K.d)} (hPD : Pd ≤ colSp (coneMatK G Pl hd a))
    (hDP : colSp (coneMatK G Pl hd a) ≤ Pd ⊔ Kc G hd)
    (eV : Fin K.d ≃ Fin (G.V.N - 2 + G.V.r + 2)) {p : G.Mt} (hp : G.pr p ∈ G.good)
    (hy : (G.dev p).2 = labRow G Pl a) {xs : Fin G.V.dV → ℝ}
    (hxs : G.V.Ωf (labRow G Pl a) xs ≠ 0)
    (hPd : Pd = ((colSpan (hatFrame G.relCocycle (G.pr p) (P (G.pr p)))).map (frV G p) ⊔
      Submodule.span ℝ {xs, labRow G Pl a}).map
        ((toE K.d).toLinearMap ∘ₗ (rowCastL G hd).toLinearMap))
    {CX C : ℝ} (hCX : 0 ≤ CX) (hC : 0 ≤ C)
    (hXn : ∀ v, ‖mChart G hd eV p xs v‖ ≤ CX * eucl v)
    (hXi : ∀ v, eucl ((mChart G hd eV p xs).symm v) ≤ CX * ‖v‖)
    (hl : G.pr p ∈ LiftBd G P C) :
    ∀ v ∈ colSp (coneMatK G Pl hd a), ∀ q ∈ relQ G Pl hd s a,
      ‖q‖ ≤ CX * ((1 + C) * CX) * ‖q + v‖ := by
  intro v hv q hq
  have hxs' : G.V.Ωf (G.dev p).2 xs ≠ 0 := by rwa [hy]
  obtain ⟨e, he, k, hk, rfl⟩ := Submodule.mem_sup.1 (hDP hv)
  have hkD : k ∈ colSp (coneMatK G Pl hd a) ⊓ Kc G hd := by
    refine ⟨?_, hk⟩
    have := Submodule.sub_mem _ hv (hPD he)
    rwa [add_sub_cancel_left] at this
  rw [relQ_of_eq G Pl hd hs] at hq
  have horth : ⟪q, k⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 hq.1 k hkD
  have h1 : ‖q‖ ≤ ‖q + k‖ := by
    have h := norm_add_sq_real q k
    rw [horth, mul_zero, add_zero] at h
    exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖k‖]) (norm_nonneg _) |>.2
  have hqk : q + k ∈ Kc G hd := Submodule.add_mem _ hq.2 hk
  rw [← mChart_K hd eV hp hxs'] at hqk
  obtain ⟨u', hu', huq⟩ := hqk
  have huq' : mChart G hd eV p xs (aug eV u' 0) = q + k := huq
  rw [hPd, ← hy] at he
  obtain ⟨u, hu, s', hue⟩ := (mem_mChart_plane hd eV hp hxs' _ e).1 he
  obtain ⟨c, rfl⟩ := mem_colSpan_iff.1 hu
  obtain ⟨z, rfl⟩ : ∃ z : Fin G.V.r → ℝ, u' = Fin.append 0 z := by
    refine ⟨fun i => u' (Fin.natAdd _ i), ?_⟩
    funext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · rw [Fin.append_left]; exact (mem_Kspace_iff u').1 hu' a
    · rw [Fin.append_right]
  have hsum : q + (e + k) = mChart G hd eV p xs
      (aug eV (hatFrame G.relCocycle (G.pr p) (P (G.pr p)) *ᵥ c + Fin.append 0 z) s') := by
    have h := aug_add eV (hatFrame G.relCocycle (G.pr p) (P (G.pr p)) *ᵥ c)
      (Fin.append 0 z) s' 0
    rw [add_zero] at h
    rw [h, map_add, huq', ← show e = mChart G hd eV p xs
      (aug eV (hatFrame G.relCocycle (G.pr p) (P (G.pr p)) *ᵥ c) s') from hue]
    abel
  have h2 : eucl (aug eV (hatFrame G.relCocycle (G.pr p) (P (G.pr p)) *ᵥ c + Fin.append 0 z) s') ≤
      CX * ‖q + (e + k)‖ := by
    have h := hXi (q + (e + k))
    rwa [hsum, LinearEquiv.symm_apply_apply, ← hsum] at h
  have h3 : eucl (hatFrame G.relCocycle (G.pr p) (P (G.pr p)) *ᵥ c + Fin.append 0 z) ≤
      eucl (aug eV (hatFrame G.relCocycle (G.pr p) (P (G.pr p)) *ᵥ c + Fin.append 0 z) s') := by
    have h := Sat9Rel.eucl_unB_le eV
      (aug eV (hatFrame G.relCocycle (G.pr p) (P (G.pr p)) *ᵥ c + Fin.append 0 z) s')
    rwa [Sat9Rel.unB_aug] at h
  have h4 := eucl_ker_le hC hl c z
  have h5 : eucl (aug eV (Fin.append (0 : Fin (G.V.N - 2) → ℝ) z) 0) = eucl z := by
    rw [← embV_eq_aug, eucl_embV, eucl, eucl]
    simp [dotProduct, Fin.sum_univ_add]
  have h6 := hXn (aug eV (Fin.append (0 : Fin (G.V.N - 2) → ℝ) z) 0)
  rw [huq', h5] at h6
  calc ‖q‖ ≤ CX * eucl z := h1.trans h6
    _ ≤ CX * ((1 + C) * (CX * ‖q + (e + k)‖)) :=
        mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left (h3.trans h2)
          (by linarith))) hCX
    _ = _ := by ring

end Sat11Com
end RationalBilliards
