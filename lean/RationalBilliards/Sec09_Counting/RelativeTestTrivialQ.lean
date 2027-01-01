/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.IncrementMeasurable

/-!
# The relative test when `Q = 0`

"Omit the relative test if `Q = 0`" (tex 3343). If `K ⊂ D` the relative component of the increment
vanishes (`Sat13Disc.rel_zero`), so the width of that test is irrelevant and can be chosen freely
when `Q = 0`, in particular at every negative stage (`okd_relPar_iff`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat13Disc

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageTestsV4
  DiscreteBuilder21 DiscreteBuilder23 Sat10Len

/-- the tests of the estimate of Lemma 8.8: the tests of the builder, with the relative width `1/2`
in place of the omitted one -/
noncomputable def relPar (T : TestPar) (q : Bool) : TestPar := if q then T else { T with cr := 1 /
    2 }

lemma relPar_τ (T : TestPar) (q : Bool) : (relPar T q).τ = T.τ := by cases q <;> rfl
lemma relPar_c (T : TestPar) (q : Bool) : (relPar T q).c = T.c := by cases q <;> rfl
lemma relPar_B (T : TestPar) (q : Bool) : (relPar T q).B = T.B := by cases q <;> rfl
lemma relPar_τr (T : TestPar) (q : Bool) : (relPar T q).τr = T.τr := by cases q <;> rfl
lemma relPar_Brow (T : TestPar) (q : Bool) : (relPar T q).Brow = T.Brow := by cases q <;> rfl
lemma relPar_top (T : TestPar) (q : Bool) : (relPar T q).top = T.top := by cases q <;> rfl

/-- with the widths of the builder the parameters of the estimate are positive: the field
`PatchTests.hcr` can be met at every stage -/
lemma relPar_cr_pos {T : TestPar} {q : Bool} {cr : ℝ} (hcr : 0 < cr)
    (h : T.cr = (if q then 1 else 0) * cr) : 0 < (relPar T q).cr := by
  cases q
  · show (0 : ℝ) < 1 / 2; norm_num
  · show 0 < T.cr; rw [h]; simpa using hcr

/-- a forecast depends on the success set only at the sources of the patch -/
def congrSuc {X 𝒱 Pt : Type} [MeasurableSpace X] [MeasurableSpace 𝒱] [MeasurableSpace Pt]
    {ρ : Measure X} {H : ℕ → ℕ → Set X} {v : ℕ → ℕ → X → 𝒱} {hv : ∀ N j, Measurable (v N j)}
    {κ : ℕ → ℕ → ProbabilityTheory.Kernel 𝒱 Pt} {dP : ℕ}
    {cell : (N : ℕ) → ℕ → X → (Fin (dP + 1) → Fin (N + 1))} {S S' : ℕ → ℕ → Set (X × Pt)}
    {j₀ : ℕ} (F : PatchForecast ρ H v hv κ dP cell S j₀)
    (h : ∀ N j q, q.1 ∈ H N j → (q ∈ S N j ↔ q ∈ S' N j)) :
    PatchForecast ρ H v hv κ dP cell S' j₀ :=
  have e : ∀ N j, (S' N j)ᶜ ∩ (H N j ×ˢ univ) = (S N j)ᶜ ∩ (H N j ×ˢ univ) := fun N j => by
    ext q
    simp only [mem_inter_iff, mem_compl_iff, mem_prod, mem_univ, and_true]
    exact ⟨fun ⟨a, b⟩ => ⟨fun hq => a ((h N j q b).1 hq), b⟩,
      fun ⟨a, b⟩ => ⟨fun hq => a ((h N j q b).2 hq), b⟩⟩
  { F with
    hnm := fun N j c => by rw [e]; exact F.hnm N j c
    hwit := fun N j q hq hn => F.hwit N j q hq fun hs => hn ((h N j q hq).1 hs) }

section Rel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)
  {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p)

/-- **If `K ⊂ D` the relative component of the increment is zero** once the relative test succeeds
with a tolerance less than one -/
theorem rel_zero {a a' : ℕ × P.𝒜}
    (hK : ∀ k ∈ G.V.K, ∃ c, k = labFrame G P a *ᵥ c) {B ε : ℝ} (hε : ε < 1)
    (h : ∃ b : Fin G.V.dV → ℝ, ‖b‖ ≤ B ∧ ∀ c : Fin (p + 1) → ℝ,
      eucl (((1 - absProj G) * gIncL G P a a') *ᵥ c -
        G.V.Ωf (labFrame G P a *ᵥ c) (labRow G P a) •
          ((1 : Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ) *ᵥ b)) ≤ ε * eucl (labFrame G P a *ᵥ c)) (c :
              Fin (p + 1) → ℝ) :
    ((1 - absProj G) * gIncL G P a a') *ᵥ c = 0 := by
  set F := labFrame G P a with hF
  set F' := labFrame G P a' with hF'
  have habs : ∀ v, absProj G *ᵥ v = G.V.incl (G.V.absP v) := fun v => by
    rw [absProj, LinearMap.toMatrix'_mulVec]; rfl
  have hval : ∀ c, ((1 - absProj G) * gIncL G P a a') *ᵥ c =
      gIncL G P a a' *ᵥ c - G.V.incl (G.V.absP (gIncL G P a a' *ᵥ c)) := fun c => by
    rw [← mulVec_mulVec, sub_mulVec, one_mulVec, habs]
  have hinK : ∀ v, v - G.V.incl (G.V.absP v) ∈ G.V.K := fun v => by
    show G.V.absP _ = 0
    rw [map_sub, G.V.absP_incl, sub_self]
  by_cases htr : IsUnit (annL G.V F F').det
  · rw [hval]
    set w := gIncL G P a a' *ᵥ c with hw
    set u := w - G.V.incl (G.V.absP w) with hu
    have hu0 : G.V.absP u = 0 := hinK w
    obtain ⟨c', hc'⟩ := hK u (hinK w)
    have h1 := (gIncN_mem G.V htr c).2 c' (by rw [← hc']; exact hu0)
    rw [← hc'] at h1
    have h2 : relP G.V u = relP G.V w := by
      rw [hu, map_sub]
      have h3 : relP G.V (G.V.incl (G.V.absP w)) = 0 := by simp [relP, VModel.incl]
      rw [h3, sub_zero]
    have h4 : relP G.V u ⬝ᵥ relP G.V u = 0 := by
      conv_lhs => rw [h2]
      rw [h2] at h1
      exact h1
    exact eq_zero_of_parts G.V hu0 (dotProduct_self_eq_zero.1 h4)
  · have h0 : gIncL G P a a' = -F := by
      rw [gIncL, gIncN, ← hF, ← hF', Matrix.nonsing_inv_apply_not_isUnit _ htr, Matrix.mul_zero,
        Matrix.zero_mul, zero_sub]
    obtain ⟨c₁, hc₁⟩ := hK _ (hinK (F *ᵥ c))
    set k := F *ᵥ c - G.V.incl (G.V.absP (F *ᵥ c)) with hk
    have hk0 : G.V.absP k = 0 := hinK _
    have h1 : ((1 - absProj G) * gIncL G P a a') *ᵥ c₁ = -k := by
      rw [hval, h0, neg_mulVec, ← hc₁, map_neg, hk0, neg_zero, map_zero, sub_zero]
    obtain ⟨b, -, hb⟩ := h
    have h2 := hb c₁
    have h3 : G.V.Ωf (F *ᵥ c₁) (labRow G P a) = 0 := by
      rw [← hc₁, VModel.Ωf_apply, hk0, zero_dotProduct]
    rw [h1, h3, zero_smul, sub_zero, ← hc₁] at h2
    have h4 : eucl (-k) = eucl k := by simp [eucl]
    rw [h4] at h2
    have h5 : eucl k = 0 := by
      rcases (eucl_nonneg k).eq_or_lt with h | h
      · exact h.symm
      · nlinarith
    have h6 : k = 0 := dotProduct_self_eq_zero.1 (by
      have := Real.sqrt_eq_zero (FlatGr.dot_self_nonneg' k) |>.1 h5
      exact this)
    rw [hval, h0, neg_mulVec, map_neg, map_neg, ← neg_sub', ← hk, h6, neg_zero]

variable {G P} in
/-- **The tests of the builder and those of the estimate succeed for the same partners** if `Q = 0`,
at a source whose plane contains `K` -/
theorem okd_relPar_iff {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ]
    {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {hρM : ρ (μ.support)ᶜ = 0}
    {hρC : ∀ᵐ x ∂ρ, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC}
    {R : ChartRestV2 P ρ W Bst} {gq : ℕ} {Cg : ℕ × P.𝒜 → Matrix (Fin G.V.dV) (Fin gq) ℝ}
    {hCg : Measurable Cg} {T : TestPar} (h0 : 0 ≤ T.τ) (h1 : T.τ ≤ 1) (hcr : T.cr = 0) {j : ℕ}
    {ω : unitAreaLocus A}
    (hK : ∀ k ∈ G.V.K, ∃ c, k = labFrame G P ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 *ᵥ c)
    (a : ℕ × P.𝒜) :
    OKd (stratumTestObjN G P hρM hρC R Cg hCg) (relPar T false) j ω a ↔
      OKd (stratumTestObjN G P hρM hρC R Cg hCg) T j ω a := by
  set src := ((chartsROfAtlas P ρ hρM hρC R).ι j ω).1 with hsrc
  have hj : Real.exp (-(j : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
  have hj0 := Real.exp_pos (-(j : ℝ))
  refine and_congr Iff.rfl (and_congr ⟨fun h => ?_, fun h => ?_⟩ Iff.rfl)
  · have h2 : ∃ b : Fin G.V.dV → ℝ, ‖b‖ ≤ T.B ∧ ∀ c : Fin (p + 1) → ℝ,
        eucl (((1 - absProj G) * gIncL G P src a) *ᵥ c -
          G.V.Ωf (labFrame G P src *ᵥ c) (labRow G P src) •
            ((1 : Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ) *ᵥ b)) ≤
          T.τ * (1 / 2) * Real.exp (-(j : ℝ)) * eucl (labFrame G P src *ᵥ c) := h
    have h3 := rel_zero G P hK (by nlinarith [mul_nonneg h0 hj0.le]) h2
    obtain ⟨b, hb, -⟩ := h2
    show ∃ b : Fin G.V.dV → ℝ, ‖b‖ ≤ T.B ∧ ∀ c : Fin (p + 1) → ℝ,
        eucl (((1 - absProj G) * gIncL G P src a) *ᵥ c -
          G.V.Ωf (labFrame G P src *ᵥ c) (labRow G P src) •
            ((1 : Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ) *ᵥ b)) ≤
          T.τ * T.cr * Real.exp (-(j : ℝ)) * eucl (labFrame G P src *ᵥ c)
    refine ⟨0, by rw [norm_zero]; exact (norm_nonneg b).trans hb, fun c => ?_⟩
    have h4 : eucl (((1 - absProj G) * gIncL G P src a) *ᵥ c -
        G.V.Ωf (labFrame G P src *ᵥ c) (labRow G P src) •
          ((1 : Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ) *ᵥ (0 : Fin G.V.dV → ℝ))) = 0 := by
      rw [h3 c, mulVec_zero, smul_zero, sub_zero]; simp [eucl]
    refine h4.le.trans ?_
    rw [hcr, mul_zero, zero_mul, zero_mul]
  · obtain ⟨b, hb, h2⟩ := h
    refine ⟨b, hb, fun c => (h2 c).trans (mul_le_mul_of_nonneg_right ?_ (eucl_nonneg _))⟩
    show T.τ * T.cr * Real.exp (-(j : ℝ)) ≤ T.τ * (1 / 2) * Real.exp (-(j : ℝ))
    rw [hcr, mul_zero, zero_mul]
    positivity

end Rel

end Sat13Disc
end RationalBilliards
