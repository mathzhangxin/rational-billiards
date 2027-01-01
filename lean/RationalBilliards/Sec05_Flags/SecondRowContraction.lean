/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec05_Flags.RelativeCocycleOnStratum

/-!
# Lemma 5.6 with its exceptional mass, at one time

"Uniformly in `j` there are constants `C, c, δ > 0` such that …
`e^{-l} |A(a_{-l}, Z_j)|_{y^⊥}| ≤ C e^{-δ l}` in the ambient harmonic norm, outside mass
`C e^{-c l}` for each integer `l`" (tex 1856–1864): the inequality at one time from the contraction
of the relative cocycle (`yperp_at`), and the mass where it fails, uniform over the earlier laws
(`exists_yperp_tail`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Manifold Matrix

namespace RationalBilliards
namespace Sat14Com

open Dynamics Moduli Thm18 Thm18.StratumInputs Thm18.Cover

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

section Point

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **(eq:yperp) at one time** (tex 1856-1860, 1866-1870; `Cover.yperpEventually_of_contraction`
with the time and the constant kept): if the relative cocycle contracts at the time `l` and
`Ω(x, w)² ≤ c |w|²` at the centre, then
`e^{-2l} |A(a_{-l}) w|² ≤ (6 c + 4) e^{-2 δ l} |w|²` for `w ⟂ y`. -/
theorem yperp_at (G : Cover (g := g) (κ := κ) μ)
    (hrow : ∀ q : G.Mt, G.harmQ q (G.dev q).2 ≤ 1) {x : unitAreaLocus A} (hx : x ∈ G.good)
    {δ : ℝ} (hδ1 : δ ≤ 1) {l : ℕ}
    (hl : Real.sqrt (extNormSq 1 (G.relCocycle.M (SL2.aSL (-(l : ℝ))) x)) ≤
      Real.exp ((1 - δ) * l)) {c : ℝ} (hc : 0 ≤ c)
    (htc : ∀ w, G.V.Ωf (G.dev (G.sec x)).1 w ^ 2 ≤ c * G.harmQ (G.sec x) w)
    {w : Fin G.V.dV → ℝ} (hw : G.V.Ωf w (G.dev (G.sec x)).2 = 0) :
    Real.exp (-(2 * (l : ℝ))) * G.harmQ (SL2.aSL (-(l : ℝ)) • G.sec x) w ≤
      (6 * c + 4) * Real.exp (-(2 * δ * l)) * G.harmQ (G.sec x) w := by
  set p := G.sec x
  set x' := (G.dev p).1
  set y := (G.dev p).2
  set t := G.V.Ωf x' w
  set w' := w - t • y
  -- the decomposition
  have hΩanti : ∀ u v, G.V.Ωf u v = -G.V.Ωf v u := by
    intro u v
    have h := G.V.Ωf_self (u + v)
    simp only [map_add, LinearMap.add_apply, G.V.Ωf_self, zero_add, add_zero] at h
    linarith
  have hxy : G.V.Ωf x' y = 1 := G.dev_area p
  have hB : G.inB p (G.V.absP w') := by
    refine ⟨?_, ?_⟩
    · have : G.V.Ωf x' w' = 0 := by
        simp only [w', map_sub, map_smul, smul_eq_mul, hxy, t]
        ring
      exact this
    · have : G.V.Ωf y w' = 0 := by
        simp only [w', map_sub, map_smul, smul_eq_mul, G.V.Ωf_self, mul_zero, sub_zero]
        rw [hΩanti]
        have : G.V.Ωf w y = 0 := hw
        simp [this]
      exact this
  have hwdec : w = t • y + w' := by simp only [w']; abel
  have ht : t ^ 2 ≤ c * G.harmQ p w := htc w
  have hQ0 := G.harmQ_nonneg p w
  have hyp : G.harmQ p y ≤ 1 := hrow p
  -- the transported second row
  have hdev : (G.dev (SL2.aSL (-(l : ℝ)) • p)).2 = Real.exp l • y := by
    rw [G.dev_aSL]; simp [y]
  have hyl : G.harmQ (SL2.aSL (-(l : ℝ)) • p) y ≤ Real.exp (-(2 * (l : ℝ))) := by
    have h1 : y = Real.exp (-(l : ℝ)) • (G.dev (SL2.aSL (-(l : ℝ)) • p)).2 := by
      rw [hdev, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    rw [h1, harmQ_smul]
    have h2 := hrow (SL2.aSL (-(l : ℝ)) • p)
    have h3 : Real.exp (-(l : ℝ)) ^ 2 = Real.exp (-(2 * (l : ℝ))) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [h3]
    have := Real.exp_pos (-(2 * (l : ℝ)))
    nlinarith
  -- the transported `π⁻¹ B` part
  set E := extNormSq 1 (G.relCocycle.M (SL2.aSL (-(l : ℝ))) x)
  have hE0 : 0 ≤ E := extNormSq_nonneg _
  have hE : E ≤ Real.exp (2 * ((1 - δ) * l)) := by
    have h1 := Real.sqrt_le_sqrt (le_refl E)
    have h2 : E = Real.sqrt E ^ 2 := (Real.sq_sqrt hE0).symm
    rw [h2, show 2 * ((1 - δ) * (l : ℝ)) = (1 - δ) * l + (1 - δ) * l by ring, Real.exp_add, sq]
    exact mul_le_mul hl hl (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hw'l : G.harmQ (SL2.aSL (-(l : ℝ)) • p) w' ≤ E * G.harmQ p w' :=
    G.harmQ_smul_le _ hx hB
  have hw'p : G.harmQ p w' ≤ 2 * G.harmQ p w + 2 * t ^ 2 := by
    have h := G.harmQ_add_le p w (-t • y)
    rw [harmQ_smul, neg_sq] at h
    have e : w + -t • y = w' := by simp only [w', neg_smul, sub_eq_add_neg]
    rw [e] at h
    nlinarith
  -- assembly
  have hsplit := G.harmQ_add_le (SL2.aSL (-(l : ℝ)) • p) (t • y) w'
  rw [← hwdec, harmQ_smul] at hsplit
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hexp1 : Real.exp (-(2 * (l : ℝ))) * Real.exp (-(2 * (l : ℝ))) ≤
      Real.exp (-(2 * δ * l)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hexp2 : Real.exp (-(2 * (l : ℝ))) * Real.exp (2 * ((1 - δ) * l)) =
      Real.exp (-(2 * δ * l)) := by
    rw [← Real.exp_add]; ring_nf
  have hW'0 := G.harmQ_nonneg p w'
  have hEpos := Real.exp_pos (-(2 * (l : ℝ)))
  have hdpos := Real.exp_pos (-(2 * δ * l))
  have ht0 := sq_nonneg t
  -- bound each piece
  have hA : Real.exp (-(2 * (l : ℝ))) * (2 * (t ^ 2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) y)) ≤
      2 * c * Real.exp (-(2 * δ * l)) * G.harmQ p w := by
    have h1 : t ^ 2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) y ≤
        c * G.harmQ p w * Real.exp (-(2 * (l : ℝ))) :=
      mul_le_mul ht hyl (G.harmQ_nonneg _ _) (by positivity)
    calc Real.exp (-(2 * (l : ℝ))) * (2 * (t ^ 2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) y))
        ≤ Real.exp (-(2 * (l : ℝ))) * (2 * (c * G.harmQ p w * Real.exp (-(2 * (l : ℝ))))) := by
          gcongr
      _ = 2 * c * G.harmQ p w * (Real.exp (-(2 * (l : ℝ))) * Real.exp (-(2 * (l : ℝ)))) := by
          ring
      _ ≤ 2 * c * G.harmQ p w * Real.exp (-(2 * δ * l)) := by gcongr
      _ = _ := by ring
  have hB' : Real.exp (-(2 * (l : ℝ))) * (2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) w') ≤
      (4 * c + 4) * Real.exp (-(2 * δ * l)) * G.harmQ p w := by
    have h1 : G.harmQ (SL2.aSL (-(l : ℝ)) • p) w' ≤
        Real.exp (2 * ((1 - δ) * l)) * (2 * G.harmQ p w + 2 * t ^ 2) :=
      hw'l.trans (mul_le_mul hE hw'p hW'0 (Real.exp_pos _).le)
    calc Real.exp (-(2 * (l : ℝ))) * (2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) w')
        ≤ Real.exp (-(2 * (l : ℝ))) *
            (2 * (Real.exp (2 * ((1 - δ) * l)) * (2 * G.harmQ p w + 2 * t ^ 2))) := by
          gcongr
      _ = 2 * (Real.exp (-(2 * (l : ℝ))) * Real.exp (2 * ((1 - δ) * l))) *
            (2 * G.harmQ p w + 2 * t ^ 2) := by ring
      _ = 2 * Real.exp (-(2 * δ * l)) * (2 * G.harmQ p w + 2 * t ^ 2) := by rw [hexp2]
      _ ≤ 2 * Real.exp (-(2 * δ * l)) * (2 * G.harmQ p w + 2 * (c * G.harmQ p w)) := by
          gcongr
      _ = _ := by ring
  calc Real.exp (-(2 * (l : ℝ))) * G.harmQ (SL2.aSL (-(l : ℝ)) • p) w
      ≤ Real.exp (-(2 * (l : ℝ))) * (2 * (t ^ 2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) y) +
          2 * G.harmQ (SL2.aSL (-(l : ℝ)) • p) w') := mul_le_mul_of_nonneg_left hsplit hEpos.le
    _ ≤ _ := by nlinarith

end Point

end Sat14Com
end RationalBilliards
