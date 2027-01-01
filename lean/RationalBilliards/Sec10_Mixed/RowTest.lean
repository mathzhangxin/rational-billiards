/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.RowListCovers
import RationalBilliards.Sec10_Mixed.StageTestObjects

/-!
# Lemma 10.2, the row test, at one pair of labels

`RowRows`: the row test (10.5) for `ℓ = 0` at a pair of labels where it fails, with the matrix and
the normal of each row, which vary with the row ("We exclude the actual normal `F`, the matrix, the
terminal points and `q_j` from these data", tex 4288–4289).
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric Topology
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat8Mix

open StageMixRelV9 MixedForecast MixedCase StratumMixed StageMixedV6

/-- **The data of the row test (10.5) (`ℓ = 0`) at a failing pair of labels, without the time
bound**: the fields of `StageMixedV6.RowLabelP` (classes there; tex 4347–4354) except the bound
`|-log Ω(x, y')| ≤ ζ` of the retained rows, replaced by the tie `htime` (D: the first coordinate of
the parameter of a row is `-log Ω(x, y')`; tex 4339–4343, "a vanishing limiting time").  The bound
comes from Lemma 7.6 (`RelDisp76.eventually_timeBound`). -/
structure RowRows (p : ℕ) (Ret : Set (Fin (p + 1) → ℝ)) (s : ℝ≥0∞) {d₀ sz : ℕ}
    (y y' : Fin d₀ → ℝ) (SZ : Matrix (Fin d₀) (Fin sz) ℝ) (τ : ℝ) (x₀ : En d₀)
    (w : Fin (p + 1) → En d₀) (tm : (Fin (p + 1) → ℝ) → ℝ) (ζ : ℝ) where
  Ω : En d₀ →L[ℝ] En d₀ →L[ℝ] ℝ
  hΩ : ∀ v, Ω v v = 0
  S : Submodule ℝ (En d₀)
  hS : ∀ s ∈ S, ∀ v, Ω s v = 0
  z₀ : En d₀
  ph : En d₀
  α : ℝ
  hSZ : ∀ v ∈ (S ⊔ Submodule.span ℝ {z₀} : Submodule ℝ (En d₀)),
    ∃ c : Fin sz → ℝ, WithLp.ofLp v = SZ *ᵥ c
  hxy : Ω x₀ (WithLp.toLp 2 y) = 1
  hmx : Ω (α • ph + z₀) x₀ = 0
  hmy : Ω (α • ph + z₀) (WithLp.toLp 2 y) = 0
  cy : Fin (p + 1) → ℝ
  Cy : ℝ
  hy : WithLp.toLp 2 y = ∑ k, cy k • w k
  hCy : ∑ k, |cy k| ≤ Cy
  a : ℝ
  b : ℝ
  c : ℝ
  sv : En d₀
  e : En d₀
  hsv : sv ∈ S
  hτ : 0 < τ
  hζ1 : ζ ≤ 1
  hy' : WithLp.toLp 2 y' - WithLp.toLp 2 y =
    a • x₀ + b • WithLp.toLp 2 y + sv + c • (α • ph + z₀) + e
  hsmall : |c| * |α| * ‖ph‖ + (1 + 2 * ‖Ω‖ * ‖x₀‖ * ‖WithLp.toLp 2 y‖) * ‖e‖ ≤ τ / 2
  hRet : ∀ t ∈ Ret, t ∈ Icc (0 : Fin (p + 1) → ℝ) 1 ∧
    Ω (cubeRow x₀ w t) (WithLp.toLp 2 y) = 1 ∧ 0 < Ω (cubeRow x₀ w t) (WithLp.toLp 2 y')
  htime : ∀ t ∈ Ret, tm t = -Real.log (Ω (cubeRow x₀ w t) (WithLp.toLp 2 y'))
  hbound : ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * (2 * ζ) /
    ((τ / 2) / (‖x₀‖ * Cy + ‖WithLp.toLp 2 y‖ + 1))) ≤ s

/-- **The row test of Lemma 10.2 at a failing pair** (tex 4347–4354), with the time bound `htb` of
Lemma 7.6 -/
theorem RowRows.volume_le {p : ℕ} {Ret : Set (Fin (p + 1) → ℝ)} {s : ℝ≥0∞} {d₀ sz : ℕ}
    {y y' : Fin d₀ → ℝ} {SZ : Matrix (Fin d₀) (Fin sz) ℝ} {τ : ℝ} {x₀ : En d₀}
    {w : Fin (p + 1) → En d₀} {tm : (Fin (p + 1) → ℝ) → ℝ} {ζ : ℝ}
    (G : RowRows p Ret s y y' SZ τ x₀ w tm ζ) (hζ : 0 ≤ ζ) (htb : ∀ t ∈ Ret, |tm t| < ζ)
    (hfail : ¬ ∃ c : Fin sz → ℝ, eucl (y' - y - SZ *ᵥ c) ≤ τ) : volume Ret ≤ s :=
  (RowLabelP.toRowLabel (p := p) (Ret := Ret) (s := s) (y := y) (y' := y') (SZ := SZ) (τ := τ)
    { G with
      x₀ := x₀
      w := w
      ζ := ζ
      hζ := hζ
      hRet := fun t ht => ⟨(G.hRet t ht).1, (G.hRet t ht).2.1, (G.hRet t ht).2.2, by
        rw [sub_zero, ← G.htime t ht]; exact (htb t ht).le⟩ } hfail).volume_le

end Sat8Mix
end RationalBilliards
