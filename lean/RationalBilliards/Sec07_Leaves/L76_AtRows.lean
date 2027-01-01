/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.L76_Lists

/-!
# Lemma 7.6 at the rows of a patch, from the limit relation

`RelDisp76G` takes the hypothesis of Lemma 7.6 as the paper states it: "as the comparison errors
tend to zero, every limiting pair satisfies `Y' = a_q R_z Y` in limiting coordinates" (tex
2323–2325). "Every limiting pair has `q = 0` and a stabilizing translation, by Lemma 7.5" is proved
(`RelDisp76G.hlim`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal BoundedContinuousFunction

namespace RationalBilliards
namespace RelLists76

/-- **The list model of Lemma 7.6 with the limit relation as input.**  All fields are those of
`RelDisp76` (classified there) except `hlim`, replaced by:

* `hCc` (C): the compact set of labels is closed (automatic when `Z` is metrizable; kept as a
  field because `Z` is only pseudo-metric here).
* `u`, `hu` (D): the horocycle flow on `Z`, with measurable orbit maps.
* `a`, `ha`, `ha0` (D): the geodesic flow `a_q` on `Z`, continuous, with `a_0 = id`.
* `h73` (Lemma 7.3, tex 2275–2278): for a label of the compact set, "the stabilizer of `η` among
  the maps `a_q R_w` contains no element with `q ≠ 0`".  It must be proved for the objects (on the
  stratum: `Thm18.StratumInputs.h73_of_inputs`); the prover chooses the compact set inside the
  full-measure set of labels of Lemma 7.3.
* `hlimG` (G, tex 2321–2325, 4809–4815): in any limit of possible parameters at errors tending
  to zero and convergent labels of the compact set, there is a point `y` such that `y` and
  `a_q R_z y` are positive-time generic for the limiting label, and `a_q R_z` conjugates the
  horocycle orbit of `y` to that of its image with a constant change of time `c > 0`
  (tex 2315–2316).  Genericity is stated as in `map_eq_of_generic_pair`.

None of these is the conclusion of Lemma 7.5 (`a_q R_z` preserves the label) or of Lemma 7.6
(the lists): both are derived (`RelDisp76G.hlim`, `RelDisp76.exists_lists`). -/
structure RelDisp76G (Dat : Type) (pc k : ℕ) where
  Z : Type
  [pZ : PseudoMetricSpace Z]
  [sZ : TopologicalSpace.SeparableSpace Z]
  [mZ : MeasurableSpace Z]
  [bZ : BorelSpace Z]
  Kn : Type
  [nK : NormedAddCommGroup Kn]
  [iK : InnerProductSpace ℝ Kn]
  [fK : FiniteDimensional ℝ Kn]
  [mK : MeasurableSpace Kn]
  [bK : BorelSpace Kn]
  R : Kn → Z → Z
  hRm : Measurable fun x : Kn × Z => R x.1 x.2
  C : Set (ProbabilityMeasure Z)
  hC : IsCompact C
  hCc : IsClosed C
  St : ProbabilityMeasure Z → AddSubgroup Kn
  hSt : ∀ η ∈ C, ∀ w, w ∈ St η ↔ (η : Measure Z).map (R w) = η
  hRc : ∀ η ∈ C, ∀ w, ∀ᵐ p ∂(η : Measure Z),
    ContinuousAt (fun x : Kn × Z => R x.1 x.2) (w, p)
  S : ProbabilityMeasure Z → Submodule ℝ Kn
  hS : ∀ η ∈ C, (S η : Set Kn) = connectedComponentIn (St η : Set Kn) 0
  hQ : ∀ (η : ℕ → ProbabilityMeasure Z) (η₀ : ProbabilityMeasure Z) (v : ℕ → Kn) (v₀ : Kn),
    (∀ n, η n ∈ C) → η₀ ∈ C → Tendsto η atTop (𝓝 η₀) → Tendsto v atTop (𝓝 v₀) →
    (∀ n, v n ∈ (S (η n))ᗮ) → v₀ ∈ (S η₀)ᗮ
  E : Type
  l : Filter E
  [cl : l.IsCountablyGenerated]
  W : E → ProbabilityMeasure Z → Set (ℝ × Kn)
  B : Set (ℝ × Kn)
  hB : IsCompact B
  hWB : ∀ e, ∀ η ∈ C, W e η ⊆ B
  hWQ : ∀ e, ∀ η ∈ C, ∀ p ∈ W e η, p.2 ∈ (S η)ᗮ
  u : ℝ → Z → Z
  hu : ∀ z, Measurable fun s => u s z
  a : ℝ → Z → Z
  ha : ∀ q, Continuous (a q)
  ha0 : ∀ y, a 0 y = y
  h73 : ∀ η ∈ C, ∀ (q : ℝ) (z : Kn), (η : Measure Z).map (fun y => a q (R z y)) = η → q = 0
  hlimG : ∀ (e : ℕ → E) (η : ℕ → ProbabilityMeasure Z) (p : ℕ → ℝ × Kn)
    (η₀ : ProbabilityMeasure Z) (p₀ : ℝ × Kn), Tendsto e atTop l → (∀ n, η n ∈ C) →
    (∀ n, p n ∈ W (e n) (η n)) → Tendsto η atTop (𝓝 η₀) → Tendsto p atTop (𝓝 p₀) →
    ∃ (y : Z) (c : ℝ), 0 < c ∧
      (∀ s, a p₀.1 (R p₀.2 (u s y)) = u (c * s) (a p₀.1 (R p₀.2 y))) ∧
      (∀ f : Z →ᵇ ℝ, Tendsto (fun T : ℝ => (∫ s in (0 : ℝ)..T, f (u s y)) / T) atTop
        (𝓝 (∫ x, f x ∂(η₀ : Measure Z)))) ∧
      (∀ f : Z →ᵇ ℝ, Tendsto (fun T : ℝ =>
        (∫ s in (0 : ℝ)..T, f (u s (a p₀.1 (R p₀.2 y)))) / T) atTop
        (𝓝 (∫ x, f x ∂(η₀ : Measure Z))))
  lbl : Dat → ProbabilityMeasure Z
  par : Dat → (Fin (pc + 1) → ℝ) → ℝ × Kn
  hpar : ∀ w, Measurable (par w)
  crd : Dat → Kn →L[ℝ] (Fin k → ℝ)
  hcrd : ∀ w z, ‖crd w z‖ ≤ ‖z‖

attribute [instance] RelDisp76G.pZ RelDisp76G.sZ RelDisp76G.mZ RelDisp76G.bZ RelDisp76G.nK
  RelDisp76G.iK RelDisp76G.fK RelDisp76G.mK RelDisp76G.bK RelDisp76G.cl

variable {Dat : Type} {pc k : ℕ}

namespace RelDisp76G

/-- **"Every limiting pair has `q = 0` and a stabilizing translation, by Lemma 7.5"**
(tex 2332–2333), derived: Lemma 7.5 (`map_eq_of_generic_pair`) shows that `a_q R_z` preserves
the limiting label, Lemma 7.3 (`h73`) gives `q = 0`, and then `R_z` preserves the label, i.e.
`z ∈ St η₀`.  This is the field `hlim` of `RelDisp76`. -/
theorem hlim (M : RelDisp76G Dat pc k) (e : ℕ → M.E) (η : ℕ → ProbabilityMeasure M.Z)
    (p : ℕ → ℝ × M.Kn) (η₀ : ProbabilityMeasure M.Z) (p₀ : ℝ × M.Kn)
    (he : Tendsto e atTop M.l) (hηC : ∀ n, η n ∈ M.C) (hpW : ∀ n, p n ∈ M.W (e n) (η n))
    (hη : Tendsto η atTop (𝓝 η₀)) (hp : Tendsto p atTop (𝓝 p₀)) :
    p₀.1 = 0 ∧ p₀.2 ∈ M.St η₀ := by
  have hη₀ : η₀ ∈ M.C := M.hCc.mem_of_tendsto hη (Eventually.of_forall hηC)
  obtain ⟨y, c, hc, hconj, hy, hy'⟩ := M.hlimG e η p η₀ p₀ he hηC hpW hη hp
  have hRz : Measurable fun y : M.Z => M.R p₀.2 y :=
    M.hRm.comp (measurable_const.prodMk measurable_id)
  have hg : Measurable fun y : M.Z => M.a p₀.1 (M.R p₀.2 y) :=
    (M.ha p₀.1).measurable.comp hRz
  have hgc : ∀ᵐ z ∂(η₀ : Measure M.Z),
      ContinuousAt (fun y : M.Z => M.a p₀.1 (M.R p₀.2 y)) z := by
    filter_upwards [M.hRc η₀ hη₀ p₀.2] with z hz
    have h1 : ContinuousAt (fun y : M.Z => M.R p₀.2 y) z :=
      ContinuousAt.comp (f := fun y : M.Z => (p₀.2, y)) hz
        (Continuous.continuousAt (by fun_prop))
    exact (M.ha p₀.1).continuousAt.comp h1
  have hmap := map_eq_of_generic_pair M.u M.hu (η₀ : Measure M.Z)
    (fun y : M.Z => M.a p₀.1 (M.R p₀.2 y)) hg hgc hc y hconj hy hy'
  have hq : p₀.1 = 0 := M.h73 η₀ hη₀ p₀.1 p₀.2 hmap
  refine ⟨hq, (M.hSt η₀ hη₀ p₀.2).2 ?_⟩
  have hfun : (fun y : M.Z => M.a p₀.1 (M.R p₀.2 y)) = M.R p₀.2 := by
    funext y
    rw [hq, M.ha0]
  rwa [hfun] at hmap

/-- the model `RelDisp76` of Lemma 7.6, with its field `hlim` derived from the limit relation
`hlimG`, Lemma 7.5 (in Lean) and Lemma 7.3 (`h73`) -/
def toRelDisp76 (M : RelDisp76G Dat pc k) : RelDisp76 Dat pc k where
  Z := M.Z
  pZ := M.pZ
  sZ := M.sZ
  mZ := M.mZ
  bZ := M.bZ
  Kn := M.Kn
  nK := M.nK
  iK := M.iK
  fK := M.fK
  mK := M.mK
  bK := M.bK
  R := M.R
  hRm := M.hRm
  C := M.C
  hC := M.hC
  St := M.St
  hSt := M.hSt
  hRc := M.hRc
  S := M.S
  hS := M.hS
  hQ := M.hQ
  E := M.E
  l := M.l
  cl := M.cl
  W := M.W
  B := M.B
  hB := M.hB
  hWB := M.hWB
  hWQ := M.hWQ
  hlim := M.hlim
  lbl := M.lbl
  par := M.par
  hpar := M.hpar
  crd := M.crd
  hcrd := M.hcrd

end RelDisp76G

end RelLists76
end RationalBilliards
