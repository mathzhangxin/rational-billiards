/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.FiniteList
import RationalBilliards.Sec10_Mixed.RowListCovers

/-!
# The lists of Lemma 7.6 for the relative stage, without enlarged rays

In the proof of Lemma 11.6 the bounded list of displacements comes from Lemma 7.6 (tex 2320–2351),
applied to the pairs `(-log Ω(x, y'), Γ_j(H x / d))` (tex 4828–4834). `RelDisp76` is the model of
the rows of one patch, `RelDisp76.exists_lists` the lemma for it, and `RelDisp76.eventually_lists`
the statement in the paper's order of choices.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace RationalBilliards
namespace RelLists76

open StageMixRelV9

/-- **The list model of Lemma 7.6 for the rows of one patch at the relative stage.**

Fields (classification; "tex" refers to the paper, v14):

* `Z`, `Kn`, `R`, `hRm` (D): the space of terminal points (the marked cover), the kernel `K` with
  its fixed Euclidean structure ("the orthogonal complement in fixed Euclidean coordinates", tex
  2298) and the relative translations `R_w`, "extending the action measurably outside its open
  domain" (tex 2339–2341).
* `C`, `hC`: the compact set of labels of the retained terminal points ("Take a compact set of
  generic points with their exceptional labels `η` and planes `S(η)`", tex 2321–2322; "Include `S`,
  `Q`, `η` and the generic points in the compact terminal graph", tex 4827).
* `St`, `hSt` (D): the closed subgroup of `K` stabilizing the label (Definition 7.4, tex
  2295–2299).
* `hRc` (G): "joint continuity at its complete points, which form a set of full measure" (tex
  2338–2339).
* `S`, `hS` (D): `S(η)` is the identity component of the stabilizer (Definition 7.4).
* `hQ` (C + D): the planes `Q(η) = K ⊖ S(η)` vary continuously on the compact set ("pass to
  convergent labels, planes and unit directions", tex 2335–2336; the compact set of labels *and
  planes* is chosen with this property, by Lusin's theorem for the measurable map `η ↦ S(η)`).
* `E`, `l` (D): the comparison errors tending to zero ("as the comparison errors tend to zero", tex
  2324).
* `W` (D): the possible parameters `(q, z)` at the error level `e` and the label `η`.
* `B`, `hB`, `hWB` (G): "a parameter `(q, z)` lies in a fixed compact set" (tex 2323; at the stage
  `z = O(c)`, tex 4842, and `Ω(x, y')` is close to one).
* `hWQ` (D): "with `z ∈ Q`" (tex 2323; `Γ_j` has values in `Q`, tex 4795–4798).
* `hlim` (**G + E in one piece; the E part is not discharged here**): it states the *first sentence
  of the proof* of Lemma 7.6, "Every limiting pair has `q = 0` and a stabilizing translation, by
  Lemma 7.5" (tex 2332–2333), i.e. the hypothesis of Lemma 7.6 "Assume that, as the comparison
  errors tend to zero, every limiting pair satisfies `Y' = a_q R_z Y` in limiting coordinates" (G;
  tex 2323–2325; at the stage tex 4809–4815, "both terminal labels are genuine in joint limits …
  the terminal points are related by the limit of `a_{-log Ω(x,y')} R_{Γ_j(Hx/d)}`") **with Lemma
  7.5 (tex 2307–2311) and Lemma 7.3 already applied**. It is the hypothesis `hlim` of
  `finite_list_of_displacements` verbatim, and it is not the conclusion of Lemma 7.6 (the bound
  `M₀` and the lists), which is proved from it. **Split in `Sec07_Leaves/L76_AtRows.lean`**:
  `RelDisp76G` has
  the limit relation `hlimG` (G) and Lemma 7.3 `h73` as fields, and `RelDisp76G.hlim` derives this
  field by Lemma 7.5 in Lean (`map_eq_of_generic_pair`); the stage `Rel24.StageRelIn24` asks
  `RelDisp76G`. On the stratum the two lemmas are also available for a pair of the cover.
* `lbl` (D): the common label of the two points of a data value ("paired points have the same
  label", tex 2322).
* `par`, `hpar` (D): the parameter `(-log Ω(x, y'), Γ_j(H x / d))` of a row of the section cube
  (tex 4829–4830).
* `crd`, `hcrd` (D): the coordinates of the `Q`-part in an orthonormal frame of `Q(η)` ("Use an
  orthonormal basis `ξ_1, …, ξ_{dim Q}` of `Q^*`, extended by zero on `S`", tex 4850–4851); a
  linear map of norm at most one.

None of the fields is the conclusion of Lemma 7.6 (a bound on the number of alternatives): that
is `RelDisp76.exists_lists`, proved from `finite_list_of_displacements`.

**Satisfiability.** A small model is `toy` (`Z = K = ℝ`, trivial stabilizer, nonzero possible
parameters); the model on the stratum is `relDisp76S` (`Sec07_Leaves/L76_OnStratum.lean`). Note that
the labels
here are probability measures on `Z` and `St` is defined by `η.map (R w) = η` on `Z`: `Z` cannot be
the marked cover with the counting lift of the label, which is not a finite measure when the label
is `U`-invariant and its lift is nonzero; the paper's `Z` is the unit-area locus itself, where
`R_w` is defined on an open set of full measure and extended measurably (tex 2339–2341). -/
structure RelDisp76 (Dat : Type) (pc k : ℕ) where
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
  hlim : ∀ (e : ℕ → E) (η : ℕ → ProbabilityMeasure Z) (p : ℕ → ℝ × Kn)
    (η₀ : ProbabilityMeasure Z) (p₀ : ℝ × Kn), Tendsto e atTop l → (∀ n, η n ∈ C) →
    (∀ n, p n ∈ W (e n) (η n)) → Tendsto η atTop (𝓝 η₀) → Tendsto p atTop (𝓝 p₀) →
    p₀.1 = 0 ∧ p₀.2 ∈ St η₀
  lbl : Dat → ProbabilityMeasure Z
  par : Dat → (Fin (pc + 1) → ℝ) → ℝ × Kn
  hpar : ∀ w, Measurable (par w)
  crd : Dat → Kn →L[ℝ] (Fin k → ℝ)
  hcrd : ∀ w z, ‖crd w z‖ ≤ ‖z‖

attribute [instance] RelDisp76.pZ RelDisp76.sZ RelDisp76.mZ RelDisp76.bZ RelDisp76.nK
  RelDisp76.iK RelDisp76.fK RelDisp76.mK RelDisp76.bK RelDisp76.cl

variable {Dat : Type} {pc k : ℕ}

namespace RelDisp76

/-- **The displacement of a row in the format of `CoverList`**: `(q, 0, coordinates of z)` for
the parameter `(q, z)` of the row ("the possible pairs `(-log Ω(x,y'), Γ_j(Hx/d))`",
tex 4829–4830).  There is no scalar coordinate at this stage: the middle entry is `0`. -/
def dsp (Md : RelDisp76 Dat pc k) (w : Dat) (t : Fin (pc + 1) → ℝ) : ℝ × ℝ × (Fin k → ℝ) :=
  ((Md.par w t).1, 0, Md.crd w (Md.par w t).2)

lemma measurable_dsp (Md : RelDisp76 Dat pc k) (w : Dat) : Measurable (Md.dsp w) :=
  (measurable_fst.comp (Md.hpar w)).prodMk
    (measurable_const.prodMk
      ((Md.crd w).continuous.measurable.comp (measurable_snd.comp (Md.hpar w))))

/-- the scalar coordinate of the displacement vanishes -/
@[simp] lemma dsp_scalar (Md : RelDisp76 Dat pc k) (w : Dat) (t : Fin (pc + 1) → ℝ) :
    (Md.dsp w t).2.1 = 0 := rfl

/-- the displacement format does not increase distances to a list entry `(0, z)` -/
lemma dist_dsp_le (Md : RelDisp76 Dat pc k) (w : Dat) (a : ℝ) (u z : Md.Kn) :
    dist ((a, (0 : ℝ), Md.crd w u) : ℝ × ℝ × (Fin k → ℝ)) (0, 0, Md.crd w z) ≤
      dist ((a, u) : ℝ × Md.Kn) (0, z) := by
  rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  refine max_le (le_max_left _ _) (max_le ?_ ?_)
  · change dist (0 : ℝ) 0 ≤ _
    rw [dist_self]
    exact le_max_of_le_left dist_nonneg
  · refine le_max_of_le_right ?_
    change dist (Md.crd w u) (Md.crd w z) ≤ dist u z
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact Md.hcrd w _

/-- **Lemma 7.6 for the rows of the patch** (from `finite_list_of_displacements`): there is one
bound `M₀` such that for every `ζ > 0`, at all sufficiently small error levels `e`, every
measurable set `Ret` of rows of one data value `w` whose label lies in the compact set and whose
parameters are possible at the level `e` has a `CoverList` with at most `M₀` alternatives at
radius `ζ` ("for every `ζ > 0`, at sufficiently small errors and for each fixed label, all
possible parameters are within `ζ` of a list of at most `M₀` pairs `(0, z_i)` with `z_i ∈ Q`.
The bound `M₀` is independent of `ζ`", tex 2325–2328; "The approximating list may consist of
actual sampled displacements", tex 2348–2349: the centers of `CoverList` are displacements of
rows of `Ret`). -/
theorem exists_lists (Md : RelDisp76 Dat pc k) :
    ∃ M₀ : ℕ, ∀ ζ : ℝ, 0 < ζ → ∀ᶠ e in Md.l, ∀ (w : Dat) (Ret : Set (Fin (pc + 1) → ℝ)),
      MeasurableSet Ret →
      (∀ t ∈ Ret, Md.lbl w ∈ Md.C ∧ Md.par w t ∈ Md.W e (Md.lbl w)) →
      Nonempty (CoverList Ret (Md.dsp w) M₀ ζ) := by
  classical
  obtain ⟨M₀, hM₀⟩ := finite_list_of_displacements Md.hRm Md.hC Md.St Md.hSt Md.hRc Md.S Md.hS
    Md.hQ Md.l Md.W Md.hB Md.hWB Md.hWQ Md.hlim
  refine ⟨M₀, fun ζ hζ => ?_⟩
  filter_upwards [hM₀ ζ hζ] with e he w Ret hRm hR
  by_cases hne : Ret.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    obtain ⟨L, hL, -, hcov⟩ := he (Md.lbl w) (hR t₀ ht₀).1
    refine exists_coverList hRm (Md.measurable_dsp w)
      (L.image fun z => ((0 : ℝ), (0 : ℝ), Md.crd w z)) (Finset.card_image_le.trans hL)
      fun t ht => ?_
    obtain ⟨z, hz, hd⟩ := hcov _ (hR t ht).2
    exact ⟨_, Finset.mem_image.2 ⟨z, hz, rfl⟩,
      lt_of_le_of_lt (Md.dist_dsp_le w (Md.par w t).1 (Md.par w t).2 z) hd⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    exact exists_coverList MeasurableSet.empty (Md.measurable_dsp w) ∅ (by simp)
      fun t ht => absurd ht (notMem_empty t)

/-- the uniform bound of the lists of the model (fixed with the model, before any tolerance:
"The bound `M₀` is independent of `ζ`", tex 2327–2328) -/
noncomputable def M₀ (Md : RelDisp76 Dat pc k) : ℕ := Md.exists_lists.choose

/-- **the lists of Lemma 7.6 exist at the tolerance `ζ` and the error level `e`**: every
measurable set of rows of one data value whose label is retained and whose parameters are
possible at the level `e` has a cover list with the uniform bound `Md.M₀` at radius `ζ` -/
def Lists (Md : RelDisp76 Dat pc k) (ζ : ℝ) (e : Md.E) : Prop :=
  ∀ (w : Dat) (Ret : Set (Fin (pc + 1) → ℝ)), MeasurableSet Ret →
    (∀ t ∈ Ret, Md.lbl w ∈ Md.C ∧ Md.par w t ∈ Md.W e (Md.lbl w)) →
    Nonempty (CoverList Ret (Md.dsp w) Md.M₀ ζ)

/-- **Lemma 7.6 in the order of the paper**: for every tolerance `ζ > 0` the lists exist at all
sufficiently small error levels ("once the comparison errors are small enough", tex 4833). -/
theorem eventually_lists (Md : RelDisp76 Dat pc k) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ e in Md.l, Md.Lists ζ e :=
  Md.exists_lists.choose_spec ζ hζ

end RelDisp76

end RelLists76
end RationalBilliards
