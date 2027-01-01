/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.PatchCharts
import RationalBilliards.Sec08_Matching.JointTests

/-!
# The depth and its comparison along a plaque section

The Hodge norm at the earlier point may change along the section, while the depth must be a
function of the plaque label. `DepthCmp`: the depth of the paper up to the choice of comparable
norms on compact sets (tex 1946–1959).
-/

open MeasureTheory Set Filter
open scoped ENNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat6Depth

open StratumDisc StratumSkel PatchCharts DiscreteLoss

section Patch

variable {X : Type} [mX : MeasurableSpace X] {𝒜 Xs : Type} [MeasurableSpace 𝒜] [MeasurableSpace Xs]
  [StandardBorelSpace Xs] [Nonempty Xs]
  {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ} {Bst : ℝ} {ι : ℕ → X → 𝒜 × Xs}
  {Hc : ℕ → Set (𝒜 × Xs)} {d : ℕ}

/-- the integer `⌊W_j - W_J⌋` of the matching rule (eq:mj), `J` the first hit of the class of `j`
("The second term will be known from the past and the current plaque label", tex 2984) -/
noncomputable def flW (W : ℕ → X → ℝ) (Bst : ℝ) (Hs : ℕ → Set X) (N j : ℕ) (ω : X) : ℤ :=
  ⌊W j ω - W (firstHit (cls (nb Bst N) N (j % nb Bst N)) Hs ω) ω⌋

omit mX [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs] in
/-- two points with the same history record have the same integer `⌊W_i - W_J⌋` at a visit where
the data are measurable with respect to the record on a set `H` containing both points -/
private lemma flW_eq_of_rec {Rec : Type} [MeasurableSpace Rec] {rec : X → Rec} {H : Set X}
    {N i : ℕ} {r : ℤ}
    (h : ∀ s : Set (ℤ × 𝒜), MeasurableSet s → MeasurableSet[MeasurableSpace.comap rec inferInstance]
      (H ∩ dataOf W Bst (patchHs ι Hc) ι N i r ⁻¹' s)) {ω ω' : X} (h1 : ω ∈ H) (h2 : ω' ∈ H)
    (hrec : rec ω = rec ω') :
    flW W Bst (patchHs ι Hc) N i ω = flW W Bst (patchHs ι Hc) N i ω' := by
  have hs : MeasurableSet (({r + flW W Bst (patchHs ι Hc) N i ω} : Set ℤ) ×ˢ (univ : Set 𝒜)) :=
    (measurableSet_singleton _).prod MeasurableSet.univ
  obtain ⟨B, -, hB⟩ := h _ hs
  have hmem : ∀ ω₁ ∈ H, (rec ω₁ ∈ B ↔ flW W Bst (patchHs ι Hc) N i ω₁ =
      flW W Bst (patchHs ι Hc) N i ω) := fun ω₁ hω₁ => by
    change ω₁ ∈ rec ⁻¹' B ↔ _
    rw [hB]
    simp only [mem_inter_iff, hω₁, true_and, mem_preimage, mem_prod, mem_singleton_iff, mem_univ,
      and_true, dataOf, flW, add_right_inj]
  have h3 : rec ω' ∈ B := by
    rw [← hrec]
    exact (hmem ω h1).2 rfl
  exact ((hmem ω' h2).1 h3).symm

/-- **The first-row inputs of a patch force `⌊W_j - W_J⌋` to be unchanged by the resampling of
the hit coordinate at a hit**, off a mass `C_hist / N²` (fields `hvF`, `hFrec`, `hdiff`) -/
theorem PatchFirstRow.floor_resample_le (R : PatchFirstRow ρ W Bst ι Hc d) {N c k : ℕ}
    (hN : 1 ≤ N) (hk : k < (cls (nb Bst N) N c).card) :
    resampleMeasure ρ (R.hι (R.jc N c k)) (Hc (R.jc N c k))
      {y | flW W Bst (patchHs ι Hc) N (R.jc N c k) y.1 ≠
        flW W Bst (patchHs ι Hc) N (R.jc N c k)
          (R.θ (R.jc N c k) ((ι (R.jc N c k) y.1).1, y.2))} ≤
      ENNReal.ofReal (R.Chist / N ^ 2) := by
  set j := R.jc N c k with hj
  have hHm : MeasurableSet (patchHs ι Hc j) := R.hι j (R.hHc j)
  have hhit1 : ∀ᵐ y ∂(resampleMeasure ρ (R.hι j) (Hc j)), y.1 ∈ patchHs ι Hc j := by
    refine ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable ?_
    have e : (resampleMeasure ρ (R.hι j) (Hc j)).map Prod.fst = ρ.restrict (ι j ⁻¹' Hc j) :=
      Measure.fst_compProd _ _
    rw [e]
    exact ae_restrict_mem hHm
  refine (measure_mono_ae ?_).trans (R.hdiff N j hN)
  filter_upwards [hhit1, ae_resample_mem ρ (R.hι j) (R.hHc j)] with y h1 h2 hy hrec
  refine hy (flW_eq_of_rec (H := patchHs ι Hc j) (r := R.dec N ⟨0, R.hrec1 N⟩)
    (fun s hs => R.hFrec N c k hk _ (R.hvF N c k ⟨0, R.hrec1 N⟩ hk s hs)) h1 ?_ hrec)
  change ι j (R.θ j ((ι j y.1).1, y.2)) ∈ Hc j
  rw [R.hιθ j _ h2]
  exact h2

/-- **The first-row inputs are contradictory for a depth that varies along the sections**: if at
arbitrarily large `N` there is a visit of a class at which the resampling of the hit coordinate
changes `⌊W_j - W_J⌋` with mass at least `δ > 0`, no `PatchFirstRow` exists for `W`. -/
theorem PatchFirstRow.false_of_floor_osc (R : PatchFirstRow ρ W Bst ι Hc d) {δ : ℝ≥0∞}
    (hδ : 0 < δ) (hosc : ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ c k, k < (cls (nb Bst N) N c).card ∧
      δ ≤ resampleMeasure ρ (R.hι (R.jc N c k)) (Hc (R.jc N c k))
        {y | flW W Bst (patchHs ι Hc) N (R.jc N c k) y.1 ≠
          flW W Bst (patchHs ι Hc) N (R.jc N c k)
            (R.θ (R.jc N c k) ((ι (R.jc N c k) y.1).1, y.2))}) : False := by
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (R.Chist / N ^ 2)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    exact tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hδ))
  obtain ⟨N, hN, c, k, hk, hle⟩ := hosc (max N₀ 1)
  have h1 := PatchFirstRow.floor_resample_le R ((le_max_right _ _).trans hN) hk
  exact absurd (hle.trans h1) (not_le.2 (hN₀ N ((le_max_left _ _).trans hN)))

end Patch

section Cmp

open Dynamics Moduli Thm18 StratumCharts StageChartsV2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **The depth of the paper up to the choice of the norms** (D, tex 1946–1952): `W` is at bounded
distance from the depth `W₀` computed with the Hodge norms, at the visits whose plaque datum lies
in the compact restriction `Kr` ("choose a flat Euclidean norm on `F/G`" on each earlier patch,
with a terminal chart norm "uniformly comparable to the ordinary quotient norm on compact boxes") -/
def DepthCmp (P : PlaqueAtlas G Wf p) (Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ)))
    (W W₀ : ℕ → unitAreaLocus A → ℝ) : Prop :=
  ∃ C : ℝ, ∀ j x, PlaqueAtlasT.earlyPt P j x ∈ Kr → |W j x - W₀ j x| ≤ C

end Cmp

end Sat6Depth
end RationalBilliards
