/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.MarkedCover.SectionRegularity

/-!
# A regular and bounded Borel section of the marked cover

* `exists_bdd_regular_section`: a cover whose projection is proper modulo its deck group and which
  has a section bounded over compact sets has one that is, in addition, continuous along the
  support of `μ` on an open conull set (`Sat9Sec.RegularOn`; tex 2937–2955: the paper reads the
  earlier points in fixed marked charts).  `Sat9Top.CoverCore.toCover` takes this section.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat10Top
open Dynamics Moduli Thm18 GeomAtlas Sat9Sec

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- A Borel section that is regular *and* bounded over compact sets. -/
theorem exists_bdd_regular_section (G : Cover (g := g) (κ := κ) μ) [SFinite μ] (FI : FlatInputs G)
    (hb : ∀ C : Set (unitAreaLocus A), IsCompact C → ∃ L : Set G.Mt, IsCompact L ∧
      ∀ x ∈ C, x ∈ μ.support → G.sec x ∈ L) :
    ∃ s : unitAreaLocus A → G.Mt, Measurable s ∧ (∀ x ∈ μ.support, G.pr (s x) = x) ∧
      RegularOn μ s ∧ ∀ C : Set (unitAreaLocus A), IsCompact C → ∃ L : Set G.Mt, IsCompact L ∧
        ∀ x ∈ C, x ∈ μ.support → s x ∈ L := by
  classical
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have : LocallyCompactSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : TopologicalSpace.MetrizableSpace (unitAreaLocus A) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (unitAreaLocus A)
  let _ : MetricSpace (unitAreaLocus A) := TopologicalSpace.metrizableSpaceMetric _
  have := G.locallyCompactSpace_Mt
  let K : CompactExhaustion G.Mt := default
  have hsub : ∀ L : Set G.Mt, IsCompact L → ∃ n, L ⊆ K n := fun L hL => by
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hL
    exact ⟨n, hn⟩
  have hφ : ∀ n, ∃ k, n + 1 ≤ k ∧ ∀ x ∈ G.pr '' K n, x ∈ μ.support → G.sec x ∈ K k := fun n => by
    obtain ⟨L, hL, h⟩ := hb _ ((K.isCompact n).image G.pr_cont)
    obtain ⟨k, hk⟩ := hsub L hL
    exact ⟨max k (n + 1), le_max_right _ _, fun x hx hxs =>
      K.subset (le_max_left _ _) (hk (h x hx hxs))⟩
  choose φ hφ1 hφ2 using hφ
  -- the least admissible bound at `n`
  let Good : unitAreaLocus A → G.Mt → Prop := fun x q => G.pr q = x ∧
    ∀ n, x ∈ G.pr '' K n → q ∈ K (φ n)
  have hgood : ∀ᵐ x ∂μ, x ∈ G.good := by
    filter_upwards [G.ae_Ωs, Measure.support_mem_ae (μ := μ)] with x h1 h2 using ⟨h1, h2⟩
  obtain ⟨s, h1, h2, U, h3, h4, h5⟩ := exists_regular_of_local μ
    (Measure.isClosed_support (μ := μ)).measurableSet hgood Good G.sec G.sec_meas
    (fun x hx => ⟨G.pr_sec x hx, fun n hn => hφ2 n x hn hx⟩) (fun x hx => by
      obtain ⟨O, s, hO, hxO, hsc, hsp⟩ := exists_local_section G FI hx
      -- the first compact set that contains a lift of `x`
      have hex : ∃ n, x ∈ G.pr '' K n := by
        obtain ⟨n, hn⟩ := K.exists_mem (G.sec x)
        exact ⟨n, _, hn, G.pr_sec x hx.2⟩
      obtain ⟨p, hp, hpx⟩ := Nat.find_spec hex
      set n₀ := Nat.find hex with hn₀
      obtain ⟨γ, hγ⟩ := G.fiber (s x) p ((hsp x ⟨hxO, hx.2⟩).trans hpx.symm)
        (by rw [hsp x ⟨hxO, hx.2⟩]; exact hx.1)
      -- the earlier compact sets have no lift near `x`
      let C₀ : Set (unitAreaLocus A) := ⋃ n ∈ Finset.range n₀, G.pr '' K n
      have hC₀ : IsClosed C₀ := (Finset.range n₀).finite_toSet.isClosed_biUnion fun n _ =>
        ((K.isCompact n).image G.pr_cont).isClosed
      have hxC : x ∉ C₀ := fun h => by
        obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 h
        exact Nat.find_min hex (Finset.mem_range.1 hn) hxn
      have hcγ : ContinuousOn (fun y => γ • s y) (O ∩ μ.support) :=
        (G.deck_cont γ).comp_continuousOn hsc
      have hnear : ∀ᶠ y in 𝓝[O ∩ μ.support] x, γ • s y ∈ K (n₀ + 1) := by
        have h6 := hcγ x ⟨hxO, hx.2⟩
        refine h6 ?_
        show K (n₀ + 1) ∈ 𝓝 (γ • s x)
        rw [hγ]
        exact mem_interior_iff_mem_nhds.1 (K.subset_interior_succ n₀ hp)
      obtain ⟨O', hO', hxO', hOO⟩ := mem_nhdsWithin.1 hnear
      refine ⟨O ∩ O' ∩ C₀ᶜ, fun y => γ • s y, (hO.inter hO').inter hC₀.isOpen_compl,
        ⟨⟨hxO, hxO'⟩, hxC⟩, hcγ.mono fun y hy => ⟨hy.1.1.1, hy.2⟩, fun y hy => ⟨?_, ?_⟩⟩
      · rw [G.pr_deck]; exact hsp y ⟨hy.1.1.1, hy.2⟩
      · intro n hn
        have h7 : n₀ ≤ n := by
          by_contra hlt
          exact hy.1.2 (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 (not_le.1 hlt), hn⟩)
        exact K.subset ((Nat.add_le_add_right h7 1).trans (hφ1 n))
          (hOO ⟨hy.1.1.2, hy.1.1.1, hy.2⟩))
  refine ⟨s, h1, fun x hx => (h2 x hx).1, ⟨U, h3, h4, h5⟩, fun C hC => ?_⟩
  obtain ⟨L, hL, hLC⟩ := FI.proper C hC
  obtain ⟨n, hn⟩ := hsub L hL
  refine ⟨K (φ n), K.isCompact _, fun x hxC hxs => (h2 x hxs).2 n ?_⟩
  obtain ⟨γ, hγ⟩ := hLC (G.sec x) (by rw [G.pr_sec x hxs]; exact hxC)
  exact ⟨γ • G.sec x, hn hγ, by rw [G.pr_deck, G.pr_sec x hxs]⟩

end Sat10Top
end RationalBilliards
