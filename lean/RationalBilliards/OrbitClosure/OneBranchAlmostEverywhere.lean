/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.OrbitClosure.Germs

/-!
# Almost every point of the stratum on the orbit closure has one branch

Paper v14, tex 1004–1011: "Its multiple-branch set can be discarded on every limit considered here.
Indeed, this set is closed, invariant, and locally a finite union of proper intersections in the
period charts."  Here for the stratum of the paper, whose points may have branches that the level
cover separates: two branches at a point of the stratum are compared through the changes of the
marking.  A branch and a different one meet in a proper subspace, which is null for the affine
measure (`Sat18Com.null_subspace`).

* `near_null`: the statement near a pair of points of the marked cover;
* **`ae_germ`**: for `μ`-almost every `x`, all points of the marked cover over the point `uproj x`
  of the stratum have the same branch.

No `sorry`, no axiom of its own.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal MatrixGroups Matrix Dynamics

namespace RationalBilliards
namespace Sat22M

open Sec13 Moduli Sat19Com Sat20U Sat21 Thm18 CoverProper

set_option linter.unusedSectionVars false

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {G : DevCover (g := g) (κ := κ) μ}

/-- near a pair of points of the marked cover, the points with different branches are null -/
theorem near_null (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (H : 𝔐.CoverGeom)
    (p q : G.Mt) : ∃ O ∈ 𝓝 p, ∃ W ∈ 𝓝 q, μ (G.pr '' {p' | p' ∈ O ∧ ∃ q' ∈ W,
      F 𝔐 G q' = F 𝔐 G p' ∧ germ 𝔐 G p' ≠ germ 𝔐 G q'}) = 0 := by
  have hP := hS.periodManifold
  have hprob := hμ.isProbabilityMeasure
  obtain ⟨-, -, -, -, n, hn, -, hbr⟩ := hμ
  set Cone : Set X := radialConeMap A '' (univ ×ˢ μ.support) with hCone
  have hMC : ∀ r : G.Mt, (G.pr r : X) ∈ Cone := fun r =>
    ⟨(1, G.pr r), ⟨trivial, G.pr_mem r⟩, one_smul _ _⟩
  obtain ⟨e, he, hx, k, V, U, c, μW, hk, hfr, hUo, hxU, hUe, hc, himg, hmap⟩ := hbr _ (hMC p)
  have he' := chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) (G.pr q : X)
  have hy := mem_chart_source (PeriodSpace (abelianPeriodDim g m)) (G.pr q : X)
  set e' := chartAt (PeriodSpace (abelianPeriodDim g m)) (G.pr q : X)
  obtain ⟨ι, hιi, hι⟩ := G.chart p _ he hx
  obtain ⟨ι', hι'i, hι'⟩ := G.chart q _ he' hy
  obtain ⟨𝒯, hfin, hgood, hlist⟩ := near_iso H he hx he' hy
  have hpr : Tendsto (fun r : G.Mt => (G.pr r : X)) (𝓝 p) (𝓝 (G.pr p : X)) :=
    (continuous_subtypeVal.comp G.pr_cont).tendsto p
  -- the row space at `p` is one of the branches of the level cover
  obtain ⟨i, hi⟩ : ∃ i, LinearMap.range ι ≤ V i := by
    obtain ⟨i, hi⟩ := exists_top (G := G) (p := p) (V := fun j => (V j).comap ι) (by
      filter_upwards [hι, hpr.eventually (hUo.mem_nhds hxU)] with r a1 a2
      have h1 : e (G.pr r : X) ∈ e '' (U ∩ Cone) := ⟨_, ⟨a2, hMC r⟩, rfl⟩
      rw [himg] at h1
      obtain ⟨j, hj⟩ := mem_iUnion.1 h1.2
      rw [a1] at hj
      exact ⟨j, hj.1, hj.2⟩)
    refine ⟨i, ?_⟩
    rintro _ ⟨v, rfl⟩
    have h1 : v ∈ (V i).comap ι := by rw [show (V i).comap ι = ⊤ from hi]; trivial
    exact h1
  have h1 : Tendsto (fun r : G.Mt × G.Mt => r.1) (𝓝 (p, q)) (𝓝 p) := continuous_fst.tendsto _
  have h2 : Tendsto (fun r : G.Mt × G.Mt => r.2) (𝓝 (p, q)) (𝓝 q) := continuous_snd.tendsto _
  -- one map of the list
  have key : ∀ T ∈ 𝒯, ∃ B : Set (unitAreaLocus A), μ B = 0 ∧
      ∀ᶠ r : G.Mt × G.Mt in 𝓝 (p, q), e' (G.pr r.2 : X) = pm T (e (G.pr r.1 : X)) →
        germ 𝔐 G r.1 = germ 𝔐 G r.2 ∨ G.pr r.1 ∈ B := by
    intro T hT
    by_cases hW : ∀ v, T (ι v) ∈ LinearMap.range ι'
    · exact ⟨∅, measure_empty, (eventually_germ rfl he he' hx hy (hgood T hT) hιi hι hι'i hι'
        hW).mono fun r hr h => Or.inl (hr h)⟩
    · set Q := LinearMap.range ι ⊓ (LinearMap.range ι').comap T.toLinearMap with hQd
      obtain ⟨N, hN, hN0⟩ := Sat18Com.null_subspace hP hn he hUo hxU hUe hc hmap Q fun j hj => by
        have h3 : V j = V i := Submodule.eq_of_le_of_finrank_eq
          (hj.trans (inf_le_left.trans hi)) (by rw [hfr, hfr])
        refine hW fun v => ?_
        have h4 : ι v ∈ Q := hj (by rw [h3]; exact hi ⟨v, rfl⟩)
        exact h4.2
      refine ⟨_, hN0, ?_⟩
      filter_upwards [h1.eventually hι, h2.eventually hι',
        h1.eventually (G.pr_cont.continuousAt.preimage_mem_nhds hN)] with r a1 a2 a3 h
      refine Or.inr ⟨a3, ?_⟩
      rw [a2] at h
      rw [a1] at h ⊢
      exact ⟨⟨⟨_, rfl⟩, ⟨_, congrArg Prod.fst h⟩⟩, ⟨⟨_, rfl⟩, ⟨_, congrArg Prod.snd h⟩⟩⟩
  choose! B hB0 hB using key
  have h3 : Tendsto (fun r : G.Mt × G.Mt => (G.pr r.1, G.pr r.2)) (𝓝 (p, q))
      (𝓝 (G.pr p, G.pr q)) :=
    ((G.pr_cont.comp continuous_fst).prodMk (G.pr_cont.comp continuous_snd)).tendsto _
  have h4 : ∀ᶠ r : G.Mt × G.Mt in 𝓝 (p, q), F 𝔐 G r.2 = F 𝔐 G r.1 →
      germ 𝔐 G r.1 = germ 𝔐 G r.2 ∨ G.pr r.1 ∈ ⋃ T ∈ 𝒯, B T := by
    filter_upwards [h3.eventually hlist, (eventually_all_finite hfin).2 hB] with r a1 a2 h
    obtain ⟨T, hT, h5⟩ := a1 ((uproj_eq_iff 𝔐).1 h.symm)
    exact (a2 T hT h5).imp id fun h6 => mem_iUnion₂.2 ⟨T, hT, h6⟩
  rw [nhds_prod_eq] at h4
  obtain ⟨P, hP', Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 h4
  refine ⟨_, hP', _, hQ, measure_mono_null ?_ ((measure_biUnion_null_iff hfin.countable).2 hB0)⟩
  rintro _ ⟨p', ⟨a1, q', a2, a3, a4⟩, rfl⟩
  exact (hPQ a1 a2 a3).resolve_left a4

/-- **for `μ`-almost every `x` the point `uproj x` of the stratum has one branch** (tex
1004–1011) -/
theorem ae_germ (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (H : 𝔐.CoverGeom)
    (hG : G.ProperMod) : ∀ᵐ x ∂μ, ∀ p q : G.Mt, G.pr p = x → F 𝔐 G q = F 𝔐 G p →
      germ 𝔐 G p = germ 𝔐 G q := by
  have := G.locallyCompactSpace_Mt
  have hnull : ∀ p : G.Mt, ∃ O ∈ 𝓝 p, μ (G.pr '' {p' | p' ∈ O ∧ ∃ q',
      F 𝔐 G q' = F 𝔐 G p' ∧ germ 𝔐 G p' ≠ germ 𝔐 G q'}) = 0 := by
    intro p
    obtain ⟨K, hK, hKp⟩ := exists_compact_mem_nhds p
    obtain ⟨L, hL, hLK⟩ := hG _ ((isProperMap_uproj H).isCompact_preimage
      (hK.image (continuous_F 𝔐 G)))
    choose O hO W hW h0 using fun q => near_null (𝔐 := 𝔐) hμ H p q
    obtain ⟨t, -, ht⟩ := hL.elim_nhds_subcover W fun q _ => hW q
    refine ⟨K ∩ ⋂ q ∈ t, O q, Filter.inter_mem hKp ((biInter_finset_mem t).2 fun q _ => hO q),
      measure_mono_null ?_ ((measure_biUnion_null_iff t.countable_toSet).2 fun q _ => h0 q)⟩
    rintro _ ⟨p', ⟨⟨a1, a2⟩, q', a3, a4⟩, rfl⟩
    obtain ⟨γ, hγ⟩ := hLK q' ⟨p', a1, a3.symm⟩
    obtain ⟨q, hq, hγq⟩ := mem_iUnion₂.1 (ht hγ)
    refine mem_iUnion₂.2 ⟨q, hq, p', ⟨mem_iInter₂.1 a2 q hq, γ • q', hγq, ?_, ?_⟩, rfl⟩
    · rw [F_deck, a3]
    · rwa [germ_deck]
  choose O hO h0 using hnull
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.countable_cover_nhds hO
  refine measure_mono_null ?_ ((measure_biUnion_null_iff hTc).2 fun p _ => h0 p)
  intro x hx
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hx
  obtain ⟨p', q', rfl, h1, h2⟩ := hx
  obtain ⟨p, hp, hpp⟩ := mem_iUnion₂.1 (hT.symm.subset (mem_univ p'))
  exact mem_iUnion₂.2 ⟨p, hp, p', ⟨hpp, q', h1, h2⟩, rfl⟩

end Sat22M
end RationalBilliards
