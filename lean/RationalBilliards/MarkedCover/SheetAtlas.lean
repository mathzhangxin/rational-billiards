/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.BoxesAndLifts
import RationalBilliards.Sec07_Leaves.L717_SheetAtlas

/-!
# The sheet atlas of a marked cover

`Sat14.nonempty_sheetAtlas`: countably many small patches on which the projection is injective
cover the marked cover ("frame patches of compact closure", tex 2783–2800, 2943–2955), by second
countability.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat14

open Dynamics Moduli Thm18 Sheets717Atlas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **The sheet atlas exists** (tex 2783–2800, 2943–2955: "frame patches of compact closure", "the
enlarged injective sheet", "The entire closed cube has a fixed margin inside the chart") -/
theorem nonempty_sheetAtlas (G : Cover (g := g) (κ := κ) μ) (I7 : Sec7Inputs G)
    (hne : Nonempty G.Mt) : Nonempty (SheetAtlas G) := by
  choose W' W δ hW'o hWo hpW' hW'W hWc hinj hδ hmar using Sat6.exists_patch G I7
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.countable_cover_nhds
    (fun p => (hW'o p).mem_nhds (hpW' p))
  have hTne : T.Nonempty := by
    obtain ⟨p, hp, -⟩ := mem_iUnion₂.1 (hT.symm.subset (mem_univ hne.some))
    exact ⟨p, hp⟩
  obtain ⟨c, rfl⟩ := hTc.exists_eq_range hTne
  have hcov : ∀ p, ∃ i, p ∈ W' (c i) := fun p => by
    obtain ⟨q, ⟨i, rfl⟩, hq⟩ := mem_iUnion₂.1 (hT.symm.subset (mem_univ p))
    exact ⟨i, hq⟩
  exact ⟨{
    ι := ℕ
    cι := inferInstance
    In := fun i => W' (c i)
    Out := fun i => W (c i)
    mIn := fun i => (hW'o _).measurableSet
    mOut := fun i => (hWo _).measurableSet
    sub := fun i => hW'W _
    inj := fun i => hinj _
    cpt := fun i => ⟨closure (W (c i)), hWc _, subset_closure⟩
    δ := fun i => δ (c i)
    hδ := fun i => hδ _
    margin := fun i x hx hxc q hq hd => by
      have hb := mem_deckComplete hxc
      obtain ⟨w, hw⟩ := G.surj_Φ _ hb x rfl
      obtain ⟨w', hw'⟩ := G.surj_Φ _ hb q hq
      have h := hmar (c i) _ hb w (by rw [hw]; exact hx) (w' - w)
      rw [add_sub_cancel, hw', hw] at h
      exact h hd
    cover := fun C hC => by
      obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun i => W' (c i)) (fun i => hW'o _)
        fun p _ => mem_iUnion.2 (hcov p)
      exact ⟨t, inter_subset_left.trans ht⟩ }⟩

/-- the sheet atlas of the cover of the stratum inputs, chosen -/
noncomputable def sheetAtlas {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ)
    (I7 : Sec7Inputs I.G) : SheetAtlas I.G :=
  have := hS.connected_unitArea
  (nonempty_sheetAtlas I.G I7 ⟨I.G.sec (Classical.arbitrary _)⟩).some

end Sat14
end RationalBilliards
