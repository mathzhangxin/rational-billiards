/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.GridOfMessages
import RationalBilliards.Sec09_Counting.IncrementsOfMessageCode
import RationalBilliards.Sec08_Matching.MatchingCells

/-!
# The messages of the discrete stage, the used labels

Paper, Definition 9.1(c) (tex 3600–3610), 2864–2880, 4053–4070.

* `msgForm_sel`: the message of a hit has the form `MsgForm` (its cells and those of the selected
patch
  are the cells of the message code at the label of the hit), when the cells of the patches are
  those of the code (`CellsOf`; true for the constructed patches by definition);
* `IsUsed`, `VisOK`: the used labels and the sources whose visits have used labels (they exist:
  `Sec08_Matching/UsedLabels.lean`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat15Disc

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3 StageTestsV4 Sat13Disc
open Dynamics Moduli Thm18 Thm18.StratumInputs StageCodingV3 StageChartsV2 StratumCharts
  GeomAtlas StratumDisc2 ChartRestStage Sat7DiscMsg PatchCharts

section First

/-- the values of the code of the first patch -/
lemma firstCode_cases₀ {Y : Type} {n : ℕ} (H : Fin n → Set Y) (c : Fin n → Y → ℤ × ℕ) (y : Y) :
    Sat7DiscMsg.firstCode H c y = 0 ∨ ∃ i : Fin n,
      Sat7DiscMsg.firstCode H c y = Encodable.encode ((i : ℕ), c i y) + 1 := by
  classical
  by_cases h : ∃ i, y ∈ H i
  · right
    obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n)) {i | y ∈ H i} h
    refine ⟨i, ?_⟩
    unfold Sat7DiscMsg.firstCode
    rw [Finset.sum_eq_single i, ite_eq_left ⟨hi, fun i' h1 h2 => hmin i' h2 h1⟩]
    · intro b _ hb
      refine ite_eq_right fun h1 => ?_
      rcases lt_or_gt_of_ne hb with h2 | h2
      · exact hmin b h1.1 h2
      · exact h1.2 i h2 hi
    · exact fun h1 => absurd (Finset.mem_univ i) h1
  · left
    unfold Sat7DiscMsg.firstCode
    exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h1 => h ⟨i, h1.1⟩

/-- the entry of the first patch that is hit, with the hit -/
lemma firstCode_cases' {Y : Type} [MeasurableSpace Y] {n : ℕ} (H : Fin n → Set Y)
    (c : Fin n → Y → ℤ × ℕ) (y : Y) : firstCode H c y = 0 ∨ ∃ i : Fin n, y ∈ H i ∧
      firstCode H c y = Encodable.encode ((i : ℕ), c i y) + 1 := by
  classical
  by_cases h : ∃ i, y ∈ H i
  · right
    obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n)) {i | y ∈ H i} h
    refine ⟨i, hi, ?_⟩
    have h1 := firstDec_firstCode H c hi (fun i' hi' h' => hmin i' h' hi')
    rcases firstCode_cases₀ H c y with h2 | ⟨i₂, h2⟩
    · rw [h2] at h1; simp [firstDec] at h1
    · rw [h2] at h1 ⊢
      rw [firstDec, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, Encodable.encodek] at h1
      rw [Option.some.inj h1]
  · left
    rcases firstCode_cases₀ H c y with h2 | ⟨i, h2⟩
    · exact h2
    · unfold firstCode at h2 ⊢
      refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h3 => h ⟨i, h3.1⟩

end First

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

section Msg

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas G Wf p}

/-- **the cells of the patches are those of the message code** (D; tex 2897–2899, 3603–3605): a
finer index with at most `Nt` values, the patch index and the cells of the global label at the
integers `m-1, m, m+1` -/
def CellsOf (L : PatchLayer P) (C : CodeIn P) (Nt : ℕ) : Prop :=
  ∀ i N j m a, ∃ t < Nt, L.cp i N j (m, a) = patchCell C j t m (L.glp i a)

/-- **the message of a hit** (tex 3600–3610) -/
theorem msgForm_sel {L : PatchLayer P} {C : CodeIn P} {Nt : ℕ} (hL : CellsOf L C Nt)
    (W : ℕ → unitAreaLocus A → ℝ) (Bst : ℝ) (Hs : ℕ → Set (unitAreaLocus A)) (N j : ℕ)
    {ω : unitAreaLocus A} (h : PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j) :
    MsgForm C L.Kp Nt j (PlaqueAtlasT.earlyPt P j ω).1 (StratumSkel.mjOf W Bst Hs N j ω,
      DiscreteBuilder24.cellX C (L.sel W Bst) N j (StratumSkel.mjOf W Bst Hs N j ω)
        (PlaqueAtlasT.earlyPt P j ω)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  have h0 : L.sel W Bst N j (PlaqueAtlasT.earlyPt P j ω) =
      firstCode (fun i => patchHs (L.ιp i) (L.Hcp i) j) (L.mc W Bst N j) ω :=
    L.sel_earlyPt Bst N j ω h
  rcases firstCode_cases' (fun i => patchHs (L.ιp i) (L.Hcp i) j) (L.mc W Bst N j) ω with
    h1 | ⟨i, hi, h1⟩
  · exact Or.inl (h0.trans h1)
  · obtain ⟨t, ht, h2⟩ := hL i N j (StratumSkel.mjOf W Bst (patchHs (L.ιp i) (L.Hcp i)) N j ω)
      ((L.ιp i) j ω).1
    rw [L.hgl i j ω hi] at h2
    refine Or.inr ⟨i, i.2, StratumSkel.mjOf W Bst (patchHs (L.ιp i) (L.Hcp i)) N j ω, t, ht,
      Sat6Cell.abs_mjOf_sub_le W Bst _ _ N j ω, ?_⟩
    rw [← h2]
    exact h0.trans h1

end Msg

section Used

variable (I : StratumInputs 𝔐 μ) {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas I.G Wf p) (lbl : ℕ × P.𝒜 → Measure (unitAreaLocus A))
  (lab : unitAreaLocus A → Measure (unitAreaLocus A))

/-- **a set of used labels** (tex 3687–3689) -/
def IsUsed (𝒢 : Set (ℕ × P.𝒜)) : Prop :=
  MeasurableSet 𝒢 ∧ ∀ a ∈ 𝒢, LabOK I.G P lbl I.relStab a

/-- **the sources whose visits have used labels and planes with `D ∩ K = S(η)`** (tex 2465, 2497,
3484, 3687–3689); the label carried by the plaque datum is that of the source (tex 3023–3025) -/
def VisOK (𝒢 : Set (ℕ × P.𝒜)) : Set (unitAreaLocus A) :=
  {ω | ∀ j, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
    (PlaqueAtlasT.earlyPt P j ω).1 ∈ 𝒢 ∧ lbl (PlaqueAtlasT.earlyPt P j ω).1 = lab ω ∧
    ∀ c, I.G.V.absP (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c) = 0 →
      labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c ∈
        I.relStab (lbl (PlaqueAtlasT.earlyPt P j ω).1)}

end Used

/-- a property of almost every point holds on a measurable conull set -/
theorem exists_srcSet {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} {q : Z → Prop}
    (h : ∀ᵐ ω ∂ρ, q ω) :
    ∃ Gs : {s : Set Z // MeasurableSet s}, (∀ ω ∈ Gs.1, q ω) ∧ ∀ᵐ ω ∂ρ, ω ∈ Gs.1 := by
  obtain ⟨t, h1, h2, h3⟩ := h.exists_measurable_mem
  exact ⟨⟨t, h2⟩, h3, h1⟩

end Sat15Disc
end RationalBilliards
