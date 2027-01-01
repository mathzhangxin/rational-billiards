/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.PatchesCoverHits
import RationalBilliards.Sec09_Counting.EarlierLawsDisintegration
import RationalBilliards.Sec09_Counting.TransportContinuation
import RationalBilliards.Sec09_Counting.MessageOfPatch

/-!
# The source patch in the message

"the chart and frame patches, including the choice among overlaps, and a coarse first-row cell"
(Definition 9.1(c)(1), tex 3600–3602): two hits with the same message have earlier points in one
patch, so that the continuation applies to them (`hmsg_of_pidx`; also tex 2943–2950).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat11Com

open Dynamics Moduli Thm18 StageCodingV3 StratumCharts StageChartsV2 Sat10Inc GeomAtlas
  GeomPatches GeomCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- the first index of a finite family determines a common member -/
lemma common_of_firstCode {Y : Type} [MeasurableSpace Y] {n : ℕ} (H : Fin n → Set Y) {y y' : Y}
    (hy : ∃ i, y ∈ H i) (h : Sat7DiscMsg.firstCode H (fun _ _ => ((0 : ℤ), 0)) y =
      Sat7DiscMsg.firstCode H (fun _ _ => (0, 0)) y') (hy' : ∃ i, y' ∈ H i) :
    ∃ i, y ∈ H i ∧ y' ∈ H i := by
  classical
  have key : ∀ y : Y, (∃ i, y ∈ H i) → ∃ i, y ∈ H i ∧ ∀ i' < i, y ∉ H i' := fun y hy => by
    obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n)) {i | y ∈ H i} hy
    exact ⟨i, hi, fun i' hlt h => hmin i' h hlt⟩
  obtain ⟨i, hi, hi1⟩ := key y hy
  obtain ⟨i', hi', hi1'⟩ := key y' hy'
  have e1 := Sat7DiscMsg.firstDec_firstCode H (fun _ _ => ((0 : ℤ), 0)) hi hi1
  have e2 := Sat7DiscMsg.firstDec_firstCode H (fun _ _ => ((0 : ℤ), 0)) hi' hi1'
  rw [h, e2] at e1
  have e3 : i' = i := Fin.ext (congrArg Prod.fst (Option.some.inj e1))
  exact ⟨i, hi, e3 ▸ hi'⟩

/-- a finite open cover of a compact set can be shrunk to compact sets whose interiors cover -/
lemma exists_shrink {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] {n : ℕ}
    {K : Set Y} (hK : IsCompact K) {W : Fin n → Set Y} (hW : ∀ i, IsOpen (W i))
    (hKW : K ⊆ ⋃ i, W i) :
    ∃ T : Fin n → Set Y, (∀ i, IsCompact (T i)) ∧ (∀ i, T i ⊆ W i) ∧ K ⊆ ⋃ i, interior (T i) := by
  obtain ⟨K', h1, h2, h3⟩ := hK.finite_compact_cover Finset.univ W (fun i _ => hW i)
    (by simpa using hKW)
  choose T hT hT1 hT2 using fun i => exists_compact_between (h1 i) (hW i) (h2 i)
  refine ⟨T, hT, hT2, ?_⟩
  rw [h3]
  exact iUnion₂_subset fun i _ => (hT1 i).trans (subset_iUnion (fun i => interior (T i)) i)

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- the point of the plaque of a label with cube coordinate `z` -/
noncomputable def plqPt (D : AtlasData I.G lab Wst p) (z : Fin p → ℝ) (a : Code I.G) : I.G.Mt :=
  I.G.Φ (D.cmpOf a) (a.2.1 + D.Lsec a z)

lemma measurable_plqPt (D : AtlasData I.G lab Wst p) (z : Fin p → ℝ) : Measurable (plqPt D z) :=
  D.measurable_ev.comp (measurable_id.prodMk measurable_const)

lemma plqPt_codeOf (D : AtlasData I.G lab Wst p) {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC)
    (z : Fin p → ℝ) :
    plqPt D z (D.codeOf q) = I.G.Φ (I.G.comp q) (D.wq q + sh (D.frq q) D.L (z - D.zq q)) := by
  have h1 : D.w0q q + sh (D.frq q) D.L (D.zq q) = D.wq q := D.w0q_add
  have h2 : D.Lsec (D.codeOf q) z = sh (D.frq q) D.L z := by
    rw [D.Lsec_apply, D.frm_codeOf hq]; rfl
  show I.G.Φ (D.cmpOf (D.codeOf q)) (D.w0q q + D.Lsec (D.codeOf q) z) = _
  rw [D.cmpOf_codeOf, h2, ← h1, sh_sub]
  congr 1
  abel

/-- **the premise `hmsg` of the continuation**, at two hits with labels of equal index -/
theorem hmsg_of_pidx (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) {L₀ : Set (unitAreaLocus A)} {ρ r : ℝ}
    {n : ℕ} {W : Fin n → Set I.G.Mt} (hWs : ∀ i, ∀ q ∈ W i, ∀ q' ∈ W i, SameSheet I.G ρ r q q')
    {δ : ℝ} {pidx : Code I.G → ℕ} (hp : ∀ q ∈ I.G.sec '' L₀, ∀ q' ∈ I.G.sec '' L₀,
      I.G.comp q ∈ I.G.completeC → I.G.comp q' ∈ I.G.completeC →
        pidx (D.codeOf q) = pidx (D.codeOf q') →
          ChartRestStage.cellZ δ (D.zq q) = ChartRestStage.cellZ δ (D.zq q') →
            ∃ i, q ∈ W i ∧ q' ∈ W i) {j : ℕ}
    {ω ω' : unitAreaLocus A}
    (h : PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j)
    (h' : PlaqueAtlasT.earlyPt (atl D Wf) j ω' ∈ PlaqueAtlasT.hitReg (atl D Wf) j)
    (hω : SL2.aSL (-(j : ℝ)) • ω ∈ L₀) (hω' : SL2.aSL (-(j : ℝ)) • ω' ∈ L₀)
    (he : pidx (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 =
      pidx (PlaqueAtlasT.earlyPt (atl D Wf) j ω').1.2)
    (hz : ChartRestStage.cellZ δ (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 =
      ChartRestStage.cellZ δ (PlaqueAtlasT.earlyPt (atl D Wf) j ω').2) :
    SameSheet I.G ρ r (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) (I.G.sec (SL2.aSL (-(j : ℝ)) • ω')) := by
  have key : ∀ {ω : unitAreaLocus A},
      PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
      I.G.comp (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) ∈ I.G.completeC ∧
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 =
          D.codeOf (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) ∧
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 =
          D.zq (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) := fun {ω} h => by
    have hg : ω ∈ goodAt I.G j := ((atl D Wf).earlyPt_mem_iff j ω).1 h.2
    refine ⟨hg.2, ?_⟩
    have h1 : (atl D Wf).earlyPt j ω = D.rd (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) := by
      simp [PlaqueAtlas.earlyPt, hg]; rfl
    rw [D.rd_of_complete hg.2] at h1
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  obtain ⟨i, hi, hi'⟩ := hp _ ⟨_, hω, rfl⟩ _ ⟨_, hω', rfl⟩ (key h).1 (key h').1
    (by rw [← (key h).2.1, ← (key h').2.1]; exact he)
    (by rw [← (key h).2.2, ← (key h').2.2]; exact hz)
  exact hWs i _ hi _ hi'

end Sat11Com
end RationalBilliards
