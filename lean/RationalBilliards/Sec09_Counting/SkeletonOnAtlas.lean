/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.DiscreteGrid
import RationalBilliards.Sec09_Counting.DiscreteGridPatchIndex
import RationalBilliards.Sec08_Matching.MatchingCells

/-!
# The skeleton of the discrete stage on the plaque atlas

`gridFacts_skel24`: at the retained hits of the discrete stage the depths, rows, return matrices
and message codes have the properties of tex 2866, 2943–2957, 3600–3605, 3719–3723, 3763–3771, 3906
and 3929; `exists_rowBd`: the rows of the retained earlier points are bounded (tex 4062–4063);
`CodeRef`: the code of the message refines the index of the patch.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat12Disc

open Dynamics Moduli Thm18 Sat9Box StageCodingV3 StratumCharts StageChartsV2 ExperimentCore
  DiscreteAssembly StratumDisc StageIncV3 GridAtStage Sat10Inc GeomAtlas Sat11Com
open StratumDisc2 StratumExp Thm18.StratumInputs Meas77 StageLossV4 StageForecastV3
  StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits DiscreteBuilder
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage
open DiscreteBuilder24 PatchCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Generic

/-- the values of the code of the first patch -/
lemma firstCode_cases {Y : Type} {n : ℕ} (H : Fin n → Set Y) (c : Fin n → Y → ℤ × ℕ) (y : Y) :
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

/-- the coarse cell of a point of the cube -/
lemma cellZ_mem {r : ℕ} {δ : ℝ} (hδ : 0 < δ) {v : Fin r → ℝ} {k : Fin r} (hv : v k ∈ Ico (0 : ℝ) 1)
    :
    0 ≤ cellZ δ v k ∧ cellZ δ v k ≤ ⌈1 / δ⌉ := by
  refine ⟨Int.floor_nonneg.2 (div_nonneg hv.1 hδ.le), ?_⟩
  refine (Int.floor_le_ceil _).trans (Int.ceil_le_ceil ?_)
  gcongr
  exact hv.2.le

end Generic

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- (C) **the message code refines the patch index `pidx` of the continuation and the mesh `δ` of
the
coarse first-row cell** (tex 3600–3602 with 3718, 3763–3771): messages with one patch index and one
coarse cell have one value of `pidx` and one cell of side `δ` -/
def CodeRef {D : AtlasData I.G lab Wst p} (C : CodeIn (atl D Wf)) (δ : ℝ) (pidx : Code I.G → ℕ) :
    Prop :=
  (∀ a a', C.pidx a = C.pidx a' → pidx a.2 = pidx a'.2) ∧
    ∀ z z' : Fin p → ℝ, cellZ C.δ z = cellZ C.δ z' → cellZ δ z = cellZ δ z'

/-- **the metric facts of the chart grid of the stage**, for every message code that refines
`(δ, pidx)` -/
theorem exists_gridMetric (hlb : SysLB 𝔐 μ) (I7 : Sec7Inputs I.G) (hι : SecIotaBdd I.G)
    (D : AtlasData I.G lab Wst p) {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    (hKr : RetReg (atl D Wf) Kr) :
    ∃ (c a R δ : ℝ) (pidx : Code I.G → ℕ), 0 < a ∧ 0 < δ ∧ Measurable pidx ∧
    (Set.range pidx).Finite ∧
    ∀ {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {hL : LabelData ν lab} {hS : MeasurableSet S}
    {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {Cd : CodeIn (atl D Wf)}
    {CI : ChartRestIn (atl D Wf) (stageMeas ν lab S) W Bst Cd}
    {sel : ℕ → ℕ → (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) → ℕ}
    {hsel : ∀ N j, Measurable (sel N j)}
    {hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
        PlaqueAtlasT.hitReg (atl D Wf) j →
      Cd.lblR (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = lab ω}
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {E : Set (unitAreaLocus A)}
    {hE : MeasurableSet E} {gq : ℕ}
    {Cg : ℕ × (atl D Wf).𝒜 → Matrix (Fin I.G.V.dV) (Fin gq) ℝ}
    {hCg : Measurable Cg} {Tp : TestPar}
    {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {hKc : MeasurableSet Kc} {Gs : Set (unitAreaLocus A)} {hGs : MeasurableSet Gs}
    {Bad : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {hBad : MeasurableSet Bad}
    {M : PatchMsg (Pt := ℕ × (atl D Wf).𝒜) W Bst
      (fun j => (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Hs j ∩
        lblG0 ν (atl D Wf) Cd lab)
      (msgS (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2) (cellX Cd sel)) lab p
      ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))},
    c ≤ K.C → K.a₀ * K.ρb ≤ a → R ≤ K.C₀ * K.ρb → Kc ⊆ Kr → CodeRef Cd δ pidx → Gs ⊆ I.G.good →
      GridNorm (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI sel hsel
        hlblS hd hE Cg hCg Tp hKc hGs hBad M) K.C ∧
      GridCont (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI sel hsel
        hlblS hd hE Cg hCg Tp hKc hGs hBad M) (K.a₀ * K.ρb) (K.C₀ * K.ρb) := by
  obtain ⟨C₀, C, ρ, r, a, δ, pidx, hT, hr, ha, hδ, hpm, hpf, hcb, hb, hs⟩ :=
    exists_gridConst_fin hlb I7 hι D hKr
  refine ⟨max 1 (Real.sqrt (I.G.V.dV * C)), a, Real.sqrt I.G.V.dV * r, δ, pidx, ha, hδ, hpm, hpf,
      ?_⟩
  intro hνM hνC hL hS W Bst Cd CI sel hsel hlblS K hd E hE gq Cg hCg Tp Kc hKc Gs hGs Bad hBad M hc
      ha' hR' hKcr href hgood
  refine ⟨gridNorm_skel24 subset_rfl hT ((le_max_left _ _).trans hc) ((le_max_right _ _).trans hc)
    fun j ω h h' => hb j ω h (hKcr h'), ?_⟩
  have h0 : GridCont (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI sel hsel
      hlblS hd hE Cg hCg Tp hKc hGs hBad M) a (Real.sqrt I.G.V.dV * r) :=
    gridCont_skel24 hr.le ha.le hcb
      (fun j ω h h' => hb j ω h (hKcr h')) (fun N j ω h => hgood (ret_skel24 h).2.2)
      fun N j ω ω' h h' hm => by
        have h1 := ret_skel24 h
        have h2 := ret_skel24 h'
        have h3 := congrArg (fun q => (q.2.1.1, q.2.1.2.2.2)) hm
        exact hs j ω ω' h1.1 h2.1 (hKcr h1.2.1) (hKcr h2.2.1) (href.1 _ _ (congrArg Prod.fst h3))
          (href.2 _ _ (congrArg Prod.snd h3))
  have hp : 0 ≤ K.a₀ * K.ρb := mul_nonneg K.ha₀.le K.hρb.le
  exact ⟨fun N j l ω ω' h h' hm x h1 h2 => h0.1 N j l ω ω' h h' hm x (h1.trans (by gcongr))
    (h2.trans (by gcongr)), fun N j ω ω' h h' hm => (h0.2 N j ω ω' h h' hm).trans (by gcongr)⟩

omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
/-- **the rows of the retained earlier points are bounded** (tex 4062–4063), by a constant that
depends
on `Kr` only -/
theorem exists_rowBd {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas G Wf p}
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKr : RetReg P Kr) :
    ∃ Rb : ℝ, 0 ≤ Rb ∧ ∀ (j : ℕ) (ω : unitAreaLocus A),
      PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j → PlaqueAtlasT.earlyPt P j ω ∈ Kr →
        eucl (rows G j ω).1 ≤ Rb ∧ eucl (rows G j ω).2 ≤ Rb := by
  obtain ⟨C₀, -, hL, -, hb⟩ := hKr.base
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn
    (f := fun q => max (eucl (G.dev q).1) (eucl (G.dev q).2))
    ((continuous_eucl.comp (continuous_fst.comp G.dev_cont)).max
      (continuous_eucl.comp (continuous_snd.comp G.dev_cont))).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun j ω h h' => ?_⟩
  have h1 := (le_abs_self _).trans (hC _ ⟨_, hb j ω h h', rfl⟩)
  exact ⟨((le_max_left _ _).trans h1).trans (le_max_left _ _),
    ((le_max_right _ _).trans h1).trans (le_max_left _ _)⟩

/-- **all the facts of the skeleton of the discrete builder** (`GridFacts`), from the metric facts
(`exists_gridMetric`) and the step of the depth at the retained visits (`hdep`:
`Sat12Disc.exists_depth_step2`) -/
theorem gridFacts_skel24 {D : AtlasData I.G lab Wst p}
    {hνM : ν (μ.support)ᶜ = 0}
    {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {hL : LabelData ν lab} {hS : MeasurableSet S}
    {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {Cd : CodeIn (atl D Wf)}
    {CI : ChartRestIn (atl D Wf) (stageMeas ν lab S) W Bst Cd}
    {L : Sat7DiscMsg.PatchLayer (atl D Wf)}
    {hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
        PlaqueAtlasT.hitReg (atl D Wf) j →
      Cd.lblR (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = lab ω}
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {E : Set (unitAreaLocus A)}
    {hE : MeasurableSet E} {gq : ℕ}
    {Cg : ℕ × (atl D Wf).𝒜 → Matrix (Fin I.G.V.dV) (Fin gq) ℝ}
    {hCg : Measurable Cg} {Tp : TestPar}
    {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {hKc : MeasurableSet Kc} {Gs : Set (unitAreaLocus A)} {hGs : MeasurableSet Gs}
    {Bad : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {hBad : MeasurableSet Bad}
    {M : PatchMsg (Pt := ℕ × (atl D Wf).𝒜) W Bst
      (fun j => (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Hs j ∩
        lblG0 ν (atl D Wf) Cd lab)
      (msgS (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2) (cellX Cd (L.sel W Bst))) lab p
      ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {cW : ℝ} (hcW : 0 ≤ cW)
    (hGN : GridNorm (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI (L.sel W Bst)
        (L.measurable_sel Bst CI.hW) hlblS hd hE Cg hCg Tp hKc hGs hBad M) K.C)
    (hGC : GridCont (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI (L.sel W Bst)
        (L.measurable_sel Bst CI.hW) hlblS hd hE Cg hCg Tp hKc hGs hBad M)
        (K.a₀ * K.ρb) (K.C₀ * K.ρb))
    (hdep : ∀ (j l : ℕ) (ω : unitAreaLocus A), ω ∈ Gs →
      PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
      PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kc →
      PlaqueAtlasT.earlyPt (atl D Wf) (j + l) ω ∈ PlaqueAtlasT.hitReg (atl D Wf) (j + l) →
      PlaqueAtlasT.earlyPt (atl D Wf) (j + l) ω ∈ Kc → |W (j + l) ω - W j ω| ≤ cW * (1 + l) ∧
        (1 ≤ j → |W (j + l) ω - W j ω| ≤ 2 * l + cW)) :
    GridFacts (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI (L.sel W Bst)
        (L.measurable_sel Bst CI.hW) hlblS hd hE Cg hCg Tp hKc hGs hBad M) Cd L.Kp
        (fun c => c) cW where
  hcW := hcW
  norm := hGN
  cont := hGC
  pix := fun N j ω _ => ⟨(PlaqueAtlasT.earlyPt (atl D Wf) j ω).1, rfl⟩
  step := fun N j l ω hω => by
    obtain ⟨h1, h2, h3⟩ := ret_skel24 hω.1
    obtain ⟨h4, h5, -⟩ := ret_skel24 hω.2
    have h6 := abs_le.1 (hdep j l ω h3 h1 h2 h4 h5).1
    have h7 := StratumSkel.mjOf_spec W Bst
      (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Hs N j ω
    have h8 := StratumSkel.mjOf_spec W Bst
      (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Hs N (j + l) ω
    show |((StratumSkel.mjOf W Bst (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Hs N (j + l) ω : ℤ)
        :
      ℝ) - (StratumSkel.mjOf W Bst (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Hs N j ω : ℤ)| ≤ _
    rw [abs_le]
    constructor <;> linarith [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]
  step2 := fun N j l ω hj hω => by
    obtain ⟨h1, h2, h3⟩ := ret_skel24 hω.1
    obtain ⟨h4, h5, -⟩ := ret_skel24 hω.2
    have h6 := abs_le.1 ((hdep j l ω h3 h1 h2 h4 h5).2 hj)
    have h7 := StratumSkel.mjOf_spec W Bst
      (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Hs N j ω
    have h8 := StratumSkel.mjOf_spec W Bst
      (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Hs N (j + l) ω
    show ((StratumSkel.mjOf W Bst (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Hs N (j + l) ω : ℤ) :
      ℝ) - (StratumSkel.mjOf W Bst (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Hs N j ω : ℤ) ≤ _
    linarith [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]
  row := fun N j (ω : unitAreaLocus A) hω k => by
    have h1 := (ret_skel24 hω).1
    have hg : ω ∈ goodAt I.G j := ((atl D Wf).earlyPt_mem_iff j ω).1 h1.2
    have h2 : (atl D Wf).earlyPt j ω = D.rd (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) := by
      simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]; rfl
    rw [D.rd_of_complete hg.2] at h2
    have h3 : (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 =
        D.zq (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) := congrArg Prod.snd h2
    show 0 ≤ cellZ Cd.δ (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 k ∧
      cellZ Cd.δ (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 k ≤ _
    rw [h3]
    exact cellZ_mem Cd.hδ (D.zq_mem _ k)
  sel := fun N j ω hω => by
    have h1 := (ret_skel24 hω).1
    show L.sel W Bst N j (PlaqueAtlasT.earlyPt (atl D Wf) j ω) = 0 ∨ ∃ i < L.Kp, ∃ (m' : ℤ) (c : ℕ),
      L.sel W Bst N j (PlaqueAtlasT.earlyPt (atl D Wf) j ω) = Encodable.encode (i, m', c) + 1 ∧
        |m' - StratumSkel.mjOf W Bst (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Hs N j ω| ≤ 1
    rw [L.sel_earlyPt Bst N j ω h1]
    rcases firstCode_cases (fun i => patchHs (L.ιp i) (L.Hcp i) j) (L.mc W Bst N j) ω with h | ⟨i,
        h⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, i.2, _, _, h, Sat6Cell.abs_mjOf_sub_le W Bst _ _ N j ω⟩

end Sat12Disc
end RationalBilliards
