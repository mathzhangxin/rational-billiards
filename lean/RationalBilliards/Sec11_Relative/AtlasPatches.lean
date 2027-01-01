/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.DiscreteAtlasPatches
import RationalBilliards.MarkedCover.SectionRegularity

/-!
# The patches of the relative stage from the plaque atlas

The patch layer at the global hits (`relMsg`), the plaque labels whose cube meets a compact set
(`meetL`, tex 2952–2955), and the choice of the side of the cubes so that these cubes lie in one
compact set of marked points (`exists_side_cpt`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat11Com

open Sat10Inc
open GeomCharts GeomAtlas GeomPatches Dynamics Moduli Thm18 StratumCharts StageChartsV2
open StratumDisc StratumDisc2 PatchCharts StageCodingV3 StageTestsV4
open ChartRestStage DiscreteBuilder21 DiscreteBuilder24

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **the patch layer at the global hits** (field `M` of the relative and mixed stage records;
tex 3687–3691): the message determines the patch and its matching data.  `hGl` (C): the hits of the
patches are taken in the conull set where the carried label is the label of the source -/
noncomputable def relMsg {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas G Wf p}
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [Fact (ν (lab ⁻¹' S) ≠ 0)] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    (R : ChartRestV2 P (stageMeas ν lab S) W Bst) (C : CodeIn P) (L : Sat7DiscMsg.PatchLayer P)
    (hGl : ∀ i j, ∀ ω ∈ patchHs (L.ιp i) (L.Hcp i) j, ω ∈ lblG0 ν P C lab) :
    PatchMsg (Pt := ℕ × P.𝒜) W Bst (stageCR P ν hνM hνC lab S R).Hs
      (msgS (stageCR P ν hνM hνC lab S R) (cellX C (L.sel W Bst))) lab p
      ((ℕ × P.𝒜) × (Fin p → ℝ)) where
  Kp := L.Kp
  𝒜p := L.𝒜p
  ιp := L.ιp
  hιp := L.hιp
  Hcp := L.Hcp
  hHcp := L.hHcp
  𝒲p := ℝ × ℤ × ℕ
  ψp := L.ψp C
  hψp := L.measurable_ψp C
  κc := L.κc
  binP := fun _ _ ζ mc => L.binP C lab ζ mc.2.2
  hbinP := fun N j ζ i ω hl hH hi hlt =>
    L.binP_sel Bst C lab N j ζ ω i hl hH (lblR_of_mem_lblG0 (hGl i j ω hi) j hH) hi hlt
  Φp := L.Φp
  hΦp := L.hΦp

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- the premise `hGl` of `relMsg` for the readings of the atlas: the hits lie in the sets `Gd j` -/
theorem patchLayer_hits (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) {Gd : ℕ → Set (unitAreaLocus A)}
    {G₀ : Set (unitAreaLocus A)} (hG : ∀ j, Gd j ⊆ G₀) {Kp : ℕ} {Ap : Fin Kp → Set (Code I.G)}
    (hfull : ∀ i, Ap i ⊆ (cubeReadD D).full) (i : Fin Kp) (j : ℕ) :
    ∀ ω ∈ patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitD D Wf (Ap i) Gd) j,
      ω ∈ G₀ :=
  fun ω h => hG j ((earlyPt_mem_hitD D Wf (hfull i) j ω).1 h).2

section Law

variable (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- **the field `hflatU`** ("Given the label at a hit, `z` is uniform on `I`", tex 2945), at every
visit, for the section cube `cubeP i j ω := castZ hdp (earlyPt j ω).2` -/
theorem flatU_castZ (I7 : Sec7Inputs I.G) {Ap : Set (Code I.G)} {Gd : ℕ → Set (unitAreaLocus A)}
    (hAp : MeasurableSet Ap) (hfull : Ap ⊆ (cubeReadD D).full)
    (hGd1 : ∀ j, ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gd j)
    (hL : LabelData ν lab) (hSm : MeasurableSet S)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ)))
    {d : ℕ} (hdp : d = p) (j : ℕ) :
    FlatLaw ((stageMeas ν lab S).restrict
        (patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitD D Wf Ap Gd) j))
      (fun ω => (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)
      (fun ω => castZ hdp (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2) := by
  subst hdp
  exact flat_hitD D Wf I7 hAp hfull hGd1 hL hSm hfacts j

/-- the section cube is measurable (field `hcubeP`) -/
lemma measurable_cubeP {d : ℕ} (hdp : d = p) (j : ℕ) :
    Measurable fun ω => castZ hdp (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2 :=
  (measurable_castZ hdp).comp (measurable_snd.comp (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j))

end Law

/-- **the labels of the cubes that meet `C`** (tex 2952–2955): the plaque labels of the marked
points of `C` -/
def meetL (D : AtlasData I.G lab Wst p) (C : Set (unitAreaLocus A)) : Set (Code I.G) :=
  {a | ∃ x ∈ C, I.G.comp (I.G.sec x) ∈ I.G.completeC ∧ D.codeOf (I.G.sec x) = a}

/-- the whole cubes with almost all points in `Kb` -/
def cubesIn (D : AtlasData I.G lab Wst p) (Kb : Set I.G.Mt) : Set (Code I.G) :=
  {a | a ∈ (cubeReadD D).full ∧ volume {z | z ∈ Ib p ∧ (cubeReadD D).ev (a, z) ∉ Kb} = 0}

lemma measurableSet_cubesIn (D : AtlasData I.G lab Wst p) {Kb : Set I.G.Mt}
    (hK : MeasurableSet Kb) : MeasurableSet (cubesIn D Kb) := by
  have hm : MeasurableSet {y : Code I.G × (Fin p → ℝ) | y.2 ∈ Ib p ∧
      (cubeReadD D).ev (y.1, y.2) ∉ Kb} :=
    (measurable_snd measurableSet_Ib).inter ((cubeReadD D).hev hK.compl)
  exact (cubeReadD D).measurableSet_full.inter
    (measurable_measure_prodMk_left hm (measurableSet_singleton 0))

/-- **the cubes of small side that meet `C` lie in one compact set of marked lifts** (tex 2943–2955:
"The entire closed cube has a fixed margin inside the chart") -/
theorem exists_side_cpt (I7 : Sec7Inputs I.G) (hι : SecIotaBdd I.G) {U C : Set (unitAreaLocus A)}
    (hU : IsOpen U) (hc : ContinuousOn I.G.sec (U ∩ μ.support)) (hC : IsCompact C)
    (hCU : C ⊆ U ∩ μ.support) (D : AtlasData I.G lab Wst p) :
    ∃ Kb : Set I.G.Mt, IsCompact Kb ∧ Kb ⊆ interior (fdom I.G) ∧ ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ (L : ℝ) (hL : 0 < L), L ≤ L₀ → ∀ a ∈ meetL (withSide D L hL) C,
        a ∈ (cubeReadD (withSide D L hL)).full ∧
          ∀ z ∈ Ib p, (cubeReadD (withSide D L hL)).ev (a, z) ∈ Kb := by
  have hK : IsCompact (I.G.sec '' C) := hC.image_of_continuousOn (hc.mono hCU)
  have hKV : I.G.sec '' C ⊆ interior (fdom I.G) := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_interior_iff_mem_nhds.2 (Sat9Sec.fdom_mem_nhds hU hc (hCU hx).1 (hCU hx).2)
  obtain ⟨Kb, hKb, hKb1, hKb2⟩ := exists_compact_between hK isOpen_interior hKV
  obtain ⟨δ, hδ, hmar⟩ := exists_margin_sub I.G I7.continuous_Φ hK isOpen_interior hKb1
  obtain ⟨c, hcι⟩ := hι _ hK
  have hd : 0 < |c| * p + 1 := by positivity
  refine ⟨Kb, hKb, hKb2, δ / (|c| * p + 1), div_pos hδ hd, fun L hL hLL => ?_⟩
  rintro a ⟨x, hx, hq, rfl⟩
  set D' := withSide D L hL with hD'
  set q := I.G.sec x with hqd
  have key : ∀ z ∈ Ib p, (cubeReadD D').ev (D'.codeOf q, z) ∈ Kb := fun z hz => by
    have h1 : D'.wq q + sh (D'.frq q) L (z - D'.zq q) =
        (D'.codeOf q).2.1 + D'.Lsec (D'.codeOf q) z := by
      have h2 : D'.w0q q + sh (D'.frq q) L (D'.zq q) = D'.wq q := D'.w0q_add
      have h3 : D'.Lsec (D'.codeOf q) z = sh (D'.frq q) L z := by
        rw [D'.Lsec_apply, D'.frm_codeOf hq]; rfl
      rw [h3, ← h2, sh_sub]
      show _ = D'.w0q q + _
      abel
    show I.G.Φ (D'.cmpOf (D'.codeOf q)) ((D'.codeOf q).2.1 + D'.Lsec (D'.codeOf q) z) ∈ _
    rw [← h1, D'.cmpOf_codeOf]
    refine interior_subset (hmar _ hq _
      (by rw [EnlIn.Φ_wq D' hq]; exact mem_image_of_mem _ hx) _ ?_)
    have h4 := hcι _ (mem_image_of_mem _ hx) hq (sh (D'.frq q) L (z - D'.zq q))
    have h5 := EnlIn.norm_sh_le
      (norm_le_one_of_orth (D'.F.orth (lab (I.G.pr q)) (I.G.comp q))) hL.le
      (abs_sub_le_one' hz fun k _ => D'.zq_mem q k)
    have h6 : L * (|c| * p + 1) ≤ δ := (le_div_iff₀ hd).1 hLL
    calc _ ≤ c * ‖sh (D'.frq q) L (z - D'.zq q)‖ := h4
      _ ≤ |c| * (L * p) := mul_le_mul (le_abs_self c) h5 (norm_nonneg _) (abs_nonneg _)
      _ ≤ δ := by nlinarith
  refine ⟨⟨by show D'.cmpOf (D'.codeOf q) ∈ _; rw [D'.cmpOf_codeOf]; exact hq, ?_⟩, key⟩
  have he : {z | z ∈ Ib p ∧ (cubeReadD D').ev (D'.codeOf q, z) ∉ fdom I.G} = ∅ :=
    eq_empty_of_forall_notMem fun z hz => hz.2 (interior_subset (hKb2 (key z hz.1)))
  rw [he, measure_empty]

end Sat11Com
end RationalBilliards
