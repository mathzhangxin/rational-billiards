/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.WholeCubes
import RationalBilliards.Sec08_Matching.DiscreteFirstRow

/-!
# The patches of the discrete stage from the plaque atlas

"the plaque datum is intrinsic" (tex 2894); the cube coordinate, "the entire closed cube has a
fixed margin inside the chart" and the inner patches (tex 2937–2955, 3677–3691). `hitD` is the hit
region of a patch at a visit; the sections contract at it (`secContrD`), and the first row is an
affine function of the cube coordinate (`patchRow`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat11Com

open Sat10Inc
open GeomCharts GeomAtlas GeomPatches Dynamics Moduli Thm18 StratumCharts StageChartsV2
open StratumDisc StratumDisc2 PatchCharts StageCodingV3 StageTestsV4

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))

/-- **the hit region of the patch `Ap` at the visit `j`** (tex 2943–2945, 3687–3689) -/
def hitD (Ap : Set (Code I.G)) (Gd : ℕ → Set (unitAreaLocus A)) (j : ℕ) :
    Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)) :=
  {y | y.1.1 = j ∧ y.1.2 ∈ Ap ∧ y.2 ∈ Ib p ∧
    (atl D Wf).plaqueEv (PlaqueAtlasT.untime (atl D Wf) y) ∈ fdom I.G ∧
    (atl D Wf).rd ((atl D Wf).plaqueEv (PlaqueAtlasT.untime (atl D Wf) y)) =
      PlaqueAtlasT.untime (atl D Wf) y ∧
    PlaqueAtlasT.toZero (atl D Wf) j y ∈ Gd j}

variable {Ap : Set (Code I.G)} {Gd : ℕ → Set (unitAreaLocus A)}

lemma measurableSet_hitD (hAp : MeasurableSet Ap) (hGd : ∀ j, MeasurableSet (Gd j)) (j : ℕ) :
    MeasurableSet (hitD D Wf Ap Gd j) := by
  have hu := PlaqueAtlasT.measurable_untime (atl D Wf)
  have he := (atl D Wf).measurable_plaqueEv.comp hu
  have hE : MeasurableSet {y : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) |
      (atl D Wf).rd ((atl D Wf).plaqueEv (PlaqueAtlasT.untime (atl D Wf) y)) =
        PlaqueAtlasT.untime (atl D Wf) y} := by
    have h2 : MeasurableEq (Code I.G × (Fin p → ℝ)) := inferInstance
    exact @measurableSet_eq_fun _ (Code I.G × (Fin p → ℝ)) _ _ _ _ _ ((atl D Wf).hrd.comp he) hu
  exact ((measurable_fst.comp measurable_fst) (measurableSet_singleton j)).inter
    (((measurable_snd.comp measurable_fst) hAp).inter ((measurable_snd measurableSet_Ib).inter
      ((he measurableSet_fdom).inter (hE.inter
        (PlaqueAtlasT.measurable_toZero (atl D Wf) j (hGd j))))))

/-- **the hits of a patch** (tex 2944): the marked earlier point is complete, its label is in the
patch, and the source is in the conull set -/
theorem earlyPt_mem_hitD (hfull : Ap ⊆ (cubeReadD D).full) (j : ℕ) (ω : unitAreaLocus A) :
    PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ hitD D Wf Ap Gd j ↔
      SL2.aSL (-(j : ℝ)) • ω ∈ (cubeReadD D).hitS Ap ∧ ω ∈ Gd j := by
  have key : ω ∈ goodAt I.G j → PlaqueAtlasT.untime (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω)
      = D.rd (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) := by
    intro h
    have h1 : (atl D Wf).earlyPt j ω = (atl D Wf).rd (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) := by
      simp [PlaqueAtlas.earlyPt, h]
    exact h1
  constructor
  · rintro ⟨-, h2, h3, h4, h5, h6⟩
    have hc : (atl D Wf).earlyPt j ω ∈ (atl D Wf).hitReg := (hfull h2).1
    have hg := ((atl D Wf).earlyPt_mem_iff j ω).1 hc
    refine ⟨⟨(I.G.smul_mem_support_iff _ _).2 hg.1, hg.2, ?_⟩, ?_⟩
    · have h7 := congrArg Prod.fst (key hg)
      show (D.rd _).1 ∈ Ap
      rw [← h7]; exact h2
    · rwa [PlaqueAtlasT.toZero_earlyPt _ j ω ⟨rfl, hc⟩] at h6
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    have hg : ω ∈ goodAt I.G j := ⟨(I.G.smul_mem_support_iff _ _).1 h1, h2⟩
    have h5 := key hg
    have h6 : (atl D Wf).plaqueEv (PlaqueAtlasT.untime (atl D Wf)
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω)) = I.G.sec (SL2.aSL (-(j : ℝ)) • ω) :=
      (atl D Wf).plaqueEv_earlyPt hg
    have hh : PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j :=
      ⟨rfl, ((atl D Wf).earlyPt_mem_iff j ω).2 hg⟩
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · have h7 := congrArg Prod.fst h5
      show (PlaqueAtlasT.untime (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω)).1 ∈ Ap
      rw [h7]; exact h3
    · have h7 := congrArg Prod.snd h5
      show (PlaqueAtlasT.untime (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω)).2 ∈ Ib p
      rw [h7]; exact (cubeReadD D).hIb _ h2
    · rw [h6]
      show I.G.sec (I.G.pr (I.G.sec _)) = _
      rw [I.G.pr_sec _ h1]
    · rw [h6, h5]; rfl
    · rwa [PlaqueAtlasT.toZero_earlyPt _ j ω hh]

/-- the hits in the notation of the patch layer -/
theorem patchHs_hitD (hfull : Ap ⊆ (cubeReadD D).full) (j : ℕ) :
    patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitD D Wf Ap Gd) j =
      {ω | SL2.aSL (-(j : ℝ)) • ω ∈ (cubeReadD D).hitS Ap} ∩ Gd j :=
  Set.ext fun ω => earlyPt_mem_hitD D Wf hfull j ω

/-- **the inverse at the hits** (field `hθ`; tex 2905–2906) -/
theorem toZero_earlyPt_hitD (hfull : Ap ⊆ (cubeReadD D).full) (j : ℕ) {ω : unitAreaLocus A}
    (h : PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ hitD D Wf Ap Gd j) :
    PlaqueAtlasT.toZero (atl D Wf) j (PlaqueAtlasT.earlyPt (atl D Wf) j ω) = ω :=
  PlaqueAtlasT.toZero_earlyPt _ j ω ⟨rfl, (hfull h.2.1).1⟩

/-- **the inverse on the hit region** (field `hιθ`; tex 2905–2906) -/
theorem earlyPt_toZero (hfull : Ap ⊆ (cubeReadD D).full) (j : ℕ)
    {y : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)} (h : y ∈ hitD D Wf Ap Gd j) :
    PlaqueAtlasT.earlyPt (atl D Wf) j (PlaqueAtlasT.toZero (atl D Wf) j y) = y := by
  obtain ⟨h1, h2, -, h4, h5, -⟩ := h
  set q := (atl D Wf).plaqueEv (PlaqueAtlasT.untime (atl D Wf) y) with hq
  have hc : I.G.comp q ∈ I.G.completeC := by
    rw [hq, (atl D Wf).comp_plaqueEv (y := PlaqueAtlasT.untime (atl D Wf) y) (hfull h2).1]
    exact (hfull h2).1
  have h6 : SL2.aSL (-(j : ℝ)) • PlaqueAtlasT.toZero (atl D Wf) j y = I.G.pr q := by
    show SL2.aSL (-(j : ℝ)) • SL2.aSL (j : ℝ) • I.G.pr q = _
    rw [smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
  have h7 : I.G.sec (I.G.pr q) = q := h4
  have hg : PlaqueAtlasT.toZero (atl D Wf) j y ∈ goodAt I.G j :=
    ⟨(I.G.smul_mem_support_iff (SL2.aSL (-(j : ℝ))) _).1 (by rw [h6]; exact I.G.pr_mem q),
      by rw [h6, h7]; exact hc⟩
  have h8 : (atl D Wf).earlyPt j (PlaqueAtlasT.toZero (atl D Wf) j y) =
      PlaqueAtlasT.untime (atl D Wf) y := by
    have h9 : (atl D Wf).earlyPt j (PlaqueAtlasT.toZero (atl D Wf) j y) = (atl D Wf).rd
        (I.G.sec (SL2.aSL (-(j : ℝ)) • PlaqueAtlasT.toZero (atl D Wf) j y)) := by
      simp [PlaqueAtlas.earlyPt, hg]
    rw [h9, h6, h7, h5]
  refine Prod.ext (Prod.ext h1.symm ?_) ?_
  · exact congrArg (fun x : (atl D Wf).𝒜 × (Fin p → ℝ) => x.1) h8
  · exact congrArg (fun x : (atl D Wf).𝒜 × (Fin p → ℝ) => x.2) h8

section Law

variable {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- **Lemma 7.4 at every visit for the hits of a patch** (tex 2937–2945, 3227): given the plaque
label the cube coordinate is uniform on the unit cube -/
theorem flat_hitD (I7 : Sec7Inputs I.G) (hAp : MeasurableSet Ap)
    (hfull : Ap ⊆ (cubeReadD D).full) (hGd1 : ∀ j, ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gd j)
    (hL : LabelData ν lab) (hSm : MeasurableSet S)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ))) (j : ℕ) :
    FlatLaw ((stageMeas ν lab S).restrict
        (patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitD D Wf Ap Gd) j))
      (fun ω => (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)
      (fun ω => (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2) := by
  set R := cubeReadD D with hR
  have h0 := R.flat_sec hAp hfull hL hSm
    (hfacts.mono fun ζ h hζ j => (h hζ j).rectS I7 D) j
  have hH : MeasurableSet {ω : unitAreaLocus A | SL2.aSL (-(j : ℝ)) • ω ∈ R.hitS Ap} :=
    measurable_aSL j (R.measurableSet_hitS hAp)
  have hset : (stageMeas ν lab S).restrict
      (patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitD D Wf Ap Gd) j) =
      (stageMeas ν lab S).restrict (patchHs (R.rdS Ap) (R.hcS Ap) j) := by
    refine Measure.restrict_congr_set ?_
    rw [patchHs_hitD D Wf hfull, R.patchHs_rdS hfull]
    filter_upwards [hGd1 j] with ω h
    exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, h⟩⟩
  rw [hset]
  have hae : ∀ᵐ ω ∂((stageMeas ν lab S).restrict (patchHs (R.rdS Ap) (R.hcS Ap) j)),
      PlaqueAtlasT.earlyPt (atl D Wf) j ω = ((j, (R.rdS Ap j ω).1), (R.rdS Ap j ω).2) := by
    rw [R.patchHs_rdS hfull]
    refine ae_restrict_of_forall_mem hH fun ω hω => ?_
    have hg : ω ∈ goodAt I.G j := ⟨(I.G.smul_mem_support_iff _ _).1 hω.1, hω.2.1⟩
    have h1 : (atl D Wf).earlyPt j ω = R.rdS Ap j ω := by
      rw [R.rdS_of_hit hω]
      simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]
      rfl
    show ((j, ((atl D Wf).earlyPt j ω).1), ((atl D Wf).earlyPt j ω).2) = _
    rw [h1]; rfl
  have hm1 : Measurable fun ω => (R.rdS Ap j ω).1 := measurable_fst.comp (R.measurable_rdS hAp j)
  have hm2 : Measurable fun ω => (R.rdS Ap j ω).2 := measurable_snd.comp (R.measurable_rdS hAp j)
  have ht : Measurable fun a : Code I.G => ((j, a) : ℕ × Code I.G) := measurable_prodMk_left
  have h1 := congrArg (Measure.map (Prod.map (fun a : Code I.G => ((j, a) : ℕ × Code I.G)) id)) h0
  rw [Measure.map_map (ht.prodMap measurable_id) (hm1.prodMk hm2),
    ← Measure.map_prod_map _ _ ht measurable_id, Measure.map_id, Measure.map_map ht hm1] at h1
  unfold FlatLaw
  rw [Measure.map_congr (hae.mono fun ω h => by
      show ((PlaqueAtlasT.earlyPt (atl D Wf) j ω).1, (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2) =
        ((j, (R.rdS Ap j ω).1), (R.rdS Ap j ω).2)
      rw [h]; rfl),
    Measure.map_congr (hae.mono fun ω h => by
      show (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = (j, (R.rdS Ap j ω).1)
      rw [h])]
  exact h1

/-- **the field `huni` of `Sat10Res.SecContr`** ("Given the label at a hit, `z` is uniform on `I`",
tex 2945), for the cube coordinate itself -/
theorem huni_hitD (I7 : Sec7Inputs I.G) (hAp : MeasurableSet Ap)
    (hfull : Ap ⊆ (cubeReadD D).full) (hGd1 : ∀ j, ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gd j)
    (hL : LabelData ν lab) (hSm : MeasurableSet S)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ))) (j : ℕ) :
    ∀ᵐ a ∂(hitLaw (stageMeas ν lab S) (PlaqueAtlasT.earlyPt (atl D Wf) j) (hitD D Wf Ap Gd j)).fst,
      ((hitLaw (stageMeas ν lab S) (PlaqueAtlasT.earlyPt (atl D Wf) j)
        (hitD D Wf Ap Gd j)).condKernel a).map id = volume.restrict (Icc (0 : Fin p → ℝ) 1) := by
  have hm := PlaqueAtlasT.measurable_earlyPt (atl D Wf) j
  have h := condKernel_eq_of_flatLaw _ (measurable_fst.comp hm) (measurable_snd.comp hm)
    (flat_hitD D Wf I7 hAp hfull hGd1 hL hSm hfacts j)
  filter_upwards [h] with a ha
  rw [Measure.map_id]
  exact ha

end Law

/-! ## The coordinates of the cube -/

/-- the cube coordinate with the dimension written `d` (the builder writes `d = dP + 1` for the
dimension `p = 1 + s + ℓ` of the plaques) -/
def castZ {d : ℕ} (hdp : d = p) (z : Fin p → ℝ) : Fin d → ℝ := fun k => z (Fin.cast hdp k)

lemma measurable_castZ {d : ℕ} (hdp : d = p) : Measurable (castZ (p := p) hdp) := by
  subst hdp; exact measurable_id

lemma map_castZ {d : ℕ} (hdp : d = p) :
    (volume.restrict (Icc (0 : Fin p → ℝ) 1)).map (castZ hdp) =
      volume.restrict (Icc (0 : Fin d → ℝ) 1) := by
  subst hdp; exact Measure.map_id

lemma mem_gridCell_cubeCells {d : ℕ} (N : ℕ) {t : Fin d → ℝ} (ht : ∀ i, t i ∈ Ico (0 : ℝ) 1) :
    t ∈ gridCell (N + 1) (cubeCells N t) := by
  intro i _
  have hN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have h0 : 0 ≤ ((N : ℝ) + 1) * t i := mul_nonneg (by positivity) (ht i).1
  have h1 : (((cubeCells N t i : Fin (N + 1)) : ℕ) : ℝ) = (⌊((N : ℝ) + 1) * t i⌋₊ : ℝ) := by
    rw [show cubeCells N t i = StageChartsV2.cubeCell N (t i) from rfl, cubeCell_val (ht i)]
  constructor
  · rw [h1, div_le_iff₀ hN]
    have := Nat.floor_le h0
    push_cast
    linarith
  · rw [h1, lt_div_iff₀ hN]
    have := Nat.lt_floor_add_one (((N : ℝ) + 1) * t i)
    push_cast
    linarith

section Fields

variable {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]

omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
/-- **the sources hit by no patch** (field `hunc`, at one visit; tex 2952–2955): they are the
sources with earlier point outside `C`, if the points of `C` have their labels in the patches -/
theorem hunc_hitD {Kp : ℕ} {Ap : Fin Kp → Set (Code I.G)}
    (hfull : ∀ i, Ap i ⊆ (cubeReadD D).full)
    (hGd1 : ∀ j, ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gd j)
    (hcompl : ∀ j : ℕ, ∀ᵐ ω ∂ν, ∀ q, I.G.pr q = SL2.aSL (-(j : ℝ)) • ω → I.G.comp q ∈ I.G.completeC)
    {C : Set (unitAreaLocus A)} (hCs : C ⊆ μ.support)
    (hhit : ∀ x ∈ C, I.G.comp (I.G.sec x) ∈ I.G.completeC → ∃ i, x ∈ (cubeReadD D).hitS (Ap i))
    (j : ℕ) :
    stageMeas ν lab S
        (⋃ i, patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitD D Wf (Ap i) Gd) j)ᶜ ≤
      stageMeas ν lab S {ω | SL2.aSL (-(j : ℝ)) • ω ∉ C} := by
  refine measure_mono_ae ?_
  filter_upwards [ae_stageMeas_of_ae ν (hcompl j), hGd1 j] with ω h1 h2 h3 h4
  obtain ⟨i, hi⟩ := hhit _ h4 (h1 _ (I.G.pr_sec _ (hCs h4)))
  exact h3 (mem_iUnion.2 ⟨i, (earlyPt_mem_hitD D Wf (hfull i) j ω).2 ⟨hi, h2⟩⟩)

/-- **The patches of the discrete builder with the readings of the atlas**
(`Sat7DiscMsg.PatchLayer`;
tex 2894, 3680–3691).  Free (D): the number of patches, their sets of labels, the cells, the outer
kernels and the corrected partners -/
noncomputable def patchLayer (Kp : ℕ) (Ap : Fin Kp → Set (Code I.G))
    (hAp : ∀ i, MeasurableSet (Ap i)) (hGd : ∀ j, MeasurableSet (Gd j))
    (cp : Fin Kp → ℕ → ℕ → ℤ × (ℕ × (atl D Wf).𝒜) → ℕ) (hcp : ∀ i N j, Measurable (cp i N j))
    (κc : Fin Kp → ℕ → ℕ → Kernel (ℝ × ℤ × ℕ) (ℕ × (atl D Wf).𝒜))
    [κcm : ∀ i N j, IsMarkovKernel (κc i N j)]
    (Φp : Fin Kp → ℕ → ℕ → unitAreaLocus A × (ℕ × (atl D Wf).𝒜) →
      (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)) (hΦp : ∀ i N j, Measurable (Φp i N j)) :
    Sat7DiscMsg.PatchLayer (atl D Wf) where
  Kp := Kp
  𝒜p := ℕ × (atl D Wf).𝒜
  ιp := fun _ j => PlaqueAtlasT.earlyPt (atl D Wf) j
  hιp := fun _ j => PlaqueAtlasT.measurable_earlyPt (atl D Wf) j
  Hcp := fun i => hitD D Wf (Ap i) Gd
  hHcp := fun i j => measurableSet_hitD D Wf (hAp i) hGd j
  glp := fun _ a => a
  hglp := fun _ => measurable_id
  hgl := fun _ _ _ _ => rfl
  cp := cp
  hcp := hcp
  κc := κc
  Φp := Φp
  hΦp := hΦp

/-- **`Sat10Res.SecContr` for the readings of the atlas** (tex 2937–2945, 3018–3029): the cube
coordinate and its uniform law are supplied, and the hypotheses are the constants and the
contraction of the section between two visits (Lemma `yperp`, tex 1856–1864)-/
noncomputable def secContrD (I7 : Sec7Inputs I.G) (hAp : MeasurableSet Ap)
    (hfull : Ap ⊆ (cubeReadD D).full) (hGd1 : ∀ j, ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gd j)
    (hL : LabelData ν lab) (hSm : MeasurableSet S)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ)))
    {d : ℕ} (hdp : d = p) {Bst : ℝ} {n : ℕ}
    (Tm : ℕ → ℕ → unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ)
    {Cy cy δy : ℝ} (hCy : 0 ≤ Cy) (hcy : 0 < cy) (hδy : 0 < δy) (hBc : 2 / cy < Bst)
    (hBδ : 3 / δy < Bst) (Ey : ℕ → ℕ → Set (unitAreaLocus A))
    (hEy : ∀ j l, 1 ≤ l → stageMeas ν lab S (Ey j l) ≤ ENNReal.ofReal (Cy * Real.exp (-(cy * l))))
    (hsec : ∀ j l, 1 ≤ l → ∀ᵐ y ∂(resampleMeasure (stageMeas ν lab S)
        (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j) (hitD D Wf Ap Gd j)), y.1 ∉ Ey j l →
      y.1 ∈ patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitD D Wf Ap Gd) (j + l) →
      ∃ z' : Fin d → ℝ,
        (∀ k, |z' k - castZ hdp (PlaqueAtlasT.earlyPt (atl D Wf) (j + l) y.1).2 k| ≤
          Cy * Real.exp (-(δy * l))) ∧
        (z' ∈ Icc (0 : Fin d → ℝ) 1 →
          PlaqueAtlasT.toZero (atl D Wf) j ((PlaqueAtlasT.earlyPt (atl D Wf) j y.1).1, y.2) ∈
            patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitD D Wf Ap Gd) (j + l) ∧
          (PlaqueAtlasT.earlyPt (atl D Wf) (j + l) (PlaqueAtlasT.toZero (atl D Wf) j
            ((PlaqueAtlasT.earlyPt (atl D Wf) j y.1).1, y.2))).1 =
              (PlaqueAtlasT.earlyPt (atl D Wf) (j + l) y.1).1 ∧
          castZ hdp (PlaqueAtlasT.earlyPt (atl D Wf) (j + l) (PlaqueAtlasT.toZero (atl D Wf) j
            ((PlaqueAtlasT.earlyPt (atl D Wf) j y.1).1, y.2))).2 = z' ∧
          Tm (j + l) j (PlaqueAtlasT.toZero (atl D Wf) j
            ((PlaqueAtlasT.earlyPt (atl D Wf) j y.1).1, y.2)) = Tm (j + l) j y.1)) :
    Sat10Res.SecContr (stageMeas ν lab S) Bst (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j)
      (fun j => PlaqueAtlasT.measurable_earlyPt (atl D Wf) j) (hitD D Wf Ap Gd)
      (fun j => PlaqueAtlasT.toZero (atl D Wf) j) Tm d where
  zc := castZ hdp
  hzc := measurable_castZ hdp
  huni := fun j => by
    filter_upwards [huni_hitD D Wf I7 hAp hfull hGd1 hL hSm hfacts j] with a ha
    rw [Measure.map_id] at ha
    rw [ha, map_castZ hdp]
  Cy := Cy
  cy := cy
  δy := δy
  hCy := hCy
  hcy := hcy
  hδy := hδy
  hBc := hBc
  hBδ := hBδ
  Ey := Ey
  hEy := hEy
  hsec := hsec

/-- **`Sat8Depth.PatchRowIn` for the readings of the atlas**: the inverse of the reading is the
transport to time zero of the atlas (tex 2905–2906), proved to be one on the hits and on the hit
region.  Left: the hits lie at complete visits with a genuine flag (`hGdH`, by the choice of the
conull sets `Gd j`), the comparison of the flat and the Hodge norms (tex 1950–1951) and `Sc` -/
noncomputable def patchRow (hfull : Ap ⊆ (cubeReadD D).full) {n d : ℕ} {Bst : ℝ}
    {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × (atl D Wf).𝒜) n}
    {hod : ℕ → unitAreaLocus A → ℝ} (hGdH : ∀ j, Gd j ⊆ Ln.H j) (Cn : ℝ)
    (hCn : ∀ j, ∀ x ∈ patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitD D Wf Ap Gd) j,
      |Ln.flatLog j x - hod j x| ≤ Cn)
    (Sc : Sat10Res.SecContr (stageMeas ν lab S) Bst (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j)
      (fun j => PlaqueAtlasT.measurable_earlyPt (atl D Wf) j) (hitD D Wf Ap Gd)
      (fun j => PlaqueAtlasT.toZero (atl D Wf) j) Ln.Tm d) :
    Sat8Depth.PatchRowIn (stageMeas ν lab S) Bst (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j)
      (fun j => PlaqueAtlasT.measurable_earlyPt (atl D Wf) j) (hitD D Wf Ap Gd) Ln hod d where
  hHL := fun j ω h => hGdH j ((earlyPt_mem_hitD D Wf hfull j ω).1 h).2
  Cn := Cn
  hCn := hCn
  θ := fun j => PlaqueAtlasT.toZero (atl D Wf) j
  hθm := fun j => PlaqueAtlasT.measurable_toZero (atl D Wf) j
  hθ := fun j _ h => toZero_earlyPt_hitD D Wf hfull j h
  hιθ := fun j _ h => earlyPt_toZero D Wf hfull j h
  Sc := Sc

end Fields

end Sat11Com
end RationalBilliards
