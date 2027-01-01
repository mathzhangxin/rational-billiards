/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.DiscreteAtlasPatches

/-!
# The uniform cube coordinate: the step `huni` of the discrete stage

* `huni_of_flat`: "Given the label at a hit, `z` is uniform on `I`" (tex 2945) for every reading
  that is read off a flat reading: its hits are those with label in a Borel set of labels, its label
  is a function of the label, its cube coordinate is the cube coordinate.
* `PatchOf`: a patch of a plaque atlas is such a reading (tex 2943-2955, 3677-3684: a Borel set of
  plaque labels, chosen inside the labels whose cube is inside the chart).
* `flatOn_atl`: the hypothesis on the atlas (`FlatOn`) is a theorem for the atlas of the stage at
  every visit (Lemma 7.4 at the earlier laws, tex 2937-2945, 3227).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat14Com

open Sat10Inc Sat11Com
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

/-! ## The uniform cube coordinate -/

section Abstract

variable {Ω E 𝒜p Xs : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace 𝒜p]
  [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs] {p d : ℕ}

/-- a flat law restricted to a Borel set of labels is flat -/
theorem flatLaw_restrict_label {ρ : Measure Ω} [IsFiniteMeasure ρ] {V : Ω → E}
    {Z : Ω → Fin d → ℝ} (hV : Measurable V) (hZ : Measurable Z) (h : FlatLaw ρ V Z) {B : Set E}
    (hB : MeasurableSet B) : FlatLaw (ρ.restrict (V ⁻¹' B)) V Z := by
  unfold FlatLaw at h ⊢
  have e1 : (ρ.restrict (V ⁻¹' B)).map (fun ω => (V ω, Z ω)) =
      (ρ.map fun ω => (V ω, Z ω)).restrict (B ×ˢ univ) := by
    rw [Measure.restrict_map (hV.prodMk hZ) (hB.prod MeasurableSet.univ)]
    congr 2
    ext ω; simp
  rw [e1, h, ← Measure.restrict_map hV hB, ← Measure.prod_restrict, Measure.restrict_univ]

/-- a flat law with the label coarsened is flat -/
theorem flatLaw_comp_label {ρ : Measure Ω} [IsFiniteMeasure ρ] {V : Ω → E}
    {Z : Ω → Fin d → ℝ} (hV : Measurable V) (hZ : Measurable Z) (h : FlatLaw ρ V Z) {f : E → 𝒜p}
    (hf : Measurable f) : FlatLaw ρ (fun ω => f (V ω)) Z := by
  unfold FlatLaw at h ⊢
  have h1 := congrArg (Measure.map (Prod.map f (id : (Fin d → ℝ) → _))) h
  rw [Measure.map_map (hf.prodMap measurable_id) (hV.prodMk hZ),
    ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id, Measure.map_map hf hV] at h1
  exact h1

/-- **"Given the label at a hit, `z` is uniform on `I`"** (tex 2945) for a reading `ι` with hit
region `Hc` whose label and cube coordinate `zc` have a flat law on the hits -/
theorem huni_of_flat {ρ : Measure Ω} [IsFiniteMeasure ρ] {ι : Ω → 𝒜p × Xs} (hι : Measurable ι)
    {Hc : Set (𝒜p × Xs)} {zc : Xs → Fin d → ℝ} (hzc : Measurable zc)
    (h : FlatLaw (ρ.restrict (ι ⁻¹' Hc)) (fun ω => (ι ω).1) fun ω => zc (ι ω).2) :
    ∀ᵐ a ∂(hitLaw ρ ι Hc).fst, ((hitLaw ρ ι Hc).condKernel a).map zc =
      volume.restrict (Icc (0 : Fin d → ℝ) 1) := by
  set m := hitLaw ρ ι Hc with hm
  have hfst : m.fst = (ρ.restrict (ι ⁻¹' Hc)).map fun ω => (ι ω).1 := by
    rw [hm, hitLaw, Measure.fst, Measure.map_map measurable_fst hι]; rfl
  have h1 : m.map (Prod.map id zc) =
      m.fst ⊗ₘ Kernel.const 𝒜p (volume.restrict (Icc (0 : Fin d → ℝ) 1)) := by
    rw [Measure.compProd_const, hfst, hm, hitLaw, Measure.map_map (measurable_id.prodMap hzc) hι]
    exact h
  have h2 : m.map (Prod.map id zc) = m.fst ⊗ₘ (m.condKernel.map zc) := by
    conv_lhs => rw [← m.disintegrate m.condKernel]
    rw [Measure.compProd_map hzc]
  have hf : (m.map (Prod.map id zc)).fst = m.fst := by
    rw [Measure.fst, Measure.map_map measurable_fst (measurable_id.prodMap hzc)]; rfl
  have h3 := eq_condKernel_of_measure_eq_compProd (ρ := m.map (Prod.map id zc)) _
    (by rw [hf]; exact h1)
  have h4 := eq_condKernel_of_measure_eq_compProd (ρ := m.map (Prod.map id zc)) _
    (by rw [hf]; exact h2)
  rw [hf] at h3 h4
  filter_upwards [h3, h4] with a h3 h4
  rw [← Kernel.map_apply _ hzc, h4, ← h3, Kernel.const_apply]

end Abstract

/-! ## Patches of a plaque atlas -/

section Patch

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
  {p d : ℕ} {𝒜p Xs : Type} [MeasurableSpace 𝒜p] [MeasurableSpace Xs]

/-- **flat readings** (tex 2937-2945, 3227; Lemma 7.4 at the earlier laws): at every visit the cube
coordinate is uniform and independent of the label on the hits with label in `F`.  A theorem for the
atlas of the stage (`flatOn_atl`), with `F` the labels whose cube lies inside the chart. -/
def FlatOn (P : PlaqueAtlas G Wf p) (ρ : Measure (unitAreaLocus A)) (F : Set P.𝒜) : Prop :=
  ∀ j : ℕ, FlatLaw (ρ.restrict {ω | PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j ∧
      (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ F})
    (fun ω => (PlaqueAtlasT.earlyPt P j ω).1) (fun ω => (PlaqueAtlasT.earlyPt P j ω).2)

/-- **a patch of the atlas** (D; tex 2943-2955 "the entire closed cube has a fixed margin inside the
chart", 3677-3684): the reading `ι, Hc` hits, at almost every source, exactly at the complete
visits with plaque label in a Borel set `Ap ⊆ F`; its label is a function of the plaque label, and
its cube coordinate `zc` is the cube coordinate of the atlas. -/
structure PatchOf (P : PlaqueAtlas G Wf p) (ρ : Measure (unitAreaLocus A)) (F : Set P.𝒜)
    (ι : ℕ → unitAreaLocus A → 𝒜p × Xs) (Hc : ℕ → Set (𝒜p × Xs)) (d : ℕ) where
  /-- (D) the dimension of the plaques -/
  hdp : d = p
  /-- (D) the labels of the patch -/
  Ap : Set P.𝒜
  /-- (D) -/
  hAp : MeasurableSet Ap
  /-- (D) the cubes of the patch lie inside the chart (tex 2943-2945) -/
  hAF : Ap ⊆ F
  /-- (D) the hits: the plaque label is in the patch (tex 2944, 3687-3689) -/
  hhit : ∀ j, ∀ᵐ ω ∂ρ, ω ∈ patchHs ι Hc j ↔
    PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j ∧ (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ Ap
  /-- (D) the label of the patch, read from the plaque label -/
  lp : ℕ × P.𝒜 → 𝒜p
  /-- (D) -/
  hlp : Measurable lp
  /-- (D) -/
  hlab : ∀ j, ∀ᵐ ω ∂ρ, ω ∈ patchHs ι Hc j → (ι j ω).1 = lp (PlaqueAtlasT.earlyPt P j ω).1
  /-- (D) the cube coordinate `z ∈ I` of a hit (tex 2938-2942) -/
  zc : Xs → Fin d → ℝ
  /-- (D) -/
  hzc : Measurable zc
  /-- (D) it is the one of the atlas -/
  hz : ∀ j, ∀ᵐ ω ∂ρ, ω ∈ patchHs ι Hc j →
    zc (ι j ω).2 = castZ hdp (PlaqueAtlasT.earlyPt P j ω).2

variable {P : PlaqueAtlas G Wf p} {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {F : Set P.𝒜}
  {ι : ℕ → unitAreaLocus A → 𝒜p × Xs} {Hc : ℕ → Set (𝒜p × Xs)}

lemma flatLaw_castZ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] {ρ : Measure Ω}
    {V : Ω → E} {Z : Ω → Fin p → ℝ} (hdp : d = p) (h : FlatLaw ρ V Z) :
    FlatLaw ρ V fun ω => castZ hdp (Z ω) := by
  subst hdp; exact h

/-- the label and the cube coordinate of a patch have a flat law on its hits -/
theorem PatchOf.flat (T : PatchOf P ρ F ι Hc d) (hF : FlatOn P ρ F) (hι : ∀ j, Measurable (ι j))
    (hHc : ∀ j, MeasurableSet (Hc j)) (j : ℕ) :
    FlatLaw (ρ.restrict (patchHs ι Hc j)) (fun ω => (ι j ω).1) fun ω => T.zc (ι j ω).2 := by
  have hm := PlaqueAtlasT.measurable_earlyPt P j
  have hV : Measurable fun ω => (PlaqueAtlasT.earlyPt P j ω).1 := measurable_fst.comp hm
  have hZ : Measurable fun ω => (PlaqueAtlasT.earlyPt P j ω).2 := measurable_snd.comp hm
  have hB : MeasurableSet {a : ℕ × P.𝒜 | a.2 ∈ T.Ap} := measurable_snd T.hAp
  have h1 := flatLaw_castZ T.hdp
    (flatLaw_comp_label hV hZ (flatLaw_restrict_label hV hZ (hF j) hB) T.hlp)
  rw [Measure.restrict_restrict (hV hB)] at h1
  have hset : ρ.restrict (patchHs ι Hc j) =
      ρ.restrict ((fun ω => (PlaqueAtlasT.earlyPt P j ω).1) ⁻¹' {a : ℕ × P.𝒜 | a.2 ∈ T.Ap} ∩
      {ω | PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j ∧
        (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ F}) := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [T.hhit j] with ω h
    exact ⟨fun h2 => ⟨(h.1 h2).2, (h.1 h2).1, T.hAF (h.1 h2).2⟩,
      fun h2 => h.2 ⟨h2.2.1, h2.1⟩⟩
  rw [← hset] at h1
  have hae : ∀ᵐ ω ∂(ρ.restrict (patchHs ι Hc j)), (ι j ω).1 = T.lp (PlaqueAtlasT.earlyPt P j ω).1 ∧
      T.zc (ι j ω).2 = castZ T.hdp (PlaqueAtlasT.earlyPt P j ω).2 := by
    filter_upwards [ae_restrict_mem (hι j (hHc j)), ae_restrict_of_ae (T.hlab j),
      ae_restrict_of_ae (T.hz j)] with ω a b c
    exact ⟨b a, c a⟩
  unfold FlatLaw at h1 ⊢
  have e1 : (fun ω => ((ι j ω).1, T.zc (ι j ω).2)) =ᵐ[ρ.restrict (patchHs ι Hc j)] fun ω =>
      (T.lp (PlaqueAtlasT.earlyPt P j ω).1, castZ T.hdp (PlaqueAtlasT.earlyPt P j ω).2) :=
    hae.mono fun ω h => Prod.ext h.1 h.2
  have e2 : (fun ω => (ι j ω).1) =ᵐ[ρ.restrict (patchHs ι Hc j)] fun ω =>
      T.lp (PlaqueAtlasT.earlyPt P j ω).1 := hae.mono fun ω h => h.1
  rw [Measure.map_congr e1, Measure.map_congr e2]
  exact h1

/-- **the field `huni` of `Sat10Res.SecContr` for a patch of a flat atlas** (tex 2945) -/
theorem PatchOf.huni [StandardBorelSpace Xs] [Nonempty Xs] (T : PatchOf P ρ F ι Hc d)
    (hF : FlatOn P ρ F) (hι : ∀ j, Measurable (ι j)) (hHc : ∀ j, MeasurableSet (Hc j)) (j : ℕ) :
    ∀ᵐ a ∂(hitLaw ρ (ι j) (Hc j)).fst, ((hitLaw ρ (ι j) (Hc j)).condKernel a).map T.zc =
      volume.restrict (Icc (0 : Fin d → ℝ) 1) :=
  huni_of_flat (hι j) T.hzc (T.flat hF hι hHc j)

end Patch

/-! ## The atlas of the stage -/

section Atl

variable {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]

omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
/-- the hits of `hitD` are the complete visits with label in `Ap` and source in `Gd j` -/
lemma hitReg_label_iff {Ap : Set (Code I.G)} {Gd : ℕ → Set (unitAreaLocus A)}
    (hfull : Ap ⊆ (cubeReadD D).full) (j : ℕ) (ω : unitAreaLocus A) :
    ω ∈ patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitD D Wf Ap Gd) j ↔
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j ∧
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 ∈ Ap) ∧ ω ∈ Gd j := by
  have key : ω ∈ goodAt I.G j → (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 =
      (D.rd (I.G.sec (SL2.aSL (-(j : ℝ)) • ω))).1 := by
    intro h
    have h1 : (atl D Wf).earlyPt j ω = (atl D Wf).rd (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) := by
      simp [PlaqueAtlas.earlyPt, h]
    exact congrArg Prod.fst h1
  have hc : PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j ↔
      ω ∈ goodAt I.G j :=
    (PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).trans ((atl D Wf).earlyPt_mem_iff j ω)
  refine (earlyPt_mem_hitD D Wf hfull j ω).trans (and_congr_left fun _ => ?_)
  rw [hc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hg : ω ∈ goodAt I.G j := ⟨(I.G.smul_mem_support_iff _ _).1 h1, h2⟩
    exact ⟨hg, by rw [key hg]; exact h3⟩
  · rintro ⟨hg, h3⟩
    rw [key hg] at h3
    exact ⟨(I.G.smul_mem_support_iff _ _).2 hg.1, hg.2, h3⟩

/-- **the plaque atlas of the stage is flat at every visit** on the labels whose cube consists of
marked lifts (Lemma 7.4 at the earlier laws; tex 2937-2945, 3227) -/
theorem flatOn_atl (I7 : Sec7Inputs I.G) (hL : LabelData ν lab) (hSm : MeasurableSet S)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ))) :
    FlatOn (atl D Wf) (stageMeas ν lab S) (cubeReadD D).full := by
  intro j
  have h := flat_hitD D Wf (Gd := fun _ => univ) I7 (cubeReadD D).measurableSet_full subset_rfl
    (fun _ => Eventually.of_forall fun _ => mem_univ _) hL hSm hfacts j
  have e : patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j)
      (hitD D Wf (cubeReadD D).full fun _ => univ) j =
      {ω | PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j ∧
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 ∈ (cubeReadD D).full} :=
    Set.ext fun ω => (hitReg_label_iff D Wf subset_rfl j ω).trans
      (and_iff_left (mem_univ _))
  rw [e] at h
  exact h

end Atl

end Sat14Com
end RationalBilliards
