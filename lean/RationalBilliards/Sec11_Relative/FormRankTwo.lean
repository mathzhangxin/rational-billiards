/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.StagePlanesTransport

/-!
# The form on the planes of the relative stage has rank two

Paper, tex 4502–4504, 4913–4917: "the rank of the restricted form is two, with a uniformly
nondegenerate pair `x_i, y_i`": the plane of the plaque label is `D = ℝx + S(η) + ℝy + Ê_n`, `S(η)`
lies in the kernel of the form and `ℝy + Ê_n` is isotropic, since `F_n^{⊥_B} = F_n` (tex 1731).

* `iso_relPl`: `ℝy + Ê_n` is isotropic at a good base point;
* `RankSet`, `ae_rankSet`: at almost every source of the stage and all complete visits,
  `u - Ω(u, y) x + Ω(u, x) y` is orthogonal to the plane for every `u` of the plane;
* `radF`: the Borel frame of the radical of the plane of a plaque label; `radF_spec`.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Rel

open Dynamics Moduli Thm18 StratumCharts GeomAtlas StratumDisc StratumDisc2 StageChartsV2
open Thm18.StratumInputs Thm18.StratumInputs.CoordData CanonStage CanonData GeomCoords
open FlatGr CanonFr CanonStageData CaseQFree CD2 CanonPlanes MeasFrames Sat8Rel LabelMeas
open Sat13Rel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ}

section Iso

variable {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}

/-- **`ℝy + Ê_n` is isotropic** at a good base point (tex 1731, 4913) -/
theorem iso_relPl {x : unitAreaLocus A} (hb : I.BaseGood FI Fl x) (hx : x ∈ μ.support)
    {u v : Fin I.G.V.dV → ℝ}
    (hu : u ∈ LinearMap.range (I.relPl FI Fl ((I.G.V.N - 2) / 2) (I.G.sec x)).mulVecLin)
    (hv : v ∈ LinearMap.range (I.relPl FI Fl ((I.G.V.N - 2) / 2) (I.G.sec x)).mulVecLin) :
    I.G.V.Ωf u v = 0 := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hn : I.G.V.N - 2 - (I.G.V.N - 2) / 2 = (I.G.V.N - 2) / 2 := by
    obtain ⟨j, hj⟩ := I.even_dimB
    omega
  have hgood : I.G.pr (I.G.sec x) ∈ I.G.good := by rw [I.G.pr_sec x hx]; exact hb.1
  have hP : Sat13Disc.PerpAt I FI Fl ((I.G.V.N - 2) / 2) (Nat.div_le_self _ _) x := hb.2.2
  have key : ∀ w ∈ LinearMap.range (I.relPl FI Fl ((I.G.V.N - 2) / 2) (I.G.sec x)).mulVecLin,
      I.G.V.absP w ∈ Sat13Disc.UB I FI Fl ((I.G.V.N - 2) / 2) x ⊔
        Submodule.span ℝ {I.G.V.absP (I.G.dev (I.G.sec x)).2} := fun w hw => by
    rw [← Sat13Disc.map_relPl_sec hb.1 hx]
    exact ⟨w, hw, rfl⟩
  have hyv : ∀ w ∈ LinearMap.range (I.relPl FI Fl ((I.G.V.N - 2) / 2) (I.G.sec x)).mulVecLin,
      I.G.V.Ωf w (I.G.dev (I.G.sec x)).2 = 0 := fun w hw =>
    omega_y_of_mem FI Fl hgood _ (Submodule.mem_sup_right hw)
  obtain ⟨a, ha, b, hb', hab⟩ := Submodule.mem_sup.1 (key u hu)
  obtain ⟨a', ha', b', hb'', hab'⟩ := Submodule.mem_sup.1 (key v hv)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb'
  obtain ⟨t', rfl⟩ := Submodule.mem_span_singleton.1 hb''
  have h1 : a ⬝ᵥ (I.G.V.J *ᵥ a') = 0 :=
    Sat13Disc.UB_perp hP (by rw [hn]; exact ha) ha'
  have h2 : ∀ c ∈ Sat13Disc.UB I FI Fl ((I.G.V.N - 2) / 2) x,
      I.G.V.absP (I.G.dev (I.G.sec x)).2 ⬝ᵥ (I.G.V.J *ᵥ c) = 0 := fun c hc =>
    (Sat13Disc.UB_inB hc).2
  have h3 : I.G.V.absP (I.G.dev (I.G.sec x)).2 ⬝ᵥ
      (I.G.V.J *ᵥ I.G.V.absP (I.G.dev (I.G.sec x)).2) = 0 := I.G.V.Ωf_self _
  rw [VModel.Ωf_apply, ← hab, ← hab', Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
    add_dotProduct, add_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
    smul_dotProduct, h1, h2 _ ha', h3, Sat13Disc.dotJ_anti, h2 _ ha]
  simp

end Iso

/-- **The sources on whose planes the form has rank two** at all complete visits (tex 4913–4917) -/
def RankSet (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    {p : ℕ} (P : PlaqueAtlas G Wf p) : Set (unitAreaLocus A) :=
  {ω | ∀ j : ℕ, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
    ∀ u ∈ LinearMap.range (StageIncV3.coneV G P (PlaqueAtlasT.earlyPt P j ω).1.2),
      ∀ v ∈ LinearMap.range (StageIncV3.coneV G P (PlaqueAtlasT.earlyPt P j ω).1.2),
        G.V.Ωf (u - G.V.Ωf u (StageCodingV3.rows G j ω).2 • (StageCodingV3.rows G j ω).1 +
          G.V.Ωf u (StageCodingV3.rows G j ω).1 • (StageCodingV3.rows G j ω).2) v = 0}

section Final

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
  (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

open StageCodingV3 in
/-- **the form on the plane of the plaque label has rank two** at almost every source, see the
module docstring -/
theorem ae_rankSet (hFl : ∀ k hk, Measurable (Fl k hk))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hlab : IsLabelling ν lab)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {s : ℕ} (hp : 1 + s + (I.G.V.N - 2) / 2 ≤ I.G.V.dV - 1)
    (D : AtlasData I.G lab (stgPlane I7 GD FI Fl ν lab s ((I.G.V.N - 2) / 2))
      (1 + s + (I.G.V.N - 2) / 2))
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) :
    ∀ᵐ ω ∂ν, Module.finrank ℝ (I.relStab (lab ω)) = s →
      ω ∈ RankSet I.G (Sat10Inc.atl D Wf) := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hm : ∀ i : ℕ, Measurable fun y : unitAreaLocus A => SL2.aSL (-(i : ℝ)) • y := fun i =>
    (continuous_const_smul _).measurable
  have hℓ : (I.G.V.N - 2) / 2 ≤ (I.G.V.N - 2) / 2 := le_rfl
  filter_upwards [ae_all_iff.2 fun i => ae_of_ae_map (hm i).aemeasurable
    (ae_stgProj_point I7 GD FI ν hFl hU hlabE Kc Γm Γp hRd hgap hRν hνC (s := s) hℓ i),
    ae_all_iff.2 fun i => ae_of_ae_map (hm i).aemeasurable (hRν i),
    Sat10Inc.label_at_visit hlab hlabE] with ω k1 k2 k3 hs i hi
  have hst : I.relStab (lab (SL2.aSL (-(i : ℝ)) • ω)) = I.relStab (lab ω) := by
    rw [k3 i, Sat10Inc.bwd, FlagFlow.relStab_map_aSL]
  have hg : ω ∈ goodAt I.G i := ((Sat10Inc.atl D Wf).earlyPt_mem_iff i ω).1 hi.2
  have hsp : SL2.aSL (-(i : ℝ)) • ω ∈ μ.support := (I.G.smul_mem_support_iff _ _).2 hg.1
  have hpr : I.G.pr (I.G.sec (SL2.aSL (-(i : ℝ)) • ω)) = SL2.aSL (-(i : ℝ)) • ω :=
    I.G.pr_sec _ hsp
  have h3 : (Sat10Inc.atl D Wf).earlyPt i ω = D.rd (I.G.sec (SL2.aSL (-(i : ℝ)) • ω)) := by
    simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]; rfl
  rw [D.rd_of_complete hg.2] at h3
  have h4 := k1 i (by rw [hst]; exact hs) _ hpr hg.2
  rw [range_coneV_codeOf D Wf hg.2 (finrank_stgPlane I7 GD FI ν s _ hp _ _)
    (show (PlaqueAtlasT.earlyPt (Sat10Inc.atl D Wf) i ω).1.2 = _ from congrArg Prod.fst h3),
    hpr, h4]
  set q := I.G.sec (SL2.aSL (-(i : ℝ)) • ω) with hq
  have hx : (rows I.G i ω).1 = (I.G.dev q).1 := rfl
  have hy : (rows I.G i ω).2 = (I.G.dev q).2 := rfl
  rw [hx, hy]
  have hb : I.BaseGood FI Fl (SL2.aSL (-(i : ℝ)) • ω) := (k2 i).1
  have hgood : I.G.pr q ∈ I.G.good := by rw [hpr]; exact hb.1
  have hxy := I.G.dev_area q
  -- the hyperplane part is isotropic and orthogonal to `y`
  have hW : ∀ w ∈ I.relStab (lab (SL2.aSL (-(i : ℝ)) • ω)) ⊔
      LinearMap.range (I.relPl FI Fl ((I.G.V.N - 2) / 2) q).mulVecLin,
      I.G.V.Ωf w (I.G.dev q).2 = 0 := fun w hw =>
    omega_y_of_mem FI Fl hgood _ (sup_le_sup_right (I.relStab_le_K _) _ hw)
  have hWW : ∀ w ∈ I.relStab (lab (SL2.aSL (-(i : ℝ)) • ω)) ⊔
      LinearMap.range (I.relPl FI Fl ((I.G.V.N - 2) / 2) q).mulVecLin,
      ∀ w' ∈ I.relStab (lab (SL2.aSL (-(i : ℝ)) • ω)) ⊔
        LinearMap.range (I.relPl FI Fl ((I.G.V.N - 2) / 2) q).mulVecLin,
      I.G.V.Ωf w w' = 0 := fun w hw w' hw' => by
    obtain ⟨a, ha, b, hb1, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨a', ha', b', hb1', rfl⟩ := Submodule.mem_sup.1 hw'
    have e1 := (I.G.V.mem_K_iff a).1 (I.relStab_le_K _ ha)
    have e2 := (I.G.V.mem_K_iff a').1 (I.relStab_le_K _ ha')
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, e1, e1, iso_relPl hb hsp hb1
      hb1', StratumInputs.Ωf_anti I b a', e2]
    simp
  intro u hu v hv
  obtain ⟨c, hc, w, hw, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨c', hc', w', hw', rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
  obtain ⟨t', rfl⟩ := Submodule.mem_span_singleton.1 hc'
  have e3 : I.G.V.Ωf (I.G.dev q).2 (I.G.dev q).1 = -1 := by
    rw [StratumInputs.Ωf_anti I, hxy]
  have e4 : I.G.V.Ωf (I.G.dev q).2 w' = 0 := by rw [StratumInputs.Ωf_anti I, hW w' hw', neg_zero]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hW w hw, hWW w hw w' hw', hxy, e3, e4, I.G.V.Ωf_self]
  ring

end Final

section Frame

open StageCodingV3 StageIncV3 StageGoodBlocks StageDiscV7 StageTestsV4 DiscreteAssembly

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
  {p : ℕ} {P : PlaqueAtlas G Wf p} {K : DiscreteConstants} {hd : K.d = G.V.dV}

/-- **`radF` is an orthonormal frame of the radical of the plane at the hits of the sources of
`RowSet ∩ RankSet`**, and "the rank of the restricted form is two" for the row of the source (tex
4911–4917) -/
theorem radF_spec (hp : p + 1 = K.m + 2) {ω : unitAreaLocus A}
    (h1 : ω ∈ Rel24.RowSet G P) (h2 : ω ∈ RankSet G P) : RadOk G P hd ω := by
  intro j N hj
  set a := (PlaqueAtlasT.earlyPt P j ω).1 with ha
  have hc : P.cmp a.2 ∈ G.completeC := hj.2
  have hg : ω ∈ goodAt G j := (P.earlyPt_mem_iff j ω).1 hj.2
  obtain ⟨hrx, hry⟩ := stratum_rows G P hg hc
  have hE : ∀ v, v ∈ EplS G P hd N j ω ↔ v ∈ LinearMap.range (coneMatK G P hd a).mulVecLin :=
    fun v => (mem_planeOf_iff G P hd a v).trans
      ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨c, h.symm⟩⟩
  have hF : 0 < gramDet (coneMatK G P hd a) := by
    refine lt_of_le_of_ne (gramDet_nonneg _) (Ne.symm ?_)
    exact (isUnit_iff_ne_zero.1 (isUnit_gram_coneMatK G P hd hc))
  have hJ := Sat9Rel.omK_self G hd
  set x := coneMatK G P hd a *ᵥ srcCone G P j ω with hx
  set y := rowCast G hd (labRow G P a) with hy
  have hx1 : x = rowCast G hd (rows G j ω).1 := by rw [hx, coneMatK_eq_labFrame G P hd hc, hrx]
  have hy1 : y = rowCast G hd (rows G j ω).2 := by rw [hy, hry]
  have hbase : baseRow G P hd a = rowCast G hd (G.dev (P.plaqueEv (a.2, 0))).1 := by
    rw [baseRow, coneMatK_eq_labFrame G P hd hc, labFrame_cons G P hc]
  have hxy₀ : baseRow G P hd a ⬝ᵥ omK G hd *ᵥ y = 1 := by
    rw [hbase, hy, omK_apply]
    exact G.dev_area _
  -- vectors of the plane
  have hD : ∀ v ∈ EplS G P hd N j ω, ∃ e ∈ LinearMap.range (coneV G P a.2),
      v = rowCast G hd e := by
    rintro v ⟨e, he, rfl⟩
    exact ⟨e, he, rfl⟩
  have hyD : y ∈ EplS G P hd N j ω := ⟨_, h1 j hj, by rw [hy1]; rfl⟩
  have hx₀D : baseRow G P hd a ∈ EplS G P hd N j ω := (hE _).2 ⟨_, rfl⟩
  have hrk : ∀ u ∈ EplS G P hd N j ω, ∀ v ∈ EplS G P hd N j ω,
      (u - (u ⬝ᵥ omK G hd *ᵥ y) • x + (u ⬝ᵥ omK G hd *ᵥ x) • y) ⬝ᵥ omK G hd *ᵥ v = 0 := by
    intro u hu v hv
    obtain ⟨e, he, rfl⟩ := hD u hu
    obtain ⟨e', he', rfl⟩ := hD v hv
    have h := h2 j hj e he e' he'
    rw [← omK_apply G hd] at h
    rw [hx1, hy1, omK_apply, omK_apply]
    exact h
  have hEE : EplS G P hd N j ω = LinearMap.range (coneMatK G P hd a).mulVecLin :=
    Submodule.ext hE
  have hrk₀ := rank_change hJ hx₀D hyD hxy₀ hrk
  rw [hEE] at hrk₀ hrk hyD hx₀D
  obtain ⟨r1, r2⟩ := radM_spec (m := K.m) hJ hF hp hx₀D hyD hxy₀ hrk₀
  rw [hEE]
  refine ⟨r1, fun v hv => (r2 v).1 hv, fun u hu => (r2 _).2 ⟨?_, fun v hv => hrk u hu v hv⟩⟩
  exact Submodule.add_mem _ (Submodule.sub_mem _ hu (Submodule.smul_mem _ _ ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ hyD)

end Frame

end Sat14Rel
end RationalBilliards
