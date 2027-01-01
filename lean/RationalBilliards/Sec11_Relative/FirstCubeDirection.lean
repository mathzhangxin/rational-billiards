/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.StagePlanesTransport

/-!
# The first cube direction of the relative stage is the second row

`ae_first_col`: at almost every source the first direction of the cubes of the plaque atlas is `y`
(tex 4865–4871), as the row test of Section 11 needs.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Rel

open Dynamics Moduli Thm18 StratumCharts GeomAtlas StratumDisc StratumDisc2 StageChartsV2
  CanonData CanonFr FlatGr GeomCoords CanonPlanes StratumInputs Sat8Rel StageCodingV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ}

/-- the length of the second row in section coordinates -/
noncomputable def lenY (b : I.G.Cmp) : ℝ := Real.sqrt (I.G.vy b ⬝ᵥ I.G.vy b)

lemma vy_ne_zero {b : I.G.Cmp} (hb : b ∈ I.G.completeC) : I.G.vy b ≠ 0 := by
  intro h
  have h1 := I.G.secι_vy hb
  rw [h, map_zero] at h1
  have h2 := I.G.dev_area (I.G.Φ b 0)
  have h3 : (I.G.dev (I.G.Φ b 0)).2 = I.G.secY b := congrArg Prod.snd ((I.G.sec_spec hb).2.2.2 0)
  rw [h3, ← h1, map_zero] at h2
  exact zero_ne_one h2

lemma lenY_pos {b : I.G.Cmp} (hb : b ∈ I.G.completeC) : 0 < lenY (I := I) b := by
  refine Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h =>
      ?_)
  exact vy_ne_zero hb (dotProduct_self_eq_zero.1 h.symm)

open StageIncV3 in
/-- the first cube column of a plaque of an atlas whose frame starts with the direction of `y` -/
theorem first_col {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC) (k₀ : Fin p)
    (hF : D.F.fr (lab (I.G.pr q)) (I.G.comp q) k₀ =
      (lenY (I := I) (I.G.comp q))⁻¹ • I.G.vy (I.G.comp q))
    {a : (Sat10Inc.atl D Wf).𝒜} (ha : a = D.codeOf q) :
    coneV I.G (Sat10Inc.atl D Wf) a (EuclideanSpace.single k₀.succ 1) =
      (D.L / lenY (I := I) (I.G.comp q)) • (I.G.dev q).2 := by
  have hc : (Sat10Inc.atl D Wf).cmp a = I.G.comp q := by rw [ha]; exact D.cmpOf_codeOf q
  have hc' : (Sat10Inc.atl D Wf).cmp a ∈ I.G.completeC := by rw [hc]; exact hq
  have hL : (Sat10Inc.atl D Wf).Lsec a (Pi.single k₀ 1) =
      (D.L / lenY (I := I) (I.G.comp q)) • I.G.vy (I.G.comp q) := by
    rw [ha]
    show D.Lsec (D.codeOf q) (Pi.single k₀ 1) = _
    rw [D.Lsec_apply, D.frm_codeOf hq, Finset.sum_eq_single k₀]
    · rw [Pi.single_eq_same, one_smul]
      show D.L • D.F.fr (lab (I.G.pr q)) (I.G.comp q) k₀ = _
      rw [hF, smul_smul, div_eq_mul_inv]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk, zero_smul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hl : ∀ z : Fin p → ℝ, lsec p (cone1 z) = 1 := fun z => by simp [lsec, cone1]
  have hy : (I.G.dev q).2 = I.G.secY (I.G.comp q) := by
    have h1 := (winv_spec I.G D.b₀ hq).2
    conv_lhs => rw [← h1]
    exact congrArg Prod.snd ((I.G.sec_spec hq).2.2.2 _)
  rw [StageGoodBlocks.single_succ_eq_cone1, map_sub, coneV_apply, coneV_apply, hl, hl, tailE_cone1,
    tailE_cone1, map_zero, map_zero, hL, map_smul, Sat13Rel.cmpData_eq_secι hc', hc,
    I.G.secι_vy hq, hy]
  module

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
  (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

/-- **The first cube direction is `y`** (tex 4865–4871): at almost every source of the stage, for
every earlier time, the first cube column of its plaque is `(L / |y|_sec) • y`, `y` the second row
of the earlier point.  This is the field `hw0` of the rows with `1/hl = L / |y|_sec`. -/
theorem ae_first_col (hFl : ∀ k hk, Measurable (Fl k hk))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hlab : IsLabelling ν lab)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) (hp : 1 + s + ℓ ≤ I.G.V.dV - 1)
    (b₀ : I.G.Cmp) (hb₀ : b₀ ∉ I.G.completeC) (L : ℝ) (hL : 0 < L)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) :
    let P := Sat10Inc.atl (stageAtlas I7 GD FI ν s ℓ hFl hlab.1 hp b₀ hb₀ L hL) Wf
    ∀ᵐ ω ∂ν, Module.finrank ℝ (I.relStab (lab ω)) = s → ∀ j : ℕ,
      PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      StageIncV3.coneV I.G P (PlaqueAtlasT.earlyPt P j ω).1.2
          (EuclideanSpace.single (Fin.succ ⟨0, by omega⟩) 1) =
        (L / lenY (I := I) (P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2)) • (rows I.G j ω).2 := by
  intro P
  set D := stageAtlas I7 GD FI ν s ℓ hFl hlab.1 hp b₀ hb₀ L hL with hD
  have hm : ∀ j : ℕ, Measurable fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y := fun j =>
    (continuous_const_smul _).measurable
  filter_upwards [ae_all_iff.2 fun j => ae_of_ae_map (hm j).aemeasurable
      (ae_vy_mem_stgPlane I7 GD FI ν hFl hU hlabE Kc Γm Γp hRd hgap hRν hνC (s := s) hℓ hp j),
    Sat10Inc.label_at_visit hlab hlabE] with ω k1 k3 hs j hi
  have hst : I.relStab (lab (SL2.aSL (-(j : ℝ)) • ω)) = I.relStab (lab ω) := by
    rw [k3 j, Sat10Inc.bwd, FlagFlow.relStab_map_aSL]
  have hg : ω ∈ goodAt I.G j := (P.earlyPt_mem_iff j ω).1 hi.2
  set q := I.G.sec (SL2.aSL (-(j : ℝ)) • ω) with hq
  have hpr : I.G.pr q = SL2.aSL (-(j : ℝ)) • ω :=
    I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 hg.1)
  have h3 : P.earlyPt j ω = D.rd q := by
    simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]; rfl
  rw [D.rd_of_complete hg.2] at h3
  have h4 := k1 j (by rw [hst]; exact hs) _ hpr hg.2
  have h5 : (PlaqueAtlasT.earlyPt P j ω).1.2 = D.codeOf q := congrArg Prod.fst h3
  have h6 : vyB (I := I) (I.G.comp q) = I.G.vy (I.G.comp q) := (vy_eq_secInv hg.2).symm
  have h7 : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 = I.G.comp q := by
    rw [h5]; exact D.cmpOf_codeOf q
  rw [h7]
  refine first_col D Wf hg.2 ⟨0, by omega⟩ ?_ h5
  have h8 := toward_first (stageFrameSec GD (1 + s + ℓ) hp _
    (measurable_stgProj I7 GD FI ν (lab := lab) s ℓ hFl)) ⟨0, by omega⟩ (measurable_vyB GD)
    (η := lab (I.G.pr q)) (b := I.G.comp q) (finrank_stgPlane I7 GD FI ν s ℓ hp _ _)
    (by rw [h6, hpr]; exact h4) (by rw [h6]; exact vy_ne_zero hg.2)
  rw [h6] at h8
  exact h8

end Sat14Rel
end RationalBilliards
