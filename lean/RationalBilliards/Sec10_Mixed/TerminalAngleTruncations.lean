/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PatchesWithConstants

/-!
# The terminal angle from the terminal truncations

Paper, tex 4139–4148 ("At terminal hits truncate `v̂_Y` above, and its absolute quotient norm
away from zero"), 4193–4200 ("It is bounded on the terminal truncations, by compactness and the
bound away from zero on the absolute quotient of `v̂_Y`").

* `SrcTerm`: the two terminal truncations at a source, on the transported plane `T span(W, e)`.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat16Com

open StageChartsV2 LabelMeas MixedCase Dynamics Moduli StratumCharts StageCodingV3 StratumDisc
  StratumDisc2 Thm18 Thm18.StratumInputs PatchCharts Sat9Mix Sat10Mix Sat11Mix Sat14Mix Sat10Inc
  GeomAtlas GeomCoords CoordData GeomCharts Sat10Inc.EnlIn Sat15Com Sat15Mix StageIncV3
  DiscreteAssembly MixedAssembly Sat11Com Sat15Disc Sat10Len CaseQFree Sat12Rel
  StageTestsV4 Sat13Disc Sat14Disc Sat14Com Sat9Box ChartRestStage
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {p : ℕ}

variable {I : StratumInputs 𝔐 μ}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}

section Ang

variable (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  (Pc : CaseParam.PCoord I (Lbl I) dw dq)
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
  (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ)

/-- the plane `W = D ∩ y^⊥` at the earlier point of a source, in the coordinates of `V` -/
noncomputable def wS (j : ℕ) (ω : unitAreaLocus A) : Submodule ℝ (Fin I.G.V.dV → ℝ) :=
  LinearMap.range (Mw (Pc.D (D.lbl (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2))
    (lbase D Wf (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)).mulVecLin

/-- the unit vector `z₀` at the earlier point of a source (tex 4110–4111) -/
noncomputable def zS (j : ℕ) (ω : unitAreaLocus A) : Fin I.G.V.dV → ℝ :=
  zU (DmL Pc.D lq hlq Bq (D.lbl (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2))
    ((Pc.D (D.lbl (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2)).qc
      (lbase D Wf (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1))

/-- `v̂ = (v̂ + z₀) - z₀` at the earlier point of a source -/
noncomputable def vS (j : ℕ) (ω : unitAreaLocus A) : Fin I.G.V.dV → ℝ :=
  vecU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 -
    zS D Wf Pc hlq Bq j ω

/-- **the terminal truncations at a source** (C; tex 4141–4142), `T` the transport to the terminal
point: `lift` (terminal lifted slopes are bounded): every vector of `T span(W, v̂)` is, modulo a
vector of `S = W ∩ K`, bounded by any vector with the same absolute part; `far`: the absolute
quotient of `v̂_Y = T v̂` modulo `T W` is bounded away from zero -/
structure SrcTerm (κt : ℝ) (j : ℕ) (ω : unitAreaLocus A) : Prop where
  lift : ∀ w ∈ wS D Wf Pc j ω, ∀ c : ℝ, ∃ s ∈ wS D Wf Pc j ω, s ∈ I.G.V.K ∧ ∀ z ∈ I.G.V.K,
    eucl (I.G.ρ (Sat13Rel.trMat I.G j (secAtJ I.G j ω))⁻¹ (w + c • vS D Wf Pc hlq Bq j ω) - s) ≤
      κt * eucl (I.G.ρ (Sat13Rel.trMat I.G j (secAtJ I.G j ω))⁻¹
        (w + c • vS D Wf Pc hlq Bq j ω) + z)
  far : ∀ w ∈ wS D Wf Pc j ω, ∀ c : ℝ, ∀ z ∈ I.G.V.K,
    |c| ≤ κt * eucl (I.G.ρ (Sat13Rel.trMat I.G j (secAtJ I.G j ω))⁻¹
      (w + c • vS D Wf Pc hlq Bq j ω) + z)

variable {D Wf Pc hlq Bq}

/-- **the terminal angle** (tex 4193–4200): the field `ang` of `SrcHit` -/
theorem angAt_of_term {top : Prop} {j : ℕ} {ω : unitAreaLocus A}
    (hG : ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) top Wst lab j) (hp : p = dw + 1) {κt : ℝ}
    (H : SrcTerm D Wf Pc hlq Bq κt j ω) :
    AngAt I.G (dtS D Wf Pc hlq Bq j ω) (secAtJ I.G j ω) j
      (Sat15Com.cRI I.G.V * Sat15Com.cRP I.G.V * (1 + 2 * κt)) := by
  obtain ⟨h4, h5⟩ := labGeo_early (D := D) (Wf := Wf) hG hp
  intro u hu hy r hr hrS
  set q := secAtJ I.G j ω with hq
  set γ := Sat13Rel.trMat I.G j q with hγ
  set a := (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 with ha
  set z₀ := zS D Wf Pc hlq Bq j ω with hz₀
  set v := vS D Wf Pc hlq Bq j ω with hv
  have hgy : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 hG.2.1
  have hpg : I.G.pr q ∈ I.G.good := by
    rw [show I.G.pr q = SL2.aSL (-(j : ℝ)) • ω from I.G.pr_sec _ hgy.2]; exact hgy
  have hcb : I.G.comp (lbase D Wf a) = D.cmpOf a.2 := comp_lbase h5
  have hyq : (I.G.dev (lbase D Wf a)).2 = (I.G.dev q).2 := by
    refine I.G.comp_fiber _ _ ?_
    rw [hcb, ha, early_eq hG.1]; exact D.cmpOf_codeOf _
  have hz0K : z₀ ∈ I.G.V.K := MixGeo.zU_mem h4 _
  have hz1 : eucl z₀ ≤ 1 := eucl_unitS_smul_le _
  -- the vector in the frame of the enlarged plane
  obtain ⟨t, c', c, e⟩ := (h4.mem_dtL hp h5).1 hu
  have hvU : vecU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) a = v + z₀ := by
    rw [hv, vS]; abel
  have ht : t = 0 := by
    have h6 : I.G.V.Ωf (I.G.ρ γ u) (I.G.dev q).2 = 0 := by
      have h7 := (rows_term hpg j).2
      rw [← hγ] at h7
      have h8 : I.G.V.Ωf u (I.G.ρ γ⁻¹ (I.G.dev q).2) = 0 := by
        rw [h7, map_smul, hy, smul_zero]
      have h9 := I.G.ρ_symp γ u (I.G.ρ γ⁻¹ (I.G.dev q).2)
      rw [rho_cancel, h8] at h9
      exact h9
    rw [e, ← hyq] at h6
    have h10 : I.G.V.Ωf (vecU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) a)
        (I.G.dev (lbase D Wf a)).2 = 0 := MixGeo.mixU_y h4
    have h11 := I.G.dev_area (lbase D Wf a)
    simpa [MixGeo.Mw_y h4, h10, h11] using h6
  rw [ht, zero_smul, zero_add, hvU] at e
  set w := Mw (Pc.D (D.lbl a.2)) (lbase D Wf a) *ᵥ c' with hw
  have hwW : w ∈ wS D Wf Pc j ω := ⟨c', rfl⟩
  have eu : u = I.G.ρ γ⁻¹ (w + c • v) + c • z₀ := by
    have h6 : u = I.G.ρ γ⁻¹ (I.G.ρ γ u) := (rho_cancel' γ u).symm
    rw [h6, e, show w + c • (v + z₀) = (w + c • v) + c • z₀ by rw [smul_add]; abel, map_add]
    congr 1
    exact I.G.ρ_K _ _ (I.G.V.K.smul_mem c hz0K)
  set X₀ := I.G.ρ γ⁻¹ (w + c • v) with hX
  have hrK : r ∈ I.G.V.K := hr
  have hzK : c • z₀ + r ∈ I.G.V.K := Submodule.add_mem _ (I.G.V.K.smul_mem c hz0K) hrK
  have hN : X₀ + (c • z₀ + r) = u + r := by rw [eu]; abel
  obtain ⟨s, hsW, hsK, hs⟩ := H.lift w hwW c
  have k1 := hs _ hzK
  have k2 := H.far w hwW c _ hzK
  rw [← hq, ← hγ, ← hv, ← hX, hN] at k1 k2
  -- the part in `K`
  have k3 : eucl (s + r) ≤ (1 + 2 * κt) * eucl (u + r) := by
    have e1 : s + r = ((u + r) - (X₀ - s)) - c • z₀ := by rw [← hN]; abel
    rw [e1]
    refine (eucl_sub_le _ _).trans ?_
    have h6 : eucl (c • z₀) ≤ |c| := by
      rw [Sat11Mix.eucl_smul]
      exact mul_le_of_le_one_right (abs_nonneg _) hz1
    have h7 := eucl_sub_le (u + r) (X₀ - s)
    linarith
  have hsE : s ∈ dtS D Wf Pc hlq Bq j ω := by
    obtain ⟨b, hb⟩ := hsW
    refine (h4.mem_dtL hp h5).2 ⟨0, b, 0, ?_⟩
    rw [zero_smul, zero_smul, zero_add, add_zero, ← hb]; rfl
  have h6 := hrS s hsE hsK
  calc eucl r ≤ Sat15Com.cRI I.G.V * eucl (relP I.G.V r) := eucl_le_relP hr
    _ ≤ Sat15Com.cRI I.G.V * eucl (relP I.G.V r + relP I.G.V s) :=
        mul_le_mul_of_nonneg_left (eucl_le_of_perp (by rw [dotProduct_comm]; exact h6))
          (Sat15Com.cRI_nonneg _)
    _ ≤ Sat15Com.cRI I.G.V * (Sat15Com.cRP I.G.V * eucl (s + r)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Sat15Com.cRI_nonneg _)
        rw [← map_add, add_comm r s]; exact eucl_relP_le _
    _ ≤ Sat15Com.cRI I.G.V * (Sat15Com.cRP I.G.V * ((1 + 2 * κt) * eucl (u + r))) := by
        have := Sat15Com.cRI_nonneg I.G.V; have := Sat15Com.cRP_nonneg I.G.V
        gcongr
    _ = _ := by ring

end Ang

end Sat16Com
end RationalBilliards
