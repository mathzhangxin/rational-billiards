/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.RayScales
import RationalBilliards.Sec07_Leaves.DeckTransportAE

/-!
# The sources of a discrete stage carry the scales

Paper, tex 2465–2499, 3366–3396.

* `mem_of_annih`: the double annihilator for the intersection form;
* `srcPt_of`: `SrcPt` from the planes read at the visit `0`; in particular `Ω(π e, v_Y) ≠ 0`
  (`F_Y / G_Y` is dual to `W⁺ / (W + Q)`, tex 3383–3387);
* `planeSet`: the Borel condition behind the planes of the frames.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat17Disc

open Dynamics Moduli Thm18 Thm18.StratumInputs Meas77 StageForecastV3 StageChartsV2 WitnessLimits
open Thm18.CanonData Thm18.GeomCoords Thm18.Stage717 Thm18.MixedLine SheetInputs Sat10Geom
  Sat8Limit StratumCharts StageTestsV4 StageCodingV3 Sat8Depth Sat13Disc Sat16Disc StratumDisc2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- a vector orthogonal (for the intersection form) to everything orthogonal to `P` is in `P` -/
theorem mem_of_annih {P : Submodule ℝ (Fin I.G.V.N → ℝ)} {v : Fin I.G.V.N → ℝ}
    (h : ∀ u, (∀ p ∈ P, p ⬝ᵥ (I.G.V.J *ᵥ u) = 0) → v ⬝ᵥ (I.G.V.J *ᵥ u) = 0) : v ∈ P := by
  by_contra hv
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_notMem hv
  have hJ : I.G.V.J * I.G.V.J.transpose = 1 := mul_eq_one_comm.1 I.G.V.J_orth
  set w : Fin I.G.V.N → ℝ := fun i => f (Pi.single i 1)
  have hw : ∀ x, x ⬝ᵥ (I.G.V.J *ᵥ (I.G.V.J.transpose *ᵥ w)) = f x := fun x => by
    rw [mulVec_mulVec, hJ, one_mulVec]
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, w]
  exact hf0 (by rw [← hw]; exact h _ fun p hp => by rw [hw]; exact hf hp)

variable {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
  {Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞}
  {lc : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
  {FI : FlatInputs I.G} {r : ℕ}
  {Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI r}
  {Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (r + 1)}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}

/-- **`SrcPt` from the planes at the visit `0`**: `D₀ = ℝx + R`, the frame `(y, A)` of `W` lies in
`R` and has its dimension, `e` lies in a plane whose absolute part is orthogonal to `G_Y`, and
`K ⊂ R + Q` -/
theorem srcPt_of (DL : FlagLabelIn I FI Fg Fk P Kr)
    (hbg : ∀ ω, Cover.FlatBundle.piB FI r (Fg ω).1 = ω)
    (hbk : ∀ ω, Cover.FlatBundle.piB FI (r + 1) (Fk ω).1 = ω) {ω : unitAreaLocus A}
    (hgood : ω ∈ I.G.good) (hat : ∀ j, ω ∈ goodAt I.G j) (hH : ∀ j, ω ∈ DL.H j)
    (hdk : DeckAt Pf Pc.D lab φ lc (I.G.sec ω)) (hmv : ω ∈ PlaneMoves I.G P)
    {R : Submodule ℝ (Fin I.G.V.dV → ℝ)}
    (hpl : LinearMap.range (labFrame I.G P (PlaqueAtlasT.earlyPt P 0 ω).1).mulVecLin =
      Submodule.span ℝ {(I.G.dev (I.G.sec ω)).1} ⊔ R)
    (hR : LinearMap.range (Mw (Pc.D (lab ω)) (Z0 I (I.G.sec ω))).mulVecLin ≤ R)
    (hRd : Module.finrank ℝ R ≤ dw + 1)
    (heG : ∀ u ∈ DL.Gp (PlaqueAtlasT.earlyPt P 0 ω).1,
      I.G.V.absP (eT I Pc lab ω) ⬝ᵥ (I.G.V.J *ᵥ u) = 0)
    (hK : I.G.V.K ≤ R ⊔ LinearMap.range (Pc.D (lab ω)).ιQ.mulVecLin) :
    SrcPt Pf Pc lab φ lc DL ω := by
  have hpr : I.G.pr (I.G.sec ω) = ω := I.G.pr_sec _ hgood.2
  set D := Pc.D (lab ω) with hD
  set q := I.G.sec ω with hq
  have hn : NFrame D q := by
    have := (hdk.ok 1).frame.1
    rwa [one_smul, hpr] at this
  have hRe : LinearMap.range (Mw D (Z0 I q)).mulVecLin = R := by
    refine Submodule.eq_of_le_of_finrank_le hR ?_
    have h1 : Function.Injective (Mw D (Z0 I q)).mulVecLin := Mw_injective D hn.2.1
    rw [LinearMap.finrank_range_of_inj h1, Module.finrank_fin_fun]
    exact hRd
  have hpl' := hpl
  rw [← hRe] at hpl' hK
  refine ⟨hgood, hat, hH, hdk, hmv, hpl', heG, fun h0 => ?_, hK⟩
  set a := (PlaqueAtlasT.earlyPt P 0 ω).1 with ha
  set v := I.G.V.absP (eT I Pc lab ω) with hv
  set f := flatRep I FI Fg Fk 0 ω with hf
  -- `π e` is orthogonal to `F_Y`
  have h1 : ∀ u ∈ DL.Gp a ⊔ Submodule.span ℝ {DL.ln a}, v ⬝ᵥ (I.G.V.J *ᵥ u) = 0 := by
    have hvF := DL.hvF hbk 0 ω (hH 0)
    have hvG := DL.hvG hbg 0 ω (hH 0)
    obtain ⟨w, hw, x, hx, he⟩ := Submodule.mem_sup.1 hvF
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have hc : c ≠ 0 := fun hc => hvG (by rw [← he, hc, zero_smul, add_zero]; exact hw)
    have h2 : v ⬝ᵥ (I.G.V.J *ᵥ DL.ln a) = 0 := by
      have h3 : v ⬝ᵥ (I.G.V.J *ᵥ f) = 0 := h0
      rw [hf, ← he, mulVec_add, dotProduct_add, heG w hw, zero_add, mulVec_smul,
        dotProduct_smul, smul_eq_mul] at h3
      exact (mul_eq_zero.1 h3).resolve_left hc
    intro u hu
    obtain ⟨w', hw', x', hx', rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hx'
    rw [mulVec_add, dotProduct_add, heG w' hw', mulVec_smul, dotProduct_smul, h2, smul_zero,
      add_zero]
  -- so it lies in the absolute part of the plaque plane
  have h2 : v ∈ (LinearMap.range (labFrame I.G P a).mulVecLin).map I.G.V.absP := by
    refine mem_of_annih fun u hu => h1 u ((DL.hPF 0 ω (hH 0) u).2 fun c => ?_)
    exact hu _ ⟨_, ⟨c, rfl⟩, rfl⟩
  obtain ⟨w, hw, he⟩ := h2
  rw [hpl'] at hw
  obtain ⟨x, hx, w', ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
  set E := D.e (Z0 I q) with hE
  have h3 : E - (t • (I.G.dev q).1 + Mw D (Z0 I q) *ᵥ u) ∈ I.G.V.K := by
    show I.G.V.absP _ = 0
    rw [map_sub, sub_eq_zero]
    exact he.symm
  obtain ⟨_, ⟨u₂, rfl⟩, _, ⟨z, rfl⟩, h4⟩ := Submodule.mem_sup.1 (hK h3)
  simp only [mulVecLin_apply] at h4
  -- pairing with `y`
  have hΩy : ∀ w : Fin I.G.V.dV → ℝ, I.G.V.Ωf w (I.G.dev (Z0 I q)).2 = 0 →
      I.G.V.Ωf w (I.G.dev q).2 = 0 := fun w h => by
    rw [dev_Z0, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (Real.exp_pos _).ne'
  have hZy : ∀ c, I.G.V.Ωf (D.Z (Z0 I q) *ᵥ c) (I.G.dev q).2 = 0 := fun c => hΩy _ (hn.2.2 c)
  have h5 : E - (t • (I.G.dev q).1 + Mw D (Z0 I q) *ᵥ u) =
      Mw D (Z0 I q) *ᵥ u₂ + D.ιQ *ᵥ z := h4.symm
  have h6 : D.Z (Z0 I q) *ᵥ cz 1 (-z) (-u - u₂) = t • (I.G.dev q).1 := by
    rw [Z_cz, one_smul, mulVec_neg, mulVec_sub, mulVec_neg, ← hE]
    have : E = t • (I.G.dev q).1 + Mw D (Z0 I q) *ᵥ u + (Mw D (Z0 I q) *ᵥ u₂ + D.ιQ *ᵥ z) := by
      rw [← h5]; abel
    rw [this]; abel
  have ht : t = 0 := by
    have h7 := hZy (cz 1 (-z) (-u - u₂))
    rw [h6, map_smul, LinearMap.smul_apply, I.G.dev_area, smul_eq_mul, mul_one] at h7
    exact h7
  rw [ht, zero_smul] at h6
  have h8 := D.Lm_Z_mulVec hn.2.1 (cz 1 (-z) (-u - u₂))
  rw [h6, mulVec_zero] at h8
  exact one_ne_zero (congrFun h8.symm (Sum.inr (Sum.inl ())))

/-- the Borel condition behind the planes: the frame `(y, A)` of `W` in the plane of `Wt`, the
scalar direction in the plane of `Wp` -/
def planeSet {n n' : ℕ} (Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Wt : Measure (unitAreaLocus A) × I.G.Mt → Matrix (Fin I.G.V.dV) (Fin n) ℝ)
    (Wp : Measure (unitAreaLocus A) × I.G.Mt → Matrix (Fin I.G.V.dV) (Fin n') ℝ) : Set I.G.Mt :=
  {q | (∀ k : Fin (dw + 1), Mw (Pc.D (lab (I.G.pr q))) (Z0 I q) *ᵥ Pi.single k 1 ∈
      LinearMap.range (Wt (lab (I.G.pr q), q)).mulVecLin) ∧
    (Pc.D (lab (I.G.pr q))).e (Z0 I q) ∈ LinearMap.range (Wp (lab (I.G.pr q), q)).mulVecLin}

lemma measurableSet_planeSet {n n' : ℕ}
    (hlab : Measurable lab)
    {Wt : Measure (unitAreaLocus A) × I.G.Mt → Matrix (Fin I.G.V.dV) (Fin n) ℝ}
    {Wp : Measure (unitAreaLocus A) × I.G.Mt → Matrix (Fin I.G.V.dV) (Fin n') ℝ}
    (hWt : Measurable Wt) (hWp : Measurable Wp) : MeasurableSet (planeSet Pc lab Wt Wp) := by
  have g1 : Measurable fun q : I.G.Mt => (lab (I.G.pr q), Z0 I q) :=
    (hlab.comp I.G.pr_cont.measurable).prodMk measurable_Z0
  have g2 : Measurable fun q : I.G.Mt => (lab (I.G.pr q), q) :=
    (hlab.comp I.G.pr_cont.measurable).prodMk measurable_id
  have m1 := (measurable_Mw_param Pc).comp g1
  have a1 : MeasurableSet {q : I.G.Mt | ∀ k : Fin (dw + 1),
      Mw (Pc.D (lab (I.G.pr q))) (Z0 I q) *ᵥ Pi.single k 1 ∈
        LinearMap.range (Wt (lab (I.G.pr q), q)).mulVecLin} := by
    have e : {q : I.G.Mt | ∀ k : Fin (dw + 1),
        Mw (Pc.D (lab (I.G.pr q))) (Z0 I q) *ᵥ Pi.single k 1 ∈
          LinearMap.range (Wt (lab (I.G.pr q), q)).mulVecLin} =
        ⋂ k : Fin (dw + 1), (fun q : I.G.Mt =>
          (Mw (Pc.D (lab (I.G.pr q))) (Z0 I q) *ᵥ Pi.single k 1, Wt (lab (I.G.pr q), q))) ⁻¹'
          {x | x.1 ∈ LinearMap.range x.2.mulVecLin} := by
      ext q; simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [e]
    refine MeasurableSet.iInter fun k => Sat12Mix.measurableSet_mem_range.preimage ?_
    exact (CoordData.measurable_mulVec_gen m1 measurable_const).prodMk (hWt.comp g2)
  exact a1.inter (Sat12Mix.measurableSet_mem_range.preimage
    ((Pc.measurable_e.comp g1).prodMk (hWp.comp g2)))

end Sat17Disc
end RationalBilliards
