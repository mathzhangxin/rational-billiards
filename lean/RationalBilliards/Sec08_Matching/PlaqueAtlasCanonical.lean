/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.ReadingAlmostSure
import RationalBilliards.Sec11_Relative.StageMeasureBridge

/-!
# The plaque atlas of a discrete stage over the canonical planes

The plaque atlas of a discrete stage uses the canonical planes, which have a Borel frame and are
the stage planes at almost every point of almost every label, at every visit (tex 2457–2499,
2885–2890, 2936–2956). `StagePl`: the three facts on the atlas that the discrete stages use: the
plaque plane of a visit (tex 2465, 2497), its transport (tex 1886–1889) and the section volume and
dimension at the labels of the visits.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat17Disc

open Dynamics Moduli Thm18 StratumCharts GeomAtlas StratumDisc StratumDisc2 StageChartsV2
open Thm18.StratumInputs Thm18.StratumInputs.CoordData CanonStage CanonData GeomCoords
open FlatGr CanonFr CanonStageData CaseQFree CD2 CanonPlanes MeasFrames Sat8Rel LabelMeas
open Sat10Inc Sat13Disc Sat13Rel StageTestsV4 StageCodingV3 Sat10Len Sat8Depth

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ}

section Def

variable {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **what the discrete stages use of the planes of their atlas** (proved below for the canonical
planes): `V₀ T R` is `T ⊔ R` at the positive stages (tex 2465) and `R^⊥` at the negative ones (tex
2497), `R` the plane `ℝy + Ê_i` of the flag at the visit -/
structure StagePl (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k) (i : ℕ)
    (V₀ : Submodule ℝ (Fin I.G.V.dV → ℝ) → Submodule ℝ (Fin I.G.V.dV → ℝ) →
      Submodule ℝ (Fin I.G.V.dV → ℝ))
    (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (ν : Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A))) : Prop where
  /-- the plaque plane of a visit (tex 2465, 2497) -/
  frame : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j : ℕ, ω ∈ goodAt I.G j ∧
    LinearMap.range (labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin =
      Submodule.span ℝ {(rows I.G j ω).1} ⊔ V₀ (I.relStab (lab ω))
        (LinearMap.range (I.relPl FI Fl i (secAtJ I.G j ω)).mulVecLin)
  /-- the planes of the visits are transported (tex 1886–1889, 2457–2490) -/
  moves : ∀ᵐ ω ∂ν, lab ω ∈ S → ω ∈ PlaneMoves I.G (atl D Wf)
  /-- the section hypothesis and the dimension at the labels of the visits (tex 2940–2944) -/
  facts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ))

/-- the plane of a positive stage from `S(η)` and the flag -/
abbrev vPos (T R : Submodule ℝ (Fin I.G.V.dV → ℝ)) : Submodule ℝ (Fin I.G.V.dV → ℝ) := T ⊔ R

/-- the plane of a negative stage from the flag -/
abbrev vNeg (_T R : Submodule ℝ (Fin I.G.V.dV → ℝ)) : Submodule ℝ (Fin I.G.V.dV → ℝ) :=
  I.omegaPerp R

end Def

section Frame

variable {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}

omit [IsProbabilityMeasure ν] in
/-- **the plaque plane of a visit from the planes at the marked points** -/
theorem frame_of_point (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC) {i s : ℕ}
    (V₀ : Submodule ℝ (Fin I.G.V.dV → ℝ) → Submodule ℝ (Fin I.G.V.dV → ℝ) →
      Submodule ℝ (Fin I.G.V.dV → ℝ)) {S : Set (Measure (unitAreaLocus A))}
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hd : ∀ η b, Module.finrank ℝ (Wst η b) = p)
    (hpt : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      Module.finrank ℝ (I.relStab (lab x)) = s → ∀ q : I.G.Mt, I.G.pr q = x →
        I.G.comp q ∈ I.G.completeC → (Wst (lab x) (I.G.comp q)).map (I.G.secι (I.G.comp q)) =
          V₀ (I.relStab (lab x)) (LinearMap.range (I.relPl FI Fl i q).mulVecLin)) :
    ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j : ℕ, ω ∈ goodAt I.G j ∧
      LinearMap.range (labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVecLin =
        Submodule.span ℝ {(rows I.G j ω).1} ⊔ V₀ (I.relStab (lab ω))
          (LinearMap.range (I.relPl FI Fl i (secAtJ I.G j ω)).mulVecLin) := by
  have hm : ∀ j : ℕ, Measurable fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y := fun j =>
    measurable_aSL j
  have h1 := ae_all_iff.2 fun j => ae_of_ae_map (hm j).aemeasurable (hpt j)
  have h2 : ∀ᵐ ω ∂ν, ∀ j : ℕ, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
      PlaqueAtlasT.hitReg (atl D Wf) j := ae_all_iff.2 fun j => by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (PlaqueAtlasT.earlyPt_mem_ae (atl D Wf) ν hνM hνC j)] with ω h using not_not.1 h
  filter_upwards [h1, h2, label_at_visit h₀ hE] with ω k1 k2 k3 hω j
  have hgd : ω ∈ goodAt I.G j := ((atl D Wf).earlyPt_mem_iff j ω).1 (k2 j).2
  refine ⟨hgd, ?_⟩
  have hst : I.relStab (lab (SL2.aSL (-(j : ℝ)) • ω)) = I.relStab (lab ω) := by
    rw [k3 j, bwd, FlagFlow.relStab_map_aSL]
  have hpr : I.G.pr (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) = SL2.aSL (-(j : ℝ)) • ω :=
    I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 hgd.1)
  have h4 := k1 j (by rw [hst]; exact hSs _ hω) _ hpr hgd.2
  have h5 := range_coneV_codeOf D Wf hgd.2 (hd _ _) (Sat14Com.earlyPt_code (Wf := Wf) D hgd)
  rw [hpr, h4, hst] at h5
  have hcm : (atl D Wf).cmp (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 ∈ I.G.completeC := (k2 j).2
  refine Eq.trans ?_ h5
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨WithLp.toLp 2 u, (labFrame_mulVec I.G (atl D Wf) hcm u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨WithLp.ofLp u, labFrame_mulVec I.G (atl D Wf) hcm (WithLp.ofLp u)⟩

end Frame

section Pos

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}
  {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

/-- **the canonical planes of a positive stage carry the facts of the stage** -/
theorem stagePl_pos {s ℓ : ℕ} (hp : 1 + s + ℓ ≤ I.G.V.dV - 1)
    (D : AtlasData I.G lab (stgPlane I7 GD FI Fl ν lab s ℓ) (1 + s + ℓ))
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (hFl : ∀ k hk, Measurable (Fl k hk))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) (hℓ : ℓ ≤ (I.G.V.N - 2) / 2)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hsec : ∀ η ∈ S, I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η) :
    StagePl FI Fl ℓ vPos D Wf ν S where
  frame := frame_of_point D Wf h₀ hE hνM hνC vPos hSs
    (fun η b => finrank_stgPlane I7 GD FI ν s ℓ hp η b)
    (ae_stgProj_point I7 GD FI ν hFl hU hE Kc Γm Γp hRd hgap hRν hνC hℓ)
  moves := by
    refine ae_planeMoves_of D Wf hU h₀ hE hνM hνC hRd hgap hRν hℓ vPos ?_ hSm ?_
    · intro γ T R hT
      rw [vPos, vPos, Submodule.map_sup]
      congr 1
      refine le_antisymm (fun v hv => ⟨v, hv, I.G.ρ_K γ v (hT hv)⟩) ?_
      rintro _ ⟨v, hv, rfl⟩
      show I.G.ρ γ v ∈ T
      rw [I.G.ρ_K γ v (hT hv)]; exact hv
    · have hP : ∀ᵐ ζ ∂ν, ∀ j : ℕ, Module.finrank ℝ (I.relStab (bwd j (lab ζ))) = s →
          ∀ᵐ x ∂(bwd j (lab ζ)), ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC →
            (stgPlane I7 GD FI Fl ν lab s ℓ (lab x) (I.G.comp q)).map (I.G.secι (I.G.comp q)) =
              I.relStab (lab x) ⊔ LinearMap.range (I.relPl FI Fl ℓ q).mulVecLin := by
        filter_upwards [ae_visit_of_ae hU h₀ hE (ae_stgProj_point I7 GD FI ν hFl hU hE Kc Γm Γp hRd
          hgap hRν hνC (s := s) hℓ), ae_self_visit hU h₀ hE] with z h1 h2 j hs
        filter_upwards [h1 j, (h2 j).2] with x h3 h4
        exact h3 (by rw [h4]; exact hs)
      filter_upwards [hP, ae_self_visit hU h₀ hE] with z h1 h2 hz j
      have hs : Module.finrank ℝ (I.relStab (bwd j (lab z))) = s := by
        rw [bwd, FlagFlow.relStab_map_aSL]; exact hSs _ hz
      have := (h2 j).1
      filter_upwards [I.ae_lift_of_ae (bwd j (lab z)) (((h1 j hs).and (h2 j).2).mono
        fun x hx p hp => hp ▸ hx)] with q hq hc
      obtain ⟨h3, h4⟩ := hq
      have h5 := h3 q rfl hc
      rw [h4] at h5
      exact ⟨finrank_stgPlane I7 GD FI ν s ℓ hp _ _, h5⟩
  facts := by
    filter_upwards [ae_labFacts_stgPlane I7 GD hFl hU h₀ hE hRd hgap hRν hνC (s := s) hℓ hp]
      with ζ h1 hζ
    exact h1 (hsec _ hζ) (hSs _ hζ)

end Pos

section Neg

theorem bind_mixEarlier {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    (h : ∀ i : ℕ, (ν.map fun y => SL2.aSL (-(i : ℝ)) • y) =
      (ν.map fun y => SL2.aSL (-(i : ℝ)) • y).bind lab) :
    mixEarlier ν = (mixEarlier ν).bind lab := by
  ext E hE
  rw [Measure.bind_apply hE hlab.aemeasurable, mixEarlier, Measure.sum_apply _ hE,
    lintegral_sum_measure]
  refine tsum_congr fun j => ?_
  rw [smul_apply, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
  conv_lhs => rw [h j, Measure.bind_apply hE hlab.aemeasurable]

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}

/-- **the canonical projection field reads the frame of `(ℝy + Ê_k)^⊥`** at almost every center of
almost every label (the first half of the proof of `CanonPlanes.ae_secPlane_PnegSec`) -/
theorem ae_PnegSec_eq (hFl : ∀ k hk, Measurable (Fl k hk))
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    (hbind : ν = ν.bind lab)
    (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcomplν : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {k : ℕ} (hkn : k ≤ (I.G.V.N - 2) / 2) :
    ∀ᵐ z ∂ν, ∀ᵐ p ∂(I.G.lift (lab z)), I.G.comp p ∈ I.G.completeC →
      PnegSec I7 GD FI Fl ν k (lab z, I.G.comp p) = ptWneg FI Fl (I.dwn k + 1) k p := by
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have hdV := I.dV_eq
  obtain ⟨G, hGm, hG0, hG⟩ := exists_goodSet FI Fl Kc Γm Γp ν hRν hcomplν
  have hWs : ∀ q ∈ G,
      LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k q).mulVecLin =
        I.omegaPerp (LinearMap.range (I.relPl FI Fl k q).mulVecLin) ∧
        0 < gramDet (I.WnegF FI Fl (I.dwn k + 1) k q) := fun q hq => by
    have := I.two_le_N q
    exact I.WnegF_spec FI Fl (by omega) (by unfold dwn; omega) (hG q hq).1.1.1
  have hmix : ∀ E, MeasurableSet E → ν E = ∫⁻ z, lab z E ∂ν := fun E hE => by
    conv_lhs => rw [hbind]
    exact Measure.bind_apply hE hlab.aemeasurable
  have hread := ae_cnProjν_eq I7 GD hlab hmix (measurable_ptWneg FI Fl hFl (I.dwn k + 1) k)
    hGm hG0 (fun q hq q' hq' hcn => by
      refine projI_eq_of_range_eq (hWs q hq).2.ne' (hWs q' hq').2.ne' ?_
      rw [(hWs q hq).1, (hWs q' hq').1,
        range_relPl_eq_of_cn hRd hgap (i := k) hkn (hG q hq).1 (hG q' hq').1 hcn])
    (fun q hq => isOrthProj_projI (hWs q hq).2.ne')
  filter_upwards [hread] with z hrz
  filter_upwards [hrz] with p hp hc
  rw [PnegSec, onComp_comp _ _ hc]
  exact hp

variable (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

/-- **the canonical stage plane** `(ℝy + Ê_k)^⊥ ∩ y^⊥` of the component `b` at the negative stage
`k`, in section coordinates, for the law of the labels at all times (tex 2492–2499) -/
noncomputable def stgPlaneN (k p : ℕ) : Measure (unitAreaLocus A) → I.G.Cmp →
    Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ) :=
  secPlane p (PnegSec I7 GD FI Fl (mixEarlier ν) k)

omit [IsProbabilityMeasure ν] in
theorem finrank_stgPlaneN {k p : ℕ} (hp : p ≤ I.G.V.dV - 1) (η : Measure (unitAreaLocus A))
    (b : I.G.Cmp) : Module.finrank ℝ (stgPlaneN I7 GD FI Fl ν k p η b) = p := by
  have hli : LinearIndependent ℝ (secFr p b (PnegSec I7 GD FI Fl (mixEarlier ν) k (η, b))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := congrArg (fun v => secFr p b (PnegSec I7 GD FI Fl (mixEarlier ν) k (η, b)) i ⬝ᵥ v)
      hc
    simpa [dotProduct_sum, dotProduct_smul, secFr, onFr_orth hp] using h1
  rw [stgPlaneN, secPlane, finrank_span_eq_card hli, Fintype.card_fin]

/-- **the plaque atlas of a negative stage** (Definition 8.1; tex 2885–2890, 2936–2956),
constructed: the frame is Borel and exact.  Data: an incomplete component `b₀` and the side `L` of
the cubes -/
noncomputable def stageAtlasN (hFl : ∀ k hk, Measurable (Fl k hk)) (hlab : Measurable lab)
    {k p : ℕ} (hp : p ≤ I.G.V.dV - 1) (b₀ : I.G.Cmp) (hb₀ : b₀ ∉ I.G.completeC) (L : ℝ)
    (hL : 0 < L) : AtlasData I.G lab (stgPlaneN I7 GD FI Fl ν k p) p :=
  GD.atlasData b₀ hb₀ (labelCode_unitAreaLocus (g := g) (κ := κ)) hlab
    (haveI := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
     stageFrameSec GD p hp _ (measurable_PnegSec I7 GD FI Fl hFl (mixEarlier ν) k)) L hL

variable {FI Fl ν}

section Facts

variable (hFl : ∀ k hk, Measurable (Fl k hk))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)

include hFl hU hE hRd hgap hRν hνC

/-- **the planes of the atlas are the stage planes `gWneg` at every visit** -/
theorem ae_stgPlaneN_eq_gWneg {k p : ℕ} (hp : p = I.G.V.dV - (k + 1))
    (hkn : k ≤ (I.G.V.N - 2) / 2) (j : ℕ) :
    ∀ᵐ z ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y), ∀ᵐ q ∂(I.G.lift (lab z)),
      I.G.comp q ∈ I.G.completeC → stgPlaneN I7 GD FI Fl ν k p (lab z) (I.G.comp q) =
        I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k (lab z) (I.G.comp q) := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hbind : ∀ i : ℕ, (ν.map fun y => SL2.aSL (-(i : ℝ)) • y) =
      (ν.map fun y => SL2.aSL (-(i : ℝ)) • y).bind lab := fun i => by
    have : IsProbabilityMeasure (ν.map fun y : unitAreaLocus A => SL2.aSL (-(i : ℝ)) • y) :=
      ⟨by rw [Measure.map_apply (continuous_const_smul _).measurable MeasurableSet.univ,
        preimage_univ, measure_univ]⟩
    exact (labelData_of_isLabelling _ (fun s => BackwardMoments.map_uSL_bwd ν hU i s) lab
      (hE i)).bind
  have h := ae_secPlane_PnegSec I7 GD FI Fl hFl Kc Γm Γp hRd hgap (ν := mixEarlier ν) (hE 0).1
    (bind_mixEarlier (hE 0).1 hbind)
    (ae_mixEarlier_iff.2 fun i => (hE i).2.mono fun z hz => by have := hz.1; exact prob_le_one)
    (ae_mixEarlier_iff.2 hRν) (ae_mixEarlier_iff.2 fun i => ae_complete_earlier ν hνC i) hkn
  have h1 := ae_mixEarlier_iff.1 h j
  filter_upwards [h1] with z hz
  filter_upwards [hz] with q hq hc
  have e : p = I.dwn k + 1 := by
    have h2 := I.two_le_N q
    have h3 := I.dV_eq
    unfold dwn; omega
  subst e
  exact hq hc

/-- **what holds at almost every point of every earlier law** (tex 2492–2499, Lemma 5.7) -/
theorem ae_stgProjN_point {k p : ℕ} (hp : p = I.G.V.dV - (k + 1)) (hkn : k ≤ (I.G.V.N - 2) / 2)
    (j : ℕ) :
    ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y), ∀ q : I.G.Mt, I.G.pr q = x →
      I.G.comp q ∈ I.G.completeC →
        (stgPlaneN I7 GD FI Fl ν k p (lab x) (I.G.comp q)).map (I.G.secι (I.G.comp q)) =
          I.omegaPerp (LinearMap.range (I.relPl FI Fl k q).mulVecLin) := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have hprob : ∀ i : ℕ, IsProbabilityMeasure
      (ν.map fun y : unitAreaLocus A => SL2.aSL (-(i : ℝ)) • y) := fun i =>
    ⟨by rw [Measure.map_apply (continuous_const_smul _).measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hLD : ∀ i : ℕ, LabelData (ν.map fun y => SL2.aSL (-(i : ℝ)) • y) lab := fun i =>
    labelData_of_isLabelling _ (fun s => BackwardMoments.map_uSL_bwd ν hU i s) lab (hE i)
  have hlab : Measurable lab := (hE 0).1
  have h := ae_mixEarlier_iff.1 (ae_PnegSec_eq I7 GD FI Fl hFl hRd hgap (ν := mixEarlier ν) hlab
    (bind_mixEarlier hlab fun i => (hLD i).bind) (ae_mixEarlier_iff.2 hRν)
    (ae_mixEarlier_iff.2 fun i => ae_complete_earlier ν hνC i) hkn) j
  set B : Set I.G.Mt := {q | I.G.comp q ∈ I.G.completeC ∧
    PnegSec I7 GD FI Fl (mixEarlier ν) k (lab (I.G.pr q), I.G.comp q) ≠
      ptWneg FI Fl (I.dwn k + 1) k q} with hBdef
  have hBm : MeasurableSet B := by
    have h1 : Measurable fun q : I.G.Mt => PnegSec I7 GD FI Fl (mixEarlier ν) k
        (lab (I.G.pr q), I.G.comp q) :=
      (measurable_PnegSec I7 GD FI Fl hFl (mixEarlier ν) k).comp
        ((hlab.comp I.G.pr_cont.measurable).prodMk I.G.measurable_comp)
    exact (I.G.measurable_comp I.G.measurableSet_completeC).inter
      (measurableSet_eq_fun h1 (measurable_ptWneg FI Fl hFl _ _)).compl
  have hB0 := ae_notMem_of_lift I7 (hLD j) (Pr := fun _ => True) hBm (by
    filter_upwards [h, (hLD j).atom] with z hz hat _
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hz, I.ae_lift_of_ae (lab z) (hat.mono fun x hx p hp => hp ▸ hx)]
      with p hp1 hp2 hpB
    refine hpB.2 ?_
    rw [hp2]
    exact hp1 hpB.1)
  filter_upwards [hB0, hRν j] with x hx1 hx3 q hq hqC
  have hg57 : I.Good57 FI Fl Kc Γm Γp q := hx3.2 q hq
  have hgood : I.G.pr q ∈ I.G.good := hg57.1.1
  have h2N := I.two_le_N q
  have hdV := I.dV_eq
  have e : p = I.dwn k + 1 := by unfold dwn; omega
  subst e
  have he : PnegSec I7 GD FI Fl (mixEarlier ν) k (lab x, I.G.comp q) =
      projOf (I.WnegF FI Fl (I.dwn k + 1) k q) := by
    by_contra hne
    refine hx1 trivial q hq ⟨hqC, ?_⟩
    rw [hq]; exact hne
  have hsW : LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k q).mulVecLin =
      I.omegaPerp (LinearMap.range (I.relPl FI Fl k q).mulVecLin) ∧
        0 < gramDet (I.WnegF FI Fl (I.dwn k + 1) k q) :=
    I.WnegF_spec FI Fl (by omega) (by unfold dwn; omega) hgood
  obtain ⟨hr, hpos⟩ := hsW
  have hmem := projOf_mem hpos
  have hy : ∀ v ∈ I.omegaPerp (LinearMap.range (I.relPl FI Fl k q).mulVecLin),
      I.G.V.Ωf v (I.G.secY (I.G.comp q)) = 0 := by
    intro v hv
    rw [secY_comp hqC]
    exact hv _ (dev_mem_relPl k q)
  have hsp : stgPlaneN I7 GD FI Fl ν k (I.dwn k + 1) (lab x) (I.G.comp q) =
      (I.omegaPerp (LinearMap.range (I.relPl FI Fl k q).mulVecLin)).comap
        (I.G.secι (I.G.comp q)) := by
    rw [stgPlaneN, secPlane, he, span_secFr hqC hmem.1 hmem.2
      (by rw [range_projOf hpos, hr]; exact hy), range_projOf hpos, hr]
  rw [hsp, Submodule.map_comap_eq]
  refine inf_eq_right.2 fun v hv => ⟨I.G.secCoord (I.G.comp q) v, ?_⟩
  exact I.G.secι_secCoord hqC (hy v hv)

/-- **the canonical planes of a negative stage carry the facts of the stage** -/
theorem stagePl_neg {k p : ℕ} (hp : p = I.G.V.dV - (k + 1))
    (D : AtlasData I.G lab (stgPlaneN I7 GD FI Fl ν k p) p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (h₀ : IsLabelling ν lab)
    (hνM : ν (μ.support)ᶜ = 0) (hkn : k ≤ (I.G.V.N - 2) / 2) {s : ℕ}
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hsec : ∀ η ∈ S, I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η) :
    StagePl FI Fl k vNeg D Wf ν S where
  frame := frame_of_point D Wf h₀ hE hνM hνC vNeg hSs
    (fun η b => finrank_stgPlaneN I7 GD FI Fl ν (by omega) η b)
    (fun j => (ae_stgProjN_point I7 GD hFl hU hE hRd hgap hRν hνC hp hkn j).mono
      fun _ h _ => h)
  moves := by
    refine ae_planeMoves_of D Wf hU h₀ hE hνM hνC hRd hgap hRν hkn vNeg ?_ hSm ?_
    · intro γ T R _
      exact (Top34.map_omegaPerp γ R).symm
    · filter_upwards [ae_visit_of_ae hU h₀ hE (ae_stgProjN_point I7 GD hFl hU hE hRd hgap hRν hνC
        hp hkn), ae_self_visit hU h₀ hE] with z h1 h2 hz j
      have := (h2 j).1
      filter_upwards [I.ae_lift_of_ae (bwd j (lab z)) (((h1 j).and (h2 j).2).mono
        fun x hx p hp => hp ▸ hx)] with q hq hc
      obtain ⟨h3, h4⟩ := hq
      have h5 := h3 q rfl hc
      rw [h4] at h5
      exact ⟨finrank_stgPlaneN I7 GD FI Fl ν (by omega) _ _, h5⟩
  facts := by
    have h1 : ∀ᵐ ζ ∂ν, ∀ j : ℕ, _ := ae_all_iff.2 fun j =>
      ae_of_ae_map (measurable_aSL j).aemeasurable
        (ae_stgPlaneN_eq_gWneg I7 GD hFl hU hE hRd hgap hRν hνC hp hkn j)
    filter_upwards [h1, label_at_visit h₀ hE, ae_labFacts_gWneg I7 hU h₀ hE hRd hgap hRν hkn]
      with ζ h2 h3 h4 hζ j
    obtain ⟨a1, a2, a3, -⟩ := h4 (hsec _ hζ) j
    have h5 := h2 j
    rw [h3 j] at h5
    exact ⟨a1, a2, secAt_congr I7 h5 a3, fun β κ' _ _ => Eventually.of_forall fun b _ _ =>
      finrank_stgPlaneN I7 GD FI Fl ν (by omega) _ b⟩

end Facts

end Neg

end Sat17Disc
end RationalBilliards
