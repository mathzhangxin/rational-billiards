/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.TerminalPairsLimitStatements
import RationalBilliards.Sec08_Matching.RayLawAtLifts

/-!
# The scales of the terminal rays: `(8.scales)`, tex 3382–3396

* `SrcPt`: what is used of a source `ω` of the stage (it holds almost everywhere);
* **`scale_law`**: for two sources with one plaque label `a` at the visit `j` the rays
  `𝒟_γ⁻¹ Θ` are equal: "the two earlier enlarged rays after applying `(h,t,z) ↦ (h, e^m t, e^j z)`
  … These rays … are functions of `V_j`" (tex 3366–3375).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat17Disc

open Dynamics Moduli Thm18 Thm18.StratumInputs Meas77 StageForecastV3 StageChartsV2 WitnessLimits
open Thm18.CanonData Thm18.GeomCoords Thm18.Stage717 Thm18.MixedLine SheetInputs Sat10Geom
  Sat8Limit StratumCharts StageTestsV4 StageCodingV3 Sat8Depth Sat13Disc

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

section Dil

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

omit [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q] in
/-- the dilations compose -/
lemma dG_mul {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a * b = c) :
    (dG a ha : GPar Q) * dG b hb = dG c hc := by
  subst h
  refine Subtype.ext ?_
  show gMul (0, a, 0, 0) (0, b, 0, 0) = (0, a * b, 0, 0)
  simp [gMul]

end Dil

variable {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
  {Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞}
  {lc : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
  {FI : FlatInputs I.G} {r : ℕ}
  {Fg : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI r}
  {Fk : Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI (r + 1)}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}

/-- **what the scales use of a source `ω`** (all conull, tex 3687–3689; at almost every source): a
complete visit at every time; the transport of the rays (`DeckAt`); the planes of the visits are
transported, and at time `0` the plane is `ℝx + W` with the frame `(y, A)` of `W`; `π e ⊥ G_Y` and
`Ω(π e, v_Y) ≠ 0` (`F_Y/G_Y` is dual to `W⁺/(W + Q)`); `K ⊂ W + Q` -/
structure SrcPt (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (lc : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt)
    (DL : FlagLabelIn I FI Fg Fk P Kr) (ω : unitAreaLocus A) : Prop where
  hgood : ω ∈ I.G.good
  hat : ∀ j, ω ∈ goodAt I.G j
  hH : ∀ j, ω ∈ DL.H j
  deck : DeckAt Pf Pc.D lab φ lc (I.G.sec ω)
  moves : ω ∈ PlaneMoves I.G P
  plane : LinearMap.range (labFrame I.G P (PlaqueAtlasT.earlyPt P 0 ω).1).mulVecLin =
    Submodule.span ℝ {(I.G.dev (I.G.sec ω)).1} ⊔
      LinearMap.range (Mw (Pc.D (lab ω)) (Z0 I (I.G.sec ω))).mulVecLin
  eG : ∀ u ∈ DL.Gp (PlaqueAtlasT.earlyPt P 0 ω).1,
    I.G.V.absP (eT I Pc lab ω) ⬝ᵥ (I.G.V.J *ᵥ u) = 0
  pair : pairE I FI Fg Fk Pc lab ω ≠ 0
  KQ : I.G.V.K ≤ LinearMap.range (Mw (Pc.D (lab ω)) (Z0 I (I.G.sec ω))).mulVecLin ⊔
    LinearMap.range (Pc.D (lab ω)).ιQ.mulVecLin

lemma flatRep_zero {ω : unitAreaLocus A} (hω : ω ∈ I.G.good) :
    flatRep I FI Fg Fk 0 ω = flatRep₀ I FI Fg Fk ω := by
  have h : I.G.deckElt (SL2.aSL (-((0 : ℕ) : ℝ))) ω = 1 :=
    I.G.deckElt_unique hω (by simp [SL2.aSL_zero])
  rw [flatRep, h, inv_one, I.G.ρabs_one, one_mulVec, flatRep₀]

/-- the deck element of the marked lift at the visit `j` -/
lemma sec_visit {ω : unitAreaLocus A} (hω : ω ∈ I.G.good) (j : ℕ) :
    SL2.aSL (j : ℝ) • I.G.deckElt (SL2.aSL (-(j : ℝ))) ω • I.G.sec (SL2.aSL (-(j : ℝ)) • ω) =
      I.G.sec ω := by
  rw [I.G.deckElt_spec _ hω, smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]

lemma gint_eq {ω : unitAreaLocus A} (hω : ω ∈ I.G.good) (j : ℕ) :
    γint I.G 0 (0 + j) ω = (I.G.deckElt (SL2.aSL (-(j : ℝ))) ω)⁻¹ := by
  have h1 : SL2.aSL (-(((0 + j : ℕ)) : ℝ)) • ω = SL2.aSL (-(j : ℝ)) • ω := by rw [zero_add]
  have e : ((0 + j : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = j := by simp
  rw [γint, h1, e]
  refine I.G.deckElt_unique ((I.G.smul_mem_good_iff _ _).2 hω) ?_
  have h2 := sec_visit hω j
  have h3 : SL2.aSL (j : ℝ) • SL2.aSL (-(j : ℝ)) • ω = ω := by
    rw [smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  rw [h3, inv_smul_eq_iff, I.G.deck_comm, h2]

set_option maxHeartbeats 1600000 in
/-- **the scale law** (tex 3366–3396): the rays `𝒟_γ⁻¹ Θ` of two sources with one plaque label at
the visit `j` are equal -/
theorem scale_law (I7 : Sec7Inputs I.G) (hdeck : I.G.DeckPermutesComponents)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1) (DL : FlagLabelIn I FI Fg Fk P Kr)
    (hbg : ∀ ω, Cover.FlatBundle.piB FI r (Fg ω).1 = ω)
    (hbk : ∀ ω, Cover.FlatBundle.piB FI (r + 1) (Fk ω).1 = ω)
    {ω₁ ω₂ : unitAreaLocus A} (h₁ : SrcPt Pf Pc lab φ lc DL ω₁) (h₂ : SrcPt Pf Pc lab φ lc DL ω₂)
    (hl : lab ω₂ = lab ω₁) {j : ℕ}
    (ha : (PlaqueAtlasT.earlyPt P j ω₂).1 = (PlaqueAtlasT.earlyPt P j ω₁).1) (mm : ℤ) :
    ∃ (g₁ : gam I FI Fg Fk Pc lab mm j ω₁ (DL.ln (PlaqueAtlasT.earlyPt P j ω₁).1) ≠ 0)
      (g₂ : gam I FI Fg Fk Pc lab mm j ω₂ (DL.ln (PlaqueAtlasT.earlyPt P j ω₂).1) ≠ 0),
      (dG _ g₂ : GPar (Fin dq → ℝ))⁻¹ • ray (Th Pf Pc.D lab φ lc (I.G.sec ω₂)) =
        (dG _ g₁ : GPar (Fin dq → ℝ))⁻¹ • ray (Th Pf Pc.D lab φ lc (I.G.sec ω₁)) := by
  set a := (PlaqueAtlasT.earlyPt P j ω₁).1 with had
  set q₁ := I.G.sec ω₁ with hq₁
  set q₂ := I.G.sec ω₂ with hq₂
  have hp₁ : I.G.pr q₁ = ω₁ := I.G.pr_sec _ h₁.hgood.2
  have hp₂ : I.G.pr q₂ = ω₂ := I.G.pr_sec _ h₂.hgood.2
  set γ₁ := I.G.deckElt (SL2.aSL (-(j : ℝ))) ω₁ with hγ₁
  set γ₂ := I.G.deckElt (SL2.aSL (-(j : ℝ))) ω₂ with hγ₂
  set z₁ := I.G.sec (SL2.aSL (-(j : ℝ)) • ω₁) with hz₁
  set z₂ := I.G.sec (SL2.aSL (-(j : ℝ)) • ω₂) with hz₂
  have e₁ : SL2.aSL (j : ℝ) • γ₁ • z₁ = q₁ := sec_visit h₁.hgood j
  have e₂ : SL2.aSL (j : ℝ) • γ₂ • z₂ = q₂ := sec_visit h₂.hgood j
  -- the two early points lie on one plaque
  have pl₁ : P.plaqueEv (a.2, (PlaqueAtlasT.earlyPt P j ω₁).2) = z₁ := P.plaqueEv_earlyPt (h₁.hat j)
  have pl₂ : P.plaqueEv (a.2, (PlaqueAtlasT.earlyPt P j ω₂).2) = z₂ := by
    rw [← ha]; exact P.plaqueEv_earlyPt (h₂.hat j)
  have hcmp : P.cmp a.2 ∈ I.G.completeC :=
    ((PlaqueAtlasT.earlyPt_mem_iff P j ω₁).2 ((P.earlyPt_mem_iff j ω₁).2 (h₁.hat j))).2
  have hcz : I.G.comp z₁ = I.G.comp z₂ := by
    rw [← pl₁, ← pl₂, P.comp_plaqueEv (y := (a.2, _)) hcmp, P.comp_plaqueEv (y := (a.2, _)) hcmp]
  set δ := γ₂ * γ₁⁻¹ with hδ
  have e₃ : δ • q₁ = SL2.aSL (j : ℝ) • γ₂ • z₁ := by
    rw [← e₁, I.G.deck_comm, hδ, mul_smul, inv_smul_smul]
  have hcq : I.G.comp q₂ = I.G.comp (δ • q₁) := by
    rw [e₃, ← e₂]
    exact comp_smul_eq (hdeck γ₂ _ _ hcz.symm) _
  -- the difference of the first rows lies in `W`
  set D := Pc.D (lab ω₁) with hD
  have hD2 : Pc.D (lab ω₂) = D := by rw [hl]
  have n₂ : NFrame D q₂ := by
    have := (h₂.deck.ok 1).frame.1
    rw [one_smul, ← hq₂, hp₂, hD2] at this; exact this
  have hy : (I.G.dev (δ • q₁)).2 = (I.G.dev q₂).2 := I.G.comp_fiber _ _ hcq.symm
  have hcZ : I.G.comp (Z0 I (δ • q₁)) = I.G.comp (Z0 I q₂) := by
    simp only [Z0, nrm, hy]; exact comp_smul_eq hcq.symm _
  have hMw : Mw D (Z0 I (δ • q₁)) = Mw D (Z0 I q₂) := Mw_eq_of_comp D hcZ
  have hyMw : ∀ u, I.G.V.Ωf (Mw D (Z0 I q₂) *ᵥ u) (I.G.dev q₂).2 = 0 := fun u => by
    have h1 := n₂.perp_Mw0 u
    rw [dev_Z0, map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Real.exp_pos _).ne'
  have hrange : ∀ c, I.G.ρ γ₂ (labFrame I.G P a *ᵥ c) ∈
      Submodule.span ℝ {(I.G.dev q₂).1} ⊔ LinearMap.range (Mw D (Z0 I q₂)).mulVecLin := fun c => by
    have h1 := h₂.moves 0 j
    rw [gint_eq h₂.hgood j, ← hγ₂, zero_add, ha, h₂.plane, hD2, ← hq₂] at h1
    have h2 : labFrame I.G P a *ᵥ c ∈
        LinearMap.range (labFrame I.G P a).mulVecLin := ⟨c, rfl⟩
    rw [h1] at h2
    obtain ⟨w, hw, he⟩ := h2
    have h3 : I.G.ρ γ₂ (I.G.ρ γ₂⁻¹ w) = w := by simp
    rw [← he]
    show I.G.ρ γ₂ (I.G.ρ γ₂⁻¹ w) ∈ _
    rw [h3]; exact hw
  obtain ⟨u, hu⟩ : ∃ u, (I.G.dev q₂).1 - (I.G.dev (δ • q₁)).1 = Mw D (Z0 I q₂) *ᵥ u := by
    have h1 : (I.G.dev q₂).1 - (I.G.dev (δ • q₁)).1 ∈
        Submodule.span ℝ {(I.G.dev q₂).1} ⊔ LinearMap.range (Mw D (Z0 I q₂)).mulVecLin := by
      have d2 : (I.G.dev q₂).1 = Real.exp j • I.G.ρ γ₂ (I.G.dev z₂).1 := by
        rw [← e₂, I.G.dev_aSL, I.G.dev_deck]
      have d1 : (I.G.dev (δ • q₁)).1 = Real.exp j • I.G.ρ γ₂ (I.G.dev z₁).1 := by
        rw [e₃, I.G.dev_aSL, I.G.dev_deck]
      have d3 : (I.G.dev q₂).1 - (I.G.dev (δ • q₁)).1 =
        Real.exp j • (I.G.ρ γ₂ (I.G.dev z₂).1 - I.G.ρ γ₂ (I.G.dev z₁).1) := by
        rw [d2, d1, smul_sub]
      rw [d3, ← pl₁, ← pl₂, ← labFrame_cons I.G P hcmp, ← labFrame_cons I.G P hcmp]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hrange _) (hrange _))
    obtain ⟨x, hx, w, ⟨u, rfl⟩, hxw⟩ := Submodule.mem_sup.1 h1
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have h2 : I.G.V.Ωf ((I.G.dev q₂).1 - (I.G.dev (δ • q₁)).1) (I.G.dev q₂).2 = 0 := by
      rw [map_sub, LinearMap.sub_apply, I.G.dev_area, ← hy, I.G.dev_area, sub_self]
    rw [← hxw, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, I.G.dev_area,
      mulVecLin_apply, hyMw, smul_eq_mul, mul_one, add_zero] at h2
    exact ⟨u, by rw [← hxw, h2, zero_smul, zero_add]; rfl⟩
  -- the rays
  obtain ⟨s, hs, ue, hse, hray⟩ := h₁.deck.deck_ray I7 hdeck hφ hφ1 δ
  rw [← hq₁, hp₁, ← hD, hMw, D.const_e _ _ hcZ] at hse
  have hlδ : lab (I.G.pr (δ • q₁)) = lab ω₁ := by rw [I.G.pr_deck, hp₁]
  have hray2 : ray (Th Pf Pc.D lab φ lc q₂) = ray (Th Pf Pc.D lab φ lc (δ • q₁)) := by
    refine coset_ray I7 hPc hφ hφ1 (h₁.deck.ok δ) (by simpa using h₂.deck.ok 1) ?_ hcq (u := u) ?_
    · rw [hp₂, hl, hlδ]
    · rw [hlδ, ← hD, hMw]; exact hu
  -- the factor of the scalar direction
  set l := DL.ln a with hldef
  set f₁ := flatRep I FI Fg Fk j ω₁ with hf₁
  set f₂ := flatRep I FI Fg Fk j ω₂ with hf₂
  set v := I.G.ρabs γ₁⁻¹ *ᵥ I.G.V.absP (eT I Pc lab ω₁) with hv
  have hf0 : ∀ {ω : unitAreaLocus A}, ω ∈ I.G.good → flatRep I FI Fg Fk j ω =
      I.G.ρabs (I.G.deckElt (SL2.aSL (-(j : ℝ))) ω)⁻¹ *ᵥ flatRep I FI Fg Fk 0 ω := fun hω => by
    rw [flatRep_zero hω]; rfl
  have hinv : ∀ (γ : I.G.Γ) (w : Fin I.G.V.N → ℝ), I.G.ρabs γ *ᵥ (I.G.ρabs γ⁻¹ *ᵥ w) = w :=
    fun γ w => by rw [mulVec_mulVec, ← I.G.ρabs_mul, mul_inv_cancel, I.G.ρabs_one, one_mulVec]
  have hG : ∀ w ∈ DL.Gp a, v ⬝ᵥ (I.G.V.J *ᵥ w) = 0 := fun w hw => by
    have h1 := DL.hTG j 0 ω₁ (h₁.hH 0) (h₁.hH j) w hw
    have h2 : flatTr I.G j 0 ω₁ = I.G.ρabs γ₁ := by
      have h3 := gint_eq h₁.hgood j
      rw [zero_add] at h3
      show I.G.ρabs (γint I.G 0 j ω₁)⁻¹ = _
      rw [h3, inv_inv]
    rw [h2] at h1
    have h3 := h₁.eG _ h1
    rw [dotProduct_comm, ← dotProduct_comm] at h3
    have h4 := symp_dot I.G γ₁ v (I.G.ρabs γ₁ *ᵥ w)
    rw [hv, hinv, h3] at h4
    have h5 : I.G.ρabs γ₁⁻¹ *ᵥ (I.G.ρabs γ₁ *ᵥ w) = w := by
      have := hinv γ₁⁻¹ w; rwa [inv_inv] at this
    rw [h5] at h4
    exact h4.symm
  have hdec : ∀ {ω : unitAreaLocus A}, ω ∈ DL.H j → (PlaqueAtlasT.earlyPt P j ω).1 = a →
      v ⬝ᵥ (I.G.V.J *ᵥ flatRep I FI Fg Fk j ω) =
        (l ⬝ᵥ flatRep I FI Fg Fk j ω) * (v ⬝ᵥ (I.G.V.J *ᵥ l)) := fun {ω} hω hωa => by
    have h1 := DL.hvF hbk j ω hω
    rw [hωa] at h1
    obtain ⟨w, hw, x, hx, he⟩ := Submodule.mem_sup.1 h1
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have h2 : l ⬝ᵥ w = 0 := by have := DL.hlnG j ω hω w (hωa ▸ hw); rwa [hωa] at this
    have h3 : l ⬝ᵥ l = 1 := by have := DL.hln1 j ω hω; rwa [hωa] at this
    rw [← he, mulVec_add, dotProduct_add, hG w hw, dotProduct_add, h2, mulVec_smul,
      dotProduct_smul, dotProduct_smul, h3]
    simp only [zero_add, smul_eq_mul, mul_one]
    rfl
  set c := v ⬝ᵥ (I.G.V.J *ᵥ l) with hc
  have hp1 : pairE I FI Fg Fk Pc lab ω₁ = (l ⬝ᵥ f₁) * c := by
    rw [← hdec (h₁.hH j) rfl, hf0 h₁.hgood, ← symp_dot, hv, hinv, pairE]
  have hF2 : ∀ u, I.G.V.absP (Mw D (Z0 I q₂) *ᵥ u) ⬝ᵥ (I.G.V.J *ᵥ flatRep I FI Fg Fk 0 ω₂) = 0 :=
    fun u => by
      have h1 : Mw D (Z0 I q₂) *ᵥ u ∈
          LinearMap.range (labFrame I.G P (PlaqueAtlasT.earlyPt P 0 ω₂).1).mulVecLin := by
        rw [h₂.plane, hD2]; exact Submodule.mem_sup_right ⟨u, rfl⟩
      obtain ⟨c', hc'⟩ := h1
      rw [← hc']
      exact (DL.hPF 0 ω₂ (h₂.hH 0) _).1 (DL.hvF hbk 0 ω₂ (h₂.hH 0)) c'
  have hp2 : s * pairE I FI Fg Fk Pc lab ω₂ = (l ⬝ᵥ f₂) * c := by
    rw [← hdec (h₂.hH j) ha, hf0 h₂.hgood, ← symp_dot, hv]
    have h1 := congrArg (fun w => I.G.V.absP w ⬝ᵥ (I.G.V.J *ᵥ flatRep I FI Fg Fk 0 ω₂)) hse
    simp only [map_add, map_smul, add_dotProduct, smul_dotProduct, hF2, add_zero, smul_eq_mul]
      at h1
    have h2 : I.G.V.absP (I.G.ρ δ (D.e (Z0 I q₁))) =
        I.G.ρabs γ₂ *ᵥ (I.G.ρabs γ₁⁻¹ *ᵥ I.G.V.absP (eT I Pc lab ω₁)) := by
      rw [I.G.absP_ρ, hδ, I.G.ρabs_mul, ← mulVec_mulVec]; rfl
    rw [h2] at h1
    rw [← hγ₂, h1, pairE, eT, hD2]
  have hE := (Real.exp_pos ((j : ℝ) - mm)).ne'
  have hc0 : c ≠ 0 := fun h => h₁.pair (by rw [hp1, h, mul_zero])
  have hs1 : l ⬝ᵥ f₁ ≠ 0 := fun h => h₁.pair (by rw [hp1, h, zero_mul])
  have hs2 : l ⬝ᵥ f₂ ≠ 0 := fun h => mul_ne_zero hs h₂.pair (by rw [hp2, h, zero_mul])
  have g₁ : gam I FI Fg Fk Pc lab mm j ω₁ l ≠ 0 := div_ne_zero (mul_ne_zero hE hs1) h₁.pair
  have g₂ : gam I FI Fg Fk Pc lab mm j ω₂ (DL.ln (PlaqueAtlasT.earlyPt P j ω₂).1) ≠ 0 := by
    rw [ha]; exact div_ne_zero (mul_ne_zero hE hs2) h₂.pair
  refine ⟨g₁, g₂, ?_⟩
  have hkey : s * gam I FI Fg Fk Pc lab mm j ω₁ l =
      gam I FI Fg Fk Pc lab mm j ω₂ (DL.ln (PlaqueAtlasT.earlyPt P j ω₂).1) := by
    rw [ha]
    have h3 : (l ⬝ᵥ f₁) / pairE I FI Fg Fk Pc lab ω₁ = c⁻¹ := by rw [hp1]; field_simp
    show s * (Real.exp ((j : ℝ) - mm) * (l ⬝ᵥ f₁) / pairE I FI Fg Fk Pc lab ω₁) =
      Real.exp ((j : ℝ) - mm) * (l ⬝ᵥ f₂) / pairE I FI Fg Fk Pc lab ω₂
    rw [mul_div_assoc, h3, eq_div_iff h₂.pair]
    calc _ = Real.exp ((j : ℝ) - mm) * (s * pairE I FI Fg Fk Pc lab ω₂) * c⁻¹ := by ring
      _ = _ := by rw [hp2, mul_assoc, mul_assoc, mul_inv_cancel₀ hc0, mul_one]
  rw [hray2, hray, inv_smul_eq_iff, smul_smul, ← dG_mul hs g₁ g₂ hkey, mul_assoc,
    mul_inv_cancel, mul_one]

end Sat17Disc
end RationalBilliards
