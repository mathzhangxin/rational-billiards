/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.PencilFamilies
import RationalBilliards.Sec11_Relative.SplitOnPlane

/-!
# The parameters of Lemma 11.5 and the rank on the relative stages

The nondegenerate parameters of the pencils at a visit (`ParPenA`), each of which reads as an
admissible frame and pencil (`Exc115InPenA.rd_adm`); on a relative stage with `S ≠ K` there is at
least one relative direction (`one_le_r_of_relStab_ne`); the canonical frames are measurable and
injective (`canonFrames_hPSm`, `canonFrames_hPSi`).
-/

open Matrix MeasureTheory Set
open scoped MatrixGroups

namespace RationalBilliards

/-! ## §1 Lemma 11.5 on the admissible frames of the center -/

section RRPenIn

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StratumRel RelDirections StageRelV6 StageRelV7
  MixedCase RelForecastTests RelFlat RelFlat.RelBundle RelCocyclePin CocyclePinS RelPins
  Pencils115
open scoped ENNReal

variable {g : ℕ} {mS : ℕ} {κ : Fin mS → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g mS)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **The inputs of Lemma 11.5 at one visit with the center-dependent family of pencils, asked
only on admissible frames.** In detail:
* `hr, hnP, hPSm, hPSi` are **parameters**, not fields: they are facts about the frame field `PS`
  and the cover, proved at the top level for `PS = canonFrames … n` (`RelRepair.canonFrames_hPSm`,
  `canonFrames_hPSi`: the canonical frames are measurable and injective at **every** point, not
  only a.e.; `hnP` is `rfl`), and `1 ≤ r` is the scope of Section 11.2 ("`n > 0` and
  `r = dim K > 0`", tex 4539);
* `hread` (D/G) is asked only for frames and pencils that are **admissible** at the center (`Adm`:
  `Ê_n(z) ⊆ span p₀ ⊆ Ê_n(z) + K`), not for every structural one: the parameter space of the visit
  is the reference set itself (`ParPenA`), so every parameter reads as an admissible triple
  (`rd_adm`), and the paper's walk starts only from "the planes of the wedges" of the pencils "with
  `v, w ∈ p₀ ∧ 𝓑`" (tex 4686–4697);
* `hCz` (G) likewise only on admissible choices. -/
structure Exc115InPenA {G : Cover (g := g) (κ := κ) μ} (RW : RelWalk G) (BL : BaseLaw RW)
    (Λ Dl η' : ℝ) (L m d : ℕ) {nP : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ) (hr : 1 ≤ G.V.r)
    (hnP : nP = (G.V.N - 2) / 2) (hPSm : Measurable PS)
    (hPSi : ∀ x, Function.Injective (PS x).mulVec) : Type 1 where
  ε : ℝ
  c₁ : ℝ
  C : ℝ
  c₄ : ℝ
  C₅ : ℝ
  hc₁ : 0 < c₁
  hC : 0 < C
  hc₄ : 0 < c₄
  hC₅ : 0 ≤ C₅
  hε : 0 < ε
  hε1 : ε * (L + 3) < (Dl - 1) / 2
  hε2 : ε * L < (2 - Dl) / 2
  hm : m0_115 (Λ := Λ) hc₁ hC hc₄ hC₅ hε hε1 hε2 ≤ m
  Z : Type
  [mZ : MeasurableSpace Z]
  ν : Measure Z
  [hν : IsProbabilityMeasure ν]
  T : Z → ℝ → Matrix (Fin d) (Fin d) ℝ
  T₁ : Z → ℝ → Matrix (Fin d) (Fin d) ℝ
  T₂ : Z → ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ
  act : SL(2, ℝ) → Z → Z
  hact : ∀ g h z, act (g * h) z = act g (act h z)
  Tr : SL(2, ℝ) → Z → Matrix (Fin d) (Fin d) ℝ
  hTr : ∀ g h z, Tr (g * h) z = Tr g (act h z) * Tr h z
  hT : ∀ z s, T z s = Tr (SL2.aSL ((L : ℝ) * m) * SL2.uSL s) z
  qS : ℕ
  Sc : Z → Matrix (Fin d) (Fin qS) ℝ
  Cθ : ℝ
  thrA : ℝ
  thrU : ℝ
  hthrA : 0 ≤ thrA
  hthrU : 0 ≤ thrU
  pz : Z → unitAreaLocus A
  hpz : Measurable pz
  hpzact : ∀ g z, pz (act g z) = g • pz z
  Jv : ℕ
  hJv : L * m ≤ Jv
  hνpin : ν.map pz = BL.ρ.map fun x => SL2.aSL (-(Jv : ℝ)) • x
  eV : Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2)
  hTrpin : ∀ g z, Tr g z = blk eV (G.relCocycle.M g (pz z))
  hTm : Measurable fun q : Z × ℝ => T q.1 q.2
  hT₁ : ∀ z b, T₁ z b = blk eV (G.relCocycle.M (SL2.aSL (m : ℝ) * SL2.uSL b) (pz z))
  e₁ : ℝ
  e₄ : ℝ
  he₁ : 0 ≤ e₁
  he₄ : 0 ≤ e₄
  H1 : ∀ σ : Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r), Measurable σ →
    (∀ z, Adm (hatFrame G.relCocycle (pz z) (PS (pz z))) (σ z)) →
    (unifShear.prod (ν.prod unifStep)) {p : ℝ × (Z × ℝ) |
    ¬ (c₁ * Real.exp (2 * ((Λ - 2 * ε) * m)) ≤
        gramDet (T₁ p.2.1 p.2.2 * augM eV (σ p.2.1).1) ∧
      ∀ x, eucl x ≤ C * Real.exp ((1 + ε) * m) * eucl (T₁ p.2.1 p.2.2 *ᵥ x))} ≤
      ENNReal.ofReal e₁
  N : ℕ
  hN : (N : ℝ) = (L - 1) * m
  hT₂ : ∀ z b t, T₂ z b t = blk eV (G.relCocycle.M (SL2.aSL N * SL2.uSL t)
    ((SL2.aSL (m : ℝ) * SL2.uSL b) • pz z))
  εg : ℝ
  hεg : 0 < εg
  ε' : ℝ
  Φ : (Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r)) → Z × ℝ → RW.Z
  hΦ : ∀ σ : Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r), Measurable σ →
    Measurable (Φ σ)
  Mb : ℕ
  hNMb : N ≤ Mb
  hbase : ∀ σ : Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r), Measurable σ →
    (∀ z, Adm (hatFrame G.relCocycle (pz z) (PS (pz z))) (σ z)) →
    ((ν.prod unifStep).map (Φ σ)).map (projW RW.FI _) =
      BL.ρ.map fun x => SL2.aSL (-(Mb : ℝ)) • x
  hread : ∀ (σ : Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r)) (z : Z) (b : ℝ),
    Adm (hatFrame G.relCocycle (pz z) (PS (pz z))) (σ z) →
    ∃ w : G.Mt × GrV G ((G.V.N - 2) / 2 + G.V.r),
      RelBundle.mk RW.FI _ w = (Φ σ (z, b)).1 ∧ planeInBR G w ∧ G.pr w.1 ∈ G.good ∧
      G.pr w.1 = (SL2.aSL (m : ℝ) * SL2.uSL b) • pz z ∧
      colSpan (G.relCocycle.M (SL2.aSL (m : ℝ) * SL2.uSL b) (pz z) *
        snocCol (σ z).1 ((σ z).2.1 + b • (σ z).2.2)) = readR G w
  ℓ : (Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r)) → ℝ × (Z × ℝ) → ℝ
  hℓ : ∀ σ : Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r), Measurable σ →
    Measurable (ℓ σ)
  C₀ : ℝ
  q : ℝ
  pm : ℝ
  hq : 0 < q
  hpm : 0 < pm
  Mm : ℝ≥0∞
  hmom : ∀ σ : Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r), Measurable σ →
    (∀ z, Adm (hatFrame G.relCocycle (pz z) (PS (pz z))) (σ z)) →
    ∫⁻ ω, ENNReal.ofReal (Real.exp (pm * ℓ σ ω)) ∂(unifShear.prod (ν.prod unifStep)) ≤ Mm
  hCz : ∀ σ : Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r),
    (∀ z, Adm (hatFrame G.relCocycle (pz z) (PS (pz z))) (σ z)) → ∀ ω : ℝ × (Z × ℝ),
    Real.log (RW.SI.Cz (proj RW.FI _ ((SL2.aSL N * SL2.uSL ω.1) • (Φ σ ω.2).1))) ≤
      Real.log C₀ + q * ℓ σ ω
  ee : ℝ
  hee : Mm / ENNReal.ofReal (Real.exp (pm * (ε' * N - Real.log C₀) / q)) ≤ ENNReal.ofReal ee
  hee0 : 0 ≤ ee
  hslack : Real.log c₄ + 2 * ((L - 1) * m * (Λ - ε)) ≤ 2 * ((L - 1) * m * (Λ - εg - ε'))
  H4 : ∀ σ : Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r), Measurable σ →
    (∀ z, Adm (hatFrame G.relCocycle (pz z) (PS (pz z))) (σ z)) →
    (unifShear.prod (ν.prod unifStep)) {p : ℝ × (Z × ℝ) |
    ¬ (Real.sqrt (gramDet (T₂ p.2.1 p.2.2 p.1 * T₁ p.2.1 p.2.2 *
        snocCol (augM eV (σ p.2.1).1) (embV eV (σ p.2.1).2.2)))
      ≤ C₅ * Real.exp ((Λ + ε) * (L * m)))} ≤ ENNReal.ofReal e₄
  hη' : 0 < η'

attribute [instance] Exc115InPenA.mZ Exc115InPenA.hν

end RRPenIn

section RRPenConv

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StratumRel RelDirections StageRelV6 StageRelV7
  MixedCase RelForecastTests RelFlat RelFlat.RelBundle RelCocyclePin CocyclePinS RelPins
  Pencils115
open scoped ENNReal

variable {g : ℕ} {mS : ℕ} {κ : Fin mS → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g mS)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW} {Λ Dl η' : ℝ}
  {L m d nP : ℕ} {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ}
  {hr : 1 ≤ G.V.r} {hnP : nP = (G.V.N - 2) / 2} {hPSm : Measurable PS}
  {hPSi : ∀ x, Function.Injective (PS x).mulVec}

/-- **the parameter space of the visit**: the nondegenerate raw parameters **in the reference
set** `SRef` (frames between those of `E₀` and `E₀ + K₀`); read at a center through `G_z`, each is
an admissible frame and pencil (`Exc115InPenA.rd_adm`), and every admissible one is read
(`Exc115InPenA.exists_param`) -/
abbrev ParPenA (G : Cover (g := g) (κ := κ) μ) (nP : ℕ) :=
  {p : ParPen G // p.1 ∈ SRef (G.V.N - 2) G.V.r nP (qP (G.V.N - 2) G.V.r)}

namespace Exc115InPenA

variable (EP : Exc115InPenA RW BL Λ Dl η' L m d PS hr hnP hPSm hPSi)
include EP

/-- the lifted frame `Ê_n` at a center -/
noncomputable def Eh (z : EP.Z) : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin nP) ℝ :=
  hatFrame G.relCocycle (EP.pz z) (PS (EP.pz z))

set_option linter.unusedSectionVars false in
lemma hk : nP + G.V.r ≤ G.V.N - 2 + G.V.r := by rw [hnP]; omega

set_option linter.unusedSectionVars false in
lemma hnB : nP ≤ G.V.N - 2 := by rw [hnP]; omega

set_option linter.unusedSectionVars false in
lemma hq1 : qP (G.V.N - 2) G.V.r + 1 = nP + G.V.r := by
  have := hr; rw [hnP]; unfold qP; omega

lemma hdim : qP (G.V.N - 2) G.V.r + 1 = (G.V.N - 2) / 2 + G.V.r := by
  have := EP.hq1; rwa [hnP] at this

lemma mrel_li (z : EP.Z) : LinearIndependent ℝ fun j i => Mrel (EP.Eh z) i j :=
  Mrel_linearIndependent (hatFrame_transv G.relCocycle (EP.pz z) (hPSi _))

/-- the reference frame at a center (`selG` of `[Ê_n(z) | K]`) -/
noncomputable def Gz : EP.Z → Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin (G.V.N - 2 + G.V.r)) ℝ :=
  selG EP.hk (fun z => Mrel (EP.Eh z)) EP.mrel_li

lemma Gz_det (z : EP.Z) : IsUnit (EP.Gz z).det := selG_det _ _ _ z

lemma Gz_E0 (z : EP.Z) : EP.Gz z * E0 (G.V.N - 2) G.V.r nP = EP.Eh z :=
  mul_E0 EP.hnB fun i _ h => selG_apply_lt _ _ _ z i h

lemma Gz_K0 (z : EP.Z) : EP.Gz z * K0 (G.V.N - 2) G.V.r nP = Kfr (G.V.N - 2) G.V.r :=
  mul_K0 EP.hnB fun i _ h => selG_apply_lt _ _ _ z i h

lemma measurable_Gz : Measurable EP.Gz :=
  measurable_selG _ (measurable_Mrel (measurable_hatFrame G EP.hpz hPSm)) _

/-- the frame and the pencil at the center `z` of a parameter -/
noncomputable def rd (z : EP.Z) (p : ParPenA G nP) :
    Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r) :=
  trip (EP.Gz z) p.1.1

lemma rd_struct (z : EP.Z) (p : ParPenA G nP) : Struct (EP.rd z p) :=
  trip_struct (EP.Gz_det z) p.1.2

/-- **every parameter reads as an admissible frame and pencil** -/
lemma rd_adm (z : EP.Z) (p : ParPenA G nP) : Adm (EP.Eh z) (EP.rd z p) :=
  trip_adm (EP.Gz_det z) (EP.Gz_E0 z) (EP.Gz_K0 z) p.1.2 p.2

lemma measurable_rd {Θ : EP.Z → ParPenA G nP} (hΘ : Measurable Θ) :
    Measurable fun z => EP.rd z (Θ z) :=
  measurable_trip EP.measurable_Gz EP.Gz_det
    (measurable_subtypeVal.comp (measurable_subtypeVal.comp hΘ)) fun z => (Θ z).1.2

lemma continuous_rd (z : EP.Z) : Continuous (EP.rd z) := by
  have h : Continuous fun p : ParPenA G nP =>
      (⟨(EP.Gz z, p.1.1), EP.Gz_det z, p.1.2⟩ : Dom (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r)) :=
    (continuous_const.prodMk (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  have h2 := continuous_trip.comp h
  simp only [Function.comp_def] at h2
  exact h2

/-- **the volume link of Lemma 11.5 derived** from `hread` on admissible frames -/
lemma hlinkJ_rd (Θ : EP.Z → ParPenA G nP) (t : ℝ) (z : EP.Z) (b : ℝ) :
    jB RW.FI (SL2.aSL EP.N * SL2.uSL t) (EP.Φ (fun z => EP.rd z (Θ z)) (z, b)).1 ^ 2 *
      gramDet (EP.T₁ z b * snocCol (augM EP.eV (EP.rd z (Θ z)).1)
        (embV EP.eV (EP.rd z (Θ z)).2.1 + b • embV EP.eV (EP.rd z (Θ z)).2.2)) =
    gramDet (EP.T₂ z b t * (EP.T₁ z b * snocCol (augM EP.eV (EP.rd z (Θ z)).1)
        (embV EP.eV (EP.rd z (Θ z)).2.1 + b • embV EP.eV (EP.rd z (Θ z)).2.2))) := by
  obtain ⟨w, hmk, hz, hx, hpr, hrd⟩ := EP.hread (fun z => EP.rd z (Θ z)) z b
    (EP.rd_adm z (Θ z))
  rw [← hmk, EP.hT₁, EP.hT₂, ← hpr, embV_add_smul]
  exact hlinkJ_augM_cast EP.hdim hz hx _ EP.eV _ _ _
    (gramDet_struct_pos' (isUnit_det_relM G _ _) (EP.rd_struct z (Θ z)) b) hrd

/-- `hfac` from the pins of `T, T₁, T₂` (cocycle law) -/
lemma hfac_pin (z : EP.Z) (b t : ℝ) :
    EP.T z (b + Real.exp (-(2 * m)) * t) = EP.T₂ z b t * EP.T₁ z b := by
  rw [EP.hT, EP.hTrpin, EP.hT₂, EP.hT₁, ← blk_mul, ← RelCocycle.M_mul,
    aSL_uSL_factor EP.hN]

/-- **`Exc115InB` from the inputs on admissible frames**: parameter space `ParPenA` (every
parameter admissible), admissible set `univ`; derived with `hlinkJ` from `hread` on admissible
frames and `hCz` from its admissible form. -/
noncomputable def toInB : Exc115InB RW BL Λ Dl η' L m d (iPpin (G.V.N - 2) G.V.r) :=
  { EP with
    hfac := EP.hfac_pin
    P := ParPenA G nP
    mP := inferInstance
    msP := inferInstance
    bP := inferInstance
    scP := inferInstance
    S := univ
    hS := ⟨⟨⟨refRaw _ _ _, (refRaw_mem hr EP.hq1 EP.hnB).1⟩, (refRaw_mem hr EP.hq1 EP.hnB).2⟩,
      mem_univ _⟩
    Mf := fun z p => augM EP.eV (EP.rd z p).1
    vf := fun z p => embV EP.eV (EP.rd z p).2.1
    wf := fun z p => embV EP.eV (EP.rd z p).2.2
    hM := fun z p _ => by rw [gramDet_augM]; exact (EP.rd_struct z p).1
    hvw := fun z p _ => by
      obtain ⟨h1, hv, hw, hn, -⟩ := EP.rd_struct z p
      rw [sqrt_gramDet_snoc_augM _ h1 hv, sqrt_gramDet_snoc_augM _ h1 hw]
      exact hn
    hcont := fun z s => by
      have h := (continuous_wsq EP.eV).comp
        ((continuous_const (y := EP.T z s)).prodMk
          ((EP.continuous_rd z).prodMk (continuous_const (y := s))))
      simp only [Function.comp_def] at h
      exact h
    hmeas := fun Θ hΘ => by
      have hσ : Measurable fun q : EP.Z × ℝ => (EP.rd q.1 (Θ q.1), q.2) :=
        ((EP.measurable_rd hΘ).comp measurable_fst).prodMk measurable_snd
      have h1 := (continuous_wsq0 EP.eV).measurable.comp hσ
      have h2 := (continuous_wsq EP.eV).measurable.comp (EP.hTm.prodMk hσ)
      simp only [Function.comp_def] at h1 h2
      exact ⟨h1, h2⟩
    H1 := fun Θ hΘ _ => EP.H1 (fun z => EP.rd z (Θ z)) (EP.measurable_rd hΘ)
      fun z => EP.rd_adm z (Θ z)
    Φ := fun Θ => EP.Φ fun z => EP.rd z (Θ z)
    hΦ := fun Θ hΘ => EP.hΦ (fun z => EP.rd z (Θ z)) (EP.measurable_rd hΘ)
    hbase := fun Θ hΘ _ => EP.hbase (fun z => EP.rd z (Θ z)) (EP.measurable_rd hΘ)
      fun z => EP.rd_adm z (Θ z)
    hW := fun Θ z b => by
      rw [EP.hT₁]
      exact gramDet_struct_pos EP.eV (isUnit_det_relM G _ _) (EP.rd_struct z (Θ z)) b
    hlinkJ := fun Θ t z b => EP.hlinkJ_rd Θ t z b
    ℓ := fun Θ => EP.ℓ fun z => EP.rd z (Θ z)
    hℓ := fun Θ hΘ => EP.hℓ (fun z => EP.rd z (Θ z)) (EP.measurable_rd hΘ)
    hmom := fun Θ hΘ _ => EP.hmom (fun z => EP.rd z (Θ z)) (EP.measurable_rd hΘ)
      fun z => EP.rd_adm z (Θ z)
    hCz := fun Θ ω => EP.hCz (fun z => EP.rd z (Θ z)) (fun z => EP.rd_adm z (Θ z)) ω
    H4 := fun Θ hΘ _ => EP.H4 (fun z => EP.rd z (Θ z)) (EP.measurable_rd hΘ)
      fun z => EP.rd_adm z (Θ z) }

/-- `Exc115InC` from the inputs on admissible frames -/
noncomputable def toInC : Exc115InC RW BL Λ Dl η' L m d (iPpin (G.V.N - 2) G.V.r) where
  B := EP.toInB
  act := EP.act
  hact := EP.hact
  Tr := EP.Tr
  hTr := EP.hTr
  hT := EP.hT
  qS := EP.qS
  Sc := EP.Sc
  Cθ := EP.Cθ
  thrA := EP.thrA
  thrU := EP.thrU
  hthrA := EP.hthrA
  hthrU := EP.hthrU

/-- **`Exc115InS` from the inputs on admissible frames** -/
noncomputable def toInS : Exc115InS RW BL Λ Dl η' L m d (iPpin (G.V.N - 2) G.V.r) where
  C := EP.toInC
  pz := EP.pz
  hpz := EP.hpz
  hpzact := EP.hpzact
  Jv := EP.Jv
  hJv := EP.hJv
  hνpin := EP.hνpin
  eV := EP.eV
  hTrpin := EP.hTrpin

/-- **every admissible frame and pencil at a center is read from a parameter** -/
theorem exists_param (z : EP.Z)
    {t : Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r)} (ht : Adm (EP.Eh z) t) :
    ∃ p : ParPenA G nP, EP.rd z p = t :=
  ⟨⟨⟨rawOf (EP.Gz z) t, rawOf_mem (EP.Gz_det z) ht.1⟩,
    rawOf_SRef (EP.Gz_det z) (EP.Gz_E0 z) (EP.Gz_K0 z) ht⟩, trip_rawOf (EP.Gz_det z) ht.1⟩

/-- **`hpar` derived at one center** -/
theorem hpar (H : L114 RW Λ) (z : EP.Z)
    {P0 : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin (qP (G.V.N - 2) G.V.r)) ℝ} (hP0 : gramDet P0 = 1)
    (hP0E : colSpan (hatFrame G.relCocycle (EP.pz z) (PS (EP.pz z))) ≤ colSpan P0)
    (hP0K : colSpan P0 ≤ colSpan (hatFrame G.relCocycle (EP.pz z) (PS (EP.pz z))) ⊔
      Kspace (G.V.N - 2) G.V.r)
    (v w : Fin d → ℝ) (hv : (augM EP.eV P0).transpose *ᵥ v = 0)
    (hw : (augM EP.eV P0).transpose *ᵥ w = 0)
    (hn : Real.sqrt (gramDet (snocCol (augM EP.eV P0) v)) +
      Real.sqrt (gramDet (snocCol (augM EP.eV P0) w)) = 1)
    (hnd : ∀ b : ℝ, v + b • w ≠ 0) :
    ∃ q ∈ (EP.toInS.C.B.toIn.toExc H).S, (EP.toInS.C.B.toIn.toExc H).Mf z q = augM EP.eV P0 ∧
      (EP.toInS.C.B.toIn.toExc H).vf z q = v ∧ (EP.toInS.C.B.toIn.toExc H).wf z q = w := by
  obtain ⟨u, rfl, hu⟩ := (perp_augM_iff EP.eV P0 v).1 hv
  obtain ⟨u', rfl, hu'⟩ := (perp_augM_iff EP.eV P0 w).1 hw
  have hn' : eucl u + eucl u' = 1 := by
    rwa [sqrt_gramDet_snoc_augM _ hP0 hu, sqrt_gramDet_snoc_augM _ hP0 hu'] at hn
  have hnd' : ∀ b : ℝ, u + b • u' ≠ 0 := fun b h0 =>
    hnd b (by rw [embV_add_smul, h0]; exact (embV_eq_zero_iff _ _).2 rfl)
  have ht : Adm (EP.Eh z) ((P0, u, u') : Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r)) :=
    ⟨⟨hP0, hu, hu', hn', hnd'⟩, hP0E, hP0K⟩
  obtain ⟨p, hpt⟩ := EP.exists_param z ht
  refine ⟨p, mem_univ _, ?_, ?_, ?_⟩
  · change augM EP.eV (EP.rd z p).1 = _; rw [hpt]
  · change embV EP.eV (EP.rd z p).2.1 = _; rw [hpt]
  · change embV EP.eV (EP.rd z p).2.2 = _; rw [hpt]

/-- **the field `hpar` of the graph data, derived** for the visit `EP.toInS` from `P0, hP0,
hP0E, hP0K` (`1 ≤ r` is the parameter `hr`) -/
theorem hpar_field (H : L114 RW Λ)
    {p kq M₀ qk : ℕ} {ζ : ℝ} {Ret : Set (Fin (p + 1) → ℝ)}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} (CL : StageMixRelV9.CoverList Ret dsp M₀ ζ)
    (ctr : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) →
      (EP.toInS.C.B.toIn.toExc H).Z)
    (P0 : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) →
      Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin (qP (G.V.N - 2) G.V.r)) ℝ)
    (hP0 : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, gramDet (P0 i k x) = 1)
    (hP0E : 1 ≤ G.V.r → ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i,
      colSpan ((fun z => hatFrame G.relCocycle (EP.toInS.pz z) (PS (EP.toInS.pz z)))
        (ctr i k x)) ≤ colSpan (P0 i k x))
    (hP0K : 1 ≤ G.V.r → ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i,
      colSpan (P0 i k x) ≤ colSpan ((fun z => hatFrame G.relCocycle (EP.toInS.pz z)
        (PS (EP.toInS.pz z))) (ctr i k x)) ⊔ Kspace (G.V.N - 2) G.V.r) :
    ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ v w : Fin d → ℝ,
      (augM EP.toInS.eV (P0 i k x)).transpose *ᵥ v = 0 →
      (augM EP.toInS.eV (P0 i k x)).transpose *ᵥ w = 0 →
      Real.sqrt (gramDet (snocCol (augM EP.toInS.eV (P0 i k x)) v)) +
        Real.sqrt (gramDet (snocCol (augM EP.toInS.eV (P0 i k x)) w)) = 1 →
      (∀ b : ℝ, v + b • w ≠ 0) →
      ∃ q ∈ (EP.toInS.C.B.toIn.toExc H).S,
        (EP.toInS.C.B.toIn.toExc H).Mf (ctr i k x) q = augM EP.toInS.eV (P0 i k x) ∧
        (EP.toInS.C.B.toIn.toExc H).vf (ctr i k x) q = v ∧
        (EP.toInS.C.B.toIn.toExc H).wf (ctr i k x) q = w :=
  fun i hi k x hx v w hv hw hn hnd => EP.hpar H (ctr i k x) (hP0 i hi k x hx)
    (hP0E hr i hi k x hx) (hP0K hr i hi k x hx) v w hv hw hn hnd

end Exc115InPenA

end RRPenConv

/-! ## §2 The graph data without `hpar`; the clash on labels with `S = K` -/

namespace RelPins
section RRGraph
open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported
open StageChartsV2 StageForecastV3 StratumRel RelForecastTests MixedCase StageRelV6 StageRelV7
  StageMixRelV9 RelFlat RelCocyclePin CocyclePinS

variable {V Wq : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Wq]
  [InnerProductSpace ℝ Wq]

/-- **The graph data of Lemma 11.6 with the wedge pinned, without the parameter matching**: all
fields of `RelGraphDataUPQ` (same classification and quotes there) **except** `hpar`, which is
derived from the center-dependent inputs of Lemma 11.5 of the visit (`Exc115InPenA.hpar_field`,
from `P0, hP0, hP0E, hP0K` and `1 ≤ r`); `toUPQ` rebuilds `RelGraphDataUPQ` given `hpar`. -/
structure RelGraphDataUPR (dd nB r : ℕ) {nP : ℕ} (Λn lam ε Dl C₁ c₂ Ck : ℝ) (L m p : ℕ)
    (Ret : Set (Fin (p + 1) → ℝ))
    (sG : ℝ≥0∞) (Dsub : Submodule ℝ V) (πD : V →L[ℝ] Wq) (Hd : V →L[ℝ] V) (φ : V →L[ℝ] ℝ)
    (Q : Submodule ℝ V) (τ c Cz : ℝ) (qk : ℕ) {kq M₀ : ℕ} {ζ : ℝ}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} (CL : CoverList Ret dsp M₀ ζ) (δ : ℝ)
    (E : Exc115 Λn Dl δ L m dd (iPpin nB r))
    (ctr : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → E.Z)
    (act : SL(2, ℝ) → E.Z → E.Z) (Tr : SL(2, ℝ) → E.Z → Matrix (Fin dd) (Fin dd) ℝ) {qS : ℕ}
    (Sc : E.Z → Matrix (Fin dd) (Fin qS) ℝ) (Cθ : ℝ)
    (eV : Fin dd ≃ Fin (nB + r + 2)) (Eh : E.Z → Matrix (Fin (nB + r)) (Fin nP) ℝ)
    (Kv : Submodule ℝ V) : Type 1
    where
  hRc : Ret ⊆ Icc (0 : Fin (p + 1) → ℝ) 1
  ιQ : (Fin kq → ℝ) →L[ℝ] V
  Cι : ℝ
  hιn : ∀ q, ‖ιQ q‖ ≤ Cι * ‖q‖
  hιQ : ∀ q, ιQ q ∈ Q
  hdspz : ∀ t ∈ Ret, Cι * ‖(dsp t).2.2‖ ≤ Cz * c
  K₀ : Fin qk → Submodule ℝ V
  cξ : Fin qk → V →L[ℝ] ℝ
  e : Fin qk → V
  ab : V →L[ℝ] V
  hdec : ∀ w, w - (∑ i, cξ i w • e i + ab w) ∈ Dsub
  hcD : ∀ i, ∀ v ∈ Dsub, cξ i v = 0
  hcK : ∀ i, ∀ v ∈ K₀ i, cξ i v = 0
  habD : ∀ v ∈ Dsub, ab v = 0
  habK : ∀ i, ∀ v ∈ K₀ i, ab v = 0
  he : ∀ i, ‖e i‖ ≤ 1
  Cξ : ℝ
  hc : ∀ i, ‖cξ i‖ ≤ Cξ
  hab : ‖ab‖ ≤ Cξ
  hCk : ((qk : ℝ) + 1) * Cξ ≤ Ck
  hτc : 0 < τ * c
  x₀ : V
  w : Fin (p + 1) → V
  Cb : ℝ
  hCb : 0 < Cb
  /-- (G) **the section basis of the plane `D`**: the section origin and the direction frame form a
  basis of the plane `D = Dsub` with bounded inverse ("note that the section origin and the
  direction frame form a basis with bounded inverse", tex 3472–3473, for "a linear map `𝖡` on the
  plane", tex 3470; in Lemma 11.6 the maps `[𝖡_i]_{V/D}` and the rows `x` are on `D`, tex
  4838–4841).  Only vectors of `Dsub` are asked -/
  hbasis : ∀ v ∈ Dsub, ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
    v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖
  hl : ℝ
  hhl : 0 < hl
  M : ℕ
  hM : 1 ≤ M * hl
  pen : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → En (dd - iPpin nB r)
  hpen : ∀ i ∈ CL.alts, ∀ k, ∀ t ∈ CL.As i,
    c₂ * infDist ((Hd - φ.smulRight (ιQ (CL.ctr i).2.2)) (x₀ + ∑ k, t k • w k))
      ((Dsub ⊔ K₀ k : Submodule ℝ V) : Set V) ≤ ‖pen i k t‖
  /-- (D/G) **the wedge `p₀`** at the row's center, as a frame of `𝓑 = π⁻¹B` in the coordinates of
  the relative cocycle at the center ("At one retained center of a nonempty slice take a unit
  wedge `p₀` of `P₊ + ker ξ_i`", tex 4867–4868); it has `d₀ - 1 = n + r - 1` columns
  ("`P₊ = Ê_n`", "`K₀` … hyperplanes of `K`", tex 4694–4695).  The frame of the tests is
  **constructed** from it: `Mc = [x, y, p₀] = augM eV p₀` (the two tautological coordinates of
  the adapted frame `eV` adjoined), so the degree is `d₀ + 1` -/
  P0 : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → Matrix (Fin (nB + r)) (Fin (qP nB r)) ℝ
  /-- (D) "a **unit** wedge `p₀`" (tex 4868) -/
  hP0 : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, gramDet (P0 i k x) = 1
  /-- (D) `p₀` contains `P₊ = Ê_n` at the center ("At an earlier center put `P₊ = Ê_n`", tex
  4694; `Eh z` is the lifted frame of `E_n` at the base point of `z`), when `K ≠ 0` -/
  hP0E : 1 ≤ r → ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, colSpan (Eh (ctr i k x)) ≤ colSpan (P0 i k x)
  /-- (D) `p₀` lies in `P₊ + K` ("a volume wedge `p₀` of `P₊ + K₀`", `K₀ ⊂ K`, tex 4694–4695),
  when `K ≠ 0` -/
  hP0K : 1 ≤ r → ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i,
    colSpan (P0 i k x) ≤ colSpan (Eh (ctr i k x)) ⊔ Kspace nB r
  /-- (G) **the chart at the center**: the flat chart identifies the coordinates of `𝓑` at the
  center (in which `p₀` and the relative cocycle are written) with the section coordinates of
  `V` ("The wedge `p₀` is the same in flat coordinates and is bounded in the chart along the
  interval", tex 4875–4876); it is injective and carries `K` onto the relative directions `Kv`
  of `V` ("The kernel `K` is fixed in the labelled frames", tex 782) -/
  χ : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → (Fin (nB + r) → ℝ) →ₗ[ℝ] V
  hχ : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, Function.Injective (χ i k x) ∧
    (Kspace nB r).map (χ i k x) = Kv
  /-- (D) **the `K`-part of `p₀` is the hyperplane `ker ξ_k` of the row's graph data**: "take a
  unit wedge `p₀` of `P₊ + ker ξ_i`" (tex 4868), "Here the kernel is in `K`" (tex 4861),
  with `ker ξ_k = (D + K₀ k) ∩ K` (`ξ_k` extended by zero on `S = D ∩ K`, tex 4851–4852), read
  through the chart at the center; asked when `K ≠ 0` (`RelQ.relStab_eq_K_of_r_eq_zero`) -/
  hP0ξ : 1 ≤ r → ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i,
    (colSpan (P0 i k x) ⊓ Kspace nB r).map (χ i k x) = (Dsub ⊔ K₀ k) ⊓ Kv
  Tc : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Matrix (Fin dd) (Fin dd) ℝ
  hTc : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, E.T (ctr i k x) = Tc i k x
  B₁ : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → En (dd - iPpin nB r)
  /-- the decomposition (11.4) along the chords -/
  cd : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin (iPpin nB r) → ℝ
  σd : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin dd → ℝ
  ud : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → ℝ
  zs : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin dd → ℝ
  hdecw : ∀ i (hi : i ∈ CL.alts) k x (hx : x ∈ CL.As i), ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    wedgeE (augM eV (P0 i k x)) ((gramDet_augM eV _).trans (hP0 i hi k x hx)) (Tc i k x)
        (pen i k x + (s / hl) • B₁ i k x) =
      augM eV (P0 i k x) *ᵥ cd i k x s + σd i k x s + ud i k x s • zs i k x s
  hTz : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    Tc i k x (s / hl) *ᵥ zs i k x s = zs i k x s
  hzs : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    eucl (zs i k x s) ≤ 1
  /-- (G) the chord is a horocycle arc read at the center (tex 4866–4867) -/
  hctrU : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    ctr i k (x + s • Pi.single 0 1) = act (SL2.uSL (s / hl)) (ctr i k x)
  /-- (D) the coefficients of the `𝒫 S^{[j]}` component (tex 4766–4773) -/
  θd : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin qS → ℝ
  /-- (D) "`‖θ‖ ≪ 1`" (tex 4769) -/
  hθd : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    eucl (θd i k x s) ≤ Cθ
  /-- (D/G) the `𝒫 S^{[j]}` component carried to the row's own point by the start shear is
  `Sc θ` there ("with their own `Γ_j`", tex 4872–4873) -/
  hσpin : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    Tr (SL2.uSL (s / hl)) (ctr i k x) *ᵥ σd i k x s =
      Sc (ctr i k (x + s • Pi.single 0 1)) *ᵥ θd i k x s
  hud : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    |ud i k x s| ≤ Real.exp (-(Dl + 2) * m)
  hC₁ : 0 ≤ C₁
  hsG : M₀ * (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * Real.exp (-(m : ℝ)) /
    (τ * c / Cb)) + qk * (M * ENNReal.ofReal (hl * δ))) ≤ sG

variable {dd nB r nP : ℕ} {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L m p : ℕ}
    {Ret : Set (Fin (p + 1) → ℝ)} {sG : ℝ≥0∞} {Dsub : Submodule ℝ V} {πD : V →L[ℝ] Wq}
    {Hd : V →L[ℝ] V} {φ : V →L[ℝ] ℝ} {Q : Submodule ℝ V} {τ c Cz : ℝ} {qk : ℕ} {kq M₀ : ℕ}
    {ζ : ℝ} {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} {CL : CoverList Ret dsp M₀ ζ}
    {δ : ℝ} {E : Exc115 Λn Dl δ L m dd (iPpin nB r)}
    {ctr : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → E.Z}
    {act : SL(2, ℝ) → E.Z → E.Z} {Tr : SL(2, ℝ) → E.Z → Matrix (Fin dd) (Fin dd) ℝ} {qS : ℕ}
    {Sc : E.Z → Matrix (Fin dd) (Fin qS) ℝ} {Cθ : ℝ} {eV : Fin dd ≃ Fin (nB + r + 2)}
    {Eh : E.Z → Matrix (Fin (nB + r)) (Fin nP) ℝ} {Kv : Submodule ℝ V}

/-- **`RelGraphDataUPQ` from the data without `hpar` and the matching `hpar`** -/
def RelGraphDataUPR.toUPQ
    (Gd : RelGraphDataUPR dd nB r Λn lam ε Dl C₁ c₂ Ck L m p Ret sG Dsub πD Hd φ Q τ c Cz qk CL δ
      E ctr act Tr Sc Cθ eV Eh Kv)
    (hpar : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ v w : Fin dd → ℝ,
      (augM eV (Gd.P0 i k x)).transpose *ᵥ v = 0 → (augM eV (Gd.P0 i k x)).transpose *ᵥ w = 0 →
      Real.sqrt (gramDet (snocCol (augM eV (Gd.P0 i k x)) v)) +
        Real.sqrt (gramDet (snocCol (augM eV (Gd.P0 i k x)) w)) = 1 →
      (∀ b : ℝ, v + b • w ≠ 0) →
      ∃ q ∈ E.S, E.Mf (ctr i k x) q = augM eV (Gd.P0 i k x) ∧ E.vf (ctr i k x) q = v ∧
        E.wf (ctr i k x) q = w) :
    RelGraphDataUPQ dd nB r Λn lam ε Dl C₁ c₂ Ck L m p Ret sG Dsub πD Hd φ Q τ c Cz qk CL δ E
      ctr act Tr Sc Cθ eV Eh Kv :=
  { Gd with hpar := hpar }

/-- the lifted frame of a frame is a frame (`hatFrame_transv`) -/
lemma hatFrame_injective {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {dB r' n : ℕ}
    (R : RelCocycle Ω dB r') (x : Ω) {P : Matrix (Fin dB) (Fin n) ℝ}
    (hP : Function.Injective P.mulVec) : Function.Injective (hatFrame R x P).mulVec := by
  intro a a' h
  refine sub_eq_zero.1 (hatFrame_transv R x hP (a - a') fun i => ?_)
  rw [Matrix.mulVec_sub, h, sub_self, Pi.zero_apply]

/-- the lifted frame meets `K` only in `0` (`hatFrame_transv`) -/
lemma hatFrame_inf_Kspace {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {dB r' n : ℕ}
    (R : RelCocycle Ω dB r') (x : Ω) {P : Matrix (Fin dB) (Fin n) ℝ}
    (hP : Function.Injective P.mulVec) : colSpan (hatFrame R x P) ⊓ Kspace dB r' = ⊥ := by
  refine eq_bot_iff.2 fun v hv => ?_
  obtain ⟨hv1, hv2⟩ := hv
  obtain ⟨a, rfl⟩ := Pencils115.mem_colSpan_iff.1 hv1
  have ha : a = 0 := hatFrame_transv R x hP a fun i => congrFun hv2 i
  rw [ha, Matrix.mulVec_zero]
  exact Submodule.zero_mem _

end RRGraph
end RelPins

namespace CocyclePinS
open RelCocyclePin
open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

/-! ## §5 The case split on `r` for the present top level; wiring facts -/

section RRBuilder16S
open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported
open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageLossV4
  StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageMixedV6 StageGoodBlocks StageDiscV7 StratumRel
  RelForecastTests RelDirections StageGraphObjs LabelMeas StageRelV6 StageRelV7 StageMixRelV9

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
open RelFlat
open RelPrefix58
open RelPins

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {E : Set (unitAreaLocus A)} {K : DiscreteConstants} {Irt lamI lamJ γ bud : ℝ} {h s : ℕ}
  {dw dq : ℕ} {Dr : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {RW : RelWalk I.G} {ΛR : ℝ} {HL : L114 RW ΛR}
  {BL : BaseLaw RW} {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) ΛR}
  {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
  {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
  {HS : RelPrefixTail I.G PS BL.ρ χ} {hnP : nP = (I.G.V.N - 2) / 2}
  {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}

/-- **`1 ≤ r` on the paper's relative stage sets**: a stage set of positive mass inside the
alternative `{S ≠ K}` of Proposition 11.1 exists only when `r ≥ 1`
(`RelQ.relStab_eq_K_of_r_eq_zero`). So Proposition 11.1 may be restricted to that alternative. -/
theorem one_le_r_of_relStab_ne (I : StratumInputs 𝔐 μ) (ν : Measure (unitAreaLocus A))
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    (hSK : S ⊆ {η | ¬ I.relStab η = I.G.V.K}) (h0 : ν (lab ⁻¹' S) ≠ 0) : 1 ≤ I.G.V.r := by
  by_contra hr
  have hr0 : I.G.V.r = 0 := by omega
  refine h0 ?_
  have he : lab ⁻¹' S = ∅ := by
    ext z
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    exact fun hz => hSK hz (RelQ.relStab_eq_K_of_r_eq_zero I hr0 (lab z))
  rw [he, measure_empty]

/-- **wiring (`hPSm`)**: the frame field of the top level, `canonFrames … n` of a canonical
flag, is measurable -/
theorem canonFrames_hPSm (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (ρ : Measure (unitAreaLocus A))
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (hFl : I.IsCanonFlag FI ρ Fl) :
    Measurable (I.canonFrames FI Fl ((I.G.V.N - 2) / 2)) :=
  I.measurable_canonFrames FI Fl hFl.1 _

/-- **wiring (`hPSi`)**: `canonFrames … n` is a frame (injective) at **every** point, not only
almost everywhere (`canonFrames_injective`: the Gram determinant of `relFrame` is positive
everywhere); no weakening of `hPSi` is needed -/
theorem canonFrames_hPSi (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k) :
    ∀ x, Function.Injective (I.canonFrames FI Fl ((I.G.V.N - 2) / 2) x).mulVec :=
  fun x => I.canonFrames_injective FI Fl (by omega) x

end RRBuilder16S

end CocyclePinS

end RationalBilliards
