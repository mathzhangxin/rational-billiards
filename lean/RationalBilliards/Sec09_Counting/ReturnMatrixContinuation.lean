/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.TransportContinuation
import RationalBilliards.Sec09_Counting.ReturnMatrixNorms

/-!
# The continuation of the return matrices at retained visits

Convention 7.1 and tex 3763–3771: "the actual transport at `(x_c, z)` in these fixed frames is
`A_i` … Thus all indices at `z` have the same matrix `A`"; tex 3795 for the rows in the whole
patch. `ContBd`: the constants of the continuation over a compact set; `gridCont_relSkel21`,
`gridCont_mixSkel21`: the relative and the mixed stage.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat11Com

open Dynamics Moduli Thm18 Sat9Box StageCodingV3 StratumCharts StageChartsV2 ExperimentCore
  DiscreteAssembly StratumDisc StageIncV3 GridAtStage Sat10Inc GeomAtlas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Core

variable {G : Cover (g := g) (κ := κ) μ}

/-- the next marked point as image of the current one: `γ a_{-l} q = q'` (tex 3719–3720) -/
lemma gint_smul {j l : ℕ} {ω : unitAreaLocus A} (hω : ω ∈ G.good) :
    γint G j (j + l) ω • SL2.aSL (-(l : ℝ)) • G.sec (SL2.aSL (-(j : ℝ)) • ω) =
      G.sec (SL2.aSL (-((j + l : ℕ) : ℝ)) • ω) := by
  have hg : SL2.aSL (-((j + l : ℕ) : ℝ)) • ω ∈ G.good := (G.smul_mem_good_iff _ _).2 hω
  have hx : SL2.aSL (((j + l : ℕ) : ℝ) - j) • SL2.aSL (-((j + l : ℕ) : ℝ)) • ω =
      SL2.aSL (-(j : ℝ)) • ω := by
    rw [smul_aSL_aSL]; congr 2; ring
  have e := G.deckElt_spec (SL2.aSL (((j + l : ℕ) : ℝ) - j)) hg
  rw [hx] at e
  have hl : ((j + l : ℕ) : ℝ) - j = l := by push_cast; ring
  rw [G.deck_comm, γint, e, hl, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]

/-- the two norm bounds of a block, in the sup norm -/
lemma gint_bound {L : Set G.Mt} {C : ℝ} (hT : TransBd G L C) {j l : ℕ} {ω : unitAreaLocus A}
    (hω : ω ∈ G.good) (h1 : G.sec (SL2.aSL (-(j : ℝ)) • ω) ∈ L)
    (h2 : G.sec (SL2.aSL (-((j + l : ℕ) : ℝ)) • ω) ∈ L) (v : Fin G.V.dV → ℝ) :
    Real.exp (-(l : ℝ)) * ‖G.ρ (γint G j (j + l) ω) v‖ ≤ (C + 1) * ‖v‖ ∧
      ‖v‖ ≤ (C + 1) * (Real.exp l * ‖G.ρ (γint G j (j + l) ω) v‖) := by
  set γ := γint G j (j + l) ω with hγ
  have e2 : γ⁻¹ • SL2.aSL (l : ℝ) • G.sec (SL2.aSL (-((j + l : ℕ) : ℝ)) • ω) =
      G.sec (SL2.aSL (-(j : ℝ)) • ω) := by
    rw [← gint_smul hω, ← G.deck_comm, smul_smul γ⁻¹, inv_mul_cancel, one_smul, smul_smul,
      SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  have h3 := hT.2 l (Nat.cast_nonneg l) _ h2 γ⁻¹ (by rw [e2]; exact h1) (G.ρ γ v)
  have h4 : G.ρ γ⁻¹ (G.ρ γ v) = v := by
    show (G.ρ γ⁻¹ * G.ρ γ) v = v
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  rw [h4] at h3
  have hE : Real.exp (2 * l) = Real.exp l ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have hC := hT.1.le
  have key : ∀ {a b : ℝ}, 0 ≤ b → a ^ 2 ≤ C * Real.exp (2 * l) * b ^ 2 →
      a ≤ (C + 1) * (Real.exp l * b) := fun {a b} hb h => by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine h.trans ?_
    rw [hE]
    have : C ≤ (C + 1) ^ 2 := by nlinarith
    calc C * Real.exp l ^ 2 * b ^ 2 ≤ (C + 1) ^ 2 * Real.exp l ^ 2 * b ^ 2 := by gcongr
      _ = _ := by ring
  refine ⟨?_, key (norm_nonneg _) h3.1⟩
  have h5 := key (norm_nonneg _) h3.2
  calc _ ≤ Real.exp (-(l : ℝ)) * ((C + 1) * (Real.exp l * ‖v‖)) := by gcongr
    _ = (Real.exp (-(l : ℝ)) * Real.exp l) * ((C + 1) * ‖v‖) := by ring
    _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

variable {K : DiscreteConstants} (hd : K.d = G.V.dV)

/-- the hypothesis of `hcont` in the sup norm -/
lemma norm_of_nsq {γ : G.Γ} {l : ℕ} {a : ℝ} (ha : 0 ≤ a) {η y : Fin G.V.dV → ℝ}
    (h : nsq ((Real.exp l • flatCast G hd (flatOf G γ⁻¹)) *ᵥ (rowCast G hd η - rowCast G hd y)) ≤
      a ^ 2) : Real.exp (l : ℝ) * ‖G.ρ γ (η - y)‖ ≤ a := by
  have e : rowCast G hd η - rowCast G hd y = rowCast G hd (η - y) := rfl
  rw [e, Matrix.smul_mulVec, nsq_smul', flatCast_mulVec, nsq_rowCast] at h
  refine le_of_sq_le_sq ?_ ha
  calc (Real.exp (l : ℝ) * ‖G.ρ γ (η - y)‖) ^ 2 = Real.exp l ^ 2 * ‖G.ρ γ (η - y)‖ ^ 2 := by ring
    _ ≤ Real.exp l ^ 2 * nsq (G.ρ γ (η - y)) := by gcongr; exact norm_sq_le_nsq _
    _ ≤ a ^ 2 := h

/-- **the constants of the continuation over a compact set of marked points** `L` in the interior
of the fundamental domain of the section: sources with earlier points in one patch of size `r` whose
next points have a common preimage row within `a` have the same transport -/
def ContBd (G : Cover (g := g) (κ := κ) μ) (L : Set G.Mt) (ρ r a : ℝ) : Prop :=
  ∀ (j l : ℕ) (ω ω' : unitAreaLocus A), ω ∈ G.good → ω' ∈ G.good →
    G.sec (SL2.aSL (-(j : ℝ)) • ω) ∈ L → G.sec (SL2.aSL (-((j + l : ℕ) : ℝ)) • ω) ∈ L →
    G.sec (SL2.aSL (-(j : ℝ)) • ω') ∈ L → G.sec (SL2.aSL (-((j + l : ℕ) : ℝ)) • ω') ∈ L →
    SameSheet G ρ r (G.sec (SL2.aSL (-(j : ℝ)) • ω)) (G.sec (SL2.aSL (-(j : ℝ)) • ω')) →
    ∀ η, Real.exp (l : ℝ) * ‖G.ρ (γint G j (j + l) ω) (η - (rows G j ω).2)‖ ≤ a →
      Real.exp (l : ℝ) * ‖G.ρ (γint G j (j + l) ω') (η - (rows G j ω').2)‖ ≤ a →
        γint G j (j + l) ω = γint G j (j + l) ω'

theorem exists_contBd {L : Set G.Mt} (hL : IsCompact L) (hLf : L ⊆ interior (fdom G)) {C : ℝ}
    (hT : TransBd G L C) {ρ : ℝ} (hρ : 0 < ρ) : ∃ r > 0, ∃ a > 0, ContBd G L ρ r a := by
  obtain ⟨r, hr, a, ha, -, h⟩ := deck_eq_of_close hL hL hLf hρ
    (Ct := C + 1) (by linarith [hT.1])
  refine ⟨r, hr, a, ha, fun j l ω ω' hω hω' h1 h2 h3 h4 hs η h5 h6 => ?_⟩
  exact h l _ _ _ _ h1 h3 hs (by rw [gint_smul hω]; exact h2) (by rw [gint_smul hω']; exact h4)
    (fun v => (gint_bound hT hω h1 h2 v).1) (fun v => (gint_bound hT hω' h3 h4 v).1)
    (fun v => (gint_bound hT hω h1 h2 v).2) (fun v => (gint_bound hT hω' h3 h4 v).2) η h5 h6

end Core

/-- **the continuation and the radius of the chart grid** (fields `hcont`, `hrad`), with constants
`a` (images) and `R` (current rows) -/
def GridCont {K : DiscreteConstants} {p₀ : ℝ} (S : Skeleton K p₀) (a R : ℝ) : Prop :=
  (∀ N j l ω ω', ω ∈ S.Ret N j ∩ S.Ret N (j + l) → ω' ∈ S.Ret N j ∩ S.Ret N (j + l) →
    S.msg N j ω = S.msg N j ω' → ∀ x : Fin K.d → ℝ,
    nsq ((Real.exp l • S.A (S.out N j (j + l) ω)) *ᵥ (x - S.y N j ω)) ≤ a ^ 2 →
    nsq ((Real.exp l • S.A (S.out N j (j + l) ω')) *ᵥ (x - S.y N j ω')) ≤ a ^ 2 →
    Real.exp l • S.A (S.out N j (j + l) ω) = Real.exp l • S.A (S.out N j (j + l) ω')) ∧
  ∀ N j ω ω', ω ∈ S.Ret N j → ω' ∈ S.Ret N j → S.msg N j ω = S.msg N j ω' →
    nsq (S.y N j ω - S.y N j ω') ≤ R ^ 2

namespace GridCont

variable {K : DiscreteConstants} {p₀ : ℝ} {S : Skeleton K p₀} {a R : ℝ}

/-- the field `hcont` of `ChartGridPin` -/
theorem hcont (h : GridCont S a R) (h0 : 0 ≤ K.a₀ * K.ρb) (ha : K.a₀ * K.ρb ≤ a) (h₀ : ℕ) :
    ∀ N j l ω ω', h₀ ≤ l → ω ∈ S.Ret N j ∩ S.Ret N (j + l) →
    ω' ∈ S.Ret N j ∩ S.Ret N (j + l) → S.msg N j ω = S.msg N j ω' → ∀ x : Fin K.d → ℝ,
    nsq ((Real.exp l • S.A (S.out N j (j + l) ω)) *ᵥ (x - S.y N j ω)) ≤ (K.a₀ * K.ρb) ^ 2 →
    nsq ((Real.exp l • S.A (S.out N j (j + l) ω')) *ᵥ (x - S.y N j ω')) ≤ (K.a₀ * K.ρb) ^ 2 →
    Real.exp l • S.A (S.out N j (j + l) ω) = Real.exp l • S.A (S.out N j (j + l) ω') :=
  fun N j l ω ω' _ hω hω' hm x h1 h2 =>
    h.1 N j l ω ω' hω hω' hm x (h1.trans (by gcongr)) (h2.trans (by gcongr))

end GridCont

/-- the radius from one sheet -/
lemma nsq_sub_of_sheet {G : Cover (g := g) (κ := κ) μ} {K : DiscreteConstants}
    (hd : K.d = G.V.dV) {ρ r : ℝ} (hr : 0 ≤ r) {j : ℕ} {ω ω' : unitAreaLocus A}
    (h : SameSheet G ρ r (G.sec (SL2.aSL (-(j : ℝ)) • ω)) (G.sec (SL2.aSL (-(j : ℝ)) • ω'))) :
    nsq (rowCast G hd (rows G j ω).2 - rowCast G hd (rows G j ω').2) ≤
      (Real.sqrt G.V.dV * r) ^ 2 := by
  have e : rowCast G hd (rows G j ω).2 - rowCast G hd (rows G j ω').2 =
    rowCast G hd ((rows G j ω).2 - (rows G j ω').2) := rfl
  have h1 : dist (rows G j ω) (rows G j ω') < r := h.1
  rw [Prod.dist_eq] at h1
  have h2 : ‖(rows G j ω).2 - (rows G j ω').2‖ ≤ r := by
    rw [← dist_eq_norm]; exact (le_max_right _ _).trans h1.le
  rw [e, nsq_rowCast, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (nsq_le_norm_sq _).trans (by gcongr)

section DiscRel

open GeomCharts GeomAtlas Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3
open StageIncV3 StratumDisc StratumDisc2 StratumExp Thm18 Thm18.StratumInputs Meas77
  StageLossV4 StageForecastV3 StageTestsV4 StageGoodBlocks StageDiscV7 WitnessLimits
  DiscreteBuilder GridAtStage
open Thm18.CanonData DiscreteBuilder21 DiscreteBuilder22 DiscreteBuilder23 ChartRestStage
open DiscreteBuilder24 ExperimentCore DiscreteAssembly PatchCharts

open MixRel21 StratumRel RelForecastTests StratumSkel StageRelV6 StageRelV7 StageMixedV6
  LabelMeas StageGraphObjs

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {D : AtlasData I.G lab Wst p}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {L₀ : Set (unitAreaLocus A)}

/-- **the fields `hcont`, `hrad` of the chart grid of the discrete builder** (tex 3763–3771, 3795).
 `hmsg` (C/D, Definition 9.1(c)(1)): the message names the source patch -/
theorem gridCont_skel24
    {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {Cd : CodeIn (atl D Wf)}
    {CI : ChartRestIn (atl D Wf) (stageMeas ν lab S) W Bst Cd}
    {sel : ℕ → ℕ → (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) → ℕ}
    {hsel : ∀ N j, Measurable (sel N j)}
    {hlblS : ∀ᵐ ω ∂ν, ∀ j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
        PlaqueAtlasT.hitReg (atl D Wf) j →
      Cd.lblR (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = lab ω}
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {E : Set (unitAreaLocus A)}
    {hE : MeasurableSet E} {gq : ℕ}
    {Cg : ℕ × (atl D Wf).𝒜 → Matrix (Fin I.G.V.dV) (Fin gq) ℝ}
    {hCg : Measurable Cg} {Tp : TestPar}
    {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {hKc : MeasurableSet Kc} {Gs : Set (unitAreaLocus A)} {hGs : MeasurableSet Gs}
    {Bad : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {hBad : MeasurableSet Bad}
    {M : PatchMsg (Pt := ℕ × (atl D Wf).𝒜) W Bst
      (fun j => (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2).Hs j ∩
        lblG0 ν (atl D Wf) Cd lab)
      (msgS (stageCR (atl D Wf) ν hνM hνC lab S CI.toV2) (cellX Cd sel)) lab p
      ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {ρ r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hcb : ContBd I.G (I.G.sec '' L₀) ρ r a)
    (hcpt : ∀ (j : ℕ) (ω : unitAreaLocus A), PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
      PlaqueAtlasT.hitReg (atl D Wf) j → PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kc →
        SL2.aSL (-(j : ℝ)) • ω ∈ L₀)
    (hgood : ∀ (N j : ℕ) (ω : unitAreaLocus A), ω ∈ (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI
        sel hsel
        hlblS hd hE Cg hCg Tp hKc hGs hBad M).Ret N j → ω ∈ I.G.good)
    (hmsg : ∀ (N j : ℕ) (ω ω' : unitAreaLocus A), ω ∈ (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI
        sel hsel
        hlblS hd hE Cg hCg Tp hKc hGs hBad M).Ret N j →
      ω' ∈ (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI sel hsel
        hlblS hd hE Cg hCg Tp hKc hGs hBad M).Ret N j → (skel24 I (atl D Wf) ν hνM hνC lab hL S hS
            CI sel hsel
        hlblS hd hE Cg hCg Tp hKc hGs hBad M).msg N j ω = (skel24 I (atl D Wf) ν hνM hνC lab hL S
            hS CI sel hsel
        hlblS hd hE Cg hCg Tp hKc hGs hBad M).msg N j ω' →
        SameSheet I.G ρ r (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) (I.G.sec (SL2.aSL (-(j : ℝ)) • ω'))) :
    GridCont (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI sel hsel
        hlblS hd hE Cg hCg Tp hKc hGs hBad M) a (Real.sqrt I.G.V.dV * r) := by
  have hc : ∀ (N j : ℕ) (ω : unitAreaLocus A), ω ∈ (skel24 I (atl D Wf) ν hνM hνC lab hL S hS CI
      sel hsel
        hlblS hd hE Cg hCg Tp hKc hGs hBad M).Ret N j →
      I.G.sec (SL2.aSL (-(j : ℝ)) • ω) ∈ I.G.sec '' L₀ := fun N j ω h =>
    ⟨_, hcpt j ω (ret_skel24 h).1 (ret_skel24 h).2.1, rfl⟩
  refine ⟨fun N j l ω ω' h h' hm x h1 h2 => ?_, fun N j ω ω' h h' hm =>
    nsq_sub_of_sheet hd hr (hmsg N j ω ω' h h' hm)⟩
  obtain ⟨η, rfl⟩ := rowCast_surj hd x
  have e := hcb j l ω ω' (hgood N j ω h.1) (hgood N j ω' h'.1) (hc N j ω h.1) (hc _ _ ω h.2)
    (hc N j ω' h'.1) (hc _ _ ω' h'.2) (hmsg N j ω ω' h.1 h'.1 hm) η
    (norm_of_nsq hd ha h1) (norm_of_nsq hd ha h2)
  show Real.exp l • flatCast I.G hd (flatOf I.G (γint I.G j (j + l) ω)⁻¹) =
    Real.exp l • flatCast I.G hd (flatOf I.G (γint I.G j (j + l) ω')⁻¹)
  rw [e]

/-- **the fields `hcont`, `hrad` of the relative builder**.  `hmsg` (C/D, Definition 9.1(c)(1)):
the message names the source patch -/
theorem gridCont_relSkel21
    {Bst : ℝ} {Rc : ChartRestV2 (atl D Wf) (stageMeas ν lab S) (W0 A) Bst}
    {𝒞 : Type} [Countable 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
    {cell : ℕ → ℕ → ℤ → (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) → 𝒞}
    {hcell : ∀ N j m, Measurable (cell N j m)}
    {binOf : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒞 → Rc.𝒲}
    {hbin : ∀ N j (ζ : unitAreaLocus A),
      ∀ ω ∈ {w | lab w = lab ζ} ∩ (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs j,
        binOf N j ζ (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) cell N j ω) =
          (stageCR (atl D Wf) ν hνM hνC lab S Rc).ψ N j
            ((stageCR (atl D Wf) ν hνM hνC lab S Rc).mj N j ω)
            ((stageCR (atl D Wf) ν hνM hνC lab S Rc).ι j ω).1}
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {E : Set (unitAreaLocus A)}
    {hE : MeasurableSet E} {O : RelTestObj (stageCR (atl D Wf) ν hνM hνC lab S Rc) K.d K.m} {h : ℕ}
    {hOK : ∀ j, MeasurableSet {w | O.OK h j w}}
    {Gb : ℕ → Set (unitAreaLocus A)} {hGbm : ∀ j, MeasurableSet (Gb j)} {jl : ℕ}
    {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hKc : MeasurableSet Kc}
    {Gs : Set (unitAreaLocus A)} {hGs : MeasurableSet Gs}
    {Bad : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hBad : MeasurableSet Bad}
    {M : PatchMsg (Pt := ℕ × (atl D Wf).𝒜) (W0 A) Bst (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs
      (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) cell) lab p ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × (ℕ × (atl D Wf).𝒜) → Prop}
    {hOKp : ∀ i j, MeasurableSet {l | OKp i j l}}
    {ρ r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hcb : ContBd I.G (I.G.sec '' L₀) ρ r a)
    (hcpt : ∀ (j : ℕ) (ω : unitAreaLocus A), PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
      PlaqueAtlasT.hitReg (atl D Wf) j → PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kc →
        SL2.aSL (-(j : ℝ)) • ω ∈ L₀)
    (hgood : ∀ (N j : ℕ) (ω : unitAreaLocus A), ω ∈ (relSkel21 I (atl D Wf) ν hνM hνC lab hL S hS
        Rc cell hcell binOf hbin
        hd hE O h hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j → ω ∈ I.G.good)
    (hmsg : ∀ (N j : ℕ) (ω ω' : unitAreaLocus A), ω ∈ (relSkel21 I (atl D Wf) ν hνM hνC lab hL S hS
        Rc cell hcell binOf hbin
        hd hE O h hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j →
      ω' ∈ (relSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O h hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j → (relSkel21 I (atl D Wf) ν hνM hνC
            lab hL S hS Rc cell hcell binOf hbin
        hd hE O h hOK hGbm jl hKc hGs hBad M OKp hOKp).msg N j ω = (relSkel21 I (atl D Wf) ν hνM
            hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O h hOK hGbm jl hKc hGs hBad M OKp hOKp).msg N j ω' →
        SameSheet I.G ρ r (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) (I.G.sec (SL2.aSL (-(j : ℝ)) • ω'))) :
    GridCont (relSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O h hOK hGbm jl hKc hGs hBad M OKp hOKp) a (Real.sqrt I.G.V.dV * r) := by
  have hc : ∀ (N j : ℕ) (ω : unitAreaLocus A), ω ∈ (relSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc
      cell hcell binOf hbin
        hd hE O h hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j →
      I.G.sec (SL2.aSL (-(j : ℝ)) • ω) ∈ I.G.sec '' L₀ := fun N j ω h =>
    ⟨_, hcpt j ω (ret_relSkel21 h).1 (ret_relSkel21 h).2.1, rfl⟩
  refine ⟨fun N j l ω ω' h h' hm x h1 h2 => ?_, fun N j ω ω' h h' hm =>
    nsq_sub_of_sheet hd hr (hmsg N j ω ω' h h' hm)⟩
  obtain ⟨η, rfl⟩ := rowCast_surj hd x
  have e := hcb j l ω ω' (hgood N j ω h.1) (hgood N j ω' h'.1) (hc N j ω h.1) (hc _ _ ω h.2)
    (hc N j ω' h'.1) (hc _ _ ω' h'.2) (hmsg N j ω ω' h.1 h'.1 hm) η
    (norm_of_nsq hd ha h1) (norm_of_nsq hd ha h2)
  show Real.exp l • flatCast I.G hd (flatOf I.G (γint I.G j (j + l) ω)⁻¹) =
    Real.exp l • flatCast I.G hd (flatOf I.G (γint I.G j (j + l) ω')⁻¹)
  rw [e]

end DiscRel

section Mix

open StageChartsV2 StageForecastV3
open StageMixedV7 StageGraphObjs LabelMeas
open MixedForecast MixedCase StratumMixed MixedAssembly StageMixedV6
open Dynamics Moduli StratumCharts StageCodingV3 StageIncV3 StageLossV4
open StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageGoodBlocks StageDiscV7
open CDQ DiscreteBuilder
open DiscreteLoss PatchCharts DiscreteBuilder21 MixRel21
open GeomCharts GeomAtlas

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {D : AtlasData I.G lab Wst p}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {L₀ : Set (unitAreaLocus A)}

/-- **the fields `hcont`, `hrad` of the mixed builder**.  `hmsg` (C/D, Definition 9.1(c)(1)): the
message names the source patch -/
theorem gridCont_mixSkel21
    {Bst : ℝ} {Rc : ChartRestV2 (atl D Wf) (stageMeas ν lab S) (StageMixedV6.W0 A) Bst}
    {𝒞 : Type} [Countable 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
    {cell : ℕ → ℕ → ℤ → (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) → 𝒞}
    {hcell : ∀ N j m, Measurable (cell N j m)}
    {binOf : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒞 → Rc.𝒲}
    {hbin : ∀ N j (ζ : unitAreaLocus A),
      ∀ ω ∈ {w | lab w = lab ζ} ∩ (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs j,
        binOf N j ζ (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) cell N j ω) =
          (stageCR (atl D Wf) ν hνM hνC lab S Rc).ψ N j
            ((stageCR (atl D Wf) ν hνM hνC lab S Rc).mj N j ω)
            ((stageCR (atl D Wf) ν hνM hνC lab S Rc).ι j ω).1}
    {K : MixedConstants} {hd : K.dc.d = I.G.V.dV} {Es : Set (unitAreaLocus A)}
    {hE : MeasurableSet Es} {d₀ : ℕ} {O : MixTestObj (stageCR (atl D Wf) ν hνM hνC lab S Rc) d₀}
    {Tp : MixPar} {hOK : ∀ j, MeasurableSet {w | O.OK Tp j w}}
    {Gb : ℕ → Set (unitAreaLocus A)} {hGbm : ∀ j, MeasurableSet (Gb j)} {jl : ℕ}
    {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hKc : MeasurableSet Kc}
    {Gs : Set (unitAreaLocus A)} {hGs : MeasurableSet Gs}
    {Bad : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hBad : MeasurableSet Bad}
    {pm : ℕ} {M : PatchMsg (Pt := ℕ × (atl D Wf).𝒜) (StageMixedV6.W0 A) Bst
      (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs
      (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) cell) lab pm
      ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × (ℕ × (atl D Wf).𝒜) → Prop}
    {hOKp : ∀ i j, MeasurableSet {l | OKp i j l}}
    {ρ r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hcb : ContBd I.G (I.G.sec '' L₀) ρ r a)
    (hcpt : ∀ (j : ℕ) (ω : unitAreaLocus A), PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
      PlaqueAtlasT.hitReg (atl D Wf) j → PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kc →
        SL2.aSL (-(j : ℝ)) • ω ∈ L₀)
    (hgood : ∀ (N j : ℕ) (ω : unitAreaLocus A), ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS
        Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j → ω ∈ I.G.good)
    (hmsg : ∀ (N j : ℕ) (ω ω' : unitAreaLocus A), ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS
        Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j →
      ω' ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j → (mixSkel21 I (atl D Wf) ν hνM hνC
            lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).msg N j ω = (mixSkel21 I (atl D Wf) ν hνM
            hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).msg N j ω' →
        SameSheet I.G ρ r (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) (I.G.sec (SL2.aSL (-(j : ℝ)) • ω'))) :
    GridCont (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp) a (Real.sqrt I.G.V.dV * r) := by
  have hc : ∀ (N j : ℕ) (ω : unitAreaLocus A), ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc
      cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j →
      I.G.sec (SL2.aSL (-(j : ℝ)) • ω) ∈ I.G.sec '' L₀ := fun N j ω h =>
    ⟨_, hcpt j ω (ret_mixSkel21 h).1 (ret_mixSkel21 h).2.1, rfl⟩
  refine ⟨fun N j l ω ω' h h' hm x h1 h2 => ?_, fun N j ω ω' h h' hm =>
    nsq_sub_of_sheet hd hr (hmsg N j ω ω' h h' hm)⟩
  obtain ⟨η, rfl⟩ := rowCast_surj hd x
  have e := hcb j l ω ω' (hgood N j ω h.1) (hgood N j ω' h'.1) (hc N j ω h.1) (hc _ _ ω h.2)
    (hc N j ω' h'.1) (hc _ _ ω' h'.2) (hmsg N j ω ω' h.1 h'.1 hm) η
    (norm_of_nsq hd ha h1) (norm_of_nsq hd ha h2)
  show Real.exp l • flatCast I.G hd (flatOf I.G (γint I.G j (j + l) ω)⁻¹) =
    Real.exp l • flatCast I.G hd (flatOf I.G (γint I.G j (j + l) ω')⁻¹)
  rw [e]

end Mix

end Sat11Com
end RationalBilliards
