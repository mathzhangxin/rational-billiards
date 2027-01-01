/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.L717_HodgeGenerator
import RationalBilliards.Sec07_Leaves.L717_LiftsAndSheets

/-!
# Lemma 7.17 at a stage

`mkIn717F_stage36A`: Lemma 7.17 (tex 2709–2832) for the centred coordinates of a stage, from the
sheets of the maps `P_L` (tex 2763–2780), the structure of the algebra (tex 2729–2745) and the
spatial components (tex 2747–2761). `In717StageIn2` lists what is used at one label.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal MatrixGroups Matrix

namespace RationalBilliards
namespace Thm18
namespace Sheets717Stage2

open Dynamics Moduli GeomCoords StratumInputs Sheets717ModW SheetInputs
open _root_.RationalBilliards.Sheets717Hodge Thm18.Sheets717Scalar Thm18.Sheets717Hodge
open StageForecastV3 LabelMeas StratumExp ExperimentCore
open Centered Units2 SectionToBox Glue18 Meas77 RaysV3 BackwardMoments
open _root_.RationalBilliards.Ray717E Thm18.Ray717E Stage717
open Sheets717 In717Repair GeomIn717 Sheets717D
open Thm18.Sheets717Atlas SlicePL Sheets717PL
open scoped CompactlySupported BoundedContinuousFunction

set_option linter.unusedSectionVars false

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ}

/-! ### 1. The consumer for a coefficient equal to `xi0Ray` almost everywhere -/

/-- the coefficient `ξ₀` of the centred stage rays (the `B`-coefficient of the field over
`(0, 1)` of the ray at the centre, `0` if there is none; tex 2744–2745, 2749–2751) -/
noncomputable abbrev xiR (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) {dw dq : ℕ}
    (D : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (η : Measure (unitAreaLocus A))
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞) : I.G.Mt → ℝ :=
  RayStage.xi0Ray fun p => theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))

/-- **`In717F` for the centred stage coordinates from sheets for a coefficient `ξ0s` equal to
`xi0Ray` almost everywhere** (`hB` holds for it because it is an almost-everywhere statement). The
other hypotheses are the facts of the rays and of the charts. `hξeq` and the sheets are asked for
`ξ0s`. -/
noncomputable def mkIn717F_stage36A {dw dq : ℕ} {η : Measure (unitAreaLocus A)}
    {D : Measure (unitAreaLocus A) → I.CoordData dw dq}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    {hP : ProperModDeck I.G} [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η] [IsFiniteMeasure μ] [PolishSpace I.G.Mt]
    (I7 : Sec7Inputs I.G) (GD : GeomData I) (hdeck : I.G.DeckPermutesComponents)
    (hPm : Measurable Pf) (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hG : ∀ᵐ p ∂(I.G.lift η), SlicePL.GoodF (D η) Pf p) (hQK : ∀ v, (D η).ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw (D η) (Zs (D η) p) *ᵥ u) = Mw (D η) (Zs (D η) (γ • p)) *ᵥ u')
    (he : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ ((D η).e (Zs (D η) p)) =
        a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue)
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (hΘm : ∀ f : C_c(ℝ × ℝ × (Fin dq → ℝ), ℝ), Measurable fun p =>
      ∫ z, f z ∂(theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))))
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hPidem : ∀ᵐ p ∂(I.G.lift η), Pf (Z0 I p) * Pf (Z0 I p) = Pf (Z0 I p))
    (hPeq : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ v, Pf (Z0 I p) *ᵥ v = 0 →
      Pf (Z0 I (γ • p)) *ᵥ I.G.ρ γ v = 0)
    (QF : QFrame717 I η dq) (hQF : QF.ιQ = (D η).ιQ.mulVecLin)
    (hdataPos : ∀ α : ℝ, 0 ≤ α → ∀ Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ), Measurable Fv →
      (∀ᵐ p ∂(I.G.lift η), Fv p ∈ rayAlgebra (theta77 φ (PsiCL D lab p)
          (lcOf I (qcP Pf) η (qcP Pf p))) ∧ prRA (Fv p) = (1, α) ∧
        ∀ F ∈ rayAlgebra (theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))),
          prRA F = (1, α) → F = Fv p) →
      Nonempty (I.FieldOnePosDataD hP η α fun p => (Fv p).2.2.1))
    (hdataNeg : ∀ α : ℝ, α < 0 → ∀ Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ), Measurable Fv →
      (∀ᵐ p ∂(I.G.lift η), Fv p ∈ rayAlgebra (theta77 φ (PsiCL D lab p)
          (lcOf I (qcP Pf) η (qcP Pf p))) ∧ prRA (Fv p) = (1, α) ∧
        ∀ F ∈ rayAlgebra (theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))),
          prRA F = (1, α) → F = Fv p) →
      Nonempty (I.FieldOneNegDataD hP η α))
    (hsupp : η (μ.support)ᶜ = 0) (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hgen : ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂η) / T) atTop (𝓝 (∫ x, f x ∂μ)))
    (ξ0s : I.G.Mt → ℝ) (hξ0s : Measurable ξ0s)
    (hξ0e : ∀ᵐ p ∂(I.G.lift η), ξ0s p = xiR Pf D lab η φ p)
    (vc vh : I.G.Mt → Fin I.G.V.dV → ℝ) (hvc : Measurable vc) (hvh : Measurable vh)
    (hvc0 : ∀ y, vc y ≠ 0) (hvh0 : ∀ y, vh y ≠ 0)
    (hmin : ∀ q, I.G.harmQ q (vh q) ≤ I.G.harmQ q (vc q))
    (hξeq : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η),
      ξ0s (γ • p) • vh (γ • p) = ξ0s p • I.G.ρ γ (vh p))
    (hY : ∀ᵐ y ∂(I.G.lift η), I.G.YperpEventually y ∧ I.G.V.Ωf (vh y) (I.G.dev y).2 = 0)
    (hcf : CocycleFloor I.G) (ζ0n : I.G.Mt → ℝ) (hζ0 : Measurable ζ0n)
    (hζ0nn : ∀ y, 0 ≤ ζ0n y)
    (P0 : ℤ → I.G.Mt → I.G.Mt) (χ χ0 : I.G.Mt → ℝ) (hχ0 : Measurable χ0)
    (G₀ : Set I.G.Mt) (hG₀ : ∀ j, I.G.lift η (projRet hP j ⁻¹' G₀ᶜ) = 0)
    (hsheets : ∀ C : Set I.G.Mt, IsCompact C → ∃ (N : ℕ)
      (S : Fin N → ZeroOneSheetW hP η P0 vc vh ξ0s ζ0n χ χ0), C ∩ G₀ ⊆ ⋃ i, (S i).I) :
    In717F I η (qcP Pf) φ (PsiCL D lab) :=
  mkIn717FW hsupp hgood hgen
    (stageCF I7 GD hdeck hPm hPc hlab hG hQK hW he φ hΘm (Top36.τdD Pf GD hdeck hPm)
      (Top36.ae_qcP_deckD Pf GD hdeck hPm hPc η hcompl hPidem hPeq)) QF
    { hag1 := (stageRF hP hlab (hG.mono fun _ h => h.1) hQK QF hQF φ hΘm hdataPos
        hdataNeg).hag1
      hdataPos := hdataPos
      hdataNeg := hdataNeg
      hag0 := (stageRF hP hlab (hG.mono fun _ h => h.1) hQK QF hQF φ hΘm hdataPos
        hdataNeg).hag0
      ξ0 := ξ0s
      hξ0 := hξ0s
      hB := by
        filter_upwards [(stageRF hP hlab (hG.mono fun _ h => h.1) hQK QF hQF φ hΘm hdataPos
          hdataNeg).hB, hξ0e] with p h1 h2 hk b d hbd
        rw [h2]
        exact h1 hk b d hbd }
    vc vh hvc hvh hvc0 hvh0 hmin hξeq hY hcf ζ0n hζ0 hζ0nn P0 χ χ0 hχ0 G₀ hG₀ hsheets

/-- the exact deck equivariance passes to a coefficient equal almost everywhere (the lift of
`η` is deck invariant, `StratumInputs.ae_deck_of_ae`) -/
lemma hξeq_congr_ae {η : Measure (unitAreaLocus A)} {ξ ξ' : I.G.Mt → ℝ}
    {vh : I.G.Mt → Fin I.G.V.dV → ℝ} (hee : ∀ᵐ p ∂(I.G.lift η), ξ' p = ξ p)
    (h : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ξ (γ • p) • vh (γ • p) = ξ p • I.G.ρ γ (vh p))
    (γ : I.G.Γ) :
    ∀ᵐ p ∂(I.G.lift η), ξ' (γ • p) • vh (γ • p) = ξ' p • I.G.ρ γ (vh p) := by
  filter_upwards [hee, I.ae_deck_of_ae η γ hee, h γ] with p h1 h2 h3
  rw [h1, h2]
  exact h3

/-! ### 2. The sheets, in the two cases of tex 2740–2745 -/

section Sheets

variable {dw dq : ℕ} {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}

/-- the deck-saturated set of good frames is invariant under the diagonal flow (`NFrame` is read
at the normalized centre `Z0`, on the same component) -/
lemma aSL_mem_TN {D : I.CoordData dw dq} (s : ℝ) (p : I.G.Mt) (hp : p ∈ TN D) :
    SL2.aSL s • p ∈ TN D := by
  refine ⟨aSL_mem_TW s p hp.1, fun γ => ?_⟩
  have h : NFrame D (γ • p) := hp.2 γ
  rw [I.G.deck_comm]
  unfold NFrame at h ⊢
  rw [Z0_aSL]
  exact ⟨comp_aSL_complete h.1 s, h.2⟩

/-- the moving-origin component is measurable -/
lemma measurable_xiCoord (D : I.CoordData dw dq) {B : I.G.Mt → ℝ} (hB : Measurable B) (α : ℝ) :
    Measurable (xiCoord D B α) := by
  have hc := measurable_coordsN D
  show Measurable fun x => Real.exp (coordsN D x).1.1 * (B x + α * (coordsN D x).1.2.1)
  exact hc.fst.fst.exp.mul (hB.add (measurable_const.mul hc.fst.snd.fst))

/-- **The set `E`, constructed**: a property that holds `η̃`-almost everywhere and passes from
`a_n p` back to `p` (in particular a property invariant under the diagonal flow) holds on a
measurable set that has full measure for **every** `η̃_j = (a_{-j})_* η̃` (`E` is the set of
points with some forward image `a_n x`, `n ∈ ℕ`, outside a measurable null set carrying the
exceptions; `η̃_j Eᶜ ≤ η̃ N = 0` by taking `n = j`). -/
theorem exists_E_of_ae_flow {η : Measure (unitAreaLocus A)} {P : I.G.Mt → Prop}
    (hP : ∀ᵐ p ∂(I.G.lift η), P p)
    (hinv : ∀ (n : ℕ) (p : I.G.Mt), P (SL2.aSL (n : ℝ) • p) → P p) :
    ∃ E : Set I.G.Mt, MeasurableSet E ∧ (∀ j : ℕ, rhoLift I.G η j Eᶜ = 0) ∧ ∀ x ∈ E, P x := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  have hm : ∀ s : ℝ, Measurable fun p : I.G.Mt => SL2.aSL s • p := fun s =>
    (I.G.continuous_smul_const (SL2.aSL s)).measurable
  have hEm : MeasurableSet (⋃ n : ℕ, (fun p : I.G.Mt => SL2.aSL (n : ℝ) • p) ⁻¹' Nᶜ) :=
    MeasurableSet.iUnion fun n => hm _ hNm.compl
  refine ⟨_, hEm, fun j => ?_, fun x hx => ?_⟩
  · rw [rhoLift_natCast, I.G.lift_map_smul, Measure.map_apply (hm _) hEm.compl]
    refine measure_mono_null (fun y hy => ?_) hN0
    have hyN : SL2.aSL (j : ℝ) • SL2.aSL (-(j : ℝ)) • y ∈ N := by
      by_contra hcon
      exact hy (mem_iUnion.2 ⟨j, hcon⟩)
    rwa [← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul] at hyN
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    refine hinv n x ?_
    by_contra hcon
    exact hn (hNsub hcon)

/-- the set `E` for the good locus (which is invariant under the diagonal flow) -/
theorem exists_goodE {η : Measure (unitAreaLocus A)} (hgood : ∀ᵐ x ∂η, x ∈ I.G.good) :
    ∃ E : Set I.G.Mt, MeasurableSet E ∧ (∀ j : ℕ, rhoLift I.G η j Eᶜ = 0) ∧
      ∀ x ∈ E, I.G.pr x ∈ I.G.good :=
  exists_E_of_ae_flow (StratumCharts.ae_lift_of_ae I.G η hgood) fun n p hp => by
    rw [I.G.pr_smul] at hp
    exact (I.G.smul_mem_good_iff _ _).1 hp

/-- **The sheets from the atlas, with the deck invariance of `χ` asked only where it is used**:
the field `chi_eq` of the sheets is `hχret` (on `G₀`, `χ x = χ (retBack j x)`), instead of being
derived from an invariance of `χ` under the deck group at **every** point of the cover. Same proof
otherwise. -/
theorem hsheetsW_of_atlas_ret {hP : ProperModDeck I.G} {η : Measure (unitAreaLocus A)}
    (𝒜 : SheetAtlas I.G) {D : I.CoordData dw dq} {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)}
    {B : I.G.Mt → ℝ} {vc vh : I.G.Mt → Fin I.G.V.dV → ℝ} {ξ0 ζ0n : I.G.Mt → ℝ}
    (hF0 : ∀ x, (Fv x).1 = 0) (hFα : ∀ x, (Fv x).2.1 = 1) (hFB : ∀ x, (Fv x).2.2.1 = B x)
    (hBc : ∀ x y, qcP Pf x = qcP Pf y → B x = B y)
    (hvc : ∀ x y, qcP Pf x = qcP Pf y → vc x = vc y)
    {G₀ : Set I.G.Mt} (hG₀m : MeasurableSet G₀)
    (hgd : ∀ x ∈ G₀, I.G.pr x ∈ I.G.good ∧ x ∈ deckComplete I.G ∧ GoodF D Pf x)
    (hvn : ∀ x ∈ G₀, ‖D.e (Zs D x)‖ ≤ ‖vc x‖)
    (heq : ∀ x ∈ G₀, ∀ j : ℕ,
      (ξ0 (SL2.aSL (j : ℝ) • x) = xiCoord D B 1 (SL2.aSL (j : ℝ) • x) ∧
        SL2.aSL (j : ℝ) • x ∈ eqvGood vh ξ0) ∧
      ∀ L : ℤ, ξ0 (SL2.aSL (j : ℝ) • PLglob D Pf (fun y => GfFlow Fv L y) x) =
          xiCoord D B 1 (SL2.aSL (j : ℝ) • PLglob D Pf (fun y => GfFlow Fv L y) x) ∧
        SL2.aSL (j : ℝ) • PLglob D Pf (fun y => GfFlow Fv L y) x ∈ eqvGood vh ξ0)
    (hζb : ∀ x ∈ G₀, ∀ j : ℕ,
      ‖Real.exp (coordsN D x).1.1 • (D.ιQ *ᵥ (Fv x).2.2.2)‖ ≤ zetaP hP ζ0n j x)
    (hang : ∀ i : 𝒜.ι, ∃ κ' : ℝ, 0 ≤ κ' ∧ ∀ x ∈ 𝒜.In i ∩ G₀, ∀ j : ℕ,
      ‖vc (SL2.aSL (j : ℝ) • x)‖ ≤ κ' * ‖vh (SL2.aSL (j : ℝ) • x)‖)
    (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hPm : Measurable Pf) (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    (hgood : ∀ᵐ p ∂(I.G.lift η), GoodF D Pf p)
    {β : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ))}
    {lc : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
    (hdis : IsFiberDisintegration (I.G.lift η) (qcP Pf) β lc)
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) → I.G.Mt)
    (hΨ : ∀ᵐ p ∂(I.G.lift η), Ψ p = PsiN D p)
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lc (qcP Pf p) = c • ((theta77 φ (Ψ p) (lc (qcP Pf p))).prod
        (volume : Measure (Fin (dw + 1) → ℝ))).map (Ψ p))
    (hFvm : Measurable Fv) (hFv : ∀ x y, qcP Pf x = qcP Pf y → Fv x = Fv y)
    {χ : I.G.Mt → ℝ} (hχm : Measurable χ) (hχ : ∀ x y, qcP Pf x = qcP Pf y → χ x = χ y)
    (hχret : ∀ x ∈ G₀, ∀ j : ℕ, χ x = χ (retBack hP j x))
    (hχdef : ∀ᵐ p ∂(I.G.lift η), ∀ T, MeasurableSet T →
      theta77 φ (Ψ p) (lc (qcP Pf p)) (GfFlow Fv 1 p '' T) =
        ENNReal.ofReal (Real.exp (χ p)) * theta77 φ (Ψ p) (lc (qcP Pf p)) T)
    {C : Set I.G.Mt} (hC : IsCompact C) :
    ∃ (N : ℕ) (S : Fin N → ZeroOneSheetW hP η
        (fun L => PLglob D Pf (fun x => GfFlow Fv L x)) vc vh ξ0 ζ0n χ χ),
      C ∩ G₀ ⊆ ⋃ k, (S k).I := by
  obtain ⟨F, hF⟩ := 𝒜.cover C hC
  have hfld : ∀ x ∈ G₀, ∀ j : ℕ, |xiCoord D B 1 x| * ‖D.e (Zs D x)‖ ≤ |xiW vc vh ξ0 j x| ∧
      ∀ L : ℤ, xiW vc vh ξ0 j (PLglob D Pf (fun y => GfFlow Fv L y) x) =
        Real.exp L * xiW vc vh ξ0 j x := fun x hx j => by
    obtain ⟨h1, h2⟩ := xiW_fields hPc hF0 hFα hFB hBc hvc j (hgd x hx).2.2
      (heq x hx j).1.1 (heq x hx j).1.2 (hvn x hx)
    exact ⟨h1, fun L => h2 L ((heq x hx j).2 L).1 ((heq x hx j).2 L).2⟩
  refine ⟨F.card, fun k =>
    { I := 𝒜.In (F.equivFin.symm k).1 ∩ G₀
      O := 𝒜.Out (F.equivFin.symm k).1
      measurableSet_I := (𝒜.mIn _).inter hG₀m
      measurableSet_O := 𝒜.mOut _
      I_subset_O := inter_subset_left.trans (𝒜.sub _)
      injOn_O := 𝒜.inj _
      O_cpt := 𝒜.cpt _
      δ := 𝒜.δ _
      δ_pos := 𝒜.hδ _
      κ := (hang (F.equivFin.symm k).1).choose
      κ_nonneg := (hang (F.equivFin.symm k).1).choose_spec.1
      angle := (hang (F.equivFin.symm k).1).choose_spec.2
      margin := fun L j x hx hlt => by
        refine PLglob_mem_Out 𝒜 hF0 hFα hFB L _ hx.1 (hgd x hx.2).2.1 (hgd x hx.2).2.2
          (le_of_lt (lt_of_le_of_lt ?_ hlt))
        have h1 := (hfld x hx.2 j).1
        have h2 := hζb x hx.2 j
        gcongr
      PLm := fun L j E hE _ =>
        PLm_of_fibers I7 η hPc hgood hdis φ Ψ hΨ h77 (GfFlow Fv L)
          (fun x y h => by simp only [GfFlow, hFv x y h])
          (fun x s b => GfFlow_shift Fv L x s b) hχm hχ (L : ℝ)
          (hmult_flow (Θp := fun p => theta77 φ (Ψ p) (lc (qcP Pf p))) (I.G.lift η) hχdef L)
          (fun E hE => hPE_flow GD D hPm hPc hFvm hFv L E hE) j hE
      chi_eq := fun j x hx => hχret x hx.2 j
      PLξ := fun L j x hx => (hfld x hx.2 j).2 L }, ?_⟩
  rintro x ⟨hxC, hxG⟩
  obtain ⟨i, hiF, hxi⟩ := mem_iUnion₂.1 (hF ⟨hxC, (hgd x hxG).1⟩)
  refine mem_iUnion.2 ⟨F.equivFin ⟨i, hiF⟩, ?_⟩
  show x ∈ 𝒜.In (F.equivFin.symm (F.equivFin ⟨i, hiF⟩)).1 ∩ G₀
  rw [Equiv.symm_apply_apply]
  exact ⟨hxi, hxG⟩

/-- **The sheets at a stage**, with the deck invariance of `χ` asked on the set `E` only (see
`hsheetsW_of_atlas_ret`). Same proof otherwise. -/
theorem stage_sheetsW_ret {hP : ProperModDeck I.G} {η : Measure (unitAreaLocus A)}
    (𝒜 : SheetAtlas I.G) {D : I.CoordData dw dq} {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)}
    {B : I.G.Mt → ℝ} {W : I.G.Mt → Submodule ℝ (Fin I.G.V.dV → ℝ)}
    {vc vh : I.G.Mt → Fin I.G.V.dV → ℝ} {ξ0 ζ0n : I.G.Mt → ℝ}
    (hF0 : ∀ x, (Fv x).1 = 0) (hFα : ∀ x, (Fv x).2.1 = 1) (hFB : ∀ x, (Fv x).2.2.1 = B x)
    (hBc : ∀ x y, qcP Pf x = qcP Pf y → B x = B y)
    (hvc : ∀ x y, qcP Pf x = qcP Pf y → vc x = vc y)
    {T : Set I.G.Mt} (hT : ∀ (γ : I.G.Γ) p, p ∈ T → γ • p ∈ T)
    (hW : ∀ (γ : I.G.Γ), ∀ p ∈ T, ∀ w ∈ W p, I.G.ρ γ w ∈ W (γ • p))
    (hWa : ∀ (s : ℝ) q, W (SL2.aSL s • q) = W q)
    (hcls : ∀ q ∈ T, vh q - vc q ∈ W q)
    (hmin : ∀ q ∈ T, ∀ w ∈ W q, I.G.harmQ q (vh q) ≤ I.G.harmQ q (vh q + w))
    (hgη : ∀ᵐ x ∂η, x ∈ I.G.good) {E : Set I.G.Mt} (hEm : MeasurableSet E)
    (hE : ∀ j : ℕ, rhoLift I.G η j Eᶜ = 0)
    (hEgd : ∀ x ∈ E, I.G.pr x ∈ I.G.good ∧ x ∈ deckComplete I.G ∧ GoodF D Pf x)
    (hEvn : ∀ x ∈ E, ‖D.e (Zs D x)‖ ≤ ‖vc x‖)
    (hEξ : ∀ x ∈ E, ∀ j : ℕ,
      ξ0 (SL2.aSL (j : ℝ) • x) = xiCoord D B 1 (SL2.aSL (j : ℝ) • x))
    (hEeq : ∀ x ∈ E, ∀ j : ℕ,
      SL2.aSL (j : ℝ) • x ∈ T ∧ SL2.aSL (j : ℝ) • x ∈ eqvModW W vc ξ0)
    (hEζ : ∀ x ∈ E, ∀ j : ℕ,
      ‖Real.exp (coordsN D x).1.1 • (D.ιQ *ᵥ (Fv x).2.2.2)‖ ≤ zetaP hP ζ0n j x)
    (hangle : ∀ i : 𝒜.ι, ∃ κ' : ℝ, 0 ≤ κ' ∧ ∀ x ∈ 𝒜.In i ∩ E, ∀ w ∈ W x,
      ‖vc x‖ ≤ κ' * ‖vc x + w‖)
    (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hPm : Measurable Pf) (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    (hgood : ∀ᵐ p ∂(I.G.lift η), GoodF D Pf p)
    {β : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ))}
    {lc : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}
    (hdis : IsFiberDisintegration (I.G.lift η) (qcP Pf) β lc)
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) → I.G.Mt)
    (hΨ : ∀ᵐ p ∂(I.G.lift η), Ψ p = PsiN D p)
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lc (qcP Pf p) = c • ((theta77 φ (Ψ p) (lc (qcP Pf p))).prod
        (volume : Measure (Fin (dw + 1) → ℝ))).map (Ψ p))
    (hFvm : Measurable Fv) (hFv : ∀ x y, qcP Pf x = qcP Pf y → Fv x = Fv y)
    {χ : I.G.Mt → ℝ} (hχm : Measurable χ) (hχ : ∀ x y, qcP Pf x = qcP Pf y → χ x = χ y)
    (hEχ : ∀ x ∈ E, ∀ j : ℕ, χ x = χ (retBack hP j x))
    (hχdef : ∀ᵐ p ∂(I.G.lift η), ∀ T, MeasurableSet T →
      theta77 φ (Ψ p) (lc (qcP Pf p)) (GfFlow Fv 1 p '' T) =
        ENNReal.ofReal (Real.exp (χ p)) * theta77 φ (Ψ p) (lc (qcP Pf p)) T) :
    ∃ G₀ : Set I.G.Mt, MeasurableSet G₀ ∧ (∀ j, I.G.lift η (projRet hP j ⁻¹' G₀ᶜ) = 0) ∧
      ∀ C : Set I.G.Mt, IsCompact C → ∃ (N : ℕ) (S : Fin N → ZeroOneSheetW hP η
        (fun L => PLglob D Pf (fun x => GfFlow Fv L x)) vc vh ξ0 ζ0n χ χ),
        C ∩ G₀ ⊆ ⋃ k, (S k).I := by
  obtain ⟨G₀, hG₀m, hG₀E, hG₀⟩ := exists_G₀_PLglob (hP := hP) I7 GD hPm hPc hgood hdis φ Ψ hΨ
    h77 hFvm hFv hχm hχ hχdef hgη hEm hE
  refine ⟨G₀, hG₀m, hG₀, fun C hC => ?_⟩
  have hmem : ∀ x ∈ E, ∀ j : ℕ, SL2.aSL (j : ℝ) • x ∈ eqvGood vh ξ0 :=
    fun x hx j => mem_eqvGood_of_minimal hT hW hcls hmin (hEeq x hx j).1 (hEeq x hx j).2
  exact hsheetsW_of_atlas_ret 𝒜 hF0 hFα hFB hBc hvc hG₀m
    (fun x hx => hEgd x (hG₀E x hx).1) (fun x hx => hEvn x (hG₀E x hx).1)
    (fun x hx j => ⟨⟨hEξ x (hG₀E x hx).1 j, hmem x (hG₀E x hx).1 j⟩,
      fun L => ⟨hEξ _ ((hG₀E x hx).2 L) j, hmem _ ((hG₀E x hx).2 L) j⟩⟩)
    (fun x hx j => hEζ x (hG₀E x hx).1 j)
    (fun i => by
      obtain ⟨κ', h0, h⟩ := hangle i
      exact ⟨κ', h0, fun x hx j => angle_of_class hWa hvc
        (hcls _ (hEeq x (hG₀E x hx.2).1 j).1) (h x ⟨hx.1, (hG₀E x hx.2).1⟩)⟩)
    I7 GD hPm hPc hgood hdis φ Ψ hΨ h77 hFvm hFv hχm hχ
    (fun x hx j => hEχ x (hG₀E x hx).1 j) hχdef hC

/-- **The sheet data consumed by `mkIn717F_stage36A`** (an output package: every instance in
this file is constructed, `sheetPack_zero`, `sheetPack_field`): a coefficient `ξ0s` equal to the
coefficient `ξR` of the centred rays almost everywhere, a chart generator `vc`, and the sheets
`Sheets717ModW.ZeroOneSheetW` for them covering the good part of every compact set. -/
structure SheetPack (hP : ProperModDeck I.G) (η : Measure (unitAreaLocus A))
    (vh : I.G.Mt → Fin I.G.V.dV → ℝ) (ξR : I.G.Mt → ℝ) where
  ξ0s : I.G.Mt → ℝ
  hξ0s : Measurable ξ0s
  hξ0e : ∀ᵐ p ∂(I.G.lift η), ξ0s p = ξR p
  vc : I.G.Mt → Fin I.G.V.dV → ℝ
  hvc : Measurable vc
  hvc0 : ∀ y, vc y ≠ 0
  hmin : ∀ q, I.G.harmQ q (vh q) ≤ I.G.harmQ q (vc q)
  ζ0n : I.G.Mt → ℝ
  hζ0 : Measurable ζ0n
  hζ0nn : ∀ y, 0 ≤ ζ0n y
  P0 : ℤ → I.G.Mt → I.G.Mt
  χ : I.G.Mt → ℝ
  χ0 : I.G.Mt → ℝ
  hχ0 : Measurable χ0
  G₀ : Set I.G.Mt
  hG₀ : ∀ j, I.G.lift η (projRet hP j ⁻¹' G₀ᶜ) = 0
  hsheets : ∀ C : Set I.G.Mt, IsCompact C → ∃ (N : ℕ)
    (S : Fin N → ZeroOneSheetW hP η P0 vc vh ξ0s ζ0n χ χ0), C ∩ G₀ ⊆ ⋃ i, (S i).I

/-- **The sheets when the coefficient vanishes almost everywhere** (the case in which the ray
algebra has no field over `(0, 1)`, tex 2743–2745): `ξ0s = 0`, `P_L = id`, `χ = 0`, the atlas
sheets cut by the set `E` of `exists_goodE` (`Sheets717ModW.trivial_sheets`).  No hypothesis on
a field or on a lift. -/
theorem sheetPack_zero {hP : ProperModDeck I.G} {η : Measure (unitAreaLocus A)}
    (𝒜 : SheetAtlas I.G) {vh : I.G.Mt → Fin I.G.V.dV → ℝ} (hvh : Measurable vh)
    (hvh0 : ∀ y, vh y ≠ 0) {ξR : I.G.Mt → ℝ}
    (hzero : ∀ᵐ p ∂(I.G.lift η), ξR p = 0) (hgη : ∀ᵐ x ∂η, x ∈ I.G.good) :
    Nonempty (SheetPack hP η vh ξR) := by
  obtain ⟨E, hEm, hE, hEg⟩ := exists_goodE hgη
  exact
  ⟨{ ξ0s := fun _ => 0
     hξ0s := measurable_const
     hξ0e := hzero.mono fun _ h => h.symm
     vc := vh
     hvc := hvh
     hvc0 := hvh0
     hmin := fun _ => le_rfl
     ζ0n := fun _ => 0
     hζ0 := measurable_const
     hζ0nn := fun _ => le_rfl
     P0 := fun _ => id
     χ := fun _ => 0
     χ0 := fun _ => 0
     hχ0 := measurable_const
     G₀ := E
     hG₀ := fun j => by
       rw [← Measure.map_apply (measurable_projRet hP j) hEm.compl, map_projRet hP η hgη j,
         ← rhoLift_natCast]
       exact hE j
     hsheets := fun C hC => by
       obtain ⟨N, S, hS⟩ := trivial_sheets (hP := hP) (η := η) 𝒜 (v := vh)
         (ξ0 := fun _ => 0) (ζ0n := fun _ => 0) hEm hEg
         (fun x _ j => Set.indicator_apply_eq_zero.2 fun _ => rfl) hC
       exact ⟨N, fun k => (S k).toW, hS⟩ }⟩

/-- **The inputs of the step `r = 0`, `α = 1` when a field over `(0, 1)` exists** (tex 2743–2780),
for the coordinate datum `D` of the label and the atlas `𝒜`.  Classes: (G) geometric, earlier
statement or step of the paper, (D) definition, (C) choice.
* `Fv`, `hFvm`, `hFv`, `hF0`, `hFα`: the field `(0, 1·t + B, D)` of the ray of the enlarged coset
  in the coordinates (7.7) `PsiN D`, constant on enlarged cosets ("Each vector has a unique lift",
  tex 2744–2745; "using the same frame on the whole enlarged fiber", tex 2748). Its measurable
  choice from the centred family is step "The algebra is measurable in the ray" (tex 2734–2739):
  not derived here.
* `hlink` (tex 2749–2751: "The two spatial components of the field at the moving origin are, by
  (7.8), `ξ_j = e^h (B + α t)`"): almost everywhere the coefficient of the centred ray is the
  moving-origin component (proved in `FieldZeroOneRay.toAe` from `Stage717.xi0Ray_PsiC_eq`).
* `β`, `lc`, `hdis` (D: the disintegration of `η̃` along enlarged cosets, e.g. `lcOf`,
  `StageRaysV3.lcOf_spec`), `h77` ((7.7) for the coordinates `PsiN D`).
* `χ`, `hχm`, `hχ`, `hχdef` (D, tex 2771: "`χ` is the logarithmic image multiplier at parameter one
  on each fiber"; a measurable function of the enlarged coset), and `hEχ` on `E` (tex 2777: "The
  multiplier is unchanged under recentering or transport").
* `ζ0n`, `hζ0`, `hζ0nn` (D: the norm of `ζ_0`, tex 2751–2753).
* `E`, `hEm`, `hE` (D): one measurable set of full measure for every `η̃_j`, on which, pointwise:
  `hET` (D: good frames at all deck translates, plane equivariance), `hEgd` (good point, complete
  components at all deck translates, `GoodF`), `hEeq` (tex 2744–2745, 2760: the field `ξ v_c` is
  deck equivariant modulo the free directions `W`; for the coefficient of the centred rays this is
  proved almost everywhere for `η̃`, `Sheets717Scalar.ae_mem_eqvModW_xi0Ray`), `hEζ` (D, tex 2752:
  `ζ_j = e^{-j} ζ_0`), `horth` (D/C, tex 2747–2748: "shortest representative"; the chart direction
  is orthogonal to `W`). This pointwise form is an intermediate structure: `FieldZeroOneAe.toIn`
  constructs it (the set `E`, `ζ0n`, `hEeq`, `hEζ`, `hEχ`) from the almost-everywhere form, all
  conditions on `E` being invariant under the diagonal flow (`η̃_j = (a_{-j})_* η̃`). -/
structure FieldZeroOneIn (hP : ProperModDeck I.G)
    (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) (D : I.CoordData dw dq)
    (η : Measure (unitAreaLocus A)) (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞) (𝒜 : SheetAtlas I.G)
    (ξR : I.G.Mt → ℝ) where
  Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)
  hFvm : Measurable Fv
  hFv : ∀ x y, qcP Pf x = qcP Pf y → Fv x = Fv y
  hF0 : ∀ x, (Fv x).1 = 0
  hFα : ∀ x, (Fv x).2.1 = 1
  hlink : ∀ᵐ p ∂(I.G.lift η), ξR p = xiCoord D (fun x => (Fv x).2.2.1) 1 p
  β : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ))
  lc : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt
  hdis : IsFiberDisintegration (I.G.lift η) (qcP Pf) β lc
  h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
    lc (qcP Pf p) = c • ((theta77 φ (PsiN D p) (lc (qcP Pf p))).prod
      (volume : Measure (Fin (dw + 1) → ℝ))).map (PsiN D p)
  χ : I.G.Mt → ℝ
  hχm : Measurable χ
  hχ : ∀ x y, qcP Pf x = qcP Pf y → χ x = χ y
  hχdef : ∀ᵐ p ∂(I.G.lift η), ∀ T, MeasurableSet T →
    theta77 φ (PsiN D p) (lc (qcP Pf p)) (GfFlow Fv 1 p '' T) =
      ENNReal.ofReal (Real.exp (χ p)) * theta77 φ (PsiN D p) (lc (qcP Pf p)) T
  ζ0n : I.G.Mt → ℝ
  hζ0 : Measurable ζ0n
  hζ0nn : ∀ y, 0 ≤ ζ0n y
  E : Set I.G.Mt
  hEm : MeasurableSet E
  hE : ∀ j : ℕ, rhoLift I.G η j Eᶜ = 0
  hET : E ⊆ TN D
  hEgd : ∀ x ∈ E, I.G.pr x ∈ I.G.good ∧ x ∈ deckComplete I.G ∧ GoodF D Pf x
  hEeq : ∀ x ∈ E, x ∈ eqvModW (WOf D) (vcOf D) (xiCoord D (fun x => (Fv x).2.2.1) 1)
  hEζ : ∀ x ∈ E, ∀ j : ℕ,
    ‖Real.exp (coordsN D x).1.1 • (D.ιQ *ᵥ (Fv x).2.2.2)‖ ≤ zetaP hP ζ0n j x
  horth : ∀ x ∈ E, ∀ w ∈ WOf D x, vcOf D x ⬝ᵥ w = 0
  hEχ : ∀ x ∈ E, ∀ j : ℕ, χ x = χ (retBack hP j x)

/-- **The sheets when a field over `(0, 1)` exists**: `ξ0s = xiCoord D B 1`, the pinned maps
`P_L = PLglob D Pf (g_L)`, `χ0 = χ`, the generators `vcOf D`, `vhOf D`; margin, (7.10), the
multiplier identity and the finite cover are proved (`stage_sheetsW_ret` with `W = WOf D`,
`T = TN D`). -/
theorem sheetPack_field {hP : ProperModDeck I.G} {D : I.CoordData dw dq}
    {η : Measure (unitAreaLocus A)} {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞} {𝒜 : SheetAtlas I.G}
    {ξR : I.G.Mt → ℝ} (H : FieldZeroOneIn hP Pf D η φ 𝒜 ξR) (I7 : Sec7Inputs I.G)
    (GD : GeomData I) (hPm : Measurable Pf)
    (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p') (hV : 0 < I.G.V.dV)
    (hgη : ∀ᵐ x ∂η, x ∈ I.G.good) (hG : ∀ᵐ p ∂(I.G.lift η), GoodF D Pf p) :
    Nonempty (SheetPack hP η (vhOf D) ξR) := by
  have hBc : ∀ x y, qcP Pf x = qcP Pf y → (H.Fv x).2.2.1 = (H.Fv y).2.2.1 :=
    fun x y h => by rw [H.hFv x y h]
  have hvc : ∀ x y, qcP Pf x = qcP Pf y → vcOf D x = vcOf D y :=
    fun _ _ h => vcOf_eq_of_qcP D h
  obtain ⟨G₀, -, hG₀, hsh⟩ := stage_sheetsW_ret (hP := hP) (η := η) 𝒜 (D := D)
    (Fv := H.Fv) (B := fun x => (H.Fv x).2.2.1) (W := WOf D) (vc := vcOf D) (vh := vhOf D)
    (ξ0 := xiCoord D (fun x => (H.Fv x).2.2.1) 1) (ζ0n := H.ζ0n) H.hF0 H.hFα (fun _ => rfl)
    hBc hvc (T := TN D) (fun γ p hp => smul_mem_TN γ p hp)
    (fun γ p hp => rho_mem_WOf_of_TW γ p hp.1) (WOf_aSL D)
    (fun q _ => vhOf_cls D q) (fun _ hq => vhOf_min D (nframe_of_mem_TN hq))
    hgη H.hEm H.hE H.hEgd
    (fun x hx => norm_e_le_vcOf D (nframe_of_mem_TN (H.hET hx)).complete0)
    (fun _ _ _ => rfl)
    (fun x hx _ => ⟨aSL_mem_TN _ _ (H.hET hx),
      aSL_mem_eqvModW_xiCoord D hBc 1 (WOf_aSL D) hvc _ (H.hEeq x hx)⟩)
    H.hEζ
    (fun i => hangle_of_orth (S := 𝒜.In i ∩ H.E) fun x hx w hw => H.horth x hx.2 w hw)
    I7 GD hPm hPc hG H.hdis φ (fun p => PsiN D p) (ae_of_all _ fun _ => rfl) H.h77 H.hFvm
    H.hFv H.hχm H.hχ H.hEχ H.hχdef
  exact ⟨{ ξ0s := xiCoord D (fun x => (H.Fv x).2.2.1) 1
           hξ0s := measurable_xiCoord D H.hFvm.snd.snd.fst 1
           hξ0e := H.hlink.mono fun _ h => h.symm
           vc := vcOf D
           hvc := measurable_vcOf D
           hvc0 := vcOf_ne_zero D hV
           hmin := harmQ_vhOf_le D
           ζ0n := H.ζ0n
           hζ0 := H.hζ0
           hζ0nn := H.hζ0nn
           P0 := fun L => PLglob D Pf (fun x => GfFlow H.Fv L x)
           χ := H.χ
           χ0 := H.χ
           hχ0 := H.hχm
           G₀ := G₀
           hG₀ := hG₀
           hsheets := hsh }⟩

/-- membership in the locus of equivariance modulo `W` passes to a coefficient equal almost
everywhere (the deck group is countable and the lift of `η` is deck invariant) -/
lemma ae_mem_eqvModW_congr {η : Measure (unitAreaLocus A)}
    {W : I.G.Mt → Submodule ℝ (Fin I.G.V.dV → ℝ)} {v : I.G.Mt → Fin I.G.V.dV → ℝ}
    {ξ ξ' : I.G.Mt → ℝ} (hee : ∀ᵐ p ∂(I.G.lift η), ξ' p = ξ p)
    (h : ∀ᵐ p ∂(I.G.lift η), p ∈ eqvModW W v ξ) :
    ∀ᵐ p ∂(I.G.lift η), p ∈ eqvModW W v ξ' := by
  filter_upwards [hee, ae_all_iff.2 fun γ : I.G.Γ => I.ae_deck_of_ae η γ hee, h] with p h1 h2 h3
  refine ⟨h3.1, fun γ => ?_⟩
  rw [h1, h2 γ]
  exact h3.2 γ

/-- the norm of the `Q`-component of the field at the moving origin, `‖ζ‖ = ‖e^h ι_Q d‖` (tex
2749–2751, with `r = 0`) -/
noncomputable def zetaN (D : I.CoordData dw dq) (Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ))
    (y : I.G.Mt) : ℝ :=
  ‖Real.exp (coordsN D y).1.1 • (D.ιQ *ᵥ (Fv y).2.2.2)‖

lemma measurable_zetaN (D : I.CoordData dw dq) {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)}
    (hFvm : Measurable Fv) : Measurable (zetaN D Fv) := by
  have hc := measurable_coordsN D
  have hmv : Measurable fun y => D.ιQ *ᵥ (Fv y).2.2.2 :=
    (continuous_const.matrix_mulVec continuous_id).measurable.comp hFvm.snd.snd.snd
  exact (hc.fst.fst.exp.smul hmv).norm

/-- `‖ζ‖` along the diagonal flow: `‖ζ(a_s q)‖ = e^s ‖ζ(q)‖` (`h` moves by `s`, the field is
read on the enlarged coset) -/
lemma zetaN_aSL (D : I.CoordData dw dq) {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)}
    (hFv : ∀ x y, qcP Pf x = qcP Pf y → Fv x = Fv y) (s : ℝ) (q : I.G.Mt) :
    zetaN D Fv (SL2.aSL s • q) = Real.exp s * zetaN D Fv q := by
  simp only [zetaN, SheetInputs.coordsN_aSL, hFv _ _ (SlicePL.qcP_aSL s q), norm_smul,
    Real.norm_eq_abs, Real.abs_exp]
  rw [Real.exp_add]
  ring

/-- **The inputs of the step `r = 0`, `α = 1` when a field over `(0, 1)` exists, almost
everywhere form** (no set `E`, no equivariance hypothesis on the coefficient).  Fields `Fv` …
`hχdef`: as in `FieldZeroOneIn` (classified there).  Instead of `ζ0n`, `E` and the pointwise
conditions on `E`:
* `hdeckχ` (tex 2777 "The multiplier is unchanged under recentering or transport"): almost
  everywhere `χ` has the same value at all deck translates (an almost-everywhere statement: nothing
  is asked of `χ` at the points where the deck action does not respect the cosets);
* `hζdeck` (tex 2744–2745 "Each vector has a unique lift, hence its field is equivariant", with
  `StratumInputs.Cover.ρ_K`: the deck matrices fix `K ⊇ ι_Q Q`): almost everywhere the norm
  `‖ζ‖ = ‖e^h ι_Q d‖` of the `Q`-component of the field is the same at all deck translates;
* `horth` (D/C, tex 2747–2748 "shortest representative"): almost everywhere the chart direction
  `vcOf D` is orthogonal to the free directions `WOf D` for the Euclidean product of the chart
  (for the canonical frames `e` is a column of `P_{W⁺} − P_W`; not connected in Lean). -/
structure FieldZeroOneAe (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A)) (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (ξR : I.G.Mt → ℝ) where
  Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)
  hFvm : Measurable Fv
  hFv : ∀ x y, qcP Pf x = qcP Pf y → Fv x = Fv y
  hF0 : ∀ x, (Fv x).1 = 0
  hFα : ∀ x, (Fv x).2.1 = 1
  hlink : ∀ᵐ p ∂(I.G.lift η), ξR p = xiCoord D (fun x => (Fv x).2.2.1) 1 p
  β : Measure (I.G.Cmp × (Fin I.G.V.dV → ℝ))
  lc : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt
  hdis : IsFiberDisintegration (I.G.lift η) (qcP Pf) β lc
  h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
    lc (qcP Pf p) = c • ((theta77 φ (PsiN D p) (lc (qcP Pf p))).prod
      (volume : Measure (Fin (dw + 1) → ℝ))).map (PsiN D p)
  χ : I.G.Mt → ℝ
  hχm : Measurable χ
  hχ : ∀ x y, qcP Pf x = qcP Pf y → χ x = χ y
  hdeckχ : ∀ᵐ p ∂(I.G.lift η), ∀ γ : I.G.Γ, χ (γ • p) = χ p
  hχdef : ∀ᵐ p ∂(I.G.lift η), ∀ T, MeasurableSet T →
    theta77 φ (PsiN D p) (lc (qcP Pf p)) (GfFlow Fv 1 p '' T) =
      ENNReal.ofReal (Real.exp (χ p)) * theta77 φ (PsiN D p) (lc (qcP Pf p)) T
  hζdeck : ∀ᵐ p ∂(I.G.lift η), ∀ γ : I.G.Γ, zetaN D Fv (γ • p) = zetaN D Fv p
  horth : ∀ᵐ p ∂(I.G.lift η), ∀ w ∈ WOf D p, vcOf D p ⬝ᵥ w = 0

/-- **The inputs of the step `r = 0`, `α = 1` when a field over `(0, 1)` exists, ray form** (the
leaves are those of the pinned disintegration `lcOf I (qcP Pf) η`; the link with the coefficient
of the centred rays is derived, not assumed).  For the coordinate datum `D` of the label:
* `Fv`, `hFvm`, `hFv`, `hF0`, `hFα`, `hFray` (tex 2743–2748): a measurable field `(0, t + B, D)`
  constant on enlarged cosets which at almost every point belongs to the ray algebra of the ray of
  its coset in the coordinates (7.7) `PsiN D` ("Choose a basis using `(0,1)` if present … Each
  vector has a unique lift"; "using the same frame on the whole enlarged fiber").  Its measurable
  choice is the step "The algebra is measurable in the ray" (tex 2734–2739): not derived here.
* `hker` (tex 2729–2732: "The projection of the algebra to `(r, α)` is injective"), for the centred
  ray of the datum `D`; it is the premise under which `RayFacts717E.hB` is asked.
* `h77N` (formula (7.7) for the coordinates `PsiN D`, with a finite constant).
* `χ`, `hχm`, `hχ`, `hdeckχ`, `hχdef` (D, tex 2771, 2777), `hζdeck`, `horth` (D/C): as in
  `FieldZeroOneIn` and `FieldZeroOneAe`. -/
structure FieldZeroOneRay (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞) where
  Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)
  hFvm : Measurable Fv
  hFv : ∀ x y, qcP Pf x = qcP Pf y → Fv x = Fv y
  hF0 : ∀ x, (Fv x).1 = 0
  hFα : ∀ x, (Fv x).2.1 = 1
  hFray : ∀ᵐ p ∂(I.G.lift η),
    Fv p ∈ rayAlgebra (theta77 φ (PsiN D p) (lcOf I (qcP Pf) η (qcP Pf p)))
  hker : ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Fin dq → ℝ),
    ((0 : ℝ), (0 : ℝ), b, d) ∈
      rayAlgebra (theta77 φ (PsiC D p) (lcOf I (qcP Pf) η (qcP Pf p))) → b = 0 ∧ d = 0
  h77N : ∀ᵐ p ∂(I.G.lift η), ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ lcOf I (qcP Pf) η (qcP Pf p) =
    c₀ • ((theta77 φ (PsiN D p) (lcOf I (qcP Pf) η (qcP Pf p))).prod
      (volume : Measure (Fin (dw + 1) → ℝ))).map (PsiN D p)
  χ : I.G.Mt → ℝ
  hχm : Measurable χ
  hχ : ∀ x y, qcP Pf x = qcP Pf y → χ x = χ y
  hdeckχ : ∀ᵐ p ∂(I.G.lift η), ∀ γ : I.G.Γ, χ (γ • p) = χ p
  hχdef : ∀ᵐ p ∂(I.G.lift η), ∀ T, MeasurableSet T →
    theta77 φ (PsiN D p) (lcOf I (qcP Pf) η (qcP Pf p)) (GfFlow Fv 1 p '' T) =
      ENNReal.ofReal (Real.exp (χ p)) *
        theta77 φ (PsiN D p) (lcOf I (qcP Pf) η (qcP Pf p)) T
  hζdeck : ∀ᵐ p ∂(I.G.lift η), ∀ γ : I.G.Γ, zetaN D Fv (γ • p) = zetaN D Fv p
  horth : ∀ᵐ p ∂(I.G.lift η), ∀ w ∈ WOf D p, vcOf D p ⬝ᵥ w = 0

/-- **`hker` of `FieldZeroOneRay` from the kernel statement for the stage coordinates**: the
stage has the statement for `PsiCL D lab` (e.g. `StageRaysV3.ae_hker_of_discC` in the discrete
case, from the slicing identity and discreteness); at almost every centre the label is `η`
(`hlab`), where `PsiCL D lab p = PsiC (D η) p`. -/
theorem hker_PsiC_of_PsiCL {D : Measure (unitAreaLocus A) → I.CoordData dw dq}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {η : Measure (unitAreaLocus A)}
    {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞} (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (h : ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Fin dq → ℝ), ((0 : ℝ), (0 : ℝ), b, d) ∈
      rayAlgebra (theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))) → b = 0 ∧ d = 0) :
    ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Fin dq → ℝ), ((0 : ℝ), (0 : ℝ), b, d) ∈
      rayAlgebra (theta77 φ (PsiC (D η) p) (lcOf I (qcP Pf) η (qcP Pf p))) → b = 0 ∧ d = 0 := by
  filter_upwards [hlab, h] with p h1 h2 b d hbd
  refine h2 b d ?_
  show ((0 : ℝ), (0 : ℝ), b, d) ∈
    rayAlgebra (theta77 φ (PsiC (D (lab (I.G.pr p))) p) (lcOf I (qcP Pf) η (qcP Pf p)))
  rw [h1]
  exact hbd

/-- **From the ray form to the almost-everywhere form**: the link `hlink` between the
coefficient of the centred stage rays and the moving-origin component `xiCoord (D η) B 1` is
**proved** (`Stage717.xi0Ray_PsiC_eq` at almost every centre of label `η`, with
`Sheets717Scalar.xi0Ray_PsiCL_eq_of_lab`); the disintegration is that of `lcOf`
(`StageRaysV3.lcOf_spec`).  Arguments: `hφ`, `hφ1` (D), `hlab` (D: Definition 2.4), `hΨe` (G:
the centred charts are measurable embeddings). -/
theorem FieldZeroOneRay.toAe {D : Measure (unitAreaLocus A) → I.CoordData dw dq}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {η : Measure (unitAreaLocus A)}
    [IsFiniteMeasure η] {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞} (H : FieldZeroOneRay Pf (D η) η φ)
    (I7 : Sec7Inputs I.G) (GD : GeomData I) (hPm : Measurable Pf) (hφ : Measurable φ)
    (hφ1 : ∫⁻ u, φ u = 1) (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiCL D lab p)) :
    Nonempty (FieldZeroOneAe Pf (D η) η φ (xiR Pf D lab η φ)) := by
  have := measurableEq_idx GD
  obtain ⟨β, hdis⟩ := I.lcOf_spec (I.exists_fiberDis I7 η (measurable_qcP hPm))
  refine ⟨{ Fv := H.Fv
            hFvm := H.hFvm
            hFv := H.hFv
            hF0 := H.hF0
            hFα := H.hFα
            hlink := ?_
            β := β
            lc := lcOf I (qcP Pf) η
            hdis := hdis
            h77 := H.h77N.mono fun p ⟨c, _, h⟩ => ⟨c, h⟩
            χ := H.χ
            hχm := H.hχm
            hχ := H.hχ
            hdeckχ := H.hdeckχ
            hχdef := H.hχdef
            hζdeck := H.hζdeck
            horth := H.horth }⟩
  filter_upwards [hlab, hΨe, H.h77N, H.hker, H.hFray] with p h1 h2 h3 h4 h5
  have hemb : MeasurableEmbedding (PsiC (D η) p) := by
    rw [← h1]
    exact h2
  have e : H.Fv p = ((0 : ℝ), (1 : ℝ), (H.Fv p).2.2.1, (H.Fv p).2.2.2) :=
    Prod.ext (H.hF0 p) (Prod.ext (H.hFα p) rfl)
  have hF : ((0 : ℝ), (1 : ℝ), (H.Fv p).2.2.1, (H.Fv p).2.2.2) ∈
      rayAlgebra (theta77 φ (PsiN (D η) p) (lcOf I (qcP Pf) η (qcP Pf p))) := by
    rw [← e]
    exact h5
  have h := Stage717.xi0Ray_PsiC_eq (D := D η) (lc := fun q => lcOf I (qcP Pf) η (qcP Pf q))
    (p := p) φ hφ hφ1 h3 hemb h4 hF
  exact (xi0Ray_PsiCL_eq_of_lab φ h1).trans h

/-- **From the almost-everywhere form to the pointwise form on a constructed set `E`**: all
conditions are invariant under the diagonal flow, so `exists_E_of_ae_flow` gives the set `E` of
full measure for every `η̃_j`; `ζ0n = ‖ζ‖` (`zetaN`), and `hEζ` holds with equality (`retBack` is a
deck translate of `a_j x`, `‖ζ‖` is deck invariant there and `‖ζ(a_j x)‖ = e^j ‖ζ(x)‖`).  The
equivariance modulo `W` of the coefficient `xiCoord D B 1` is **derived** from that of the
coefficient `ξR` of the centred rays (`heqR`; proved by `Sheets717Scalar.ae_mem_eqvModW_xi0Ray`)
and `hlink`.  Arguments: `hTN` (D: `Sheets717Hodge.ae_mem_TN`), `hgood` (D), `hcompl` (Lemma 7.2
a.s.), `hG` (D). -/
theorem FieldZeroOneAe.toIn {hP : ProperModDeck I.G} {D : I.CoordData dw dq}
    {η : Measure (unitAreaLocus A)} {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞} {ξR : I.G.Mt → ℝ}
    (H : FieldZeroOneAe Pf D η φ ξR) (𝒜 : SheetAtlas I.G)
    (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    (hTN : ∀ᵐ p ∂(I.G.lift η), p ∈ TN D) (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hG : ∀ᵐ p ∂(I.G.lift η), GoodF D Pf p)
    (heqR : ∀ᵐ p ∂(I.G.lift η), p ∈ eqvModW (WOf D) (vcOf D) ξR) :
    Nonempty (FieldZeroOneIn hP Pf D η φ 𝒜 ξR) := by
  have hBc : ∀ x y, qcP Pf x = qcP Pf y → (H.Fv x).2.2.1 = (H.Fv y).2.2.1 :=
    fun x y h => by rw [H.hFv x y h]
  have heq := ae_mem_eqvModW_congr (H.hlink.mono fun _ h => h.symm) heqR
  have back : ∀ (n : ℕ) (p : I.G.Mt), SL2.aSL (-(n : ℝ)) • SL2.aSL (n : ℝ) • p = p :=
    fun n p => by rw [← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
  -- forward invariance of each condition
  have f2 : ∀ (s : ℝ) (p : I.G.Mt), I.G.pr p ∈ I.G.good → I.G.pr (SL2.aSL s • p) ∈ I.G.good :=
    fun s p h => by rw [I.G.pr_smul]; exact (I.G.smul_mem_good_iff _ _).2 h
  have f3 : ∀ (s : ℝ) (p : I.G.Mt), p ∈ deckComplete I.G → SL2.aSL s • p ∈ deckComplete I.G :=
    fun s p h γ => by
      show I.G.comp (γ • SL2.aSL s • p) ∈ I.G.completeC
      rw [I.G.deck_comm]
      exact comp_aSL_complete (h γ) s
  have f4 : ∀ (s : ℝ) (p : I.G.Mt), GoodF D Pf p → GoodF D Pf (SL2.aSL s • p) :=
    fun s p h => goodF_of_comp_Z0 hPc (by rw [Z0_aSL]) h
  have f5 : ∀ (s : ℝ) (p : I.G.Mt),
      p ∈ eqvModW (WOf D) (vcOf D) (xiCoord D (fun x => (H.Fv x).2.2.1) 1) →
      SL2.aSL s • p ∈ eqvModW (WOf D) (vcOf D) (xiCoord D (fun x => (H.Fv x).2.2.1) 1) :=
    fun s p h => aSL_mem_eqvModW_xiCoord D hBc 1 (WOf_aSL D)
      (fun _ _ h => vcOf_eq_of_qcP D h) s h
  have f6 : ∀ (s : ℝ) (p : I.G.Mt), (∀ w ∈ WOf D p, vcOf D p ⬝ᵥ w = 0) →
      ∀ w ∈ WOf D (SL2.aSL s • p), vcOf D (SL2.aSL s • p) ⬝ᵥ w = 0 :=
    fun s p h w hw => by
      rw [WOf_aSL] at hw
      rw [vcOf_eq_of_qcP D (SlicePL.qcP_aSL (Pf := Pf) s p)]
      exact h w hw
  have f7 : ∀ (s : ℝ) (p : I.G.Mt), (∀ γ : I.G.Γ, zetaN D H.Fv (γ • p) = zetaN D H.Fv p) →
      ∀ γ : I.G.Γ, zetaN D H.Fv (γ • SL2.aSL s • p) = zetaN D H.Fv (SL2.aSL s • p) :=
    fun s p h γ => by
      rw [I.G.deck_comm, zetaN_aSL D H.hFv, zetaN_aSL D H.hFv, h γ]
  have f8 : ∀ (s : ℝ) (p : I.G.Mt), (∀ γ : I.G.Γ, H.χ (γ • p) = H.χ p) →
      ∀ γ : I.G.Γ, H.χ (γ • SL2.aSL s • p) = H.χ (SL2.aSL s • p) :=
    fun s p h γ => by
      rw [I.G.deck_comm, H.hχ _ _ (SlicePL.qcP_aSL s (γ • p)), H.hχ _ _ (SlicePL.qcP_aSL s p),
        h γ]
  obtain ⟨E, hEm, hE, hEP⟩ := exists_E_of_ae_flow
    (P := fun p => p ∈ TN D ∧ (I.G.pr p ∈ I.G.good ∧ p ∈ deckComplete I.G ∧ GoodF D Pf p) ∧
      p ∈ eqvModW (WOf D) (vcOf D) (xiCoord D (fun x => (H.Fv x).2.2.1) 1) ∧
      (∀ w ∈ WOf D p, vcOf D p ⬝ᵥ w = 0) ∧
      (∀ γ : I.G.Γ, zetaN D H.Fv (γ • p) = zetaN D H.Fv p) ∧
      ∀ γ : I.G.Γ, H.χ (γ • p) = H.χ p)
    (by
      filter_upwards [hTN, StratumCharts.ae_lift_of_ae I.G η hgood, ae_deckComplete I η hcompl,
        hG, heq, H.horth, H.hζdeck, H.hdeckχ] with p h1 h2 h3 h4 h5 h6 h7 h8
      exact ⟨h1, ⟨h2, h3, h4⟩, h5, h6, h7, h8⟩)
    (fun n p ⟨h1, ⟨h2, h3, h4⟩, h5, h6, h7, h8⟩ => by
      have g1 := aSL_mem_TN (-(n : ℝ)) _ h1
      have g2 := f2 (-(n : ℝ)) _ h2
      have g3 := f3 (-(n : ℝ)) _ h3
      have g4 := f4 (-(n : ℝ)) _ h4
      have g5 := f5 (-(n : ℝ)) _ h5
      have g6 := f6 (-(n : ℝ)) _ h6
      have g7 := f7 (-(n : ℝ)) _ h7
      have g8 := f8 (-(n : ℝ)) _ h8
      rw [back] at g1 g2 g3 g4 g5 g6 g7 g8
      exact ⟨g1, ⟨g2, g3, g4⟩, g5, g6, g7, g8⟩)
  exact ⟨{ Fv := H.Fv
           hFvm := H.hFvm
           hFv := H.hFv
           hF0 := H.hF0
           hFα := H.hFα
           hlink := H.hlink
           β := H.β
           lc := H.lc
           hdis := H.hdis
           h77 := H.h77
           χ := H.χ
           hχm := H.hχm
           hχ := H.hχ
           hχdef := H.hχdef
           ζ0n := zetaN D H.Fv
           hζ0 := measurable_zetaN D H.hFvm
           hζ0nn := fun _ => norm_nonneg _
           E := E
           hEm := hEm
           hE := hE
           hET := fun x hx => (hEP x hx).1
           hEgd := fun x hx => (hEP x hx).2.1
           hEeq := fun x hx => (hEP x hx).2.2.1
           hEζ := fun x hx j => by
             obtain ⟨γ, hγ⟩ := exists_deck_retBack (hP := hP) (j := j) (hEP x hx).2.1.1
             have h7 := f7 (j : ℝ) x (hEP x hx).2.2.2.2.1 γ
             show zetaN D H.Fv x ≤ Real.exp (-(j : ℝ)) * zetaN D H.Fv (retBack hP j x)
             rw [← hγ, h7, zetaN_aSL D H.hFv, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
               Real.exp_zero, one_mul]
           horth := fun x hx => (hEP x hx).2.2.2.1
           hEχ := fun x hx j => by
             obtain ⟨γ, hγ⟩ := exists_deck_retBack (hP := hP) (j := j) (hEP x hx).2.1.1
             have h8 := f8 (j : ℝ) x (hEP x hx).2.2.2.2.2 γ
             rw [← hγ, h8, H.hχ _ _ (SlicePL.qcP_aSL _ x)] }⟩

end Sheets

/-! ### 3. The data of Lemma 7.17 at a stage -/

section Stage2

/-- **What Lemma 7.17 uses at one label `η`** (tex 2709–2832), with the steps `r = 1` as fields:
* `hY5`: (5.4) at the label;
* `𝒜`: the sheet atlas;
* `hcase` (tex 2740–2745: "The projected space is unchanged by (7.8) and by deck changes. Since `U`
  acts within the free directions, it is constant almost surely, by ergodicity of `η`"): either
  almost surely no field of the ray algebra projects to `(0, 1)`, or `FieldZeroOneRay` holds;
* `hdataPos`, `hdataNeg`: the steps `r = 1` (tex 2803–2826). The last three are theorems
  (`Sat6L717.hcase_of_stage`, `Sat6L717.hdataPos_of_stage`, `Sat6L717.hdataNeg_of_stage`); the
  lemma is applied to `Sat6L717.In717StageIn3`, which does not contain them, and this structure is
  a step of that proof. -/
structure In717StageIn2 (hP : ProperModDeck I.G)
    (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    {dw dq : ℕ} (D : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (η : Measure (unitAreaLocus A))
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞) where
  hG : ∀ᵐ p ∂(I.G.lift η), SlicePL.GoodF (D η) Pf p
  hQK : ∀ v, (D η).ιQ *ᵥ v ∈ I.G.V.K
  hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
    I.G.ρ γ (Mw (D η) (Zs (D η) p) *ᵥ u) = Mw (D η) (Zs (D η) (γ • p)) *ᵥ u'
  he : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
    I.G.ρ γ ((D η).e (Zs (D η) p)) =
      a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue
  hΘm : ∀ f : C_c(ℝ × ℝ × (Fin dq → ℝ), ℝ), Measurable fun p =>
    ∫ z, f z ∂(theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p)))
  hPidem : ∀ᵐ p ∂(I.G.lift η), Pf (Z0 I p) * Pf (Z0 I p) = Pf (Z0 I p)
  hPeq : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ v, Pf (Z0 I p) *ᵥ v = 0 →
    Pf (Z0 I (γ • p)) *ᵥ I.G.ρ γ v = 0
  QF : QFrame717 I η dq
  hQF : QF.ιQ = (D η).ιQ.mulVecLin
  hdataPos : ∀ α : ℝ, 0 ≤ α → ∀ Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ), Measurable Fv →
    (∀ᵐ p ∂(I.G.lift η), Fv p ∈ rayAlgebra (theta77 φ (PsiCL D lab p)
        (lcOf I (qcP Pf) η (qcP Pf p))) ∧ prRA (Fv p) = (1, α) ∧
      ∀ F ∈ rayAlgebra (theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))),
        prRA F = (1, α) → F = Fv p) →
    Nonempty (I.FieldOnePosDataD hP η α fun p => (Fv p).2.2.1)
  hdataNeg : ∀ α : ℝ, α < 0 → ∀ Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ), Measurable Fv →
    (∀ᵐ p ∂(I.G.lift η), Fv p ∈ rayAlgebra (theta77 φ (PsiCL D lab p)
        (lcOf I (qcP Pf) η (qcP Pf p))) ∧ prRA (Fv p) = (1, α) ∧
      ∀ F ∈ rayAlgebra (theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))),
        prRA F = (1, α) → F = Fv p) →
    Nonempty (I.FieldOneNegDataD hP η α)
  hY5 : ∀ᵐ y ∂(I.G.lift η), I.G.YperpEventually y
  𝒜 : SheetAtlas I.G
  hcase : (∀ᵐ p ∂(I.G.lift η), ∀ F ∈ rayAlgebra (theta77 φ (PsiCL D lab p)
      (lcOf I (qcP Pf) η (qcP Pf p))), prRA F ≠ ((0 : ℝ), (1 : ℝ))) ∨
    Nonempty (FieldZeroOneRay Pf (D η) η φ)

variable {hP : ProperModDeck I.G} {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
  {dw dq : ℕ} {D : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {η : Measure (unitAreaLocus A)}
  {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞}

/-- the coefficient of the centred rays is deck equivariant modulo `W` almost everywhere
(`Sheets717Scalar.ae_mem_eqvModW_xi0Ray` with the hypotheses the builders have; the scalar rule
of tex 2744–2745, proved) -/
theorem In717StageIn2.ae_eqvModW [IsFiniteMeasure η] (H : In717StageIn2 hP Pf D lab η φ)
    (I7 : Sec7Inputs I.G) (GD : GeomData I) (hdeck : I.G.DeckPermutesComponents)
    (hPm : Measurable Pf) (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiCL D lab p))
    (hΨc : ∀ᵐ p ∂(I.G.lift η), Continuous (PsiCL D lab p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞, lcOf I (qcP Pf) η (qcP Pf p) =
      c • ((theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))).prod
        (volume : Measure (Fin (dw + 1) → ℝ))).map (PsiCL D lab p)) :
    ∀ᵐ p ∂(I.G.lift η), p ∈ eqvModW (WOf (D η)) (vcOf (D η)) (xiR Pf D lab η φ) := by
  have := measurableEq_idx GD
  exact ae_mem_eqvModW_xi0Ray hdeck φ hφ hφ1 hlab (H.hG.mono fun _ h => h.1) H.hQK H.hW hΨe
    (h77fin_lcOf I7 (measurable_qcP hPm) hΨc h77)
    (htr_lcOf I7 (measurable_qcP hPm) (Top36.τdD Pf GD hdeck hPm)
      (Top36.ae_qcP_deckD Pf GD hdeck hPm hPc η hcompl H.hPidem H.hPeq))
    hgood H.he

/-- **The sheets from the second form of the inputs**, in both cases of `hcase`
(`sheetPack_zero`; `FieldZeroOneRay.toAe`, `FieldZeroOneAe.toIn`, `sheetPack_field`). -/
theorem In717StageIn2.sheetPack [IsFiniteMeasure η] (H : In717StageIn2 hP Pf D lab η φ)
    (I7 : Sec7Inputs I.G) (GD : GeomData I) (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q') (hV : 0 < I.G.V.dV)
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiCL D lab p))
    (heqR : ∀ᵐ p ∂(I.G.lift η), p ∈ eqvModW (WOf (D η)) (vcOf (D η)) (xiR Pf D lab η φ)) :
    Nonempty (SheetPack hP η (vhOf (D η)) (xiR Pf D lab η φ)) := by
  rcases H.hcase with hno | ⟨⟨HR⟩⟩
  · have hzero : ∀ᵐ p ∂(I.G.lift η), xiR Pf D lab η φ p = 0 := hno.mono fun p h =>
      _root_.RationalBilliards.Sheets717Scalar.xi0Ray_eq_zero_of_empty
        (Θ := fun p => theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p)))
        fun F hF => h F hF.1 hF.2
    exact sheetPack_zero H.𝒜 (measurable_vhOf GD (D η)) (vhOf_ne_zero (D η) hV) hzero hgood
  · obtain ⟨HA⟩ := HR.toAe (lab := lab) I7 GD hPm hφ hφ1 hlab hΨe
    obtain ⟨HF⟩ := HA.toIn (hP := hP) H.𝒜 hPc (ae_mem_TN H.hW (H.hG.mono fun _ h => h.1))
      hgood hcompl H.hG heqR
    exact sheetPack_field HF I7 GD hPm hPc hV hgood H.hG

/-- the sheet data chosen for the second form of the inputs (`In717StageIn2.sheetPack`) -/
noncomputable def In717StageIn2.pack [IsFiniteMeasure η] (H : In717StageIn2 hP Pf D lab η φ)
    (I7 : Sec7Inputs I.G) (GD : GeomData I) (hdeck : I.G.DeckPermutesComponents)
    (hPm : Measurable Pf) (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiCL D lab p))
    (hΨc : ∀ᵐ p ∂(I.G.lift η), Continuous (PsiCL D lab p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞, lcOf I (qcP Pf) η (qcP Pf p) =
      c • ((theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))).prod
        (volume : Measure (Fin (dw + 1) → ℝ))).map (PsiCL D lab p))
    (hV : 0 < I.G.V.dV) : SheetPack hP η (vhOf (D η)) (xiR Pf D lab η φ) :=
  (H.sheetPack I7 GD hPm hPc hV hgood hcompl hφ hφ1 hlab hΨe
    (H.ae_eqvModW I7 GD hdeck hPm hPc hlab hcompl hgood hφ hφ1 hΨe hΨc h77)).some

/-- **`In717F` from the second form of the inputs**: `mkIn717F_stage36A` with the Hodge generator
`vhOf (D η)`, the equivariance `Sheets717Scalar.hξeq_stage_xi0Ray` transported to the coefficient
of the sheets (`hξeq_congr_ae`), `Ω(v_h, y) = 0` from `Sheets717Hodge.omega_vhOf`, and the sheets
of `In717StageIn2.sheetPack`. -/
noncomputable def In717StageIn2.toIn717F [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η] [IsFiniteMeasure μ] [PolishSpace I.G.Mt]
    (H : In717StageIn2 hP Pf D lab η φ) (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q') (hcf : CocycleFloor I.G)
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hsupp : η (μ.support)ᶜ = 0) (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hgen : ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂η) / T) atTop (𝓝 (∫ x, f x ∂μ)))
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiCL D lab p))
    (hΨc : ∀ᵐ p ∂(I.G.lift η), Continuous (PsiCL D lab p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞, lcOf I (qcP Pf) η (qcP Pf p) =
      c • ((theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))).prod
        (volume : Measure (Fin (dw + 1) → ℝ))).map (PsiCL D lab p))
    (hV : 0 < I.G.V.dV) :
    In717F I η (qcP Pf) φ (PsiCL D lab) :=
  mkIn717F_stage36A I7 GD hdeck hPm hPc hlab H.hG H.hQK H.hW H.he φ H.hΘm hcompl H.hPidem
    H.hPeq H.QF H.hQF H.hdataPos H.hdataNeg hsupp hgood hgen
    (H.pack I7 GD hdeck hPm hPc hlab hcompl hgood hφ hφ1 hΨe hΨc h77 hV).ξ0s
    (H.pack I7 GD hdeck hPm hPc hlab hcompl hgood hφ hφ1 hΨe hΨc h77 hV).hξ0s
    (H.pack I7 GD hdeck hPm hPc hlab hcompl hgood hφ hφ1 hΨe hΨc h77 hV).hξ0e
    (H.pack I7 GD hdeck hPm hPc hlab hcompl hgood hφ hφ1 hΨe hΨc h77 hV).vc
    (vhOf (D η))
    (H.pack I7 GD hdeck hPm hPc hlab hcompl hgood hφ hφ1 hΨe hΨc h77 hV).hvc
    (measurable_vhOf GD (D η))
    (H.pack I7 GD hdeck hPm hPc hlab hcompl hgood hφ hφ1 hΨe hΨc h77 hV).hvc0
    (vhOf_ne_zero (D η) hV)
    (H.pack I7 GD hdeck hPm hPc hlab hcompl hgood hφ hφ1 hΨe hΨc h77 hV).hmin
    (hξeq_congr_ae (H.pack I7 GD hdeck hPm hPc hlab hcompl hgood hφ hφ1 hΨe hΨc h77 hV).hξ0e
      (hξeq_stage_xi0Ray I7 GD hdeck hPm hPc φ hφ hφ1 hlab H.hG H.hQK H.hW H.he hcompl H.hPidem
        H.hPeq hΨe hΨc h77 hgood (T := TN (D η)) smul_mem_TN (TN_subset_TW (D η))
        (ae_mem_TN H.hW (H.hG.mono fun _ h => h.1)) (fun q _ => vhOf_cls (D η) q)
        (fun _ hq => vhOf_min (D η) (nframe_of_mem_TN hq))))
    (by
      filter_upwards [H.hY5, H.hG] with y h1 h2
      exact ⟨h1, omega_vhOf (D η) h2.1⟩)
    hcf (H.pack I7 GD hdeck hPm hPc hlab hcompl hgood hφ hφ1 hΨe hΨc h77 hV).ζ0n
    (H.pack I7 GD hdeck hPm hPc hlab hcompl hgood hφ hφ1 hΨe hΨc h77 hV).hζ0
    (H.pack I7 GD hdeck hPm hPc hlab hcompl hgood hφ hφ1 hΨe hΨc h77 hV).hζ0nn
    (H.pack I7 GD hdeck hPm hPc hlab hcompl hgood hφ hφ1 hΨe hΨc h77 hV).P0
    (H.pack I7 GD hdeck hPm hPc hlab hcompl hgood hφ hφ1 hΨe hΨc h77 hV).χ
    (H.pack I7 GD hdeck hPm hPc hlab hcompl hgood hφ hφ1 hΨe hΨc h77 hV).χ0
    (H.pack I7 GD hdeck hPm hPc hlab hcompl hgood hφ hφ1 hΨe hΨc h77 hV).hχ0
    (H.pack I7 GD hdeck hPm hPc hlab hcompl hgood hφ hφ1 hΨe hΨc h77 hV).G₀
    (H.pack I7 GD hdeck hPm hPc hlab hcompl hgood hφ hφ1 hΨe hΨc h77 hV).hG₀
    (H.pack I7 GD hdeck hPm hPc hlab hcompl hgood hφ hφ1 hΨe hΨc h77 hV).hsheets

/-- the dimension of `V` is positive as soon as the cover has a point; in particular for a
probability label carried by the support of `μ` (its counting lift is not zero) -/
lemma dV_pos_of_prob {η : Measure (unitAreaLocus A)} [IsProbabilityMeasure η]
    (hsupp : η (μ.support)ᶜ = 0) : 0 < I.G.V.dV := by
  have h : I.G.lift η ≠ 0 := lift_ne_zero_of_prob η hsupp
  have hne : Nonempty I.G.Mt := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    exact h (Measure.eq_zero_of_isEmpty _)
  exact dV_pos (Classical.arbitrary I.G.Mt)

end Stage2

end Sheets717Stage2
end Thm18
end RationalBilliards
