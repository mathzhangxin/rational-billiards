/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.L717_BackwardAverages
import RationalBilliards.Sec07_Leaves.L717_CriticalSet
import RationalBilliards.Sec07_Leaves.L717_RaysMeasurable

/-!
# What Lemma 7.17 uses at one label

`In717StageIn3`: the facts at one label from which Lemma 7.17 is proved; none of them is a step of
the lemma. The steps `r = 1` (tex 2804–2826) and the dichotomy (tex 2740–2745) are derived from
them in `Sec07_Leaves/L717_Dichotomy.lean` and `Sec07_Leaves/L717_NegativeExponent.lean`;
`YperpUnif` is (5.4) with one rate for the label.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix CompactlySupported BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace RationalBilliards
namespace Thm18
namespace Sat6L717

open Dynamics Moduli GeomCoords StratumInputs Sheets717ModW SheetInputs
open _root_.RationalBilliards.Sheets717Hodge Thm18.Sheets717Scalar Thm18.Sheets717Hodge
open StageForecastV3
open LabelMeas hiding GPar
open StratumExp ExperimentCore
open Centered Units2 SectionToBox Glue18 Meas77 RaysV3 BackwardMoments
open _root_.RationalBilliards.Ray717E Thm18.Ray717E Stage717
open Sheets717 In717Repair GeomIn717 Sheets717D
open Thm18.Sheets717Atlas SlicePL Sheets717PL Sheets717Stage2
open _root_.RationalBilliards.Sheets717Scalar _root_.RationalBilliards.Sat6L717

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
  {D : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {η : Measure (unitAreaLocus A)}
  {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞}

/-- **The inputs of Lemma 7.17 at one label `η`, third form.**  Fields `hG` … `hQF`, `𝒜`: as in
`Sheets717Stage2.In717StageIn2`.  The other one:
* `horth` (D/C, tex 2744-2745): the coset direction is chosen orthogonal to `W` (for the canonical
  data: `Sheets717Orth.ae_horth_coordOfProj`).
None of them is a conclusion of Lemma 7.17 or of one of its steps. -/
structure In717StageIn3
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
  hPidem : ∀ᵐ p ∂(I.G.lift η), Pf (Z0 I p) * Pf (Z0 I p) = Pf (Z0 I p)
  hPeq : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ v, Pf (Z0 I p) *ᵥ v = 0 →
    Pf (Z0 I (γ • p)) *ᵥ I.G.ρ γ v = 0
  QF : QFrame717 I η dq
  hQF : QF.ιQ = (D η).ιQ.mulVecLin
  𝒜 : SheetAtlas I.G
  horth : ∀ᵐ p ∂(I.G.lift η), ∀ w ∈ WOf (D η) p, vcOf (D η) p ⬝ᵥ w = 0

/-- the bundle depends on the coordinate data only through the datum of the label `η` -/
def In717StageIn3.of_eq (H : In717StageIn3 Pf D lab η φ)
    {D' : Measure (unitAreaLocus A) → I.CoordData dw dq} (h : D' η = D η)
    (lab' : unitAreaLocus A → Measure (unitAreaLocus A)) : In717StageIn3 Pf D' lab' η φ where
  hG := by rw [h]; exact H.hG
  hQK := by rw [h]; exact H.hQK
  hW := by rw [h]; exact H.hW
  he := by rw [h]; exact H.he
  hPidem := H.hPidem
  hPeq := H.hPeq
  QF := H.QF
  hQF := by rw [h]; exact H.hQF
  𝒜 := H.𝒜
  horth := by rw [h]; exact H.horth

/-- **The second form of the inputs from the third**, when the centred rays are measurable at every
centre (`hΘm`; `In717StageIn3.toIn717F` reduces to this case): the dichotomy and the data of the
two steps `r = 1` are theorems.  Further hypotheses: those of `In717StageIn2.toIn717F`, and `hR`
(D: the relative translations of tex 2201-2206), `h73` (Lemma 7.3), `hC` (completeness on the
base), which the consumers of `In717F` have (`In717F` carries the first two to the same steps), and
the label facts and global facts `hY`, `hμerg`, `hL` of the module docstring. -/
theorem In717StageIn3.toStageIn2 {hP : ProperModDeck I.G} [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η] [IsProbabilityMeasure μ] [PolishSpace
    I.G.Mt]
    (H : In717StageIn3 Pf D lab η φ)
    (hΘm : ∀ f : C_c(ℝ × ℝ × (Fin dq → ℝ), ℝ), Measurable fun p =>
      ∫ z, f z ∂(theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))))
    (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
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
    (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z))
    (h73 : ∀ s : ℝ, s ≠ 0 → ∀ z ∈ I.G.V.K, ∀ R : I.G.RelTransDomain z,
      η.map (fun x => SL2.aSL s • R.map x) ≠ η)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hker : ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Fin dq → ℝ),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (theta77 φ (PsiCL D lab p)
        (lcOf I (qcP Pf) η (qcP Pf p))) → b = 0 ∧ d = 0)
    {κr : ℝ} (hκ : 0 < κr) (hY : YperpUnif I η κr)
    (hμerg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (hL : LeafLebesgue I) :
    Nonempty (In717StageIn2 hP Pf D lab η φ) :=
  ⟨{ hG := H.hG
     hQK := H.hQK
     hW := H.hW
     he := H.he
     hΘm := hΘm
     hPidem := H.hPidem
     hPeq := H.hPeq
     QF := H.QF
     hQF := H.hQF
     hdataPos := hdataPos_of_stage H.𝒜 I7 GD hdeck hPm hPc hlab H.hG H.hQK H.hW H.he hφ hφ1 hΘm
       hcompl H.hPidem H.hPeq hΨe hΨc h77 hker hgood hsupp H.horth hκ hY hR h73 hC hgen
     hdataNeg := hdataNeg_of_stage H.𝒜 I7 GD hdeck hPm hPc hlab H.hG H.hQK H.hW H.he hφ hφ1 hΘm
       hcompl H.hPidem H.hPeq hΨe hΨc h77 hker hgood hsupp H.horth (hY.eventually hκ)
       (backAvg_of_hgen hμerg hgen) (critNull_of_leaf GD hPm hPc hL (D η)) hgen
     hY5 := hY.eventually hκ
     𝒜 := H.𝒜
     hcase := hcase_of_stage I7 GD hdeck hPm hPc hlab H.hG H.hQK H.hW H.he hφ hφ1 hΘm hcompl
       H.hPidem H.hPeq hgood hΨe hΨc h77 hker H.horth }⟩

open LabelNullMeas LabelNullMeasS in
/-- an almost sure property of the points of the cover holds at every point of almost every fibre -/
lemma ae_fibre_of_ae (I7 : Sec7Inputs I.G) {P : I.G.Mt → Prop} (h : ∀ᵐ p ∂(I.G.lift η), P p) :
    ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → P p := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have := I7.standardBorel
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  obtain ⟨V, hVm, hVc, hVi⟩ := exists_injCover I I7
  have hc := measurable_encard_fiber (Λ := Fin I.G.V.dV → ℝ) I.G.pr_cont.measurable V hVm hVc
    hVi (MeasurableSet.univ.prod hNm)
  have hc' : Measurable fun x : unitAreaLocus A =>
      (({p | I.G.pr p = x ∧ p ∈ N}).encard : ℝ≥0∞) := by
    have h := hc.comp (measurable_const.prodMk measurable_id
      (f := fun _ : unitAreaLocus A => (0 : Fin I.G.V.dV → ℝ)))
    simp only [Function.comp_def, mem_prod, mem_univ, true_and] at h
    exact h
  rw [lift_eq_lintegral I η hNm, lintegral_eq_zero_iff hc'] at hN0
  filter_upwards [hN0] with x hx p hp
  by_contra hc
  have h1 : ({p | I.G.pr p = x ∧ p ∈ N}).encard = 0 := by simpa using hx
  exact (Set.encard_eq_zero.1 h1).subset ⟨hp, hNsub hc⟩

/-- coordinate data with all frames zero: they do not see the time coordinate -/
def zeroData : I.CoordData dw dq where
  A _ := 0
  e _ := 0
  ιQ := 0
  measurable_A := measurable_const
  measurable_e := measurable_const
  const_A _ _ _ := rfl
  const_e _ _ _ := rfl

/-- the ray read in the zero data is zero -/
lemma theta77_zeroData (p : I.G.Mt) (l : Measure I.G.Mt) :
    theta77 φ (PsiC (zeroData : I.CoordData dw dq) p) l = 0 := by
  have hcz : ∀ (q : I.G.Mt) (t : ℝ) (z : Fin dq → ℝ) (u : Fin (dw + 1) → ℝ),
      (zeroData : I.CoordData dw dq).Z q *ᵥ cz t z u = Mw (zeroData : I.CoordData dw dq) q *ᵥ u :=
    fun q t z u => by
      rw [Z_cz]
      simp [zeroData]
  have hinj : ¬ Function.Injective (PsiC (zeroData : I.CoordData dw dq) p) := fun hi => by
    have h1 := @hi ((0, 0, 0), 0) ((0, 1, 0), 0) (by
      simp only [PsiC, cenG_smul, PsiN, hcz])
    simp at h1
  have h : l.comap (PsiC (zeroData : I.CoordData dw dq) p) = 0 :=
    Measure.comap_undef fun hc => hinj hc.1
  have h0 : extract φ (0 : Measure ((ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ))) = 0 := by
    simp [extract]
  unfold theta77
  rw [h, h0]
  split_ifs <;> rfl

/-- **The inputs `In717F` of Lemma 7.17 from the third form.** The rays are measurable off a null
set (`rayMeasAe_PsiCL`). Over the null set of base points where they are not, the label is changed
to one whose datum is `zeroData`: the rays become measurable at every centre, `toStageIn2` applies,
and `In717F.congr` returns to the given data. -/
theorem In717StageIn3.toIn717F [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η] [IsProbabilityMeasure μ] [PolishSpace
    I.G.Mt]
    (H : In717StageIn3 Pf D lab η φ) (hP : ProperModDeck I.G) (hcf : CocycleFloor I.G)
    (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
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
    (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z))
    (h73 : ∀ s : ℝ, s ≠ 0 → ∀ z ∈ I.G.V.K, ∀ R : I.G.RelTransDomain z,
      η.map (fun x => SL2.aSL s • R.map x) ≠ η)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hker : ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Fin dq → ℝ),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (theta77 φ (PsiCL D lab p)
        (lcOf I (qcP Pf) η (qcP Pf p))) → b = 0 ∧ d = 0)
    {κr : ℝ} (hκ : 0 < κr) (hY : YperpUnif I η κr)
    (hμerg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (hL : LeafLebesgue I) :
    Nonempty (In717F I η (qcP Pf) φ (PsiCL D lab)) := by
  classical
  have := measurableEq_idx GD
  obtain ⟨Θ', hΘ'm, hΘ'⟩ := rayMeasAe_PsiCL (φ := φ) I7 GD hPm hlab H.hG hφ
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null
    (ae_iff.1 (ae_fibre_of_ae I7 (hlab.and hΘ')))
  have hN : ∀ p, I.G.pr p ∉ N → lab (I.G.pr p) = η ∧
      theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p)) = Θ' p := fun p hp => by
    by_contra hc
    exact hp (hNsub fun hall => hc (hall p rfl))
  set D' : Measure (unitAreaLocus A) → I.CoordData dw dq :=
    fun ζ => if ζ = η then D η else zeroData with hD'
  set lab' : unitAreaLocus A → Measure (unitAreaLocus A) := fun x => if x ∈ N then 0 else η
    with hlab'
  have hη0 : (0 : Measure (unitAreaLocus A)) ≠ η := (IsProbabilityMeasure.ne_zero η).symm
  have hDη : D' η = D η := by simp only [hD', ↓reduceIte]
  have hD0 : D' 0 = zeroData := by simp only [hD', hη0, ↓reduceIte]
  have h1 : ∀ p, I.G.pr p ∈ N → PsiCL D' lab' p = PsiC zeroData p := fun p hp => by
    simp only [PsiCL, hlab', hp, ↓reduceIte, hD0]
  have h2 : ∀ p, I.G.pr p ∉ N → PsiCL D' lab' p = PsiCL D lab p := fun p hp => by
    simp only [PsiCL, hlab', hp, ↓reduceIte, hDη, (hN p hp).1]
  have hNl : ∀ᵐ p ∂(I.G.lift η), I.G.pr p ∉ N :=
    measure_eq_zero_iff_ae_notMem.1 (I.G.lift_preimage_null η hNm hN0)
  have hae : ∀ᵐ p ∂(I.G.lift η), PsiCL D lab p = PsiCL D' lab' p :=
      hNl.mono fun p hp => (h2 p hp).symm
  have hlabη : ∀ᵐ p ∂(I.G.lift η), lab' (I.G.pr p) = η := hNl.mono fun p hp => by
    simp only [hlab', hp, ↓reduceIte]
  have hm : ∀ f : C_c(ℝ × ℝ × (Fin dq → ℝ), ℝ), Measurable fun p =>
      ∫ z, f z ∂(theta77 φ (PsiCL D' lab' p) (lcOf I (qcP Pf) η (qcP Pf p))) := fun f => by
    have e : (fun p => ∫ z, f z ∂(theta77 φ (PsiCL D' lab' p) (lcOf I (qcP Pf) η (qcP Pf p)))) =
        fun p => if p ∈ I.G.pr ⁻¹' N then 0 else ∫ z, f z ∂(Θ' p) := by
      funext p
      by_cases hp : I.G.pr p ∈ N
      · rw [h1 p hp, theta77_zeroData, integral_zero_measure]
        exact (ite_eq_left (show p ∈ I.G.pr ⁻¹' N from hp)).symm
      · rw [h2 p hp, (hN p hp).2]
        exact (ite_eq_right (show p ∉ I.G.pr ⁻¹' N from hp)).symm
    rw [e]
    exact Measurable.ite (I.G.pr_cont.measurable hNm) measurable_const (hΘ'm f)
  have hΨe' : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiCL D' lab' p) := by
    filter_upwards [hΨe, hae] with p h e
    rw [← e]; exact h
  have hΨc' : ∀ᵐ p ∂(I.G.lift η), Continuous (PsiCL D' lab' p) := by
    filter_upwards [hΨc, hae] with p h e
    rw [← e]; exact h
  have h77' : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞, lcOf I (qcP Pf) η (qcP Pf p) =
      c • ((theta77 φ (PsiCL D' lab' p) (lcOf I (qcP Pf) η (qcP Pf p))).prod
        (volume : Measure (Fin (dw + 1) → ℝ))).map (PsiCL D' lab' p) := by
    filter_upwards [h77, hae] with p h e
    rw [← e]; exact h
  have hker' : ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Fin dq → ℝ),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (theta77 φ (PsiCL D' lab' p)
        (lcOf I (qcP Pf) η (qcP Pf p))) → b = 0 ∧ d = 0 := by
    filter_upwards [hker, hae] with p h e
    rw [← e]; exact h
  obtain ⟨H2⟩ := (H.of_eq hDη lab').toStageIn2 (hP := hP) hm I7 GD hdeck hPm hPc hlabη hcompl hsupp
    hgood hgen hφ hφ1 hΨe' hΨc' h77' hR h73 hC hker' hκ hY hμerg hL
  exact ⟨(H2.toIn717F I7 GD hdeck hPm hPc hcf hlabη hcompl hsupp hgood hgen hφ hφ1 hΨe' hΨc' h77'
    (dV_pos_of_prob hsupp)).congr I7 (measurable_qcP hPm) hae⟩

/-- **`hker` at the labels of a discrete stage** (tex 2729-2732; `StageRaysV3.ae_hker_of_discC`):
`hdisc` (at a discrete stage the alternative of Corollary 7.15 defining the stage set; at the
relative stage by its definition), `hsl` (G: the slices of the centred rays are the centred
measures `θ_x`), formula (7.7) and completeness. -/
theorem hkerS_of_disc {ν : Measure (unitAreaLocus A)} {S : Set (Measure (unitAreaLocus A))}
    (I7 : Sec7Inputs I.G) (GD : GeomData I) (hPm : Measurable Pf)
    (hfinS : ∀ᵐ z ∂ν, lab z ∈ S → IsFiniteMeasure (lab z))
    (h77S : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)), ∃ c : ℝ≥0∞,
      lcOf I (qcP Pf) (lab z) (qcP Pf p) =
        c • ((theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) (lab z) (qcP Pf p))).prod
          (volume : Measure (Fin (dw + 1) → ℝ))).map (PsiCL D lab p))
    (hsl : ∀ᵐ z ∂ν, lab z ∈ S →
      I.SliceLink (D (lab z)) (lab z) (qcP Pf) (lcOf I (qcP Pf) (lab z)) φ (PsiCL D lab))
    (hc : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC)
    (hdisc : ∀ᵐ z ∂ν, lab z ∈ S → I.CaseAt (I.DiscC ((D (lab z)).zetaU (lab z))) (lab z)) :
    ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)), ∀ (b : ℝ) (d : Fin dq → ℝ),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (theta77 φ (PsiCL D lab p)
        (lcOf I (qcP Pf) (lab z) (qcP Pf p))) → b = 0 ∧ d = 0 := by
  have := measurableEq_idx GD
  filter_upwards [hfinS, h77S, hsl, hc, hdisc] with z h1 h2 h3 h4 h5 hzS
  have := h1 hzS
  obtain ⟨β, hdis⟩ := I.lcOf_spec (I.exists_fiberDis I7 (lab z) (measurable_qcP hPm))
  exact I.ae_hker_of_discC (D (lab z)) (lab z) hdis φ (PsiCL D lab)
    (Top37.measurable_PsiCL GD D lab) (h2 hzS) (h3 hzS) (h4 hzS) (h5 hzS)

/-- **The step `in717` of the stage with the third form of the inputs**.  New arguments: `hkerS`
(`hkerS_of_disc`), `hR`, `h73S` (Lemma 7.3 at the labels of the stage), `hCS` (completeness on the
base), `hY` ((5.4) with one rate for almost every label, `ae_yperpUnif_label`), `hμerg` (statement
of Theorem 1.10), `hL` (G). -/
theorem in717_of_stageIn3 [IsProbabilityMeasure μ] [PolishSpace I.G.Mt]
    {ν : Measure (unitAreaLocus A)} {S : Set (Measure (unitAreaLocus A))}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (hP : ProperModDeck I.G)
    (hL7 : StratumDisc2.LabelData ν lab) (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (in717S3 : ∀ᵐ z ∂ν, lab z ∈ S → Nonempty (In717StageIn3 Pf D lab (lab z) φ))
    (C : F77.Coord77 I ν lab S Wst (qcP Pf) φ (PsiCL D lab))
    (I7 : Sec7Inputs I.G) (GD : GeomData I) (hdeck : I.G.DeckPermutesComponents)
    (hPm : Measurable Pf) (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hcf : CocycleFloor I.G)
    (hfinS : ∀ᵐ z ∂ν, lab z ∈ S → IsFiniteMeasure (lab z))
    (hsec : ∀ᵐ z ∂ν, lab z ∈ S → I.SecAt (Wst (lab z)) (lab z))
    (hc : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC)
    (hprob : ∀ᵐ z ∂ν, lab z ∈ S → IsProbabilityMeasure (lab z))
    (herg : ∀ᵐ z ∂ν, lab z ∈ S → ErgodicSMul horocycleSubgroup (unitAreaLocus A) (lab z))
    (hgood : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ x ∂(lab z), x ∈ I.G.good)
    (hgen : ∀ᵐ z ∂ν, lab z ∈ S → ∀ f : unitAreaLocus A →ᵇ ℝ, Filter.Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂(lab z)) / T) Filter.atTop
      (nhds (∫ x, f x ∂μ)))
    (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z))
    (h73S : ∀ᵐ z ∂ν, lab z ∈ S → ∀ s : ℝ, s ≠ 0 → ∀ w ∈ I.G.V.K, ∀ R : I.G.RelTransDomain w,
      (lab z).map (fun x => SL2.aSL s • R.map x) ≠ lab z)
    (hkerS : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)), ∀ (b : ℝ) (d : Fin dq → ℝ),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (theta77 φ (PsiCL D lab p)
        (lcOf I (qcP Pf) (lab z) (qcP Pf p))) → b = 0 ∧ d = 0)
    {κr : ℝ} (hκ : 0 < κr) (hY : ∀ᵐ z ∂ν, YperpUnif I (lab z) κr)
    (hμerg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (hL : LeafLebesgue I) :
    ∀ᵐ z ∂ν, lab z ∈ S → Nonempty (In717F I (lab z) (qcP Pf) φ (PsiCL D lab)) := by
  have := measurableEq_idx GD
  filter_upwards [in717S3, hprob, herg, hgood, hgen,
    Top37.ae_label_facts717 (I := I) hL7 hνM hνC, C.hΨe, C.hΨc,
    C.h77S I7 (measurable_qcP hPm) hfinS hsec hc, h73S, hY, hkerS,
    ae_ae_of_bind ν lab hL7.meas hL7.bind hνC]
    with z hz hp he hg hgn hf h1 h2 h3 h4 h5 h7 h6 hzS
  have := hp hzS
  have := he hzS
  obtain ⟨H⟩ := hz hzS
  exact H.toIn717F hP hcf I7 GD hdeck hPm hPc hf.1 hf.2.1 hf.2.2 (hg hzS) (hgn hzS) C.hφ C.hφ1
    (h1 hzS) (h2 hzS) (h3 hzS) hR (h4 hzS) h6 (h7 hzS) hκ h5 hμerg hL

end Sat6L717
end Thm18
end RationalBilliards
