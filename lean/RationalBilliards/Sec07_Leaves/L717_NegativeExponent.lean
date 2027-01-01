/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.L717_Dichotomy

/-!
# Lemma 7.17, the step `r = 1`, `α < 0`

`no_field_one_neg`: "A field with `r = 1`, `α < 0`" (tex 2812–2826) does not exist at almost every
centre. The sheet and the maps of the paper's proof are constructed from the field, and the
discrete backward averages of the label (`BackAvg`) give the contradiction.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix CompactlySupported BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace RationalBilliards
namespace Sat6L717

/-- Cesàro averages of a sequence from the index `j` on have the same limit. -/
theorem tendsto_shift_average {u : ℕ → ℝ} {m : ℝ}
    (h : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, u i) / N) atTop (𝓝 m)) (j : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ L ∈ Finset.range n, u (j + L)) atTop (𝓝 m) := by
  have h1 := h.comp (tendsto_add_atTop_nat j)
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + j) / n) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 + (j : ℝ) / n) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ))
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
  have h3 := tendsto_const_div_atTop_nhds_zero_nat (∑ i ∈ Finset.range j, u i)
  have h4 := (h1.mul h2).sub h3
  rw [mul_one, sub_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hnj : (n : ℝ) + j ≠ 0 := by positivity
  have hs : ∑ i ∈ Finset.range (n + j), u i =
      ∑ i ∈ Finset.range j, u i + ∑ L ∈ Finset.range n, u (j + L) := by
    rw [add_comm n j, Finset.sum_range_add]
  simp only [Function.comp_apply, hs, Nat.cast_add]
  field_simp
  ring

end Sat6L717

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

/-- **The discrete backward averages of `η` tend to `μ`** on compactly supported functions
(Corollary 4.5 at integer times, tex 1605-1619: `η` is a label, so Lemma 2.3, which concerns
measures dominated by `ν`, does not apply to it). -/
def BackAvg (_I : StratumInputs 𝔐 μ) (η : Measure (unitAreaLocus A)) : Prop :=
  ∀ f : CompactlySupportedContinuousMap (unitAreaLocus A) ℝ, (∀ x, 0 ≤ f x) →
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, ∫ x, f (SL2.aSL (-((i : ℝ) + 1)) • x) ∂η) / N)
      atTop (𝓝 (∫ x, f x ∂μ))

variable (I Pf) in
/-- **The critical sets are null for the counting lift of `μ`** (G, tex 2818-2822): for a
measurable `B` constant on the enlarged cosets and `α ≠ 0`, the good points with
`e^h (B + α t) = 0` form a null set. -/
def CritNull (D₀ : I.CoordData dw dq) : Prop :=
  ∀ B : I.G.Mt → ℝ, Measurable B → (∀ x y, qcP Pf x = qcP Pf y → B x = B y) → ∀ α : ℝ, α ≠ 0 →
    I.G.lift μ {q | GoodF D₀ Pf q ∧ xiCoord D₀ B α q = 0} = 0

/-- the projection of a measurable null set of the counting lift is null -/
lemma measure_pr_image_eq_zero (I7 : Sec7Inputs I.G) {ν : Measure (unitAreaLocus A)}
    {F : Set I.G.Mt} (hF : MeasurableSet F) (h0 : I.G.lift ν F = 0) :
    ν (I.G.pr '' F) = 0 := by
  have := I7.standardBorel
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have : StandardBorelSpace (unitAreaLocus A) := inferInstance
  obtain ⟨V, hVm, hVc, hVi⟩ := LabelNullMeasS.exists_injCover I I7
  have hc := LabelNullMeas.measurable_encard_fiber (Λ := Unit) I.G.pr_cont.measurable V hVm hVc
    hVi (MeasurableSet.univ.prod hF)
  have hcm : Measurable fun x : unitAreaLocus A =>
      (({p | I.G.pr p = x ∧ p ∈ F}).encard : ℝ≥0∞) := by
    have hu : Measurable fun x : unitAreaLocus A => ((), x) := measurable_const.prodMk measurable_id
    have := hc.comp hu
    simp only [mem_prod, mem_univ, true_and] at this
    exact this
  rw [LabelNullMeasS.lift_eq_lintegral I ν hF, lintegral_eq_zero_iff hcm] at h0
  refine measure_mono_null ?_ (ae_iff.1 h0)
  rintro _ ⟨p, hp, rfl⟩ h
  have h1 : ({q | I.G.pr q = I.G.pr p ∧ q ∈ F}).encard = 0 := by
    have h2 : (({q | I.G.pr q = I.G.pr p ∧ q ∈ F}).encard : ℝ≥0∞) = 0 := h
    exact_mod_cast h2
  exact (encard_eq_zero.1 h1 ▸ (⟨rfl, hp⟩ : p ∈ {q | I.G.pr q = I.G.pr p ∧ q ∈ F}) :
    p ∈ (∅ : Set I.G.Mt))

/-- **The limit point of the images under `P_L`** (tex 2814-2817): coordinates
`(h, -B/α, d, u)` in the enlarged coset of `x`. -/
noncomputable def limOne (D₀ : I.CoordData dw dq)
    (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)) (α : ℝ) (x : I.G.Mt) : I.G.Mt :=
  PLglob D₀ Pf (fun y b => (b.1, -(Fv y).2.2.1 / α, (Fv y).2.2.2)) x

lemma measurable_limOne (GD : GeomData I) (D₀ : I.CoordData dw dq) (hPm : Measurable Pf)
    {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} (hFvm : Measurable Fv) (α : ℝ) :
    Measurable (limOne D₀ Pf Fv α) := by
  have h : Measurable fun yb : I.G.Mt × (ℝ × ℝ × (Fin dq → ℝ)) => Fv yb.1 :=
    hFvm.comp measurable_fst
  exact measurable_PLglob GD D₀ hPm (measurable_snd.fst.prodMk
    ((h.snd.snd.fst.neg.div_const α).prodMk h.snd.snd.snd))

/-- the images under `P_L` tend to the limit point, also on the base -/
lemma tendsto_pr_PLone (I7 : Sec7Inputs I.G)
    (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p') {D₀ : I.CoordData dw dq}
    {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} {α : ℝ} (hα : α < 0) (hF1 : ∀ x, (Fv x).1 = 1)
    (hFα : ∀ x, (Fv x).2.1 = α) {x : I.G.Mt} (hx : GoodF D₀ Pf x) :
    Tendsto (fun L : ℕ => I.G.pr (PLone D₀ Pf Fv (L : ℤ) x)) atTop
      (𝓝 (I.G.pr (limOne D₀ Pf Fv α x))) := by
  refine (I.G.pr_cont.tendsto _).comp ?_
  have h := ((hx.1.continuous_PsiN I7).tendsto _).comp
    (tendsto_coordsN_PLone hPc hα hF1 hFα (fun _ => rfl) hx)
  rw [limOne, PLglob_eq _ hx]
  refine h.congr fun L => ?_
  have hq : qcP Pf (PLone D₀ Pf Fv (L : ℤ) x) = qcP Pf x := by
    rw [PLone, qcP_aSL, qcP_PLglob hPc]
  have hg : GoodF D₀ Pf (PLone D₀ Pf Fv (L : ℤ) x) :=
    goodF_of_comp_Z0 hPc (Prod.ext_iff.1 hq).1 hx
  rw [Function.comp_apply, ← PsiN_eq_of_qcP hPc hx hq, PsiN_coordsN hg.1]

/-- the limit point is good and lies in the critical set `ξ = 0` -/
lemma limOne_mem (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    {D₀ : I.CoordData dw dq} {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} {α : ℝ} (hα : α ≠ 0)
    (hFv : ∀ x y, qcP Pf x = qcP Pf y → Fv x = Fv y) {x : I.G.Mt} (hx : GoodF D₀ Pf x) :
    GoodF D₀ Pf (limOne D₀ Pf Fv α x) ∧
      xiCoord D₀ (fun y => (Fv y).2.2.1) α (limOne D₀ Pf Fv α x) = 0 := by
  have hq : qcP Pf (limOne D₀ Pf Fv α x) = qcP Pf x := qcP_PLglob hPc _ x
  refine ⟨goodF_of_comp_Z0 hPc (Prod.ext_iff.1 hq).1 hx, ?_⟩
  have hc : coordsN D₀ (limOne D₀ Pf Fv α x) = _ := coordsN_PLglob hPc _ hx
  unfold xiCoord
  rw [hc]
  simp only [hFv _ _ hq]
  rw [mul_div_cancel₀ _ hα, add_neg_cancel, mul_zero]

include hS in
/-- finite measures on the unit area locus are outer regular -/
lemma outerRegular_base (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] :
    ν.OuterRegular := by
  have : LocallyCompactSpace (unitAreaLocus A) := locallyCompact_base (κ := κ) (g := g)
  have : TopologicalSpace.MetrizableSpace (unitAreaLocus A) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  infer_instance

/-- **`FieldOneNegDataD` is constructed on the pinned sheets** (tex 2812-2826): for a field over
`(1, α)`, `α < 0`, of the enlarged cosets.  Hypotheses besides those of `exists_oneSheets`: (5.4),
the discrete averages of `η` and the null critical sets (G). -/
theorem exists_oneNegData {hP : ProperModDeck I.G} [IsProbabilityMeasure η] [IsFiniteMeasure μ]
    (𝒜 : SheetAtlas I.G) (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q') (hV : 0 < I.G.V.dV)
    {D₀ : I.CoordData dw dq} (hG : ∀ᵐ p ∂(I.G.lift η), SlicePL.GoodF D₀ Pf p)
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw D₀ (Zs D₀ p) *ᵥ u) = Mw D₀ (Zs D₀ (γ • p)) *ᵥ u')
    (he : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ (D₀.e (Zs D₀ p)) =
        a • D₀.e (Zs D₀ (γ • p)) + Mw D₀ (Zs D₀ (γ • p)) *ᵥ ue)
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hPidem : ∀ᵐ p ∂(I.G.lift η), Pf (Z0 I p) * Pf (Z0 I p) = Pf (Z0 I p))
    (hPeq : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ v, Pf (Z0 I p) *ᵥ v = 0 →
      Pf (Z0 I (γ • p)) *ᵥ I.G.ρ γ v = 0)
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (horth : ∀ᵐ p ∂(I.G.lift η), ∀ w ∈ WOf D₀ p, vcOf D₀ p ⬝ᵥ w = 0)
    (hY5 : ∀ᵐ y ∂(I.G.lift η), I.G.YperpEventually y)
    (hback : BackAvg I η) (hcrit : CritNull I Pf D₀)
    {α : ℝ} (hα : α < 0) {Fc : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)}
    (C : CosetField Pf D₀ η φ Fc 1 α) :
    Nonempty (I.FieldOneNegDataD hP η α) := by
  classical
  have := measurableEq_idx GD
  have := outerRegular_base (g := g) (κ := κ) μ
  have : LocallyCompactSpace (unitAreaLocus A) := locallyCompact_base (κ := κ) (g := g)
  have hact : ∀ s : ℝ, Measurable fun x : unitAreaLocus A => SL2.aSL s • x := fun s =>
    (continuous_const_smul _).measurable
  have : ∀ k : ℕ, IsFiniteMeasure (η.map fun x => SL2.aSL (-(k : ℝ)) • x) := fun k =>
    inferInstance
  obtain ⟨E, χ', hEm, hE, hEg, hχ'm, hsheet⟩ := exists_oneSheets (hP := hP) 𝒜 I7 GD hdeck hPm hPc
    hV hG hW he hcompl hPidem hPeq hgood horth C
  set B : I.G.Mt → ℝ := fun x => (C.Fv x).2.2.1 with hBdef
  have hBm : Measurable B := C.hFvm.snd.snd.fst
  have hBc : ∀ x y, qcP Pf x = qcP Pf y → B x = B y := fun x y h => by
    simp only [hBdef, C.hFv x y h]
  set ξs := xiCoord D₀ B α with hξs
  have hξm : Measurable ξs := measurable_xiCoord D₀ hBm α
  have hF : ∀ᵐ p ∂(I.G.lift η), NFrame D₀ p := hG.mono fun _ h => h.1
  set F₀ : Set I.G.Mt := {q | GoodF D₀ Pf q ∧ ξs q = 0} with hF₀
  have hF₀m : MeasurableSet F₀ :=
    (measurableSet_goodF D₀ hPm).inter (hξm (measurableSet_singleton 0))
  choose S hS using hsheet
  refine ⟨{ X' := unitAreaLocus A
            P := PLone D₀ Pf C.Fv
            hPm := fun L => measurable_PLone GD D₀ hPm C.hFvm (L : ℤ)
            ξ := fun j => xiOne D₀ B α (j : ℤ)
            ζn := fun j => zetaOne D₀ C.Fv (j : ℤ)
            hξm := fun j => measurable_xiOne GD D₀ hBm α j
            hζnm := fun j => measurable_zetaOne D₀ C.hFvm j
            χ := χ'
            χ0 := χ'
            hχ0 := hχ'm
            hζ := fun _ _ => norm_nonneg _
            ζ0n := zetaOne D₀ C.Fv 0
            hζ0 := measurable_zetaOne D₀ C.hFvm 0
            e := e0C (vhOf D₀) ξs
            he := measurable_e0C (measurable_vhOf GD D₀) hξm
            π := I.G.pr
            hπ := I.G.pr_cont.measurable
            μX := μ
            ηX := fun k => η.map fun x => SL2.aSL (-(k : ℝ)) • x
            qinf := fun x => I.G.pr (limOne D₀ Pf C.Fv α x)
            hqinf := I.G.pr_cont.measurable.comp (measurable_limOne GD D₀ hPm C.hFvm α)
            Snull := I.G.pr '' F₀
            hnull := measure_pr_image_eq_zero I7 hF₀m (hcrit B hBm hBc α hα.ne)
            hdec := by
              filter_upwards [hY5, hF] with y h1 h2
              exact tendsto_e0C h1 (omega_vhOf D₀ h2)
            havg := fun j ψ hψ => by
              have h := tendsto_shift_average (hback ψ hψ) j
              refine h.congr fun n => ?_
              congr 1
              refine Finset.sum_congr rfl fun L _ => ?_
              rw [integral_map (f := fun x => ψ x) (hact _).aemeasurable
                ψ.continuous.aestronglyMeasurable]
              push_cast
              simp only [add_assoc]
            G₀ := E
            hG₀ := fun j => by
              rw [← Measure.map_apply (measurable_projRet hP j) hEm.compl,
                map_projRet hP η hgood j, ← rhoLift_natCast]
              exact hE j
            hsheets := fun K hK => ?_ }⟩
  obtain ⟨F, hFc⟩ := 𝒜.cover K hK
  refine ⟨F.card, fun k =>
    { C := (S (F.equivFin.symm k).1).C
      C_pos := (S (F.equivFin.symm k).1).C_pos
      sheet :=
        { I := (S (F.equivFin.symm k).1).sheet.I
          O := (S (F.equivFin.symm k).1).sheet.O
          measurableSet_I := (S (F.equivFin.symm k).1).sheet.measurableSet_I
          measurableSet_O := (S (F.equivFin.symm k).1).sheet.measurableSet_O
          injOn_O := (S (F.equivFin.symm k).1).sheet.injOn_O
          δ := (S (F.equivFin.symm k).1).sheet.δ
          δ_pos := (S (F.equivFin.symm k).1).sheet.δ_pos
          margin := (S (F.equivFin.symm k).1).sheet.margin
          PLm := (S (F.equivFin.symm k).1).sheet.PLm
          chi_eq := (S (F.equivFin.symm k).1).sheet.chi_eq
          proj := fun j T hT => by
            rw [rhoLift_natCast]
            exact lift_inter_le_indicator _ (S (F.equivFin.symm k).1).sheet.injOn_O hT
              (S (F.equivFin.symm k).1).sheet.measurableSet_O
          lim := fun j x hx _ => tendsto_pr_PLone I7 hPc hα C.hF1 C.hFα
            (hEg x ((hS _).2 hx)).2.2
          lim_mem := fun j x hx _ => mem_image_of_mem _
            (limOne_mem hPc hα.ne C.hFv (hEg x ((hS _).2 hx)).2.2)
          zeta_le := (S (F.equivFin.symm k).1).sheet.zeta_le
          xi_le := (S (F.equivFin.symm k).1).sheet.xi_le } }, ?_⟩
  rintro x ⟨hxK, hxE⟩
  obtain ⟨i, hiF, hxi⟩ := mem_iUnion₂.1 (hFc ⟨hxK, (hEg x hxE).1⟩)
  refine mem_iUnion.2 ⟨F.equivFin ⟨i, hiF⟩, ?_⟩
  show x ∈ (S (F.equivFin.symm (F.equivFin ⟨i, hiF⟩)).1).sheet.I
  rw [Equiv.symm_apply_apply]
  exact (hS i).1 ⟨hxi, hxE⟩

/-- **Step "A field with `r = 1`, `α < 0`" of Lemma 7.17 for the centred stage rays** (tex
2812-2826): no measurable field is almost everywhere the unique element of the ray algebra over
`(1, α)`, `α < 0`.  Everything about the field, its lifts and its sheets is constructed; the
hypotheses are the stage facts, the atlas (G), `hker` (tex 2729-2732), `horth` (D/C), (5.4), the
averages of `η` (`BackAvg`, `hgen`: E, tex 1605-1619) and `CritNull` (G). -/
theorem no_field_one_neg {hP : ProperModDeck I.G} [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η] [IsFiniteMeasure μ]
    [PolishSpace I.G.Mt] (𝒜 : SheetAtlas I.G)
    (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hG : ∀ᵐ p ∂(I.G.lift η), SlicePL.GoodF (D η) Pf p) (hQK : ∀ v, (D η).ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw (D η) (Zs (D η) p) *ᵥ u) = Mw (D η) (Zs (D η) (γ • p)) *ᵥ u')
    (he : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ ((D η).e (Zs (D η) p)) =
        a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hΘm : ∀ f : C_c(ℝ × ℝ × (Fin dq → ℝ), ℝ), Measurable fun p =>
      ∫ z, f z ∂(ThC Pf D lab η φ p))
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hPidem : ∀ᵐ p ∂(I.G.lift η), Pf (Z0 I p) * Pf (Z0 I p) = Pf (Z0 I p))
    (hPeq : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ v, Pf (Z0 I p) *ᵥ v = 0 →
      Pf (Z0 I (γ • p)) *ᵥ I.G.ρ γ v = 0)
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiCL D lab p))
    (hΨc : ∀ᵐ p ∂(I.G.lift η), Continuous (PsiCL D lab p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞, lcOf I (qcP Pf) η (qcP Pf p) =
      c • ((ThC Pf D lab η φ p).prod (volume : Measure (Fin (dw + 1) → ℝ))).map
        (PsiCL D lab p))
    (hker : ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Fin dq → ℝ),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (ThC Pf D lab η φ p) → b = 0 ∧ d = 0)
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good) (hsupp : η (μ.support)ᶜ = 0)
    (horth : ∀ᵐ p ∂(I.G.lift η), ∀ w ∈ WOf (D η) p, vcOf (D η) p ⬝ᵥ w = 0)
    (hY5 : ∀ᵐ y ∂(I.G.lift η), I.G.YperpEventually y)
    (hback : BackAvg I η) (hcrit : CritNull I Pf (D η))
    (hgen : ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂η) / T) atTop (𝓝 (∫ x, f x ∂μ)))
    {α : ℝ} (hα : α < 0) {Fc : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} (hFcm : Measurable Fc)
    (hFc : ∀ᵐ p ∂(I.G.lift η), Fc p ∈ rayAlgebra (ThC Pf D lab η φ p) ∧ prRA (Fc p) = (1, α) ∧
      ∀ F ∈ rayAlgebra (ThC Pf D lab η φ p), prRA F = (1, α) → F = Fc p) : False := by
  have := measurableEq_idx GD
  have := I7.standardBorel
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨C⟩ := exists_cosetField I7 GD hdeck hPm hPc hlab hG hQK hW he hφ hφ1 hΘm hcompl hPidem
    hPeq hΨe hΨc h77 hker hFcm hFc
  obtain ⟨Dt⟩ := exists_oneNegData (hP := hP) 𝒜 I7 GD hdeck hPm hPc (dV_pos_of_prob hsupp) hG hW he
    hcompl hPidem hPeq hgood horth hY5 hback hcrit hα C
  exact StratumInputs.false_of_field_one_neg_B I η (lift_ne_zero_of_prob η hsupp) hα
    (Dt.toB hgood hgen)

/-- **The field `hdataNeg` of the Lemma 7.17 bundles is a theorem** under the hypotheses of
`no_field_one_neg`. -/
theorem hdataNeg_of_stage {hP : ProperModDeck I.G} [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η] [IsFiniteMeasure μ]
    [PolishSpace I.G.Mt] (𝒜 : SheetAtlas I.G)
    (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hG : ∀ᵐ p ∂(I.G.lift η), SlicePL.GoodF (D η) Pf p) (hQK : ∀ v, (D η).ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw (D η) (Zs (D η) p) *ᵥ u) = Mw (D η) (Zs (D η) (γ • p)) *ᵥ u')
    (he : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ ((D η).e (Zs (D η) p)) =
        a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hΘm : ∀ f : C_c(ℝ × ℝ × (Fin dq → ℝ), ℝ), Measurable fun p =>
      ∫ z, f z ∂(ThC Pf D lab η φ p))
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hPidem : ∀ᵐ p ∂(I.G.lift η), Pf (Z0 I p) * Pf (Z0 I p) = Pf (Z0 I p))
    (hPeq : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ v, Pf (Z0 I p) *ᵥ v = 0 →
      Pf (Z0 I (γ • p)) *ᵥ I.G.ρ γ v = 0)
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (PsiCL D lab p))
    (hΨc : ∀ᵐ p ∂(I.G.lift η), Continuous (PsiCL D lab p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞, lcOf I (qcP Pf) η (qcP Pf p) =
      c • ((ThC Pf D lab η φ p).prod (volume : Measure (Fin (dw + 1) → ℝ))).map
        (PsiCL D lab p))
    (hker : ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Fin dq → ℝ),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (ThC Pf D lab η φ p) → b = 0 ∧ d = 0)
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good) (hsupp : η (μ.support)ᶜ = 0)
    (horth : ∀ᵐ p ∂(I.G.lift η), ∀ w ∈ WOf (D η) p, vcOf (D η) p ⬝ᵥ w = 0)
    (hY5 : ∀ᵐ y ∂(I.G.lift η), I.G.YperpEventually y)
    (hback : BackAvg I η) (hcrit : CritNull I Pf (D η))
    (hgen : ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂η) / T) atTop (𝓝 (∫ x, f x ∂μ))) :
    ∀ α : ℝ, α < 0 → ∀ Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ), Measurable Fv →
      (∀ᵐ p ∂(I.G.lift η), Fv p ∈ rayAlgebra (theta77 φ (PsiCL D lab p)
          (lcOf I (qcP Pf) η (qcP Pf p))) ∧ prRA (Fv p) = (1, α) ∧
        ∀ F ∈ rayAlgebra (theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))),
          prRA F = (1, α) → F = Fv p) →
      Nonempty (I.FieldOneNegDataD hP η α) :=
  fun _ hα _ hFvm hFv => (no_field_one_neg (hP := hP) 𝒜 I7 GD hdeck hPm hPc hlab hG hQK hW he hφ
    hφ1 hΘm hcompl hPidem hPeq hΨe hΨc h77 hker hgood hsupp horth hY5 hback hcrit hgen hα hFvm
    hFv).elim

end Sat6L717
end Thm18
end RationalBilliards
