/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Lyapunov.CocycleInCover
import RationalBilliards.Sec12_Closing.MeasureOnSheet
import RationalBilliards.Sec07_Leaves.CompletenessBorel

/-!
# A product chart of the marked cover

"Choose such a small box over a regular open subset of the intrinsic branch, of positive affine
measure.  Take a lift away from distinct branch intersections … Use product coordinates
`Z(p, y) = (p / Ω(p, y), y)`, `p ∈ O ⊂ {Ω(p, y₀) = 1}`, `y ∈ I`, where `O` and `I` are small
bounded open convex sets with compact closures inside a larger chart, and the denominator stays
positive."

`BoxChart G` collects such a chart upstairs; `exists_boxChart` constructs one for every marked cover
that is proper modulo the deck group and every affine measure.  The first rows are written
`p = x₀ + ι u`, `u ∈ ℝ^{dV-1}`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal MatrixGroups

set_option linter.unusedSectionVars false

namespace RationalBilliards
namespace Sat9Box

open Dynamics Moduli Thm18 SectionToBox

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **A product chart of the marked cover** (tex 4997–5007). -/
structure BoxChart (G : Cover (g := g) (κ := κ) μ) where
  x₀ : Fin G.V.dV → ℝ
  y₀ : Fin G.V.dV → ℝ
  ι : (Fin (G.V.dV - 1) → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ)
  l : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin (G.V.dV - 1) → ℝ)
  ρ : ℝ
  Zt : (Fin (G.V.dV - 1) → ℝ) × (Fin G.V.dV → ℝ) → G.Mt
  Oo : Set G.Mt
  hx₀ : G.V.Ωf x₀ y₀ = 1
  hιy : ∀ u, G.V.Ωf (ι u) y₀ = 0
  hlι : ∀ u, l (ι u) = u
  hιl : ∀ v, G.V.Ωf v y₀ = 0 → ι (l v) = v
  hρ : 0 < ρ
  hD : ∀ u ∈ Metric.closedBall (0 : Fin (G.V.dV - 1) → ℝ) ρ, ∀ y ∈ Metric.closedBall y₀ ρ,
    1 / 2 < G.V.Ωf (x₀ + ι u) y ∧ G.V.Ωf (x₀ + ι u) y < 2
  Zt_cont : ContinuousOn Zt (Metric.closedBall 0 ρ ×ˢ Metric.closedBall y₀ ρ)
  Zt_mem : ∀ z ∈ Metric.closedBall (0 : Fin (G.V.dV - 1) → ℝ) ρ ×ˢ Metric.closedBall y₀ ρ,
    Zt z ∈ Oo
  dev_Zt : ∀ z ∈ Metric.closedBall (0 : Fin (G.V.dV - 1) → ℝ) ρ ×ˢ Metric.closedBall y₀ ρ,
    G.dev (Zt z) = ((G.V.Ωf (x₀ + ι z.1) z.2)⁻¹ • (x₀ + ι z.1), z.2)
  isOpen_Oo : IsOpen Oo
  inj_pr : InjOn G.pr Oo
  inj_dev : InjOn G.dev Oo
  single : ∀ q ∈ Oo, G.pr q ∈ G.Ωs
  pos : ∀ O : Set G.Mt, IsOpen O → Zt (0, y₀) ∈ O → μ (G.pr '' O) ≠ 0
  ε : ℝ
  C : ℝ≥0∞
  hε : 0 < ε
  hε1 : ε < 1
  hC : C ≠ ∞
  sheet : ∀ T ⊆ Oo, MeasurableSet T →
    μ (G.pr '' T) = C * volume (coneSet G (Ioo (1 - ε) (1 + ε)) T)

/-- a center: a single-branch point all of whose neighbourhoods are charged by `μ` -/
theorem exists_center (G : Cover (g := g) (κ := κ) μ) (hμ : μ ≠ 0) :
    ∃ p : G.Mt, G.pr p ∈ G.Ωs ∧ ∀ O : Set G.Mt, IsOpen O → p ∈ O → μ (G.pr '' O) ≠ 0 := by
  let 𝒰 := TopologicalSpace.countableBasis G.Mt
  have h𝒰 := TopologicalSpace.isBasis_countableBasis G.Mt
  let B : Set (Set G.Mt) := {U ∈ 𝒰 | μ (G.pr '' U) = 0}
  have hB : μ (G.pr '' ⋃₀ B) = 0 := by
    rw [sUnion_eq_biUnion, image_iUnion₂]
    exact (measure_biUnion_null_iff ((TopologicalSpace.countable_countableBasis G.Mt).mono
      (sep_subset _ _))).2 fun U hU => hU.2
  have : (ae μ).NeBot := ae_neBot.2 hμ
  obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := ((G.ae_Ωs.and Measure.support_mem_ae).and
    (measure_eq_zero_iff_ae_notMem.1 hB)).exists
  obtain ⟨p, rfl⟩ := G.pr_surj x hx2
  refine ⟨p, hx1, fun O hO hp h0 => ?_⟩
  obtain ⟨U, hU, hpU, hUO⟩ := h𝒰.mem_nhds_iff.1 (hO.mem_nhds hp)
  exact hx3 ⟨p, ⟨U, ⟨hU, measure_mono_null (image_mono hUO) h0⟩, hpU⟩, rfl⟩

set_option maxHeartbeats 1600000 in
/-- **A product chart exists** -/
theorem exists_boxChart (G : Cover (g := g) (κ := κ) μ) (hG : Sat7.ProperMod G)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) : Nonempty (BoxChart G) := by
  classical
  have hprob := hμ.isProbabilityMeasure
  obtain ⟨p, hpΩ, hpos⟩ := exists_center G hprob.ne_zero
  obtain ⟨O, hOo, hpO, hOpr, hOdev, ε, C, hε, hε1, hC, hsheet⟩ := exists_sheet G hμ p
  obtain ⟨E, hpE, hfE⟩ := G.dev_local p
  have hEd : ∀ q, (E q).1 = G.dev q := fun q => by rw [← hfE]
  set x₀ := (G.dev p).1 with hx₀
  set y₀ := (G.dev p).2 with hy₀
  have h1 : G.V.Ωf x₀ y₀ = 1 := G.dev_area p
  -- linear coordinates of `y₀^⊥`
  obtain ⟨ι, l, hιy, hlι, hιl⟩ : ∃ (ι : (Fin (G.V.dV - 1) → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ))
      (l : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin (G.V.dV - 1) → ℝ)), (∀ u, G.V.Ωf (ι u) y₀ = 0) ∧
      (∀ u, l (ι u) = u) ∧ ∀ v, G.V.Ωf v y₀ = 0 → ι (l v) = v := by
    have hsurj : LinearMap.range (G.V.Ωf.flip y₀) = ⊤ := by
      refine eq_top_iff.2 fun c _ => ⟨c • x₀, ?_⟩
      rw [map_smul, LinearMap.flip_apply, h1, smul_eq_mul, mul_one]
    have h := LinearMap.finrank_range_add_finrank_ker (G.V.Ωf.flip y₀)
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
    have hd : Module.finrank ℝ (Fin (G.V.dV - 1) → ℝ) =
        Module.finrank ℝ (LinearMap.ker (G.V.Ωf.flip y₀)) := by
      rw [Module.finrank_fin_fun]; omega
    let e := LinearEquiv.ofFinrankEq _ _ hd
    let ι := (LinearMap.ker (G.V.Ωf.flip y₀)).subtype ∘ₗ e.toLinearMap
    have hι : Function.Injective ι := Subtype.val_injective.comp e.injective
    obtain ⟨l, hl⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hι)
    have hli : ∀ u, l (ι u) = u := fun u => LinearMap.congr_fun hl u
    refine ⟨ι, l, fun u => (e u).2, hli, fun v hv => ?_⟩
    obtain ⟨u, hu⟩ := e.surjective ⟨v, hv⟩
    have h2 : ι u = v := congrArg Subtype.val hu
    rw [← h2, hli]
  -- the chart
  have hsing : IsOpen (G.pr ⁻¹' G.Ωs) :=
    (G.isClosed_multBranch hG).isOpen_compl.preimage G.pr_cont
  set O' := O ∩ G.pr ⁻¹' G.Ωs with hO'
  have hO'o : IsOpen O' := hOo.inter hsing
  have ho : IsOpen (E '' (E.source ∩ O')) :=
    E.isOpen_image_of_subset_source (E.open_source.inter hO'o) inter_subset_left
  obtain ⟨B, hB, hBO⟩ := isOpen_induced_iff.1 ho
  have hBO' : ∀ z : Sat9Top.H G.V, z.1 ∈ B ↔ z ∈ E '' (E.source ∩ O') := fun z => by
    rw [← hBO]; rfl
  have hιc : Continuous ι := ι.continuous_of_finiteDimensional
  let D : (Fin (G.V.dV - 1) → ℝ) × (Fin G.V.dV → ℝ) → ℝ := fun z => G.V.Ωf (x₀ + ι z.1) z.2
  have hDc : Continuous D := (Sat9Top.cont_Ω G.V).comp
    ((continuous_const.add (hιc.comp continuous_fst)).prodMk continuous_snd)
  let Θ : (Fin (G.V.dV - 1) → ℝ) × (Fin G.V.dV → ℝ) → (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) :=
    fun z => ((D z)⁻¹ • (x₀ + ι z.1), z.2)
  have hD0 : D (0, y₀) = 1 := by simp only [D, map_zero, add_zero, h1]
  have hΘ0 : Θ (0, y₀) = G.dev p := by
    simp only [Θ, hD0, inv_one, one_smul, map_zero, add_zero]; rfl
  have hΘc : ContinuousAt Θ (0, y₀) := by
    refine ContinuousAt.prodMk ((hDc.continuousAt.inv₀ (by rw [hD0]; exact one_ne_zero)).smul ?_)
      continuous_snd.continuousAt
    exact (continuous_const.add (hιc.comp continuous_fst)).continuousAt
  have hnear : ∀ᶠ z in 𝓝 ((0 : Fin (G.V.dV - 1) → ℝ), y₀),
      (1 / 2 < D z ∧ D z < 2) ∧ Θ z ∈ B := by
    refine ((hDc.continuousAt.eventually_const_lt (by rw [hD0]; norm_num)).and
      (hDc.continuousAt.eventually_lt_const (by rw [hD0]; norm_num))).and
        (hΘc.preimage_mem_nhds (hB.mem_nhds ?_))
    rw [hΘ0, ← hEd]
    exact (hBO' _).2 ⟨p, ⟨hpE, hpO, hpΩ⟩, rfl⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnear
  have hball' : ∀ z ∈ Metric.closedBall (0 : Fin (G.V.dV - 1) → ℝ) ρ ×ˢ Metric.closedBall y₀ ρ,
      (1 / 2 < D z ∧ D z < 2) ∧ Θ z ∈ B := fun z hz => hball (by
    rw [Metric.mem_closedBall, Prod.dist_eq]; exact max_le hz.1 hz.2)
  have hΘΩ : ∀ z, D z ≠ 0 → G.V.Ωf (Θ z).1 (Θ z).2 = 1 := fun z hz => by
    simp only [Θ, LinearMap.map_smul₂, smul_eq_mul]
    exact inv_mul_cancel₀ hz
  let τ : (Fin (G.V.dV - 1) → ℝ) × (Fin G.V.dV → ℝ) → Sat9Top.H G.V := fun z =>
    if h : D z ≠ 0 then ⟨Θ z, hΘΩ z h⟩ else E p
  have hDne : ∀ z ∈ Metric.closedBall (0 : Fin (G.V.dV - 1) → ℝ) ρ ×ˢ Metric.closedBall y₀ ρ,
      D z ≠ 0 := fun z hz => (lt_trans (by norm_num) (hball' z hz).1.1).ne'
  have hτ : ∀ z ∈ Metric.closedBall (0 : Fin (G.V.dV - 1) → ℝ) ρ ×ˢ Metric.closedBall y₀ ρ,
      (τ z).1 = Θ z := fun z hz => by simp only [τ, dite_eq_left (hDne z hz)]
  have hτm : ∀ z ∈ Metric.closedBall (0 : Fin (G.V.dV - 1) → ℝ) ρ ×ˢ Metric.closedBall y₀ ρ,
      τ z ∈ E '' (E.source ∩ O') := fun z hz => (hBO' _).1 (by
    rw [hτ z hz]; exact (hball' z hz).2)
  have hτt : ∀ z ∈ Metric.closedBall (0 : Fin (G.V.dV - 1) → ℝ) ρ ×ˢ Metric.closedBall y₀ ρ,
      τ z ∈ E.target := fun z hz => by
    obtain ⟨q, hq, h⟩ := hτm z hz
    rw [← h]; exact E.map_source hq.1
  have hZO : ∀ z ∈ Metric.closedBall (0 : Fin (G.V.dV - 1) → ℝ) ρ ×ˢ Metric.closedBall y₀ ρ,
      E.symm (τ z) ∈ O' := fun z hz => by
    obtain ⟨q, hq, h⟩ := hτm z hz
    rw [← h, E.left_inv hq.1]; exact hq.2
  have hdev : ∀ z ∈ Metric.closedBall (0 : Fin (G.V.dV - 1) → ℝ) ρ ×ˢ Metric.closedBall y₀ ρ,
      G.dev (E.symm (τ z)) = Θ z := fun z hz => by
    rw [← hEd, E.right_inv (hτt z hz), hτ z hz]
  have h0mem : ((0 : Fin (G.V.dV - 1) → ℝ), y₀) ∈
      Metric.closedBall (0 : Fin (G.V.dV - 1) → ℝ) ρ ×ˢ Metric.closedBall y₀ ρ :=
    ⟨Metric.mem_closedBall_self hρ.le, Metric.mem_closedBall_self hρ.le⟩
  have hZ0 : E.symm (τ (0, y₀)) = p :=
    hOdev (hZO _ h0mem).1 hpO (by rw [hdev _ h0mem, hΘ0])
  exact ⟨{
    x₀ := x₀, y₀ := y₀, ι := ι, l := l, ρ := ρ, Zt := fun z => E.symm (τ z), Oo := O'
    hx₀ := h1, hιy := hιy, hlι := hlι, hιl := hιl, hρ := hρ
    hD := fun u hu y hy => (hball' (u, y) ⟨hu, hy⟩).1
    Zt_cont := by
      refine E.continuousOn_symm.comp (fun z hz => tendsto_subtype_rng.2 ?_) hτt
      have h5 : ContinuousOn (Subtype.val ∘ τ)
          (Metric.closedBall (0 : Fin (G.V.dV - 1) → ℝ) ρ ×ˢ Metric.closedBall y₀ ρ) := by
        refine ContinuousOn.congr (f := Θ) ?_ hτ
        refine ContinuousOn.prodMk ((hDc.continuousOn.inv₀ hDne).smul ?_)
          continuous_snd.continuousOn
        exact (continuous_const.add (hιc.comp continuous_fst)).continuousOn
      exact h5 z hz
    Zt_mem := hZO, dev_Zt := hdev, isOpen_Oo := hO'o
    inj_pr := hOpr.mono inter_subset_left, inj_dev := hOdev.mono inter_subset_left
    single := fun q hq => hq.2
    pos := fun U hU h => hpos U hU (by rwa [hZ0] at h)
    ε := ε, C := C, hε := hε, hε1 := hε1, hC := hC
    sheet := fun T hT hTm => hsheet T (hT.trans inter_subset_left) hTm }⟩

end Sat9Box
end RationalBilliards
