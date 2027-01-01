/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.L716_OneBox
import RationalBilliards.Sec07_Leaves.CoordinateData
import RationalBilliards.Sec07_Leaves.CommonUnits

/-!
# Good centres almost everywhere, and nested partitions

The component leaf of a disintegration over the larger cosets is again disintegrated by the leaves
of the larger cosets (`CoordData.secLeaf_nested`, tex 2407–2413); a centre of a flat locally finite
leaf is good (`good_of_leaf`), and almost every centre is good at a positive and at a negative
stage (`ae_good_pos`, `ae_good_neg`).
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Centered LabelMeas Units2 SectionToBox

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace StratumInputs

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ}

namespace CoordData

variable {dw dq : ℕ} (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))

/-- the `W⁺` coordinate vector with `W` coordinates `w` and zero quotient coordinates -/
def cW (w : Ew dw) : IZ dw dq → ℝ := Sum.elim w 0

lemma convL_cW (w : Ew dw) : convL dw dq (cW (dq := dq) w) = (w, 0) := by
  rw [convL_apply]
  rfl

/-- **Nested partitions** (tex 2407–2413): the component leaf of the chosen larger-coset
disintegration coarsened to the components (`IsFiberDisintegration.fst_condKernel`), read in the
section coordinates of a complete component, is disintegrated over the larger-coset index by the
chosen larger-coset leaves read in section coordinates. -/
theorem secLeaf_nested (I7 : Sec7Inputs I.G) [IsFiniteMeasure η] {b : I.G.Cmp}
    (hbc : b ∈ I.G.completeC) :
    IsFiberDisintegration
      ((((D.dis η).1.condKernel b).bind fun a => (D.dis η).2 (b, a)).comap (I.G.Φ b))
      (fun w => (D.qc (I.G.Φ b w)).2) ((D.dis η).1.condKernel b)
      (fun a => ((D.dis η).2 (b, a)).comap (I.G.Φ b)) := by
  have := measurableEq_index I7
  have hdis := D.dis_spec η I7
  have hΦ := Cover.measurableEmbedding_Φ I7 hbc
  have hlcb : Measurable fun a => (D.dis η).2 (b, a) :=
    hdis.measurable_kappa.comp measurable_prodMk_left
  refine ⟨measurable_snd.comp (D.measurable_qc.comp (I.G.measurable_Φ b)), fun E hE => ?_,
    fun E hE => ?_, fun a S hS ha => ?_⟩
  · simp_rw [hΦ.comap_apply]
    exact (Measure.measurable_coe (hΦ.measurableSet_image' hE)).comp hlcb
  · rw [hΦ.comap_apply, Measure.bind_apply (hΦ.measurableSet_image' hE) hlcb.aemeasurable]
    simp_rw [hΦ.comap_apply]
  · rw [hΦ.comap_apply]
    refine measure_mono_null ?_ (hdis.fiber (b, a) ({(b, a)}ᶜ) (measurableSet_singleton _).compl
      (by simp))
    rintro _ ⟨w, hw, rfl⟩ hq
    have hq' : D.qc (I.G.Φ b w) = (b, a) := by simpa using hq
    exact ha (by simpa [hq'] using hw)

/-- the chosen larger-coset leaf at `(b, a)` read in section coordinates is carried by the
fiber `{w | (qc (Φ_b w)).2 = a}` -/
lemma secLeafC_compl_null (I7 : Sec7Inputs I.G) [IsFiniteMeasure η] {b : I.G.Cmp}
    (hbc : b ∈ I.G.completeC) (a : Fin I.G.V.dV → ℝ) :
    ((D.dis η).2 (b, a)).comap (I.G.Φ b) {w | (D.qc (I.G.Φ b w)).2 = a}ᶜ = 0 := by
  have h := (D.secLeaf_nested η I7 hbc).fiber a {a}ᶜ (measurableSet_singleton a).compl (by simp)
  convert h using 2
  ext w
  simp

/-- **A center of a flat, Radon larger-coset leaf is good** (pointwise form of the paper's "On
the larger coset we have the product of volume in `W` and a Radon measure on `W⁺/W`", tex
2472–2473).  Let `b` be a complete component on which the frame (7.3) is direct (`hfull`), and
`a` a larger-coset index whose chosen leaf, read in section coordinates, is locally finite
(`hloc`) and invariant under the translations `v` with `ι_b v = Z(w, 0)` for the `W` coordinates
`w ∈ Dw` (`hinv`).  Then every center `p` of that larger coset is good. -/
theorem good_of_leaf (I7 : Sec7Inputs I.G) [IsFiniteMeasure η] {b : I.G.Cmp}
    (hbc : b ∈ I.G.completeC)
    (hfull : D.Full (I.G.Φ b 0)) (a : Fin I.G.V.dV → ℝ)
    (hnull : ((D.dis η).2 (b, a)).comap (I.G.Φ b) {w | (D.qc (I.G.Φ b w)).2 = a}ᶜ = 0)
    (hloc : IsLocallyFiniteMeasure (((D.dis η).2 (b, a)).comap (I.G.Φ b)))
    (hinv : ∀ w ∈ Dw dw, ∃ v, I.G.secι b v = D.Z (I.G.Φ b 0) *ᵥ cW (dq := dq) w ∧
      (((D.dis η).2 (b, a)).comap (I.G.Φ b)).map (· + v) = ((D.dis η).2 (b, a)).comap (I.G.Φ b))
    {p : I.G.Mt} (hp : D.qc p = (b, a)) : D.Good η p := by
  set L := ((D.dis η).2 (b, a)).comap (I.G.Φ b) with hL
  have hΦ := Cover.measurableEmbedding_Φ I7 hbc
  have hdis := D.dis_spec η I7
  have hcp : I.G.comp p = b := congrArg Prod.fst hp
  obtain ⟨w₀, rfl⟩ := I.G.surj_Φ b hbc p hcp
  obtain ⟨hιinj, -, -, hdevΦ⟩ := I.G.sec_spec hbc
  set p₀ := I.G.Φ b 0 with hp₀
  set ι := I.G.secι b with hι
  have hcompΦ : ∀ w, I.G.comp (I.G.Φ b w) = b := I.G.comp_Φ b hbc
  have hZ : ∀ w, D.Z (I.G.Φ b w) = D.Z p₀ := fun w =>
    D.Z_eq_of_comp ((hcompΦ w).trans (hcompΦ 0).symm)
  have hFull : D.Full (I.G.Φ b w₀) := by
    unfold Full; rw [hZ]; exact hfull
  have hLmZ : D.Lm (I.G.Φ b w₀) * D.Z p₀ = 1 := by
    rw [← hZ w₀]; exact D.Lm_mul_Z hFull
  -- the leaf in coordinates (7.3) centered at `p` is the image of `L`
  set Fp : (Fin (I.G.V.dV - 1) → ℝ) → Ew dw × Tq dq := fun w' => D.F (I.G.Φ b w₀, I.G.Φ b w')
    with hFp
  have hFpm : Measurable Fp := D.measurable_F.comp (measurable_const.prodMk (I.G.measurable_Φ b))
  have hθ : D.θc η (I.G.Φ b w₀) = L.map Fp := by
    have hcarL : ∀ᵐ x ∂((D.dis η).2 (b, a)), x ∈ range (I.G.Φ b) := by
      rw [I.G.range_Φ hbc, ae_iff]
      have := measurableEq_index I7
      refine measure_mono_null ?_ (hdis.fiber (b, a) ({(b, a)}ᶜ)
        (measurableSet_singleton _).compl (by simp))
      intro x hx hq
      apply hx
      have hq2 : D.qc x = (b, a) := by simpa using hq
      exact congrArg Prod.fst hq2
    have e : Fp = (fun x => D.F (I.G.Φ b w₀, x)) ∘ I.G.Φ b := rfl
    rw [e, ← Measure.map_map (show Measurable fun x => D.F (I.G.Φ b w₀, x) from
        D.measurable_F.comp measurable_prodMk_left) hΦ.measurable,
      hL, hΦ.map_comap, Measure.restrict_eq_self_of_ae_mem hcarL]
    unfold θc
    rw [hp]
  have hFpeq : ∀ w', Fp w' = convL dw dq (D.Lm (I.G.Φ b w₀) *ᵥ ι (w' - w₀)) := fun w' => by
    have h1 : (I.G.dev (I.G.Φ b w')).1 - (I.G.dev (I.G.Φ b w₀)).1 = ι (w' - w₀) := by
      rw [hdevΦ w', hdevΦ w₀, map_sub, add_sub_add_left_eq_sub]
    show convL dw dq (D.Lm (I.G.Φ b w₀) *ᵥ ((I.G.dev (I.G.Φ b w')).1 -
      (I.G.dev (I.G.Φ b w₀)).1)) = _
    rw [h1]
  -- invariance along `W`
  have hW : ∀ w ∈ Dw dw, (D.θc η (I.G.Φ b w₀)).map (· + (w, 0)) = D.θc η (I.G.Φ b w₀) := by
    intro w hw
    obtain ⟨v, hv, hLv⟩ := hinv w hw
    have hshift : ∀ w', Fp (w' + v) = Fp w' + (w, 0) := fun w' => by
      rw [hFpeq, hFpeq, show w' + v - w₀ = (w' - w₀) + v by abel, map_add, Matrix.mulVec_add,
        map_add, hv, Matrix.mulVec_mulVec, hLmZ, Matrix.one_mulVec, convL_cW]
    rw [hθ, Measure.map_map (measurable_add_const _) hFpm]
    have e : (fun z => z + ((w, 0) : Ew dw × Tq dq)) ∘ Fp = Fp ∘ (· + v) :=
      funext fun w' => (hshift w').symm
    rw [e, ← Measure.map_map hFpm (measurable_add_const _), hLv]
  -- finiteness on balls
  obtain ⟨Kc, hKc⟩ := LinearMap.exists_leftInverse_of_injective (convL dw dq)
    (LinearMap.ker_eq_bot.2 (convL_injective dw dq))
  set T : Ew dw × Tq dq →ₗ[ℝ] (Fin (I.G.V.dV - 1) → ℝ) :=
    I.G.secCoord b ∘ₗ (D.Z p₀).mulVecLin ∘ₗ Kc with hT
  have hTS : ∀ w', (D.qc (I.G.Φ b w')).2 = a → w' = w₀ + T (Fp w') := fun w' hw' => by
    have hMp : D.Mm (I.G.Φ b w') = D.Mm (I.G.Φ b w₀) :=
      D.Mm_eq_of_comp ((hcompΦ w').trans (hcompΦ w₀).symm)
    have hq₀ : (D.qc (I.G.Φ b w₀)).2 = a := by rw [hp]
    have hk : D.Mm (I.G.Φ b w₀) *ᵥ ι (w' - w₀) = 0 := by
      have h1 : D.Mm (I.G.Φ b w₀) *ᵥ (I.G.dev (I.G.Φ b w')).1 =
          D.Mm (I.G.Φ b w₀) *ᵥ (I.G.dev (I.G.Φ b w₀)).1 := by
        have e1 : (D.qc (I.G.Φ b w')).2 = D.Mm (I.G.Φ b w') *ᵥ (I.G.dev (I.G.Φ b w')).1 := rfl
        have e2 : (D.qc (I.G.Φ b w₀)).2 = D.Mm (I.G.Φ b w₀) *ᵥ (I.G.dev (I.G.Φ b w₀)).1 := rfl
        calc _ = (D.qc (I.G.Φ b w')).2 := by rw [e1, hMp]
          _ = (D.qc (I.G.Φ b w₀)).2 := by rw [hw', hq₀]
          _ = _ := e2
      rw [hdevΦ w', hdevΦ w₀] at h1
      rw [map_sub, Matrix.mulVec_sub, sub_eq_zero]
      simpa [Matrix.mulVec_add] using h1
    have hZ' := D.eq_Z_of_Mm hk
    rw [hZ w₀] at hZ'
    have : T (Fp w') = w' - w₀ := by
      simp only [hT, LinearMap.coe_comp, Function.comp_apply, Matrix.mulVecLin_apply]
      rw [hFpeq, ← LinearMap.comp_apply Kc, hKc, LinearMap.id_apply, ← hZ',
        Cover.secCoord_secι I.G hbc]
    rw [this]; abel
  have hfin : ∀ n : ℕ, D.θc η (I.G.Φ b w₀) (Metric.closedBall 0 n) < ∞ := by
    intro n
    set K' := (fun z => w₀ + T z) '' Metric.closedBall (0 : Ew dw × Tq dq) n with hK'
    have hK'c : IsCompact K' := (isCompact_closedBall _ _).image
      (continuous_const.add (LinearMap.continuous_of_finiteDimensional T))
    rw [hθ, Measure.map_apply hFpm Metric.isClosed_closedBall.measurableSet]
    calc L (Fp ⁻¹' Metric.closedBall 0 n)
        ≤ L (K' ∪ {w | (D.qc (I.G.Φ b w)).2 = a}ᶜ) := by
          refine measure_mono fun w' hw' => ?_
          by_cases h : (D.qc (I.G.Φ b w')).2 = a
          · exact Or.inl ⟨Fp w', hw', (hTS w' h).symm⟩
          · exact Or.inr h
      _ ≤ L K' + L {w | (D.qc (I.G.Φ b w)).2 = a}ᶜ := measure_union_le _ _
      _ < ∞ := by rw [hnull, add_zero]; exact hK'c.measure_lt_top
  refine ⟨hFull, hfin, fun w hw => ⟨fun n => ?_, hfin, hW w hw⟩⟩
  rw [hW w hw]
  exact hfin n

/-- **Good centers almost everywhere under the section hypothesis** (tex 2466–2474: "The
hypothesis at this step is flat volume along `W` … Disintegrate over the larger cosets parallel
to `W⁺` … On the larger coset we have the product of volume in `W` and a Radon measure on
`W⁺/W`").  Proof: the chosen larger-coset disintegration coarsened to the components
(`fst_condKernel`) is a component disintegration (7.1); by the section hypothesis `hsec` its
complete leaves have flat volume along `Wf b` in section coordinates; they are Radon
(`ae_isLocallyFiniteMeasure_leaf`); read in section coordinates they are disintegrated by the
chosen larger-coset leaves (`secLeaf_nested`, nested partitions), so almost every larger-coset
leaf is Radon (`ae_isLocallyFiniteMeasure_of_disint`) and invariant under the translations of
`W` (`ae_leaf_translation_invariant`: they preserve the component leaf and the larger cosets);
then every center of such a coset is good (`good_of_leaf`).

Hypotheses: `I7` (G); `η` finite (D: a label); `hsec` (the section hypothesis of the stage,
`SecAt`); `hcompl` (Lemma 7.2 almost surely, `lift_incomplete_null`); `hfr` (D): at almost every
complete center the sum (7.3) is direct (`Full`) and the `W` directions `(y, A)` of the coordinate
data lie in the stage subspace `Wf` read in section coordinates ("`W = span(y, Ê_ℓ, S)` … All these
parallel spaces are fixed on the component, since we include `y`", tex 2466–2472; the coordinates
(7.3) of `W` are those of the stage subspace). -/
theorem ae_good_of_secAt (I7 : Sec7Inputs I.G) [IsFiniteMeasure η]
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (hsec : I.SecAt Wf η)
    (hcompl : I.G.lift η (I.G.comp ⁻¹' I.G.completeCᶜ) = 0)
    (hfr : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → D.Full p ∧
      ∀ w : Ew dw, ∃ v ∈ Wf (I.G.comp p), I.G.secι (I.G.comp p) v = D.Z p *ᵥ cW (dq := dq) w) :
    ∀ᵐ p ∂(I.G.lift η), D.Good η p := by
  have := I7.standardBorel
  have := I7.measurableEq
  have := measurableEq_index I7
  have hdis := D.dis_spec η I7
  set K := (D.dis η).1.condKernel with hK
  set κ₀ : I.G.Cmp → Measure I.G.Mt := fun b => (K b).bind fun a => (D.dis η).2 (b, a) with hκ₀
  have h0 : IsFiberDisintegration (I.G.lift η) I.G.comp (D.dis η).1.fst κ₀ :=
    hdis.fst_condKernel
  have hlcb : ∀ b, Measurable fun a => (D.dis η).2 (b, a) := fun b =>
    hdis.measurable_kappa.comp measurable_prodMk_left
  have hCm := I.G.measurableSet_completeC
  have hN : MeasurableSet {p | ¬ D.Good η p} := (D.measurableSet_Good η).compl
  have hNC : MeasurableSet ({p | ¬ D.Good η p} ∩ I.G.comp ⁻¹' I.G.completeC) :=
    hN.inter (I.G.measurable_comp hCm)
  obtain ⟨Mb, hMsub, hMm, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 hfr)
  have hb0 : ∀ᵐ b ∂(D.dis η).1.fst, κ₀ b Mb = 0 := by
    have h1 := h0.measure_eq Mb hMm
    rw [hM0] at h1
    exact (lintegral_eq_zero_iff (h0.measurable_leaf _ hMm)).1 h1.symm
  have hsecb := hsec _ κ₀ inferInstance h0
  have hlocb := Cover.ae_isLocallyFiniteMeasure_leaf I7 η h0
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) (measure_union_null (s := {p | ¬ D.Good η p} ∩
    I.G.comp ⁻¹' I.G.completeC) ?_ hcompl)
  · by_cases hpc : I.G.comp p ∈ I.G.completeC
    · exact Or.inl ⟨hp, hpc⟩
    · exact Or.inr hpc
  rw [h0.measure_eq _ hNC, lintegral_eq_zero_iff (h0.measurable_leaf _ hNC)]
  filter_upwards [hb0, hsecb, hlocb] with b hbM hbsec hbloc
  show κ₀ b _ = 0
  rw [hκ₀, Measure.bind_apply hNC (hlcb b).aemeasurable,
    lintegral_eq_zero_iff (show Measurable fun a => (D.dis η).2 (b, a)
      ({p | ¬ D.Good η p} ∩ I.G.comp ⁻¹' I.G.completeC) from
        (Measure.measurable_coe hNC).comp (hlcb b))]
  by_cases hbc : b ∈ I.G.completeC
  swap
  · refine ae_of_all _ fun a => measure_mono_null (fun p hp => ?_)
      (hdis.fiber (b, a) (I.G.completeC ×ˢ univ) (hCm.prod MeasurableSet.univ) (by simp [hbc]))
    exact ⟨hp.2, mem_univ _⟩
  by_cases hκ0 : κ₀ b = 0
  · have h1 : ∫⁻ a, (D.dis η).2 (b, a) univ ∂(K b) = 0 := by
      rw [← Measure.bind_apply MeasurableSet.univ (hlcb b).aemeasurable]
      change κ₀ b univ = 0
      rw [hκ0]
      rfl
    filter_upwards [(lintegral_eq_zero_iff (show Measurable fun a => (D.dis η).2 (b, a) univ from
      (Measure.measurable_coe MeasurableSet.univ).comp (hlcb b))).1 h1] with a ha
    exact measure_mono_null (subset_univ _) ha
  -- a center of the component outside the bad set: the frame data at `b`
  have hfib := h0.fiber b {b}ᶜ (measurableSet_singleton b).compl (by simp)
  have hex : ∃ p, I.G.comp p = b ∧ p ∉ Mb := by
    by_contra hcon
    push Not at hcon
    apply hκ0
    have hsub : univ ⊆ Mb ∪ I.G.comp ⁻¹' ({b}ᶜ : Set _) := fun p _ => by
      by_cases hp : I.G.comp p = b
      · exact Or.inl (hcon p hp)
      · exact Or.inr (by simpa using hp)
    exact Measure.measure_univ_eq_zero.1 (measure_mono_null hsub (measure_union_null hbM hfib))
  obtain ⟨p₁, hp₁b, hp₁M⟩ := hex
  have hp₁ : I.G.comp p₁ ∈ I.G.completeC → D.Full p₁ ∧ ∀ w : Ew dw, ∃ v ∈ Wf (I.G.comp p₁),
      I.G.secι (I.G.comp p₁) v = D.Z p₁ *ᵥ cW (dq := dq) w := by
    by_contra h
    exact hp₁M (hMsub h)
  obtain ⟨hF₁, hl₁⟩ := hp₁ (hp₁b ▸ hbc)
  have hcompΦ : ∀ w, I.G.comp (I.G.Φ b w) = b := I.G.comp_Φ b hbc
  have hZ₁ : D.Z p₁ = D.Z (I.G.Φ b 0) := D.Z_eq_of_comp (hp₁b.trans (hcompΦ 0).symm)
  have hZ : ∀ w, D.Z (I.G.Φ b w) = D.Z (I.G.Φ b 0) := fun w =>
    D.Z_eq_of_comp ((hcompΦ w).trans (hcompΦ 0).symm)
  have hfull : D.Full (I.G.Φ b 0) := by unfold Full; rw [← hZ₁]; exact hF₁
  have hfullw : ∀ w, D.Full (I.G.Φ b w) := fun w => by unfold Full; rw [hZ w]; exact hfull
  rw [hp₁b, hZ₁] at hl₁
  choose vf hvfW hvf using hl₁
  -- the nested disintegration of the section leaf over the larger cosets
  have hnest := D.secLeaf_nested η I7 hbc
  have : IsLocallyFiniteMeasure ((((D.dis η).1.condKernel b).bind
      fun a => (D.dis η).2 (b, a)).comap (I.G.Φ b)) :=
    Cover.secLeaf_isLocallyFiniteMeasure (κ' := κ₀) I7 hbc
  have hlocA := ae_isLocallyFiniteMeasure_of_disint hnest
  obtain ⟨-, -, -, hdevΦ⟩ := I.G.sec_spec hbc
  have hτ : ∀ w ∈ Dw dw, ∀ x, (D.qc (I.G.Φ b (x + vf w))).2 = (D.qc (I.G.Φ b x)).2 := by
    intro w _ x
    show D.Mm (I.G.Φ b (x + vf w)) *ᵥ (I.G.dev (I.G.Φ b (x + vf w))).1 =
      D.Mm (I.G.Φ b x) *ᵥ (I.G.dev (I.G.Φ b x)).1
    have hM : D.Mm (I.G.Φ b (x + vf w)) = D.Mm (I.G.Φ b x) :=
      D.Mm_eq_of_comp ((hcompΦ _).trans (hcompΦ x).symm)
    have hk : D.Mm (I.G.Φ b x) *ᵥ I.G.secι b (vf w) = 0 := by
      rw [hvf w, ← hZ x]
      exact D.Mm_Z_mulVec (hfullw x) _
    rw [hM, hdevΦ, hdevΦ, map_add, ← add_assoc, Matrix.mulVec_add, hk, add_zero]
  have hinvA := ae_leaf_translation_invariant hnest hlocA (vf '' Dw dw)
    ((countable_Dw).image vf)
    (by rintro _ ⟨w, hw, rfl⟩ x; exact hτ w hw x)
    (by rintro _ ⟨w, -, rfl⟩; exact (hbsec hbc).map_add_eq (hvfW w))
  filter_upwards [hlocA, hinvA] with a hla hia
  refine measure_mono_null (fun p hp => ?_) (hdis.fiber (b, a) ({(b, a)}ᶜ)
    (measurableSet_singleton _).compl (by simp))
  intro hq
  have hq' : D.qc p = (b, a) := by simpa using hq
  exact hp.1 (D.good_of_leaf η I7 hbc hfull a (D.secLeafC_compl_null η I7 hbc a) hla
    (fun w hw => ⟨vf w, hvf w, hia _ (subset_closure ⟨w, hw, rfl⟩)⟩) hq')

/-- **The larger-coset leaves through almost every center are nonzero** (so the good centers are
not good vacuously): the set of centers whose chosen leaf vanishes is null for the counting
lift, by (7.1) and the fiber property. -/
theorem ae_θc_ne_zero (I7 : Sec7Inputs I.G) [IsFiniteMeasure η] :
    ∀ᵐ p ∂(I.G.lift η), D.θc η p ≠ 0 := by
  have := measurableEq_index I7
  have hdis := D.dis_spec η I7
  have hm : Measurable fun B => (D.dis η).2 B univ := (D.dis η).2.measurable_coe MeasurableSet.univ
  set Z : Set (I.G.Cmp × (Fin I.G.V.dV → ℝ)) := {B | (D.dis η).2 B univ = 0} with hZ
  have hZm : MeasurableSet Z := hm (measurableSet_singleton 0)
  have hN : I.G.lift η (D.qc ⁻¹' Z) = 0 := by
    rw [hdis.measure_eq _ (D.measurable_qc hZm)]
    refine lintegral_eq_zero_iff (hdis.measurable_leaf _ (D.measurable_qc hZm)) |>.2
      (ae_of_all _ fun B => ?_)
    show (D.dis η).2 B (D.qc ⁻¹' Z) = 0
    rw [hdis.leaf_preimage hZm B]
    by_cases hB : B ∈ Z
    · rw [indicator_of_mem hB]; exact hB
    · rw [indicator_of_notMem hB]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with p hp h0
  apply hp
  show (D.dis η).2 (D.qc p) univ = 0
  have h1 : D.θc η p univ = 0 := by rw [h0]; rfl
  rw [θc, Measure.map_apply (show Measurable fun p' => D.F (p, p') from
    D.measurable_F.comp measurable_prodMk_left) MeasurableSet.univ, preimage_univ] at h1
  exact h1

/-! ### Directness of the sum (7.3) -/

/-- **Directness of the sum (7.3) from the frame properties** (tex 2470–2477): if `y ≠ 0` and the
independent columns of `A` (Euclidean orthogonal to `y`) lie in `W ∋ y`, `e ∈ W⁺ \ W`, `W ⊂ W⁺`,
and the frame `ι_Q` meets `W⁺` trivially, then the frame `(y, A, e, ι_Q)` is injective, so the
sum is direct (`Full`). -/
lemma full_of_frame {p : I.G.Mt} (W Wp : Submodule ℝ (Fin I.G.V.dV → ℝ))
    (hy0 : (I.G.dev p).2 ≠ 0) (hyW : (I.G.dev p).2 ∈ W) (hAW : ∀ v, D.A p *ᵥ v ∈ W)
    (hAinj : Function.Injective (D.A p).mulVec)
    (hAy : ∀ v, (I.G.dev p).2 ⬝ᵥ (D.A p *ᵥ v) = 0) (heW : D.e p ∉ W) (hWWp : W ≤ Wp)
    (heWp : D.e p ∈ Wp) (hQ : ∀ q, D.ιQ *ᵥ q ∈ Wp → q = 0) : D.Full p := by
  set y := (I.G.dev p).2 with hy
  have hinj : Function.Injective (D.Z p).mulVec := by
    intro c c' hcc
    rw [← sub_eq_zero]
    set d := c - c' with hd
    have h0 : D.Z p *ᵥ d = 0 := by rw [hd, Matrix.mulVec_sub, hcc, sub_self]
    rw [Z_mulVec] at h0
    set a := d (Sum.inl (Sum.inl ()))
    set v : Fin dw → ℝ := fun k => d (Sum.inl (Sum.inr k))
    set t := d (Sum.inr (Sum.inl ()))
    set q : Fin dq → ℝ := fun k => d (Sum.inr (Sum.inr k))
    have hq : q = 0 := by
      refine hQ q ?_
      have : D.ιQ *ᵥ q = -(a • y + D.A p *ᵥ v + t • D.e p) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
      rw [this]
      exact Wp.neg_mem (Wp.add_mem (Wp.add_mem (hWWp (W.smul_mem _ hyW)) (hWWp (hAW v)))
        (Wp.smul_mem _ heWp))
    rw [hq, Matrix.mulVec_zero, add_zero] at h0
    have ht : t = 0 := by
      by_contra ht
      have : D.e p = -t⁻¹ • (a • y + D.A p *ᵥ v) := by
        have h1 : t • D.e p = -(a • y + D.A p *ᵥ v) := by
          rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
        rw [neg_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ ht, one_smul]
      exact heW (this ▸ W.smul_mem _ (W.add_mem (W.smul_mem _ hyW) (hAW v)))
    rw [ht, zero_smul, add_zero] at h0
    have ha : a = 0 := by
      have h1 := congrArg (y ⬝ᵥ ·) h0
      simp only [dotProduct_add, dotProduct_smul, hAy v, add_zero, dotProduct_zero,
        smul_eq_mul] at h1
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact h2
      · exact absurd (dotProduct_self_eq_zero.1 h2) hy0
    rw [ha, zero_smul, zero_add] at h0
    have hv : v = 0 := hAinj (by rw [h0, Matrix.mulVec_zero])
    funext i
    rcases i with (u | k) | (u | k)
    · exact ha
    · exact congrFun hv k
    · exact ht
    · exact congrFun hq k
  have hu : IsUnit ((D.Z p).transpose * D.Z p).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro v w hvw
    apply hinj
    have h0 : ((D.Z p).transpose * D.Z p).mulVec (v - w) = 0 := by
      rw [Matrix.mulVec_sub, hvw, sub_self]
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_mul_self_mulVec_eq_zero, Matrix.mulVec_sub] at h0
    exact sub_eq_zero.1 h0
  exact hu.ne_zero

/-! ### The multiplier of the larger-coset leaves at good centers -/

/-- **The centered multiplier per unit of the scalar coordinate** (tex 2636: "the absolute
logarithmic multiplier per unit of … quotient length"): `Lexp` of the larger-coset leaf `θc p`
along the scalar direction `(0, (1, 0))` of (7.3).  Constructed; it equals `|λ|` whenever the
leaf has the multiplier `e^{λt}` along that direction (`Lexp_eq`). -/
noncomputable def Λc (p : I.G.Mt) : ℝ :=
  Lexp (D.θc η) (fun _ => ((0 : Ew dw), ((1 : ℝ), (0 : Fin dq → ℝ)))) p

/-- **The scalar coordinate (7.3) of the stage direction `e_b`** read at the center `p`
(the unit of `e_b` in the units of the coordinate data). -/
noncomputable def csc (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (p : I.G.Mt) : ℝ :=
  (D.Lm p *ᵥ I.G.secι (I.G.comp p) (e (I.G.comp p))) (Sum.inr (Sum.inl ()))

/-- the larger-coset leaf in the coordinates (7.3) centered at `Φ_b w₀` is the image of the
chosen leaf read in section coordinates (`(7.3)`: coordinates of the displacement) -/
lemma θc_eq_map (I7 : Sec7Inputs I.G) [IsFiniteMeasure η] {b : I.G.Cmp}
    (hbc : b ∈ I.G.completeC) (w₀ : Fin (I.G.V.dV - 1) → ℝ) :
    D.θc η (I.G.Φ b w₀) = (((D.dis η).2 (D.qc (I.G.Φ b w₀))).comap (I.G.Φ b)).map
      (fun w' => D.F (I.G.Φ b w₀, I.G.Φ b w')) := by
  have hΦ := Cover.measurableEmbedding_Φ I7 hbc
  have hdis := D.dis_spec η I7
  have := measurableEq_index I7
  set B := D.qc (I.G.Φ b w₀) with hB
  have hBb : B.1 = b := I.G.comp_Φ b hbc w₀
  have hcarL : ∀ᵐ x ∂((D.dis η).2 B), x ∈ range (I.G.Φ b) := by
    rw [I.G.range_Φ hbc, ae_iff]
    refine measure_mono_null ?_ (hdis.fiber B ({B}ᶜ) (measurableSet_singleton _).compl (by simp))
    intro x hx hq
    apply hx
    have hq2 : D.qc x = B := by simpa using hq
    show I.G.comp x = b
    rw [← hBb, ← hq2]
    rfl
  have e : (fun w' => D.F (I.G.Φ b w₀, I.G.Φ b w')) = (fun x => D.F (I.G.Φ b w₀, x)) ∘ I.G.Φ b :=
    rfl
  rw [e, ← Measure.map_map (show Measurable fun x => D.F (I.G.Φ b w₀, x) from
      D.measurable_F.comp measurable_prodMk_left) hΦ.measurable,
    hΦ.map_comap, Measure.restrict_eq_self_of_ae_mem hcarL]
  rfl

lemma F_Φ {b : I.G.Cmp} (hbc : b ∈ I.G.completeC) (w₀ w' : Fin (I.G.V.dV - 1) → ℝ) :
    D.F (I.G.Φ b w₀, I.G.Φ b w') =
      convL dw dq (D.Lm (I.G.Φ b w₀) *ᵥ I.G.secι b (w' - w₀)) := by
  obtain ⟨-, -, -, hdevΦ⟩ := I.G.sec_spec hbc
  have h1 : (I.G.dev (I.G.Φ b w')).1 - (I.G.dev (I.G.Φ b w₀)).1 = I.G.secι b (w' - w₀) := by
    rw [hdevΦ w', hdevΦ w₀, map_sub, add_sub_add_left_eq_sub]
  show convL dw dq (D.Lm (I.G.Φ b w₀) *ᵥ ((I.G.dev (I.G.Φ b w')).1 -
    (I.G.dev (I.G.Φ b w₀)).1)) = _
  rw [h1]

/-- a measure finite on the closed balls about `0` is locally finite -/
lemma isLocallyFiniteMeasure_of_balls {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    {θ : Measure V} (h : ∀ n : ℕ, θ (Metric.closedBall 0 n) < ∞) : IsLocallyFiniteMeasure θ := by
  refine ⟨fun z => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
  exact ⟨Metric.closedBall 0 n, Filter.mem_of_superset
    (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hn)) Metric.ball_subset_closedBall, h n⟩

/-- **The multiplier of a section-coordinate larger-coset leaf along `e_b` is the centered
multiplier in the units of the coordinate data** (identification of the leaves of the two
nested disintegrations, tex 2407–2413, read in the coordinates (7.3), tex 2470–2477): at a good
center `p = Φ_b w₀` of the larger coset `B`, if the chosen leaf of `B` read in section
coordinates has the multiplier `e^{λt}` along `e_b`, and `e_b` has coordinates `ce` with zero
`Q` coordinate ("the positive lift has zero `Q` coordinate", tex 2477), then
`|λ| = |csc p| · Λc p`.  The `W` part of `ce` does not affect the multiplier (flat volume along
`W` at the good center: "The free directions do not affect the multiplier", tex 2648). -/
theorem abs_lam_eq (I7 : Sec7Inputs I.G) [IsFiniteMeasure η] {b : I.G.Cmp}
    (hbc : b ∈ I.G.completeC) (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) (ce : IZ dw dq → ℝ)
    (hce0 : ∀ k, ce (Sum.inr (Sum.inr k)) = 0)
    (hce : I.G.secι b (e b) = D.Z (I.G.Φ b 0) *ᵥ ce) {w₀ : Fin (I.G.V.dV - 1) → ℝ}
    (hG : D.Good η (I.G.Φ b w₀))
    (hL0 : ((D.dis η).2 (D.qc (I.G.Φ b w₀))).comap (I.G.Φ b) ≠ 0) (lam : ℝ)
    (hlam : ∀ t : ℝ, (((D.dis η).2 (D.qc (I.G.Φ b w₀))).comap (I.G.Φ b)).map (· + t • e b) =
      ENNReal.ofReal (Real.exp (lam * t)) • ((D.dis η).2 (D.qc (I.G.Φ b w₀))).comap (I.G.Φ b)) :
    |lam| = |D.csc e (I.G.Φ b w₀)| * D.Λc η (I.G.Φ b w₀) := by
  set p := I.G.Φ b w₀ with hp
  set L := ((D.dis η).2 (D.qc p)).comap (I.G.Φ b) with hL
  set Fp : (Fin (I.G.V.dV - 1) → ℝ) → Ew dw × Tq dq := fun w' => D.F (p, I.G.Φ b w') with hFp
  have hFpm : Measurable Fp := D.measurable_F.comp (measurable_const.prodMk (I.G.measurable_Φ b))
  have hθ : D.θc η p = L.map Fp := D.θc_eq_map η I7 hbc w₀
  have hcompΦ : ∀ w, I.G.comp (I.G.Φ b w) = b := I.G.comp_Φ b hbc
  have hZ : D.Z p = D.Z (I.G.Φ b 0) := D.Z_eq_of_comp ((hcompΦ w₀).trans (hcompΦ 0).symm)
  have hLce : D.Lm p *ᵥ I.G.secι b (e b) = ce := by
    rw [hce, ← hZ, D.Lm_Z_mulVec hG.1]
  have hcsc : D.csc e p = ce (Sum.inr (Sum.inl ())) := by
    unfold csc
    rw [hcompΦ w₀, hLce]
  set cs := ce (Sum.inr (Sum.inl ())) with hcs
  set ceW : Ew dw := fun i => ce (Sum.inl i) with hceW
  have hconv : convL dw dq ce = (ceW, 0) + ((0 : Ew dw), ((cs : ℝ), (0 : Fin dq → ℝ))) := by
    rw [convL_apply]
    ext i
    · simp [hceW]
    · simp [hcs]
    · simp [hce0]
  -- the multiplier along `convL ce` on the centered leaf
  have hshift : ∀ (t : ℝ) w', Fp (w' + t • e b) = Fp w' + t • convL dw dq ce := fun t w' => by
    simp only [hFp]
    rw [D.F_Φ hbc, D.F_Φ hbc, show w' + t • e b - w₀ = (w' - w₀) + t • e b by abel, map_add,
      Matrix.mulVec_add, map_add, map_smul, Matrix.mulVec_smul, hLce, map_smul]
  have hθmult : ∀ t : ℝ, (D.θc η p).map (· + t • ((0 : Ew dw), ((cs : ℝ), (0 : Fin dq → ℝ)))) =
      ENNReal.ofReal (Real.exp (lam * t)) • D.θc η p := by
    intro t
    have h1 : (D.θc η p).map (· + t • convL dw dq ce) =
        ENNReal.ofReal (Real.exp (lam * t)) • D.θc η p := by
      rw [hθ, Measure.map_map (measurable_add_const _) hFpm]
      have e : (fun z => z + t • convL dw dq ce) ∘ Fp = Fp ∘ (· + t • e b) :=
        funext fun w' => (hshift t w').symm
      rw [e, ← Measure.map_map hFpm (measurable_add_const _), hlam t,
        Measure.map_smul _ hFpm.aemeasurable]
    have h2 : (D.θc η p).map (· + (t • ceW, (0 : Tq dq))) = D.θc η p := D.flat_all η hG _
    rw [← h1, hconv, smul_add]
    conv_lhs => rw [← h2]
    rw [Measure.map_map (measurable_add_const _) (measurable_add_const _)]
    congr 1
    funext z
    simp only [Function.comp_apply, Prod.smul_mk, smul_zero]
    abel
  -- local finiteness and nontriviality of the centered leaf
  have hloc : IsLocallyFiniteMeasure (D.θc η p) := isLocallyFiniteMeasure_of_balls hG.2.1
  have hne : D.θc η p ≠ 0 := by
    intro h0
    apply hL0
    have h1 : (L.map Fp) univ = 0 := by rw [← hθ, h0]; rfl
    rw [Measure.map_apply hFpm MeasurableSet.univ, preimage_univ] at h1
    exact Measure.measure_univ_eq_zero.1 h1
  by_cases hcs0 : cs = 0
  · -- the scalar coordinate vanishes: the multiplier is trivial
    have h1 := hθmult 1
    rw [hcs0] at h1
    simp only [Prod.mk_zero_zero, smul_zero, add_zero, Measure.map_id'] at h1
    obtain ⟨n, hn⟩ : ∃ n : ℕ, D.θc η p (Metric.closedBall 0 n) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hne
      refine Measure.measure_univ_eq_zero.1 (measure_mono_null (fun z _ => ?_)
        (measure_iUnion_null hcon))
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      exact mem_iUnion.2 ⟨n, by simpa using hn⟩
    have h2 := congrArg (fun ρ : Measure (Ew dw × Tq dq) => ρ (Metric.closedBall 0 n)) h1
    simp only [_root_.smul_apply, smul_eq_mul] at h2
    have h3 : ENNReal.ofReal (Real.exp (lam * 1)) = 1 := by
      have := (ENNReal.mul_eq_right hn (hG.2.1 n).ne).1 h2.symm
      exact this
    have h4 : Real.exp lam = 1 := by
      have := (ENNReal.ofReal_eq_one).1 h3
      rwa [mul_one] at this
    have hl : lam = 0 := by
      have := Real.exp_eq_one_iff lam |>.1 h4
      exact this
    rw [hl, abs_zero, hcsc, hcs0, abs_zero, zero_mul]
  · -- rescale to the unit scalar direction
    have hmult : ∀ t' : ℝ, (D.θc η p).map (· + t' • ((0 : Ew dw), ((1 : ℝ), (0 : Fin dq → ℝ)))) =
        ENNReal.ofReal (Real.exp ((lam / cs) * t')) • D.θc η p := by
      intro t'
      have h := hθmult (t' / cs)
      have e1 : (t' / cs) • ((0 : Ew dw), ((cs : ℝ), (0 : Fin dq → ℝ))) =
          t' • ((0 : Ew dw), ((1 : ℝ), (0 : Fin dq → ℝ))) := by
        ext i
        · simp
        · simp only [Prod.smul_mk, smul_zero, smul_eq_mul]; field_simp
        · simp
      rw [e1, show lam * (t' / cs) = lam / cs * t' by ring] at h
      exact h
    have hlx := Lexp_eq (θ := D.θc η) (u := fun _ => ((0 : Ew dw), ((1 : ℝ), (0 : Fin dq → ℝ))))
      (b := p) hloc hne hmult
    have : |lam| = |cs| * |lam / cs| := by
      rw [abs_div, mul_div_cancel₀ _ (abs_ne_zero.2 hcs0)]
    rw [this, hlx, hcsc]
    rfl

/-- a nonzero locally finite measure on a normed space charges some closed ball about `0` with
finite positive mass -/
lemma exists_ball_pos_fin {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    [ProperSpace V] [OpensMeasurableSpace V] {θ : Measure V} [IsLocallyFiniteMeasure θ]
    (h0 : θ ≠ 0) : ∃ n : ℕ, θ (Metric.closedBall 0 n) ≠ 0 ∧ θ (Metric.closedBall 0 n) ≠ ∞ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, θ (Metric.closedBall 0 n) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply h0
    refine Measure.measure_univ_eq_zero.1 (measure_mono_null (fun z _ => ?_)
      (measure_iUnion_null hcon))
    obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
    exact mem_iUnion.2 ⟨n, by simpa using hn⟩
  exact ⟨n, hn, (isCompact_closedBall _ _).measure_lt_top.ne⟩

lemma Z_cW (p : I.G.Mt) (w : Ew dw) :
    D.Z p *ᵥ cW (dq := dq) w = w (Sum.inl ()) • (I.G.dev p).2 +
      D.A p *ᵥ (fun k => w (Sum.inr k)) := by
  rw [Z_mulVec]
  have h0 : (fun k => (cW (dq := dq) w : IZ dw dq → ℝ) (Sum.inr (Sum.inr k))) = 0 :=
    funext fun _ => rfl
  rw [h0, Matrix.mulVec_zero, add_zero]
  simp [cW]

end CoordData

open CD2 in
/-- **(7.3) is direct at almost every center for the paper's positive data** (`PosData`): the frame
properties of `CoordProps`, `y ∈ W`, the nesting `W_ℓ ⊂ W_{ℓ+1}` at nested base points
(`range_relPl_le`), and `Q ∩ W_{ℓ+1} = 0` (`Q = K ⊖ S`, and `K ∩ (S + ℝy + Ê_{ℓ+1}) = S` since the
absolute part of `ℝy + Ê_{ℓ+1}` has full rank, `relPl_absP_injective`).  Hypotheses: `hs`, `hℓ` (D:
the stage); `hD` (D: the paper's data); `hbase` (good nested base points, from `ae_baseGood` read
on the label). -/
theorem ae_full_pos (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) {s ℓ : ℕ}
    (hℓ : ℓ < (I.G.V.N - 2) / 2) {η : Measure (unitAreaLocus A)}
    (hs : Module.finrank ℝ (I.relStab η) = s) {D : I.CoordData (s + ℓ) (I.G.V.r - s)}
    (hD : I.PosData FI Kc Γm Γp Fl s ℓ η D)
    (hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p)) :
    ∀ᵐ p ∂(I.G.lift η), D.Full p := by
  obtain ⟨hDQ, hprops⟩ := hD
  obtain ⟨hinj, hK, hS⟩ := I.ιQr_spec η hs
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  filter_upwards [hprops, hbase] with p hp hpb
  obtain ⟨⟨hA1, hA2, hA3, he1, he2⟩, -⟩ := hp
  refine D.full_of_frame (LinearMap.range (I.WposF FI Fl η s ℓ p).mulVecLin)
    (LinearMap.range (I.WposF FI Fl η s (ℓ + 1) p).mulVecLin) (I.dev_snd_ne_zero p) ?_ hA1 hA2
    hA3 he2 ?_ he1 ?_
  · rw [I.range_WposF FI Fl hs, relPl, range_snocCol]
    exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · rw [I.range_WposF FI Fl hs, I.range_WposF FI Fl hs]
    exact sup_le_sup_left (I.range_relPl_le FI Fl hpb.2.1 hℓ) _
  · intro q hq
    rw [hDQ, I.range_WposF FI Fl hs] at hq
    obtain ⟨u, hu, v, ⟨c, rfl⟩, huv⟩ := Submodule.mem_sup.1 hq
    have hvK : I.relPl FI Fl (ℓ + 1) p *ᵥ c ∈ I.G.V.K := by
      have e : I.relPl FI Fl (ℓ + 1) p *ᵥ c = I.ιQr η s *ᵥ q - u := by
        rw [← huv]; simp
      rw [e]
      exact I.G.V.K.sub_mem (hK q) (I.relStab_le_K η hu)
    have hc := I.relPl_absP_injective FI Fl (ℓ + 1) (by omega) hpb.1 c hvK
    have hqu : I.ιQr η s *ᵥ q = u := by
      rw [← huv]
      change u + I.relPl FI Fl (ℓ + 1) p *ᵥ c = u
      rw [hc, Matrix.mulVec_zero, add_zero]
    have h1 : I.ιQr η s *ᵥ q ∈ LinearMap.range (I.ιQr η s).mulVecLin ⊓ I.relStab η :=
      ⟨⟨q, rfl⟩, hqu ▸ hu⟩
    rw [hS] at h1
    exact hinj (by
      change I.ιQr η s *ᵥ q = I.ιQr η s *ᵥ 0
      rw [Matrix.mulVec_zero]
      exact h1)

/-- `k + 2 ≤ dim V` for a negative stage `k ≤ n` -/
lemma le_dV_of_neg {k : ℕ} (hk : k ≤ (I.G.V.N - 2) / 2) (p : I.G.Mt) : k + 2 ≤ I.G.V.dV := by
  have h1 := I.two_le_N p
  have h2 := I.dV_eq
  have h3 : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  omega

open CD2 in
/-- **(7.3) is direct at almost every center for the paper's negative data** (`NegData`; `Q = 0`):
`y ∈ (ℝy + Ê_k)^{⊥_Ω}` (`dev_snd_mem_omegaPerp`), the nesting
`(ℝy + Ê_k)^{⊥_Ω} ⊂ (ℝy + Ê_{k-1})^{⊥_Ω}` at nested base points, and the frame properties of
`CoordProps`. -/
theorem ae_full_neg (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ (I.G.V.N - 2) / 2) {η : Measure (unitAreaLocus A)}
    {D : I.CoordData (I.dwn k) 0} (hD : I.NegData FI Kc Γm Γp Fl k η D)
    (hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p)) :
    ∀ᵐ p ∂(I.G.lift η), D.Full p := by
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  filter_upwards [hD, hbase] with p hp hpb
  obtain ⟨⟨hA1, hA2, hA3, he1, he2⟩, -⟩ := hp
  have hd := I.le_dV_of_neg hkn p
  have hW1 : LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k p).mulVecLin =
      I.omegaPerp (LinearMap.range (I.relPl FI Fl k p).mulVecLin) ∧
      0 < gramDet (I.WnegF FI Fl (I.dwn k + 1) k p) :=
    I.WnegF_spec FI Fl (by omega) (by unfold dwn; omega) hpb.1
  have hW2 : LinearMap.range (I.WnegF FI Fl (I.dwn k + 2) (k - 1) p).mulVecLin =
      I.omegaPerp (LinearMap.range (I.relPl FI Fl (k - 1) p).mulVecLin) ∧
      0 < gramDet (I.WnegF FI Fl (I.dwn k + 2) (k - 1) p) :=
    I.WnegF_spec FI Fl (by omega) (by unfold dwn; omega) hpb.1
  refine D.full_of_frame _ _ (I.dev_snd_ne_zero p) ?_ hA1 hA2 hA3 he2 ?_ he1
    (fun q _ => Subsingleton.elim q 0)
  · rw [hW1.1]
    exact I.dev_snd_mem_omegaPerp FI Fl k hpb.1
  · rw [hW1.1, hW2.1]
    refine I.omegaPerp_anti ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simpa using I.range_relPl_le FI Fl hpb.2.1 (j := j) (by omega)

open CD2 in
/-- **The `W` directions of the positive data lie in the stage subspace** (the hypothesis `hfr` of
`ae_good_of_secAt`, second half): `W_ℓ = span(y, S(η), Ê_ℓ)` at almost every center equals the
stage subspace `ι_b(W_ℓ)` read at the reading center (`map_gWpos_eq`), by Lemma 5.7 on the
components (`ae_of_reading_rdC`).  Hypotheses as in `posData_exists`: `I7` (G), `hR` (G: return
charts of Lemma 5.7), `hgap` (Theorem 3.1), `hRd` (reading predicate a.s.), `hs`, `hℓ` (D), `hD`
(D: the paper's data). -/
theorem ae_linkW_pos (I7 : Sec7Inputs I.G) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) {s ℓ : ℕ}
    (hs : Module.finrank ℝ (I.relStab η) = s) (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {D : I.CoordData (s + ℓ) (I.G.V.r - s)} (hD : I.PosData FI Kc Γm Γp Fl s ℓ η D) :
    ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → ∀ w : Ew (s + ℓ),
      ∃ v ∈ I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η (I.G.comp p),
        I.G.secι (I.G.comp p) v = D.Z p *ᵥ CoordData.cW (dq := I.G.V.r - s) w := by
  have := I7.standardBorel
  have := I7.measurableEq
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨β, κ', -, -, hκ'⟩ :=
    Centered.exists_kernel_disintegration (I.G.lift η) I.G.measurable_comp
  filter_upwards [I.ae_of_reading_rdC I7 Fl η hκ' hR hgap hRd (i := ℓ) (by omega)
      (fun b U => ∀ u ∈ I.relStab η ⊔ U, ∃ v ∈ I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η b,
        I.G.secι b v = u)
      (fun b hb hg u hu => by
        rw [← I.map_gWpos_eq FI Fl _ hb hg.1 η (j := ℓ) (by omega)] at hu
        obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hu
        exact ⟨v, hv, rfl⟩), hD.2] with p hp hpD hc w
  obtain ⟨⟨hA1, -, -, -, -⟩, -⟩ := hpD
  refine hp hc _ ?_
  rw [← I.range_WposF FI Fl hs, D.Z_cW]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (hA1 _)
  rw [I.range_WposF FI Fl hs, relPl, range_snocCol]
  exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))

open CD2 in
/-- **The `W` directions of the negative data lie in the stage subspace**: `π⁻¹F_k^⊥ ∩ y^⊥ =
(ℝy + Ê_k)^{⊥_Ω}` at almost every center is contained in the stage subspace read at the reading
center (`gStages_eq_spans`: `ι_b⁻¹` of the `Ω`-orthogonal of the absolute plane, which differs
from the lifted plane by `K`, the radical of `Ω`), by Lemma 5.7 on the components. -/
theorem ae_linkW_neg (I7 : Sec7Inputs I.G) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) {k : ℕ}
    (hkn : k ≤ (I.G.V.N - 2) / 2)
    {D : I.CoordData (I.dwn k) 0} (hD : I.NegData FI Kc Γm Γp Fl k η D) :
    ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → ∀ w : Ew (I.dwn k),
      ∃ v ∈ I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η (I.G.comp p),
        I.G.secι (I.G.comp p) v = D.Z p *ᵥ CoordData.cW (dq := 0) w := by
  have := I7.standardBorel
  have := I7.measurableEq
  have := I.isLocallyFiniteMeasure_lift I7 η
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  obtain ⟨β, κ', -, -, hκ'⟩ :=
    Centered.exists_kernel_disintegration (I.G.lift η) I.G.measurable_comp
  set R := I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) with hRdef
  have hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p) :=
    I.ae_lift_of_ae η (hRd.mono fun x hx p hp => hp ▸ hx.1)
  have hread : ∀ b ∈ I.G.completeC, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl)
      ((I.genI (I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl))).basePt b) →
      ∀ u ∈ I.omegaPerp (LinearMap.range (I.relPl FI Fl k (I.rdC R b)).mulVecLin),
        ∃ v ∈ I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η b, I.G.secι b v = u := by
    intro b hb hg u hu
    set q := I.rdC R b with hq
    obtain ⟨hιinj, hxy, hιy, hdevΦ⟩ := I.G.sec_spec hb
    have hyq : I.G.secY b = (I.G.dev q).2 := by
      show _ = (I.G.dev (I.G.Φ b (I.G.rdPt R b))).2
      rw [hdevΦ]
    have huy : I.G.V.Ωf u (I.G.secY b) = 0 := by
      rw [hyq]
      refine hu _ ⟨Fin.snoc 0 1, ?_⟩
      change I.relPl FI Fl k q *ᵥ Fin.snoc 0 1 = _
      rw [relPl, snocCol_mulVec]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, one_smul, add_eq_right]
      exact Matrix.mulVec_zero _
    have hur : u ∈ LinearMap.range (I.G.secι b) := by
      rw [I.G.range_ι_eq hιinj hxy hιy]
      exact huy
    obtain ⟨v, rfl⟩ := hur
    refine ⟨v, ?_, rfl⟩
    rw [(I.gStages_eq_spans FI Fl _ hb hg.1 η).2 k hkn]
    show ∀ f ∈ LinearMap.range ((I.genI R).absMap (I.canonFrames FI Fl) k b),
      I.G.V.Ωf (I.G.secι b v) f = 0
    rintro _ ⟨u', rfl⟩
    have hdiff : I.ptLift FI Fl k q *ᵥ u' - (I.genI R).absMap (I.canonFrames FI Fl) k b u' ∈
        I.G.V.K := by
      show I.G.V.absP _ = 0
      rw [map_sub, ← I.genI_liftMap_eq FI Fl R hg.1.1]
      simp only [liftMap, absMap, harmLin, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
        Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply]
      rw [I.G.absP_ρ, I.G.absP_ρ, harmVec, VModel.absP_vec, VModel.absP_incl, sub_self]
    have hK : I.G.V.Ωf (I.G.secι b v) (I.ptLift FI Fl k q *ᵥ u' -
        (I.genI R).absMap (I.canonFrames FI Fl) k b u') = 0 := by
      rw [Ωf_anti, (I.G.V.mem_K_iff _).1 hdiff, neg_zero]
    have hP : I.G.V.Ωf (I.G.secι b v) (I.ptLift FI Fl k q *ᵥ u') = 0 := by
      refine hu _ ⟨Fin.snoc u' 0, ?_⟩
      change I.relPl FI Fl k q *ᵥ Fin.snoc u' 0 = _
      rw [relPl, snocCol_mulVec]
      simp
    rw [map_sub, hP, zero_sub, neg_eq_zero] at hK
    exact hK
  filter_upwards [I.ae_of_reading_rdC I7 Fl η hκ' hR hgap hRd (i := k) hkn
      (fun b U => ∀ u ∈ I.omegaPerp U, ∃ v ∈ I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η b,
        I.G.secι b v = u) hread, hD, hbase] with p hp hpD hpb hc w
  obtain ⟨⟨hA1, -, -, -, -⟩, -⟩ := hpD
  have hW1 : LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k p).mulVecLin =
      I.omegaPerp (LinearMap.range (I.relPl FI Fl k p).mulVecLin) ∧
      0 < gramDet (I.WnegF FI Fl (I.dwn k + 1) k p) := by
    have hd := I.le_dV_of_neg hkn p
    exact I.WnegF_spec FI Fl (by omega) (by unfold dwn; omega) hpb.1
  refine hp hc _ ?_
  rw [D.Z_cW]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _
    (I.dev_snd_mem_omegaPerp FI Fl k hpb.1)) ?_
  rw [← hW1.1]
  exact hA1 _

/-! ### Good centers almost everywhere for the paper's data (Part 1) -/

/-- **Good centers a.e. at a positive stage** (the hypothesis `hgood` of `ae_mem_GsetU` for the
paper's data under the section hypothesis): directness (`ae_full_pos`), the `W` directions in the
stage subspace (`ae_linkW_pos`, Lemma 5.7), then `ae_good_of_secAt`.  Hypotheses: `I7, hR` (G);
`hgap` (Theorem 3.1); `η` finite (D); `hRd` (reading predicate a.s.); `hcompl` (Lemma 7.2 a.s.);
`hs, hℓ` (D: the stage); `hD` (D: the paper's data); `hsec` (the section hypothesis of the stage).
-/
theorem ae_good_pos (I7 : Sec7Inputs I.G) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) {s ℓ : ℕ}
    (hs : Module.finrank ℝ (I.relStab η) = s) (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {D : I.CoordData (s + ℓ) (I.G.V.r - s)} (hD : I.PosData FI Kc Γm Γp Fl s ℓ η D)
    (hsec : I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η) :
    ∀ᵐ p ∂(I.G.lift η), D.Good η p := by
  have hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p) :=
    I.ae_lift_of_ae η (hRd.mono fun x hx p hp => hp ▸ hx.1)
  refine D.ae_good_of_secAt η I7 _ hsec (lift_incomplete_null (I := I) η hcompl) ?_
  filter_upwards [I.ae_full_pos FI Fl Kc Γm Γp hℓ hs hD hbase,
    I.ae_linkW_pos I7 FI Fl Kc Γm Γp hR hgap η hRd hs hℓ hD] with p h1 h2 hc
  exact ⟨h1, h2 hc⟩

/-- **Good centers a.e. at a negative stage** (as `ae_good_pos`, with `ae_full_neg`,
`ae_linkW_neg`). -/
theorem ae_good_neg (I7 : Sec7Inputs I.G) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2)
    {D : I.CoordData (I.dwn k) 0} (hD : I.NegData FI Kc Γm Γp Fl k η D)
    (hsec : I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η) :
    ∀ᵐ p ∂(I.G.lift η), D.Good η p := by
  have hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p) :=
    I.ae_lift_of_ae η (hRd.mono fun x hx p hp => hp ▸ hx.1)
  refine D.ae_good_of_secAt η I7 _ hsec (lift_incomplete_null (I := I) η hcompl) ?_
  filter_upwards [I.ae_full_neg FI Fl Kc Γm Γp hk1 hkn hD hbase,
    I.ae_linkW_neg I7 FI Fl Kc Γm Γp hR hgap η hRd hkn hD] with p h1 h2 hc
  exact ⟨h1, h2 hc⟩

end StratumInputs

variable [hS : IsAbelianStratum g κ A]

end Thm18
end RationalBilliards
