/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.ViolationSeries
import RationalBilliards.Sec07_Leaves.CompletenessOfLabels

/-!
# The enlarged conditional measures of (7.7)

Section 7.4 ("A conditional measure including diagonal time", tex 2665–2706): the leaf measure at a
centre `p` is read in the coordinates `(h, t, z, u)` of tex 2681–2683, and the free coordinate `u`
is split off by a bump of unit integral (`Meas77.extract`, `Meas77.eq_prod_of_invariant`). The
measures `Θ_p` obtained are nonzero almost everywhere (`StratumInputs.ae_theta77_ne_zero`), and the
set of centres with a given local symmetry is measurable (`Meas77.measurableSet_locSym`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

namespace RationalBilliards

namespace Meas77

section Abstract

variable {E : Type*} [MeasurableSpace E] {w : ℕ}

/-- **Extraction by a bump of unit integral in the free coordinate** (tex 2690: "Extract `Θ` by a
bump function of unit integral in `u`"): `Θ(S) = ∫_{S × ℝ^w} φ(u) d lam`. -/
noncomputable def extract (φ : (Fin w → ℝ) → ℝ≥0∞) (lam : Measure (E × (Fin w → ℝ))) :
    Measure E :=
  (lam.withDensity fun z => φ z.2).map Prod.fst

/-- the slab measure `B ↦ lam (s ×ˢ B)` -/
noncomputable def slab (lam : Measure (E × (Fin w → ℝ))) (s : Set E) :
    Measure (Fin w → ℝ) :=
  (lam.restrict (s ×ˢ univ)).map Prod.snd

lemma slab_apply (lam : Measure (E × (Fin w → ℝ))) (s : Set E) {t : Set (Fin w → ℝ)}
    (ht : MeasurableSet t) : slab lam s t = lam (s ×ˢ t) := by
  rw [slab, Measure.map_apply measurable_snd ht, Measure.restrict_apply (measurable_snd ht)]
  congr 1
  ext z; simp [and_comm]

lemma extract_apply (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ)
    (lam : Measure (E × (Fin w → ℝ))) {s : Set E} (hs : MeasurableSet s) :
    extract φ lam s = ∫⁻ u, φ u ∂(slab lam s) := by
  rw [extract, Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    slab, lintegral_map hφ measurable_snd]
  congr 2
  ext z; simp

/-- the slabs of a measure invariant under the translations of `u` are invariant -/
lemma slab_invariant (lam : Measure (E × (Fin w → ℝ)))
    (hinv : ∀ v : Fin w → ℝ, lam.map (fun z => (z.1, z.2 + v)) = lam) {s : Set E}
    (hs : MeasurableSet s) : (slab lam s).IsAddLeftInvariant := by
  refine ⟨fun v => ?_⟩
  ext t ht
  have hm : Measurable fun u : Fin w → ℝ => v + u := measurable_const_add v
  rw [Measure.map_apply hm ht, slab_apply lam s (hm ht), slab_apply lam s ht]
  have hτ : Measurable fun z : E × (Fin w → ℝ) => (z.1, z.2 + v) :=
    measurable_fst.prodMk (measurable_snd.add_const v)
  conv_rhs => rw [← hinv v]
  rw [Measure.map_apply hτ (hs.prod ht)]
  congr 1
  ext z; simp [add_comm]

/-- a translation-invariant slab of a set inside a box-finite region is a finite multiple of
Lebesgue measure (uniqueness of Haar measure) -/
lemma slab_eq_smul (lam : Measure (E × (Fin w → ℝ)))
    (hinv : ∀ v : Fin w → ℝ, lam.map (fun z => (z.1, z.2 + v)) = lam) {s C : Set E}
    (hs : MeasurableSet s) (hsC : s ⊆ C)
    (hfin : ∀ K : Set (Fin w → ℝ), IsCompact K → lam (C ×ˢ K) ≠ ∞) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ slab lam s = c • (volume : Measure (Fin w → ℝ)) := by
  have := slab_invariant lam hinv hs
  have : IsFiniteMeasureOnCompacts (slab lam s) := by
    refine ⟨fun K hK => ?_⟩
    rw [slab_apply lam s hK.measurableSet]
    exact lt_of_le_of_lt (measure_mono (prod_mono hsC le_rfl)) (lt_top_iff_ne_top.2 (hfin K hK))
  have h1 := Measure.isAddLeftInvariant_eq_smul (slab lam s) volume
  refine ⟨(Measure.addHaarScalarFactor (slab lam s) volume : ℝ≥0∞), ENNReal.coe_ne_top, ?_⟩
  conv_lhs => rw [h1]
  ext t ht
  simp

/-- the multiplier of the slab of a set inside a box-finite region is its bump extraction -/
lemma slab_eq_extract_smul (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ)
    (hφ1 : ∫⁻ u, φ u = 1) (lam : Measure (E × (Fin w → ℝ)))
    (hinv : ∀ v : Fin w → ℝ, lam.map (fun z => (z.1, z.2 + v)) = lam) {s C : Set E}
    (hs : MeasurableSet s) (hsC : s ⊆ C)
    (hfin : ∀ K : Set (Fin w → ℝ), IsCompact K → lam (C ×ˢ K) ≠ ∞) :
    extract φ lam s ≠ ∞ ∧ slab lam s = extract φ lam s • (volume : Measure (Fin w → ℝ)) := by
  obtain ⟨c, hc, hsl⟩ := slab_eq_smul lam hinv hs hsC hfin
  have he : extract φ lam s = c := by
    rw [extract_apply φ hφ lam hs, hsl, lintegral_smul_measure, hφ1, smul_eq_mul, mul_one]
  rw [he]
  exact ⟨hc, hsl⟩

/-- **Formula (7.7) in abstract form** (tex 2685–2693: "Slicing first at `h` and then at `(t, z)`
gives precisely the previous cosets.  Hence the unweighted conditional measure is
`du dΘ(h, t, z)`.  Extract `Θ` by a bump function of unit integral in `u`.  Compact coordinate
boxes have compact image … so this gives a Radon measure").  A measure `lam` on `E × ℝ^w`,
invariant under all translations of the free coordinate `u` (flat volume along the previous
cosets) and finite on compact boxes, is the product of its bump extraction `Θ` with Lebesgue
measure `du`, and `Θ` is finite on compact sets.  The result does not depend on the bump. -/
theorem eq_prod_of_invariant [TopologicalSpace E] [T2Space E] [OpensMeasurableSpace E]
    [SigmaCompactSpace E] (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ)
    (hφ1 : ∫⁻ u, φ u = 1) (lam : Measure (E × (Fin w → ℝ)))
    (hinv : ∀ v : Fin w → ℝ, lam.map (fun z => (z.1, z.2 + v)) = lam)
    (hfin : ∀ C : Set E, ∀ K : Set (Fin w → ℝ), IsCompact C → IsCompact K → lam (C ×ˢ K) ≠ ∞) :
    IsFiniteMeasureOnCompacts (extract φ lam) ∧
      (extract φ lam).prod (volume : Measure (Fin w → ℝ)) = lam := by
  have hfoc : IsFiniteMeasureOnCompacts (extract φ lam) := by
    refine ⟨fun C hC => lt_top_iff_ne_top.2 ?_⟩
    exact (slab_eq_extract_smul φ hφ hφ1 lam hinv hC.measurableSet le_rfl
      (fun K hK => hfin C K hC hK)).1
  refine ⟨hfoc, Measure.prod_eq fun s t hs ht => ?_⟩
  set Cn := compactCovering E
  have hmono : Monotone fun n => (s ∩ Cn n) ×ˢ t := fun a b hab =>
    prod_mono (inter_subset_inter_right _ (compactCovering_subset E hab)) le_rfl
  have hmono' : Monotone fun n => s ∩ Cn n := fun a b hab =>
    inter_subset_inter_right _ (compactCovering_subset E hab)
  have hU : ⋃ n, (s ∩ Cn n) ×ˢ t = s ×ˢ t := by
    rw [← iUnion_prod_const, ← inter_iUnion, iUnion_compactCovering, inter_univ]
  have hU' : ⋃ n, s ∩ Cn n = s := by
    rw [← inter_iUnion, iUnion_compactCovering, inter_univ]
  have hn : ∀ n, lam ((s ∩ Cn n) ×ˢ t) = extract φ lam (s ∩ Cn n) * volume t := by
    intro n
    have hsn : MeasurableSet (s ∩ Cn n) := hs.inter (isCompact_compactCovering E n).measurableSet
    have h := (slab_eq_extract_smul φ hφ hφ1 lam hinv hsn inter_subset_right
      (fun K hK => hfin _ K (isCompact_compactCovering E n) hK)).2
    rw [← slab_apply lam _ ht, h, smul_apply, smul_eq_mul]
  have hr : extract φ lam s * volume t = ⨆ n, extract φ lam (s ∩ Cn n) * volume t := by
    conv_lhs => rw [← hU']
    rw [hmono'.measure_iUnion, ENNReal.iSup_mul]
  rw [hr, ← hU, hmono.measure_iUnion]
  exact iSup_congr hn

end Abstract

section Coordinates

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {w : ℕ}
  {M : Type*} [TopologicalSpace M] [MeasurableSpace M]

open Classical in
/-- **The enlarged centered measure `Θ` of (7.7)** at a center: the leaf measure `l` read in the
coordinates `Ψ` (`l.comap Ψ`), extracted by the bump `φ`; replaced by `0` in the degenerate case
where the extraction is not finite on compact sets (which does not occur under the hypotheses of
`formula77`). -/
noncomputable def theta77 (φ : (Fin w → ℝ) → ℝ≥0∞) (Ψ : E × (Fin w → ℝ) → M) (l : Measure M) :
    Measure E :=
  if IsFiniteMeasureOnCompacts (extract φ (l.comap Ψ)) then extract φ (l.comap Ψ) else 0

instance (φ : (Fin w → ℝ) → ℝ≥0∞) (Ψ : E × (Fin w → ℝ) → M) (l : Measure M) :
    IsFiniteMeasureOnCompacts (theta77 φ Ψ l) := by
  unfold theta77
  split_ifs with h
  · exact h
  · infer_instance

/-- **Formula (7.7) at one center.**  If the coordinates `Ψ` are a continuous measurable
embedding (G: the complete parametrization), the leaf measure `l` is carried by their image (G),
is finite on compact sets (G/D: Radon leaf measures) and has flat volume along the free
coordinate (`hinv`), then `Θ := theta77 φ Ψ l` is the bump extraction, and
`l = (Θ ⊗ du).map Ψ`. -/
theorem formula77 [T2Space E] [OpensMeasurableSpace E] [SigmaCompactSpace E]
    (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    {Ψ : E × (Fin w → ℝ) → M} (hΨ : MeasurableEmbedding Ψ) (hΨc : Continuous Ψ)
    {l : Measure M} (hrange : l (range Ψ)ᶜ = 0) (hrad : ∀ K, IsCompact K → l K ≠ ∞)
    (hinv : ∀ v : Fin w → ℝ, (l.comap Ψ).map (fun z => (z.1, z.2 + v)) = l.comap Ψ) :
    theta77 φ Ψ l = extract φ (l.comap Ψ) ∧
      l = ((theta77 φ Ψ l).prod (volume : Measure (Fin w → ℝ))).map Ψ := by
  have hfin : ∀ C : Set E, ∀ K : Set (Fin w → ℝ), IsCompact C → IsCompact K →
      l.comap Ψ (C ×ˢ K) ≠ ∞ := fun C K hC hK => by
    rw [hΨ.comap_apply]
    exact hrad _ ((hC.prod hK).image hΨc)
  obtain ⟨hfoc, hprod⟩ := eq_prod_of_invariant φ hφ hφ1 (l.comap Ψ) hinv hfin
  have he : theta77 φ Ψ l = extract φ (l.comap Ψ) := by
    unfold theta77
    split_ifs
    rfl
  refine ⟨he, ?_⟩
  rw [he, hprod, hΨ.map_comap, Measure.restrict_eq_self_of_ae_mem]
  exact ae_iff.2 hrange

end Coordinates

section LocSym

open Metric

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-- the conclusion of Lemma 7.17 for one ray: every element of `𝒢` near the identity that
preserves the ray of `Θ` fixes the origin -/
def LocSym (Θ : Measure (ℝ × ℝ × Q)) : Prop :=
  ∃ U ∈ 𝓝 (gOne : ℝ × ℝ × ℝ × Q), ∀ p ∈ U, p.2.1 ≠ 0 → PreservesRay Θ (gAct p) → gAct p 0 = 0

/-- **The local-symmetry set is measurable in the center** (for a measurable family of measures
finite on compact sets; D: "The algebra is measurable in the ray", tex 2735–2740).  Same series
as `StratumExp.exists_common_identity_nhds_ne`: `LocSym (Θ x)` iff for some `k` no element of
the closed ball of radius `1/(k+2)` moving the origin has zero violation. -/
theorem measurableSet_locSym {Ω : Type*} [MeasurableSpace Ω] (Θ : Ω → Measure (ℝ × ℝ × Q))
    [hΘ : ∀ x, IsFiniteMeasureOnCompacts (Θ x)]
    (hΘm : ∀ f : C_c(ℝ × ℝ × Q, ℝ), Measurable fun x => ∫ y, f y ∂(Θ x)) :
    MeasurableSet {x | LocSym (Θ x)} := by
  obtain ⟨φ, hφ0, hdet⟩ := StratumExp.exists_determining_seq (E := ℝ × ℝ × Q)
  set Gv : Ω → ℝ × ℝ × ℝ × Q → ℝ := fun x p => StratumExp.violation (Θ x) φ p
  have hGm : ∀ p : ℝ × ℝ × ℝ × Q, p.2.1 ≠ 0 → Measurable fun x => Gv x p :=
    fun p ha => StratumExp.measurable_violation Θ hΘm φ ha
  have hGc : ∀ x, ContinuousOn (Gv x) {p | p.2.1 ≠ 0} :=
    fun x => StratumExp.continuousOn_violation (Θ x) φ
  have hG0 : ∀ x, ∀ p ∈ {p : ℝ × ℝ × ℝ × Q | p.2.1 ≠ 0}, 0 ≤ Gv x p :=
    fun x p _ => StratumExp.violation_nonneg _ _ _
  have hGz : ∀ x (p : ℝ × ℝ × ℝ × Q), p.2.1 ≠ 0 →
      (Gv x p = 0 ↔ PreservesRay (Θ x) (gAct p)) := fun x p ha =>
    (StratumExp.violation_eq_zero_iff _ _ _).trans
      (StratumExp.preservesRay_iff_cross (Θ x) φ hφ0 hdet ha).symm
  set o : ℝ × ℝ × ℝ × Q → ℝ × ℝ × Q := fun p => (p.1, p.2.2.1, p.2.2.2) with ho
  have hoc : Continuous o :=
    continuous_fst.prodMk ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  set rad : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2) with hrad
  have hrad0 : ∀ k, 0 < rad k := fun k => by positivity
  have hrad1 : ∀ k, rad k < 1 := fun k => by
    rw [hrad, div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  set Bad : ℕ → Set Ω := fun k =>
    {x | ∃ p ∈ closedBall (gOne : ℝ × ℝ × ℝ × Q) (rad k), o p ≠ 0 ∧ Gv x p = 0} with hBad
  have hBadm : ∀ k, MeasurableSet (Bad k) := by
    intro k
    have he : Bad k = ⋃ i : ℕ, {x | ∃ p ∈ closedBall (gOne : ℝ × ℝ × ℝ × Q) (rad k) ∩
        {p | 1 / ((i : ℝ) + 1) ≤ ‖o p‖}, Gv x p = 0} := by
      ext x
      simp only [hBad, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      constructor
      · rintro ⟨p, hp, hp0, hpG⟩
        obtain ⟨i, hi⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hp0)
        exact ⟨i, p, ⟨hp, hi.le⟩, hpG⟩
      · rintro ⟨i, p, ⟨hp, hi⟩, hpG⟩
        refine ⟨p, hp, fun h => ?_, hpG⟩
        rw [h, norm_zero] at hi
        exact absurd hi (not_le.2 Nat.one_div_pos_of_nat)
    rw [he]
    refine MeasurableSet.iUnion fun i => StratumExp.measurableSet_exists_zero_on Gv
      (S := {p | p.2.1 ≠ 0})
      (fun p hp => StratumExp.snd_fst_ne_zero_of_mem_closedBall (hrad1 k) hp.1)
      hGm hGc hG0 ?_
    exact (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (continuous_norm.comp hoc))
  have he : {x | LocSym (Θ x)} = ⋃ k, (Bad k)ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_compl_iff]
    constructor
    · rintro ⟨U, hU, hUx⟩
      obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
      refine ⟨k, fun ⟨p, hp, hp0, hpG⟩ => ?_⟩
      have hpδ : p ∈ ball (gOne : ℝ × ℝ × ℝ × Q) δ := by
        rw [mem_ball]
        refine (mem_closedBall.1 hp).trans_lt (lt_of_le_of_lt ?_ hk)
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have ha : p.2.1 ≠ 0 := StratumExp.snd_fst_ne_zero_of_mem_closedBall (hrad1 k) hp
      have := hUx p (hδU hpδ) ha ((hGz x p ha).1 hpG)
      rw [StratumSym.gAct_zero] at this
      exact hp0 this
    · rintro ⟨k, hk⟩
      refine ⟨ball (gOne : ℝ × ℝ × ℝ × Q) (rad k), ball_mem_nhds _ (hrad0 k),
        fun p hp ha hpr => ?_⟩
      rw [StratumSym.gAct_zero]
      by_contra h
      exact hk ⟨p, ball_subset_closedBall hp, h, (hGz x p ha).2 hpr⟩
  rw [he]
  exact MeasurableSet.iUnion fun k => (hBadm k).compl

/-- **Mixture transfer** for a measurable property: if it holds almost surely for almost every
component `L z` of a mixture, it holds almost surely for the mixture `κ.bind L`. -/
theorem ae_bind_of_ae {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] (κ : Measure Λ)
    (L : Λ → Measure Ω) (hL : AEMeasurable L κ) {S : Set Ω} (hS : MeasurableSet S)
    (h : ∀ᵐ z ∂κ, ∀ᵐ x ∂(L z), x ∈ S) : ∀ᵐ x ∂(κ.bind L), x ∈ S := by
  rw [ae_iff]
  change κ.bind L Sᶜ = 0
  rw [Measure.bind_apply hS.compl hL]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [h] with z hz
  exact ae_iff.1 hz

end LocSym

end Meas77

namespace Meas77

section ZeroOneM

open StratumSym2

variable {Ω Y Z : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [TopologicalSpace Y]
  [MeasurableSpace Y] [MeasurableSpace Z]

/-- the horizontal displacement `|f_1(L)| |ξ_j| + |f_0(L)| ‖ζ_j‖` of `g_L` for the field
`r = 0`, `α = 1` -/
noncomputable def dispZero (ξ ζn : ℕ → Z → ℝ) (L : ℤ) (j : ℕ) (x : Z) : ℝ :=
  |fInt 1 L| * |ξ j x| + |fInt 0 L| * ζn j x

omit [TopologicalSpace Ω] [MeasurableSpace Ω] [MeasurableSpace Z] in
lemma dispZero_le {ξ ζn : ℕ → Z → ℝ} {e : ℕ → Ω → ℝ} {ζ0n : Ω → ℝ} {L : ℤ} {j : ℕ} {x : Z}
    {y : Ω} (hξ : |ξ j x| ≤ e j y) (hζ : ζn j x ≤ Real.exp (-(j : ℝ)) * ζ0n y) :
    dispZero ξ ζn L j x ≤ (|fInt 1 L| + |fInt 0 L|) * Glue18.eOne e ζ0n j y := by
  have ha : 0 ≤ |fInt 1 L| := abs_nonneg _
  have hb : 0 ≤ |fInt 0 L| := abs_nonneg _
  have he : 0 ≤ e j y := (abs_nonneg _).trans hξ
  have hE : 0 ≤ Real.exp (-(j : ℝ)) * |ζ0n y| := by positivity
  have hz' : ζn j x ≤ Real.exp (-(j : ℝ)) * |ζ0n y| :=
    hζ.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le)
  unfold dispZero Glue18.eOne
  nlinarith [mul_le_mul_of_nonneg_left hξ ha, mul_le_mul_of_nonneg_left hz' hb]

omit [TopologicalSpace Ω] [MeasurableSpace Ω] in
lemma tendsto_eOne' {e : ℕ → Ω → ℝ} {ζ0n : Ω → ℝ} {y : Ω}
    (h : Tendsto (fun j => e j y) atTop (𝓝 0)) :
    Tendsto (fun j => Glue18.eOne e ζ0n j y) atTop (𝓝 0) := by
  have h2 : Tendsto (fun j : ℕ => Real.exp (-(j : ℝ)) * |ζ0n y|) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_natCast_atTop_atTop).mul_const |ζ0n y|
  simpa [Glue18.eOne] using h.add h2

end ZeroOneM

end Meas77

namespace Thm18

open Dynamics Moduli SectionToBox ExperimentCore StratumExp Glue18 Meas77

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace StratumInputs

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

/-- the leaf measures of a disintegration are nonzero at almost every point -/
theorem ae_leaf_ne_zero {m : Measure I.G.Mt} {B : Type*} [MeasurableSpace B]
    {qc : I.G.Mt → B} {νc : Measure B} {lc : B → Measure I.G.Mt}
    (hdis : IsFiberDisintegration m qc νc lc) : ∀ᵐ p ∂m, lc (qc p) ≠ 0 := by
  set Z : Set B := {b | lc b univ = 0}
  have hZ : MeasurableSet Z :=
    hdis.measurable_leaf univ MeasurableSet.univ (measurableSet_singleton 0)
  have h0 : m (qc ⁻¹' Z) = 0 := by
    rw [hdis.measure_eq _ (hdis.measurable_proj hZ)]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun b => ?_)
    by_cases hb : b ∈ Z
    · exact measure_mono_null (subset_univ _) hb
    · exact hdis.fiber b Z hZ hb
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with p hp h
  exact hp (show lc (qc p) univ = 0 by rw [h]; rfl)

/-- **`hΘ0` for the constructed measures**: at almost every center `Θ_p ≠ 0` (a nonzero leaf
measure is the image of `Θ_p ⊗ du`). -/
theorem ae_theta77_ne_zero (η : Measure (unitAreaLocus A)) {B : Type*} [MeasurableSpace B]
    {qc : I.G.Mt → B} {νc : Measure B} {lc : B → Measure I.G.Mt}
    (hdis : IsFiberDisintegration (I.G.lift η) qc νc lc)
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q] {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞) (Ψ : I.G.Mt → (ℝ × ℝ × Q) × (Fin w → ℝ) → I.G.Mt)
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lc (qc p) = c • ((theta77 φ (Ψ p) (lc (qc p))).prod
        (volume : Measure (Fin w → ℝ))).map (Ψ p)) :
    ∀ᵐ p ∂(I.G.lift η), theta77 φ (Ψ p) (lc (qc p)) ≠ 0 := by
  filter_upwards [I.ae_leaf_ne_zero hdis, h77] with p hp ⟨c, hc⟩ h0
  rw [h0, Measure.zero_prod, Measure.map_zero, smul_zero] at hc
  exact hp hc

end StratumInputs

end Thm18

end RationalBilliards
