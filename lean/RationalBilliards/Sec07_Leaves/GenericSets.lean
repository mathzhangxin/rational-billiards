/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.Incidence
import RationalBilliards.Sec02_Criterion.Labels
import RationalBilliards.Sec07_Leaves.Stabilizer
import RationalBilliards.Sec08_Matching.ExperimentCore
import RationalBilliards.Sec07_Leaves.StagesOnStratum

/-!
# Generic sets, Lemma 7.5 and the incidence estimate on the stratum

The set of generic points defined by a countable family of tests (`StratumSym.genSet`); Lemma 7.5
for `q = 0`: a generic pair related by `R_z` has `z` in the stabilizer of the label
(`mem_relStabGroup_of_genericPair`); the incidence term of the experiment from Lemma 9.2
(`hinc_of_incidence`). Paper: tex 3354–3360.
-/

open MeasureTheory Filter Topology Set Module
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards

namespace StratumSym

open BackwardMoments

section GenericSet

variable {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]

/-- The integer-time averages `n⁻¹ ∫_0^n f(u_t z) dt` of the test function
`f = approxIndicator (V s) j`. -/
noncomputable def natAvg (V : Finset ℕ → Set Z) (s : Finset ℕ) (j n : ℕ) (z : Z) : ℝ :=
  (n : ℝ)⁻¹ * ∫ t in (0 : ℝ)..n, approxIndicator (V s) j (SL2.uSL t • z)

omit [MeasurableSpace Z] [BorelSpace Z] in
lemma continuous_natAvg (V : Finset ℕ → Set Z) (s : Finset ℕ) (j n : ℕ) :
    Continuous (natAvg V s j n) :=
  continuous_const.mul <| intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun z t => approxIndicator (V s) j (SL2.uSL t • z))
    ((continuous_approxIndicator _ j).comp
      ((SL2.continuous_uSL.comp continuous_snd).smul continuous_fst))
    continuous_const

/-- **The set of generic points defined by a countable family of tests**: the points at which
the integer-time averages of every `approxIndicator (V s) j` converge to its `η`-integral. -/
def genSet (V : Finset ℕ → Set Z) (η : Measure Z) : Set Z :=
  {z | ∀ s : Finset ℕ, ∀ j : ℕ, Tendsto (fun n : ℕ => natAvg V s j n z) atTop
    (𝓝 (∫ x, approxIndicator (V s) j x ∂η))}

/-- The set of generic points is Borel (countably many convergence conditions on continuous
functions). -/
theorem measurableSet_genSet (V : Finset ℕ → Set Z) (η : Measure Z) :
    MeasurableSet (genSet V η) := by
  have : genSet V η = ⋂ s : Finset ℕ, ⋂ j : ℕ, {z | Tendsto (fun n : ℕ => natAvg V s j n z)
      atTop (𝓝 (∫ x, approxIndicator (V s) j x ∂η))} := by
    ext z; simp [genSet]
  rw [this]
  exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun j =>
    measurableSet_tendsto _ fun n => (continuous_natAvg V s j n).measurable

/-- A point of `genSet V η` is generic in positive time for `η` (`V` an approximating family):
integer times suffice because the integrand is bounded, and then the portmanteau criterion
`Labels.isPositiveGeneric_of_approx`. -/
theorem isPositiveGeneric_of_mem_genSet {V : Finset ℕ → Set Z} (hV : Labels.IsApproxFamily V)
    (η : Measure Z) [IsProbabilityMeasure η] {z : Z} (hz : z ∈ genSet V η) :
    IsPositiveGeneric η z := by
  refine Labels.isPositiveGeneric_of_approx hV η z fun s j => ?_
  refine tendsto_real_of_tendsto_nat (C := 1) (fun τ hτ => ?_) (hz s j)
  have hii : ∀ a b : ℝ, IntervalIntegrable
      (fun t => approxIndicator (V s) j (SL2.uSL t • z)) volume a b := fun a b =>
    ((continuous_approxIndicator _ j).comp
      (SL2.continuous_uSL.smul continuous_const)).intervalIntegrable a b
  rw [intervalIntegral.integral_interval_sub_left (hii 0 τ) (hii 0 ⌊τ⌋₊)]
  have h := abs_integral_flow_le (φ := fun t (y : Z) => SL2.uSL t • y)
    (abs_approxIndicator_le (V s) j) z (⌊τ⌋₊ : ℝ) τ
  refine h.trans ?_
  rw [one_mul, abs_of_nonneg (sub_nonneg.2 (Nat.floor_le hτ))]
  linarith [Nat.lt_floor_add_one τ]

/-- **Almost every point is in `genSet`** for a `U`-ergodic probability measure (Birkhoff's
pointwise ergodic theorem for the horocycle flow, `ae_tendsto_horocycleAverage_integral`, for
each of the countably many tests). -/
theorem ae_mem_genSet (V : Finset ℕ → Set Z) (η : Measure Z) [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup Z η] : ∀ᵐ z ∂η, z ∈ genSet V η := by
  have h : ∀ s : Finset ℕ, ∀ j : ℕ, ∀ᵐ z ∂η, Tendsto (fun n : ℕ => natAvg V s j n z) atTop
      (𝓝 (∫ x, approxIndicator (V s) j x ∂η)) := by
    intro s j
    filter_upwards [ae_tendsto_horocycleAverage_integral η
      (continuous_approxIndicator (V s) j).measurable (abs_approxIndicator_le (V s) j)] with z hz
    exact hz.comp tendsto_natCast_atTop_atTop
  have h' : ∀ᵐ z ∂η, ∀ s : Finset ℕ, ∀ j : ℕ, Tendsto (fun n : ℕ => natAvg V s j n z) atTop
      (𝓝 (∫ x, approxIndicator (V s) j x ∂η)) := by
    rw [ae_all_iff]; intro s; rw [ae_all_iff]; exact h s
  exact h'

end GenericSet

section Topological

variable {Z : Type*} [TopologicalSpace Z] [TopologicalSpace.PseudoMetrizableSpace Z]
  [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]

/-- **Almost every point is generic for an ergodic label** (Definition 2.4, used in Lemma 7.13:
"Generic points here can be chosen after the parameter, by taking a conull set on the entire
larger coset first").  For a `U`-ergodic probability measure `η` on a second-countable
metrizable `SL(2, ℝ)`-space there is a **Borel** set `Gen` of points generic in positive time for
`η`, of full `η`-measure.  `Gen` is defined by countably many tests (`genSet`): it does not
depend on any choice of null sets. -/
theorem exists_genericSet (η : Measure Z) [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup Z η] :
    ∃ Gen : Set Z, MeasurableSet Gen ∧ (∀ z ∈ Gen, IsPositiveGeneric η z) ∧
      ∀ᵐ z ∂η, z ∈ Gen := by
  let _ : PseudoMetricSpace Z := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Z
  obtain ⟨V, hV⟩ := Labels.exists_isApproxFamily (Z := Z)
  exact ⟨genSet V η, measurableSet_genSet V η,
    fun z hz => isPositiveGeneric_of_mem_genSet hV η hz, ae_mem_genSet V η⟩

end Topological

section CommonNhds

open Metric

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- `g(0) = (r, b, w)` for `g = gAct (r, a, b, w)`. -/
lemma gAct_zero (p : ℝ × ℝ × ℝ × Q) : gAct p 0 = (p.1, p.2.2.1, p.2.2.2) := by
  simp [gAct]

variable [FiniteDimensional ℝ Q] [MeasurableSpace Q]

end CommonNhds

end StratumSym

namespace Thm18

open Dynamics Moduli SectionToBox

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-- **(G) Deck maps permute the components.**  A deck transformation is a homeomorphism of the
marked cover acting on the developed rows by the linear map `ρ γ` (`dev_deck`), so it maps a
fiber of the second row onto a fiber of the second row and a connected component onto a
connected component ("a *component* is a connected component of a fiber of the second row",
tex 2203–2204; "Deck matrices form a countable system", tex 2187).  `Cover` records the
components only through the index map `comp`, so this is stated explicitly. -/
def DeckPermutesComponents : Prop :=
  ∀ (γ : G.Γ) (p q : G.Mt), G.comp p = G.comp q → G.comp (γ • p) = G.comp (γ • q)

/-- Relative translations commute with deck maps on complete components (deck matrices fix `K`,
`ρ_K`). -/
theorem Rw_deck (hdeck : G.DeckPermutesComponents) {p : G.Mt} (hp : G.comp p ∈ G.completeC)
    {γ : G.Γ} (hγp : G.comp (γ • p) ∈ G.completeC) {w : Fin G.V.dV → ℝ} (hw : w ∈ G.V.K) :
    G.Rw w (γ • p) = γ • G.Rw w p := by
  obtain ⟨h1, h2⟩ := G.Rw_spec hγp hw
  obtain ⟨h3, h4⟩ := G.Rw_spec hp hw
  symm
  refine G.eq_of_dev_fst_eq (p := G.Rw w (γ • p)) ?_ ?_ ?_
  · rw [h1]; exact hγp
  · rw [h1]; exact hdeck γ _ _ h3
  · rw [h2, G.dev_deck, G.dev_deck, h4, map_add, G.ρ_K γ w hw]

/-- **Lemma 7.5, the continuity of the relative translation**: "For any such fixed parameter,
the map is continuous on an open domain of full measure containing the complete leaves"
(proof of Lemma 7.5, tex 2314–2315; "locally continuous in the surface for each finite path on its
domain, by finite chart continuation", tex 2266–2268; "extending the action measurably outside its
open domain", tex 2340–2341).  Downstairs (on `M`, where the labels live) the translation by `z ∈ K`
is a Borel map `F` that is continuous at the projection of every complete single-branch point, and
it is induced by `R_z` on the cover: `F (pr p) = pr (R_z p)` (the descent uses that deck matrices
fix `K`, cf. `Rw_deck`).

The field `R_cont` of `StratumInputs` gives continuity of `R_z` only *on* the complete locus (which
need not be open), which does not give continuity at a point as a map of `M`; the mapping theorem
needs the latter. -/
structure RelTransDomain (z : Fin G.V.dV → ℝ) where
  /-- the translation downstairs. -/
  F : unitAreaLocus A → unitAreaLocus A
  /-- "extending the action measurably" (tex 2340–2341). -/
  measurable_F : Measurable F
  /-- continuity at the complete single-branch points (tex 2314–2315). -/
  cont : ∀ p : G.Mt, G.comp p ∈ G.completeC → G.pr p ∈ G.Ωs → ContinuousAt F (G.pr p)
  /-- `F` is induced by `R_z` on the cover. -/
  descend : ∀ p : G.Mt, G.comp p ∈ G.completeC → G.pr p ∈ G.Ωs → F (G.pr p) = G.pr (G.Rw z p)

namespace RelTransDomain

variable {G} {z : Fin G.V.dV → ℝ} (R : G.RelTransDomain z)

/-- The projections of the complete single-branch points. -/
def D (_R : G.RelTransDomain z) : Set (unitAreaLocus A) :=
  {x | ∃ p : G.Mt, G.pr p = x ∧ G.comp p ∈ G.completeC ∧ G.pr p ∈ G.Ωs}

theorem mem_D (p : G.Mt) (hp : G.comp p ∈ G.completeC) (hpΩ : G.pr p ∈ G.Ωs) : G.pr p ∈ R.D :=
  ⟨p, rfl, hp, hpΩ⟩

/-- The translation downstairs. -/
def map : unitAreaLocus A → unitAreaLocus A := R.F

theorem map_of_mem {x : unitAreaLocus A} (_hx : x ∈ R.D) : R.map x = R.F x := rfl

theorem measurable_map : Measurable R.map := R.measurable_F

theorem continuousAt_map {x : unitAreaLocus A} (hx : x ∈ R.D) : ContinuousAt R.map x := by
  obtain ⟨p, rfl, hp, hpΩ⟩ := hx
  exact R.cont p hp hpΩ

theorem map_pr {p : G.Mt} (hp : G.comp p ∈ G.completeC) (hpΩ : G.pr p ∈ G.Ωs) :
    R.map (G.pr p) = G.pr (G.Rw z p) := by
  rw [R.map_of_mem (R.mem_D p hp hpΩ), R.descend p hp hpΩ]

end RelTransDomain

end Cover

namespace StratumInputs

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

open BackwardMoments LabelMeas

/-- **Lemma 7.5 downstairs (generic pairs, `q = 0`)**: if `x = pr p` and `x' = pr (R_z p)` are both
generic in positive time for the label `η`, with `p` on a complete component over the
single-branch locus, then the translation `F` downstairs preserves `η`.

Proof (tex 2313–2316): "the map is continuous on an open domain of full measure containing the
complete leaves [`RelTransDomain`], and it conjugates `U` to itself with a constant change of
time [here `R_z` commutes with `U`, `Rw_uSL`].  Apply the mapping theorem to the empirical
measures at the first point" (`map_eq_of_generic_pair`).

Hypotheses: `R` (G); `hz` (D: `z ∈ K`); `η` (D: a label is a probability measure); `hD` (the domain
is `η`-conull, from Lemma 7.2 a.s. and the good locus, see `ae_mem_D`); `hp`, `hpΩ` (D: the pair is
taken on a complete single-branch component); `h1`, `h2` (the two generic points). -/
theorem map_eq_of_genericPair {z : Fin I.G.V.dV → ℝ} (R : I.G.RelTransDomain z) (hz : z ∈ I.G.V.K)
    (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η] (hD : ∀ᵐ x ∂η, x ∈ R.D)
    {p : I.G.Mt} (hp : I.G.comp p ∈ I.G.completeC) (hpΩ : I.G.pr p ∈ I.G.Ωs)
    (h1 : IsPositiveGeneric η (I.G.pr p)) (h2 : IsPositiveGeneric η (I.G.pr (I.G.Rw z p))) :
    η.map R.map = η := by
  have : TopologicalSpace.PseudoMetrizableSpace (unitAreaLocus A) := by
    have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
    infer_instance
  have hconj : ∀ s : ℝ, R.map (SL2.uSL s • I.G.pr p) = SL2.uSL (1 * s) • R.map (I.G.pr p) := by
    intro s
    have hsp : I.G.comp (SL2.uSL s • p) ∈ I.G.completeC := by rw [I.G.comp_u]; exact hp
    have hsΩ : I.G.pr (SL2.uSL s • p) ∈ I.G.Ωs := by rw [I.G.pr_smul]; exact I.G.smul_Ωs _ _ hpΩ
    rw [one_mul, ← I.G.pr_smul, R.map_pr hsp hsΩ, R.map_pr hp hpΩ, I.G.Rw_uSL hp hz,
      I.G.pr_smul]
  have hR := R.map_pr hp hpΩ
  refine map_eq_of_generic_pair (fun s x => SL2.uSL s • x)
    (fun x => (SL2.continuous_uSL.smul continuous_const).measurable) η R.map R.measurable_map
    (hD.mono fun x hx => R.continuousAt_map hx) one_pos (I.G.pr p) hconj
    (fun f => (h1 f).congr fun T => (div_eq_inv_mul _ _).symm) ?_
  rw [hR]
  exact fun f => (h2 f).congr fun T => (div_eq_inv_mul _ _).symm

/-- The domain of the translation is `η`-conull when `η` is carried by the good locus and the
points over `η`-a.e. point are on complete components (Lemma 7.2 a.s.). -/
theorem ae_mem_D {z : Fin I.G.V.dV → ℝ} (R : I.G.RelTransDomain z) (η : Measure (unitAreaLocus A))
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) :
    ∀ᵐ x ∂η, x ∈ R.D := by
  filter_upwards [hgood, hC] with x hx hxC
  obtain ⟨p, rfl⟩ := I.G.pr_surj x hx.2
  exact R.mem_D p (hxC p rfl) hx.1

/-- **From the label downstairs to the counting lift (one inequality).**  If the translation `F`
downstairs preserves `η`, then `m(E) ≤ m(R_z⁻¹ E)` for the counting lift `m` of `η`: over
`η`-a.e. point `x`, every sheet over `F x` in `E` is `R_z` of a sheet over `x` (the fiber over a
single-branch point is one deck orbit, and `R_z` commutes with deck maps, `Rw_deck`).

Hypotheses: `hdeck`, `R` (G); `hz` (D); `hgood` (E: `ae_good_of_heights` and its consequences for
labels); `hC` (Lemma 7.2 a.s.); `hmap` (`map_eq_of_genericPair`). -/
theorem lift_le_lift_preimage (hdeck : I.G.DeckPermutesComponents) {z : Fin I.G.V.dV → ℝ}
    (R : I.G.RelTransDomain z) (hz : z ∈ I.G.V.K) (η : Measure (unitAreaLocus A))
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hmap : η.map R.map = η) {E : Set I.G.Mt} (hE : MeasurableSet E) :
    I.G.lift η E ≤ I.G.lift η (I.G.Rwc z ⁻¹' E) := by
  have hΩ : η I.G.Ωsᶜ = 0 :=
    measure_mono_null (t := {x | ¬ x ∈ I.G.good}) (fun x hx h => hx h.1) (ae_iff.1 hgood)
  have hΩ' : ∀ᵐ x ∂η, R.map x ∈ I.G.Ωs := by
    have h0 : η (R.map ⁻¹' I.G.Ωsᶜ) = 0 := by
      rw [← Measure.map_apply R.measurable_map I.G.measurableSet_Ωs.compl, hmap]
      exact hΩ
    exact (measure_eq_zero_iff_ae_notMem.1 h0).mono fun x hx => by simpa using hx
  have hpt : ∀ᵐ x ∂η, ((I.G.pr ⁻¹' {R.map x} ∩ E).encard : ℝ≥0∞) ≤
      ((I.G.pr ⁻¹' {x} ∩ I.G.Rwc z ⁻¹' E).encard : ℝ≥0∞) := by
    filter_upwards [hgood, hC, hΩ'] with x hx hxC hxΩ
    obtain ⟨p0, hp0⟩ := I.G.pr_surj x hx.2
    have hc0 : I.G.comp p0 ∈ I.G.completeC := hxC p0 hp0
    have hFx : R.map x = I.G.pr (I.G.Rw z p0) := by
      rw [← hp0]; exact R.map_pr hc0 (by rw [hp0]; exact hx.1)
    have hsub : I.G.pr ⁻¹' {R.map x} ∩ E ⊆
        I.G.Rwc z '' (I.G.pr ⁻¹' {x} ∩ I.G.Rwc z ⁻¹' E) := by
      rintro q ⟨hq1, hq2⟩
      rw [mem_preimage, mem_singleton_iff] at hq1
      obtain ⟨γ, hγ⟩ := I.G.fiber (I.G.Rw z p0) q (by rw [← hFx, hq1])
        (by rw [← hFx]; exact hxΩ)
      have hγx : I.G.pr (γ • p0) = x := by rw [I.G.pr_deck, hp0]
      have hγc : I.G.comp (γ • p0) ∈ I.G.completeC := hxC _ hγx
      have hRγ : I.G.Rwc z (γ • p0) = q := by
        rw [I.G.Rwc_of_complete hγc, I.G.Rw_deck hdeck hc0 hγc hz, hγ]
      refine ⟨γ • p0, ⟨by simpa using hγx, ?_⟩, hRγ⟩
      rw [mem_preimage, hRγ]; exact hq2
    exact ENat.toENNReal_le.2 ((Set.encard_le_encard hsub).trans (Set.encard_image_le _ _))
  calc I.G.lift η E = I.G.lift (η.map R.map) E := by rw [hmap]
    _ = ∫⁻ y, ((I.G.pr ⁻¹' {y} ∩ E).encard : ℝ≥0∞) ∂(η.map R.map) := I.G.lift_apply _ E hE
    _ ≤ ∫⁻ x, ((I.G.pr ⁻¹' {R.map x} ∩ E).encard : ℝ≥0∞) ∂η :=
        lintegral_map_le _ R.measurable_map.aemeasurable
    _ ≤ ∫⁻ x, ((I.G.pr ⁻¹' {x} ∩ I.G.Rwc z ⁻¹' E).encard : ℝ≥0∞) ∂η := lintegral_mono_ae hpt
    _ = I.G.lift η (I.G.Rwc z ⁻¹' E) := (I.G.lift_apply _ _ (I.measurable_Rwc hz hE)).symm

/-- `R_{-z} R_z p = p` on a complete component. -/
theorem Rw_neg_Rw {z : Fin I.G.V.dV → ℝ} (hz : z ∈ I.G.V.K) {p : I.G.Mt}
    (hp : I.G.comp p ∈ I.G.completeC) : I.G.Rw (-z) (I.G.Rw z p) = p := by
  have hp' : I.G.comp (I.G.Rw z p) ∈ I.G.completeC := by rw [I.G.comp_Rw]; exact hp
  have h := congrFun (I.G.Rwc_add (I.G.V.K.neg_mem hz) hz) p
  rw [neg_add_cancel, I.G.Rwc_zero, Function.comp_apply, I.G.Rwc_of_complete hp,
    I.G.Rwc_of_complete hp'] at h
  exact h.symm

/-- **Lemma 7.5 on the stratum** (`q = 0`; the form `h75` of `hJQ_of_genericPairs`).  If two
points `x = pr p` and `x' = pr (R_z p)` of the single-branch locus, `p` on a complete component,
are generic in positive time for the label `η`, then `z` stabilizes `η` by relative translation:
`(R_z)_* m = m` for the counting lift `m` of `η`, i.e. `z ∈ relStabGroup η` (Definition 7.4).

Proof: `map_eq_of_genericPair` for `z` at the pair `(x, x')` and for `-z` at the pair `(x', x)`
(`R_{-z} R_z p = p`), then `lift_le_lift_preimage` for both, and `R_z R_{-z} = id`.

Hypotheses: `hdeck` (G: `DeckPermutesComponents`); `hR` (G: `RelTransDomain`, the continuity input
of the proof of Lemma 7.5); `η` (D); `hgood` (the good locus is conull, Section 7b
`ae_good_of_heights` with `ae_ae_of_bind`); `hC` (Lemma 7.2 a.s.); the remaining ones describe the
pair. -/
theorem mem_relStabGroup_of_genericPair (hdeck : I.G.DeckPermutesComponents)
    (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z))
    (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {z : Fin I.G.V.dV → ℝ} (hz : z ∈ I.G.V.K) {p : I.G.Mt} (hp : I.G.comp p ∈ I.G.completeC)
    (hpΩ : I.G.pr p ∈ I.G.Ωs) (hpg : IsPositiveGeneric η (I.G.pr p))
    (hqΩ : I.G.pr (I.G.Rw z p) ∈ I.G.Ωs) (hqg : IsPositiveGeneric η (I.G.pr (I.G.Rw z p))) :
    z ∈ I.relStabGroup η := by
  have hnz : -z ∈ I.G.V.K := I.G.V.K.neg_mem hz
  obtain ⟨R1⟩ := hR z hz
  obtain ⟨R2⟩ := hR (-z) hnz
  have hq : I.G.comp (I.G.Rw z p) ∈ I.G.completeC := by rw [I.G.comp_Rw]; exact hp
  have hm1 := I.map_eq_of_genericPair R1 hz η (I.ae_mem_D R1 η hgood hC) hp hpΩ hpg hqg
  have hm2 := I.map_eq_of_genericPair R2 hnz η (I.ae_mem_D R2 η hgood hC) hq hqΩ hqg
    (by rw [I.Rw_neg_Rw hz hp]; exact hpg)
  refine ⟨hz, Measure.ext fun E hE => ?_⟩
  rw [Measure.map_apply (I.measurable_Rwc hz) hE]
  refine le_antisymm ?_ (I.lift_le_lift_preimage hdeck R1 hz η hgood hC hm1 hE)
  have h := I.lift_le_lift_preimage hdeck R2 hnz η hgood hC hm2 (I.measurable_Rwc hz hE)
  rwa [← preimage_comp, ← I.G.Rwc_add hz hnz, add_neg_cancel, I.G.Rwc_zero, preimage_id] at h

end StratumInputs

end Thm18
namespace ExperimentCore

open DiscreteAssembly DiscreteLoss

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [FiniteDimensional ℝ E']

/-- **The incidence estimate of the experiment from Lemma 9.2** (`incidence_ae`), at one
experiment index `N`. The incidence data (sections `Sec a` with normal covector `l a` at each
plaque label `a`, the linear maps `M a T` of the prescribed matrices, their Jacobians `κ a T`, the
bounded terminal regions `U a T j`, the retained-hit sets `H a T j`, the conditional outer-label
measures `L ζ`) are as in `incidence_ae`, whose bound is proved there.

New hypotheses:
* `hrep` (G/D, proof of Lemma 9.2, tex 3661–3666: "For each prescribed `j`, `T` and pair of
  charts, integrate first over the earlier section at a fixed plaque label"): the conditional mass
  of the retained visits at `j` with return matrix `T` is at most the integral over plaque labels
  of the normalized section volume of the corresponding hits;
* `hI`, `hCinc` (D, order of choices): `I - γ ≤ D_* + Λ - ε` with `D_* = dim E'` and the
  constant `Cinc` of the experiment is chosen after the incidence constants; `hC₁` (D). -/
theorem hinc_of_incidence {K : DiscreteConstants} {p₀ : ℝ} (S : Skeleton K p₀) (N : ℕ)
    {I γ : ℝ} {𝒜 : Type*} [MeasurableSpace 𝒜]
    (μ : Measure E) (μ' : Measure E') [μ'.IsAddHaarMeasure]
    (l : 𝒜 → E →L[ℝ] ℝ) (Sec : 𝒜 → Set E) (hSecm : ∀ a, MeasurableSet (Sec a))
    (hSec : ∀ a, ∀ x ∈ Sec a, l a x = 1) (cn : 𝒜 → ℝ≥0∞) {c : ℝ≥0∞} (hc : ∀ a, cn a ≤ c)
    (M : 𝒜 → S.𝒯 → E ≃L[ℝ] E') (κ : 𝒜 → S.𝒯 → ℝ≥0∞) (hκ : ∀ a t, μ.map (M a t) = κ a t • μ')
    (l' : 𝒜 → S.𝒯 → ℕ → E' →L[ℝ] ℝ)
    (hll : ∀ a t j x, l' a t j (M a t x) = Real.exp (-(j : ℝ)) * l a x)
    (U : 𝒜 → S.𝒯 → ℕ → Set E') (hUm : ∀ a t j, MeasurableSet (U a t j)) {V : ℝ≥0∞}
    (hUV : ∀ a t j, sectionMeasure μ' (l' a t j) (U a t j) ≤ V)
    (H : 𝒜 → S.𝒯 → ℕ → Set E)
    (hH : ∀ a t j, H a t j ⊆ Sec a ∩ {x | (Real.exp (-(j : ℝ)))⁻¹ • M a t x ∈ U a t j})
    {C₁ Λ ε : ℝ} (hC₁ : 0 ≤ C₁) (hgrowth : ∀ a t j, (H a t j).Nonempty →
      κ a t ≤ ENNReal.ofReal (C₁ * Real.exp (-((Λ - ε) * j))))
    (L : S.Ξ → Measure 𝒜) (hL : ∀ᵐ ζ ∂S.P, L ζ univ ≤ 1)
    (hrep : ∀ (T : S.𝒯) (j : ℕ), ∀ᵐ ζ ∂S.P, S.ρc ζ (S.Ret N j ∩ S.retMat j ⁻¹' {T}) ≤
      ∫⁻ a, (cn a • (sectionMeasure μ (l a)).restrict (Sec a)) (H a T j) ∂(L ζ))
    (hI : I - γ ≤ (finrank ℝ E' : ℝ) + Λ - ε) (hCinc : c * V * ENNReal.ofReal C₁ ≤
      ENNReal.ofReal K.Cinc) :
    ∀ᵐ ζ ∂S.P, ∀ (T : S.𝒯) (j : ℕ),
      S.ρc ζ (S.Ret N j ∩ S.retMat j ⁻¹' {T}) ≤
        ENNReal.ofReal (K.Cinc * Real.exp (-((I - γ) * j))) := by
  have hinc := incidence_ae μ μ' l Sec hSecm hSec cn hc M κ hκ l' hll U hUm hUV H hH hgrowth
    S.P L hL (fun ζ T j => ∫⁻ a, (cn a • (sectionMeasure μ (l a)).restrict (Sec a)) (H a T j)
      ∂(L ζ)) (fun _ _ => Eventually.of_forall fun _ => rfl)
  have hrep' : ∀ᵐ ζ ∂S.P, ∀ (T : S.𝒯) (j : ℕ), S.ρc ζ (S.Ret N j ∩ S.retMat j ⁻¹' {T}) ≤
      ∫⁻ a, (cn a • (sectionMeasure μ (l a)).restrict (Sec a)) (H a T j) ∂(L ζ) := by
    rw [ae_all_iff]; intro T; rw [ae_all_iff]; exact hrep T
  filter_upwards [hinc, hrep'] with ζ h1 h2 T j
  refine (h2 T j).trans ((h1 T j).trans ?_)
  have hexp : Real.exp (-(((finrank ℝ E' : ℝ) + Λ - ε) * j)) ≤ Real.exp (-((I - γ) * j)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    exact mul_le_mul_of_nonneg_right hI (Nat.cast_nonneg j)
  rw [ENNReal.ofReal_mul hC₁, ENNReal.ofReal_mul K.hCinc.le, ← mul_assoc]
  exact mul_le_mul' hCinc (ENNReal.ofReal_le_ofReal hexp)

end ExperimentCore

end RationalBilliards
