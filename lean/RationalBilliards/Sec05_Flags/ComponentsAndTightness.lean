/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.RelativePlanes

/-!
# Lemma 5.7 on almost every component, and tightness of the labels

Agreement of almost every pair of points gives a constant on almost every component
(`ae_const_of_pairwise`), so by Lemma 5.7 the relative planes are constant on the components
(`relPlanes_eq_of_bounds`, tex 1884–1898, 2401–2405, 2470–2472). Almost every label is tight along
a subsequence of the backward times (`ae_label_subseq_tight`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Cosets

open Thm18

section Reading

variable {X B M : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSingletonClass B]
  {m : Measure X} {π : X → B} {β : Measure B} {κ : B → Measure X}

omit [MeasurableSingletonClass B] in
/-- a conull set is conull for almost every leaf -/
theorem ae_leaf_compl_null (h : IsFiberDisintegration m π β κ) {S : Set X}
    (hS : MeasurableSet S) (hS0 : m Sᶜ = 0) : ∀ᵐ b ∂β, κ b Sᶜ = 0 := by
  rw [h.measure_eq _ hS.compl] at hS0
  exact (lintegral_eq_zero_iff (h.measurable_leaf _ hS.compl)).1 hS0

/-- every leaf is carried by its fiber -/
theorem leaf_fiber_compl (h : IsFiberDisintegration m π β κ) (b : B) :
    κ b (π ⁻¹' {b})ᶜ = 0 := by
  rw [← preimage_compl]
  exact h.fiber b {b}ᶜ (measurableSet_singleton b).compl (by simp)

/-- almost every nonzero leaf has a point of a conull set in its fiber -/
theorem ae_exists_mem_fiber (h : IsFiberDisintegration m π β κ) {S : Set X}
    (hS : MeasurableSet S) (hS0 : m Sᶜ = 0) : ∀ᵐ b ∂β, κ b ≠ 0 → ∃ p ∈ S, π p = b := by
  filter_upwards [ae_leaf_compl_null h hS hS0] with b hb hne
  by_contra hcon
  push Not at hcon
  apply hne
  have hsub : (univ : Set X) ⊆ Sᶜ ∪ (π ⁻¹' {b})ᶜ := fun p _ => by
    by_cases hp : p ∈ S
    · exact Or.inr (by simpa using hcon p hp)
    · exact Or.inl hp
  rw [← Measure.measure_univ_eq_zero]
  exact measure_mono_null hsub (measure_union_null hb (leaf_fiber_compl h b))

/-- **Pairwise agreement on a conull set gives a constant on almost every leaf.** -/
theorem ae_const_of_pairwise [Nonempty M] (h : IsFiberDisintegration m π β κ) {S : Set X}
    (hS : MeasurableSet S) (hS0 : m Sᶜ = 0) (F : X → M) (rel : M → M → Prop)
    (hpair : ∀ p ∈ S, ∀ p' ∈ S, π p = π p' → rel (F p) (F p')) :
    ∀ᵐ b ∂β, ∃ M₀ : M, ∀ᵐ p ∂κ b, rel M₀ (F p) := by
  filter_upwards [ae_exists_mem_fiber h hS hS0, ae_leaf_compl_null h hS hS0] with b hb hbS
  by_cases hne : κ b = 0
  · exact ⟨Classical.arbitrary M, by simp [hne]⟩
  obtain ⟨p₀, hp₀, hπ⟩ := hb hne
  refine ⟨F p₀, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hbS,
    measure_eq_zero_iff_ae_notMem.1 (leaf_fiber_compl h b)] with p hpS hpb
  have hp : p ∈ S := by simpa using hpS
  have hpb' : π p = b := by simpa using hpb
  exact hpair p₀ hp₀ p hp (hπ.trans hpb'.symm)

omit [MeasurableSingletonClass B] in
/-- **Reading at one point of the conull set transfers to almost every point.** -/
theorem ae_of_reading (h : IsFiberDisintegration m π β κ) {S : Set X}
    (hS0 : m Sᶜ = 0) (F : X → M) (rel : M → M → Prop)
    (hpair : ∀ p ∈ S, ∀ p' ∈ S, π p = π p' → rel (F p) (F p'))
    (rd : B → X) (Q : B → M → Prop) (hQ : ∀ b M₁ M₂, rel M₁ M₂ → Q b M₁ → Q b M₂)
    (hrd : ∀ᵐ b ∂β, κ b ≠ 0 → rd b ∈ S ∧ π (rd b) = b ∧ Q b (F (rd b))) :
    ∀ᵐ p ∂m, Q (π p) (F p) := by
  set Gb : Set B := {b | κ b ≠ 0 → rd b ∈ S ∧ π (rd b) = b ∧ Q b (F (rd b))} with hGb
  set Ab : Set B := (toMeasurable β Gbᶜ)ᶜ with hAb
  have hA : MeasurableSet Ab := (measurableSet_toMeasurable _ _).compl
  have hAsub : Ab ⊆ Gb := fun b hb => by
    by_contra hc
    exact hb (subset_toMeasurable _ _ hc)
  have hAae : ∀ᵐ b ∂β, b ∈ Ab := by
    have h0 : β Gbᶜ = 0 := hrd
    rw [ae_iff]
    have e : {b | ¬ b ∈ Ab} = toMeasurable β Gbᶜ := by
      ext b; simp [hAb]
    rw [e, measure_toMeasurable, h0]
  set Z : Set B := {b | κ b univ = 0} with hZdef
  have hZ : MeasurableSet Z :=
    h.measurable_leaf univ MeasurableSet.univ (measurableSet_singleton 0)
  have hmZ : m (π ⁻¹' Z) = 0 := by
    rw [h.measure_eq _ (h.measurable_proj hZ)]
    have h0 : ∀ b, κ b (π ⁻¹' Z) = 0 := fun b => by
      rw [h.leaf_preimage hZ b]
      by_cases hb : b ∈ Z
      · rw [indicator_of_mem hb]; exact hb
      · rw [indicator_of_notMem hb]
    simp [h0]
  filter_upwards [h.ae_of_ae_base hA hAae, measure_eq_zero_iff_ae_notMem.1 hmZ,
    measure_eq_zero_iff_ae_notMem.1 hS0] with p hpA hpZ hpS
  have hpS' : p ∈ S := by simpa using hpS
  have hne : κ (π p) ≠ 0 := fun h0 => hpZ (by simp [hZdef, h0])
  obtain ⟨h1, h2, h3⟩ := hAsub hpA hne
  exact hQ _ _ _ (hpair _ h1 _ hpS' h2) h3

end Reading

section Transport

variable {Y B : Type*} [MeasurableSpace Y] [MeasurableSpace B]

/-- **Transport of a disintegration** by a measurable map with a measurable left inverse
("At earlier integer times the same identity follows by the linear push-forward on each coset"):
the images of the leaves disintegrate the image measure over the transported labels. -/
theorem disint_map_of_leftInverse {m : Measure Y} {π : Y → B} {β : Measure B}
    {κ : B → Measure Y} (h : IsFiberDisintegration m π β κ) {T T' : Y → Y}
    (hT : Measurable T) (hT' : Measurable T') (hinv : ∀ y, T' (T y) = y) :
    IsFiberDisintegration (m.map T) (π ∘ T') β (fun b => (κ b).map T) where
  measurable_proj := h.measurable_proj.comp hT'
  measurable_leaf E hE := by
    simp_rw [Measure.map_apply hT hE]
    exact h.measurable_leaf _ (hT hE)
  measure_eq E hE := by
    rw [Measure.map_apply hT hE, h.measure_eq _ (hT hE)]
    simp_rw [Measure.map_apply hT hE]
  fiber b A hA hb := by
    rw [Measure.map_apply hT ((h.measurable_proj.comp hT') hA)]
    have e : T ⁻¹' ((π ∘ T') ⁻¹' A) = π ⁻¹' A := by
      ext y; simp [hinv]
    rw [e]
    exact h.fiber b A hA hb

end Transport

section Sign

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- **The sign that increases mass** (Lemma 7.16: "For a connected line the image multiplier is
exponential, by continuity"; "translate by `δ` times the shortest representative of the unit
class, with the sign that increases mass").  If translation along `e` multiplies a nonzero
locally finite measure by positive constants, there are a sign `s = ±1` and a rate `L ≥ 0` with
`θ.map (· + t • (s • e)) = e^{-t L} θ` for every `t`, and `L = |lam|` for the exponent `lam` of
the multiplier along `e`. -/
theorem exists_sign_multiplier (θ : Measure X) [IsLocallyFiniteMeasure θ] (hθ : θ ≠ 0) (e : X)
    (hscal : ∀ t : ℝ, ∃ c : ℝ, 0 < c ∧ θ.map (· + t • e) = ENNReal.ofReal c • θ) :
    ∃ lam s : ℝ, (s = 1 ∨ s = -1) ∧
      (∀ t : ℝ, θ.map (· + t • e) = ENNReal.ofReal (Real.exp (lam * t)) • θ) ∧
      ∀ t : ℝ, θ.map (· + t • (s • e)) = ENNReal.ofReal (Real.exp (-(t * |lam|))) • θ := by
  choose c hc hθc using hscal
  obtain ⟨lam, hlam⟩ := exists_exp_multiplier θ hθ e c hc hθc
  have hexp : ∀ t, θ.map (· + t • e) = ENNReal.ofReal (Real.exp (lam * t)) • θ := fun t => by
    rw [hθc t, hlam t]
  rcases le_or_gt lam 0 with hl | hl
  · refine ⟨lam, 1, Or.inl rfl, hexp, fun t => ?_⟩
    rw [one_smul, hexp t, abs_of_nonpos hl]
    congr 3
    ring
  · refine ⟨lam, -1, Or.inr rfl, hexp, fun t => ?_⟩
    have e1 : (fun x => x + t • ((-1 : ℝ) • e)) = fun x => x + (-t) • e := by
      funext x; rw [smul_smul]; congr 2; ring
    rw [e1, hexp (-t), abs_of_pos hl]
    congr 3
    ring

end Sign

section Fatou

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]

/-- **Tightness of a single label along a subsequence (F1)**.  If `ν = ∫ lab z dν(z)` and a
proper height `F₀` (compact sublevel sets) has `∫ F₀ d(T_j)_*ν ≤ C` for all `j` (the height bound
of Theorem 1.10 for the empty locus, Lemma 2.1), then for `ν`-almost every `z` there is a
subsequence `φ` along which the push-forwards `(T_{φ k})_* (lab z)` are uniformly tight.

Proof (Fatou): `∫ liminf_j ∫ F₀ d(T_j)_*(lab z) dν(z) ≤ liminf_j ∫ F₀ d(T_j)_*ν ≤ C`, so the
`liminf` is finite almost surely; along a subsequence the integrals stay below a finite bound,
and Markov's inequality gives tightness (`isTightMeasureSet_of_lintegral_le`).  Uniform tightness
of a single label for all `j` does not follow (a closed horocycle escapes under `a_{-j}`). -/
theorem ae_subseq_tight_of_bind [T2Space Y] [OpensMeasurableSpace Y] (ν : Measure Y)
    (lab : Y → Measure Y) (hlabm : Measurable lab)
    (hbind : ν = ν.bind lab) (T : ℕ → Y → Y) (hT : ∀ j, Measurable (T j))
    {F₀ : Y → ℝ≥0∞} (hF₀m : Measurable F₀)
    (hcomp : ∀ ℓ : ℝ≥0∞, ℓ ≠ ∞ → IsCompact {x | F₀ x ≤ ℓ})
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hH : ∀ j, ∫⁻ y, F₀ y ∂(ν.map (T j)) ≤ C) :
    ∀ᵐ z ∂ν, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set Y, IsCompact K ∧ ∀ k, lab z {y | T (φ k) y ∉ K} ≤ ε := by
  set g : ℕ → Y → ℝ≥0∞ := fun j z => ∫⁻ y, F₀ (T j y) ∂(lab z) with hg
  have hgm : ∀ j, Measurable (g j) := fun j =>
    (Measure.measurable_lintegral (hF₀m.comp (hT j))).comp hlabm
  have hgint : ∀ j, ∫⁻ z, g j z ∂ν ≤ C := fun j => by
    have h1 := Measure.lintegral_bind (m := ν) (μ := lab) (f := fun y => F₀ (T j y))
      hlabm.aemeasurable (hF₀m.comp (hT j)).aemeasurable
    rw [← hbind] at h1
    rw [hg]
    simp only
    rw [← h1, ← lintegral_map hF₀m (hT j)]
    exact hH j
  have hlim : ∫⁻ z, liminf (fun j => g j z) atTop ∂ν ≤ C :=
    (lintegral_liminf_le hgm).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hgint))
  have hfin : ∀ᵐ z ∂ν, liminf (fun j => g j z) atTop < ∞ :=
    ae_lt_top (Measurable.liminf hgm) (ne_top_of_le_ne_top hC hlim)
  filter_upwards [hfin] with z hz
  set M : ℝ≥0∞ := liminf (fun j => g j z) atTop + 1 with hM
  have hMtop : M ≠ ∞ := ENNReal.add_ne_top.2 ⟨hz.ne, ENNReal.one_ne_top⟩
  have hfreq : ∃ᶠ j in atTop, g j z < M :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right hz.ne one_ne_zero)
  obtain ⟨φ, hφ, hφM⟩ := extraction_of_frequently_atTop hfreq
  refine ⟨φ, hφ, fun ε hε => ?_⟩
  have hT' := BackwardMoments.isTightMeasureSet_of_lintegral_le hF₀m hcomp hMtop
    (Set.range fun k : ℕ => (lab z).map (T (φ k)))
    (by
      rintro _ ⟨k, rfl⟩
      rw [lintegral_map hF₀m (hT (φ k))]
      exact (hφM k).le)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hT'
  obtain ⟨K, hK, hKε⟩ := hT' ε hε
  refine ⟨K, hK, fun k => ?_⟩
  have h := hKε _ ⟨k, rfl⟩
  rwa [Measure.map_apply (hT (φ k)) hK.isClosed.measurableSet.compl] at h

end Fatou

end Cosets

namespace Thm18

open Dynamics Moduli FlatGr RelPlanes Cosets

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace Cover

section RelPlanesAe

open Matrix

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

/-- **The almost sure bounds at one center entering Lemma 5.7 for the relative planes**, at the
late times of a set `Ret` of backward integer times (on the stratum: the returns of the center to a
compact set, "take the almost sure bounds above, simultaneously for rational positive slacks, at
all large integer returns to each compact set", tex 1893–1895; `Ret = univ` is the all-time form).
Classes:
* `hP` (D): `[Ê_i │ y]` has full rank;
* `hext` (Lemma 5.5 and its consequence (3), "The same estimate holds … on compact endpoint
  restrictions in the original norms", tex 1808–1810; "The same exterior estimate applies to the
  preimage of `B` in the entire relative bundle with its harmonic splitting", tex 1849–1852);
* `hF` (Proposition 5.3 (ii), "The backward volume on `F_i` over time `j` is `exp(−jΛ_i+o(j))`");
* `hslope` (the slope estimate in the proof of Proposition 5.3 (iii), tex 1746–1751, almost sure
  form);
* `hy` (G: "The actual row `y` has harmonic norm one and transports backwards to `e^{−l}` times the
  new second row", tex 1868–1869). -/
structure RelPlaneBounds (p : G.Mt) (Ret : Set ℕ) {i : ℕ}
    (E : Matrix (Fin (G.V.N + G.V.r)) (Fin i) ℝ)
    (y : Fin (G.V.N + G.V.r) → ℝ) (Λ Γm Γp : ℝ) : Prop where
  hP : 0 < gramDet (MixedCase.snocCol E y)
  hext : ∀ ε > 0, ∀ᶠ L : ℕ in atTop, L ∈ Ret →
    extNormSq (G.V.N + G.V.r - i) (G.trR (SL2.aSL (-(L : ℝ))) p) ≤
        Real.exp (2 * (Γm + ε) * L) ∧
      extNormSq (G.V.N + G.V.r - (i + 2)) (G.trR (SL2.aSL (-(L : ℝ))) p) ≤
        Real.exp (2 * (Γp + ε) * L)
  hF : ∀ ε > 0, ∀ᶠ L : ℕ in atTop, L ∈ Ret →
    gramDet (G.hL (SL2.aSL (-(L : ℝ)) • p) * G.absPart E) ≤
      Real.exp (2 * (-Λ + ε) * L) * gramDet (G.hL p * G.absPart E)
  hslope : ∀ ε > 0, ∀ᶠ L : ℕ in atTop, L ∈ Ret → ∃ S : Matrix (Fin G.V.r) (Fin G.V.N) ℝ,
    G.hLr (SL2.aSL (-(L : ℝ)) • p) * E =
      grMat S * (G.hL (SL2.aSL (-(L : ℝ)) • p) * G.absPart E) ∧
    ∀ a, (S *ᵥ a) ⬝ᵥ (S *ᵥ a) ≤ Real.exp (2 * ε * L) * (a ⬝ᵥ a)
  hy : ∀ ε > 0, ∀ᶠ L : ℕ in atTop, L ∈ Ret →
    (G.hLr (SL2.aSL (-(L : ℝ)) • p) *ᵥ y) ⬝ᵥ (G.hLr (SL2.aSL (-(L : ℝ)) • p) *ᵥ y) ≤
      Real.exp (2 * (-1 + ε) * L) * ((G.hLr p *ᵥ y) ⬝ᵥ (G.hLr p *ᵥ y))

/-- **Lemma 5.7 for the relative planes, with the bounds at the late times of `Ret`** (tex
1884–1933): `secondRow_relPlanes_eq`, the bounds being read along the returns `l_j` of the chart,
which lie in `Ret` and `Ret'` (G: "At arbitrarily late backward integer returns `l` of `Z` to one
compact set"). -/
theorem relPlanes_eq_of_bounds {p p' : G.Mt} (R : G.RelSecondRowCharts p p') {Ret Ret' : Set ℕ}
    (hRet : ∀ j, R.l j ∈ Ret) (hRet' : ∀ j, R.l j ∈ Ret') {i : ℕ}
    (hiN : i + 2 ≤ G.V.N + G.V.r) (y : Fin (G.V.N + G.V.r) → ℝ)
    (E E' : Matrix (Fin (G.V.N + G.V.r)) (Fin i) ℝ) {Λ Γm Γp : ℝ}
    (hgap : Γm + Γp < 2 * (Λ + 1)) (hb : RelPlaneBounds p Ret E y Λ Γm Γp)
    (hb' : RelPlaneBounds p' Ret' E' y Λ Γm Γp) :
    ∃ c : Matrix (Fin (i + 1)) (Fin (i + 1)) ℝ, IsUnit c.det ∧
      MixedCase.snocCol E' y = MixedCase.snocCol E y * c :=
  secondRow_relPlanes_eq R hiN y E E' hb.hP hb'.hP hgap
    (fun ε hε => (R.tendsto_l.eventually (hb.hext ε hε)).mono fun j hj => hj (hRet j))
    (fun ε hε => (R.tendsto_l.eventually (hb.hF ε hε)).mono fun j hj => hj (hRet j))
    (fun ε hε => (R.tendsto_l.eventually (hb'.hF ε hε)).mono fun j hj => hj (hRet' j))
    (fun ε hε => (R.tendsto_l.eventually (hb.hslope ε hε)).mono fun j hj => hj (hRet j))
    (fun ε hε => (R.tendsto_l.eventually (hb'.hslope ε hε)).mono fun j hj => hj (hRet' j))
    (fun ε hε => (R.tendsto_l.eventually (hb.hy ε hε)).mono fun j hj => hj (hRet j))
    (fun ε hε => (R.tendsto_l.eventually (hb'.hy ε hε)).mono fun j hj => hj (hRet' j))

end RelPlanesAe

end Cover

section CosetsStratum

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- **Tightness of almost every label along a subsequence**: from the height bound of Theorem 1.10
for the empty locus (`hheight`, statement; Lemma 2.1 for properness of the height) and
`ν = ∫ lab z dν` (`eq_bind_of_isLabel`), by Fatou (`ae_subseq_tight_of_bind`). -/
theorem ae_label_subseq_tight (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hlab : IsLabelling ν lab)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) :
    ∀ᵐ z ∂ν, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set (unitAreaLocus A), IsCompact K ∧
        ∀ k, lab z {x | SL2.aSL (-((φ k : ℕ) : ℝ)) • x ∉ K} ≤ ε := by
  have hreg0 := 𝔐.isRegularHeight_height hg hκ
    (Or.inl rfl : (∅ : Set (unitAreaLocus A)) = ∅ ∨ _)
  obtain ⟨C, hC, hCj⟩ := hheight ∅ (Or.inl rfl)
  exact ae_subseq_tight_of_bind ν lab hlab.1 (eq_bind_of_isLabel ν hU lab hlab.2)
    (fun j x => SL2.aSL (-(j : ℝ)) • x) (fun j => measurable_smul_unitArea _)
    hreg0.lsc.measurable (fun ℓ hℓ => (hreg0.compact_sublevel ℓ hℓ).1) hC hCj

end CosetsStratum

end Thm18

end RationalBilliards
