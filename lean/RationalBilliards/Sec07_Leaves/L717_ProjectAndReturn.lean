/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.L717_PositiveMultiplier

/-!
# Lemma 7.17: the project-and-return maps and the sheets on the paper's objects

The step "The field with `r = 0`, `α = 1`" of the proof of Lemma 7.17 (tex 2781–2799) uses, at late
returns, images of an event of positive mass "in some inner sheet". The data of one sheet
(`ZeroOneSheetE`) and their form for the abstract mass argument (`ZeroOneSheetE.toD`); properness
modulo the deck group (`ProperModDeck`).
-/

open MeasureTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal MatrixGroups CompactlySupported BoundedContinuousFunction

namespace RationalBilliards
namespace Sheets717

section Down

variable {Y : Type*} [TopologicalSpace Y] [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]
  [MeasurableSpace Y] [BorelSpace Y]

theorem exists_open_cesaro_compl_small [T2Space Y] [LocallyCompactSpace Y]
    (η μ : Measure Y) [IsProbabilityMeasure η] [IsFiniteMeasure μ]
    (hgen : ∀ f : Y →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂η) / T) atTop (𝓝 (∫ x, f x ∂μ)))
    {K : Set Y} (hK : IsCompact K) {ε : ℝ} (hε : μ.real Kᶜ < ε) :
    ∃ W : Set Y, IsOpen W ∧ IsCompact (closure W) ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        η.real ((fun x => SL2.aSL (-(j : ℝ)) • x) ⁻¹' Wᶜ) < ε := by
  obtain ⟨U, hUo, hKU, hUc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨f0, hf0K, hf0U, hf01⟩ := exists_continuous_zero_one_of_isCompact hK
    hUo.isClosed_compl (disjoint_compl_right_iff_subset.2 hKU)
  let f : Y →ᵇ ℝ := BoundedContinuousFunction.mkOfBound f0 1 (fun x y => by
    have h1 := hf01 x
    have h2 := hf01 y
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  have hf : ∀ x, f x = f0 x := fun x => rfl
  set W : Set Y := {y | ∃ s ∈ Icc (0 : ℝ) 1, SL2.aSL (-s) • y ∈ U} with hW
  have hWo : IsOpen W := by
    have : W = ⋃ s ∈ Icc (0 : ℝ) 1, (fun y : Y => SL2.aSL (-s) • y) ⁻¹' U := by
      ext y; simp [hW]
    rw [this]
    exact isOpen_biUnion fun s _ => hUo.preimage (continuous_const_smul _)
  have hWc : IsCompact (closure W) := by
    have hcK : IsCompact ((fun q : ℝ × Y => SL2.aSL q.1 • q.2) '' (Icc (0 : ℝ) 1 ×ˢ closure U)) :=
      (isCompact_Icc.prod hUc).image
        ((SL2.continuous_aSL.comp continuous_fst).smul continuous_snd)
    refine hcK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hcK.isClosed)
    rintro y ⟨s, hs, hsU⟩
    refine ⟨(s, SL2.aSL (-s) • y), ⟨hs, subset_closure hsU⟩, ?_⟩
    show SL2.aSL s • SL2.aSL (-s) • y = y
    rw [← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  refine ⟨W, hWo, hWc, ?_⟩
  -- pointwise: off `W` at time `j`, the test function is one on `(j, j+1]`
  have hpt : ∀ (j : ℕ) (x : Y), SL2.aSL (-(j : ℝ)) • x ∉ W →
      ∀ s ∈ Ioc (j : ℝ) (j + 1), f (SL2.aSL (-s) • x) = 1 := by
    intro j x hx s hs
    have hmem : s - j ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hnot : SL2.aSL (-(s - j)) • SL2.aSL (-(j : ℝ)) • x ∉ U := fun h => hx ⟨_, hmem, h⟩
    have he : SL2.aSL (-(s - j)) • SL2.aSL (-(j : ℝ)) • x = SL2.aSL (-s) • x := by
      rw [← mul_smul, SL2.aSL_mul]; congr 2; ring
    rw [he] at hnot
    rw [hf]
    exact hf0U hnot
  have hfm : Measurable fun q : ℝ × Y => f (SL2.aSL (-q.1) • q.2) :=
    (f.continuous.comp ((SL2.continuous_aSL.comp continuous_fst.neg).smul
      continuous_snd)).measurable
  -- one unit of time
  have hstep : ∀ j : ℕ, η.real ((fun x => SL2.aSL (-(j : ℝ)) • x) ⁻¹' Wᶜ) ≤
      ∫ s in (j : ℝ)..(j + 1), BackwardMoments.gφ η f s := by
    intro j
    have hS : MeasurableSet ((fun x : Y => SL2.aSL (-(j : ℝ)) • x) ⁻¹' Wᶜ) :=
      (continuous_const_smul _).measurable hWo.measurableSet.compl
    rw [intervalIntegral.integral_of_le (by linarith)]
    have : IsFiniteMeasure (volume.restrict (Ioc (j : ℝ) (j + 1))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hint : Integrable (Function.uncurry fun (s : ℝ) (x : Y) => f (SL2.aSL (-s) • x))
        ((volume.restrict (Ioc (j : ℝ) (j + 1))).prod η) :=
      Integrable.of_bound (C := ‖f‖) hfm.aestronglyMeasurable
        (Eventually.of_forall fun q => f.norm_coe_le_norm _)
    have hswap := integral_integral_swap hint
    simp only [BackwardMoments.gφ]
    rw [hswap, ← integral_indicator_one hS]
    refine integral_mono (integrable_const (1 : ℝ) |>.indicator hS) ?_ fun x => ?_
    · exact (hint.swap).integral_prod_left
    · by_cases hx : x ∈ (fun x : Y => SL2.aSL (-(j : ℝ)) • x) ⁻¹' Wᶜ
      · rw [indicator_of_mem hx, Pi.one_apply]
        have h1 : ∫ s in Ioc (j : ℝ) (j + 1), f (SL2.aSL (-s) • x) =
            ∫ _s in Ioc (j : ℝ) (j + 1), (1 : ℝ) :=
          setIntegral_congr_fun measurableSet_Ioc fun s hs => hpt j x hx s hs
        rw [h1, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)]
        linarith
      · rw [indicator_of_notMem hx]
        refine setIntegral_nonneg measurableSet_Ioc fun s _ => ?_
        rw [hf]; exact (hf01 _).1
  -- the limit
  have hgφ := BackwardMoments.continuous_gφ η f
  have hlim : Tendsto (fun n : ℕ => (∫ t in (0 : ℝ)..n, BackwardMoments.gφ η f t) / n) atTop
      (𝓝 (∫ x, f x ∂μ)) := (hgen f).comp tendsto_natCast_atTop_atTop
  have hfle : ∫ x, f x ∂μ ≤ μ.real Kᶜ := by
    rw [← integral_indicator_one hK.isClosed.measurableSet.compl]
    refine integral_mono (f.integrable μ) ((integrable_const (1 : ℝ)).indicator
      hK.isClosed.measurableSet.compl) fun x => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_notMem (show x ∉ Kᶜ from fun h => h hx), hf, hf0K hx]; rfl
    · rw [indicator_of_mem hx, Pi.one_apply, hf]; exact (hf01 x).2
  filter_upwards [(hlim.eventually (gt_mem_nhds (hfle.trans_lt hε))),
    eventually_gt_atTop 0] with n hn hn0
  refine lt_of_le_of_lt ?_ hn
  have hsum : ∑ j ∈ Finset.range n, ∫ s in (j : ℝ)..(j + 1), BackwardMoments.gφ η f s =
      ∫ t in (0 : ℝ)..n, BackwardMoments.gφ η f t := by
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun k : ℕ => (k : ℝ)) (f := BackwardMoments.gφ η f) (n := n)
      (fun k _ => hgφ.intervalIntegrable _ _)
    simpa [Nat.cast_succ] using this
  rw [div_eq_inv_mul, ← hsum]
  have hn' : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hstep j) hn'

end Down

section CoverSec

open Dynamics Moduli Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

include hS in
theorem locallyCompact_base : LocallyCompactSpace (unitAreaLocus A) := by
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  exact (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace

variable (G : Cover (g := g) (κ := κ) μ)

/-- A compact exhaustion of the unit-area locus (locally compact, second countable). -/
noncomputable def exh (_G : Cover (g := g) (κ := κ) μ) : CompactExhaustion (unitAreaLocus A) :=
  have := locallyCompact_base (g := g) (κ := κ) (A := A)
  CompactExhaustion.choice _

/-- **(G) Properness of the cover modulo deck transformations** ("properness of the finite
cover", tex 2783): every compact set `K` of the stratum is covered, up to deck changes, by one
compact set of the marked cover.  On the paper's objects: the finite level cover is proper over
the stratum (finite fibres), and `M̃ → M̃/Γ` is a covering map, so a compact set of the finite
cover is covered by finitely many evenly covered open sets with relatively compact sheets. -/
def ProperModDeck : Prop :=
  ∀ K : Set (unitAreaLocus A), IsCompact K → ∃ C : Set G.Mt, IsCompact C ∧
    ∀ p : G.Mt, G.pr p ∈ K → ∃ γ : G.Γ, γ • p ∈ C

/-- an enumeration of the countable deck group -/
noncomputable def enum : ℕ → G.Γ := (exists_surjective_nat G.Γ).choose

theorem enum_surj : Function.Surjective (enum G) := (exists_surjective_nat G.Γ).choose_spec

theorem measurable_deck (γ : G.Γ) : Measurable fun p : G.Mt => γ • p := (G.deck_cont γ).measurable

open Classical in
/-- the level of a point in the exhaustion -/
noncomputable def lev (G : Cover (g := g) (κ := κ) μ) (x : unitAreaLocus A) : ℕ :=
  Nat.find ((exh G).exists_mem x)

theorem measurable_lev : Measurable (lev G) := by
  have := locallyCompact_base (g := g) (κ := κ) (A := A)
  classical
  exact measurable_find _ fun k => ((exh G).isCompact k).isClosed.measurableSet

variable {G}

/-- the compact set of the marked cover over the `n`-th compact of the exhaustion -/
noncomputable def Cl (hP : ProperModDeck G) (n : ℕ) : Set G.Mt :=
  (hP _ ((exh G).isCompact n)).choose

theorem isCompact_Cl (hP : ProperModDeck G) (n : ℕ) : IsCompact (Cl hP n) :=
  (hP _ ((exh G).isCompact n)).choose_spec.1

theorem exists_deck_Cl (hP : ProperModDeck G) (n : ℕ) (p : G.Mt) (hp : G.pr p ∈ (exh G) n) :
    ∃ γ : G.Γ, γ • p ∈ Cl hP n :=
  (hP _ ((exh G).isCompact n)).choose_spec.2 p hp

theorem exists_kSec (hP : ProperModDeck G) (x : unitAreaLocus A) :
    ∃ k, enum G k • G.sec x ∈ Cl hP (lev G x) ∨ x ∉ μ.support := by
  by_cases hx : x ∈ μ.support
  · classical
    have hlev : x ∈ (exh G) (lev G x) := Nat.find_spec ((exh G).exists_mem x)
    obtain ⟨γ, hγ⟩ := exists_deck_Cl hP (lev G x) (G.sec x) (by rw [G.pr_sec x hx]; exact hlev)
    obtain ⟨k, rfl⟩ := enum_surj G γ
    exact ⟨k, Or.inl hγ⟩
  · exact ⟨0, Or.inr hx⟩

open Classical in
/-- **A locally bounded Borel section of `pr`** (built from the given Borel section `sec` by a
measurable choice of deck changes into the compact sets `Cl`). -/
noncomputable def lsec (hP : ProperModDeck G) (x : unitAreaLocus A) : G.Mt :=
  enum G (Nat.find (exists_kSec hP x)) • G.sec x

theorem pr_lsec (hP : ProperModDeck G) {x : unitAreaLocus A} (hx : x ∈ μ.support) :
    G.pr (lsec hP x) = x := by
  rw [lsec, G.pr_deck, G.pr_sec x hx]

theorem measurable_lsec (hP : ProperModDeck G) : Measurable (lsec hP) := by
  classical
  have := locallyCompact_base (g := g) (κ := κ) (A := A)
  refine Measurable.find (f := fun k x => enum G k • G.sec x)
    (fun k => (measurable_deck G _).comp G.sec_meas) (fun k => ?_) (exists_kSec hP)
  rw [ofPred_or]
  refine MeasurableSet.union ?_ (Measure.isClosed_support (μ := μ)).measurableSet.compl
  have : {x : unitAreaLocus A | enum G k • G.sec x ∈ Cl hP (lev G x)} =
      ⋃ n, lev G ⁻¹' {n} ∩ (fun x => enum G k • G.sec x) ⁻¹' Cl hP n := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iUnion fun n => ((measurable_lev G) (measurableSet_singleton n)).inter
    (((measurable_deck G _).comp G.sec_meas) (isCompact_Cl hP n).isClosed.measurableSet)

/-- **Local boundedness** of `lsec`: the section maps a compact set of `M` into a compact set. -/
theorem exists_isCompact_lsec (hP : ProperModDeck G) {K : Set (unitAreaLocus A)}
    (hK : IsCompact K) : ∃ C : Set G.Mt, IsCompact C ∧
      ∀ x ∈ K, x ∈ μ.support → lsec hP x ∈ C := by
  classical
  obtain ⟨N, hN⟩ := (exh G).exists_superset_of_isCompact hK
  refine ⟨⋃ n ∈ Finset.range (N + 1), Cl hP n,
    (Finset.range (N + 1)).isCompact_biUnion fun n _ => isCompact_Cl hP n, fun x hxK hx => ?_⟩
  have hle : lev G x ≤ N := Nat.find_min' ((exh G).exists_mem x) (hN hxK)
  have hmem : lsec hP x ∈ Cl hP (lev G x) := by
    have := Nat.find_spec (exists_kSec hP x)
    exact this.resolve_right (not_not.2 hx)
  exact mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le hle)) hmem

/-! ### The deck label and the project-and-return maps -/

theorem exists_kDeck (hP : ProperModDeck G) (p : G.Mt) :
    ∃ k, enum G k • lsec hP (G.pr p) = p ∨ G.pr p ∉ G.good := by
  by_cases hp : G.pr p ∈ G.good
  · have h1 : G.pr (lsec hP (G.pr p)) = G.pr p := pr_lsec hP hp.2
    obtain ⟨γ, hγ⟩ := G.fiber _ p h1 (by rw [h1]; exact hp.1)
    obtain ⟨k, rfl⟩ := enum_surj G γ
    exact ⟨k, Or.inl hγ⟩
  · exact ⟨0, Or.inr hp⟩

open Classical in
/-- the deck label of a point: the index of the deck change taking the section to it -/
noncomputable def kDeck (hP : ProperModDeck G) (p : G.Mt) : ℕ := Nat.find (exists_kDeck hP p)

theorem measurableSet_good : MeasurableSet G.good :=
  G.measurableSet_Ωs.inter (Measure.isClosed_support (μ := μ)).measurableSet

theorem measurableSet_kDeck_cond (hP : ProperModDeck G) (k : ℕ) :
    MeasurableSet {p : G.Mt | enum G k • lsec hP (G.pr p) = p ∨ G.pr p ∉ G.good} :=
  (measurableSet_eq_fun ((measurable_deck G _).comp ((measurable_lsec hP).comp
    G.pr_cont.measurable)) measurable_id).union
    (G.pr_cont.measurable measurableSet_good.compl)

theorem measurable_kDeck (hP : ProperModDeck G) : Measurable (kDeck hP) := by
  classical
  exact measurable_find (exists_kDeck hP) (measurableSet_kDeck_cond hP)

theorem kDeck_spec (hP : ProperModDeck G) {p : G.Mt} (hp : G.pr p ∈ G.good) :
    enum G (kDeck hP p) • lsec hP (G.pr p) = p := by
  classical
  exact (Nat.find_spec (exists_kDeck hP p)).resolve_right (not_not.2 hp)

theorem deck_unique {γ γ' : G.Γ} {q : G.Mt} (h : γ • q = γ' • q) : γ = γ' := by
  have : (γ'⁻¹ * γ) • q = q := by rw [mul_smul, h, inv_smul_smul]
  have h1 := G.deck_free _ q this
  rw [inv_mul_eq_one] at h1
  exact h1.symm

theorem enum_kDeck_smul (hP : ProperModDeck G) {x : unitAreaLocus A} (hx : x ∈ G.good)
    (γ : G.Γ) : enum G (kDeck hP (γ • lsec hP x)) = γ := by
  have hpr : G.pr (γ • lsec hP x) = x := by rw [G.pr_deck, pr_lsec hP hx.2]
  have h := kDeck_spec hP (p := γ • lsec hP x) (by rw [hpr]; exact hx)
  rw [hpr] at h
  exact deck_unique h

open Classical in
/-- **The project-and-return maps** ("Project and return this image to index zero", tex 2796):
`φ₀ j p = γ(p) • s(a_{-j} pr p)`, where `s = lsec` is the locally bounded Borel section and
`γ(p)` the deck label of `p` (`p = γ(p) • s(pr p)`): project to `M`, apply `a_{-j}`, and lift
back into the same deck translate of the fundamental domain as `p`. -/
noncomputable def projRet (hP : ProperModDeck G) (j : ℕ) (p : G.Mt) : G.Mt :=
  enum G (kDeck hP p) • lsec hP (SL2.aSL (-(j : ℝ)) • G.pr p)

theorem measurable_projRet (hP : ProperModDeck G) (j : ℕ) : Measurable (projRet hP j) := by
  classical
  exact Measurable.find (f := fun k p => enum G k • lsec hP (SL2.aSL (-(j : ℝ)) • G.pr p))
    (fun k => (measurable_deck G _).comp ((measurable_lsec hP).comp
      ((continuous_const_smul _).measurable.comp G.pr_cont.measurable)))
    (measurableSet_kDeck_cond hP) (exists_kDeck hP)

theorem projRet_smul_lsec (hP : ProperModDeck G) (j : ℕ) {x : unitAreaLocus A}
    (hx : x ∈ G.good) (γ : G.Γ) :
    projRet hP j (γ • lsec hP x) = γ • lsec hP (SL2.aSL (-(j : ℝ)) • x) := by
  rw [projRet, enum_kDeck_smul hP hx γ, G.pr_deck, pr_lsec hP hx.2]

/-- over a good point the fibre of `pr` is the deck orbit of the section, met once -/
theorem fiber_inter_eq (hP : ProperModDeck G) {x : unitAreaLocus A} (hx : x ∈ G.good)
    (S : Set G.Mt) :
    G.pr ⁻¹' {x} ∩ S = (fun γ : G.Γ => γ • lsec hP x) '' {γ | γ • lsec hP x ∈ S} := by
  ext p
  constructor
  · rintro ⟨hp, hpS⟩
    have hp' : G.pr p = x := hp
    refine ⟨enum G (kDeck hP p), ?_, ?_⟩ <;>
    · have h := kDeck_spec hP (p := p) (by rw [hp']; exact hx)
      rw [hp'] at h
      simp [h, hpS]
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨by simp [G.pr_deck, pr_lsec hP hx.2], hγ⟩

theorem encard_fiber_inter (hP : ProperModDeck G) {x : unitAreaLocus A} (hx : x ∈ G.good)
    (S : Set G.Mt) :
    (G.pr ⁻¹' {x} ∩ S).encard = {γ : G.Γ | γ • lsec hP x ∈ S}.encard := by
  rw [fiber_inter_eq hP hx S]
  have hinj : Function.Injective fun γ : G.Γ => γ • lsec hP x := fun γ γ' h => deck_unique h
  exact hinj.encard_image _

theorem lift_pr_bad (η : Measure (unitAreaLocus A)) (hgood : ∀ᵐ x ∂η, x ∈ G.good) :
    G.lift η (G.pr ⁻¹' G.goodᶜ) = 0 := by
  rw [G.lift_apply _ _ (G.pr_cont.measurable measurableSet_good.compl)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hgood] with x hx
  have : G.pr ⁻¹' {x} ∩ (G.pr ⁻¹' G.good)ᶜ = ∅ := by
    ext p; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_compl_iff,
      mem_empty_iff_false, iff_false, not_and, not_not]
    intro hp; rw [hp]; exact hx
  simp [this]

/-- **One deck label carries at most the mass of the projected event.** -/
theorem lift_kDeck_le (hP : ProperModDeck G) (η : Measure (unitAreaLocus A))
    (hgood : ∀ᵐ x ∂η, x ∈ G.good) (k : ℕ) {S : Set (unitAreaLocus A)} (hS : MeasurableSet S) :
    G.lift η (kDeck hP ⁻¹' {k} ∩ G.pr ⁻¹' S) ≤ η S := by
  rw [G.lift_apply _ _ (((measurable_kDeck hP) (measurableSet_singleton k)).inter
    (G.pr_cont.measurable hS)), ← lintegral_indicator_one hS]
  refine lintegral_mono_ae ?_
  filter_upwards [hgood] with x hx
  rw [encard_fiber_inter hP hx]
  by_cases hxS : x ∈ S
  · rw [indicator_of_mem hxS, Pi.one_apply]
    have h : {γ : G.Γ | γ • lsec hP x ∈ kDeck hP ⁻¹' {k} ∩ G.pr ⁻¹' S}.encard ≤ 1 := by
      refine encard_le_one_iff.2 fun a b ha hb => ?_
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff] at ha hb
      rw [← enum_kDeck_smul hP hx a, ← enum_kDeck_smul hP hx b, ha.1, hb.1]
    exact_mod_cast h
  · have : {γ : G.Γ | γ • lsec hP x ∈ kDeck hP ⁻¹' {k} ∩ G.pr ⁻¹' S} = ∅ := by
      ext γ
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false,
        not_and]
      intro _
      rw [G.pr_deck, pr_lsec hP hx.2]
      exact hxS
    rw [this, encard_empty]
    exact zero_le

/-! ### The counting lift under the project-and-return maps -/

/-- **The project-and-return maps push the lift of `η` to the counting lift of `(a_{-j})_* η`**
(the measure `η̃_j` of tex 2667): `(lift η).map (φ₀ j) = lift ((a_{-j})_* η)`.  So the masses
of the sheets of `φ₀` are those of the paper's `η̃_j` (`lift_apply` of the sheets). -/
theorem map_projRet (hP : ProperModDeck G) (η : Measure (unitAreaLocus A))
    (hgood : ∀ᵐ x ∂η, x ∈ G.good) (j : ℕ) :
    (G.lift η).map (projRet hP j) = G.lift (η.map fun x => SL2.aSL (-(j : ℝ)) • x) := by
  set h : SL(2, ℝ) := SL2.aSL (-(j : ℝ)) with hh
  let e : unitAreaLocus A ≃ᵐ unitAreaLocus A :=
    { toEquiv := MulAction.toPerm h
      measurable_toFun := (continuous_const_smul h).measurable
      measurable_invFun := (continuous_const_smul h⁻¹).measurable }
  have he : (η.map fun x => h • x) = η.map e := rfl
  ext U hU
  rw [Measure.map_apply (measurable_projRet hP j) hU,
    G.lift_apply _ _ (measurable_projRet hP j hU), G.lift_apply _ _ hU, he,
    lintegral_map_equiv]
  refine lintegral_congr_ae ?_
  filter_upwards [hgood] with x hx
  have hx' : h • x ∈ G.good := (G.smul_mem_good_iff h x).2 hx
  change ((G.pr ⁻¹' {x} ∩ projRet hP j ⁻¹' U).encard : ℝ≥0∞) =
    ((G.pr ⁻¹' {h • x} ∩ U).encard : ℝ≥0∞)
  rw [encard_fiber_inter hP hx, encard_fiber_inter hP hx']
  congr 2
  ext γ
  simp only [mem_ofPred_eq, mem_preimage, projRet_smul_lsec hP j hx γ, hh]

/-- **A sheet on which `pr` is injective carries at most the total mass downstairs**: for the
counting lift, `lift ν U ≤ ν(M)` (each fibre meets `U` at most once). -/
theorem lift_le_of_injOn (ν : Measure (unitAreaLocus A)) {U : Set G.Mt} (hU : MeasurableSet U)
    (hinj : InjOn G.pr U) : G.lift ν U ≤ ν univ := by
  rw [G.lift_apply _ _ hU, ← lintegral_one]
  refine lintegral_mono fun x => ?_
  have h : (G.pr ⁻¹' {x} ∩ U).encard ≤ 1 :=
    encard_le_one_iff.2 fun a b ha hb => hinj ha.2 hb.2 (ha.1.trans hb.1.symm)
  show ((G.pr ⁻¹' {x} ∩ U).encard : ℝ≥0∞) ≤ 1
  exact_mod_cast h

/-! ### Late returns of the project-and-return maps (Corollary 4.5 downstairs) -/

include G in
/-- tightness of a finite measure on the stratum -/
theorem exists_isCompact_compl_lt (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) : ∃ K : Set (unitAreaLocus A), IsCompact K ∧ ν.real Kᶜ < δ := by
  have := locallyCompact_base (g := g) (κ := κ) (A := A)
  have h := tendsto_measure_iInter_atTop (μ := ν) (s := fun n : ℕ => ((exh G) n)ᶜ)
    (fun n => ((exh G).isCompact n).isClosed.measurableSet.compl.nullMeasurableSet)
    (fun n n' hnn' => compl_subset_compl.2 ((exh G).subset hnn')) ⟨0, measure_ne_top _ _⟩
  have h0 : ⋂ n : ℕ, ((exh G) n)ᶜ = ∅ := by
    rw [← compl_iUnion, (exh G).iUnion_eq, compl_univ]
  rw [h0, measure_empty] at h
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))).exists
  exact ⟨(exh G) n, (exh G).isCompact n, ENNReal.toReal_lt_of_lt_ofReal hn⟩

/-- **Late returns of the project-and-return maps** (`hret0`, derived): "By the projected backward
averages of `η` and properness of the finite cover, any event of positive mass at index zero has
images with mass bounded below in some inner sheet along a subsequence of late returns" (tex
2781–2784), in the localized form `In717Repair.ReturnsL`.  Inputs: Corollary 4.5 in the
continuous-time form `hgen`, `η`-almost every point single-branch (Lemma 7.2 / label facts),
properness modulo deck (G, `ProperModDeck`).  Proof: an event of finite mass lies, up to `ε/3`, in
finitely many deck translates of the fundamental domain of `lsec`; downstairs the Cesàro averages
of `(a_{-j})_* η` give small mass to the complement of an open relatively compact set `W`
(`exists_open_cesaro_compl_small`); the deck translates of `lsec (closure W)` are a compact set of
the cover. -/
theorem returnsL_projRet (hP : ProperModDeck G) (η : Measure (unitAreaLocus A))
    [IsProbabilityMeasure η] [IsFiniteMeasure μ] (hgood : ∀ᵐ x ∂η, x ∈ G.good)
    (hgen : ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂η) / T) atTop (𝓝 (∫ x, f x ∂μ))) :
    In717Repair.ReturnsL (G.lift η) (projRet hP) := by
  have := locallyCompact_base (g := g) (κ := κ) (A := A)
  intro E hE hEt ε hε
  set mL := G.lift η with hmL
  -- finitely many deck labels carry all but `ε/3` of the event
  have hT : Tendsto (fun N : ℕ => mL (E ∩ kDeck hP ⁻¹' Ici N)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := mL)
      (s := fun N : ℕ => E ∩ kDeck hP ⁻¹' Ici N)
      (fun N => (hE.inter (measurable_kDeck hP measurableSet_Ici)).nullMeasurableSet)
      (fun N N' hNN' => inter_subset_inter_right _ (preimage_mono (Ici_subset_Ici.2 hNN')))
      ⟨0, ne_top_of_le_ne_top hEt (measure_mono inter_subset_left)⟩
    have h0 : ⋂ N : ℕ, E ∩ kDeck hP ⁻¹' Ici N = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
      have := (mem_iInter.1 hp (kDeck hP p + 1)).2
      simp only [mem_preimage, mem_Ici] at this
      omega
    rwa [h0, measure_empty] at h
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨N, hN⟩ := (hT.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε3))).exists
  have hNr : (mL (E ∩ kDeck hP ⁻¹' Ici N)).toReal < ε / 3 := ENNReal.toReal_lt_of_lt_ofReal hN
  set δ : ℝ := ε / (3 * (N + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨K, hK, hKμ⟩ := exists_isCompact_compl_lt (G := G) μ hδ0
  obtain ⟨W, hWo, hWc, hWev⟩ := exists_open_cesaro_compl_small η μ hgen hK hKμ
  obtain ⟨C0, hC0, hC0m⟩ := exists_isCompact_lsec hP hWc
  set C : Set G.Mt := ⋃ k ∈ Finset.range N, (fun p => enum G k • p) '' C0 with hC
  have hCc : IsCompact C :=
    (Finset.range N).isCompact_biUnion fun k _ => hC0.image (G.deck_cont _)
  refine ⟨C, hCc, ?_⟩
  -- one time `j`
  have hj : ∀ j : ℕ, (mL E).toReal ≤ (mL (E ∩ projRet hP j ⁻¹' C)).toReal + ε / 3 +
      N * η.real ((fun x => SL2.aSL (-(j : ℝ)) • x) ⁻¹' Wᶜ) := by
    intro j
    set S : Set (unitAreaLocus A) := (fun x => SL2.aSL (-(j : ℝ)) • x) ⁻¹' Wᶜ with hSdef
    have hSm : MeasurableSet S := (continuous_const_smul _).measurable hWo.measurableSet.compl
    have hsub : E ⊆ ((E ∩ projRet hP j ⁻¹' C) ∪ G.pr ⁻¹' G.goodᶜ ∪
        (E ∩ kDeck hP ⁻¹' Ici N)) ∪ ⋃ k ∈ Finset.range N, (kDeck hP ⁻¹' {k} ∩ G.pr ⁻¹' S) := by
      intro p hp
      by_cases hg : G.pr p ∈ G.good
      · by_cases hk : N ≤ kDeck hP p
        · exact Or.inl (Or.inr ⟨hp, hk⟩)
        · have hk' : kDeck hP p ∈ Finset.range N := Finset.mem_range.2 (not_le.1 hk)
          by_cases hW : SL2.aSL (-(j : ℝ)) • G.pr p ∈ W
          · refine Or.inl (Or.inl (Or.inl ⟨hp, ?_⟩))
            have hgs : SL2.aSL (-(j : ℝ)) • G.pr p ∈ G.good :=
              (G.smul_mem_good_iff _ _).2 hg
            exact mem_biUnion hk' ⟨_, hC0m _ (subset_closure hW) hgs.2, rfl⟩
          · exact Or.inr (mem_biUnion hk' ⟨rfl, hW⟩)
      · exact Or.inl (Or.inl (Or.inr hg))
    have hle : mL E ≤ mL (E ∩ projRet hP j ⁻¹' C) + mL (E ∩ kDeck hP ⁻¹' Ici N) +
        N * η S := by
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      refine add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
        ?_) le_rfl)) ((measure_biUnion_finset_le _ _).trans ?_)
      · rw [hmL, lift_pr_bad η hgood, add_zero]
      · refine (Finset.sum_le_sum fun k _ => lift_kDeck_le hP η hgood k hSm).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hf1 : mL (E ∩ projRet hP j ⁻¹' C) ≠ ∞ :=
      ne_top_of_le_ne_top hEt (measure_mono inter_subset_left)
    have hf2 : mL (E ∩ kDeck hP ⁻¹' Ici N) ≠ ∞ :=
      ne_top_of_le_ne_top hEt (measure_mono inter_subset_left)
    have hf3 : (N : ℝ≥0∞) * η S ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top N)
      (measure_ne_top _ _)
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hf1, hf2⟩, hf3⟩)
      hle
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hf1, hf2⟩) hf3, ENNReal.toReal_add hf1 hf2,
      ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
    have : η.real S = (η S).toReal := rfl
    rw [this]
    linarith
  filter_upwards [hWev, eventually_gt_atTop 0] with n hn hn0
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  set Av : ℝ := (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (mL (E ∩ projRet hP j ⁻¹' C)).toReal
    with hAv
  set Ac : ℝ := (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
    η.real ((fun x => SL2.aSL (-(j : ℝ)) • x) ⁻¹' Wᶜ) with hAc
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) => hj j
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hmain : (mL E).toReal ≤ Av + ε / 3 + N * Ac := by
    have h2 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg n))
    rw [inv_mul_cancel_left₀ hn', mul_add, mul_add, inv_mul_cancel_left₀ hn',
      mul_left_comm] at h2
    rw [hAv, hAc]
    linarith
  have hNAc : (N : ℝ) * Ac ≤ ε / 3 := by
    have h3 : (N : ℝ) * Ac ≤ N * δ := mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg N)
    have h4 : (N : ℝ) * δ ≤ ε / 3 := by
      rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  linarith

/-! ### The sheets of the paper's objects: `Z₀ = M̃`, `ρ₀ k = η̃_k`, return maps -/

variable (G) in
/-- the measures `η̃_k`: counting lift of `(a_{-k})_* η` (tex 2667) -/
noncomputable def rhoLift (η : Measure (unitAreaLocus A)) (k : ℤ) : Measure G.Mt :=
  G.lift (η.map fun x => SL2.aSL (-(k : ℝ)) • x)

/-- **The return maps from index `j` to index zero** ("Project and return this image to index
zero", tex 2796): `q j z = γ(z) • s(a_j pr z)`. -/
noncomputable def retBack (hP : ProperModDeck G) (j : ℕ) (z : G.Mt) : G.Mt :=
  enum G (kDeck hP z) • lsec hP (SL2.aSL (j : ℝ) • G.pr z)

variable (G) in
/-- **The projected endpoints at index zero**: `qd j z = a_j pr z` (on the stratum). -/
noncomputable def qdRet (j : ℕ) (z : G.Mt) : unitAreaLocus A := SL2.aSL (j : ℝ) • G.pr z

theorem measurable_retBack (hP : ProperModDeck G) (j : ℕ) : Measurable (retBack hP j) := by
  classical
  exact Measurable.find (f := fun k p => enum G k • lsec hP (SL2.aSL (j : ℝ) • G.pr p))
    (fun k => (measurable_deck G _).comp ((measurable_lsec hP).comp
      ((continuous_const_smul _).measurable.comp G.pr_cont.measurable)))
    (measurableSet_kDeck_cond hP) (exists_kDeck hP)

theorem retBack_projRet (hP : ProperModDeck G) (j : ℕ) {p : G.Mt} (hp : G.pr p ∈ G.good) :
    retBack hP j (projRet hP j p) = p := by
  have hsp := kDeck_spec hP hp
  set γ := enum G (kDeck hP p)
  set x := G.pr p
  have hy : SL2.aSL (-(j : ℝ)) • x ∈ G.good := (G.smul_mem_good_iff _ _).2 hp
  conv_lhs => rw [← hsp]
  rw [projRet_smul_lsec hP j hp γ, retBack, enum_kDeck_smul hP hy γ, G.pr_deck,
    pr_lsec hP hy.2, ← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul, hsp]

theorem rhoLift_natCast (η : Measure (unitAreaLocus A)) (j : ℕ) :
    rhoLift G η (j : ℤ) = G.lift (η.map fun x => SL2.aSL (-(j : ℝ)) • x) := by
  simp only [rhoLift, Int.cast_natCast]

/-- **Field `lift_apply` of the sheets, derived**: `η̃_j (I ∩ q_j⁻¹ E) = lift η (E ∩ φ₀_j⁻¹ I)`
for all measurable `E, I`. -/
theorem rhoLift_inter_retBack (hP : ProperModDeck G) (η : Measure (unitAreaLocus A))
    (hgood : ∀ᵐ x ∂η, x ∈ G.good) (j : ℕ) {E U : Set G.Mt} (hE : MeasurableSet E)
    (hU : MeasurableSet U) :
    rhoLift G η (j : ℤ) (U ∩ retBack hP j ⁻¹' E) = G.lift η (E ∩ projRet hP j ⁻¹' U) := by
  have hV : MeasurableSet (U ∩ retBack hP j ⁻¹' E) := hU.inter (measurable_retBack hP j hE)
  rw [rhoLift_natCast, ← map_projRet hP η hgood j, Measure.map_apply (measurable_projRet hP j) hV]
  refine measure_congr ?_
  have hbad := measure_eq_zero_iff_ae_notMem.1 (lift_pr_bad (G := G) η hgood)
  filter_upwards [hbad] with p hp
  have hp' : G.pr p ∈ G.good := not_not.1 hp
  simp only [mem_preimage, mem_inter_iff, retBack_projRet hP j hp']
  exact and_comm

theorem lift_inter_le_indicator (ν : Measure (unitAreaLocus A)) {O : Set G.Mt}
    (hinj : InjOn G.pr O) {S : Set (unitAreaLocus A)} (hS : MeasurableSet S)
    (hOm : MeasurableSet O) :
    G.lift ν (O ∩ G.pr ⁻¹' S) ≤ ν S := by
  rw [G.lift_apply _ _ (hOm.inter (G.pr_cont.measurable hS)), ← lintegral_indicator_one hS]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy, Pi.one_apply]
    have h : (G.pr ⁻¹' {y} ∩ (O ∩ G.pr ⁻¹' S)).encard ≤ 1 :=
      encard_le_one_iff.2 fun a b ha hb => hinj ha.2.1 hb.2.1 (ha.1.trans hb.1.symm)
    show ((G.pr ⁻¹' {y} ∩ (O ∩ G.pr ⁻¹' S)).encard : ℝ≥0∞) ≤ 1
    exact_mod_cast h
  · have : G.pr ⁻¹' {y} ∩ (O ∩ G.pr ⁻¹' S) = ∅ := by
      ext p
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
        iff_false, not_and]
      intro hp _ hpS
      exact hy (hp ▸ hpS)
    rw [this, encard_empty, indicator_of_notMem hy]
    rfl

/-- **Field `O_le` of the sheets, derived**: on an injective sheet `η̃_k (O) ≤ 1`. -/
theorem rhoLift_le_one (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η] (k : ℤ)
    {O : Set G.Mt} (hO : MeasurableSet O) (hinj : InjOn G.pr O) : rhoLift G η k O ≤ 1 := by
  refine (lift_le_of_injOn _ hO hinj).trans ?_
  rw [Measure.map_apply (continuous_const_smul _).measurable MeasurableSet.univ]
  simp

/-- **Field `proj_d` of the sheets, derived**: on an injective sheet `O`, for every (not
necessarily measurable) `F ⊆ O`, `η̃_j (F) ≤ η (qd_j F)` ("It projects injectively from the
sheet, and the diagonal map is bijective", tex 2795–2796). -/
theorem rhoLift_le_image (η : Measure (unitAreaLocus A)) (j : ℕ) {O F : Set G.Mt}
    (hO : MeasurableSet O) (hinj : InjOn G.pr O) (hF : F ⊆ O) :
    rhoLift G η (j : ℤ) F ≤ η (qdRet G j '' F) := by
  set h : SL(2, ℝ) := SL2.aSL (-(j : ℝ)) with hh
  let e : unitAreaLocus A ≃ᵐ unitAreaLocus A :=
    { toEquiv := MulAction.toPerm h
      measurable_toFun := (continuous_const_smul h).measurable
      measurable_invFun := (continuous_const_smul h⁻¹).measurable }
  have he : (η.map fun x => h • x) = η.map e := rfl
  have himg : qdRet G j '' F = e ⁻¹' (G.pr '' F) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p, hp, ?_⟩
      show G.pr p = h • SL2.aSL (j : ℝ) • G.pr p
      rw [hh, ← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
    · rintro ⟨p, hp, hpx⟩
      refine ⟨p, hp, ?_⟩
      have hpx' : G.pr p = h • x := hpx
      show SL2.aSL (j : ℝ) • G.pr p = x
      rw [hpx', hh, ← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  rw [rhoLift_natCast, ← hh, he, himg, ← MeasurableEquiv.map_apply e]
  set ν := η.map e
  set T := toMeasurable ν (G.pr '' F)
  calc G.lift ν F ≤ G.lift ν (O ∩ G.pr ⁻¹' T) :=
        measure_mono fun p hp => ⟨hF hp, subset_toMeasurable _ _ ⟨p, hp, rfl⟩⟩
    _ ≤ ν T := lift_inter_le_indicator ν hinj (measurableSet_toMeasurable _ _) hO
    _ = ν (G.pr '' F) := measure_toMeasurable _

/-- **The sheet data of the step "The field with `r = 0`, `α = 1`" on the paper's objects**
(`In717Repair.ZeroOneSheetD` with `Z₀ = M̃`, `φ₀ = projRet`, `ρ₀ k = η̃_k`, `q₀ = retBack`,
`qd₀ = qdRet` fixed): the fields `U`, `lift_apply`, `O_le`, `proj_d` are derived (`toD`) from the
injectivity of `pr` on the outer sheet `O` ("the enlarged injective sheet", tex 2788; "It projects
injectively from the sheet", tex 2795). The other fields are those of `ZeroOneSheetD`: the margin,
`PLm` = (7.10), `PLξ`, `chi_eq` ((7.7)/(7.10)), `ne_of`, `ne_d`, `zeta_le`, `xi_le`, `xi0_d` (§7.5,
(7.9)). -/
structure ZeroOneSheetE (hP : ProperModDeck G) (η : Measure (unitAreaLocus A))
    (P : ℤ → G.Mt → G.Mt) (ξ ζn : ℕ → G.Mt → ℝ) (ξ0 ζ0n : G.Mt → ℝ)
    (ξ0d : unitAreaLocus A → ℝ) (e : ℕ → G.Mt → ℝ) (χ χ0 : G.Mt → ℝ) where
  I : Set G.Mt
  O : Set G.Mt
  measurableSet_I : MeasurableSet I
  measurableSet_O : MeasurableSet O
  I_subset_O : I ⊆ O
  injOn_O : InjOn G.pr O
  δ : ℝ
  δ_pos : 0 < δ
  margin : ∀ (L : ℤ) (j : ℕ), ∀ x ∈ I,
    |RationalBilliards.fInt 1 L| * |ξ j x| + |RationalBilliards.fInt 0 L| * ζn j x < δ → P L x ∈ O
  PLm : ∀ (L : ℤ) (j : ℕ) (E : Set G.Mt), MeasurableSet E → E ⊆ I →
    rhoLift G η j (P L '' E) = ∫⁻ x in E, ENNReal.ofReal (Real.exp (χ x * L)) ∂(rhoLift G η j)
  chi_eq : ∀ j : ℕ, ∀ x ∈ I, χ x = χ0 (retBack hP j x)
  PLξ : ∀ (L : ℤ) (j : ℕ), ∀ x ∈ I, ξ j (P L x) = Real.exp L * ξ j x
  ne_of : ∀ j : ℕ, ∀ x ∈ I, ξ0 (retBack hP j x) ≠ 0 → ξ j x ≠ 0
  ne_d : ∀ j : ℕ, ∀ x ∈ O, ξ j x ≠ 0 → ξ0d (qdRet G j x) ≠ 0
  zeta_le : ∀ j : ℕ, ∀ x ∈ I, ζn j x ≤ Real.exp (-(j : ℝ)) * ζ0n (retBack hP j x)
  xi_le : ∀ j, ∀ x ∈ I, |ξ j x| ≤ e j (retBack hP j x)
  xi0_d : ∀ K : Set (unitAreaLocus A), IsCompact K → ∃ C : ℝ, ∀ j : ℕ, ∀ x ∈ O,
    qdRet G j x ∈ K → |ξ0d (qdRet G j x)| ≤ C * Real.exp (2 * j) * |ξ j x|

/-- **`ZeroOneSheetD` from `ZeroOneSheetE`**: `U = I`, and `lift_apply`, `O_le`, `proj_d`
derived (`rhoLift_inter_retBack`, `rhoLift_le_one`, `rhoLift_le_image`). -/
noncomputable def ZeroOneSheetE.toD {hP : ProperModDeck G} {η : Measure (unitAreaLocus A)}
    [IsProbabilityMeasure η] (hgood : ∀ᵐ x ∂η, x ∈ G.good) {P : ℤ → G.Mt → G.Mt}
    {ξ ζn : ℕ → G.Mt → ℝ} {ξ0 ζ0n : G.Mt → ℝ} {ξ0d : unitAreaLocus A → ℝ}
    {e : ℕ → G.Mt → ℝ} {χ χ0 : G.Mt → ℝ} (S : ZeroOneSheetE hP η P ξ ζn ξ0 ζ0n ξ0d e χ χ0) :
    In717Repair.ZeroOneSheetD (G.lift η) η (projRet hP) (rhoLift G η) (retBack hP)
      (qdRet G) P ξ ζn ξ0 ζ0n ξ0d e χ χ0 where
  U := S.I
  I := S.I
  O := S.O
  measurableSet_I := S.measurableSet_I
  I_subset_O := S.I_subset_O
  lift_apply j _ hE := rhoLift_inter_retBack hP η hgood j hE S.measurableSet_I
  O_le k := rhoLift_le_one η k S.measurableSet_O S.injOn_O
  δ := S.δ
  δ_pos := S.δ_pos
  margin := S.margin
  PLm := S.PLm
  chi_eq := S.chi_eq
  PLξ := S.PLξ
  ne_of := S.ne_of
  ne_d := S.ne_d
  zeta_le := S.zeta_le
  xi_le := S.xi_le
  proj_d j _ hF := rhoLift_le_image η j S.measurableSet_O S.injOn_O hF
  xi0_d := S.xi0_d

end CoverSec

end Sheets717

end RationalBilliards
