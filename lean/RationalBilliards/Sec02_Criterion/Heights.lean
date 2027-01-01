/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Axioms.External

/-!
# Regularized heights (Section 2.1 of the paper)

For a height function `f` of [EMM15, Proposition 2.13] the paper uses its lower semicontinuous
regularization `f_N(x) = sup_{O ∋ x} inf_{z ∈ O} f(z)` (equation (2.1)).  This file defines the
regularization (`lscReg`) and proves **Lemma 2.1**: the regularized heights are lower
semicontinuous, have compact finite sublevel sets disjoint from `N`, are infinite exactly on `N`,
and satisfy the rotation invariance, the contraction estimate and the local distortion bounds of
[EMM15, Proposition 2.13].

Nothing in this file is assumed: Lemma 2.1 is proved from the statement of
[EMM15, Proposition 2.13] (`SurfaceModel.IsHeight`).
-/

open MeasureTheory Filter Topology Set Real
open scoped Dynamics ENNReal Manifold MatrixGroups

namespace RationalBilliards

open Dynamics Moduli

/-! ### Continuity of the one-parameter subgroups -/

namespace SL2

lemma continuous_aSL : Continuous aSL := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp [a] <;> fun_prop

lemma continuous_rSL : Continuous rSL := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp [r] <;> fun_prop

lemma continuous_uSL : Continuous uSL := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp [u] <;> fun_prop

end SL2

/-! ### The lower semicontinuous regularization -/

section LscReg

variable {Y : Type*} [TopologicalSpace Y]

/-- The **lower semicontinuous regularization** of a `[0, ∞]`-valued function: the lower limit
of `f` at `x`. -/
noncomputable def lscReg (f : Y → ℝ≥0∞) (x : Y) : ℝ≥0∞ := liminf f (𝓝 x)

/-- Equation (2.1) of the paper: `f_N(x) = sup_{O ∋ x} inf_{z ∈ O} f(z)`, the supremum over the
open neighbourhoods `O` of `x`. -/
lemma lscReg_eq_iSup_iInf (f : Y → ℝ≥0∞) (x : Y) :
    lscReg f x = ⨆ (O : Set Y) (_ : x ∈ O ∧ IsOpen O), ⨅ z ∈ O, f z :=
  (nhds_basis_opens x).liminf_eq_iSup_iInf

lemma lscReg_le (f : Y → ℝ≥0∞) (x : Y) : lscReg f x ≤ f x :=
  liminf_le_of_le (h := fun _ hb => hb.self_of_nhds)

lemma le_lscReg_of_eventually {f : Y → ℝ≥0∞} {c : ℝ≥0∞} {x : Y} (h : ∀ᶠ z in 𝓝 x, c ≤ f z) :
    c ≤ lscReg f x :=
  le_liminf_of_le (h := h)

lemma le_lscReg {f : Y → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ z, c ≤ f z) (x : Y) : c ≤ lscReg f x :=
  le_lscReg_of_eventually (Eventually.of_forall h)

lemma lowerSemicontinuous_lscReg (f : Y → ℝ≥0∞) : LowerSemicontinuous (lscReg f) := by
  intro x y hy
  obtain ⟨y', hy1, hy2⟩ := exists_between hy
  have h1 : ∀ᶠ z in 𝓝 x, y' < f z := eventually_lt_of_lt_liminf hy2
  filter_upwards [eventually_eventually_nhds.2 h1] with x' hx'
  exact hy1.trans_le (le_lscReg_of_eventually (hx'.mono fun _ h => h.le))

lemma lscReg_comp_homeomorph (f : Y → ℝ≥0∞) (e : Y ≃ₜ Y) (x : Y) :
    lscReg (f ∘ e) x = lscReg f (e x) := by
  unfold lscReg
  rw [← e.map_nhds_eq x]
  simp only [liminf, Filter.map_map]

lemma lscReg_le_liminf_of_tendsto {f : Y → ℝ≥0∞} {x : Y} {u : ℕ → Y}
    (hu : Tendsto u atTop (𝓝 x)) : lscReg f x ≤ liminf (f ∘ u) atTop := by
  exact liminf_le_liminf_of_le (u := f) hu

lemma le_liminf_of_lowerSemicontinuous {F : Y → ℝ≥0∞} (hF : LowerSemicontinuous F) {x : Y}
    {u : ℕ → Y} (hu : Tendsto u atTop (𝓝 x)) : F x ≤ liminf (F ∘ u) atTop :=
  (lowerSemicontinuousAt_iff_le_liminf.1 (hF x)).trans (lscReg_le_liminf_of_tendsto hu)

/-- The lower limit is attained along a sequence. -/
lemma exists_seq_tendsto_lscReg [FirstCountableTopology Y] (f : Y → ℝ≥0∞) (x : Y) :
    ∃ u : ℕ → Y, Tendsto u atTop (𝓝 x) ∧ Tendsto (f ∘ u) atTop (𝓝 (lscReg f x)) := by
  have h : MapClusterPt (lscReg f x) (𝓝 x) f := MapClusterPt.liminf
  obtain ⟨ψ, h1, h2⟩ := h.exists_seq_tendsto
  exact ⟨ψ, h2, h1⟩

end LscReg

/-! ### Regularization and the `SL(2, ℝ)` action -/

section Action

variable {Y : Type*} [TopologicalSpace Y] [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]
  [FirstCountableTopology Y]

/-- Regularization preserves an upper distortion bound under a group element. -/
theorem lscReg_smul_le {f : Y → ℝ≥0∞} {σ : ℝ≥0∞} (hσ : σ ≠ ∞) {h : SL(2, ℝ)}
    (hh : ∀ x, f (h • x) ≤ σ * f x) (x : Y) : lscReg f (h • x) ≤ σ * lscReg f x := by
  obtain ⟨u, hu, hfu⟩ := exists_seq_tendsto_lscReg f x
  have h1 : Tendsto (fun i => h • u i) atTop (𝓝 (h • x)) :=
    ((continuous_const_smul h).tendsto x).comp hu
  calc lscReg f (h • x) ≤ liminf (f ∘ fun i => h • u i) atTop := lscReg_le_liminf_of_tendsto h1
    _ ≤ liminf (fun i => σ * f (u i)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun i => hh (u i))
    _ = σ * lscReg f x :=
        Tendsto.liminf_eq (((ENNReal.continuous_const_mul hσ).tendsto _).comp hfu)

/-- Regularization preserves a lower distortion bound under a group element. -/
theorem lscReg_le_smul {f : Y → ℝ≥0∞} {σ : ℝ≥0∞} (hσ : σ ≠ ∞) {h : SL(2, ℝ)}
    (hh : ∀ x, f x ≤ σ * f (h • x)) (x : Y) : lscReg f x ≤ σ * lscReg f (h • x) := by
  have key := lscReg_smul_le hσ (h := h⁻¹) (f := f)
    (fun y => by simpa using hh (h⁻¹ • y)) (h • x)
  simpa using key

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The key step of Lemma 2.1: the contraction estimate passes to the regularization, *with its
own value on the right-hand side*.  The proof is the one in the paper: choose `x_i → x` with
`f(x_i) → f_N(x)` and apply lower semicontinuity and Fatou's lemma. -/
theorem circleAvg_lscReg_le {f : Y → ℝ≥0∞} {N : Set Y} (hN : ∀ z ∈ N, f z = ∞) {b : ℝ≥0∞}
    {c t₀ : ℝ} (hc : 0 < c)
    (h : ∀ x : Y, x ∉ N → ∀ t : ℝ, t₀ < t → circleAvg t f x ≤ ENNReal.ofReal c * f x + b)
    (x : Y) (t : ℝ) (ht : t₀ < t) :
    circleAvg t (lscReg f) x ≤ ENNReal.ofReal c * lscReg f x + b := by
  rcases eq_or_ne (lscReg f x) ∞ with hLtop | hLtop
  · rw [hLtop, ENNReal.mul_top (by simpa using hc), top_add]
    exact le_top
  obtain ⟨u, hu, hfu⟩ := exists_seq_tendsto_lscReg f x
  have hev : ∀ᶠ i in atTop, f (u i) < ∞ :=
    hfu.eventually (Iio_mem_nhds (lt_top_iff_ne_top.2 hLtop))
  have h2π : ENNReal.ofReal (2 * π) ≠ 0 := by
    simpa using Real.pi_pos
  have h2π' : ENNReal.ofReal (2 * π) ≠ ∞ := ENNReal.ofReal_ne_top
  have hev2 : ∀ᶠ i in atTop, ∫⁻ θ in Ioc 0 (2 * π), f ((SL2.aSL t * SL2.rSL θ) • u i) ≤
      ENNReal.ofReal (2 * π) * (ENNReal.ofReal c * f (u i) + b) := by
    filter_upwards [hev] with i hi
    have := h (u i) (fun hmem => hi.ne (hN _ hmem)) t ht
    unfold circleAvg at this
    rwa [ENNReal.inv_mul_le_iff h2π h2π'] at this
  have hcont : ∀ y : Y, Continuous fun θ : ℝ => (SL2.aSL t * SL2.rSL θ) • y := fun y =>
    (continuous_const.mul SL2.continuous_rSL).smul continuous_const
  unfold circleAvg
  rw [ENNReal.inv_mul_le_iff h2π h2π']
  calc ∫⁻ θ in Ioc 0 (2 * π), lscReg f ((SL2.aSL t * SL2.rSL θ) • x)
      ≤ ∫⁻ θ in Ioc 0 (2 * π),
          liminf (fun i => lscReg f ((SL2.aSL t * SL2.rSL θ) • u i)) atTop := by
        refine lintegral_mono fun θ => ?_
        exact le_liminf_of_lowerSemicontinuous (lowerSemicontinuous_lscReg f)
          (((continuous_const_smul (SL2.aSL t * SL2.rSL θ)).tendsto x).comp hu)
    _ ≤ liminf (fun i => ∫⁻ θ in Ioc 0 (2 * π),
          lscReg f ((SL2.aSL t * SL2.rSL θ) • u i)) atTop :=
        lintegral_liminf_le fun i =>
          (lowerSemicontinuous_lscReg f).measurable.comp (hcont (u i)).measurable
    _ ≤ liminf (fun i => ENNReal.ofReal (2 * π) * (ENNReal.ofReal c * f (u i) + b)) atTop := by
        refine liminf_le_liminf ?_
        filter_upwards [hev2] with i hi
        exact (lintegral_mono fun θ => lscReg_le f _).trans hi
    _ = ENNReal.ofReal (2 * π) * (ENNReal.ofReal c * lscReg f x + b) := by
        refine Tendsto.liminf_eq ?_
        have hcts : Continuous fun y : ℝ≥0∞ =>
            ENNReal.ofReal (2 * π) * (ENNReal.ofReal c * y + b) :=
          (ENNReal.continuous_const_mul h2π').comp
            ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).add continuous_const)
        exact (hcts.tendsto _).comp hfu

/-- **Lemma 2.1 (Regularized heights), for a function on any space with a continuous action.**  If
`f` has the properties of [EMM15, Proposition 2.13] for the set `N`, its lower semicontinuous
regularization is a regularized height for `N`. -/
theorem isRegularHeight_lscReg {N : Set Y} {f : Y → ℝ≥0∞} (hone_le : ∀ x, 1 ≤ f x)
    (hrot : ∀ (θ : ℝ) (x : Y), f (SL2.rSL θ • x) = f x) (heq_top_iff : ∀ x, f x = ∞ ↔ x ∈ N)
    (hcompact_sublevel : ∀ ℓ : ℝ≥0∞, ℓ ≠ ∞ →
      IsCompact (closure {x | f x ≤ ℓ}) ∧ Disjoint (closure {x | f x ≤ ℓ}) N)
    (hcontraction : ∃ b : ℝ≥0∞, b ≠ ∞ ∧ ∀ c : ℝ, 0 < c → c < 1 → ∃ t₀ : ℝ, 0 < t₀ ∧
      ∀ x : Y, x ∉ N → ∀ t : ℝ, t₀ < t → circleAvg t f x ≤ ENNReal.ofReal c * f x + b)
    (hdistortion : ∃ σ : ℝ≥0∞, 1 < σ ∧ σ ≠ ∞ ∧ ∀ᶠ h : SL(2, ℝ) in 𝓝 1,
      ∀ x : Y, σ⁻¹ * f x ≤ f (h • x) ∧ f (h • x) ≤ σ * f x) : IsRegularHeight N (lscReg f) where
  lsc := lowerSemicontinuous_lscReg f
  one_le := le_lscReg hone_le
  rot θ x := by
    have h := lscReg_comp_homeomorph f (Homeomorph.smul (SL2.rSL θ)) x
    have hfun : f ∘ (Homeomorph.smul (SL2.rSL θ) : Y ≃ₜ Y) = f :=
      funext fun y => hrot θ y
    rw [hfun] at h
    exact h.symm
  eq_top_iff x := by
    constructor
    · intro hx
      by_contra hxN
      have h1 : f x ≠ ∞ := fun h => hxN ((heq_top_iff x).1 h)
      exact h1 (top_le_iff.1 (hx ▸ lscReg_le f x))
    · intro hxN
      refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
      apply le_lscReg_of_eventually
      have hdisj := (hcompact_sublevel r ENNReal.coe_ne_top).2
      have hopen : (closure {z | f z ≤ r})ᶜ ∈ 𝓝 x :=
        isClosed_closure.isOpen_compl.mem_nhds fun hx => hdisj.le_bot ⟨hx, hxN⟩
      filter_upwards [hopen] with z hz
      exact (not_le.1 fun hle => hz (subset_closure hle)).le
  compact_sublevel ℓ hℓ := by
    have hsub : {x | lscReg f x ≤ ℓ} ⊆ closure {x | f x ≤ ℓ + 1} := by
      intro x hx
      by_contra hxc
      have hopen : (closure {z | f z ≤ ℓ + 1})ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hxc
      have h1 : ℓ + 1 ≤ lscReg f x := by
        apply le_lscReg_of_eventually
        filter_upwards [hopen] with z hz
        exact (not_le.1 fun hle => hz (subset_closure hle)).le
      exact (ENNReal.lt_add_right hℓ one_ne_zero).not_ge (h1.trans hx)
    have hℓ1 : ℓ + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hℓ, ENNReal.one_ne_top⟩
    obtain ⟨hcomp, hdisj⟩ := hcompact_sublevel (ℓ + 1) hℓ1
    exact ⟨hcomp.of_isClosed_subset ((lowerSemicontinuous_lscReg f).isClosed_preimage ℓ) hsub,
      hdisj.mono_left hsub⟩
  contraction := by
    obtain ⟨b, hb, hcontr⟩ := hcontraction
    refine ⟨b, hb, fun c hc0 hc1 => ?_⟩
    obtain ⟨t₀, ht₀, h⟩ := hcontr c hc0 hc1
    exact ⟨t₀, ht₀, fun x _ t ht =>
      circleAvg_lscReg_le (fun z hz => (heq_top_iff z).2 hz) hc0 h x t ht⟩
  distortion := by
    obtain ⟨σ, hσ1, hσ, hdist⟩ := hdistortion
    have hσ0 : σ ≠ 0 := (zero_lt_one.trans hσ1).ne'
    refine ⟨σ, hσ1, hσ, ?_⟩
    filter_upwards [hdist] with h hh x
    constructor
    · rw [ENNReal.inv_mul_le_iff hσ0 hσ]
      exact lscReg_le_smul hσ (fun y => (ENNReal.inv_mul_le_iff hσ0 hσ).1 (hh y).1) x
    · exact lscReg_smul_le hσ (fun y => (hh y).2) x

omit [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y] [FirstCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] in
/-- the regularization is bounded where the function is: "`f_M` is bounded on compact subsets of
`H₁(α) ∖ M`" ([EMM15, Proposition 2.13 (a)]) passes to it -/
lemma lscReg_bounded {N : Set Y} {f : Y → ℝ≥0∞} (hf : ∀ K : Set Y, IsCompact K → Disjoint K N →
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x ∈ K, f x ≤ C) (K : Set Y) (hK : IsCompact K) (hKN : Disjoint K N) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x ∈ K, lscReg f x ≤ C := by
  obtain ⟨C, hC, h⟩ := hf K hK hKN
  exact ⟨C, hC, fun x hx => (lscReg_le f x).trans (h x hx)⟩

end Action

/-! ### Lemma 2.1 -/

section Lemma21

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}

/-- **Lemma 2.1 (Regularized heights).**  The lower semicontinuous regularization of a height
function of [EMM15, Proposition 2.13] is lower semicontinuous, with compact finite sublevel sets
disjoint from `N`; it is infinite exactly on `N`, and it satisfies all three estimates of
[EMM15, Proposition 2.13]. -/
theorem SurfaceModel.IsHeight.regularize {N : Set (unitAreaLocus A)} {f : unitAreaLocus A → ℝ≥0∞}
    (hf : 𝔐.IsHeight N f) : IsRegularHeight N (lscReg f) :=
  isRegularHeight_lscReg hf.one_le hf.rot hf.eq_top_iff hf.compact_sublevel hf.contraction
    hf.distortion

/-- **Lemma 2.1 on the stratum of the paper**, whose zeros have no names: the regularization of a
height function of [EMM15, Proposition 2.13] on `H₁(κ)` is a regularized height.  The action of
`SL(2, ℝ)` on the stratum is continuous and the stratum is first countable for every level cover
(`Sat21.continuousSMul_uStr`, `Sat21.isOpenQuotientMap_uproj`). -/
theorem SurfaceModel.IsStratumHeight.regularize [ContinuousSMul SL(2, ℝ) (Sat21.UStr 𝔐)]
    [FirstCountableTopology (Sat21.UStr 𝔐)] {N : Set (Sat21.UStr 𝔐)} {f : Sat21.UStr 𝔐 → ℝ≥0∞}
    (hf : 𝔐.IsStratumHeight N f) : IsRegularHeight N (lscReg f) :=
  isRegularHeight_lscReg hf.one_le hf.rot hf.eq_top_iff hf.compact_sublevel hf.contraction
    hf.distortion

/-- The **regularized height function** `f_N` of the paper, for `N = ∅` or `N` an affine
invariant submanifold of the stratum: the lower semicontinuous regularization (2.1) of a height
function of [EMM15, Proposition 2.13] on the stratum of the paper, whose zeros have no names,
pulled back to the cover (`EMM15.exists_height`, which uses the (G) hypothesis
`SurfaceModel.CoverFacts 𝔐`).

(D) Convention where `f_N` is not defined.  For other sets `N`, or if `𝔐` does not satisfy
`CoverFacts` (so that [EMM15, Proposition 2.13] cannot be pulled back to the cover), the value is
the constant `∞` (`SurfaceModel.height_eq_top`).  With this convention no bound
`∫ f_N dν ≤ C < ∞` holds for a non-zero measure `ν` unless `f_N` is the height of [EMM15]: a
hypothesis that bounds a moment of `f_N` (as in Theorem 1.10, tex 471–480, 880–890) cannot be
satisfied by a height that is not the paper's.  Every theorem that
uses the properties of `f_N` assumes `CoverFacts` and never sees this value. -/
noncomputable def SurfaceModel.heightEMM (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (N : Set (unitAreaLocus A)) : unitAreaLocus A → ℝ≥0∞ :=
  open Classical in
  if hN : (N = ∅ ∨ 𝔐.IsStratumLocus N) ∧ 𝔐.CoverFacts then
    have := hN.2
    RationalBilliards.lscReg (Classical.choose (EMM15.exists_height hg hκ 𝔐 N hN.1))
  else fun _ => ∞

open Classical in
/-- **The height `f_N` of Theorem 1.10**: the regularized height of [EMM15] (`heightEMM`), or the
function that belongs to `N` in the own family of `𝔐` (`SurfaceModel.own`), if it has one.  The
value is the constant `∞` where neither is defined. -/
noncomputable def SurfaceModel.height (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (N : Set (unitAreaLocus A)) : unitAreaLocus A → ℝ≥0∞ :=
  match 𝔐.goodOwn with
  | none => 𝔐.heightEMM hg hκ N
  | some o => if (N = ∅ ∨ N ∈ o.1) ∧ 𝔐.CoverFacts then o.2 N else fun _ => ∞

/-- Where the height of [EMM15] is not available (`𝔐` without `CoverFacts`, or `N` neither empty
nor a locus), `SurfaceModel.height` is the constant `∞`. -/
theorem SurfaceModel.height_eq_top (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    {N : Set (unitAreaLocus A)} (h : ¬ ((N = ∅ ∨ 𝔐.IsLocus N) ∧ 𝔐.CoverFacts)) :
    𝔐.height hg hκ N = fun _ => ∞ := by
  unfold SurfaceModel.height
  rcases ho : 𝔐.goodOwn with _ | o
  · rw [SurfaceModel.isLocus_iff_of_none ho] at h
    simp only [SurfaceModel.heightEMM]
    exact dif_neg h
  · rw [SurfaceModel.isLocus_iff_of_some ho] at h
    exact if_neg h

/-- Lemma 2.1 for the heights `f_N` used in the paper. -/
theorem SurfaceModel.isRegularHeight_height (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) [hcov : 𝔐.CoverFacts] {N : Set (unitAreaLocus A)}
    (hN : N = ∅ ∨ 𝔐.IsLocus N) :
    IsRegularHeight N (𝔐.height hg hκ N) := by
  unfold SurfaceModel.height
  rcases ho : 𝔐.goodOwn with _ | o
  · rw [SurfaceModel.isLocus_iff_of_none ho] at hN
    simp only [SurfaceModel.heightEMM]
    rw [dif_pos ⟨hN, hcov⟩]
    exact (Classical.choose_spec (EMM15.exists_height hg hκ 𝔐 N hN)).regularize
  · rw [SurfaceModel.isLocus_iff_of_some ho] at hN
    simp only
    rw [if_pos ⟨hN, hcov⟩]
    exact (SurfaceModel.ownOK_of_goodOwn ho).height N hN

/-- the height of a locus of the own family -/
theorem SurfaceModel.height_own (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    [hcov : 𝔐.CoverFacts] {o : Set (Set (unitAreaLocus A)) ×
      (Set (unitAreaLocus A) → unitAreaLocus A → ℝ≥0∞)} (ho : 𝔐.goodOwn = some o)
    {N : Set (unitAreaLocus A)} (hN : N = ∅ ∨ N ∈ o.1) : 𝔐.height hg hκ N = o.2 N := by
  unfold SurfaceModel.height
  rw [ho]
  exact if_pos ⟨hN, hcov⟩

end Lemma21

end RationalBilliards
