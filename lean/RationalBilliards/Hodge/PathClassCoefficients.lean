/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.ExactForms
import RationalBilliards.Hodge.IntegrableOnPaths

/-!
# The class of a relative path in the basis of a period chart

Paper, tex 753–757, 768–772, 1645–1649.  `C : PCh 𝔐 x` is a period chart of the class of strata,
with its paths `γ k` (`Sec13.PCh`).  With closed forms `θ k` dual to the `γ k` (`Sec13.exists_dual`)
the coordinates of the class of a relative path `δ` are the integrals of the `θ k` along `δ`:

* `coef`: `∫_δ ω = ∑ₖ (∫_δ θ k) (∫_{γ k} ω)` for every closed form `ω` that is integrable along `δ`;
* `PCh.co`, `PCh.per'`: the period of `δ` is the linear function `co δ` of the period coordinates;
* `PCh.kp`, `PCh.bd`: the coboundary of a function on the zeros, and its value `f j - f i` on a path
  from `i` to `j`;
* `PCh.inj'`: a relative class that is zero on every relative path is zero.

Everything is proved from the class of strata; the paths are those of `Sat11Top.IsRelPath` (arcs
between zeros and their images under affine homeomorphisms).
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups Matrix

namespace RationalBilliards
namespace Sat19Com

open Sec13 Sat11Top Sat12Com Cx Sat13

set_option linter.unusedSectionVars false

section Paths

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {η ω : FF S₀} {i j : Fin m} {δ : ℝ → S₀}

lemma continuousAt_fv (h : IsCl η) {t : ℝ} (hδ : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ t) :
    ContinuousAt (fv η δ) t := by
  obtain ⟨f, hf, hfp⟩ := h (δ t)
  have h1 : ContDiffAt ℝ 1 (fun s => f (δ s)) t := contMDiffAt_iff_contDiffAt.1 (hf.comp t hδ)
  have h2 : ContinuousAt (deriv fun s => f (δ s)) t :=
    (h1.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  refine h2.congr ?_
  filter_upwards [hδ.continuousAt.eventually hfp,
      (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hδ] with s hs h3
  exact (hasDerivAt_fv hs (h3.mdifferentiableAt one_ne_zero)).deriv

/-- a closed form that vanishes near the marked points is integrable along a relative path -/
lemma int_vf (h : η ∈ VF p₀) (hδ : IsRelPath p₀ κ i j δ) :
    IntervalIntegrable (fv η δ) volume 0 1 := by
  have h0 : ∀ t k, δ t = p₀ k → ContinuousAt (fv η δ) t := fun t k hk => by
    have h1 : ∀ᶠ s in 𝓝 t, fv η δ s = 0 := by
      have h2 := (hδ.continuous.continuousAt (x := t)).eventually (by rw [hk]; exact h.2 k)
      filter_upwards [h2] with s hs
      rw [fv, hs]; rfl
    exact continuousAt_const.congr (h1.mono fun s hs => hs.symm)
  refine ContinuousOn.intervalIntegrable fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  refine ContinuousAt.continuousWithinAt ?_
  rcases eq_or_lt_of_le ht.1 with h1 | h1
  · exact h0 t i (by rw [← h1]; exact hδ.left)
  rcases eq_or_lt_of_le ht.2 with h2 | h2
  · exact h0 t j (by rw [h2]; exact hδ.right)
  exact continuousAt_fv h.1 (hδ.contMDiffAt t ⟨h1, h2⟩)

/-- the form of a structure is integrable along a relative path -/
lemma int_cv (q : TranslationStructure S₀ p₀ κ) (hδ : IsRelPath p₀ κ i j δ) :
    IntervalIntegrable (fv (cv q) δ) volume 0 1 :=
  Sat18Com.intervalIntegrable_formVel q q.holomorphic hδ

/-- the integral of a differential along a relative path -/
lemma fP_exact {F : S₀ → ℂ} (hF : ∀ x, HD F (η x) x) (hδ : IsRelPath p₀ κ i j δ)
    (hi : IntervalIntegrable (fv η δ) volume 0 1) : fP η δ = F (p₀ j) - F (p₀ i) := by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t => F (δ t))
    zero_le_one ((continuous_iff_continuousAt.2 fun x => (hF x).continuousAt).comp
      hδ.continuous).continuousOn
    (fun t ht => hasDerivAt_fv (hF (δ t)) ((hδ.contMDiffAt t ht).mdifferentiableAt one_ne_zero)) hi
  rw [hδ.left, hδ.right] at h1
  exact h1

lemma fP_add' (h : IntervalIntegrable (fv η δ) volume 0 1)
    (h' : IntervalIntegrable (fv ω δ) volume 0 1) : fP (η + ω) δ = fP η δ + fP ω δ :=
  intervalIntegral.integral_add h h'

/-- **a closed form is the sum of one that vanishes near the marked points and a differential** -/
theorem exists_split (hinj : Function.Injective p₀) (h : IsCl ω) :
    ∃ ξ ∈ VF p₀, ∃ G : S₀ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G ∧ (∀ i, G (p₀ i) = 0) ∧
      ω = ξ + dm G := by
  classical
  choose f hf hfd using fun i => h (p₀ i)
  have hO : ∀ i, (range p₀ \ {p₀ i})ᶜ ∈ 𝓝 (p₀ i) := fun i =>
    ((finite_range p₀).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  choose g hg hgf hg0 using fun i => exists_ext
    (f := fun y => f i y - f i (p₀ i)) ((hf i).sub contMDiffAt_const) (hO i)
  have hgij : ∀ i j, i ≠ j → g i =ᶠ[𝓝 (p₀ j)] fun _ => 0 := fun i j hij =>
    hg0 i _ fun h => h ⟨mem_range_self j, fun e => hij (hinj e).symm⟩
  let G : S₀ → ℂ := fun y => ∑ i, g i y
  have hGc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G := contMDiff_finsetSum fun i _ => hg i
  have hGe : ∀ j, G =ᶠ[𝓝 (p₀ j)] fun y => f j y - f j (p₀ j) := fun j => by
    have h1 : ∀ᶠ y in 𝓝 (p₀ j), ∀ i, i ≠ j → g i y = 0 :=
      Filter.eventually_all.2 fun i => by
        by_cases hij : i = j
        · exact Eventually.of_forall fun _ h => absurd hij h
        · exact (hgij i j hij).mono fun _ h _ => h
    filter_upwards [h1, hgf j] with y h1 h2
    change ∑ i, g i y = _
    rw [Finset.sum_eq_single j (fun i _ hi => h1 i hi) (by simp), h2]
  have hG0 : ∀ j, G (p₀ j) = 0 := fun j => (hGe j).self_of_nhds.trans (sub_self _)
  have hdG := isCl_dm hGc
  refine ⟨ω + (-1 : ℂ) • dm G, ⟨h.add (hdG.smul _), fun j => ?_⟩, G, hGc, hG0, by module⟩
  filter_upwards [(hGe j).eventually_nhds, hfd j] with y h1 h2
  have h3 : HD (fun y => f j y - f j (p₀ j)) (ω y) y := by
    have := h2.add (HD.const (-f j (p₀ j)) y)
    rw [add_zero] at this
    exact this.congr (Eventually.of_forall fun z => sub_eq_add_neg _ _)
  rw [Pi.add_apply, Pi.smul_apply, (h3.congr h1).dm_eq]
  exact (by module : ω y + (-1 : ℂ) • ω y = 0)

/-- **a `C¹` function with given constant values near the marked points** -/
theorem exists_const (hinj : Function.Injective p₀) (c : Fin m → ℂ) :
    ∃ G : S₀ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G ∧ (∀ i, G (p₀ i) = c i) ∧ dm G ∈ VF p₀ := by
  classical
  have hO : ∀ i, (range p₀ \ {p₀ i})ᶜ ∈ 𝓝 (p₀ i) := fun i =>
    ((finite_range p₀).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  choose g hg hgf hg0 using fun i => exists_ext (f := fun _ => c i) (contMDiffAt_const) (hO i)
  have hgij : ∀ i j, i ≠ j → g i =ᶠ[𝓝 (p₀ j)] fun _ => 0 := fun i j hij =>
    hg0 i _ fun h => h ⟨mem_range_self j, fun e => hij (hinj e).symm⟩
  let G : S₀ → ℂ := fun y => ∑ i, g i y
  have hGc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G := contMDiff_finsetSum fun i _ => hg i
  have hGe : ∀ j, G =ᶠ[𝓝 (p₀ j)] fun _ => c j := fun j => by
    have h1 : ∀ᶠ y in 𝓝 (p₀ j), ∀ i, i ≠ j → g i y = 0 :=
      Filter.eventually_all.2 fun i => by
        by_cases hij : i = j
        · exact Eventually.of_forall fun _ h => absurd hij h
        · exact (hgij i j hij).mono fun _ h _ => h
    filter_upwards [h1, hgf j] with y h1 h2
    change ∑ i, g i y = _
    rw [Finset.sum_eq_single j (fun i _ hi => h1 i hi) (by simp), h2]
  refine ⟨G, hGc, fun j => (hGe j).self_of_nhds, isCl_dm hGc, fun j => ?_⟩
  filter_upwards [(hGe j).eventually_nhds] with y h1
  exact ((HD.const (c j) y).congr h1).dm_eq

lemma Arc.relPath (h : Arc p₀ i j δ) : IsRelPath p₀ κ i j δ :=
  .arc h.1 h.2.1 h.2.2.1 h.2.2.2

lemma Arc.adm (h : Arc p₀ i j δ) : Adm p₀ δ :=
  ⟨h.1, ⟨i, h.2.1.symm⟩, ⟨j, h.2.2.1.symm⟩⟩

end Paths

section Chart

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {x₀ : X}

/-- (D) real closed forms dual to the paths of the chart -/
structure Dual (C : PCh 𝔐 x₀) (θ : Fin (abelianPeriodDim g m) → FF 𝔐.S₀) : Prop where
  mem : ∀ k, θ k ∈ VF 𝔐.p₀
  dual : ∀ k j, fP (θ k) (C.γ j) = if k = j then 1 else 0
  real : ∀ k x v, (θ k x v).im = 0

theorem exists_dual' (C : PCh 𝔐 x₀) : ∃ θ, Dual C θ := by
  obtain ⟨θ, h1, h2, -⟩ := exists_dual C
  refine ⟨fun k => reF (θ k), fun k => reF_mem (h1 k), fun k j => ?_, fun k x v => ?_⟩
  · rw [fP_reF (h1 k).1 (C.adm j).1, h2]
    split_ifs <;> simp
  · exact Complex.ofReal_im _

variable {C : PCh 𝔐 x₀} {θ : Fin (abelianPeriodDim g m) → FF 𝔐.S₀}

lemma Dual.im (h : Dual C θ) (k : Fin (abelianPeriodDim g m)) (δ : ℝ → 𝔐.S₀) :
    fP (θ k) δ = ((fP (θ k) δ).re : ℂ) := by
  have h1 : fP (θ k) δ = ((∫ t in (0 : ℝ)..1, (fv (θ k) δ t).re : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun t _ => Complex.ext rfl (h.real k _ _)
  rw [h1, Complex.ofReal_re]

include hS in
lemma nonempty_fin : Nonempty (Fin m) := Fin.pos_iff_nonempty.1 hS.admissible.2.1

lemma fP_sum {n : ℕ} {η : Fin n → FF 𝔐.S₀} {δ : ℝ → 𝔐.S₀} (c : Fin n → ℂ)
    (h : ∀ k, IntervalIntegrable (fv (η k) δ) volume 0 1) :
    IntervalIntegrable (fv (lin η c) δ) volume 0 1 ∧ fP (lin η c) δ = ∑ k, c k * fP (η k) δ := by
  have h1 : fv (lin η c) δ = fun t => ∑ k, c k * fv (η k) δ t := funext fun t => lin_apply _ _ _ _
  have h2 : ∀ k ∈ Finset.univ, IntervalIntegrable (fun t => c k * fv (η k) δ t) volume 0 1 :=
    fun k _ => (h k).const_mul _
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact (IntervalIntegrable.sum _ h2).congr fun t _ => by simp
  · rw [fP, h1, intervalIntegral.integral_finsetSum h2]
    exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _

/-- **the integral of a closed form along a relative path in the basis of the chart** -/
theorem coef (hθ : Dual C θ) {ω : FF 𝔐.S₀} (hω : IsCl ω) {i j : Fin m} {δ : ℝ → 𝔐.S₀}
    (hδ : IsRelPath 𝔐.p₀ κ i j δ) (hi : IntervalIntegrable (fv ω δ) volume 0 1) :
    fP ω δ = ∑ k, fP ω (C.γ k) * fP (θ k) δ := by
  have := nonempty_fin (hS := hS)
  obtain ⟨ξ, hξ, G, hG, hG0, rfl⟩ := exists_split 𝔐.spec.1 hω
  have hv : ∀ k, fP (ξ + dm G) (C.γ k) = fP ξ (C.γ k) := fun k => by
    rw [fP_add hξ.1 (isCl_dm hG) (C.adm k).1, fP_dm hG (C.adm k).1]
    obtain ⟨-, ⟨i, hi⟩, ⟨j, hj⟩⟩ := C.adm k
    rw [← hi, ← hj, hG0, hG0]; simp
  set c : Fin (abelianPeriodDim g m) → ℂ := fun k => fP ξ (C.γ k) with hc
  have hl : lin θ c ∈ VF 𝔐.p₀ := lin_mem hθ.mem c
  have hζ : ξ + (-1 : ℂ) • lin θ c ∈ VF 𝔐.p₀ :=
    Submodule.add_mem _ hξ (Submodule.smul_mem _ _ hl)
  obtain ⟨F, hF, hFd, hF0⟩ := exists_primitive_of_arcs hζ fun i j δ' h => dep C hζ (fun k => by
    rw [fP_add hξ.1 (hl.1.smul _) (C.adm k).1, fP_smul, fP_lin (fun k => (hθ.mem k).1) _
      (C.adm k).1]
    simp [hθ.dual, hc]) h.adm
  have hlin := fP_sum c fun k => int_vf (κ := κ) (hθ.mem k) hδ
  have h1 : ∀ x, HD (fun x => F x + G x) ((ξ + dm G + (-1 : ℂ) • lin θ c) x) x := fun x => by
    have := (hFd x).add (HD.of_contMDiffAt (hG x))
    convert this using 1
    simp only [Pi.add_apply, Pi.smul_apply]
    abel
  have hi' : IntervalIntegrable (fv ((-1 : ℂ) • lin θ c) δ) volume 0 1 := hlin.1.const_mul (-1)
  have h2 := fP_exact h1 hδ (hi.add hi')
  rw [fP_add' hi hi', fP_smul, hlin.2, hF0, hF0, hG0, hG0, add_zero, sub_zero] at h2
  simp only [hv]
  linear_combination h2

/-- the coordinates of the class of a path -/
noncomputable def coV (θ : Fin (abelianPeriodDim g m) → FF 𝔐.S₀) (δ : ℝ → 𝔐.S₀)
    (k : Fin (abelianPeriodDim g m)) : ℝ := (fP (θ k) δ).re

theorem coef_vf (hθ : Dual C θ) {ω : FF 𝔐.S₀} (hω : ω ∈ VF 𝔐.p₀) {i j : Fin m} {δ : ℝ → 𝔐.S₀}
    (hδ : IsRelPath 𝔐.p₀ κ i j δ) : fP ω δ = ∑ k, (coV θ δ k : ℂ) * fP ω (C.γ k) := by
  rw [coef hθ hω.1 hδ (int_vf hω hδ)]
  exact Finset.sum_congr rfl fun k _ => by rw [coV, ← hθ.im, mul_comm]

theorem coef_cv (hθ : Dual C θ) (q : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ) {i j : Fin m}
    {δ : ℝ → 𝔐.S₀} (hδ : IsRelPath 𝔐.p₀ κ i j δ) :
    q.pathPeriod δ = ∑ k, (coV θ δ k : ℂ) * q.pathPeriod (C.γ k) := by
  rw [← fP_cv, coef hθ (isCl_cv q) hδ (int_cv q hδ)]
  exact Finset.sum_congr rfl fun k _ => by rw [coV, ← hθ.im, mul_comm, fP_cv]

/-- **the period of a path is a linear function of the period coordinates** -/
theorem per' (hθ : Dual C θ) {i j : Fin m} {δ : ℝ → 𝔐.S₀} (hδ : IsRelPath 𝔐.p₀ κ i j δ)
    {y : X} (hy : y ∈ C.U) :
    (C.β y).pathPeriod δ = ∑ k, (coV θ δ k : ℂ) * C.E y k := by
  rw [coef_cv hθ _ hδ]
  exact Finset.sum_congr rfl fun k _ => by rw [C.E_eq hy]

/-- the zeros at the ends of the paths of the chart -/
noncomputable def en (C : PCh 𝔐 x₀) (k : Fin (abelianPeriodDim g m)) : Fin m × Fin m :=
  ((C.adm k).2.1.choose, (C.adm k).2.2.choose)

lemma en_spec (C : PCh 𝔐 x₀) (k : Fin (abelianPeriodDim g m)) :
    C.γ k 0 = 𝔐.p₀ (en C k).1 ∧ C.γ k 1 = 𝔐.p₀ (en C k).2 :=
  ⟨(C.adm k).2.1.choose_spec.symm, (C.adm k).2.2.choose_spec.symm⟩

/-- **the coboundary** of a function on the zeros in the basis of the chart -/
noncomputable def kpV (C : PCh 𝔐 x₀) : (Fin m → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) where
  toFun f k := f (en C k).2 - f (en C k).1
  map_add' f f' := by ext k; simp only [Pi.add_apply]; ring
  map_smul' c f := by ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma fP_dm_γ {G : 𝔐.S₀ → ℂ} (hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G) {f : Fin m → ℝ}
    (h : ∀ i, G (𝔐.p₀ i) = f i) (k : Fin (abelianPeriodDim g m)) :
    fP (dm G) (C.γ k) = (kpV C f k : ℂ) := by
  rw [fP_dm hG (C.adm k).1, (en_spec C k).1, (en_spec C k).2, h, h,
    ← Complex.ofReal_sub]
  rfl

theorem bd' (hθ : Dual C θ) {i j : Fin m} {δ : ℝ → 𝔐.S₀} (hδ : IsRelPath 𝔐.p₀ κ i j δ)
    (f : Fin m → ℝ) : coV θ δ ⬝ᵥ kpV C f = f j - f i := by
  obtain ⟨G, hG, hGf, hv⟩ := exists_const 𝔐.spec.1 fun i => (f i : ℂ)
  have h1 := coef_vf hθ hv hδ
  rw [fP_exact (fun x => HD.of_contMDiffAt (hG x)) hδ (int_vf hv hδ), hGf, hGf] at h1
  simp only [fP_dm_γ hG hGf] at h1
  exact_mod_cast h1.symm

theorem inj' (hθ : Dual C θ) {u : Fin (abelianPeriodDim g m) → ℝ}
    (h : ∀ i j δ, IsRelPath 𝔐.p₀ κ i j δ → coV θ δ ⬝ᵥ u = 0) : u = 0 := by
  have := nonempty_fin (hS := hS)
  have hl : lin θ (fun k => (u k : ℂ)) ∈ VF 𝔐.p₀ := lin_mem hθ.mem _
  obtain ⟨F, hF, hFd, hF0⟩ := exists_primitive_of_arcs hl fun i j δ hδ => by
    rw [fP_lin (fun k => (hθ.mem k).1) _ hδ.1]
    have h1 := h i j δ hδ.relPath
    have h2 : ∑ k, (u k : ℂ) * fP (θ k) δ = ((coV θ δ ⬝ᵥ u : ℝ) : ℂ) := by
      rw [dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hθ.im k, Complex.ofReal_mul, mul_comm]; rfl
    rw [h2, h1, Complex.ofReal_zero]
  funext j
  have h1 := fP_lin (fun k => (hθ.mem k).1) (fun k => (u k : ℂ)) (C.adm j).1
  have h2 : dm F = lin θ (fun k => (u k : ℂ)) := funext fun x => (hFd x).dm_eq
  rw [← h2, fP_dm hF (C.adm j).1, (en_spec C j).1, (en_spec C j).2, hF0, hF0] at h1
  simp only [hθ.dual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, sub_zero] at h1
  exact_mod_cast h1.symm

end Chart

end Sat19Com
end RationalBilliards
