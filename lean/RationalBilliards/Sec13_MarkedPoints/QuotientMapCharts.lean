/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.QuotientInCharts
import RationalBilliards.Sec13_MarkedPoints.AffineMeasure

/-!
# Lemma 13.2 (i) and Lemma 13.1 without the compactness criterion

* **`lemma132_i`** (tex 5166–5169, 5177–5185): "In period charts, `q` is the restriction of a linear
  isomorphism between the part of relative cohomology upstairs that is invariant under the deck
  group and `H¹(S, Σ; ℂ)`", from the quotient map alone;
* `exists_base` (tex 5138–5155): if surfaces `z n` that are cyclic triple covers of surfaces of the
  stratum converge to `z₀`, then `z₀` is one too: the form of `z₀` differs from that of `z n` by a
  small closed form; its average over the deck group of `z n` descends, and the path of structures
  below lifts to the stratum;
* **`lemma131`** (tex 5117–5128): Lemma 13.1 from the triple cover `X̃ → X` alone.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Sat13 Moduli

set_option linter.unusedSectionVars false

variable {g m : ℕ} {κ : Fin m → ℕ}
  {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {X' : Type} [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X']
  [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X']
  [ChartedSpace (PeriodSpace (abelianPeriodDim (upGenus g m) m)) X']
  [MulAction SL(2, ℝ) X'] [MulAction {r : ℝ // 0 < r} X'] {A' : X' → ℝ}
  [hS' : IsAbelianStratum (upGenus g m) (upOrder κ) A']
  {𝔐 : SurfaceModel g κ A} {𝔐' : SurfaceModel (upGenus g m) (upOrder κ) A'}

/-- the area is an invariant of the surface -/
lemma area_equiv {x y : X} (h : 𝔐.Equiv x y) (hy : A y = 1) : A x = 1 := by
  have h1 := flatArea_markedDiffeo h
  rw [flatArea_eq, flatArea_eq, hy, ENNReal.ofReal_one, eq_comm, ENNReal.ofReal_eq_one] at h1
  exact h1

lemma CovX.equiv {z : X'} {y y₁ : X} (h : CovX 𝔐 𝔐' z y) (h₁ : CovX 𝔐 𝔐' z y₁) :
    𝔐.Equiv y y₁ := by
  have : Nonempty (Fin m) := ⟨⟨0, hS.admissible.2.1⟩⟩
  obtain ⟨π, τ, hc⟩ := h
  obtain ⟨π', τ', hc'⟩ := h₁
  exact hc.equiv hc'

variable {x' : unitAreaLocus A'} {x : unitAreaLocus A} {q : OrbCl x' → 𝔐.Stratum}

/-- **Lemma 13.2 (i)** (tex 5166–5169, proof 5177–5185) -/
theorem lemma132_i (hq : IsQuotMap 𝔐 𝔐' x' x q) : Lemma132_i q 𝔐' := by
  classical
  intro y' y hy e' he' hye' e he hye
  obtain ⟨y₁, hy₁, hqy⟩ := hq.quot y'
  have hcov : CovX 𝔐 𝔐' ((y' : unitAreaLocus A') : X') (y : X) := by
    obtain ⟨π, τ, hc⟩ := hy₁
    exact hc.congr (TranslationStructure.IsMarkedDiffeoEquiv.refl _)
      (𝔐.proj_eq_proj_iff.1 (hqy.symm.trans hy.symm))
  obtain ⟨C', rfl⟩ := exists_pCh 𝔐' he' hye'
  obtain ⟨C, rfl⟩ := exists_pCh 𝔐 he hye
  obtain ⟨S, T, hTS, hE₀, h1, h2⟩ := quot_chart hcov C' C
  have hTS' : ∀ v, T (S v) = v := fun v => congrArg (fun L => L v) hTS
  have hre : ∀ z, (fun j => (C'.E z j).re) = (C'.e z).1 := fun z => by
    funext j; exact periodSpaceToComplex_re _ _ j
  have him : ∀ z, (fun j => (C'.E z j).im) = (C'.e z).2 := fun z => by
    funext j; exact periodSpaceToComplex_im _ _ j
  have hJ : ∀ z, C'.e z ∈ complexifiedSubspace (LinearMap.range S) ↔
      C'.E z = cx S (cx T (C'.E z)) := fun z => by
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have hTa : T (C'.e z).1 = a := by rw [← ha]; exact hTS' a
      have hTb : T (C'.e z).2 = b := by rw [← hb]; exact hTS' b
      funext j
      refine Complex.ext ?_ ?_
      · rw [congrFun (cx_re S _) j, cx_re, hre, hTa, ha]; exact congrFun (hre z) j
      · rw [congrFun (cx_im S _) j, cx_im, him, hTb, hb]; exact congrFun (him z) j
    · intro h
      refine ⟨⟨fun j => (cx T (C'.E z) j).re, ?_⟩, ⟨fun j => (cx T (C'.E z) j).im, ?_⟩⟩
      · exact (cx_re S _).symm.trans ((congrArg (fun w : Fin _ → ℂ => fun j => (w j).re)
          h.symm).trans (hre z))
      · exact (cx_im S _).symm.trans ((congrArg (fun w : Fin _ → ℂ => fun j => (w j).im)
          h.symm).trans (him z))
  let ℓ₀ : X' → X := fun z => C.Z (cx T (C'.E z) - C.E (y : X))
  let ℓ : OrbCl x' → unitAreaLocus A := fun z =>
    if h : A (ℓ₀ ((z : unitAreaLocus A') : X')) = 1 then ⟨_, h⟩ else y
  -- the points of the orbit closure
  have hincl : Tendsto (fun z : OrbCl x' => ((z : unitAreaLocus A') : X')) (𝓝 y')
      (𝓝 ((y' : unitAreaLocus A') : X')) :=
    (continuous_subtypeVal.comp continuous_subtypeVal).tendsto y'
  have hmain : ∀ᶠ z : OrbCl x' in 𝓝 y', ∃ hA : A (ℓ₀ ((z : unitAreaLocus A') : X')) = 1,
      ℓ z = ⟨_, hA⟩ ∧ 𝔐.proj (ℓ z) = q z ∧
      C'.E ((z : unitAreaLocus A') : X') = cx S (cx T (C'.E ((z : unitAreaLocus A') : X'))) ∧
      C.E (ℓ z : X) = cx T (C'.E ((z : unitAreaLocus A') : X')) := by
    filter_upwards [hincl.eventually h1, hincl.eventually h2] with z a1 a2
    obtain ⟨y₂, ⟨π, τ, hc⟩, hqz⟩ := hq.quot z
    have hE := a1 ⟨τ, hc.deck⟩
    obtain ⟨hcz, hEz⟩ := a2 hE
    have heq : 𝔐.Equiv (ℓ₀ ((z : unitAreaLocus A') : X')) (y₂ : X) := hcz.equiv ⟨π, τ, hc⟩
    have hA := area_equiv heq y₂.2
    have hℓ : ℓ z = ⟨_, hA⟩ := dif_pos hA
    exact ⟨hA, hℓ, (congrArg 𝔐.proj hℓ).trans ((𝔐.proj_eq_proj_iff.2 heq).trans hqz.symm), hE,
      (congrArg (fun y : unitAreaLocus A => C.E (y : X)) hℓ).trans hEz⟩
  have hℓ₀ : ℓ₀ ((y' : unitAreaLocus A') : X') = y := by
    have h3 : cx T (C'.E ((y' : unitAreaLocus A') : X')) = C.E (y : X) := by
      rw [hE₀, cx_comp, hTS, cx_id]
    change C.Z (_ - _) = _
    rw [h3, sub_self, C.Z_zero]
  have hℓy : ℓ y' = y := by
    have h3 : A (ℓ₀ ((y' : unitAreaLocus A') : X')) = 1 := by rw [hℓ₀]; exact y.2
    have h4 : ℓ y' = ⟨_, h3⟩ := dif_pos h3
    rw [h4]; exact Subtype.ext hℓ₀
  have hℓc : ContinuousAt ℓ₀ ((y' : unitAreaLocus A') : X') := by
    have h3 : Tendsto (fun z => cx T (C'.E z) - C.E (y : X)) (𝓝 ((y' : unitAreaLocus A') : X'))
        (𝓝 0) := by
      have := ((cx_cont T).continuousAt.tendsto.comp (C'.E_cont C'.mem)).sub_const (C.E (y : X))
      rw [hE₀, cx_comp, hTS, cx_id, sub_self] at this
      exact this
    have h4 := (C.Z_near.self_of_nhds.1.tendsto).comp h3
    rw [ContinuousAt, hℓ₀]
    rwa [C.Z_zero] at h4
  refine ⟨LinearMap.range S, T, ℓ, ?_, ?_, ?_, ?_, hℓy, ?_⟩
  · filter_upwards [h1, h2] with z a1 a2
    rw [hJ]
    refine ⟨fun h => ?_, a1⟩
    obtain ⟨π, τ, hc⟩ := (a2 h).1
    exact ⟨τ, hc.deck⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    rw [hTS', hTS'] at hab
    rw [hab]
  · refine eq_top_iff.2 fun v _ => ⟨S v, ⟨v, rfl⟩, hTS' v⟩
  · rw [ContinuousAt, hℓy, tendsto_subtype_rng]
    have h3 := hℓc.tendsto.comp hincl
    rw [hℓ₀] at h3
    refine h3.congr' ?_
    filter_upwards [hmain] with z ⟨hA, hz, _⟩
    rw [hz]; rfl
  · filter_upwards [hmain] with z ⟨hA, hz, hp, hE, hEz⟩
    refine ⟨hp, (hJ _).2 hE, (pcH _).injective (hEz.trans ?_)⟩
    funext j
    refine Complex.ext ?_ ?_
    · rw [congrFun (cx_re T _) j, hre]; exact (periodSpaceToComplex_re _
        (T (C'.e ((z : unitAreaLocus A') : X')).1, T (C'.e ((z : unitAreaLocus A') : X')).2) j).symm
    · rw [congrFun (cx_im T _) j, him]; exact (periodSpaceToComplex_im _
        (T (C'.e ((z : unitAreaLocus A') : X')).1, T (C'.e ((z : unitAreaLocus A') : X')).2) j).symm

/-! ## The quotient of a limit -/

/-- small combinations are smaller than any multiple of the form -/
lemma exists_bdd {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀]
    [ConnectedSpace S₀] [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
    {p₀ : Fin m → S₀} (a : TranslationStructure S₀ p₀ κ) {d : ℕ} {η : Fin d → FF S₀}
    (h : ∀ i, η i ∈ VF p₀) {c : ℝ} (hc : 0 < c) : ∃ ε : ℝ, 0 < ε ∧ ∀ v : Fin d → ℂ, ‖v‖ < ε →
      Bdd a c (lin η v) := by
  obtain ⟨ε, hε, hs⟩ := exists_small a h
  refine ⟨2 * c * ε, by positivity, fun v hv x u => ?_⟩
  set r : ℂ := ((1 / (2 * c) : ℝ) : ℂ) with hr
  have hrn : ‖r‖ = 1 / (2 * c) := by
    rw [hr, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := hs (r • v) (by
    rw [norm_smul, hrn, div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
    linarith) x u
  have h2 : lin η (r • v) x u = r * lin η v x u := by
    rw [lin_apply, lin_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [h2, norm_mul, hrn, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at h1
  linarith

/-- **a limit of cyclic triple covers of surfaces of the stratum covers a surface of the stratum**
(tex 5138–5155), without a compactness criterion -/
theorem exists_base {z : ℕ → X'} {z₀ : X'} (hz : Tendsto z atTop (𝓝 z₀)) {y : ℕ → X}
    (hc : ∀ n, CovX 𝔐 𝔐' (z n) (y n)) : ∃ y₀, CovX 𝔐 𝔐' z₀ y₀ := by
  obtain ⟨C', -⟩ := exists_pCh 𝔐' (chart_mem_atlas (PeriodSpace (abelianPeriodDim (upGenus g m) m))
    z₀) (mem_chart_source (PeriodSpace (abelianPeriodDim (upGenus g m) m)) z₀)
  obtain ⟨θ, hθ, hdθ, -⟩ := exists_dual C'
  obtain ⟨ε, B, hB⟩ := exists_linFam 𝔐'.spec.1 (C'.β z₀) hθ
  obtain ⟨ε₁, hε₁, hbd⟩ := exists_bdd (C'.β z₀) hθ (c := 1 / 10) (by norm_num)
  have hv : Tendsto (fun n => C'.E (z n) - C'.E z₀) atTop (𝓝 0) := by
    have := ((C'.E_cont C'.mem).tendsto.comp hz).sub_const (C'.E z₀)
    rwa [sub_self] at this
  have h0 : ∀ r > 0, ∀ᶠ u in 𝓝 (0 : Fin (abelianPeriodDim (upGenus g m) m) → ℂ), ‖u‖ < r :=
    fun r hr => by
      filter_upwards [ball_mem_nhds (0 : Fin _ → ℂ) hr] with v hv using mem_ball_zero_iff.1 hv
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((hv.eventually (rep_dual C' hθ hdθ hB)).and
    (hz.eventually C'.Z_E)).and (hv.eventually ((h0 _ hB.pos).and (h0 _ hε₁))))
  let w : ℕ → Fin (abelianPeriodDim (upGenus g m) m) → ℂ := fun n => C'.E (z (n + N)) - C'.E z₀
  have hw : ∀ n, (𝔐'.α (z (n + N))).IsMarkedDiffeoEquiv (B (w n)) ∧ ‖w n‖ < ε ∧ ‖w n‖ < ε₁ :=
    fun n => by
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hN (n + N) (Nat.le_add_left N n)
      rw [a2] at a1
      exact ⟨a1, a3, a4⟩
  have hcov : ∀ n, ∃ π σ, IsTripleCover (B (w n)) (𝔐.α (y (n + N))) π σ := fun n => by
    obtain ⟨π, σ, h⟩ := hc (n + N)
    exact h.congr (hw n).1 (TranslationStructure.IsMarkedDiffeoEquiv.refl _)
  choose π σ hσ using hcov
  have hconv := hB.conv_zero (fun n => (hw n).2.1) (hv.comp (tendsto_add_atTop_nat N))
  obtain ⟨σ₀, hσ₀, hcc⟩ := hconv.deck_limit (fun n => (hσ n).deck) (Ultrafilter.of atTop)
    (Ultrafilter.of_le atTop)
  obtain ⟨n, hn⟩ := (Filter.eventually_all.2 fun j =>
    same_of_limit (fun n => (hσ n).deck.aut) hσ₀.aut hcc (C'.adm j)).exists
  -- one surface of the sequence
  have hcn := hσ n
  have hD := hcn.deck
  set a := C'.β z₀ with ha
  set ak := B (w n) with hak
  have hξ := lin_mem hθ (w n)
  set ξ := lin θ (w n) with hξd
  have hcv : cv ak = cv a + ξ := hB.cv_eq _ (hw n).2.1
  have hb1 : Bdd a (1 / 10) ξ := hbd _ (hw n).2.2
  have hper : ∀ δ, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ → ak.pathPeriod δ = a.pathPeriod δ + fP ξ δ :=
    fun δ hδ => by rw [← fP_cv, hcv, fP_add (isCl_cv a) hξ.1 hδ, fP_cv]
  have hi : ∀ δ, Adm 𝔐'.p₀ δ → fP ξ (fun t => σ n (δ t)) = fP ξ δ := fun δ hδ => by
    rw [← fP_pul (aff_c1 hD.aut).1 hδ.1]
    refine dep_eq C' (pul_mem hD.aut hξ) hξ (fun j => ?_) hδ
    have hA := (C'.adm j).comp hD.aut
    rw [fP_pul (aff_c1 hD.aut).1 (C'.adm j).1]
    have e1 := period_aff hD.aut (C'.adm j).1
    have e2 : a.pathPeriod (fun t => σ n (C'.γ j t)) = a.pathPeriod (C'.γ j) :=
      (hn j a).trans (period_aff hσ₀.aut (C'.adm j).1)
    rw [hper _ hA.1, hper _ (C'.adm j).1, e2] at e1
    exact add_left_cancel e1
  -- the invariant part of the difference
  have hζ := avg_mem hD hξ
  set ζ := avg (σ n) ξ with hζd
  have hcvx : ∀ x v, cv ak x v = cv a x v + ξ x v := fun x v =>
    congrArg (fun η : FF 𝔐'.S₀ => η x v) hcv
  have hb2 : Bdd ak (1 / 9) ξ := fun x v => by
    have e1 := hb1 x v
    have e2 : ‖cv a x v‖ ≤ ‖cv ak x v‖ + ‖ξ x v‖ := by
      have e3 : cv a x v = cv ak x v - ξ x v := by rw [hcvx]; ring
      rw [e3]; exact norm_sub_le _ _
    linarith
  have hb3 : Bdd ak (1 / 9) ζ := avg_bdd hD hb2
  obtain ⟨ψ, hψ, hψe⟩ := hcn.descend hζ (avg_inv hD ξ)
  have hb4 : Bdd (𝔐.α (y (n + N))) (1 / 9) ψ :=
    hcn.bdd_of_up (by norm_num) hψ (by rw [hψe]; exact hb3)
  -- the path below
  let v : unitInterval → Fin 1 → ℂ := fun t _ => ((-(t : ℝ) : ℝ) : ℂ)
  have hη : ∀ i : Fin 1, (fun _ : Fin 1 => ψ) i ∈ VF 𝔐.p₀ := fun _ => hψ
  have hvs : ∀ t, Small (𝔐.α (y (n + N))) (lin (fun _ : Fin 1 => ψ) (v t)) := fun t x u => by
    rw [lin_apply, Fin.sum_univ_one, norm_mul]
    have e1 := hb4 x u
    have e2 : ‖v t 0‖ ≤ 1 := by
      simp only [v]
      rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg t.2.1]; exact t.2.2
    have e3 := mul_le_mul e2 e1 (norm_nonneg _) zero_le_one
    have e4 := norm_nonneg (cv (𝔐.α (y (n + N))) x u)
    linarith
  choose b hb using fun t => exists_add 𝔐.spec.1 (𝔐.α (y (n + N))) (lin_mem hη (v t)) (hvs t)
  have hv0 : lin (fun _ : Fin 1 => ψ) (v 0) = 0 := by
    funext x; ext u; rw [lin_apply, Fin.sum_univ_one]; simp [v]
  have hv1 : lin (fun _ : Fin 1 => ψ) (v 1) = (-1 : ℂ) • ψ := by
    funext x; ext u; rw [lin_apply, Fin.sum_univ_one]
    change _ = (-1 : ℂ) * ψ x u
    simp [v]
  obtain ⟨c, -, -, hce⟩ := 𝔐.spec.2.2.2.2.2.1 (y (n + N)) b
    (family (𝔐.α (y (n + N))) (fun i => (hη i).1) (g := v) (by simp only [v]; fun_prop) hb)
    (equiv_of_cv (by rw [hb, hv0, add_zero]))
  -- the cover of its end
  have hup : up (π n) ((-1 : ℂ) • ψ) = (-1 : ℂ) • ζ := by
    rw [← hψe, up, up, pul_smul, smul_comm]
  have hs5 : Small ak ((-1 : ℂ) • ζ) := fun x u => by
    change ‖(-1 : ℂ) * ζ x u‖ ≤ _
    have e1 := hb3 x u
    have e4 := norm_nonneg (cv ak x u)
    rw [norm_mul, norm_neg, norm_one, one_mul]
    linarith
  obtain ⟨ak', hak'⟩ := exists_add 𝔐'.spec.1 ak (Submodule.smul_mem _ (-1 : ℂ) hζ) hs5
  have hcov' := hcn.add (φ := (-1 : ℂ) • ψ) (by rw [hup]; exact hak') (by rw [hb 1, hv1])
  refine ⟨c 1, ?_⟩
  have hiso : (𝔐'.α z₀).IsMarkedDiffeoEquiv ak' := by
    refine equiv_of_periods (a := a) (b₀ := a) (ξ₀ := 0) (ξ₁ := ξ + (-1 : ℂ) • ζ)
      (Submodule.zero_mem _) (Submodule.add_mem _ hξ (Submodule.smul_mem _ _ hζ)) ?_ ?_
      (add_zero _).symm (by rw [hak', hcv, add_assoc]) (fun δ hδ => ?_) (C'.eqv _ C'.mem).symm
    · intro x u
      change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; positivity
    · intro x u
      change ‖ξ x u + (-1 : ℂ) * ζ x u‖ ≤ _
      have e1 := hb1 x u
      have e2 := hb3 x u
      have e3 : ‖cv ak x u‖ ≤ ‖cv a x u‖ + ‖ξ x u‖ := by rw [hcvx]; exact norm_add_le _ _
      have e4 := norm_add_le (ξ x u) ((-1 : ℂ) * ζ x u)
      rw [norm_mul, norm_neg, norm_one, one_mul] at e4
      have e5 := norm_nonneg (cv a x u)
      linarith
    · rw [fP_zero, fP_add hξ.1 (hζ.1.smul _) hδ.1, fP_smul, avg_period hD hξ hi hδ]; ring
  exact hcov'.congr hiso.symm (hce 1).symm

/-- **the surfaces below the surfaces near `z₀`**: a continuous choice near a surface below `z₀` -/
theorem exists_local_lift {z₀ : X'} {y₀ : X} (hcov : CovX 𝔐 𝔐' z₀ y₀) :
    ∃ ℓ : X' → X, ℓ z₀ = y₀ ∧ ContinuousAt ℓ z₀ ∧ ∀ᶠ z in 𝓝 z₀, ∀ y, CovX 𝔐 𝔐' z y →
      𝔐.Equiv (ℓ z) y := by
  obtain ⟨C', -⟩ := exists_pCh 𝔐' (chart_mem_atlas (PeriodSpace (abelianPeriodDim (upGenus g m) m))
    z₀) (mem_chart_source (PeriodSpace (abelianPeriodDim (upGenus g m) m)) z₀)
  obtain ⟨C, -⟩ := exists_pCh 𝔐 (chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) y₀)
    (mem_chart_source (PeriodSpace (abelianPeriodDim g m)) y₀)
  obtain ⟨S, T, hTS, hE₀, h1, h2⟩ := quot_chart hcov C' C
  have hT0 : cx T (C'.E z₀) - C.E y₀ = 0 := by rw [hE₀, cx_comp, hTS, cx_id, sub_self]
  refine ⟨fun z => C.Z (cx T (C'.E z) - C.E y₀), by simp only [hT0]; exact C.Z_zero, ?_, ?_⟩
  · have h3 : Tendsto (fun z => cx T (C'.E z) - C.E y₀) (𝓝 z₀) (𝓝 0) := by
      have := ((cx_cont T).continuousAt.tendsto.comp (C'.E_cont C'.mem)).sub_const (C.E y₀)
      simpa only [Function.comp_apply, hT0] using this
    have h4 := (C.Z_near.self_of_nhds.1.tendsto).comp h3
    rw [ContinuousAt]
    simp only [hT0]
    exact h4
  · filter_upwards [h1, h2] with z a1 a2 y ⟨π, τ, hc⟩
    exact (a2 (a1 ⟨τ, hc.deck⟩)).1.equiv ⟨π, τ, hc⟩

/-- the surface below a limit of covers of surfaces of area one has area one -/
theorem exists_base_unit {z : ℕ → unitAreaLocus A'} {z₀ : unitAreaLocus A'}
    (hz : Tendsto z atTop (𝓝 z₀)) {y : ℕ → unitAreaLocus A} (hc : ∀ n, Covers 𝔐 𝔐' (z n) (y n)) :
    ∃ y₀, Covers 𝔐 𝔐' z₀ y₀ := by
  have hz' : Tendsto (fun n => (z n : X')) atTop (𝓝 (z₀ : X')) :=
    (continuous_subtypeVal.tendsto z₀).comp hz
  obtain ⟨y₀, hy₀⟩ := exists_base (𝔐 := 𝔐) (𝔐' := 𝔐') hz' (y := fun n => (y n : X)) hc
  obtain ⟨ℓ, hℓ0, hℓc, hℓ⟩ := exists_local_lift hy₀
  have h1 : ∀ᶠ n in atTop, ℓ (z n) ∈ unitAreaLocus A := by
    filter_upwards [hz'.eventually hℓ] with n hn
    exact area_equiv (hn _ (hc n)) (y n).2
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have h2 := (isClosed_unitAreaLocus A).mem_of_tendsto (hℓc.tendsto.comp hz') h1
  rw [hℓ0] at h2
  exact ⟨⟨y₀, h2⟩, hy₀⟩

/-- **Lemma 13.1** (tex 5117–5128, proof 5130–5159), from the triple cover `X̃ → X` alone -/
theorem lemma131 (h0 : Covers 𝔐 𝔐' x' x) : Lemma131 𝔐 𝔐' x' x := by
  refine (lemma131_iff h0).2 ⟨fun y' => ?_, fun q hq => ?_⟩
  · obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 y'.2
    choose y hy using fun n => covers_orbit h0 (hu n)
    exact exists_base_unit hlim hy
  · refine continuous_iff_continuousAt.2 fun u₀ => ?_
    obtain ⟨y₀, hy₀, hqy⟩ := hq u₀
    obtain ⟨ℓ, hℓ0, hℓc, hℓ⟩ := exists_local_lift hy₀
    classical
    let k : OrbCl x' → unitAreaLocus A := fun u =>
      if h : ℓ ((u : unitAreaLocus A') : X') ∈ unitAreaLocus A then ⟨_, h⟩ else y₀
    have hincl : Tendsto (fun u : OrbCl x' => ((u : unitAreaLocus A') : X')) (𝓝 u₀)
        (𝓝 ((u₀ : unitAreaLocus A') : X')) :=
      (continuous_subtypeVal.comp continuous_subtypeVal).tendsto u₀
    have hk : ∀ᶠ u in 𝓝 u₀, (k u : X) = ℓ ((u : unitAreaLocus A') : X') ∧ 𝔐.proj (k u) = q u := by
      filter_upwards [hincl.eventually hℓ] with u hu
      obtain ⟨y, hy, hqu⟩ := hq u
      have hA : ℓ ((u : unitAreaLocus A') : X') ∈ unitAreaLocus A := area_equiv (hu _ hy) y.2
      have hku : k u = ⟨_, hA⟩ := dif_pos hA
      exact ⟨by rw [hku], by rw [hku, hqu]; exact 𝔐.proj_eq_proj_iff.2 (hu _ hy)⟩
    have hkc : Tendsto k (𝓝 u₀) (𝓝 y₀) := by
      rw [tendsto_subtype_rng]
      have h3 := hℓc.tendsto.comp hincl
      rw [hℓ0] at h3
      exact h3.congr' (hk.mono fun u hu => hu.1.symm)
    rw [ContinuousAt, hqy]
    exact ((𝔐.continuous_proj.tendsto y₀).comp hkc).congr' (hk.mono fun u hu => hu.2)

end Sec13
end RationalBilliards
