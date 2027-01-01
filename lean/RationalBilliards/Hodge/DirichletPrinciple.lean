/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.Regularity
import RationalBilliards.Hodge.RiemannBilinear
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Hodge theorem on one surface: Dirichlet's principle

Paper, tex 1645–1646.  For a surface isomorphic to the surface of a point `y` and a real closed
form `ξ` that vanishes near the zeros, there is a holomorphic form `ϑ` for which `Re ϑ` and `ξ` have
the same pairing `Ω` with all classes (`exists_harm`): the orthogonal projection in `L²` off the
closure of the exact forms, which is holomorphic by `weak_holo`.

`split_cl`, `pair_cl`: the pairing of a real closed form with a form that vanishes near the zeros.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups Matrix ComplexConjugate

namespace RationalBilliards
namespace Sat19Com

open Sec13 Sat11Top Sat12Com Cx Sat13 TauCeti.RiemannSurface

set_option linter.unusedSectionVars false

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A}

/-- a real closed form is a form that vanishes near the zeros plus an exact form, with functions and
periods -/
theorem split_cl {y : X} (C : PCh 𝔐 y) {a' : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} {f : 𝔐.S₀ ≃ₜ 𝔐.S₀}
    (hf : IsAffineHomeo (C.β y) a' 1 f) {ν : Measure (Cx a')} (hν : IsEnergy (om a') ν)
    {u : FF 𝔐.S₀} (hu : IsCl u) (hr : ∀ x v, (u x v).im = 0) {p : 𝔐.S₀ → ℂ} (hp : IsQ a' u p) :
    ∃ ξ ∈ VF 𝔐.p₀, (∀ x v, (ξ x v).im = 0) ∧ ∃ q, IsQ a' ξ q ∧
      MemLp (fun x : Cx a' => q x) 2 ν ∧
      ∃ G : 𝔐.S₀ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G ∧ (∀ x, (G x).im = 0) ∧
        (∀ᵐ x : Cx a' ∂ν, p x = q x + Sat17.gr (om a') (fun y : Cx a' => (G y).re) x) ∧
        ∀ k, (fP ξ fun t => f (C.γ k t)).re = (fP u fun t => f (C.γ k t)).re := by
  obtain ⟨ξ, hξ, rξ, G, hG, hGr, hG0, hu'⟩ := split_real 𝔐.spec.1 hu hr
  obtain ⟨q, hq⟩ := exists_q a' rξ
  obtain ⟨K, hK, bK⟩ := hq.bounded hξ
  have l1 := memLp_bdd hν (hq.continuousOn hξ.1 rξ) bK
  refine ⟨ξ, hξ, rξ, q, hq, l1, G, hG, hGr, ?_, fun k => ?_⟩
  · filter_upwards [Sat17.ae_notMem hν (finite_range 𝔐.p₀)] with x hx
    refine hp.unique_at hx fun v => ?_
    rw [hu']; exact (hq.add (isQ_dm hG hGr)) x hx v
  · have hc := Adm.comp (C.adm k) hf
    have h1 := fP_add hξ.1 (isCl_dm hG) hc.1
    rw [fP_dm hG hc.1] at h1
    obtain ⟨-, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hc
    have hi' : f (C.γ k 0) = 𝔐.p₀ i := hi.symm
    have hj' : f (C.γ k 1) = 𝔐.p₀ j := hj.symm
    rw [hi', hj', hG0, hG0, sub_self, add_zero] at h1
    rw [hu', h1]

/-- **the pairing of a real closed form with a form that vanishes near the zeros** -/
theorem pair_cl {y : X} (C : PCh 𝔐 y) {a' : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} {f : 𝔐.S₀ ≃ₜ 𝔐.S₀}
    (hf : IsAffineHomeo (C.β y) a' 1 f)
    {Ω : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ}
    (hA : ∀ᶠ z in 𝓝 y, A z = Ω (C.e z).1 (C.e z).2) {ν : Measure (Cx a')} (hν : IsEnergy (om a') ν)
    {u : FF 𝔐.S₀} (hu : IsCl u) (hr : ∀ x v, (u x v).im = 0) {p : 𝔐.S₀ → ℂ} (hp : IsQ a' u p)
    (lp : MemLp (fun x : Cx a' => p x) 2 ν) {η : FF 𝔐.S₀} (hη : η ∈ VF 𝔐.p₀)
    (rη : ∀ x v, (η x v).im = 0) {q : 𝔐.S₀ → ℂ} (hq : IsQ a' η q) :
    ∫ x : Cx a', (q x * conj (p x)).im ∂ν = Ω (fun k => (fP η fun t => f (C.γ k t)).re)
      (fun k => (fP u fun t => f (C.γ k t)).re) := by
  obtain ⟨ξ, hξ, rξ, q', hq', l', G, hG, hGr, he, hper⟩ := split_cl C hf hν hu hr hp
  have hP := polar C hf hA hη hξ rη rξ hq hq' hν
  simp only [hper] at hP
  obtain ⟨K, hK, bK⟩ := hq.bounded hη
  have lq := memLp_bdd hν (hq.continuousOn hη.1 rη) bK
  have lG : MemLp (fun x : Cx a' => Sat17.gr (om a') (fun y : Cx a' => (G y).re) x) 2 ν := by
    refine (lp.sub l').ae_eq ?_
    filter_upwards [he] with x hx
    show p x - q' x = _
    rw [hx, add_sub_cancel_left]
  have s := cut_dm C hf hA hη rη hq hG hGr hν
  have n1 : Integrable (fun x : Cx a' => (q x * conj (q' x)).im) ν :=
    Complex.imCLM.integrable_comp (int_conj lq l')
  have n2 : Integrable (fun x : Cx a' =>
      (q x * conj (Sat17.gr (om a') (fun y : Cx a' => (G y).re) x)).im) ν :=
    Complex.imCLM.integrable_comp (int_conj lq lG)
  have e := integral_add n1 n2
  rw [s, add_zero, hP] at e
  rw [← e]
  refine integral_congr_ae ?_
  filter_upwards [he] with x hx
  show (q x * conj (p x)).im = (q x * conj (q' x)).im + _
  rw [hx, map_add, mul_add, Complex.add_im]

lemma im_sub {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f h : Y → ℂ} {k : Y → ℝ}
    (hf : Integrable f ν) (hh : Integrable h ν) (e : ∀ᵐ x ∂ν, (f x).im - (h x).im = k x) :
    ∫ x, (f x).im ∂ν - ∫ x, (h x).im ∂ν = ∫ x, k x ∂ν := by
  rw [← integral_congr_ae e]
  exact (integral_sub (Complex.imCLM.integrable_comp hf) (Complex.imCLM.integrable_comp hh)).symm

/-- `∫ Im (f conj h)` is continuous and real linear in `f` -/
lemma im_pair {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} (h : Lp ℂ 2 ν) :
    ∃ Λ : Lp ℂ 2 ν →L[ℝ] ℝ, ∀ f : Lp ℂ 2 ν, Λ f = ∫ x, (f x * conj (h x)).im ∂ν := by
  let Λ₀ : Lp ℂ 2 ν →L[ℂ] ℂ := innerSL ℂ h
  refine ⟨Complex.imCLM.comp (Λ₀.restrictScalars ℝ), fun f => ?_⟩
  show (inner ℂ h f).im = _
  rw [L2.inner_def]
  have h1 : Integrable (fun x => inner ℂ (h x) (f x)) ν := L2.integrable_inner h f
  have h2 := integral_im h1
  refine h2.symm.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  show (inner ℂ (h x) (f x)).im = _
  rw [RCLike.inner_apply]

/-- **Dirichlet's principle**: a holomorphic form with the pairings of a given real closed form -/
theorem exists_harm {y : X} (C : PCh 𝔐 y) {a' : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ}
    {f : 𝔐.S₀ ≃ₜ 𝔐.S₀} (hf : IsAffineHomeo (C.β y) a' 1 f)
    {Ω : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ}
    (hA : ∀ᶠ z in 𝓝 y, A z = Ω (C.e z).1 (C.e z).2) {ξ : FF 𝔐.S₀} (hξ : ξ ∈ VF 𝔐.p₀)
    (rξ : ∀ x v, (ξ x v).im = 0) :
    ∃ ϑ : OneForm (Cx a'), (∀ x, ϑ.HolomorphicAt x) ∧ ∀ η ∈ VF 𝔐.p₀, (∀ x v, (η x v).im = 0) →
      Ω (fun k => (fP η fun t => f (C.γ k t)).re)
          (fun k => (formPeriod a' ϑ fun t => f (C.γ k t)).re) =
        Ω (fun k => (fP η fun t => f (C.γ k t)).re) (fun k => (fP ξ fun t => f (C.γ k t)).re) := by
  have hν : IsEnergy (X := Cx a') (om a') (energyMeas (S₀ := 𝔐.S₀) a' a'.ω) :=
    energyMeas_spec a' a'.ω
  set ν : Measure (Cx a') := energyMeas (S₀ := 𝔐.S₀) a' a'.ω
  obtain ⟨q, hq⟩ := exists_q a' rξ
  obtain ⟨K, hK, bK⟩ := hq.bounded hξ
  have lq := memLp_bdd hν (hq.continuousOn hξ.1 rξ) bK
  -- the exact forms
  let 𝒢 := {G : 𝔐.S₀ → ℂ // ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G ∧ (∀ x, (G x).im = 0) ∧
    dm G ∈ VF 𝔐.p₀}
  let γ : 𝒢 → Cx a' → ℂ := fun G => Sat17.gr (om a') (fun y : Cx a' => (G.1 y).re)
  have rdm : ∀ G : 𝒢, ∀ x v, (dm G.1 x v).im = 0 := fun G x v => by
    have h3 : dm G.1 = reF (dm G.1) := by
      have h4 := (reG G.2.1).2
      have h5 : (fun y => (((G.1 y).re : ℝ) : ℂ)) = G.1 :=
        funext fun y => Complex.ext rfl (G.2.2.1 y).symm
      rwa [h5] at h4
    rw [h3]; exact Complex.ofReal_im _
  have hQ : ∀ G : 𝒢, IsQ a' (dm G.1) (γ G) := fun G => isQ_dm G.2.1 G.2.2.1
  have lγ : ∀ G : 𝒢, MemLp (γ G) 2 ν := fun G => by
    obtain ⟨K, hK, bK⟩ := (hQ G).bounded G.2.2.2
    exact memLp_bdd hν ((hQ G).continuousOn G.2.2.2.1 (rdm G)) bK
  let E : Submodule ℝ (Lp ℂ 2 ν) := (Submodule.span ℝ (range fun G : 𝒢 =>
      MemLp.toLp _ (lγ G))).topologicalClosure
  have hEc : IsClosed (E : Set (Lp ℂ 2 ν)) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace E := hEc.completeSpace_coe
  let Q : Lp ℂ 2 ν := MemLp.toLp _ lq
  let P : Lp ℂ 2 ν := E.starProjection Q
  let h : Lp ℂ 2 ν := Q - P
  have hPE : P ∈ E := E.starProjection_apply_mem Q
  have horth : ∀ w ∈ E, inner ℝ w h = 0 := fun w hw =>
    (Submodule.mem_orthogonal E h).1 (E.sub_starProjection_mem_orthogonal Q) w hw
  -- the imaginary pairing of the closure with a form that vanishes near the zeros
  have him : ∀ (η : FF 𝔐.S₀) (_ : η ∈ VF 𝔐.p₀) (_ : ∀ x v, (η x v).im = 0) (qη : 𝔐.S₀ → ℂ)
      (_ : IsQ a' η qη) (l : MemLp (fun x : Cx a' => qη x) 2 ν) (w : Lp ℂ 2 ν) (_ : w ∈ E),
      ∫ x, (w x * conj (MemLp.toLp _ l x)).im ∂ν = 0 := by
    intro η hη rη qη hqη l w hw
    obtain ⟨Λ, hΛ⟩ := im_pair (MemLp.toLp _ l)
    rw [← hΛ]
    have h1 : E ≤ LinearMap.ker Λ.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) Λ.isClosed_ker
      rintro _ ⟨G, rfl⟩
      show Λ _ = 0
      rw [hΛ]
      have h2 := cut_dm C hf hA hη rη hqη G.2.1 G.2.2.1 hν
      rw [← neg_eq_zero, ← integral_neg, ← h2]
      refine integral_congr_ae ?_
      filter_upwards [(lγ G).coeFn_toLp, l.coeFn_toLp] with x h3 h4
      rw [h3, h4]
      simp only [γ, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    exact h1 hw
  -- the residue is weakly closed and coclosed
  have hlp : MemLp (h : Cx a' → ℂ) 2 ν := Lp.memLp h
  have hho : ∀ G : 𝔐.S₀ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G → (∀ x, (G x).im = 0) →
      dm G ∈ VF 𝔐.p₀ →
      ∫ x : Cx a', h x * conj (Sat17.gr (om a') (fun y : Cx a' => (G y).re) x) ∂ν = 0 := by
    intro G₀ h1 h2 h3
    let G : 𝒢 := ⟨G₀, h1, h2, h3⟩
    have hG : MemLp.toLp _ (lγ G) ∈ E := Submodule.le_topologicalClosure _
      (Submodule.subset_span (mem_range_self G))
    have i1 : Integrable (fun x : Cx a' => h x * conj (γ G x)) ν := int_conj hlp (lγ G)
    refine Complex.ext ?_ ?_
    · -- the orthogonality
      have h4 := horth _ hG
      rw [L2.inner_def] at h4
      have h5 := integral_re i1
      refine Eq.trans (Eq.trans h5.symm ?_) h4
      refine integral_congr_ae ?_
      filter_upwards [(lγ G).coeFn_toLp] with x h6
      show (h x * conj (γ G x)).re = inner ℝ (MemLp.toLp _ (lγ G) x) (h x)
      rw [h6, Complex.inner]
    · have h5 := integral_im i1
      refine Eq.trans h5.symm ?_
      have h6 := him _ h3 (rdm G) _ (hQ G) (lγ G) _ hPE
      have h7 := cut_dm C hf hA hξ rξ hq h1 h2 hν
      show ∫ x : Cx a', (h x * conj (γ G x)).im ∂ν = 0
      refine Eq.trans (im_sub (int_conj lq (lγ G)) (int_conj (Lp.memLp P)
        (Lp.memLp (MemLp.toLp _ (lγ G)))) (k := fun x => (h x * conj (γ G x)).im) ?_).symm
        ((congrArg₂ (· - ·) h7 h6).trans (sub_zero 0))
      filter_upwards [(lγ G).coeFn_toLp, Lp.coeFn_sub Q P, lq.coeFn_toLp] with x h8 h9 h10
      rw [h9, Pi.sub_apply, h10]
      show (q x * conj (γ G x)).im - (P x * conj (MemLp.toLp _ (lγ G) x)).im =
        ((q x - P x) * conj (γ G x)).im
      rw [h8, sub_mul, Complex.sub_im]
  obtain ⟨ϑ, hϑ, hϑh⟩ := weak_holo hν hlp hho
  refine ⟨ϑ, hϑ, fun η hη rη => ?_⟩
  obtain ⟨qη, hqη⟩ := exists_q a' rη
  obtain ⟨K', hK', bK'⟩ := hqη.bounded hη
  have lη := memLp_bdd hν (hqη.continuousOn hη.1 rη) bK'
  have hrcl : IsCl (reF (foF a' ϑ)) := fun x => by
    obtain ⟨f, hf, hfd⟩ := isCl_foF hϑ x
    let R : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
    refine ⟨fun x => R (f x), R.contDiff.contMDiff.contMDiffAt.comp x hf, ?_⟩
    filter_upwards [hfd] with y hy using hy.outer R.hasFDerivAt
  have e1 := pair_cl C hf hA hν hrcl (fun x v => Complex.ofReal_im _) (isQ_re ϑ)
    (memLp_rat hν hϑ) hη rη hqη
  have e2 := polar C hf hA hη hξ rη rξ hqη hq hν
  have e3 : ∀ k, (fP (reF (foF a' ϑ)) fun t => f (C.γ k t)).re =
      (formPeriod a' ϑ fun t => f (C.γ k t)).re := fun k => by
    have h1 : fP (reF (foF a' ϑ)) (fun t => f (C.γ k t)) =
        ((formPeriod a' ϑ fun t => f (C.γ k t)).re : ℂ) :=
      fP_reF (isCl_foF hϑ) (Adm.comp (C.adm k) hf).1
    rw [h1, Complex.ofReal_re]
  simp only [e3] at e1
  rw [← e1, ← e2]
  have h6 := him η hη rη qη hqη lη _ hPE
  refine sub_eq_zero.1 ((im_sub (int_conj lη (memLp_rat hν hϑ)) (int_conj lη lq) ?_).trans h6)
  filter_upwards [hϑh, Lp.coeFn_sub Q P, lq.coeFn_toLp, lη.coeFn_toLp] with x h8 h9 h10 h11
  show (qη x * conj (Sat17.rat ϑ (om a') x)).im - (qη x * conj (q x)).im =
    (P x * conj (MemLp.toLp _ lη x)).im
  rw [h11, h8, h9, Pi.sub_apply, h10]
  show (qη x * conj (q x - P x)).im - _ = _
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

end Sat19Com
end RationalBilliards
