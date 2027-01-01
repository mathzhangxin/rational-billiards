/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.IntersectionForm
import RationalBilliards.MarkedCover.HodgeNorm

/-!
# Riemann's bilinear relation for the surfaces of a stratum

Paper, tex 774–775, 799–807.  `ϑ`, `ϑ'` are holomorphic forms on a surface `a'` isomorphic to
the
surface of a point `y`; if the area is `Ω (x, y)` in the period coordinates near `y`, then

  `(i/2) Re ∫ ϑ ∧ conj ϑ' = ∫ Re ϑ' ∧ Im ϑ = Ω (periods of Re ϑ', periods of Im ϑ)`

(`eInner_eq`).  From `polar` (forms that vanish near the zeros) by Stokes' formula
(`Sat17.stokes`), as a closed form is such a form plus the differential of a function
(`exists_split`).
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups Matrix ComplexConjugate

namespace RationalBilliards
namespace Sat19Com

open Sec13 Sat11Top Sat12Com Cx Sat13 TauCeti.RiemannSurface

set_option linter.unusedSectionVars false

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a : TranslationStructure S₀ p₀ κ}

/-- a function that is `1` near the marked points and `0` off a neighbourhood of them -/
lemma exists_near (hinj : Function.Injective p₀) {V : Set S₀} (hV : ∀ i, V ∈ 𝓝 (p₀ i)) :
    ∃ χ : S₀ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 χ ∧ (∀ i, χ =ᶠ[𝓝 (p₀ i)] fun _ => 1) ∧
      ∀ y ∉ V, χ =ᶠ[𝓝 y] fun _ => 0 := by
  classical
  have hO : ∀ i, V ∩ (range p₀ \ {p₀ i})ᶜ ∈ 𝓝 (p₀ i) := fun i => inter_mem (hV i)
    (((finite_range p₀).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  choose g hg hgf hg0 using fun i => exists_ext (f := fun _ => (1 : ℂ)) (contMDiffAt_const) (hO i)
  have hgij : ∀ i j, i ≠ j → g i =ᶠ[𝓝 (p₀ j)] fun _ => 0 := fun i j hij =>
    hg0 i _ fun h => h.2 ⟨mem_range_self j, fun e => hij (hinj e).symm⟩
  refine ⟨fun y => ∑ i, g i y, contMDiff_finsetSum fun i _ => hg i, fun j => ?_, fun y hy => ?_⟩
  · have h1 : ∀ᶠ y in 𝓝 (p₀ j), ∀ i, i ≠ j → g i y = 0 :=
      Filter.eventually_all.2 fun i => by
        by_cases hij : i = j
        · exact Eventually.of_forall fun _ h => absurd hij h
        · exact (hgij i j hij).mono fun _ h _ => h
    filter_upwards [h1, hgf j] with y h1 h2
    rw [Finset.sum_eq_single j (fun i _ hi => h1 i hi) (by simp), h2]
  · have h1 : ∀ᶠ z in 𝓝 y, ∀ i, g i z = 0 :=
      Filter.eventually_all.2 fun i => hg0 i y fun h => hy h.1
    filter_upwards [h1] with z hz using Finset.sum_eq_zero fun i _ => hz i

/-- the real part of a `C¹` function -/
lemma reG {G : S₀ → ℂ} (hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun y => (((G y).re : ℝ) : ℂ)) ∧
      dm (fun y => (((G y).re : ℝ) : ℂ)) = reF (dm G) := by
  let R : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  refine ⟨R.contDiff.contMDiff.comp hG, funext fun x => ?_⟩
  exact ((HD.of_contMDiffAt (hG x)).outer (φ := R) R.hasFDerivAt).dm_eq

/-- **a real closed form is a real form that vanishes near the marked points plus the differential
of a real function** -/
theorem split_real (hinj : Function.Injective p₀) {u : FF S₀} (hu : IsCl u)
    (hr : ∀ x v, (u x v).im = 0) : ∃ ξ ∈ VF p₀, (∀ x v, (ξ x v).im = 0) ∧ ∃ G : S₀ → ℂ,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G ∧ (∀ x, (G x).im = 0) ∧ (∀ i, G (p₀ i) = 0) ∧
        u = ξ + dm G := by
  obtain ⟨ξ, hξ, G, hG, hG0, rfl⟩ := exists_split hinj hu
  refine ⟨reF ξ, ⟨fun x => ?_, fun i => ?_⟩, fun x v => Complex.ofReal_im _,
    fun y => (((G y).re : ℝ) : ℂ), (reG hG).1, fun x => Complex.ofReal_im _,
    fun i => by
      show (((G (p₀ i)).re : ℝ) : ℂ) = 0
      rw [hG0]; simp, ?_⟩
  · obtain ⟨f, hf, hfd⟩ := hξ.1 x
    let R : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
    refine ⟨fun x => R (f x), R.contDiff.contMDiff.contMDiffAt.comp x hf, ?_⟩
    filter_upwards [hfd] with y hy using hy.outer R.hasFDerivAt
  · filter_upwards [hξ.2 i] with y hy
    rw [reF, hy, ContinuousLinearMap.comp_zero]
  · rw [(reG hG).2]
    funext x
    refine ContinuousLinearMap.ext fun v => Complex.ext ?_ ?_
    · show (ξ x v + dm G x v).re = ((((ξ x v).re : ℝ) : ℂ) + (((dm G x v).re : ℝ) : ℂ)).re
      simp
    · rw [hr x v]
      show (0 : ℝ) = ((((ξ x v).re : ℝ) : ℂ) + (((dm G x v).re : ℝ) : ℂ)).im
      simp

/-! ### Square integrable functions -/

/-- the function of a holomorphic form is square integrable -/
lemma memLp_rat {ν : Measure (Cx a)} (hν : IsEnergy (om a) ν) {ϑ : OneForm (Cx a)}
    (hϑ : ∀ x, ϑ.HolomorphicAt x) : MemLp (fun x : Cx a => Sat17.rat ϑ (om a) x) 2 ν := by
  let P : Set (Cx a) := range p₀
  have hP : P.Finite := finite_range p₀
  have hm := meas_off hν (q := fun x => Sat17.rat ϑ (om a) (toC a x))
    (Sat17.continuousOn_rat (Sat17.om_holo a) hP.isClosed (Sat17.om_ne_zero a) hϑ)
  refine (memLp_two_iff_integrable_sq_norm hm).2 (Sat17.sq_integrable hm ?_).1
  have h1 : energy (S₀ := S₀) a ϑ = ∫⁻ x, ‖Sat17.rat ϑ (om a) x‖ₑ ^ 2 ∂ν :=
    Sat17.lintegral_rat (Sat17.om_holo a) hν hP (Sat17.om_ne_zero a) (energyMeas_spec a ϑ)
  exact h1 ▸ Sat18Com.energy_ne_top a hϑ

lemma memLp_bdd {ν : Measure (Cx a)} (hν : IsEnergy (om a) ν) {q : S₀ → ℂ}
    (hq : ContinuousOn q (range p₀)ᶜ) {C : ℝ} (hC : ∀ x ∉ range p₀, ‖q x‖ ≤ C) :
    MemLp (fun x : Cx a => q x) 2 ν := by
  have := finite_energy hν
  refine MemLp.of_bound (meas_off hν hq) C ?_
  filter_upwards [Sat17.ae_notMem hν (finite_range p₀)] with x hx using hC x hx

lemma int_conj {X : Type*} [MeasurableSpace X] {ν : Measure X} {f h : X → ℂ} (hf : MemLp f 2 ν)
    (hh : MemLp h 2 ν) : Integrable (fun x => f x * conj (h x)) ν :=
  hf.integrable_mul (q := 2) (hh.star)

/-- **Stokes' formula** for the differential of a `C¹` function -/
theorem stokes_dm {ν : Measure (Cx a)} (hν : IsEnergy (om a) ν) {ϑ : OneForm (Cx a)}
    (hϑ : ∀ x, ϑ.HolomorphicAt x) {G : S₀ → ℂ} (hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G)
    (hr : ∀ x, (G x).im = 0)
    (hi : MemLp (fun x : Cx a => Sat17.gr (om a) (fun y : Cx a => (G y).re) x) 2 ν) :
    ∫ x : Cx a, Sat17.rat ϑ (om a) x *
      conj (Sat17.gr (om a) (fun y : Cx a => (G y).re) x) ∂ν = 0 := by
  let P : Set (Cx a) := range p₀
  have hP : P.Finite := finite_range p₀
  obtain ⟨ι, _, c, ρ, hc, hρc, hρ, hρs, hρ1⟩ := Sat17.exists_partition a
  refine Sat17.stokes (Sat17.om_holo a) hν hP (Sat17.om_ne_zero a) hϑ
    (u := fun y : Cx a => (G y).re) (Complex.continuous_re.comp hG.continuous) (fun x hx => ?_)
    (int_conj (memLp_rat hν hϑ) hi) hc hρc hρ hρs hρ1
  have h1 : HD G (dm G x) x := HD.of_contMDiffAt (hG x)
  have h2 : ∀ v, (dm G x v).im = 0 := fun v => by
    have h3 : G = fun y => (((G y).re : ℝ) : ℂ) := funext fun y => Complex.ext rfl (hr y)
    rw [h3, (reG hG).2]; exact Complex.ofReal_im _
  exact (isQ_hd (a := a) hx h1 h2 0).2

end Surface

section Chart

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A}

/-- `∫ ξ ∧ dG = 0` for a real closed form `ξ` that vanishes near the zeros and a real function `G`
that is zero at the zeros -/
theorem cut_dm {y : X} (C : PCh 𝔐 y) {a' : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} {f : 𝔐.S₀ ≃ₜ 𝔐.S₀}
    (hf : IsAffineHomeo (C.β y) a' 1 f)
    {Ω : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ}
    (hA : ∀ᶠ z in 𝓝 y, A z = Ω (C.e z).1 (C.e z).2) {ξ : FF 𝔐.S₀} (hξ : ξ ∈ VF 𝔐.p₀)
    (rξ : ∀ x v, (ξ x v).im = 0) {q : 𝔐.S₀ → ℂ} (hq : IsQ a' ξ q) {G : 𝔐.S₀ → ℂ}
    (hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G) (hr : ∀ x, (G x).im = 0) {ν : Measure (Cx a')}
    (hν : IsEnergy (om a') ν) :
    ∫ x : Cx a', (q x * conj (Sat17.gr (om a') (fun y : Cx a' => (G y).re) x)).im ∂ν = 0 := by
  let V : Set 𝔐.S₀ := {y | ∀ᶠ z in 𝓝 y, ξ z = 0}
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := exists_near 𝔐.spec.1 (V := V) fun i => (hξ.2 i).eventually_nhds
  let H : 𝔐.S₀ → ℂ := fun y => ((((1 - χ y) * G y).re : ℝ) : ℂ)
  have hH : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 H := by
    have h1 : ContDiff ℝ 1 fun p : ℂ × ℂ => (1 - p.1) * p.2 := by fun_prop
    exact (reG (h1.comp_contMDiff (hχ.prodMk_space hG))).1
  have hHr : ∀ x, (H x).im = 0 := fun x => Complex.ofReal_im _
  have hH0 : ∀ i, H =ᶠ[𝓝 (𝔐.p₀ i)] fun _ => 0 := fun i => by
    filter_upwards [hχ1 i] with y hy
    simp only [H, hy]; simp
  have hHV : dm H ∈ VF 𝔐.p₀ := ⟨isCl_dm hH, fun i => by
    filter_upwards [(hH0 i).eventually_nhds] with y hy
    exact ((HD.const 0 y).congr hy).dm_eq⟩
  have hHG : ∀ y ∉ V, H =ᶠ[𝓝 y] G := fun y hy => by
    filter_upwards [hχ0 y hy] with z hz
    simp only [H, hz, sub_zero, one_mul]
    exact Complex.ext rfl (hr z).symm
  have hdr : ∀ x v, (dm H x v).im = 0 := fun x v => by
    have h3 : dm H = reF (dm H) := by
      have h4 := (reG hH).2
      have h5 : (fun y => (((H y).re : ℝ) : ℂ)) = H := funext fun y => Complex.ext rfl (hHr y).symm
      rwa [h5] at h4
    rw [h3]; exact Complex.ofReal_im _
  have h1 := polar C hf hA hξ hHV rξ hdr hq (isQ_dm hH hHr) hν
  have h2 : (fun k => (fP (dm H) fun t => f (C.γ k t)).re) = 0 := funext fun k => by
    have hc := Adm.comp (C.adm k) hf
    rw [fP_dm hH hc.1]
    obtain ⟨-, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hc
    have hi' : f (C.γ k 0) = 𝔐.p₀ i := hi.symm
    have hj' : f (C.γ k 1) = 𝔐.p₀ j := hj.symm
    rw [hi', hj', (hH0 i).self_of_nhds, (hH0 j).self_of_nhds]; simp
  rw [h2, map_zero] at h1
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [Sat17.ae_notMem hν (finite_range 𝔐.p₀)] with x hx
  by_cases hxV : x ∈ V
  · have h3 : q x = 0 := hq.unique_at hx fun v => by
      rw [(show ∀ᶠ z in 𝓝 (show 𝔐.S₀ from x), ξ z = 0 from hxV).self_of_nhds]; simp
    show (q x * _).im = (q x * _).im
    rw [h3, zero_mul, zero_mul]
  · have h3 : (fun y : Cx a' => (H y).re) =ᶠ[𝓝 x] fun y : Cx a' => (G y).re :=
      (hHG x hxV).mono fun z hz => congrArg Complex.re hz
    have h4 : Sat17.gr (om a') (fun y : Cx a' => (H y).re) x =
        Sat17.gr (om a') (fun y : Cx a' => (G y).re) x := by
      have h5 : Tendsto (chartAt ℂ x).symm (𝓝 (chartAt ℂ x x)) (𝓝 x) := by
        have := ((chartAt ℂ x).continuousAt_symm
          ((chartAt ℂ x).map_source (mem_chart_source ℂ x))).tendsto
        rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at this
      unfold Sat17.gr
      rw [Sat17.cg_congr (h5.eventually h3)]
    show (q x * _).im = (q x * conj (Sat17.gr (om a') (fun y : Cx a' => (H y).re) x)).im
    rw [h4]

/-- **Riemann's bilinear relation**: `∫ Re ϑ' ∧ Re ϑ = Ω (periods of Re ϑ', periods of Re ϑ)` -/
theorem bilinear {y : X} (C : PCh 𝔐 y) {a' : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} {f : 𝔐.S₀ ≃ₜ 𝔐.S₀}
    (hf : IsAffineHomeo (C.β y) a' 1 f)
    {Ω : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ}
    (hA : ∀ᶠ z in 𝓝 y, A z = Ω (C.e z).1 (C.e z).2) {ϑ ϑ' : OneForm (Cx a')}
    (hϑ : ∀ x, ϑ.HolomorphicAt x) (hϑ' : ∀ x, ϑ'.HolomorphicAt x) {ν : Measure (Cx a')}
    (hν : IsEnergy (om a') ν) :
    ∫ x : Cx a', (Sat17.rat ϑ' (om a') x * conj (Sat17.rat ϑ (om a') x)).im ∂ν =
      Ω (fun k => (formPeriod a' ϑ' fun t => f (C.γ k t)).re)
        (fun k => (formPeriod a' ϑ fun t => f (C.γ k t)).re) := by
  -- the splitting of a real part
  have hsp : ∀ θ : OneForm (Cx a'), (∀ x, θ.HolomorphicAt x) → ∃ ξ ∈ VF 𝔐.p₀,
      (∀ x v, (ξ x v).im = 0) ∧ ∃ q, IsQ a' ξ q ∧ MemLp (fun x : Cx a' => q x) 2 ν ∧
      ∃ G : 𝔐.S₀ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G ∧ (∀ x, (G x).im = 0) ∧
        MemLp (fun x : Cx a' => Sat17.gr (om a') (fun y : Cx a' => (G y).re) x) 2 ν ∧
        (∀ᵐ x : Cx a' ∂ν, Sat17.rat θ (om a') x =
          q x + Sat17.gr (om a') (fun y : Cx a' => (G y).re) x) ∧
        ∀ k, (fP ξ fun t => f (C.γ k t)).re = (formPeriod a' θ fun t => f (C.γ k t)).re := by
    intro θ hθ
    have hcl := isCl_foF hθ
    have hrcl : IsCl (reF (foF a' θ)) := fun x => by
      obtain ⟨f, hf, hfd⟩ := hcl x
      let R : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
      refine ⟨fun x => R (f x), R.contDiff.contMDiff.contMDiffAt.comp x hf, ?_⟩
      filter_upwards [hfd] with y hy using hy.outer R.hasFDerivAt
    obtain ⟨ξ, hξ, rξ, G, hG, hGr, hG0, hu⟩ := split_real 𝔐.spec.1 hrcl
      fun x v => Complex.ofReal_im _
    obtain ⟨q, hq⟩ := exists_q a' rξ
    obtain ⟨K, hK, bK⟩ := hq.bounded hξ
    have l1 := memLp_bdd hν (hq.continuousOn hξ.1 rξ) bK
    have hae : ∀ᵐ x : Cx a' ∂ν, Sat17.rat θ (om a') x =
        q x + Sat17.gr (om a') (fun y : Cx a' => (G y).re) x := by
      filter_upwards [Sat17.ae_notMem hν (finite_range 𝔐.p₀)] with x hx
      refine (isQ_re θ).unique_at hx fun v => ?_
      rw [hu]; exact (hq.add (isQ_dm hG hGr)) x hx v
    refine ⟨ξ, hξ, rξ, q, hq, l1, G, hG, hGr, ?_, hae, fun k => ?_⟩
    · refine ((memLp_rat hν hθ).sub l1).ae_eq ?_
      filter_upwards [hae] with x hx
      show Sat17.rat θ (om a') x - q x = _
      rw [hx, add_sub_cancel_left]
    · have hc := Adm.comp (C.adm k) hf
      have h1 : fP (reF (foF a' θ)) (fun t => f (C.γ k t)) =
          ((formPeriod a' θ fun t => f (C.γ k t)).re : ℂ) := fP_reF hcl hc.1
      rw [hu, fP_add hξ.1 (isCl_dm hG) hc.1, fP_dm hG hc.1] at h1
      obtain ⟨-, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hc
      have hi' : f (C.γ k 0) = 𝔐.p₀ i := hi.symm
      have hj' : f (C.γ k 1) = 𝔐.p₀ j := hj.symm
      rw [hi', hj', hG0, hG0, sub_self, add_zero] at h1
      rw [h1, Complex.ofReal_re]
  obtain ⟨ξ₁, hξ₁, r₁, q₁, hq₁, l₁, G₁, hG₁, hr₁, m₁, e₁, p₁⟩ := hsp ϑ' hϑ'
  obtain ⟨ξ₂, hξ₂, r₂, q₂, hq₂, l₂, G₂, hG₂, hr₂, m₂, e₂, p₂⟩ := hsp ϑ hϑ
  have hP := polar C hf hA hξ₁ hξ₂ r₁ r₂ hq₁ hq₂ hν
  simp only [p₁, p₂] at hP
  rw [← hP]
  set h : Cx a' → ℂ := fun x => Sat17.rat ϑ (om a') x with hh
  set g₁ : Cx a' → ℂ := fun x => Sat17.gr (om a') (fun y : Cx a' => (G₁ y).re) x with hg₁
  set g₂ : Cx a' → ℂ := fun x => Sat17.gr (om a') (fun y : Cx a' => (G₂ y).re) x with hg₂
  have lh : MemLp h 2 ν := memLp_rat hν hϑ
  -- Stokes
  have s1 : ∫ x, (g₁ x * conj (h x)).im ∂ν = 0 := by
    have h1 := stokes_dm hν hϑ hG₁ hr₁ m₁
    have h2 : ∫ x, g₁ x * conj (h x) ∂ν = 0 := by
      have h3 := congrArg conj h1
      rw [map_zero, ← integral_conj] at h3
      rw [← h3]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show g₁ x * conj (h x) = conj (h x * conj (g₁ x))
      rw [map_mul, Complex.conj_conj, mul_comm]
    have h4 := integral_im (int_conj m₁ lh)
    have h5 : ∫ x, (g₁ x * conj (h x)).im ∂ν = (∫ x, g₁ x * conj (h x) ∂ν).im := h4
    rw [h5, h2]; rfl
  have s2 : ∫ x : Cx a', (q₁ x * conj (g₂ x)).im ∂ν = 0 := cut_dm C hf hA hξ₁ r₁ hq₁ hG₂ hr₂ hν
  have k1 : ∫ x : Cx a', (Sat17.rat ϑ' (om a') x * conj (h x)).im ∂ν =
      ∫ x : Cx a', ((q₁ x * conj (h x)).im + (g₁ x * conj (h x)).im) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [e₁] with x hx
    rw [hx, add_mul, Complex.add_im]
  have k2 : ∫ x : Cx a', (q₁ x * conj (h x)).im ∂ν =
      ∫ x : Cx a', ((q₁ x * conj (q₂ x)).im + (q₁ x * conj (g₂ x)).im) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [e₂] with x hx
    show (q₁ x * conj (Sat17.rat ϑ (om a') x)).im = _
    rw [hx, map_add, mul_add, Complex.add_im]
  have n1 : Integrable (fun x : Cx a' => (q₁ x * conj (h x)).im) ν :=
    Complex.imCLM.integrable_comp (int_conj l₁ lh)
  have n2 : Integrable (fun x : Cx a' => (g₁ x * conj (h x)).im) ν :=
    Complex.imCLM.integrable_comp (int_conj m₁ lh)
  have n3 : Integrable (fun x : Cx a' => (q₁ x * conj (q₂ x)).im) ν :=
    Complex.imCLM.integrable_comp (int_conj l₁ l₂)
  have n4 : Integrable (fun x : Cx a' => (q₁ x * conj (g₂ x)).im) ν :=
    Complex.imCLM.integrable_comp (int_conj l₁ m₂)
  refine k1.trans ((integral_add n1 n2).trans ?_)
  rw [s1, add_zero]
  refine k2.trans ((integral_add n3 n4).trans ?_)
  rw [s2, add_zero]

/-- the energy as an integral -/
lemma energy_int {a' : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} {ϑ : OneForm (Cx a')}
    (hϑ : ∀ x, ϑ.HolomorphicAt x) {ν : Measure (Cx a')} (hν : IsEnergy (om a') ν) :
    (energy (S₀ := 𝔐.S₀) a' ϑ).toReal = ∫ x, ‖Sat17.rat ϑ (om a') x‖ ^ 2 ∂ν := by
  let P : Set (Cx a') := range 𝔐.p₀
  have hP : P.Finite := finite_range 𝔐.p₀
  have h1 : energy (S₀ := 𝔐.S₀) a' ϑ = ∫⁻ x, ‖Sat17.rat ϑ (om a') x‖ₑ ^ 2 ∂ν :=
    Sat17.lintegral_rat (Sat17.om_holo a') hν hP (Sat17.om_ne_zero a') (energyMeas_spec a' ϑ)
  have h2 := (Sat17.sq_integrable (memLp_rat hν hϑ).aestronglyMeasurable
    (h1 ▸ Sat18Com.energy_ne_top a' hϑ)).2
  rw [h1, ← h2, ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _)]

/-- **the Hodge inner product is `Ω`** (tex 774–775, 799–807):
`⟨ϑ, ϑ'⟩ = Ω (periods of Re ϑ', periods of Im ϑ)` -/
theorem eInner_eq {y : X} (C : PCh 𝔐 y) {a' : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ}
    {f : 𝔐.S₀ ≃ₜ 𝔐.S₀} (hf : IsAffineHomeo (C.β y) a' 1 f)
    {Ω : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ}
    (hA : ∀ᶠ z in 𝓝 y, A z = Ω (C.e z).1 (C.e z).2) {ϑ ϑ' : OneForm (Cx a')}
    (hϑ : ∀ x, ϑ.HolomorphicAt x) (hϑ' : ∀ x, ϑ'.HolomorphicAt x) :
    Sat18Com.eInner a' ϑ ϑ' =
      Ω (fun k => (formPeriod a' ϑ' fun t => f (C.γ k t)).re)
        (fun k => (formPeriod a' ϑ fun t => f (C.γ k t)).im) := by
  have hν : IsEnergy (X := Cx a') (om a') (energyMeas (S₀ := 𝔐.S₀) a' a'.ω) :=
    energyMeas_spec a' a'.ω
  set ν : Measure (Cx a') := energyMeas (S₀ := 𝔐.S₀) a' a'.ω
  have hθ : ∀ x, (((-Complex.I) • ϑ : OneForm (Cx a'))).HolomorphicAt x := fun x =>
    (hϑ x).const_smul _
  have h1 := bilinear C hf hA hθ hϑ' hν
  have h2 : ∀ δ, (formPeriod a' ((-Complex.I) • ϑ) δ).re = (formPeriod a' ϑ δ).im := fun δ => by
    have : formPeriod a' ((-Complex.I) • ϑ) δ = (-Complex.I) * formPeriod a' ϑ δ :=
      fP_smul (-Complex.I) (foF a' ϑ) δ
    rw [this]; simp
  simp only [h2] at h1
  rw [← h1]
  show ((energy (S₀ := 𝔐.S₀) a' (ϑ + ϑ')).toReal - (energy (S₀ := 𝔐.S₀) a' ϑ).toReal -
    (energy (S₀ := 𝔐.S₀) a' ϑ').toReal) / 2 = _
  have hs : ∀ x, (ϑ + ϑ' : OneForm (Cx a')).HolomorphicAt x := fun x => (hϑ x).add (hϑ' x)
  have e1 := energy_int hϑ hν
  have e2 := energy_int hϑ' hν
  have e3 := energy_int hs hν
  have i1 := (memLp_two_iff_integrable_sq_norm (memLp_rat hν hϑ).aestronglyMeasurable).1
      (memLp_rat hν hϑ)
  have i2 := (memLp_two_iff_integrable_sq_norm (memLp_rat hν hϑ').aestronglyMeasurable).1
      (memLp_rat hν hϑ')
  have i3 := (memLp_two_iff_integrable_sq_norm (memLp_rat hν hs).aestronglyMeasurable).1
      (memLp_rat hν hs)
  have e4 : (energy (S₀ := 𝔐.S₀) a' (ϑ + ϑ')).toReal = _ := e3
  have i4 : Integrable (fun x => ‖Sat17.rat (ϑ + ϑ') (om a') x‖ ^ 2 -
    ‖Sat17.rat ϑ (om a') x‖ ^ 2) ν := i3.sub i1
  rw [e1, e2, e4, ← integral_sub i3 i1, ← integral_sub i4 i2, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h3 : Sat17.rat (ϑ + ϑ') (om a') x = Sat17.rat ϑ (om a') x + Sat17.rat ϑ' (om a') x := by
    unfold Sat17.rat; rw [OneForm.coeff_add, Pi.add_apply, add_div]
  have h4 : Sat17.rat ((-Complex.I) • ϑ) (om a') x = -Complex.I * Sat17.rat ϑ (om a') x := by
    unfold Sat17.rat; rw [OneForm.coeff_const_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  show (‖Sat17.rat (ϑ + ϑ') (om a') x‖ ^ 2 - ‖Sat17.rat ϑ (om a') x‖ ^ 2 -
    ‖Sat17.rat ϑ' (om a') x‖ ^ 2) / 2 =
      (Sat17.rat ϑ' (om a') x * conj (Sat17.rat ((-Complex.I) • ϑ) (om a') x)).im
  rw [h3, h4]
  generalize Sat17.rat ϑ (om a') x = z
  generalize Sat17.rat ϑ' (om a') x = w
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring

end Chart

end Sat19Com
end RationalBilliards
