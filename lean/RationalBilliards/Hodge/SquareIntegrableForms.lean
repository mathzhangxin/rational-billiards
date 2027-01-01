/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.DirichletCompetitor
import RationalBilliards.Hodge.DirichletPrinciple

/-!
# The Hilbert space of the square integrable forms of one surface

A real square integrable form is `Re (f ω)`, `f ∈ L²(ν; ℂ)`, and the Hodge star is multiplication
by `-i`. There is a closed real subspace `E` (the closure of the exact forms) such that `E`, `i E`
and the harmonic forms are orthogonal and span, and the energy of a harmonic form on an affine
image is at most that of any competitor `Re ϑ + x`, `x ∈ E`. Used for the invariance of `𝒱_a` under
the star (tex 801–804).
-/

open MeasureTheory Set Filter Topology Metric Dynamics
open scoped ENNReal Manifold Real MatrixGroups ComplexConjugate

namespace RationalBilliards
namespace Sat19St

set_option linter.unusedSectionVars false

open TauCeti.RiemannSurface Sat11Top Sat12Com Sat13 Sat17 Cx Sec13 Sat19Com Moduli

section Lin

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a : TranslationStructure S₀ p₀ κ}

/-- the real `C¹` functions that are locally constant near the zeros -/
def GG (p₀ : Fin m → S₀) : Set (S₀ → ℂ) :=
  {G | ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G ∧ (∀ x, (G x).im = 0) ∧ dm G ∈ VF p₀}

lemma dm_real {G : S₀ → ℂ} (hG : G ∈ GG p₀) (x : S₀) (v : ℂ) : (dm G x v).im = 0 := by
  have h3 : dm G = reF (dm G) := by
    have h4 := (reG hG.1).2
    have h5 : (fun y => (((G y).re : ℝ) : ℂ)) = G := funext fun y => Complex.ext rfl (hG.2.1 y).symm
    rwa [h5] at h4
  rw [h3]; exact Complex.ofReal_im _

/-- the gradient -/
noncomputable def gG (a : TranslationStructure S₀ p₀ κ) (G : S₀ → ℂ) : Cx a → ℂ :=
  gr (om a) fun y : Cx a => (G y).re

lemma gG_mem {ν : Measure (Cx a)} (hν : IsEnergy (om a) ν) {G : S₀ → ℂ} (hG : G ∈ GG p₀) :
    MemLp (gG a G) 2 ν := by
  have hq := isQ_dm (a := a) hG.1 hG.2.1
  obtain ⟨K, hK, bK⟩ := hq.bounded hG.2.2
  exact memLp_bdd hν (hq.continuousOn hG.2.2.1 (dm_real hG)) bK

lemma dm_add {G G' : S₀ → ℂ} (h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G)
    (h' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G') : dm (G + G') = dm G + dm G' := by
  funext x
  exact (HD.of_contMDiffAt ((h.add h') x)).unique
    ((HD.of_contMDiffAt (h x)).add (HD.of_contMDiffAt (h' x)))

lemma dm_smul {G : S₀ → ℂ} (h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G) (c : ℝ) :
    dm (fun x => (c : ℂ) * G x) = (c : ℂ) • dm G ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 fun x => (c : ℂ) * G x := by
  have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 fun x => (c : ℂ) * G x := by
    have : ContDiff ℝ 1 fun z : ℂ => (c : ℂ) * z := by fun_prop
    exact this.contMDiff.comp h
  refine ⟨?_, h1⟩
  funext x
  exact (HD.of_contMDiffAt (h1 x)).unique ((HD.of_contMDiffAt (h x)).const_smul (c : ℂ))

lemma diff_ch {G : S₀ → ℂ} (hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G) (x : Cx a) :
    DifferentiableAt ℝ (fun w => (G ((chartAt ℂ x).symm w)).re) (chartAt ℂ x x) := by
  have hWa : chartAt ℂ x ∈ atlas ℂ (Cx a) := chart_mem_atlas ℂ _
  have h1 := contMDiffAt_Zs hWa ((chartAt ℂ x).map_source (mem_chart_source ℂ x))
  exact Complex.reCLM.differentiableAt.comp _
    (((hG _).comp _ h1).contDiffAt.differentiableAt one_ne_zero)

lemma gG_add {G G' : S₀ → ℂ} (h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G)
    (h' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G') : gG a (G + G') = gG a G + gG a G' := by
  funext x
  show cg _ _ / _ = cg _ _ / _ + cg _ _ / _
  rw [← add_div]
  congr 1
  exact cg_add (diff_ch h x) (diff_ch h' x)

lemma gG_smul {G : S₀ → ℂ} (h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G) (c : ℝ) :
    gG a (fun x => (c : ℂ) * G x) = fun x => (c : ℂ) * gG a G x := by
  funext x
  show cg _ _ / _ = _ * (cg _ _ / _)
  rw [← mul_div_assoc]
  congr 1
  have h1 : (fun w => ((c : ℂ) * G ((chartAt ℂ x).symm w)).re) =
      fun w => c * (G ((chartAt ℂ x).symm w)).re := funext fun w => by simp
  show cg (fun w => ((c : ℂ) * G ((chartAt ℂ x).symm w)).re) _ = _
  rw [h1]
  refine cg_of_hasFDerivAt ((diff_ch h x).hasFDerivAt.const_mul c) fun v => ?_
  rw [smul_apply, fderiv_eq_cg, smul_eq_mul, mul_assoc, Complex.re_ofReal_mul]

lemma GG_add {G G' : S₀ → ℂ} (h : G ∈ GG p₀) (h' : G' ∈ GG p₀) : G + G' ∈ GG p₀ :=
  ⟨h.1.add h'.1, fun x => by rw [Pi.add_apply, Complex.add_im, h.2.1, h'.2.1, add_zero],
    by rw [dm_add h.1 h'.1]; exact Submodule.add_mem _ h.2.2 h'.2.2⟩

lemma GG_smul {G : S₀ → ℂ} (h : G ∈ GG p₀) (c : ℝ) : (fun x => (c : ℂ) * G x) ∈ GG p₀ :=
  ⟨(dm_smul h.1 c).2, fun x => by rw [Complex.im_ofReal_mul, h.2.1, mul_zero],
    by rw [(dm_smul h.1 c).1]; exact Submodule.smul_mem _ _ h.2.2⟩

lemma GG_zero : (0 : S₀ → ℂ) ∈ GG p₀ := by
  refine ⟨contMDiff_const, fun x => rfl, ?_⟩
  have : dm (0 : S₀ → ℂ) = 0 := funext fun x =>
    (HD.of_contMDiffAt (contMDiff_const.contMDiffAt)).unique (HD.const 0 x)
  rw [this]; exact Submodule.zero_mem _

/-- the exact forms -/
noncomputable def ex0 {ν : Measure (Cx a)} (hν : IsEnergy (om a) ν) : Submodule ℝ (Lp ℂ 2 ν) where
  carrier := {x | ∃ (G : S₀ → ℂ) (hG : G ∈ GG p₀), x = MemLp.toLp _ (gG_mem hν hG)}
  add_mem' := by
    rintro _ _ ⟨G, hG, rfl⟩ ⟨G', hG', rfl⟩
    refine ⟨_, GG_add hG hG', ?_⟩
    rw [← MemLp.toLp_add]
    congr 1
    exact (gG_add hG.1 hG'.1).symm
  zero_mem' := by
    refine ⟨_, GG_zero, ?_⟩
    refine (Lp.ext ?_).symm
    filter_upwards [(gG_mem hν (GG_zero (p₀ := p₀))).coeFn_toLp, Lp.coeFn_zero ℂ 2 ν] with x h1 h2
    rw [h1, h2]
    exact gr_eq_zero (Eventually.of_forall fun _ => rfl)
  smul_mem' := by
    rintro c _ ⟨G, hG, rfl⟩
    refine ⟨_, GG_smul hG c, ?_⟩
    refine Lp.ext ?_
    filter_upwards [(gG_mem hν (GG_smul hG c)).coeFn_toLp, (gG_mem hν hG).coeFn_toLp,
      Lp.coeFn_smul c (MemLp.toLp _ (gG_mem hν hG))] with x h1 h2 h3
    rw [h1, h3, Pi.smul_apply, h2, gG_smul hG.1 c]
    exact (Complex.real_smul).symm

/-- the closure of the exact forms -/
noncomputable def exF {ν : Measure (Cx a)} (hν : IsEnergy (om a) ν) : Submodule ℝ (Lp ℂ 2 ν) :=
  (ex0 hν).topologicalClosure

/-- the function of a holomorphic form -/
noncomputable def FF1 {ν : Measure (Cx a)} (hν : IsEnergy (om a) ν) {ϑ : OneForm (Cx a)}
    (hϑ : ∀ x, ϑ.HolomorphicAt x) : Lp ℂ 2 ν := MemLp.toLp _ (memLp_rat hν hϑ)

lemma inner_lp {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f g : Y → ℂ} (hf : MemLp f 2 ν)
    (hg : MemLp g 2 ν) : inner ℝ (MemLp.toLp f hf) (MemLp.toLp g hg) =
      (∫ x, g x * conj (f x) ∂ν).re := by
  rw [L2.inner_def]
  refine Eq.trans ?_ (integral_re (int_conj hg hf))
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2, Complex.inner]
  rfl

lemma I_toLp {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : Y → ℂ} (hf : MemLp f 2 ν) :
    Complex.I • MemLp.toLp f hf = MemLp.toLp (fun x => Complex.I * f x) (hf.const_mul _) := by
  refine Lp.ext ?_
  filter_upwards [hf.coeFn_toLp, (hf.const_mul Complex.I).coeFn_toLp,
    Lp.coeFn_smul Complex.I (MemLp.toLp f hf)] with x h1 h2 h3
  rw [h3, h2, Pi.smul_apply, h1, smul_eq_mul]

/-- a vector orthogonal to the exact forms is orthogonal to their closure -/
lemma ortho_cl {ν : Measure (Cx a)} (hν : IsEnergy (om a) ν) (T : Lp ℂ 2 ν →L[ℝ] ℝ)
    (h : ∀ (G : S₀ → ℂ) (hG : G ∈ GG p₀), T (MemLp.toLp _ (gG_mem hν hG)) = 0) :
    ∀ x ∈ exF hν, T x = 0 := by
  have h1 : exF hν ≤ LinearMap.ker T.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ T.isClosed_ker
    rintro _ ⟨G, hG, rfl⟩
    exact h G hG
  exact fun x hx => h1 hx

/-- multiplication by `i` -/
noncomputable def Im1 {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) : Lp ℂ 2 ν →L[ℝ] Lp ℂ 2 ν :=
  (Complex.I • ContinuousLinearMap.id ℂ (Lp ℂ 2 ν)).restrictScalars ℝ

/-- **the harmonic forms are orthogonal to the exact and to the coexact forms** -/
theorem harm_ex {ν : Measure (Cx a)} (hν : IsEnergy (om a) ν) {ϑ : OneForm (Cx a)}
    (hϑ : ∀ x, ϑ.HolomorphicAt x) : ∀ x ∈ exF hν,
      inner ℝ (FF1 hν hϑ) x = 0 ∧ inner ℝ (FF1 hν hϑ) (Complex.I • x) = 0 := by
  have h0 : ∀ (G : S₀ → ℂ) (hG : G ∈ GG p₀), ∫ x : Cx a, rat ϑ (om a) x * conj (gG a G x) ∂ν = 0 :=
    fun G hG => stokes_dm hν hϑ hG.1 hG.2.1 (gG_mem hν hG)
  intro x hx
  constructor
  · refine ortho_cl hν (innerSL ℝ (FF1 hν hϑ)) (fun G hG => ?_) x hx
    show inner ℝ (FF1 hν hϑ) _ = 0
    rw [real_inner_comm, FF1, inner_lp, h0 G hG, Complex.zero_re]
  · refine ortho_cl hν ((innerSL ℝ (FF1 hν hϑ)).comp (Im1 ν)) (fun G hG => ?_) x hx
    have key : inner ℝ (FF1 hν hϑ) (Complex.I • MemLp.toLp _ (gG_mem hν hG)) = 0 := ?_
    · exact key
    rw [real_inner_comm, FF1, I_toLp, inner_lp]
    have : ∫ x : Cx a, rat ϑ (om a) x * conj (Complex.I * gG a G x) ∂ν = 0 := by
      have h1 : (fun x : Cx a => rat ϑ (om a) x * conj (Complex.I * gG a G x)) =
          fun x => -Complex.I * (rat ϑ (om a) x * conj (gG a G x)) := by
        funext x; rw [map_mul, Complex.conj_I]; ring
      rw [h1, integral_const_mul, h0 G hG, mul_zero]
    rw [this, Complex.zero_re]

/-- **a form orthogonal to the exact and the coexact forms is harmonic** -/
theorem harm_of_ortho {ν : Measure (Cx a)} (hν : IsEnergy (om a) ν) {h : Lp ℂ 2 ν}
    (h1 : ∀ x ∈ exF hν, inner ℝ h x = 0) (h2 : ∀ x ∈ exF hν, inner ℝ h (Complex.I • x) = 0) :
    ∃ (ϑ : OneForm (Cx a)) (hϑ : ∀ x, ϑ.HolomorphicAt x), FF1 hν hϑ = h := by
  have hlp : MemLp (h : Cx a → ℂ) 2 ν := Lp.memLp h
  obtain ⟨ϑ, hϑ, he⟩ := weak_holo hν hlp fun G g1 g2 g3 => by
    have hG : G ∈ GG p₀ := ⟨g1, g2, g3⟩
    have hm : MemLp.toLp _ (gG_mem hν hG) ∈ exF hν :=
      Submodule.le_topologicalClosure _ ⟨G, hG, rfl⟩
    have e1 := h1 _ hm
    have e2 := h2 _ hm
    have h3 : MemLp.toLp _ hlp = h := Lp.toLp_coeFn h hlp
    rw [← h3, real_inner_comm, inner_lp] at e1
    rw [← h3, real_inner_comm, I_toLp, inner_lp] at e2
    refine Complex.ext e1 ?_
    have h4 : (fun x : Cx a => (h : Cx a → ℂ) x * conj (Complex.I * gG a G x)) =
        fun x => -Complex.I * ((h : Cx a → ℂ) x * conj (gG a G x)) := by
      funext x; rw [map_mul, Complex.conj_I]; ring
    rw [h4, integral_const_mul] at e2
    have e3 : (∫ x : Cx a, (h : Cx a → ℂ) x * conj (gG a G x) ∂ν).im = 0 := by simpa using e2
    exact e3
  refine ⟨ϑ, hϑ, Lp.ext ?_⟩
  filter_upwards [he, (memLp_rat hν hϑ).coeFn_toLp] with x h5 h6
  exact h6.trans h5

/-- `∫ |tw B (f)|²` is continuous in `f` -/
lemma tw_cont {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} (B : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous fun f : Lp ℂ 2 ν => ∫ x, ‖tw B (f x)‖ ^ 2 ∂ν := by
  let T₀ : ℂ →ₗ[ℝ] ℂ :=
    { toFun := tw B
      map_add' := tw_add B
      map_smul' := fun c k => by
        unfold tw
        rw [RingHom.id_apply, smul_mul_assoc, smul_mul_assoc, Complex.smul_re, Complex.smul_re,
          Complex.real_smul]
        simp only [smul_eq_mul]
        push_cast; ring }
  let T : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap T₀
  have h1 : ∀ f : Lp ℂ 2 ν, ∫ x, ‖tw B (f x)‖ ^ 2 ∂ν = ‖T.compLpL 2 ν f‖ ^ 2 := fun f => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [T.coeFn_compLp f] with x hx
    have : (T.compLpL 2 ν f) x = tw B (f x) := hx
    rw [this, real_inner_self_eq_norm_sq]
  simp only [h1]
  exact ((T.compLpL 2 ν).continuous.norm.pow 2)

/-- **Dirichlet's principle, for the closure of the exact forms** -/
theorem dirichlet_ex {α : TranslationStructure S₀ p₀ κ} {B : SL(2, ℝ)} {φ : S₀ ≃ₜ S₀}
    (hφ : IsAffineHomeo α a B.val φ) {ϑ : OneForm (Cx a)} {ϑ' : OneForm (Cx α)}
    (hϑ : ∀ x, ϑ.HolomorphicAt x) (hϑ' : ∀ x, ϑ'.HolomorphicAt x) (i : Fin m)
    (hper : ∀ γ, IsRelPath p₀ κ i i γ →
      (formPeriod a ϑ (φ ∘ γ)).re - (formPeriod α ϑ' γ).re = 0)
    {ν : Measure (Cx a)} (hν : IsEnergy (om a) ν) (hfin' : energy (S₀ := S₀) α ϑ' ≠ ⊤) :
    ∀ x ∈ exF hν, (energy (S₀ := S₀) α ϑ').toReal ≤
      ∫ y, ‖tw B.val ((FF1 hν hϑ + x : Lp ℂ 2 ν) y)‖ ^ 2 ∂ν := by
  have hc : IsClosed {x : Lp ℂ 2 ν | (energy (S₀ := S₀) α ϑ').toReal ≤
      ∫ y, ‖tw B.val ((FF1 hν hϑ + x : Lp ℂ 2 ν) y)‖ ^ 2 ∂ν} :=
    isClosed_le continuous_const ((tw_cont B.val).comp (continuous_const.add continuous_id))
  have h1 : ((ex0 hν : Submodule ℝ (Lp ℂ 2 ν)) : Set (Lp ℂ 2 ν)) ⊆ {x : Lp ℂ 2 ν |
      (energy (S₀ := S₀) α ϑ').toReal ≤
        ∫ y, ‖tw B.val ((FF1 hν hϑ + x : Lp ℂ 2 ν) y)‖ ^ 2 ∂ν} := by
    rintro _ ⟨G, hG, rfl⟩
    have h2 := dirichlet_add hφ hϑ hϑ' i hper hν hfin' hG.1 (memLp_rat hν hϑ) (gG_mem hν hG)
    refine (ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ => sq_nonneg _) h2).trans
      (le_of_eq (integral_congr_ae ?_))
    filter_upwards [(memLp_rat hν hϑ).coeFn_toLp, (gG_mem hν hG).coeFn_toLp,
      Lp.coeFn_add (FF1 hν hϑ) (MemLp.toLp _ (gG_mem hν hG))] with x h3 h4 h5
    rw [h5, Pi.add_apply, h4]
    show _ = ‖tw B.val ((MemLp.toLp _ (memLp_rat hν hϑ) : Lp ℂ 2 ν) x + _)‖ ^ 2
    rw [h3]; rfl
  exact fun x hx => closure_minimal h1 hc hx

end Lin

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A}

/-- **the exact and the coexact forms are orthogonal** -/
theorem ex_coex {y : X} (C : PCh 𝔐 y) {a' : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ}
    {f : 𝔐.S₀ ≃ₜ 𝔐.S₀} (hf : IsAffineHomeo (C.β y) a' 1 f)
    {Ω : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ}
    (hA : ∀ᶠ z in 𝓝 y, A z = Ω (C.e z).1 (C.e z).2) {ν : Measure (Cx a')}
    (hν : IsEnergy (om a') ν) : ∀ x ∈ exF hν, ∀ z ∈ exF hν, inner ℝ x (Complex.I • z) = 0 := by
  have h0 : ∀ (G : 𝔐.S₀ → ℂ) (hG : G ∈ GG 𝔐.p₀) (G' : 𝔐.S₀ → ℂ) (hG' : G' ∈ GG 𝔐.p₀),
      inner ℝ (MemLp.toLp _ (gG_mem hν hG)) (Complex.I • MemLp.toLp _ (gG_mem hν hG')) = 0 := by
    intro G hG G' hG'
    rw [I_toLp, inner_lp]
    have h1 := cut_dm C hf hA hG'.2.2 (dm_real hG') (isQ_dm hG'.1 hG'.2.1) hG.1 hG.2.1 hν
    have i1 : Integrable (fun x : Cx a' => gG a' G' x * conj (gG a' G x)) ν :=
      int_conj (gG_mem hν hG') (gG_mem hν hG)
    have h2 : (∫ x : Cx a', gG a' G' x * conj (gG a' G x) ∂ν).im = 0 :=
      (integral_im i1).symm.trans h1
    have h3 : (fun x : Cx a' => Complex.I * gG a' G' x * conj (gG a' G x)) =
        fun x => Complex.I * (gG a' G' x * conj (gG a' G x)) := by funext x; ring
    rw [h3, integral_const_mul, Complex.I_mul_re, h2, neg_zero]
  have h1 : ∀ (G : 𝔐.S₀ → ℂ) (hG : G ∈ GG 𝔐.p₀), ∀ z ∈ exF hν,
      inner ℝ (MemLp.toLp _ (gG_mem hν hG)) (Complex.I • z) = 0 := fun G hG => by
    let T : Lp ℂ 2 ν →L[ℝ] ℝ := (innerSL ℝ (MemLp.toLp _ (gG_mem hν hG))).comp (Im1 ν)
    have hT : ∀ z, T z = inner ℝ (MemLp.toLp _ (gG_mem hν hG)) (Complex.I • z) := fun z => rfl
    have h2 := ortho_cl hν T fun G' hG' => (hT _).trans (h0 G hG G' hG')
    exact fun z hz => (hT z).symm.trans (h2 z hz)
  intro x hx z hz
  let T : Lp ℂ 2 ν →L[ℝ] ℝ := innerSL ℝ (Complex.I • z)
  have hT : ∀ x, T x = inner ℝ (Complex.I • z) x := fun x => rfl
  have h2 := ortho_cl hν T fun G hG => (hT _).trans ((real_inner_comm _ _).trans (h1 G hG z hz))
  exact (real_inner_comm _ _).trans ((hT x).symm.trans (h2 x hx))

end Sat19St
end RationalBilliards
