/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.QuotientMapCharts
import RationalBilliards.Strata.FlatAreaAffine

/-!
# The level cover over the stratum whose zeros have no names

Paper v14, tex 219–224, 752–756.  Two surfaces of the level cover are the same point of the stratum
`H(κ)` of the paper if an isomorphism carries one to the other and permutes the zeros
(`Sat20U.UEquiv`).

* `Sat20U.exists_partner`: the partners under one permutation `σ` of the zeros depend continuously
  on the surface; `partner_limit`: a limit of surfaces with a partner has a partner;
* `Sat21.isProperMap_uproj`: the level cover is proper over the stratum; `t2Space_uStr`: the stratum
  is a Hausdorff space;
* `Sat20U.uLocus_eq`: `uLocus 𝔐 y` is the preimage on the cover of the orbit closure of `y` in the
  stratum; it is closed and a finite union of loci with labelled zeros (`uLocus_eq_iUnion`);
* `Sat20U.closure_eq_of_mem_uLocus`: if `y` lies in `M = closure (SL(2, ℝ) • x₀)` and `x₀` in the
  locus of `y`, then the orbit closure of `y` is `M`: the dichotomy that the proof of Theorem 1.10
  uses.

No `sorry`, no axiom of its own.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups Matrix Dynamics

namespace RationalBilliards
namespace Sat20U

open Sec13 Sat11Top Sat12Com Cx Sat13 Moduli

set_option linter.unusedSectionVars false

/-! ## Homeomorphisms that permute the zeros, on forms -/

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

namespace PermHomeo

variable {σ τ : Equiv.Perm (Fin m)} {α β δ : TranslationStructure S₀ p₀ κ}
  {B C : Matrix (Fin 2) (Fin 2) ℝ} {f g : S₀ ≃ₜ S₀}

lemma isScale (h : PermHomeo σ α β 1 f) : IsScale 1 α β f where
  continuous := f.continuous
  smooth := h.smooth
  notMem _ hx := h.notMem hx
  form x hx v := by
    have h1 := h.form x hx v
    rw [Matrix.one_mulVec] at h1
    rw [Complex.ofReal_one, one_mul]
    exact Complex.ext (congrFun h1 0) (congrFun h1 1)

/-- `f` is `C¹` everywhere and pulls the form back -/
lemma c1 (h : PermHomeo σ α β 1 f) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f ∧ pul f (cv β) = cv α := by
  obtain ⟨h1, h2⟩ := h.isScale.contMDiff
  refine ⟨h1, funext fun x => ContinuousLinearMap.ext fun v => ?_⟩
  have := h2 x v
  rw [Complex.ofReal_one, one_mul] at this
  exact this

lemma of_pul (h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f) (h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f.symm)
    (hp : ∀ i, f (p₀ i) = p₀ (σ i)) (h : pul f (cv β) = cv α) : PermHomeo σ α β 1 f where
  map_marked := hp
  smooth := h1.contMDiffOn
  smooth_symm := h2.contMDiffOn
  form x _ v := by
    rw [Matrix.one_mulVec]
    have e : β.complexCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α.complexCovector x v :=
      congrArg (fun η : FF S₀ => η x v) h
    rw [TranslationStructure.realCovector_def, TranslationStructure.realCovector_def, e]

/-- a small change of both forms -/
lemma add (h : PermHomeo σ α β 1 f) {ξ : FF S₀} {α' β' : TranslationStructure S₀ p₀ κ}
    (hb : cv β' = cv β + ξ) (ha : cv α' = cv α + pul f ξ) : PermHomeo σ α' β' 1 f := by
  refine of_pul h.c1.1 h.symm_one.c1.1 h.map_marked ?_
  rw [hb, pul_add, h.c1.2, ha]

lemma pul_mem (h : PermHomeo σ α β 1 f) {ξ : FF S₀} (hξ : ξ ∈ VF p₀) : pul f ξ ∈ VF p₀ := by
  refine ⟨hξ.1.pul h.c1.1, fun i => ?_⟩
  have h1 : Tendsto f (𝓝 (p₀ i)) (𝓝 (p₀ (σ i))) := by
    have := f.continuous.tendsto (p₀ i)
    rwa [h.map_marked] at this
  filter_upwards [h1.eventually (hξ.2 (σ i))] with y hy
  rw [pul, hy, ContinuousLinearMap.zero_comp]

lemma bdd (h : PermHomeo σ α β 1 f) {c : ℝ} {ξ : FF S₀} (hs : Bdd β c ξ) :
    Bdd α c (pul f ξ) := fun x v => by
  rw [← h.c1.2]; exact hs (f x) (dm f x v)

end PermHomeo

open TauCeti.RiemannSurface in
/-- **An affine homeomorphism with linear part `B` multiplies the flat area by `|det B|`.** -/
theorem flatArea_perm {σ : Equiv.Perm (Fin m)} {α β : TranslationStructure S₀ p₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} {f : S₀ ≃ₜ S₀} (hf : PermHomeo σ α β B f) :
    flatArea β = ENNReal.ofReal |B.det| * flatArea α := by
  have h1 : IsEnergy (X := Cx α) (om α) (energyMeas (S₀ := S₀) α α.ω) := energyMeas_spec α α.ω
  have h2 : IsEnergy (X := Cx β) (om β) (energyMeas (S₀ := S₀) β β.ω) :=
    energyMeas_spec β β.ω
  refine energy_homeo (X := Cx α) (Y := Cx β) h1 h2 f (finite_range p₀) (abs_nonneg _) ?_
  intro z hz w hw u hu hp hfu
  change Zs α z u ∉ range p₀ at hp
  have hd1 := ((contMDiffAt_Zs hz hu).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hd2 := ((contMDiffAt_Z hw (y := f (Zs α z u)) hfu).mdifferentiableAt
    one_ne_zero).hasMFDerivAt
  have hd3 := HasMFDerivAt.comp u
    (HasMFDerivAt.comp (Zs α z u) hd2 (hf.mdifferentiableAt hp).hasMFDerivAt) hd1
  let D : ℂ →L[ℝ] ℂ := ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z β w) (f (Zs α z u))).comp
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (Zs α z u))).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Zs α z) u)
  refine ⟨D, hd3.hasFDerivAt, ?_⟩
  set b : ℂ := (om β).coeff w (Z β w (f (Zs α z u))) with hb
  set a : ℂ := (om α).coeff z u with ha
  have key : ∀ v : ℂ, b * D v = matC B (a * v) := by
    intro v
    let v' : ℂ := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Zs α z) u) v
    have e1 : ![_, _] = B.mulVec ![_, _] := hf.form (Zs α z u) hp v'
    have e2 := matC_apply B e1
    rw [cov_coeff hz (Zs_mem hu), mfderiv_Z_Zs hz hu, Z_Zs hu] at e2
    rw [ha, e2]
    exact (cov_coeff hw hfu _).symm
  have hdet : ‖b‖ ^ 2 * D.det = B.det * ‖a‖ ^ 2 := by
    have e3 : ((ContinuousLinearMap.toSpanSingleton ℂ b).restrictScalars ℝ : ℂ →L[ℝ] ℂ).comp D =
        (matC B).comp ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ) :=
      ContinuousLinearMap.ext fun v => by
        have := key v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
        rw [mul_comm, this, mul_comm v a]
    have e4 := congrArg ContinuousLinearMap.det e3
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp] at e4
    have e5 := det_mul_complex b
    have e6 := det_mul_complex a
    have e7 := matC_det B
    simp only [ContinuousLinearMap.det] at e5 e6 e7
    rw [e5, e6, e7] at e4
    exact e4
  have h3 := congrArg abs hdet
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖b‖), abs_of_nonneg (sq_nonneg ‖a‖)] at h3
  rw [mul_comm]
  exact h3

section PIso

variable {σ τ : Equiv.Perm (Fin m)} {α β δ : TranslationStructure S₀ p₀ κ}

/-- the definition written out, as `IsMarkedDiffeoEquiv` with a permutation -/
theorem pIso_iff : PIso σ α β ↔ ∃ f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀,
    (∀ i, f (p₀ i) = p₀ (σ i)) ∧ ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      β.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α.realCovector x v := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨⟨f.toEquiv, hf.c1.1, hf.symm_one.c1.1⟩, hf.map_marked, fun x v => ?_⟩
    have e : β.complexCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α.complexCovector x v :=
      congrArg (fun η : FF S₀ => η x v) hf.c1.2
    rw [TranslationStructure.realCovector_def, TranslationStructure.realCovector_def]
    exact congrArg (fun c : ℂ => ![c.re, c.im]) e
  · rintro ⟨f, hf, hfω⟩
    exact ⟨f.toHomeomorph, hf, f.contMDiff.contMDiffOn, f.symm.contMDiff.contMDiffOn,
      fun x _ v => (hfω x v).trans (Matrix.one_mulVec _).symm⟩

lemma PIso.area (h : PIso σ α β) : flatArea β = flatArea α := by
  obtain ⟨f, h⟩ := h
  simpa using flatArea_perm h

end PIso

end Surface

/-! ## Two facts on invariant sets -/

section Abs

variable {Y : Type*} [TopologicalSpace Y] [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]

section Dich

variable {Γ : Type*} [Group Γ] [Finite Γ] [MulAction Γ Y]

/-- (D) the saturation -/
def sat (Γ : Type*) [Group Γ] [MulAction Γ Y] (s : Set Y) : Set Y := {z | ∃ γ : Γ, γ • z ∈ s}

/-- **the dichotomy for finitely many translates** -/
theorem closure_eq_of_mem_sat (hc : ∀ γ : Γ, Continuous fun z : Y => γ • z)
    (hcomm : ∀ (γ : Γ) (h : SL(2, ℝ)) (z : Y), γ • h • z = h • γ • z) {x₀ y : Y}
    (hy : y ∈ closure (MulAction.orbit SL(2, ℝ) x₀))
    (hx : x₀ ∈ sat Γ (closure (MulAction.orbit SL(2, ℝ) y))) :
    closure (MulAction.orbit SL(2, ℝ) y) = closure (MulAction.orbit SL(2, ℝ) x₀) := by
  have hinv : ∀ (x z : Y), z ∈ closure (MulAction.orbit SL(2, ℝ) x) →
      closure (MulAction.orbit SL(2, ℝ) z) ⊆ closure (MulAction.orbit SL(2, ℝ) x) :=
    fun x z hz => by
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨h, rfl⟩
    have h1 : MapsTo (fun w : Y => h • w) (MulAction.orbit SL(2, ℝ) x)
        (MulAction.orbit SL(2, ℝ) x) := by
      rintro _ ⟨k, rfl⟩; exact ⟨h * k, mul_smul h k x⟩
    exact h1.closure (continuous_const_smul h) hz
  obtain ⟨γ, hγ⟩ := hx
  set M := closure (MulAction.orbit SL(2, ℝ) x₀)
  set N := closure (MulAction.orbit SL(2, ℝ) y)
  have hNM : N ⊆ M := hinv _ _ hy
  -- `γ` maps `M` into `N`
  have hMN : ∀ z ∈ M, γ • z ∈ N := fun z hz => by
    have h1 : MapsTo (fun w : Y => γ • w) (MulAction.orbit SL(2, ℝ) x₀)
        (MulAction.orbit SL(2, ℝ) (γ • x₀)) := by
      rintro _ ⟨k, rfl⟩
      exact ⟨k, (hcomm γ k x₀).symm⟩
    exact hinv _ _ hγ (h1.closure (hc γ) hz)
  refine subset_antisymm hNM fun z hz => ?_
  have hpow : ∀ n : ℕ, γ ^ n • z ∈ M := fun n => by
    induction n with
    | zero => simpa using hz
    | succ n ih => rw [pow_succ', mul_smul]; exact hNM (hMN _ ih)
  have hn : 0 < orderOf γ := orderOf_pos γ
  have h1 := hMN _ (hpow (orderOf γ - 1))
  rwa [← mul_smul, ← pow_succ', Nat.sub_add_cancel hn, pow_orderOf_eq_one, one_smul] at h1

end Dich

end Abs

/-! ## Partners in the stratum -/

section Stratum

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {σ : Equiv.Perm (Fin m)}

/-- partners have the same area -/
lemma Partner.area {x y : X} (h : Partner 𝔐 σ x y) (hx : A x = 1) : A y = 1 := by
  have h1 := PIso.area h
  rw [flatArea_eq, flatArea_eq, hx, ENNReal.ofReal_one, ENNReal.ofReal_eq_one] at h1
  exact h1

/-- **the partner depends continuously on the surface** -/
theorem exists_partner {x₀ y₀ : X} (h : Partner 𝔐 σ x₀ y₀) :
    ∃ ℓ : X → X, ℓ x₀ = y₀ ∧ ContinuousAt ℓ x₀ ∧ ∀ᶠ x in 𝓝 x₀, Partner 𝔐 σ x (ℓ x) := by
  obtain ⟨C, -⟩ := exists_pCh 𝔐 (chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) x₀)
    (mem_chart_source (PeriodSpace (abelianPeriodDim g m)) x₀)
  obtain ⟨D, -⟩ := exists_pCh 𝔐 (chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) y₀)
    (mem_chart_source (PeriodSpace (abelianPeriodDim g m)) y₀)
  obtain ⟨f, hf⟩ : PIso σ⁻¹ (D.β y₀) (C.β x₀) :=
    ((PIso.symm h).congr_left (D.eqv _ D.mem).symm).congr_right (C.eqv _ C.mem).symm
  obtain ⟨θ, hθ, hdθ, -⟩ := exists_dual C
  obtain ⟨ε, B, hB⟩ := exists_linFam 𝔐.spec.1 (C.β x₀) hθ
  obtain ⟨r, hr, hrep⟩ := rep D
  let M : Fin (abelianPeriodDim g m) → Fin (abelianPeriodDim g m) → ℂ :=
    fun j i => fP (θ i) fun t => f (D.γ j t)
  have hpr : ∀ v, D.pr (pul f (lin θ v)) = mL M v := fun v => by
    funext j
    rw [PCh.pr, fP_pul hf.c1.1 (D.adm j).1]
    exact fP_lin (fun i => (hθ i).1) v (hf.c1.1.comp (D.adm j).1)
  have hM0 : mL M 0 = 0 := map_zero _
  have hZ := D.Z_near.self_of_nhds
  refine ⟨fun x => D.Z (mL M (C.E x - C.E x₀)), ?_, ?_, ?_⟩
  · simp only [sub_self, hM0]; exact D.Z_zero
  · have h1 : ContinuousAt (fun x => mL M (C.E x - C.E x₀)) x₀ :=
      (mL_cont M).continuousAt.comp ((C.E_cont C.mem).sub continuousAt_const)
    have h2 : ContinuousAt D.Z (mL M (C.E x₀ - C.E x₀)) := by
      rw [sub_self, hM0]; exact hZ.1
    exact ContinuousAt.comp (f := fun x => mL M (C.E x - C.E x₀)) h2 h1
  · have hv : Tendsto (fun x => C.E x - C.E x₀) (𝓝 x₀) (𝓝 0) := by
      have := (C.E_cont C.mem).tendsto.sub_const (C.E x₀)
      rwa [sub_self] at this
    have h0 : ∀ r > 0, ∀ᶠ u in 𝓝 (0 : Fin (abelianPeriodDim g m) → ℂ), ‖u‖ < r :=
      fun r hr => by
        filter_upwards [ball_mem_nhds (0 : Fin _ → ℂ) hr] with v hv using mem_ball_zero_iff.1 hv
    have hT : Tendsto (mL M) (𝓝 0) (𝓝 0) := by
      have := (mL_cont M).tendsto 0
      rwa [hM0] at this
    filter_upwards [hv.eventually (rep_dual C hθ hdθ hB), C.Z_E, hv.eventually (h0 _ hB.pos),
      hv.eventually (hT.eventually (h0 _ hr))] with x h1 h2 h3 h4
    rw [h2] at h1
    set v := C.E x - C.E x₀
    have hsm : Small (D.β y₀) (pul f (lin θ v)) := hf.bdd (c := 1 / 2) (hB.small v h3)
    obtain ⟨b, hb⟩ := exists_add 𝔐.spec.1 (D.β y₀) (hf.pul_mem (lin_mem hθ v)) hsm
    have h5 := hrep _ (hf.pul_mem (lin_mem hθ v)) hsm (by rw [hpr]; exact h4) b hb
    rw [hpr] at h5
    have h6 : PIso σ⁻¹ b (B v) := ⟨f, hf.add (hB.cv_eq v h3) hb⟩
    have h7 := ((h6.congr_left h5.symm).congr_right h1.symm).symm
    rwa [inv_inv] at h7

/-- **a limit of surfaces with a partner has a partner** -/
theorem partner_limit {y : ℕ → X} {y₀ : X} (hy : Tendsto y atTop (𝓝 y₀)) {z : ℕ → X}
    (hc : ∃ᶠ n in atTop, Partner 𝔐 σ (y n) (z n)) : ∃ w, Partner 𝔐 σ y₀ w := by
  obtain ⟨C, -⟩ := exists_pCh 𝔐 (chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) y₀)
    (mem_chart_source (PeriodSpace (abelianPeriodDim g m)) y₀)
  obtain ⟨θ, hθ, hdθ, -⟩ := exists_dual C
  obtain ⟨ε, B, hB⟩ := exists_linFam 𝔐.spec.1 (C.β y₀) hθ
  obtain ⟨ε₁, hε₁, hbd⟩ := exists_bdd (C.β y₀) hθ (c := 1 / 10) (by norm_num)
  have hv : Tendsto (fun n => C.E (y n) - C.E y₀) atTop (𝓝 0) := by
    have := ((C.E_cont C.mem).tendsto.comp hy).sub_const (C.E y₀)
    rwa [sub_self] at this
  have h0 : ∀ r > 0, ∀ᶠ u in 𝓝 (0 : Fin (abelianPeriodDim g m) → ℂ), ‖u‖ < r :=
    fun r hr => by
      filter_upwards [ball_mem_nhds (0 : Fin _ → ℂ) hr] with v hv using mem_ball_zero_iff.1 hv
  obtain ⟨n, hn, ⟨h1, h2⟩, h3, h4⟩ := (hc.and_eventually
    (((hv.eventually (rep_dual C hθ hdθ hB)).and (hy.eventually C.Z_E)).and
      (hv.eventually ((h0 _ hB.pos).and (h0 _ hε₁))))).exists
  rw [h2] at h1
  set u := C.E (y n) - C.E y₀
  obtain ⟨f, hf⟩ : PIso σ⁻¹ (𝔐.α (z n)) (B u) := (PIso.symm hn).congr_right h1
  have hψ := lin_mem hθ u
  set ψ := lin θ u with hψd
  have hcv : cv (B u) = cv (C.β y₀) + ψ := hB.cv_eq _ h3
  have hb1 : Bdd (C.β y₀) (1 / 10) ψ := hbd _ h4
  have hb2 : Bdd (B u) (1 / 9) ψ := fun x v => by
    have e1 := hb1 x v
    have e4 : cv (B u) x v = cv (C.β y₀) x v + ψ x v := congrArg (fun η : FF 𝔐.S₀ => η x v) hcv
    have e2 : ‖cv (C.β y₀) x v‖ ≤ ‖cv (B u) x v‖ + ‖ψ x v‖ := by
      have e3 : cv (C.β y₀) x v = cv (B u) x v - ψ x v := by rw [e4]; ring
      rw [e3]; exact norm_sub_le _ _
    linarith
  have hη : ∀ i : Fin 1, (fun _ : Fin 1 => pul f ψ) i ∈ VF 𝔐.p₀ := fun _ => hf.pul_mem hψ
  let v : unitInterval → Fin 1 → ℂ := fun t _ => ((-(t : ℝ) : ℝ) : ℂ)
  have hvs : ∀ t, Small (𝔐.α (z n)) (lin (fun _ : Fin 1 => pul f ψ) (v t)) := fun t x w => by
    rw [lin_apply, Fin.sum_univ_one, norm_mul]
    have e1 := hf.bdd hb2 x w
    have e2 : ‖v t 0‖ ≤ 1 := by
      simp only [v]
      rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg t.2.1]; exact t.2.2
    have e3 := mul_le_mul e2 e1 (norm_nonneg _) zero_le_one
    have e4 := norm_nonneg (cv (𝔐.α (z n)) x w)
    linarith
  choose b hb using fun t => exists_add 𝔐.spec.1 (𝔐.α (z n)) (lin_mem hη (v t)) (hvs t)
  have hv0 : lin (fun _ : Fin 1 => pul f ψ) (v 0) = 0 := by
    funext x; ext w; rw [lin_apply, Fin.sum_univ_one]; simp [v]
  have hv1 : lin (fun _ : Fin 1 => pul f ψ) (v 1) = pul f (-ψ) := by
    funext x; ext w
    rw [lin_apply, Fin.sum_univ_one]
    change v 1 0 * ψ (f x) (dm f x w) = -(ψ (f x) (dm f x w))
    simp [v]
  obtain ⟨c, -, -, hce⟩ := 𝔐.spec.2.2.2.2.2.1 (z n) b
    (family (𝔐.α (z n)) (fun i => (hη i).1) (g := v) (by simp only [v]; fun_prop) hb)
    (equiv_of_cv (by rw [hb, hv0, add_zero]))
  have h5 : PIso σ⁻¹ (b 1) (C.β y₀) := ⟨f, hf.add (ξ := -ψ) (by rw [hcv]; abel)
    (by rw [hb 1, hv1])⟩
  have h6 := ((h5.congr_left (hce 1).symm).congr_right (C.eqv _ C.mem)).symm
  rw [inv_inv] at h6
  exact ⟨_, h6⟩

/-! ## The unit area locus -/

/-- a sequence of partners of a convergent sequence has a convergent subsequence -/
theorem partner_tendsto (G : 𝔐.CoverGeom) {x : ℕ → unitAreaLocus A} {x₀ : unitAreaLocus A}
    (hx : Tendsto x atTop (𝓝 x₀)) {z : ℕ → unitAreaLocus A}
    (hc : ∀ n, Partner 𝔐 σ (x n : X) (z n : X)) :
    ∃ (w : unitAreaLocus A) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 w) ∧
      Partner 𝔐 σ (x₀ : X) (w : X) := by
  have hx' : Tendsto (fun n => (x n : X)) atTop (𝓝 (x₀ : X)) :=
    (continuous_subtypeVal.tendsto x₀).comp hx
  obtain ⟨w₀, hw₀⟩ := partner_limit hx' (z := fun n => (z n : X))
    (Eventually.frequently (Eventually.of_forall hc))
  obtain ⟨ℓ, hℓ0, hℓc, hℓ⟩ := exists_partner hw₀
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx'.eventually hℓ)
  let u : ℕ → unitAreaLocus A := fun n =>
    ⟨ℓ (x (n + N)), (hN _ (Nat.le_add_left N n)).area (x (n + N)).2⟩
  have hu : Tendsto u atTop (𝓝 ⟨w₀, hw₀.area x₀.2⟩) := by
    refine tendsto_subtype_rng.2 ?_
    have h1 : Tendsto (fun n => ℓ (x n)) atTop (𝓝 (ℓ x₀)) := hℓc.tendsto.comp hx'
    rw [hℓ0] at h1
    exact h1.comp (tendsto_add_atTop_nat N)
  have hγ : ∀ n, ∃ γ : G.Γ, γ • u n = z (n + N) := fun n =>
    (G.equiv_iff _ _).1 ((hN _ (Nat.le_add_left N n)).unique (hc (n + N)))
  choose γ hγ using hγ
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀, ∃ᶠ n in atTop, γ n = γ₀ := by
    by_contra hno
    push Not at hno
    obtain ⟨n, hn⟩ := (Filter.eventually_all.2 hno).exists
    exact hn _ rfl
  obtain ⟨φ, hφ, hh⟩ := extraction_of_frequently_atTop hγ₀
  refine ⟨γ₀ • ⟨w₀, hw₀.area x₀.2⟩, fun n => φ n + N, fun a b hab =>
    Nat.add_lt_add_right (hφ hab) N, ?_, ?_⟩
  · have h1 := ((G.continuous_deck γ₀).tendsto _).comp (hu.comp hφ.tendsto_atTop)
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← hγ, hh]
  · exact hw₀.congr_right ((G.equiv_iff _ _).2 ⟨γ₀, rfl⟩)

/-- partners of the points of an orbit closure lie in the orbit closure of a partner -/
theorem partner_closure (G : 𝔐.CoverGeom) {x z x' : unitAreaLocus A}
    (h : Partner 𝔐 σ (x : X) (z : X)) (hx' : x' ∈ closure (MulAction.orbit SL(2, ℝ) x)) :
    ∃ z' ∈ closure (MulAction.orbit SL(2, ℝ) z), Partner 𝔐 σ (x' : X) (z' : X) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.1 hx'
  choose k hk using hu
  obtain ⟨w, φ, -, hw, hp⟩ := partner_tendsto G hl (z := fun n => k n • z) fun n => by
    rw [← hk n]; exact h.smul (k n)
  exact ⟨w, mem_closure_of_tendsto hw (Eventually.of_forall fun n => ⟨k (φ n), rfl⟩), hp⟩

/-- the points with a partner form an open set: a point has a partner if its orbit closure
contains a point with one -/
theorem partner_of_closure {x x' z' : unitAreaLocus A}
    (hx' : x' ∈ closure (MulAction.orbit SL(2, ℝ) x)) (h : Partner 𝔐 σ (x' : X) (z' : X)) :
    ∃ z : unitAreaLocus A, Partner 𝔐 σ (x : X) (z : X) := by
  obtain ⟨ℓ, -, -, hℓ⟩ := exists_partner h
  obtain ⟨u, hu, k, rfl⟩ := mem_closure_iff_nhds.1 hx' _
    (continuous_subtypeVal.continuousAt.eventually hℓ)
  have h1 : Partner 𝔐 σ ((k • x : unitAreaLocus A) : X) _ := hu
  let w : unitAreaLocus A := ⟨_, h1.area (k • x).2⟩
  have h2 : Partner 𝔐 σ ((k • x : unitAreaLocus A) : X) (w : X) := h1
  refine ⟨k⁻¹ • w, ?_⟩
  have h3 : Partner 𝔐 σ ((k⁻¹ • k • x : unitAreaLocus A) : X) ((k⁻¹ • w : unitAreaLocus A) : X) :=
    h2.smul k⁻¹
  rwa [inv_smul_smul] at h3

theorem isClosed_uLocus (G : 𝔐.CoverGeom) (y : unitAreaLocus A) : IsClosed (uLocus 𝔐 y) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  refine IsSeqClosed.isClosed fun z z₀ hz hl => ?_
  choose x hx σ h using hz
  obtain ⟨τ, hτ⟩ : ∃ τ, ∃ᶠ n in atTop, σ n = τ := by
    by_contra hno
    push Not at hno
    obtain ⟨n, hn⟩ := (Filter.eventually_all.2 hno).exists
    exact hn _ rfl
  obtain ⟨φ, hφ, hh⟩ := extraction_of_frequently_atTop hτ
  obtain ⟨w, ψ, -, hw, hp⟩ := partner_tendsto G (σ := τ⁻¹) (hl.comp hφ.tendsto_atTop)
    (z := x ∘ φ) fun n => by
      have := (h (φ n)).symm
      rwa [hh] at this
  exact ⟨w, isClosed_closure.mem_of_tendsto hw (Eventually.of_forall fun n => hx _), _, hp.symm⟩

/-- **`uLocus` is the preimage of the orbit closure in the stratum with unlabelled zeros** -/
theorem uLocus_eq (G : 𝔐.CoverGeom) (y : unitAreaLocus A) : uLocus 𝔐 y =
    (Quotient.mk (uSetoid 𝔐)) ⁻¹'
      closure (Quotient.mk (uSetoid 𝔐) '' MulAction.orbit SL(2, ℝ) y) := by
  have hq : Topology.IsQuotientMap (Quotient.mk (uSetoid 𝔐)) := isQuotientMap_quotient_mk'
  refine subset_antisymm ?_ ?_
  · rintro z ⟨x, hx, h⟩
    have h1 : Quotient.mk (uSetoid 𝔐) z = Quotient.mk (uSetoid 𝔐) x := Quotient.sound h.symm
    rw [mem_preimage, h1]
    exact (mapsTo_image _ _).closure hq.continuous hx
  · have h2 : (Quotient.mk (uSetoid 𝔐)) ⁻¹' (Quotient.mk (uSetoid 𝔐) '' uLocus 𝔐 y) =
        uLocus 𝔐 y := by
      refine subset_antisymm ?_ (subset_preimage_image _ _)
      rintro z ⟨w, ⟨x, hx, h⟩, hw⟩
      exact ⟨x, hx, h.trans (Quotient.exact hw)⟩
    have h3 : IsClosed (Quotient.mk (uSetoid 𝔐) '' uLocus 𝔐 y) := by
      rw [← hq.isClosed_preimage, h2]; exact isClosed_uLocus G y
    have h4 := closure_minimal (image_mono (f := Quotient.mk (uSetoid 𝔐))
      (s := MulAction.orbit SL(2, ℝ) y) (t := uLocus 𝔐 y) (by
        rintro _ ⟨k, rfl⟩; exact smul_mem_uLocus (mem_uLocus y) k)) h3
    exact (preimage_mono h4).trans h2.le

/-- the loci of the unlabelled stratum are the images of those of the labelled one -/
lemma uLocus_eq_saturate (y : unitAreaLocus A) : uLocus 𝔐 y =
    {z : unitAreaLocus A | ∃ x ∈ 𝔐.saturate (closure (MulAction.orbit SL(2, ℝ) y)),
      UEquiv 𝔐 (x : X) (z : X)} := by
  ext z
  constructor
  · rintro ⟨x, hx, h⟩; exact ⟨x, 𝔐.subset_saturate _ hx, h⟩
  · rintro ⟨x, ⟨w, hw, hwx⟩, h⟩; exact ⟨w, hw, (UEquiv.of_equiv hwx).trans h⟩

/-- **the dichotomy**: if `y ∈ M = closure (SL(2, ℝ) • x₀)` and `x₀` lies in the locus of `y`, then
the orbit closure of `y` is `M` -/
theorem closure_eq_of_mem_uLocus (G : 𝔐.CoverGeom) {x₀ y : unitAreaLocus A}
    (hy : y ∈ closure (MulAction.orbit SL(2, ℝ) x₀)) (hx : x₀ ∈ uLocus 𝔐 y) :
    closure (MulAction.orbit SL(2, ℝ) y) = closure (MulAction.orbit SL(2, ℝ) x₀) := by
  have hinv : ∀ (x z : unitAreaLocus A), z ∈ closure (MulAction.orbit SL(2, ℝ) x) →
      closure (MulAction.orbit SL(2, ℝ) z) ⊆ closure (MulAction.orbit SL(2, ℝ) x) :=
    fun x z hz => by
      refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨h, rfl⟩
      exact BackwardMoments.smul_mem_orbitClosure (g := g) (κ := κ) x h z hz
  obtain ⟨x, hxy, σ, h⟩ := hx
  -- the partners of `x₀` under the powers of `σ⁻¹`, each in the orbit closure of the one before
  have hstep : ∀ n : ℕ, ∃ u v : unitAreaLocus A, Partner 𝔐 (σ⁻¹ ^ (n + 1)) (x₀ : X) (v : X) ∧
      Partner 𝔐 σ⁻¹ (u : X) (v : X) ∧ v ∈ closure (MulAction.orbit SL(2, ℝ) u) ∧
      v ∈ closure (MulAction.orbit SL(2, ℝ) x) := fun n => by
    induction n with
    | zero =>
      exact ⟨x₀, x, by simpa using h.symm, h.symm, hinv _ _ hy hxy,
        subset_closure (MulAction.mem_orbit_self x)⟩
    | succ n ih =>
      obtain ⟨u, v, h1, h2, h3, h4⟩ := ih
      obtain ⟨w, hw, hp⟩ := partner_closure G h2 h3
      refine ⟨v, w, ?_, hp, hw, hinv _ _ h4 hw⟩
      have := PIso.trans h1 hp
      rwa [← pow_succ'] at this
  obtain ⟨-, v, h1, -, -, h4⟩ := hstep (orderOf σ⁻¹ - 1)
  rw [Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one] at h1
  have h5 : 𝔐.Equiv (x₀ : X) (v : X) := pIso_one.1 h1
  obtain ⟨γ, hγ⟩ := (G.equiv_iff _ _).1 h5
  exact closure_eq_of_mem_sat (Γ := G.Γ) G.continuous_deck G.smul_comm hy
    ⟨γ, by rw [hγ]; exact hinv _ _ hxy h4⟩

/-- **the locus of `y` is a finite union of loci of the stratum with labelled zeros** -/
theorem uLocus_eq_iUnion (G : 𝔐.CoverGeom) (y : unitAreaLocus A) :
    ∃ (S : Finset (Equiv.Perm (Fin m))) (w : Equiv.Perm (Fin m) → unitAreaLocus A), S.Nonempty ∧
      uLocus 𝔐 y = ⋃ σ ∈ S, 𝔐.saturate (closure (MulAction.orbit SL(2, ℝ) (w σ))) := by
  classical
  let w : Equiv.Perm (Fin m) → unitAreaLocus A := fun σ =>
    if h : ∃ z : unitAreaLocus A, Partner 𝔐 σ (y : X) (z : X) then h.choose else y
  have hw : ∀ σ, (∃ z : unitAreaLocus A, Partner 𝔐 σ (y : X) (z : X)) →
      Partner 𝔐 σ (y : X) (w σ : X) := fun σ h => by
    simp only [w, h, ↓reduceDIte]; exact h.choose_spec
  refine ⟨Finset.univ.filter fun σ => ∃ z : unitAreaLocus A, Partner 𝔐 σ (y : X) (z : X), w,
    ⟨1, by simpa using ⟨(y : X), y.2, pIso_one.2 (SurfaceModel.Equiv.refl 𝔐 (y : X))⟩⟩, ?_⟩
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨x, hx, σ, h⟩
    have h1 := partner_of_closure hx h
    obtain ⟨z', hz', h'⟩ := partner_closure G (hw σ h1) hx
    exact ⟨σ, h1, z', hz', h'.unique h⟩
  · rintro ⟨σ, h1, z', hz', h'⟩
    obtain ⟨x, hx, h⟩ := partner_closure G (hw σ h1).symm hz'
    exact ⟨x, hx, σ, by simpa using (h.symm).congr_right h'⟩

end Stratum

end Sat20U

namespace Sat21

open Moduli Sat20U

/-- a proper image of a Hausdorff space is a Hausdorff space -/
theorem t2Space_of_isProperMap {Y U : Type*} [TopologicalSpace Y] [TopologicalSpace U]
    {q : Y → U} [T2Space Y] (hq : IsProperMap q) (hs : Function.Surjective q) :
    T2Space U := by
  refine ⟨fun u v huv => ?_⟩
  have hc : ∀ w, IsCompact (q ⁻¹' {w}) := fun w => hq.isCompact_preimage isCompact_singleton
  have hd : Disjoint (q ⁻¹' {u}) (q ⁻¹' {v}) := by
    refine disjoint_left.2 fun y h1 h2 => huv ?_
    exact (mem_singleton_iff.1 h1).symm.trans h2
  obtain ⟨O, O', hO, hO', h1, h2, h3⟩ := SeparatedNhds.of_isCompact_isCompact (hc u) (hc v) hd
  have key : ∀ {W : Set Y}, IsOpen W → IsOpen (q '' Wᶜ)ᶜ := fun hW =>
    (hq.isClosedMap _ hW.isClosed_compl).isOpen_compl
  refine ⟨_, _, key hO, key hO', ?_, ?_, disjoint_left.2 fun w hw hw' => ?_⟩
  · rintro ⟨y, hy, hyu⟩; exact hy (h1 hyu)
  · rintro ⟨y, hy, hyv⟩; exact hy (h2 hyv)
  · obtain ⟨y, rfl⟩ := hs w
    exact disjoint_left.1 h3 (by_contra fun h => hw ⟨y, h, rfl⟩)
      (by_contra fun h => hw' ⟨y, h, rfl⟩)

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A}

/-- the sets saturated for the names of the zeros -/
theorem isClosed_usat (G : 𝔐.CoverGeom) {F : Set (unitAreaLocus A)} (hF : IsClosed F) :
    IsClosed {z : unitAreaLocus A | ∃ x ∈ F, UEquiv 𝔐 (x : X) (z : X)} := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  refine IsSeqClosed.isClosed fun z z₀ hz hl => ?_
  choose x hx σ h using hz
  obtain ⟨τ, hτ⟩ : ∃ τ, ∃ᶠ n in atTop, σ n = τ := by
    by_contra hno
    push Not at hno
    obtain ⟨n, hn⟩ := (Filter.eventually_all.2 hno).exists
    exact hn _ rfl
  obtain ⟨φ, hφ, hh⟩ := extraction_of_frequently_atTop hτ
  obtain ⟨w, ψ, -, hw, hp⟩ := partner_tendsto G (σ := τ⁻¹) (hl.comp hφ.tendsto_atTop)
    (z := x ∘ φ) fun n => by
      have := (h (φ n)).symm
      rwa [hh] at this
  exact ⟨w, hF.mem_of_tendsto hw (Eventually.of_forall fun n => hx _), _, hp.symm⟩

/-- **the level cover is proper over the stratum** (tex 752–756) -/
theorem isProperMap_uproj (G : 𝔐.CoverGeom) : IsProperMap (uproj 𝔐) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨continuous_uproj 𝔐, fun F hF => ?_, fun u => ?_⟩
  · rw [← (isQuotientMap_uproj 𝔐).isClosed_preimage]
    convert isClosed_usat G hF using 1
    ext z
    constructor
    · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (uproj_eq_iff 𝔐).1 h⟩
    · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (uproj_eq_iff 𝔐).2 h⟩
  · obtain ⟨x, rfl⟩ := (isQuotientMap_uproj 𝔐).surjective u
    have h1 : uproj 𝔐 ⁻¹' {uproj 𝔐 x} =
        ⋃ σ : Equiv.Perm (Fin m), {z : unitAreaLocus A | Partner 𝔐 σ (x : X) (z : X)} := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun h => ((uproj_eq_iff 𝔐).1 h).symm, fun h => (uproj_eq_iff 𝔐).2 (UEquiv.symm h)⟩
    rw [h1]
    refine (finite_iUnion fun σ => ?_).isCompact
    rcases eq_empty_or_nonempty {z : unitAreaLocus A | Partner 𝔐 σ (x : X) (z : X)} with h | ⟨z, hz⟩
    · rw [h]; exact finite_empty
    · refine (finite_range fun γ : G.Γ => γ • z).subset fun w hw => ?_
      exact (G.equiv_iff z w).1 (Partner.unique hz hw)

/-- the stratum is a Hausdorff space -/
theorem t2Space_uStr (G : 𝔐.CoverGeom) : T2Space (UStr 𝔐) :=
  t2Space_of_isProperMap (isProperMap_uproj G) (isQuotientMap_uproj 𝔐).surjective

/-- **the affine invariant manifolds on the cover** (`Sat20U.uLocus`) -/
theorem uproj_preimage_closure (G : 𝔐.CoverGeom) (x : unitAreaLocus A) :
    uproj 𝔐 ⁻¹' closure (MulAction.orbit SL(2, ℝ) (uproj 𝔐 x)) = uLocus 𝔐 x := by
  rw [uLocus_eq G x]
  change _ = uproj 𝔐 ⁻¹' closure (uproj 𝔐 '' MulAction.orbit SL(2, ℝ) x)
  congr 2
  ext z
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨h • x, ⟨h, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩; exact ⟨h, rfl⟩

/-- the surfaces that have a partner for a given permutation of the zeros are all or none (the level
cover is connected) -/
theorem partner_all (G : 𝔐.CoverGeom) {σ : Equiv.Perm (Fin m)} {x z : unitAreaLocus A}
    (h : Partner 𝔐 σ (x : X) (z : X)) (y : unitAreaLocus A) :
    ∃ w : unitAreaLocus A, Partner 𝔐 σ (y : X) (w : X) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have : ConnectedSpace (unitAreaLocus A) := hS.connected_unitArea
  let D : Set (unitAreaLocus A) := {y | ∃ w : unitAreaLocus A, Partner 𝔐 σ (y : X) (w : X)}
  have hc : IsClosed D := by
    refine IsSeqClosed.isClosed fun y y₀ hy hl => ?_
    choose w hw using hy
    obtain ⟨w₀, -, -, -, h0⟩ := partner_tendsto G hl hw
    exact ⟨w₀, h0⟩
  have ho : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨w, hw⟩
    obtain ⟨ℓ, -, -, hℓ⟩ := exists_partner hw
    filter_upwards [continuous_subtypeVal.continuousAt.eventually hℓ] with u hu
    exact ⟨⟨_, hu.area u.2⟩, hu⟩
  have h1 : D = univ := IsClopen.eq_univ ⟨hc, ho⟩ ⟨x, z, h⟩
  have h2 : y ∈ D := h1 ▸ mem_univ y
  exact h2

end Sat21
end RationalBilliards
