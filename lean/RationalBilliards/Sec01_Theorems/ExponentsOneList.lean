/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.HodgeNormExponents

/-!
# Theorem 1.11 with one list of exponents

Paper v14, tex 494–505.  Two statements of the simplicity of the spectrum of the Kontsevich–Zorich
cocycle on `𝒱_a` are proved in earlier files: in period charts (`KZ.SimpleSpectrum`) and for the
Hodge norm (`Sat20.theorem_1_11_hodge`).  Here both hold with the same numbers
`χ = (1, λ₁, …, λ_n, -λ_n, …, -λ₁, -1)`, and each `χ i` is the rate of a nonzero class.  As there
are `dim 𝒱_a = 2 n + 2` different rates, each of them has multiplicity one.

* `exists_spec_all`: `Sat19St.exists_spec` with the clause that each exponent occurs (the same
  proof; the classes come from the splitting of the multiplicative ergodic theorem);
* `SimpleWith`: the condition of `KZ.SimpleSpectrum` for given numbers;
* **`theorem_1_11`**.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat19St

open Dynamics Moduli Thm18 Sat11Top Sec13 Sat13 Cx TauCeti.RiemannSurface Sat19Com Sat17 Ruelle79

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}

variable {μ : Measure (unitAreaLocus A)} (C : CovDat (mkData 𝔐) μ)

set_option maxHeartbeats 1000000 in
/-- **the Lyapunov spectrum on `𝒱_a`** (tex 488–492) for the marked cover: `Sat19St.exists_spec`
with the clause that each exponent is the rate of a nonzero class -/
theorem exists_spec_all (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    {σ : unitAreaLocus A → C.mc.Mt} (hσ : Measurable σ)
    (hσ' : ∀ x ∈ μ.support, C.mc.pr (σ x) = x) :
    ∃ Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ, ∀ᵐ x ∂μ,
      (∀ a : Fin C.mc.V₀.N → ℝ, a ≠ 0 → ∃ i, Tendsto (fun n : ℕ =>
        Real.log (nq C (SL2.aSL n • σ x) a) / n) atTop (𝓝 (Sp.χ i))) ∧
      ∀ i, ∃ a : Fin C.mc.V₀.N → ℝ, a ≠ 0 ∧ Tendsto (fun n : ℕ =>
        Real.log (nq C (SL2.aSL n • σ x) a) / n) atTop (𝓝 (Sp.χ i)) := by
  classical
  have hprob : IsProbabilityMeasure μ := hμ.2.1
  have hsng := Sat19Br.ae_sng C.mc hμ
  obtain ⟨S, hSm, hSu, hSe⟩ := exists_frame C
  obtain ⟨T, hTm, hTu, hTb, hTi, hTn⟩ := exists_coc C hSm hSu hSe hσ hσ'
  let τ : unitAreaLocus A ≃ᵐ unitAreaLocus A := MeasurableEquiv.smul (SL2.aSL 1)
  have hτ : MeasurePreserving τ μ μ :=
    ⟨τ.measurable, Thm18.hinvR_of_affine (g := g) (κ := κ) μ hμ _⟩
  obtain ⟨D⟩ := Sat19Met.met (unitAreaLocus A) μ τ hτ _ T hTm hTu
    (integrable_logPlusNorm hTm hTb) (integrable_logPlusNorm (measurable_inv_comp hTm) hTi)
  have hΔ : ∀ᵐ x ∂μ, x ∈ D.Δ := by rw [ae_iff]; exact D.null_compl
  have hpol := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hτerg : Ergodic τ μ := ergodic_aSL_one μ
  obtain ⟨s₀, lam₀, m₀, hconst⟩ := D.ergodic_const hτerg
  have hne : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨x₀, hx₀, hs₀, hl₀⟩ := (hΔ.and hconst).exists
  -- the statement at one point and one chart
  let P : unitAreaLocus A → OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)) →
      Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) →
      (Fin (s₀ + 1) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)) → Prop := fun x e V E =>
    KZ.IsTangentSpace A μ.support e (x : X) V ∧
      E 0 = V ⊓ KZ.relDirections A e (x : X) ∧ E (Fin.last s₀) = V ∧ Monotone E ∧
      (∀ j : Fin s₀, Module.finrank ℝ (E j.succ) = Module.finrank ℝ (E j.castSucc) + m₀ j) ∧
      ∀ (j : Fin s₀) (v : Fin (abelianPeriodDim g m) → ℝ), v ∈ E j.succ → v ∉ E j.castSucc →
        KZ.HasForwardExponent A e (x : X) v (lam₀ j)
  have hP : ∀ᵐ (x : unitAreaLocus A) ∂μ,
      ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, (x : X) ∈ e.source →
      ∃ VE : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) ×
        (Fin (s₀ + 1) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)), P x e VE.1 VE.2 := by
    filter_upwards [hsng, hΔ, hconst] with x hx hxΔ hxc
    intro e he hxe
    obtain ⟨hs, hl⟩ := hxc
    have hpx : C.mc.pr (σ x) = x := hσ' x hx.1
    obtain ⟨V, π₀, U, Cc, htan, hU, hxU, hπV₀, hπK₀, hcmp⟩ := exists_cmp C (p := σ x)
      (by rw [hpx]; exact hx) he (by rw [hpx]; exact hxe)
    rw [hpx] at htan hxU hπK₀ hcmp
    set π := (S (σ x)).mulVecLin ∘ₗ π₀ with hπdef
    have hπa : ∀ v, π v = S (σ x) *ᵥ π₀ v := fun _ => rfl
    have hSi : ∀ b, S (σ x) *ᵥ b = 0 → b = 0 := fun b hb => by
      have h1 : (S (σ x))⁻¹ *ᵥ (S (σ x) *ᵥ b) = b := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hSu _), Matrix.one_mulVec]
      rw [← h1, hb, Matrix.mulVec_zero]
    have hπV : V.map π = ⊤ := by
      rw [hπdef, Submodule.map_comp, hπV₀, Submodule.map_top, LinearMap.range_eq_top]
      exact fun c => ⟨(S (σ x))⁻¹ *ᵥ c, by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hSu _),
          Matrix.one_mulVec]⟩
    have hπK : ∀ v ∈ V, π v = 0 ↔ v ∈ KZ.relDirections A e (x : X) := fun v hv => by
      rw [← hπK₀ v hv, hπa]
      exact ⟨hSi _, fun h => by rw [h, Matrix.mulVec_zero]⟩
    have hπK' : ∀ v ∈ V, π v = 0 ↔ v ∈ V ⊓ KZ.relDirections A e (x : X) := fun v hv =>
      ⟨fun h => ⟨hv, (hπK v hv).1 h⟩, fun h => (hπK v hv).2 h.2⟩
    have hdim := finrank_inf_comap V (V ⊓ KZ.relDirections A e (x : X)) π hπV hπK' inf_le_left
    refine ⟨(V, fun j => V ⊓ (D.fwd x j).comap π), htan, ?_, ?_, ?_, ?_, ?_⟩
    · show V ⊓ (D.fwd x 0).comap π = _
      rw [D.fwd_zero]
      ext v
      constructor
      · rintro ⟨h1, h2⟩; exact (hπK' v h1).1 h2
      · intro h; exact ⟨h.1, (hπK' v h.1).2 h⟩
    · show V ⊓ (D.fwd x (Fin.last s₀ : ℕ)).comap π = _
      rw [Fin.val_last, ← hs, D.fwd_top hxΔ, Submodule.comap_top, inf_top_eq]
    · intro a b hab
      exact inf_le_inf_left _ (Submodule.comap_mono (D.fwd_mono x hab))
    · intro j
      have hj : (j : ℕ) < D.s x := by rw [hs]; exact j.2
      show Module.finrank ℝ (V ⊓ (D.fwd x (j.succ : ℕ)).comap π : Submodule ℝ _) =
        Module.finrank ℝ (V ⊓ (D.fwd x (j.castSucc : ℕ)).comap π : Submodule ℝ _) + _
      rw [hdim, hdim, Fin.val_succ, Fin.val_castSucc, D.finrank_fwd_succ hxΔ hj, (hl j j.2).2,
        add_assoc]
    · intro j v hv1 hv0
      have hj : (j : ℕ) < D.s x := by rw [hs]; exact j.2
      have hv : v ∈ V := hv1.1
      have h1 : π v ∈ D.fwd x ((j : ℕ) + 1) := hv1.2
      have h0 : π v ∉ D.fwd x (j : ℕ) := fun h => hv0 ⟨hv, h⟩
      have hπv : π v ≠ 0 := fun h => h0 (by rw [h]; exact Submodule.zero_mem _)
      rw [← (hl j j.2).1]
      have hπv₀ : π₀ v ≠ 0 := fun h => hπv (by rw [hπa, h, Matrix.mulVec_zero])
      refine fwd_exp (f := fun t => nq C (SL2.aSL t • σ x) (π₀ v)) (fun t => nq_pos C _ hπv₀)
        (fun s t => ?_) hU hxU (fun t ht M hM => hcmp t ht M hM v hv) ?_
      · have h3 := nq_le C (SL2.aSL t • σ x) (s - t) (π₀ v)
        rwa [smul_smul, SL2.aSL_mul, sub_add_cancel] at h3
      · have h2 : HasRate (fun y => SL2.aSL 1 • y) T x (π v) (D.lam x j) := by
          refine D.fwd_rate x hxΔ j hj (π v) ?_ h0
          rw [iSup_le_eq_lt_succ]
          exact h1
        refine h2.congr fun n => ?_
        rw [hπa]
        exact congrArg (fun z => Real.log z / (n : ℝ)) (hTn x hx n _)
  let Vf : unitAreaLocus A → OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)) →
      Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) := fun x e =>
    if h : ∃ VE : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) ×
      (Fin (s₀ + 1) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)), P x e VE.1 VE.2
      then h.choose.1 else ⊥
  let Ef : unitAreaLocus A → OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)) →
      Fin (s₀ + 1) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) := fun x e =>
    if h : ∃ VE : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) ×
      (Fin (s₀ + 1) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)), P x e VE.1 VE.2
      then h.choose.2 else fun _ => ⊥
  refine ⟨{ p := s₀, χ := fun i => lam₀ (Fin.rev i), k := fun i => m₀ (Fin.rev i)
            V := Vf, E := Ef,
            χ_anti := ?_, k_pos := ?_, filtration := ?_ }, ?_⟩
  · intro i j hij
    have h1 : ((Fin.rev j : Fin s₀) : ℕ) < (Fin.rev i : Fin s₀) := Fin.rev_lt_rev.2 hij
    show lam₀ (Fin.rev j : Fin s₀) < lam₀ (Fin.rev i : Fin s₀)
    rw [← (hl₀ _ (Fin.rev j).2).1, ← (hl₀ _ (Fin.rev i).2).1]
    exact D.lam_strictMono x₀ hx₀ _ _ h1 (by rw [hs₀]; exact (Fin.rev i).2)
  · intro i
    show 1 ≤ m₀ (Fin.rev i : Fin s₀)
    rw [← (hl₀ _ (Fin.rev i).2).2]
    exact Nat.one_le_iff_ne_zero.2 fun h =>
      D.W_ne_bot hx₀ (by rw [hs₀]; exact (Fin.rev i).2) (Submodule.finrank_eq_zero.1 h)
  · filter_upwards [hP] with x hx
    intro e he hxe
    have h := hx e he hxe
    have key : P x e (Vf x e) (Ef x e) := by
      simp only [Vf, Ef, dite_eq_left h]
      exact h.choose_spec
    simp only [Fin.rev_rev]
    exact key
  · filter_upwards [hsng, hΔ, hconst] with x hx hxΔ hxc
    obtain ⟨hs, hl⟩ := hxc
    constructor
    · intro a ha
      have hc : S (σ x) *ᵥ a ≠ 0 := fun h => ha (by
        have h1 : (S (σ x))⁻¹ *ᵥ (S (σ x) *ᵥ a) = a := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hSu _), Matrix.one_mulVec]
        rw [← h1, h, Matrix.mulVec_zero])
      obtain ⟨r, hr, -, -, h2⟩ := D.exists_rate hxΔ hc
      rw [hs] at hr
      refine ⟨Fin.rev ⟨r, hr⟩, ?_⟩
      show Tendsto _ _ (𝓝 (lam₀ (Fin.rev (Fin.rev (⟨r, hr⟩ : Fin s₀)) : Fin s₀)))
      rw [Fin.rev_rev, ← (hl r hr).1]
      refine h2.congr fun n => ?_
      exact congrArg (fun z => Real.log z / (n : ℝ)) (hTn x hx n _)
    · intro i
      have hr : ((Fin.rev i : Fin s₀) : ℕ) < D.s x := by rw [hs]; exact (Fin.rev i).2
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (D.W_ne_bot hxΔ hr)
      have hSw : S (σ x) *ᵥ ((S (σ x))⁻¹ *ᵥ w) = w := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hSu _), Matrix.one_mulVec]
      refine ⟨(S (σ x))⁻¹ *ᵥ w, fun h => hw0 (by rw [← hSw, h, Matrix.mulVec_zero]), ?_⟩
      have h2 := (D.rate_atTop x hxΔ _ w hw hw0).comp tendsto_natCast_atTop_atTop
      show Tendsto _ _ (𝓝 (lam₀ (Fin.rev i : Fin s₀)))
      rw [← (hl _ (Fin.rev i).2).1]
      refine h2.congr fun n => ?_
      rw [Function.comp_apply, ← hTn x hx n, hSw]
      rfl

end Sat19St

namespace Sat21

open Dynamics Moduli Thm18 Sat19Com

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)}

/-- (D) **the spectrum in period charts** with given exponents `χ` (`KZ.SimpleSpectrum` is "for some
`n` and `χ`"): at almost every `x`, in every period chart `e` at `x`, the affine manifold has a
tangent space `V`, and there is a full flag `V ∩ ker = F₀ ⊂ F₁ ⊂ ⋯ ⊂ F_{2n+2} = V` over the relative
directions, such that every vector of `F_{j+1}` outside `F_j` has the exponent `χ (2 n + 1 - j)` in
absolute cohomology, along the times at which the geodesic returns to `x` -/
def SimpleWith (A : X → ℝ) [IsAbelianStratum g κ A] (μ : Measure (unitAreaLocus A)) {n : ℕ}
    (χ : Fin (2 * n + 2) → ℝ) : Prop :=
  ∀ᵐ (x : unitAreaLocus A) ∂μ,
    ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, (x : X) ∈ e.source →
      ∃ (V : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ))
        (F : Fin (2 * n + 3) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)),
        KZ.IsTangentSpace A μ.support e (x : X) V ∧
        F 0 = V ⊓ KZ.relDirections A e (x : X) ∧ F (Fin.last _) = V ∧ Monotone F ∧
        (∀ j, Module.finrank ℝ (F j) = Module.finrank ℝ (F 0) + (j : ℕ)) ∧
        ∀ (j : Fin (2 * n + 2)) (v : Fin (abelianPeriodDim g m) → ℝ),
          v ∈ F j.succ → v ∉ F j.castSucc →
            KZ.HasForwardExponent A e (x : X) v (χ (Fin.rev j))

/-- a simple spectrum is a spectrum with multiplicities one and the given exponents -/
theorem spectrum_of_simpleWith {n : ℕ} {χ : Fin (2 * n + 2) → ℝ} (h1 : StrictAnti χ)
    (h4 : SimpleWith (g := g) (m := m) (κ := κ) A μ χ) :
    ∃ (S : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) (e : S.p = 2 * n + 2),
      (∀ i, S.k i = 1) ∧ ∀ i, S.χ i = χ (Fin.cast e i) := by
  classical
  let P : unitAreaLocus A → OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)) →
      Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) →
      (Fin (2 * n + 3) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)) → Prop := fun x e V F =>
    KZ.IsTangentSpace A μ.support e (x : X) V ∧
      F 0 = V ⊓ KZ.relDirections A e (x : X) ∧ F (Fin.last _) = V ∧ Monotone F ∧
      (∀ j, Module.finrank ℝ (F j) = Module.finrank ℝ (F 0) + (j : ℕ)) ∧
      ∀ (j : Fin (2 * n + 2)) (v : Fin (abelianPeriodDim g m) → ℝ),
        v ∈ F j.succ → v ∉ F j.castSucc → KZ.HasForwardExponent A e (x : X) v (χ (Fin.rev j))
  let V : unitAreaLocus A → OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)) → _ :=
    fun x e => if h : ∃ V F, P x e V F then h.choose else ⊥
  let F : unitAreaLocus A → OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)) → _ :=
    fun x e => if h : ∃ V F, P x e V F then h.choose_spec.choose else fun _ => ⊥
  refine ⟨{ p := 2 * n + 2, χ := χ, k := fun _ => 1, V := V, E := F, χ_anti := h1
            k_pos := fun _ => le_rfl, filtration := ?_ }, rfl, fun _ => rfl, fun _ => rfl⟩
  filter_upwards [h4] with x hx e he hxe
  have h := hx e he hxe
  have key : P x e (V x e) (F x e) := by
    have e1 : V x e = Exists.choose h := by simp only [V]; exact dite_eq_left h
    have e2 : F x e = (Exists.choose_spec h).choose := by simp only [F]; exact dite_eq_left h
    rw [e1, e2]; exact (Exists.choose_spec h).choose_spec
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key
  exact ⟨k1, k2, k3, k4, fun j => by
    rw [k5 j.succ, k5 j.castSucc, Fin.val_succ, Fin.val_castSucc, add_assoc], k6⟩

/-- **Theorem 1.11 (Simplicity)** (tex 494–505) for every ergodic affine measure `μ` of the level
cover.  There are numbers `1 = χ 0 > χ 1 > ⋯ > χ (2 n + 1) = -1`, symmetric,
that are the exponents in period charts (`SimpleWith`) and for the Hodge norm: `C.mc` is the
constructed marked cover of the support of `μ`, `C.mc.V₀.N = dim 𝒱_a = 2 n + 2`, `σ` a measurable
choice of a point over `x`, `Sat19St.nq C p a` the Hodge norm of the class `a ∈ 𝒱_a` at the marked
surface `p`; for almost every `x` every nonzero class grows at one of the rates `χ i`, and each
`χ i` is the rate of a nonzero class. -/
theorem theorem_1_11 (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) :
    ∃ (n : ℕ) (χ : Fin (2 * n + 2) → ℝ), StrictAnti χ ∧ χ 0 = 1 ∧ (∀ i, χ (Fin.rev i) = -χ i) ∧
      SimpleWith (g := g) (m := m) (κ := κ) A μ χ ∧
      ∃ (C : CovDat (mkData 𝔐) μ) (σ : unitAreaLocus A → C.mc.Mt),
        2 * n + 2 = C.mc.V₀.N ∧ Measurable σ ∧ (∀ x ∈ μ.support, C.mc.pr (σ x) = x) ∧
        ∀ᵐ x ∂μ,
          (∀ a : Fin C.mc.V₀.N → ℝ, a ≠ 0 → ∃ i, Tendsto (fun k : ℕ =>
            Real.log (Sat19St.nq C (SL2.aSL k • σ x) a) / k) atTop (𝓝 (χ i))) ∧
          ∀ i, ∃ a : Fin C.mc.V₀.N → ℝ, a ≠ 0 ∧ Tendsto (fun k : ℕ =>
            Real.log (Sat19St.nq C (SL2.aSL k • σ x) a) / k) atTop (𝓝 (χ i)) := by
  have hprob := hμ.isProbabilityMeasure
  obtain ⟨n, χ, h1, h2, h3, h4⟩ := theorem_1_11_of_class hg hκ 𝔐 hμ herg
  obtain ⟨x₀, hsupp⟩ := exists_dense_orbit μ
  obtain ⟨C⟩ := exists_covDat (mkData 𝔐) hμ x₀ hsupp
  obtain ⟨σ, hσ, hσ'⟩ := Sat19St.exists_sg C.mc
  have hH := Sat19St.star_flat C hg hκ hμ herg
  obtain ⟨S, e, hk, hχ⟩ := spectrum_of_simpleWith (g := g) (m := m) (κ := κ) h1 h4
  obtain ⟨Sp, hSp⟩ := Sat19St.exists_spec_all C hμ herg hσ hσ'
  have hsum := Sat20.sum_mult C hμ hH S
  simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  have hN : 2 ≤ C.mc.V₀.N :=
    Thm18.Cover.two_le_N (C.geom hH.ask hμ).G.toCover (C.mc.neMt.some)
  have hdim : 2 * n + 2 = C.mc.V₀.N :=
    (e ▸ hsum : _ = 2 + (C.mc.V₀.N - 2)).trans (by omega)
  refine ⟨n, χ, h1, h2, h3, h4, C, σ, hdim, hσ, hσ', ?_⟩
  filter_upwards [hSp] with x hx
  refine ⟨fun a ha => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := hx.1 a ha
    obtain ⟨j, hj⟩ := Sat20.spectrum_unique C hμ hH Sp S i
    exact ⟨Fin.cast e j, by rw [← hχ j, hj]; exact hi⟩
  · obtain ⟨j, hj⟩ := Sat20.spectrum_unique C hμ hH S Sp (Fin.cast e.symm i)
    obtain ⟨a, ha, h⟩ := hx.2 j
    exact ⟨a, ha, by rw [hj, hχ] at h; exact h⟩

end Sat21
end RationalBilliards
