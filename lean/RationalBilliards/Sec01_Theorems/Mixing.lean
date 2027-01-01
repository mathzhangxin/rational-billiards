/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec02_Criterion.CircleMeasure
import RationalBilliards.Sec03_Simplicity.Basic

/-!
# Mixing of the diagonal flow from ergodicity of the horocycle flow

The last section of the paper uses: "Mixing of `a_t` for `μ` follows directly from
`U`-ergodicity."  This file proves the underlying Hilbert space statement and its consequence
for measure-preserving actions of `SL(2, ℝ)`.

* `tendsto_inner_atBot_of_orthogonal_invariants`: for an isometric representation `π` of
  `SL(2, ℝ)` on a real Hilbert space which is strongly continuous along the horocycle group
  `u_s`, and a vector `f` orthogonal to all `u`-invariant vectors, the matrix coefficients
  `⟪π (a_t) f, g⟫` tend to `0` as `t → -∞`, for every `g`.
* `koopman`: the Koopman representation `(π g) φ = φ ∘ g⁻¹` of a group acting by
  measure-preserving maps, on `L²(μ)`.

## Idea of the proof (Mautner phenomenon)

Write `U_s = π (u_s)`, `A_t = π (a_t)`.  From `a_t u_r = u_{e^{2t} r} a_t` and unitarity,
`⟪A_t (v - U_r v), g⟫ = ⟪A_t v, g - U_{-e^{2t} r} g⟫`, which is at most
`‖v‖ ‖g - U_{-e^{2t} r} g‖ → 0` as `t → -∞` by strong continuity.  So the matrix coefficients
decay for every `f` in the span `K` of the vectors `v - U_r v`, hence (the operators `A_t` being
isometric) for every `f` in the closure of `K`.  Finally `Kᗮ` is exactly the space of
`U`-invariant vectors, so the closure of `K` is the orthogonal complement of the invariant
vectors.  No weak compactness and no integration are needed.
-/

open MeasureTheory Filter Topology
open scoped MatrixGroups InnerProductSpace

namespace RationalBilliards

/-! ### Isometric representations on a real Hilbert space -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An isometric representation preserves the inner product. -/
lemma inner_map_map_of_isometric {G : Type*} [Group G] (π : G →* (H →L[ℝ] H))
    (hiso : ∀ g v, ‖π g v‖ = ‖v‖) (g : G) (v w : H) : ⟪π g v, π g w⟫_ℝ = ⟪v, w⟫_ℝ :=
  (LinearMap.norm_map_iff_inner_map_map (π g)).1 (hiso g) v w

private lemma rep_mul_apply {G : Type*} [Group G] (π : G →* (H →L[ℝ] H)) (g h : G) (v : H) :
    π (g * h) v = π g (π h v) := by
  rw [map_mul]; rfl

private lemma rep_one_apply {G : Type*} [Group G] (π : G →* (H →L[ℝ] H)) (v : H) :
    π 1 v = v := by
  rw [map_one]; rfl

/-- An isometric representation is unitary: `⟪π g v, w⟫ = ⟪v, π g⁻¹ w⟫`. -/
lemma inner_map_eq_inner_map_inv {G : Type*} [Group G] (π : G →* (H →L[ℝ] H))
    (hiso : ∀ g v, ‖π g v‖ = ‖v‖) (g : G) (v w : H) : ⟪π g v, w⟫_ℝ = ⟪v, π g⁻¹ w⟫_ℝ := by
  have h : π g (π g⁻¹ w) = w := by
    rw [← rep_mul_apply, mul_inv_cancel, rep_one_apply]
  conv_lhs => rw [← h]
  exact inner_map_map_of_isometric π hiso g v _

private lemma uSL_inv (s : ℝ) : (SL2.uSL s)⁻¹ = SL2.uSL (-s) := by
  rw [inv_eq_iff_mul_eq_one, SL2.uSL_mul, add_neg_cancel, SL2.uSL_zero]

private lemma aSL_inv (t : ℝ) : (SL2.aSL t)⁻¹ = SL2.aSL (-t) := by
  rw [inv_eq_iff_mul_eq_one, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero]

variable [CompleteSpace H]

/-- **decay of matrix coefficients (Mautner argument).**  `π` is an isometric representation
of `SL(2, ℝ)` on a real Hilbert space, strongly continuous along the horocycle group.  If `f` is
orthogonal to every horocycle-invariant vector then `⟪π (a_t) f, g⟫ → 0` as `t → -∞`, for
every `g`. -/
theorem tendsto_inner_atBot_of_orthogonal_invariants (π : SL(2, ℝ) →* (H →L[ℝ] H))
    (hiso : ∀ g v, ‖π g v‖ = ‖v‖) (hcont : ∀ v, Continuous fun s : ℝ => π (SL2.uSL s) v)
    (f : H) (hf : ∀ w, (∀ s, π (SL2.uSL s) w = w) → ⟪f, w⟫_ℝ = 0) (g : H) :
    Tendsto (fun t : ℝ => ⟪π (SL2.aSL t) f, g⟫_ℝ) atBot (𝓝 0) := by
  -- `K` is the span of the vectors `v - U_r v`
  let K : Submodule ℝ H := Submodule.span ℝ {x | ∃ (v : H) (r : ℝ), x = v - π (SL2.uSL r) v}
  -- vectors orthogonal to `K` are invariant
  have hKinv : ∀ w ∈ Kᗮ, ∀ s, π (SL2.uSL s) w = w := by
    intro w hw s
    refine ext_inner_left ℝ fun v => ?_
    have h1 : ⟪v - π (SL2.uSL (-s)) v, w⟫_ℝ = 0 :=
      (K.mem_orthogonal w).1 hw _ (Submodule.subset_span ⟨v, -s, rfl⟩)
    rw [inner_sub_left, sub_eq_zero, inner_map_eq_inner_map_inv π hiso, uSL_inv, neg_neg] at h1
    exact h1.symm
  -- hence `f` lies in the closure of `K`
  have hfK : f ∈ closure (K : Set H) := by
    rw [← Submodule.topologicalClosure_coe, SetLike.mem_coe,
      ← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal']
    exact fun w hw => hf w (hKinv w hw)
  -- the decay for the generators of `K`
  have hgen : ∀ (v : H) (r : ℝ),
      Tendsto (fun t : ℝ => ⟪π (SL2.aSL t) (v - π (SL2.uSL r) v), g⟫_ℝ) atBot (𝓝 0) := by
    intro v r
    have hid : ∀ t : ℝ, ⟪π (SL2.aSL t) (v - π (SL2.uSL r) v), g⟫_ℝ =
        ⟪π (SL2.aSL t) v, g - π (SL2.uSL (-(Real.exp (2 * t) * r))) g⟫_ℝ := by
      intro t
      have h1 : π (SL2.aSL t) (π (SL2.uSL r) v) =
          π (SL2.uSL (Real.exp (2 * t) * r)) (π (SL2.aSL t) v) := by
        rw [← rep_mul_apply, SL2.aSL_mul_uSL_comm, rep_mul_apply]
      rw [map_sub, h1, inner_sub_left, inner_sub_right,
        inner_map_eq_inner_map_inv π hiso (SL2.uSL _), uSL_inv]
    have h0 : Tendsto (fun t : ℝ => -(Real.exp (2 * t) * r)) atBot (𝓝 0) := by
      have h : Tendsto (fun t : ℝ => Real.exp (2 * t)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 2))
      simpa using (h.mul_const r).neg
    have hlim : Tendsto (fun t : ℝ => g - π (SL2.uSL (-(Real.exp (2 * t) * r))) g) atBot
        (𝓝 0) := by
      have h1 := ((hcont g).tendsto 0).comp h0
      rw [SL2.uSL_zero, rep_one_apply] at h1
      simpa [Function.comp_def] using (tendsto_const_nhds (x := g)).sub h1
    rw [tendsto_zero_iff_norm_tendsto_zero] at hlim ⊢
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_)
      (by simpa using hlim.const_mul ‖v‖)
    rw [hid t]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [hiso])
  -- the decay on `K`
  have hKS : ∀ x ∈ K, Tendsto (fun t : ℝ => ⟪π (SL2.aSL t) x, g⟫_ℝ) atBot (𝓝 0) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, r, rfl⟩ := hx
      exact hgen v r
    | zero => simp
    | add x y _ _ hx hy => simpa [inner_add_left] using hx.add hy
    | smul c x _ hx => simpa [inner_smul_left] using hx.const_mul c
  -- and on its closure, because the operators `π (a_t)` are isometric
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hg1 : 0 < ‖g‖ + 1 := by positivity
  obtain ⟨k, hk, hfk⟩ := Metric.mem_closure_iff.1 hfK (ε / (2 * (‖g‖ + 1))) (by positivity)
  filter_upwards [(Metric.tendsto_nhds.1 (hKS k hk)) (ε / 2) (by positivity)] with t ht
  rw [Real.dist_eq, sub_zero] at ht ⊢
  have h1 : ⟪π (SL2.aSL t) f, g⟫_ℝ =
      ⟪π (SL2.aSL t) (f - k), g⟫_ℝ + ⟪π (SL2.aSL t) k, g⟫_ℝ := by
    rw [← inner_add_left, ← map_add, sub_add_cancel]
  have h2 : |⟪π (SL2.aSL t) (f - k), g⟫_ℝ| ≤ ‖f - k‖ * ‖g‖ := by
    have h := abs_real_inner_le_norm (π (SL2.aSL t) (f - k)) g
    rwa [hiso] at h
  have h3 : ‖f - k‖ * ‖g‖ < ε / 2 := by
    rw [dist_eq_norm] at hfk
    calc ‖f - k‖ * ‖g‖ ≤ ‖f - k‖ * (‖g‖ + 1) := by gcongr; linarith
      _ < ε / (2 * (‖g‖ + 1)) * (‖g‖ + 1) := by gcongr
      _ = ε / 2 := by field_simp
  rw [h1]
  exact (abs_add_le _ _).trans_lt (by linarith)

end Hilbert

/-! ### The Koopman representation and mixing -/

section Koopman

variable {G : Type*} [Group G] {X : Type*} [MeasurableSpace X] [MulAction G X] (μ : Measure X)
  (hmeas : ∀ g : G, Measurable fun x : X => g • x)
  (hinv : ∀ g : G, μ.map (fun x => g • x) = μ)

/-- The **Koopman representation** on `L²(μ)` of a group acting by measure-preserving maps:
`(koopman μ hmeas hinv g) φ = φ ∘ (g⁻¹ • ·)`. -/
noncomputable def koopman : G →* (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) where
  toFun g := (Lp.compMeasurePreservingₗᵢ ℝ (fun x : X => g⁻¹ • x)
    ⟨hmeas g⁻¹, hinv g⁻¹⟩).toContinuousLinearMap
  map_one' := by
    refine ContinuousLinearMap.ext fun φ => Lp.ext ?_
    change ⇑(Lp.compMeasurePreserving (fun x : X => (1 : G)⁻¹ • x) ⟨hmeas _, hinv _⟩ φ)
      =ᵐ[μ] ⇑φ
    refine (Lp.coeFn_compMeasurePreserving φ _).trans (Eventually.of_forall fun x => ?_)
    simp
  map_mul' g h := by
    have mp : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ := fun g => ⟨hmeas g, hinv g⟩
    refine ContinuousLinearMap.ext fun φ => Lp.ext ?_
    change ⇑(Lp.compMeasurePreserving (fun x : X => (g * h)⁻¹ • x) (mp _) φ) =ᵐ[μ]
      ⇑(Lp.compMeasurePreserving (fun x : X => g⁻¹ • x) (mp _)
        (Lp.compMeasurePreserving (fun x : X => h⁻¹ • x) (mp _) φ))
    refine (Lp.coeFn_compMeasurePreserving φ _).trans (EventuallyEq.symm ?_)
    refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
    refine ((mp g⁻¹).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving φ (mp h⁻¹))).trans ?_
    exact Eventually.of_forall fun x => by simp [mul_smul]

lemma koopman_apply_ae (g : G) (φ : Lp ℝ 2 μ) :
    koopman μ hmeas hinv g φ =ᵐ[μ] fun x => φ (g⁻¹ • x) :=
  Lp.coeFn_compMeasurePreserving φ _

lemma norm_koopman (g : G) (φ : Lp ℝ 2 μ) : ‖koopman μ hmeas hinv g φ‖ = ‖φ‖ :=
  Lp.norm_compMeasurePreserving φ _

/-- A correlation integral is a matrix coefficient of the Koopman representation. -/
lemma integral_comp_smul_mul_eq_inner (g : G) {φ ψ : X → ℝ} (hφ : MemLp φ 2 μ)
    (hψ : MemLp ψ 2 μ) :
    ∫ x, φ (g • x) * ψ x ∂μ = ⟪koopman μ hmeas hinv g⁻¹ (hφ.toLp φ), hψ.toLp ψ⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  have h1 : koopman μ hmeas hinv g⁻¹ (hφ.toLp φ) =ᵐ[μ] fun x => φ (g • x) := by
    refine (koopman_apply_ae μ hmeas hinv g⁻¹ _).trans ?_
    have h := (⟨hmeas g, hinv g⟩ :
      MeasurePreserving (fun x : X => g • x) μ μ).quasiMeasurePreserving.ae_eq_comp
        hφ.coeFn_toLp
    simpa [Function.comp_def] using h
  filter_upwards [h1, hψ.coeFn_toLp] with x hx hy
  rw [hx, hy, Real.inner_apply]

end Koopman

/-- **mixing of the diagonal flow from ergodicity of the horocycle flow**: for a
measure-preserving action of `SL(2, ℝ)` on a probability space such that the Koopman
representation is strongly continuous along the horocycle group and every horocycle-invariant
`L²` function is constant, `∫ φ(a_t x) ψ(x) dμ → ∫ φ ∫ ψ` as `t → +∞`. -/
theorem tendsto_integral_mul_of_ergodic {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] [MulAction SL(2, ℝ) X]
    (hmeas : ∀ g : SL(2, ℝ), Measurable fun x : X => g • x)
    (hinv : ∀ g : SL(2, ℝ), μ.map (fun x => g • x) = μ)
    (hcont : ∀ φ : Lp ℝ 2 μ, Continuous fun s : ℝ => koopman μ hmeas hinv (SL2.uSL s) φ)
    (herg : ∀ φ : Lp ℝ 2 μ, (∀ s, koopman μ hmeas hinv (SL2.uSL s) φ = φ) →
      ∃ c : ℝ, φ =ᵐ[μ] fun _ => c)
    (φ ψ : X → ℝ) (hφ : MemLp φ 2 μ) (hψ : MemLp ψ 2 μ) :
    Tendsto (fun t : ℝ => ∫ x, φ (SL2.aSL t • x) * ψ x ∂μ) atTop
      (𝓝 ((∫ x, φ x ∂μ) * ∫ x, ψ x ∂μ)) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ x, φ x ∂μ := ⟨_, rfl⟩
  rw [← hc]
  -- `φ₀ = φ - ∫ φ` is orthogonal to the constants, hence to the horocycle-invariant functions
  have hφ₀ : MemLp (fun x => φ x - c) 2 μ := hφ.sub (memLp_const c)
  have hφi : Integrable φ μ := hφ.integrable one_le_two
  have hψi : Integrable ψ μ := hψ.integrable one_le_two
  have hint0 : ∫ x, (φ x - c) ∂μ = 0 := by
    rw [integral_sub hφi (integrable_const c), integral_const, ← hc]
    simp
  have horth : ∀ w : Lp ℝ 2 μ, (∀ s, koopman μ hmeas hinv (SL2.uSL s) w = w) →
      ⟪hφ₀.toLp _, w⟫_ℝ = 0 := by
    intro w hw
    obtain ⟨d, hd⟩ := herg w hw
    have h : (fun x => ⟪(hφ₀.toLp _ : X → ℝ) x, w x⟫_ℝ) =ᵐ[μ] fun x => (φ x - c) * d := by
      filter_upwards [hφ₀.coeFn_toLp, hd] with x hx hy
      rw [hx, hy, Real.inner_apply]
    rw [L2.inner_def, integral_congr_ae h, integral_mul_const, hint0, zero_mul]
  -- so its matrix coefficients decay
  have hlim := ((tendsto_inner_atBot_of_orthogonal_invariants (koopman μ hmeas hinv)
    (norm_koopman μ hmeas hinv) hcont (hφ₀.toLp _) horth (hψ.toLp ψ)).comp
    tendsto_neg_atTop_atBot).add_const (c * ∫ x, ψ x ∂μ)
  rw [zero_add] at hlim
  refine hlim.congr fun t => ?_
  have hint : Integrable (fun x => (φ (SL2.aSL t • x) - c) * ψ x) μ :=
    (hφ₀.comp_measurePreserving (⟨hmeas _, hinv _⟩ :
      MeasurePreserving (fun x : X => SL2.aSL t • x) μ μ)).integrable_mul hψ
  simp only [Function.comp_def]
  rw [← aSL_inv, ← integral_comp_smul_mul_eq_inner μ hmeas hinv (SL2.aSL t) hφ₀ hψ,
    ← integral_const_mul, ← integral_add hint (hψi.const_mul c)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  ring

end RationalBilliards
