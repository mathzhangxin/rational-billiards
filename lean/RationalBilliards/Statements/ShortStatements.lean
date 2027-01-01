/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.CoverFactsOfCover
import RationalBilliards.Sec09_Counting.PlaneGap
import RationalBilliards.Sec15_LShape.LShapeNumerics

/-!
# Three short statements in the words of the paper

* `lemma_2_1` (tex 847–851): the regularized heights satisfy the three estimates of
  [EMM15, Proposition 2.13] **with the same constants** as the function that is regularized;
  `lemma_2_1` is on the level cover, `lemma_2_1_stratum` on the stratum of the paper, where the
  paper regularizes ("Heights on covers … are pulled back after regularization").
* `gap`, `gap_symm`, `lemma_9_6` (tex 3835–3859): the gap of two planes, the equality of the two
  directed gaps for planes of the same dimension, and Lemma 9.6 for the symmetric gap.
* `table_15_1` (tex 5911–5923): the sixteen lower bounds of Table 15.1, and that each is the
  rational bound of the paper, multiplied by `10³` and rounded down.

No `sorry`, no axiom.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped Dynamics ENNReal Manifold MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli

/-! ### Lemma 2.1 -/

section Lemma21

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}

private theorem lemma_2_1_aux {Y : Type*} [TopologicalSpace Y] [MulAction SL(2, ℝ) Y]
    [ContinuousSMul SL(2, ℝ) Y] [FirstCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {N : Set Y} {f : Y → ℝ≥0∞} (hr : IsRegularHeight N (lscReg f)) (htop : ∀ z ∈ N, f z = ∞)
    (hb : ∀ K : Set Y, IsCompact K → Disjoint K N → ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x ∈ K, f x ≤ C) :
    (∀ x, lscReg f x = ⨆ (O : Set Y) (_ : x ∈ O ∧ IsOpen O), ⨅ z ∈ O, f z) ∧
    LowerSemicontinuous (lscReg f) ∧
    (∀ ℓ : ℝ≥0∞, ℓ ≠ ∞ →
      IsCompact {x | lscReg f x ≤ ℓ} ∧ Disjoint {x | lscReg f x ≤ ℓ} N) ∧
    (∀ x, lscReg f x = ∞ ↔ x ∈ N) ∧
    (∀ x, 1 ≤ lscReg f x ∧ lscReg f x ≤ f x) ∧
    (∀ (θ : ℝ) (x : Y), lscReg f (SL2.rSL θ • x) = lscReg f x) ∧
    (∀ (c t₀ : ℝ) (b : ℝ≥0∞), 0 < c →
      (∀ x, x ∉ N → ∀ t : ℝ, t₀ < t → circleAvg t f x ≤ ENNReal.ofReal c * f x + b) →
      ∀ x, x ∉ N → ∀ t : ℝ, t₀ < t →
        circleAvg t (lscReg f) x ≤ ENNReal.ofReal c * lscReg f x + b) ∧
    (∀ (σ : ℝ≥0∞) (h : SL(2, ℝ)), σ ≠ 0 → σ ≠ ∞ →
      (∀ x, σ⁻¹ * f x ≤ f (h • x) ∧ f (h • x) ≤ σ * f x) →
      ∀ x, σ⁻¹ * lscReg f x ≤ lscReg f (h • x) ∧ lscReg f (h • x) ≤ σ * lscReg f x) ∧
    ∀ K : Set Y, IsCompact K → Disjoint K N →
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x ∈ K, lscReg f x ≤ C := by
  refine ⟨lscReg_eq_iSup_iInf f, hr.lsc, hr.compact_sublevel, hr.eq_top_iff,
    fun x => ⟨hr.one_le x, lscReg_le f x⟩, hr.rot, fun c t₀ b hc h x _ t ht => ?_,
    fun σ h h0 h1 hh x => ⟨?_, ?_⟩, lscReg_bounded hb⟩
  · exact circleAvg_lscReg_le htop hc h x t ht
  · rw [ENNReal.inv_mul_le_iff h0 h1]
    exact lscReg_le_smul h1 (fun y => (ENNReal.inv_mul_le_iff h0 h1).1 (hh y).1) x
  · exact lscReg_smul_le h1 (fun y => (hh y).2) x

/-- **Lemma 2.1 (Regularized heights)** (tex 847–851), with the constants.  Let `f` be a height
function of [EMM15, Proposition 2.13] for the locus `N` and
`f_N(x) = sup_{O ∋ x} inf_{z ∈ O} f(z)` its regularization (2.1).  Then

1. `f_N` is lower semicontinuous;
2. for every finite `ℓ` the set `{f_N ≤ ℓ}` is compact and disjoint from `N`;
3. `f_N` is infinite exactly on `N` and `1 ≤ f_N ≤ f` (from the proof, tex 855–860);
4. *rotation invariance*: `f_N(r_θ x) = f_N(x)`;
5. *contraction*, **same constants**: whenever `c > 0`, `b`, `t₀` are such that
   `A_t f(x) ≤ c f(x) + b` for all `x ∉ N` and `t > t₀`, then `A_t f_N(x) ≤ c f_N(x) + b` for all
   `x ∉ N` and `t > t₀`, with the same `c`, `b`, `t₀`;
6. *local distortion*, **same constants**: whenever `σ` is finite and positive and `h ∈ SL(2, ℝ)`
   satisfies `σ⁻¹ f(x) ≤ f(h x) ≤ σ f(x)` for all `x`, then `σ⁻¹ f_N(x) ≤ f_N(h x) ≤ σ f_N(x)` for
   all `x`, with the same `σ` and the same `h`;
7. `f_N` is bounded on every compact set disjoint from `N` ([EMM15, Proposition 2.13 (a)]).

That constants as in 5 and 6 exist for `f` is part of `𝔐.IsHeight N f` ([EMM15, Proposition 2.13]);
`IsRegularHeight N (lscReg f)` (`SurfaceModel.IsHeight.regularize`) is the statement without the
comparison of the constants. -/
theorem lemma_2_1 {N : Set (unitAreaLocus A)} {f : unitAreaLocus A → ℝ≥0∞}
    (hf : 𝔐.IsHeight N f) :
    (∀ x, lscReg f x = ⨆ (O : Set (unitAreaLocus A)) (_ : x ∈ O ∧ IsOpen O), ⨅ z ∈ O, f z) ∧
    LowerSemicontinuous (lscReg f) ∧
    (∀ ℓ : ℝ≥0∞, ℓ ≠ ∞ →
      IsCompact {x | lscReg f x ≤ ℓ} ∧ Disjoint {x | lscReg f x ≤ ℓ} N) ∧
    (∀ x, lscReg f x = ∞ ↔ x ∈ N) ∧
    (∀ x, 1 ≤ lscReg f x ∧ lscReg f x ≤ f x) ∧
    (∀ (θ : ℝ) (x : unitAreaLocus A), lscReg f (SL2.rSL θ • x) = lscReg f x) ∧
    (∀ (c t₀ : ℝ) (b : ℝ≥0∞), 0 < c →
      (∀ x, x ∉ N → ∀ t : ℝ, t₀ < t → circleAvg t f x ≤ ENNReal.ofReal c * f x + b) →
      ∀ x, x ∉ N → ∀ t : ℝ, t₀ < t →
        circleAvg t (lscReg f) x ≤ ENNReal.ofReal c * lscReg f x + b) ∧
    (∀ (σ : ℝ≥0∞) (h : SL(2, ℝ)), σ ≠ 0 → σ ≠ ∞ →
      (∀ x, σ⁻¹ * f x ≤ f (h • x) ∧ f (h • x) ≤ σ * f x) →
      ∀ x, σ⁻¹ * lscReg f x ≤ lscReg f (h • x) ∧ lscReg f (h • x) ≤ σ * lscReg f x) ∧
    ∀ K : Set (unitAreaLocus A), IsCompact K → Disjoint K N →
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x ∈ K, lscReg f x ≤ C :=
  lemma_2_1_aux hf.regularize (fun z hz => (hf.eq_top_iff z).2 hz) hf.bounded_on_compact

/-- **Lemma 2.1 (Regularized heights) on the stratum of the paper** (tex 847–851): the statement of
`lemma_2_1` for a function `f` on the area-one stratum `H₁(κ)`, whose zeros have no names, with the
properties of [EMM15, Proposition 2.13] for `N ⊆ H₁(κ)`. -/
theorem lemma_2_1_stratum (G : 𝔐.CoverGeom) {N : Set (UStr 𝔐)} {f : UStr 𝔐 → ℝ≥0∞}
    (hf : 𝔐.IsStratumHeight N f) :
    (∀ x, lscReg f x = ⨆ (O : Set (UStr 𝔐)) (_ : x ∈ O ∧ IsOpen O), ⨅ z ∈ O, f z) ∧
    LowerSemicontinuous (lscReg f) ∧
    (∀ ℓ : ℝ≥0∞, ℓ ≠ ∞ →
      IsCompact {x | lscReg f x ≤ ℓ} ∧ Disjoint {x | lscReg f x ≤ ℓ} N) ∧
    (∀ x, lscReg f x = ∞ ↔ x ∈ N) ∧
    (∀ x, 1 ≤ lscReg f x ∧ lscReg f x ≤ f x) ∧
    (∀ (θ : ℝ) (x : UStr 𝔐), lscReg f (SL2.rSL θ • x) = lscReg f x) ∧
    (∀ (c t₀ : ℝ) (b : ℝ≥0∞), 0 < c →
      (∀ x, x ∉ N → ∀ t : ℝ, t₀ < t → circleAvg t f x ≤ ENNReal.ofReal c * f x + b) →
      ∀ x, x ∉ N → ∀ t : ℝ, t₀ < t →
        circleAvg t (lscReg f) x ≤ ENNReal.ofReal c * lscReg f x + b) ∧
    (∀ (σ : ℝ≥0∞) (h : SL(2, ℝ)), σ ≠ 0 → σ ≠ ∞ →
      (∀ x, σ⁻¹ * f x ≤ f (h • x) ∧ f (h • x) ≤ σ * f x) →
      ∀ x, σ⁻¹ * lscReg f x ≤ lscReg f (h • x) ∧ lscReg f (h • x) ≤ σ * lscReg f x) ∧
    ∀ K : Set (UStr 𝔐), IsCompact K → Disjoint K N →
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x ∈ K, lscReg f x ≤ C :=
  have := continuousSMul_uStr G
  have := (isOpenQuotientMap_uproj G).secondCountableTopology
  lemma_2_1_aux hf.regularize (fun z hz => (hf.eq_top_iff z).2 hz) hf.bounded_on_compact

end Lemma21

/-! ### The gap of two planes and Lemma 9.6 -/

section Gap

variable {d : ℕ}

/-- the Euclidean space of the coordinate vectors -/
private abbrev EE (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma eucl_eq_norm (v : Fin d → ℝ) : eucl v = ‖(WithLp.toLp 2 v : EE d)‖ := by
  rw [EuclideanSpace.norm_eq, eucl]
  congr 1
  simp [dotProduct, sq]

/-- the plane in the Euclidean space -/
private noncomputable def lift (E : Submodule ℝ (Fin d → ℝ)) : Submodule ℝ (EE d) :=
  E.map (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap

private lemma mem_lift {E : Submodule ℝ (Fin d → ℝ)} {v : Fin d → ℝ} :
    (WithLp.toLp 2 v : EE d) ∈ lift E ↔ v ∈ E := by
  unfold lift
  constructor
  · rintro ⟨w, hw, h⟩
    have : w = v := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective h
    exact this ▸ hw
  · intro h
    exact ⟨v, h, rfl⟩

private lemma distTo_eq (E : Submodule ℝ (Fin d → ℝ)) (v : Fin d → ℝ) :
    distTo E v = ‖(WithLp.toLp 2 v : EE d) - (lift E).starProjection (WithLp.toLp 2 v)‖ := by
  refine le_antisymm ?_ (le_distTo fun e he => ?_)
  · have h1 : (lift E).starProjection (WithLp.toLp 2 v) ∈ lift E :=
      Submodule.starProjection_apply_mem _ _
    obtain ⟨p, hp⟩ : ∃ p : Fin d → ℝ, (WithLp.toLp 2 p : EE d) =
        (lift E).starProjection (WithLp.toLp 2 v) := ⟨WithLp.ofLp _, rfl⟩
    rw [← hp] at h1 ⊢
    have h2 := distTo_le E v (mem_lift.1 h1)
    rwa [eucl_eq_norm] at h2
  · rw [eucl_eq_norm, Submodule.starProjection_minimal]
    exact ciInf_le (f := fun x : lift E => ‖(WithLp.toLp 2 v : EE d) - x‖)
      ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ ⟨WithLp.toLp 2 e, mem_lift.2 he⟩

/-- **Equality of the two directed gaps for equal-dimensional planes** (tex 3857–3859): if
`dim E = dim F` and every `v ∈ E` is at distance at most `δ ‖v‖` from `F`, then every `w ∈ F` is at
distance at most `δ ‖w‖` from `E`. -/
theorem directed_gap_symm {E F : Submodule ℝ (Fin d → ℝ)}
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {δ : ℝ}
    (h : ∀ v ∈ E, distTo F v ≤ δ * eucl v) : ∀ w ∈ F, distTo E w ≤ δ * eucl w := by
  intro w hw
  rcases le_or_gt 1 δ with h1 | h1
  · exact (distTo_le_eucl E w).trans (le_mul_of_one_le_left (eucl_nonneg w) h1)
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [distTo_of_mem E.zero_mem]; simp [eucl]
  have hδ : 0 ≤ δ := by
    by_contra hδ
    have hE : E = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
      have h2 := (distTo_nonneg F v).trans (h v hv)
      have h3 : eucl v ≤ 0 := by nlinarith [eucl_nonneg v]
      rw [eucl_eq_norm] at h3
      have := norm_le_zero_iff.1 h3
      exact congrArg WithLp.ofLp this
    rw [hE, finrank_bot] at hdim
    have hF : F = ⊥ := Submodule.finrank_eq_zero.1 hdim.symm
    rw [hF, Submodule.mem_bot] at hw
    exact hw0 hw
  -- the projection of `E` to `F` is onto
  set P : EE d →L[ℝ] EE d := (lift F).starProjection with hP
  have hpy : ∀ (G : Submodule ℝ (EE d)) (v : EE d),
      ‖G.starProjection v‖ ^ 2 + ‖v - G.starProjection v‖ ^ 2 = ‖v‖ ^ 2 := by
    intro G v
    have h2 : inner ℝ (G.starProjection v) (v - G.starProjection v) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _)
        (Submodule.sub_starProjection_mem_orthogonal v)
    have h3 := norm_add_sq_real (G.starProjection v) (v - G.starProjection v)
    rw [h2, add_sub_cancel] at h3
    linarith
  have hlow : ∀ v ∈ E, (1 - δ ^ 2) * ‖(WithLp.toLp 2 v : EE d)‖ ^ 2 ≤
      ‖P (WithLp.toLp 2 v)‖ ^ 2 := by
    intro v hv
    have h2 := h v hv
    rw [distTo_eq, eucl_eq_norm] at h2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 := hpy (lift F) (WithLp.toLp 2 v)
    rw [mul_pow] at h3
    linarith
  have hfl : ∀ G : Submodule ℝ (Fin d → ℝ),
      Module.finrank ℝ (lift G) = Module.finrank ℝ G := fun G =>
    LinearEquiv.finrank_map_eq _ _
  have hδ2 : 0 < 1 - δ ^ 2 := by nlinarith
  let L : lift E →ₗ[ℝ] lift F :=
    ((P : EE d →ₗ[ℝ] EE d).domRestrict (lift E)).codRestrict (lift F)
      fun v => Submodule.starProjection_apply_mem _ _
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨v, hv⟩ hv0
    have h2 : P v = 0 := congrArg Subtype.val hv0
    have h3 := hlow (WithLp.ofLp v) (mem_lift.1 hv)
    rw [show (WithLp.toLp 2 (WithLp.ofLp v) : EE d) = v from rfl, h2, norm_zero] at h3
    have h4 : ‖v‖ ^ 2 ≤ 0 := by nlinarith
    have h5 : ‖v‖ = 0 := by nlinarith [norm_nonneg v, sq_nonneg ‖v‖]
    exact Subtype.ext (norm_eq_zero.1 h5)
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hfl, hfl, hdim])).1 hinj
  obtain ⟨⟨v, hv⟩, hvw⟩ := hsurj ⟨WithLp.toLp 2 w, mem_lift.2 hw⟩
  have hv' : P v = WithLp.toLp 2 w := congrArg Subtype.val hvw
  -- `⟨w, v⟩ = ‖w‖²`
  have hin : inner ℝ (WithLp.toLp 2 w : EE d) v = ‖(WithLp.toLp 2 w : EE d)‖ ^ 2 := by
    have h2 : inner ℝ (P v) (v - P v) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _)
        (Submodule.sub_starProjection_mem_orthogonal v)
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hv'] at h2
    linarith
  have hin2 : inner ℝ ((lift E).starProjection (WithLp.toLp 2 w : EE d)) v =
      ‖(WithLp.toLp 2 w : EE d)‖ ^ 2 := by
    have h2 : inner ℝ v ((WithLp.toLp 2 w : EE d) - (lift E).starProjection (WithLp.toLp 2 w))
        = 0 :=
      Submodule.inner_right_of_mem_orthogonal hv (Submodule.sub_starProjection_mem_orthogonal _)
    rw [inner_sub_right, real_inner_comm, real_inner_comm _ v, hin] at h2
    linarith
  have hcs := abs_real_inner_le_norm ((lift E).starProjection (WithLp.toLp 2 w : EE d)) v
  rw [hin2, abs_of_nonneg (by positivity)] at hcs
  have hlowv := hlow (WithLp.ofLp v) (mem_lift.1 hv)
  rw [show (WithLp.toLp 2 (WithLp.ofLp v) : EE d) = v from rfl, hv'] at hlowv
  have hpw := hpy (lift E) (WithLp.toLp 2 w)
  rw [distTo_eq, eucl_eq_norm]
  set W := ‖(WithLp.toLp 2 w : EE d)‖ with hW
  set Q := ‖(lift E).starProjection (WithLp.toLp 2 w : EE d)‖ with hQ
  have hWpos : 0 < W := by
    rw [hW, norm_pos_iff]
    intro h0
    exact hw0 (congrArg WithLp.ofLp h0)
  have hQ2 : (1 - δ ^ 2) * W ^ 2 ≤ Q ^ 2 := by
    have h2 : (W ^ 2) ^ 2 ≤ Q ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hcs 2
    have h3 : (1 - δ ^ 2) * (W ^ 2) ^ 2 ≤ Q ^ 2 * W ^ 2 := by
      calc (1 - δ ^ 2) * (W ^ 2) ^ 2 ≤ (1 - δ ^ 2) * (Q ^ 2 * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h2 hδ2.le
        _ = Q ^ 2 * ((1 - δ ^ 2) * ‖v‖ ^ 2) := by ring
        _ ≤ Q ^ 2 * W ^ 2 := mul_le_mul_of_nonneg_left hlowv (by positivity)
    have h4 : 0 < W ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ h4
    linarith
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hδ hWpos.le) |>.2
  rw [mul_pow]
  linarith

/-- (D) **The gap of two planes** `E`, `F` of `ℝ^d`: the largest distance of a unit vector of one of
them from the other. -/
noncomputable def gap (E F : Submodule ℝ (Fin d → ℝ)) : ℝ :=
  sSup ({0} ∪ {r | (∃ v ∈ E, eucl v = 1 ∧ r = distTo F v) ∨
    ∃ w ∈ F, eucl w = 1 ∧ r = distTo E w})

/-- a bound of both directed gaps is a bound of the gap -/
lemma gap_le {E F : Submodule ℝ (Fin d → ℝ)} {δ : ℝ} (hδ : 0 ≤ δ)
    (h1 : ∀ v ∈ E, distTo F v ≤ δ * eucl v) (h2 : ∀ w ∈ F, distTo E w ≤ δ * eucl w) :
    gap E F ≤ δ := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨v, hv, h, rfl⟩ | ⟨w, hw, h, rfl⟩)
  · exact hδ
  · simpa [h] using h1 v hv
  · simpa [h] using h2 w hw

/-- the gap bounds the distance of every unit vector of either plane from the other -/
lemma distTo_le_gap {E F : Submodule ℝ (Fin d → ℝ)} {v : Fin d → ℝ} (hv : eucl v = 1) :
    (v ∈ E → distTo F v ≤ gap E F) ∧ (v ∈ F → distTo E v ≤ gap E F) := by
  have hb : BddAbove ({0} ∪ {r | (∃ v ∈ E, eucl v = 1 ∧ r = distTo F v) ∨
      ∃ w ∈ F, eucl w = 1 ∧ r = distTo E w}) := by
    refine ⟨1, ?_⟩
    rintro r (rfl | ⟨v, -, h, rfl⟩ | ⟨w, -, h, rfl⟩)
    · exact zero_le_one
    · exact h ▸ distTo_le_eucl F v
    · exact h ▸ distTo_le_eucl E w
  exact ⟨fun h => le_csSup hb (Or.inr (Or.inl ⟨v, h, hv, rfl⟩)),
    fun h => le_csSup hb (Or.inr (Or.inr ⟨v, h, hv, rfl⟩))⟩

lemma gap_comm (E F : Submodule ℝ (Fin d → ℝ)) : gap E F = gap F E := by
  unfold gap
  congr 2
  ext r
  exact or_comm

/-- **Lemma 9.6 (Transport of a common comparison plane)** (tex 3835–3851), for the symmetric gap.

`C` is the constant of the hypotheses, `h ≥ 0`, and:
* `hA`, `hAinv`: "the forward and inverse norms of the backward block matrix `A` are `O(e^h)`";
* `hΩ`, `hJ`: `Ω(u, v) = uᵀ J v` is a bounded form (it may be degenerate: "the form descends through
  all kernel quotients") that `A` preserves;
* `hy`: "the next row `y₁ = e^h A y` is bounded";
* `E' = (I + H) E` is the partner plane, `‖H‖ ≤ C r` with the mesh `r`, and modulo `E`
  `[H v] = Ω(v, y) [w] + 𝖤 v` with `‖𝖤‖ ≤ η r`;
* `hr`: "`e^{2h} r` is sufficiently small"; the bound that is needed is `2 C³ e^{2h} r ≤ 1`.

Then, with `y₁ = e^h A y`,
`gap(A E, A E') ≤ 2 C² (e^{-h} dist(A w, A E) + e^{2h} η r)`.

The paper has the graph map with values in a bounded complement of `E`; this is not needed. -/
theorem lemma_9_6 (A J : Matrix (Fin d) (Fin d) ℝ) (E : Submodule ℝ (Fin d → ℝ))
    (H : Matrix (Fin d) (Fin d) ℝ) (y w : Fin d → ℝ) {C h r η : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r)
    (hη : 0 ≤ η)
    (hA : ∀ v : Fin d → ℝ, eucl (A *ᵥ v) ≤ C * Real.exp h * eucl v)
    (hAinv : ∀ v : Fin d → ℝ, eucl v ≤ C * Real.exp h * eucl (A *ᵥ v))
    (hΩ : ∀ u v : Fin d → ℝ, |u ⬝ᵥ J *ᵥ v| ≤ C * eucl u * eucl v)
    (hJ : A.transpose * J * A = J)
    (hy : eucl (Real.exp h • (A *ᵥ y)) ≤ C)
    (hHn : ∀ v ∈ E, eucl (H *ᵥ v) ≤ C * r * eucl v)
    (hH : ∀ v ∈ E, distTo E (H *ᵥ v - (v ⬝ᵥ J *ᵥ y) • w) ≤ η * r * eucl v)
    (hr : 2 * C ^ 3 * (Real.exp (2 * h) * r) ≤ 1) :
    gap (E.map A.mulVecLin) ((E.map (1 + H).mulVecLin).map A.mulVecLin) ≤
      2 * C ^ 2 * (Real.exp (-h) * distTo (E.map A.mulVecLin) (A *ᵥ w) +
        Real.exp (2 * h) * (η * r)) := by
  have he : Real.exp (2 * h) = Real.exp h * Real.exp h := by rw [← Real.exp_add]; ring_nf
  have hep := (Real.exp_pos h).le
  have hD := distTo_nonneg (E.map A.mulVecLin) (A *ᵥ w)
  have hsmall : ∀ v ∈ E, eucl (A *ᵥ (H *ᵥ v)) ≤ eucl (A *ᵥ v) / 2 := by
    intro v hv
    have h1 : eucl (A *ᵥ (H *ᵥ v)) ≤
        C * Real.exp h * (C * r * (C * Real.exp h * eucl (A *ᵥ v))) :=
      (hA _).trans (mul_le_mul_of_nonneg_left ((hHn v hv).trans
        (mul_le_mul_of_nonneg_left (hAinv v) (by positivity))) (by positivity))
    have h2 := mul_le_mul_of_nonneg_right hr (eucl_nonneg (A *ᵥ v))
    rw [he] at h2
    nlinarith
  have hdir := dist_transport_le A J E H y w (a := C * Real.exp h) (b := C * Real.exp h)
    (c₁ := C ^ 2) (δ := η * r) (h := h) (by positivity) (by positivity) (by positivity)
    (by positivity) hA hAinv hJ
    (fun v => (hΩ v _).trans (by
      have := mul_le_mul_of_nonneg_left hy (mul_nonneg hC (eucl_nonneg v))
      nlinarith)) hH hsmall
  set K := 2 * C ^ 2 * (Real.exp (-h) * distTo (E.map A.mulVecLin) (A *ᵥ w) +
        Real.exp (2 * h) * (η * r)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hKe : 2 * (Real.exp (-h) * C ^ 2 * distTo (E.map A.mulVecLin) (A *ᵥ w) +
      C * Real.exp h * (C * Real.exp h) * (η * r)) = K := by rw [hK, he]; ring
  have hdir' : ∀ u ∈ (E.map (1 + H).mulVecLin).map A.mulVecLin,
      distTo (E.map A.mulVecLin) u ≤ K * eucl u := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have h1 := hdir v hv
    rw [hKe] at h1
    simpa [Matrix.add_mulVec] using h1
  -- the two planes have the dimension of `E`
  have hAi : Function.Injective A.mulVecLin := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 := hAinv v
    rw [show A *ᵥ v = 0 from hv] at h1
    have h2 : eucl v ≤ 0 := by simpa [eucl] using h1
    rw [eucl_eq_norm] at h2
    exact congrArg WithLp.ofLp (norm_le_zero_iff.1 h2)
  have hdim : Module.finrank ℝ ((E.map (1 + H).mulVecLin).map A.mulVecLin) =
      Module.finrank ℝ (E.map A.mulVecLin) := by
    rw [← (Submodule.equivMapOfInjective _ hAi _).finrank_eq,
      ← (Submodule.equivMapOfInjective _ hAi _).finrank_eq, ← LinearMap.range_domRestrict]
    refine LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 ?_)
    rintro ⟨v, hv⟩ h0
    have h1 : v + H *ᵥ v = 0 := by simpa [Matrix.add_mulVec] using h0
    have h2 := hsmall v hv
    rw [show H *ᵥ v = -v from (neg_eq_of_add_eq_zero_right h1).symm, Matrix.mulVec_neg,
      eucl_neg] at h2
    have h3 : eucl (A *ᵥ v) = 0 := le_antisymm (by linarith) (eucl_nonneg _)
    have h4 := hAinv v
    rw [h3, mul_zero, eucl_eq_norm] at h4
    exact Subtype.ext (congrArg WithLp.ofLp (norm_le_zero_iff.1 h4))
  exact gap_le hK0 (directed_gap_symm hdim hdir') hdir'

end Gap

/-! ### Table 15.1 -/

section Table

open LShapeArith

/-- (D) the second row of Table 15.1 (tex 5915–5917), as a function of `k`; zero for a `k` that is
not in the first row -/
def tab151 (k : ℕ) : ℤ :=
  match k with
  | 3 => 33 | 4 => 48 | 5 => 47 | 6 => 41 | 8 => 34 | 10 => 22 | 12 => 16 | 15 => 22
  | 20 => 15 | 24 => 9 | 30 => 4 | 40 => 2 | 120 => 1 | _ => 0

/-- the first row of Table 15.1 is the list of the divisors of `120` -/
lemma divisors_120 : Nat.divisors 120 =
    {1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60, 120} := by decide +kernel

/-- the rational bounds, rounded down after multiplication by `10³` -/
private lemma floor_lowerQ : ∀ k ∈ Nat.divisors 120,
    (tab151 k : ℚ) ≤ 1000 * lowerQ k ∧ 1000 * lowerQ k < tab151 k + 1 := by
  decide +kernel

/-- **Table 15.1** (tex 5911–5923): `10³ B_k ≥` the entry of the table, for the sixteen divisors
`k` of `120`:

| `k` | 1 | 2 | 3 | 4 | 5 | 6 | 8 | 10 | 12 | 15 | 20 | 24 | 30 | 40 | 60 | 120 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `10³ B_k ≥` | 0 | 0 | 33 | 48 | 47 | 41 | 34 | 22 | 16 | 22 | 15 | 9 | 4 | 2 | 0 | 1 |

`Bconst k` is `B_k = (π/k²) ∑*_h s(h, k) sin(2πh/k)` of (15.8). -/
theorem table_15_1 :
    0 ≤ 1000 * Bconst 1 ∧ 0 ≤ 1000 * Bconst 2 ∧ 33 ≤ 1000 * Bconst 3 ∧ 48 ≤ 1000 * Bconst 4 ∧
    47 ≤ 1000 * Bconst 5 ∧ 41 ≤ 1000 * Bconst 6 ∧ 34 ≤ 1000 * Bconst 8 ∧
    22 ≤ 1000 * Bconst 10 ∧ 16 ≤ 1000 * Bconst 12 ∧ 22 ≤ 1000 * Bconst 15 ∧
    15 ≤ 1000 * Bconst 20 ∧ 9 ≤ 1000 * Bconst 24 ∧ 4 ≤ 1000 * Bconst 30 ∧
    2 ≤ 1000 * Bconst 40 ∧ 0 ≤ 1000 * Bconst 60 ∧ 1 ≤ 1000 * Bconst 120 := by
  have key : ∀ k ∈ Nat.divisors 120, ((tab151 k : ℤ) : ℝ) ≤ 1000 * Bconst k := by
    intro k hk
    have h1 := (floor_lowerQ k hk).1
    have h2 := lowerQ_le k (Nat.pos_of_mem_divisors hk)
    have h3 : (((tab151 k : ℤ) : ℚ) : ℝ) ≤ ((1000 * lowerQ k : ℚ) : ℝ) := Rat.cast_le.2 h1
    rw [Rat.cast_mul] at h3
    have h4 : ((1000 : ℚ) : ℝ) = 1000 := by norm_num
    rw [h4, Rat.cast_intCast] at h3
    linarith
  rw [divisors_120] at key
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [tab151] using key 1 (by decide)
  · simpa [tab151] using key 2 (by decide)
  · simpa [tab151] using key 3 (by decide)
  · simpa [tab151] using key 4 (by decide)
  · simpa [tab151] using key 5 (by decide)
  · simpa [tab151] using key 6 (by decide)
  · simpa [tab151] using key 8 (by decide)
  · simpa [tab151] using key 10 (by decide)
  · simpa [tab151] using key 12 (by decide)
  · simpa [tab151] using key 15 (by decide)
  · simpa [tab151] using key 20 (by decide)
  · simpa [tab151] using key 24 (by decide)
  · simpa [tab151] using key 30 (by decide)
  · simpa [tab151] using key 40 (by decide)
  · simpa [tab151] using key 60 (by decide)
  · simpa [tab151] using key 120 (by decide)

/-- the entries of Table 15.1 are the rational bounds of the paper (tex 5925–5939), multiplied by
`10³` and rounded down, and they sum to `294` (tex 5907) -/
theorem table_15_1_rounded :
    (∀ k ∈ Nat.divisors 120, ⌊1000 * lowerQ k⌋ = tab151 k) ∧
      ∑ k ∈ Nat.divisors 120, tab151 k = 294 :=
  ⟨fun k hk => Int.floor_eq_iff.2 (floor_lowerQ k hk), by decide +kernel⟩

end Table

end Sat21
end RationalBilliards
