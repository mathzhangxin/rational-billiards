/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.FinitelyManyCylinders
import RationalBilliards.Sec14_Billiards.SaddlesFiniteCharge

/-!
# A translation surface has finitely many saddle connections of bounded length

The count `N^sc_X(L)` is finite for every marked translation surface, of any area and any genus,
with regular marked points allowed.  The proof uses no counting theorem from the literature; it is
that of `finite_vectors` for the closed geodesics:

* `finite_saddleHol`: the holonomies of length at most `R` form a finite set.  The surface has
  finitely many patches with primitives of the form; a saddle connection of length at most `R` is
  cut into a bounded number of pieces, each in one patch, and its holonomy is a sum of a bounded
  number of differences of primitives, which have finitely many values, and of values at the marked
  points;
* **`sadCount_lt_top'`**: `N^sc_X(L) < ∞`, with `sadCount_le`.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat18Cnt

open Moduli Sat11Top Sat12Com Sat13 Sec13 Sat19

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- **finitely many holonomies of saddle connections of bounded length** -/
theorem finite_saddleHol (α : TranslationStructure S₀ p₀ κ) (R : ℝ) :
    (saddleHol α ∩ closedBall 0 R).Finite := by
  classical
  rcases lt_or_ge R 0 with hR | hR
  · refine finite_empty.subset fun v hv => ?_
    rw [closedBall_eq_empty.2 hR, inter_empty] at hv; exact hv
  obtain ⟨P⟩ := exists_prs (p₀ := p₀) (isCl_cv α)
  -- the change of time
  set θ : ℝ → ℝ := Real.smoothTransition with hθ
  have hθc : ContDiff ℝ 1 θ := Real.smoothTransition.contDiff (n := 1)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ τ, ‖deriv θ τ‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      (hθc.continuous_deriv le_rfl).continuousOn
    refine ⟨max B 0, fun τ => ?_⟩
    by_cases hτ : τ ∈ Icc (0 : ℝ) 1
    · exact (hB τ hτ).trans (le_max_left _ _)
    · have h0 : deriv θ τ = 0 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hτ
        rcases hτ with h | h
        · have : θ =ᶠ[𝓝 τ] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds h] with s hs using
              Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
          rw [this.deriv_eq, deriv_const]
        · have : θ =ᶠ[𝓝 τ] fun _ => 1 := by
            filter_upwards [Ioi_mem_nhds h] with s hs using
              Real.smoothTransition.one_of_one_le (le_of_lt hs)
          rw [this.deriv_eq, deriv_const]
      rw [h0, norm_zero]; exact le_max_right _ _
  -- short pieces stay in one patch
  have h1 : ∀ x : S₀, ∃ (j : P.ι) (O : Set S₀) (τ : ℝ), O ∈ 𝓝 x ∧ 0 < τ ∧ ∀ γ : ℝ → S₀,
      ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ → (∀ t, ‖pathVelocity α γ t‖ ≤ B * R) →
        ∀ s₀ s, γ s₀ ∈ O → s₀ ≤ s → s - s₀ < τ → γ s ∈ P.K j := fun x => by
    obtain ⟨j, hj⟩ := P.cover x
    obtain ⟨O, hO, τ, hτ, h⟩ := (Conv.const α).short
      (mul_nonneg ((norm_nonneg _).trans (hB 0)) hR) x hj
    exact ⟨j, O, τ, hO, hτ, h.exists.choose_spec⟩
  choose J O τ hO hτ hs using h1
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover O hO
  have htne : t.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    obtain ⟨x⟩ := (inferInstance : Nonempty S₀)
    have : x ∈ (⋃ y ∈ t, O y) := ht ▸ mem_univ x
    rw [h] at this; simp at this
  obtain ⟨x₁, hx₁, hmin⟩ := t.exists_min_image τ htne
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / τ x₁)
  have hN0 : (0 : ℝ) < N := (one_div_pos.2 (hτ x₁)).trans hN
  have hNτ : 1 / (N : ℝ) < τ x₁ := by rwa [one_div_lt hN0 (hτ x₁)]
  set D : Set ℂ := ⋃ q : P.ι × P.ι, (fun y => P.f q.1 y - P.f q.2 y) '' (P.K q.1 ∩ P.K q.2)
    with hD
  have hDf : D.Finite := finite_differences P
  have hDm : ∀ i j y, y ∈ P.K i → y ∈ P.K j → P.f i y - P.f j y ∈ D := fun i j y hi hj =>
    mem_iUnion.2 ⟨(i, j), y, ⟨hi, hj⟩, rfl⟩
  -- the values of the primitives at the marked points
  set E : Set ℂ := range fun q : P.ι × Fin m => P.f q.1 (p₀ q.2) with hE
  have : Finite P.ι := @Finite.of_fintype _ P.fin
  have hEf : E.Finite := finite_range _
  have hfin : (Set.pi univ fun _ : Fin N => D).Finite := Set.Finite.pi fun _ => hDf
  refine ((hfin.prod (hEf.prod hEf)).image fun d => ∑ k, d.1 k + (d.2.1 - d.2.2)).subset ?_
  rintro c ⟨⟨γ, hγ⟩, hcR⟩
  rw [mem_closedBall_zero_iff] at hcR
  obtain ⟨δ, ⟨hsm, h0, h1⟩, hv⟩ := Usc.Sys.exists_saddle_path hγ
  have hv' : ∀ s, fv (cv α) δ s = deriv θ s • c := hv
  have hvel : ∀ s, ‖pathVelocity α δ s‖ ≤ B * R := fun s => by
    rw [show pathVelocity α δ s = deriv θ s • c from hv s, norm_smul]
    exact mul_le_mul (hB s) hcR (norm_nonneg _) ((norm_nonneg _).trans (hB 0))
  -- the patch of each piece
  have hpatch : ∀ k : ℕ, ∃ j : P.ι, ∀ s ∈ Icc ((k : ℝ) / N) ((k + 1 : ℕ) / N), δ s ∈ P.K j :=
    fun k => by
      have hk : δ ((k : ℝ) / N) ∈ ⋃ y ∈ t, O y := by rw [ht]; exact mem_univ _
      obtain ⟨x, hx, hkx⟩ := mem_iUnion₂.1 hk
      refine ⟨J x, fun s h => hs x δ hsm hvel _ s hkx h.1 ?_⟩
      have h2 : ((k + 1 : ℕ) : ℝ) / N = k / N + 1 / N := by push_cast; ring
      have h3 := h.2
      rw [h2] at h3
      linarith [hmin x hx]
  choose j hj using hpatch
  -- the primitive along a piece
  have hle : ∀ k : ℕ, (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N := fun k =>
    div_le_div_of_nonneg_right (by push_cast; linarith) hN0.le
  have hint : ∀ k : ℕ, P.f (j k) (δ (((k + 1 : ℕ) : ℝ) / N)) - P.f (j k) (δ ((k : ℝ) / N)) =
      ((θ (((k + 1 : ℕ) : ℝ) / N) - θ ((k : ℝ) / N) : ℝ) : ℂ) * c := fun k => by
    have h2 : ∀ s ∈ Icc ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N),
        HasDerivWithinAt (fun s : ℝ => P.f (j k) (δ s) - (θ s : ℂ) * c) 0
          (Icc ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N)) s := fun s h => by
      have h3 := hasDerivAt_fv (P.hd (j k) _ (P.sub _ (hj k s h)))
        (hsm.mdifferentiable one_ne_zero s)
      rw [hv' s] at h3
      have h5 : HasDerivAt (fun s : ℝ => (θ s : ℂ) * c) (deriv θ s • c) s := by
        rw [Complex.real_smul]
        exact ((hθc.differentiable one_ne_zero s).hasDerivAt.ofReal_comp).mul_const c
      have h6 := h3.sub h5
      rw [sub_self] at h6
      exact h6.hasDerivWithinAt
    have hcx : Convex ℝ (Icc ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N)) := convex_Icc _ _
    have h3 := hcx.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h2
      (fun s _ => by rw [norm_zero])
      (left_mem_Icc.2 (hle k)) (right_mem_Icc.2 (hle k))
    rw [zero_mul] at h3
    have h4 := norm_le_zero_iff.1 h3
    push_cast at h4 ⊢
    linear_combination h4
  -- the sum of the differences
  have hsum : ∀ n : ℕ, ((θ ((n : ℝ) / N) - θ (((0 : ℕ) : ℝ) / N) : ℝ) : ℂ) * c =
      ∑ k ∈ Finset.range n, (P.f (j k) (δ (((k + 1 : ℕ) : ℝ) / N)) -
        P.f (j (k + 1)) (δ (((k + 1 : ℕ) : ℝ) / N))) +
        (P.f (j n) (δ ((n : ℝ) / N)) - P.f (j 0) (δ (((0 : ℕ) : ℝ) / N))) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := hint n
      push_cast at ih this ⊢
      linear_combination ih - this
  have hmemL : ∀ k : ℕ, δ ((k : ℝ) / N) ∈ P.K (j k) := fun k => hj k _ (left_mem_Icc.2 (hle k))
  have hmemR : ∀ k : ℕ, δ (((k + 1 : ℕ) : ℝ) / N) ∈ P.K (j k) := fun k =>
    hj k _ (right_mem_Icc.2 (hle k))
  have e0 : ((0 : ℕ) : ℝ) / N = 0 := by simp
  have e1 : (N : ℝ) / N = 1 := div_self hN0.ne'
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  refine ⟨(fun k : Fin N => P.f (j k) (δ (((k + 1 : ℕ) : ℝ) / N)) -
    P.f (j (k + 1)) (δ (((k + 1 : ℕ) : ℝ) / N)),
    (P.f (j N) (δ ((N : ℝ) / N)), P.f (j 0) (δ (((0 : ℕ) : ℝ) / N)))),
    ⟨fun k _ => ?_, ⟨(j N, b), ?_⟩, ⟨(j 0, a), ?_⟩⟩, ?_⟩
  · exact hDm _ _ _ (hmemR k) (hmemL (k + 1))
  · show P.f (j N) (p₀ b) = _
    rw [e1, hb]
  · show P.f (j 0) (p₀ a) = _
    rw [e0, ha]
  · have h2 := hsum N
    rw [e1, e0, hθ, Real.smoothTransition.one, Real.smoothTransition.zero, sub_zero,
      Complex.ofReal_one, one_mul] at h2
    beta_reduce
    dsimp only
    rw [Fin.sum_univ_eq_sum_range fun k => P.f (j k) (δ (((k + 1 : ℕ) : ℝ) / N)) -
      P.f (j (k + 1)) (δ (((k + 1 : ℕ) : ℝ) / N)), e1, e0]
    exact h2.symm

/-- **the count `N^sc_X(L)` is finite**, for every marked translation surface -/
theorem sadCount_lt_top' (hp : Function.Injective p₀) (α : TranslationStructure S₀ p₀ κ) (R : ℝ) :
    sadCount α R < ⊤ := by
  refine (sadCount_le hp α R).trans_lt (lt_top_iff_ne_top.2 ?_)
  exact WithTop.mul_ne_top (finite_saddleHol α R).encard_lt_top.ne (ENat.natCast_ne_top _)

/-- finitely many saddle connections of bounded length -/
theorem finite_saddles (hp : Function.Injective p₀) (α : TranslationStructure S₀ p₀ κ) (R : ℝ) :
    {c : Saddle α | ‖c.vec‖ ≤ R}.Finite :=
  encard_lt_top_iff.1 (sadCount_lt_top' hp α R)

end Sat18Cnt
end RationalBilliards
