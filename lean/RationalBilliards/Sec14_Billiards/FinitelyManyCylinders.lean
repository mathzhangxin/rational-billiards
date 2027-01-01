/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.FiniteFibres
import RationalBilliards.Sec14_Billiards.CollapsingCylinders
import RationalBilliards.Sec14_Billiards.CylindersSaddles
import RationalBilliards.Strata.E1_PeriodsAdditive

/-!
# A translation surface has finitely many cylinders of bounded circumference

The count `N_X(L)` of the paper (tex 259–264) is finite for every marked translation surface.
The proof uses no counting theorem from the literature:

* `finite_vectors`: the period vectors of the closed geodesics of length at most `R` form a finite
  set.  The surface has finitely many patches with primitives of the form; a closed geodesic of
  length at most `R` is cut into a bounded number of pieces, each in one patch, and the period
  vector is a sum of a bounded number of differences of primitives, which have finitely many values;
* `finite_of_vector`: finitely many cylinders have the same vector, by their charges to the sectors
  at the marked points (`Cylinder.exists_charge`);
* **`finite_cylinders`**, `cylCount_lt_top'`.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat18Cnt

open Sat11Top Sat12Com Sat13 Sec13 Sat19

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- the differences of the primitives on the patches have finitely many values -/
lemma finite_differences {ξ : FF S₀} (P : Prs p₀ ξ) :
    (⋃ q : P.ι × P.ι, (fun y => P.f q.1 y - P.f q.2 y) '' (P.K q.1 ∩ P.K q.2)).Finite := by
  classical
  refine Set.finite_iUnion fun q => ?_
  have hc : IsCompact (P.K q.1 ∩ P.K q.2) := (P.isCompact _).inter (P.isCompact _)
  have h1 : ∀ x ∈ P.K q.1 ∩ P.K q.2, ∃ U ∈ 𝓝 x, ∀ y ∈ U,
      P.f q.1 y - P.f q.2 y = P.f q.1 x - P.f q.2 x := fun x hx => by
    have h2 := const_of_hd (f := P.f q.1) (g := P.f q.2) (x := x) (η := ξ)
      (by filter_upwards [(P.isOpen _).mem_nhds (P.sub _ hx.1)] with y hy using P.hd _ y hy)
      (by filter_upwards [(P.isOpen _).mem_nhds (P.sub _ hx.2)] with y hy using P.hd _ y hy)
    exact ⟨_, h2, fun y hy => hy⟩
  choose! U hU hUc using h1
  obtain ⟨t, ht, htc⟩ := hc.elim_nhds_subcover U hU
  refine (t.finite_toSet.image fun x => P.f q.1 x - P.f q.2 x).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (htc hy)
  exact ⟨x, hx, (hUc x (ht x hx) y hyx).symm⟩

/-- **finitely many period vectors of closed geodesics of bounded length** -/
theorem finite_vectors (α : TranslationStructure S₀ p₀ κ) (R : ℝ) :
    {v : ℂ | ‖v‖ ≤ R ∧ ∃ γ, IsClosedGeo α γ v}.Finite := by
  classical
  rcases lt_or_ge R 0 with hR | hR
  · refine finite_empty.subset fun v hv => ?_
    exact absurd (hv.1.trans_lt hR) (not_lt.2 (norm_nonneg v))
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  obtain ⟨P⟩ := exists_prs (p₀ := p₀) (isCl_cv α)
  -- short pieces stay in one patch
  have h1 : ∀ x : S₀, ∃ (j : P.ι) (O : Set S₀) (τ : ℝ), O ∈ 𝓝 x ∧ 0 < τ ∧ ∀ γ : ℝ → S₀,
      ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ → (∀ t, ‖pathVelocity α γ t‖ ≤ R) →
        ∀ s₀ s, γ s₀ ∈ O → s₀ ≤ s → s - s₀ < τ → γ s ∈ P.K j := fun x => by
    obtain ⟨j, hj⟩ := P.cover x
    obtain ⟨O, hO, τ, hτ, h⟩ := (Conv.const α).short hR x hj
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
  have hfin : (Set.pi univ fun _ : Fin (N + 1) => D).Finite := Set.Finite.pi fun _ => hDf
  refine (hfin.image fun d => ∑ k, d k).subset ?_
  rintro v ⟨hvR, γ, hγ⟩
  have hsm : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ := fun s => cdiff_of_sol h𝓛
    (sol_of_geo h𝓛 hγ.toIsGeo s) ((Complex.ofRealCLM.contDiff.mul contDiff_const).contDiffAt)
  have hvel : ∀ s, ‖pathVelocity α γ s‖ ≤ R := fun s => by rw [hγ.vel]; exact hvR
  -- the patch of each piece
  have hpatch : ∀ k : ℕ, ∃ j : P.ι, ∀ s ∈ Icc ((k : ℝ) / N) ((k + 1 : ℕ) / N), γ s ∈ P.K j :=
    fun k => by
      have hk : γ ((k : ℝ) / N) ∈ ⋃ y ∈ t, O y := by rw [ht]; exact mem_univ _
      obtain ⟨x, hx, hkx⟩ := mem_iUnion₂.1 hk
      refine ⟨J x, fun s h => hs x γ hsm hvel _ s hkx h.1 ?_⟩
      have h2 : ((k + 1 : ℕ) : ℝ) / N = k / N + 1 / N := by push_cast; ring
      have h3 := h.2
      rw [h2] at h3
      linarith [hmin x hx]
  choose j hj using hpatch
  -- the primitive along a piece
  have hle : ∀ k : ℕ, (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N := fun k =>
    div_le_div_of_nonneg_right (by push_cast; linarith) hN0.le
  have hint : ∀ k : ℕ, P.f (j k) (γ (((k + 1 : ℕ) : ℝ) / N)) - P.f (j k) (γ ((k : ℝ) / N)) =
      v / N := fun k => by
    have h2 : ∀ s ∈ Icc ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N),
        HasDerivWithinAt (fun s : ℝ => P.f (j k) (γ s) - (s : ℂ) * v) 0
          (Icc ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N)) s := fun s h => by
      have h3 := hasDerivAt_fv (P.hd (j k) _ (P.sub _ (hj k s h))) (hγ.mdiff s)
      have h4 : fv (cv α) γ s = v := hγ.vel s
      rw [h4] at h3
      have h5 : HasDerivAt (fun s : ℝ => (s : ℂ) * v) v s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const v
      have h6 := h3.sub h5
      rw [sub_self] at h6
      exact h6.hasDerivWithinAt
    have hcx : Convex ℝ (Icc ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N)) :=
      convex_Icc _ _
    have h3 := hcx.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h2
      (fun s _ => by rw [norm_zero])
      (left_mem_Icc.2 (hle k)) (right_mem_Icc.2 (hle k))
    rw [zero_mul] at h3
    have h4 := norm_le_zero_iff.1 h3
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
    push_cast at h4 ⊢
    linear_combination h4
  have hper : γ ((N : ℝ) / N) = γ ((0 : ℕ) / N) := by
    rw [div_self hN0.ne', Nat.cast_zero, zero_div]
    simpa using hγ.periodic 0
  -- the sum of the differences
  have hsum : ∀ n : ℕ, (n : ℂ) * (v / N) =
      ∑ k ∈ Finset.range n, (P.f (j k) (γ (((k + 1 : ℕ) : ℝ) / N)) -
        P.f (j (k + 1)) (γ (((k + 1 : ℕ) : ℝ) / N))) +
        (P.f (j n) (γ ((n : ℝ) / N)) - P.f (j 0) (γ (((0 : ℕ) : ℝ) / N))) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := hint n
      push_cast at ih this ⊢
      linear_combination ih - this
  have hmemL : ∀ k : ℕ, γ ((k : ℝ) / N) ∈ P.K (j k) := fun k => hj k _ (left_mem_Icc.2 (hle k))
  have hmemR : ∀ k : ℕ, γ (((k + 1 : ℕ) : ℝ) / N) ∈ P.K (j k) := fun k =>
    hj k _ (right_mem_Icc.2 (hle k))
  refine ⟨Fin.snoc (α := fun _ => ℂ) (fun k : Fin N => P.f (j k) (γ (((k + 1 : ℕ) : ℝ) / N)) -
    P.f (j (k + 1)) (γ (((k + 1 : ℕ) : ℝ) / N)))
    (P.f (j N) (γ ((N : ℝ) / N)) - P.f (j 0) (γ (((0 : ℕ) : ℝ) / N))), fun k _ => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [Fin.snoc_last, hper]
      exact hDm _ _ _ (hper ▸ hmemL N) (hmemL 0)
    · rw [Fin.snoc_castSucc]
      exact hDm _ _ _ (hmemR k) (hmemL (k + 1))
  · have h2 := hsum N
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
    rw [mul_div_cancel₀ _ hNC] at h2
    rw [h2]
    beta_reduce
    rw [Fin.sum_univ_castSucc, Fin.snoc_last]
    simp only [Fin.snoc_castSucc]
    rw [Fin.sum_univ_eq_sum_range fun k => P.f (j k) (γ (((k + 1 : ℕ) : ℝ) / N)) -
      P.f (j (k + 1)) (γ (((k + 1 : ℕ) : ℝ) / N))]

/-- **finitely many cylinders with one period vector** (tex 5330–5342) -/
theorem finite_of_vector (hp : Function.Injective p₀) [Nonempty (Fin m)]
    (α : TranslationStructure S₀ p₀ κ) (v : ℂ) : {c : Cylinder α | c.vec = v}.Finite := by
  classical
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  set K := ∑ i, κ i + 1 with hK
  have hk : ∀ i, 𝓛.k (p₀ i) + 1 ≤ K := fun i => by
    rw [h𝓛.1, ordFun_marked hp]
    have := Finset.single_le_sum (f := κ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  choose s hs hsad i B hB ε hε hpt using fun c : Cylinder α => c.exists_charge h𝓛
  choose f hf using fun (i : Fin m) (a : ℂ) => exists_label (𝓛.k (p₀ i)) K (hk i) a
  refine Set.Finite.of_injOn (f := fun c => (i c, f (i c) (-Complex.I * (c.vec / ‖c.vec‖)) (B c)))
    (t := (univ : Set (Fin m × Fin K))) (fun _ _ => mem_univ _) ?_ finite_univ
  intro c hc c' hc' h
  have hcc : c'.vec = c.vec := hc'.trans hc.symm
  simp only [Prod.mk.injEq] at h
  obtain ⟨h2, h3⟩ := h
  rw [← h2, hcc] at h3
  have hB' := hB c'
  rw [← h2, hcc] at hB'
  have h4 : B c = B c' := hf _ _ (hB c) hB' h3
  -- a common point
  have hv := norm_pos_iff.2 c.vec_ne
  set u := c.vec / ‖c.vec‖ with hud
  have hu0 : u ≠ 0 := div_ne_zero c.vec_ne (by exact_mod_cast hv.ne')
  have hun : ‖u‖ = 1 := by
    rw [hud, norm_div, Complex.norm_real, norm_norm, div_self hv.ne']
  set η := min (ε c) (ε c') / 2 with hη
  have hη0 : 0 < η := half_pos (lt_min (hε c) (hε c'))
  set ω : ℂ := -(η * Complex.I) * u with hω
  have hωn : ‖ω‖ = η := by
    rw [hω, norm_mul, hun, mul_one, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη0]
  have hωi : (ω / u).im < 0 := by
    rw [hω, mul_div_cancel_right₀ _ hu0]; simpa using hη0
  have hlt : η < min (ε c) (ε c') := half_lt_self (lt_min (hε c) (hε c'))
  have p1 := hpt c ω (by rw [hωn]; exact hlt.trans_le (min_le_left _ _)) hωi
  have p2 := hpt c' ω (by rw [hωn]; exact hlt.trans_le (min_le_right _ _))
    (by rw [hcc]; exact hωi)
  rw [← hud] at p1
  rw [hcc, ← h2, ← h4] at p2
  obtain ⟨-, q1'⟩ := c.band_eq p1
  obtain ⟨-, q2'⟩ := c'.band_eq p2
  refine Cylinder.ext hcc.symm ?_
  rw [q1', q2', hcc]

/-- **finitely many cylinders of bounded circumference** -/
theorem finite_cylinders (hp : Function.Injective p₀) [Nonempty (Fin m)]
    (α : TranslationStructure S₀ p₀ κ) (R : ℝ) : {c : Cylinder α | ‖c.vec‖ ≤ R}.Finite := by
  refine ((finite_vectors α R).biUnion fun v _ => finite_of_vector hp α v).subset fun c hc => ?_
  obtain ⟨x, hx⟩ := c.nonempty
  obtain ⟨γ, hγ, -⟩ := (c.band_eq hx).1
  exact mem_iUnion₂.2 ⟨c.vec, ⟨hc, γ, hγ⟩, rfl⟩

/-- the count `N_X(L)` is finite -/
theorem cylCount_lt_top' (hp : Function.Injective p₀) [Nonempty (Fin m)]
    (α : TranslationStructure S₀ p₀ κ) (R : ℝ) : cylCount α R < ⊤ :=
  (finite_cylinders hp α R).encard_lt_top

end Sat18Cnt
end RationalBilliards
