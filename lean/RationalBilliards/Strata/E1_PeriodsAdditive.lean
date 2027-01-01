/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C19_Scaling
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Every surface, 1: periods and additive maps

`S₀` is any compact connected smooth surface with marked points `p₀`; `ξ` is a closed form that
vanishes near them.

* `Prs`: a finite cover of `S₀` by open sets with primitives of `ξ` that vanish at the marked
  points, and a partition of unity;
* **`exists_additive`**: for every additive `L : ℂ → ℂ` there is a closed form whose relative
  periods are `L` of those of `ξ` (tex: `H¹(S, Σ; ℂ) = H¹(S, Σ; ℚ) ⊗ ℂ`, in the elementary form that
  is needed);
* `exists_fg`: the relative periods of `ξ` lie in a finitely generated group;
* **`exists_intg_comb`**: `ξ` has the relative periods of a combination of closed forms with
  integral relative periods;
* **`exists_gauss`**: in the component of every structure of the space there is one whose relative
  periods are Gaussian integers (a square-tiled surface).

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold ContDiff

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) a finite cover by open sets with primitives of `ξ` that vanish at the marked points, compact
sets in them that cover, and a partition of unity -/
structure Prs (p₀ : Fin m → S₀) (ξ : FF S₀) where
  /-- the indices -/
  ι : Type
  [fin : Fintype ι]
  /-- the open sets -/
  O : ι → Set S₀
  /-- compact sets in them -/
  K : ι → Set S₀
  /-- the primitives -/
  f : ι → S₀ → ℂ
  /-- the partition of unity -/
  ρ : ι → S₀ → ℝ
  isOpen : ∀ k, IsOpen (O k)
  sub : ∀ k, K k ⊆ O k
  isCompact : ∀ k, IsCompact (K k)
  cover : ∀ x, ∃ k, K k ∈ 𝓝 x
  hd : ∀ k, ∀ y ∈ O k, HD (f k) (ξ y) y
  zero : ∀ k i, p₀ i ∈ O k → f k (p₀ i) = 0
  smooth : ∀ k, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) 1 (ρ k)
  supp : ∀ k x, x ∉ O k → ∀ᶠ y in 𝓝 x, ρ k y = 0
  sum : ∀ x, ∑ k, ρ k x = 1

attribute [instance] Prs.fin

theorem exists_prs {ξ : FF S₀} (hξ : IsCl ξ) :
    Nonempty (Prs p₀ ξ) := by
  classical
  have := isManifold_one (S₀ := S₀)
  have := ChartedSpace.locallyCompactSpace ℂ S₀
  have h1 : ∀ x : S₀, ∃ (O : Set S₀) (f : S₀ → ℂ), IsOpen O ∧ x ∈ O ∧ (∀ y ∈ O, HD f (ξ y) y) ∧
      f x = 0 ∧ ∀ i, p₀ i ∈ O → p₀ i = x := fun x => by
    obtain ⟨g, -, hg⟩ := hξ x
    have h2 : (range p₀ \ {x})ᶜ ∈ 𝓝 x :=
      ((finite_range p₀).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    obtain ⟨O, hO, hOo, hx⟩ := _root_.mem_nhds_iff.1 (inter_mem hg h2)
    refine ⟨O, fun y => g y + -g x, hOo, hx, fun y hy => ?_, add_neg_cancel _, fun i hi => ?_⟩
    · have := (hO hy).1.add (HD.const (-g x) y)
      rwa [add_zero] at this
    · by_contra hne
      exact (hO hi).2 ⟨mem_range_self i, hne⟩
  choose O f hOo hxO hf h0 hp using h1
  have h2 : ∀ x, ∃ K ⊆ O x, IsCompact K ∧ K ∈ 𝓝 x := fun x => by
    obtain ⟨K, hK, hKO, hKc⟩ := local_compact_nhds ((hOo x).mem_nhds (hxO x))
    exact ⟨K, hKO, hKc, hK⟩
  choose K hKO hKc hKx using h2
  obtain ⟨t', ht2⟩ := isCompact_univ.elim_nhds_subcover (fun x => interior (K x)) fun x _ =>
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 (hKx x))
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) (isClosed_univ (X := S₀))
    (fun k : t' => O k) (fun k => hOo k) fun x _ => by
      obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 (ht2.2 (mem_univ x))
      exact mem_iUnion.2 ⟨⟨k, hk⟩, hKO k (interior_subset hx)⟩
  refine ⟨⟨t', fun k => O k, fun k => K k, fun k => f k, fun k => ρ k, fun k => hOo k,
    fun k => hKO k, fun k => hKc k, fun x => ?_, fun k => hf k, fun k i hi => ?_,
    fun k => ?_, fun k x hx => ?_, fun x => ?_⟩⟩
  · obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 (ht2.2 (mem_univ x))
    exact ⟨⟨k, hk⟩, mem_interior_iff_mem_nhds.1 hx⟩
  · rw [hp k i hi]; exact h0 k
  · exact (ρ k).contMDiff.of_le (by simp)
  · have h4 : x ∉ tsupport (ρ k) := fun h => hx (hρ k h)
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h4] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  · have h4 := ρ.sum_eq_one (mem_univ x)
    rwa [finsum_eq_sum_of_fintype] at h4

/-- the running integral of a closed form along a path is a primitive along it, up to a constant -/
lemma run_near {ξ : FF S₀} (hξ : IsCl ξ) {δ : ℝ → S₀} (h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) {g : S₀ → ℂ}
    {t : ℝ} (hg : ∀ᶠ y in 𝓝 (δ t), HD g (ξ y) y) : ∀ᶠ s in 𝓝 t,
      (∫ r in (0 : ℝ)..s, fv ξ δ r) = g (δ s) + ((∫ r in (0 : ℝ)..t, fv ξ δ r) - g (δ t)) := by
  have hc := hξ.continuous_fv h1
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((h1.continuous.tendsto t).eventually hg)
  let I : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, fv ξ δ s
  have hI : ∀ t, HasDerivAt I (fv ξ δ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h6 : ∀ s ∈ ball t r, HasDerivAt (fun s => I s - g (δ s)) 0 s := fun s hs => by
    have := (hI s).sub (hasDerivAt_fv (hb s hs) (h1.mdifferentiable one_ne_zero s))
    rwa [sub_self] at this
  filter_upwards [ball_mem_nhds t hr] with s hs
  have h7 := (convex_ball t r).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun s hs => (h6 s hs).hasDerivWithinAt) (fun s _ => by rw [norm_zero])
    (mem_ball_self hr) hs
  rw [zero_mul] at h7
  have h8 := sub_eq_zero.1 (norm_le_zero_iff.1 h7)
  change I s = g (δ s) + (I t - g (δ t))
  linear_combination h8

namespace Prs

variable {ξ : FF S₀} (P : Prs p₀ ξ) (L : ℂ →+ ℂ)

/-- (D) the comparison function `∑ ρ_k L (c - f_k)` -/
noncomputable def Φ (c : ℂ) (x : S₀) : ℂ := ∑ k, (P.ρ k x : ℂ) * L (c - P.f k x)

lemma Φ_add (c c' : ℂ) (x : S₀) : P.Φ L (c + c') x = P.Φ L c x + L c' := by
  have h1 : ∑ k, (P.ρ k x : ℂ) = 1 := by exact_mod_cast P.sum x
  calc P.Φ L (c + c') x = ∑ k, ((P.ρ k x : ℂ) * L (c - P.f k x) + (P.ρ k x : ℂ) * L c') := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show c + c' - P.f k x = (c - P.f k x) + c' by ring, map_add]; ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]; rfl

lemma ρ_zero {k : P.ι} {x : S₀} (h : x ∉ P.O k) : P.ρ k x = 0 := (P.supp k x h).self_of_nhds

lemma Φ_marked (c : ℂ) (i : Fin m) : P.Φ L c (p₀ i) = L c := by
  have h1 : ∑ k, (P.ρ k (p₀ i) : ℂ) = 1 := by exact_mod_cast P.sum (p₀ i)
  rw [Φ, ← one_mul (L c), ← h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : p₀ i ∈ P.O k
  · rw [P.zero k i h, sub_zero]
  · rw [P.ρ_zero h]; simp

/-- with a primitive `g` near `x` in the place of `c`, the function is a combination of the
partition of unity near `x` -/
lemma Φ_near {g : S₀ → ℂ} {x : S₀} (hg : ∀ᶠ y in 𝓝 x, HD g (ξ y) y) :
    ∀ᶠ y in 𝓝 x, P.Φ L (g y) y = ∑ k, (P.ρ k y : ℂ) * L (g x - P.f k x) := by
  have h1 : ∀ k, ∀ᶠ y in 𝓝 x, (P.ρ k y : ℂ) * L (g y - P.f k y) =
      (P.ρ k y : ℂ) * L (g x - P.f k x) := fun k => by
    by_cases h : x ∈ P.O k
    · have h2 := const_of_hd hg (by
        filter_upwards [(P.isOpen k).mem_nhds h] with y hy using P.hd k y hy)
      filter_upwards [h2] with y hy
      rw [hy]
    · filter_upwards [P.supp k x h] with y hy
      rw [hy]; simp
  filter_upwards [Filter.eventually_all.2 h1] with y hy
  exact Finset.sum_congr rfl fun k _ => hy k

lemma c1_ρ (c : P.ι → ℂ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 fun y => ∑ k, (P.ρ k y : ℂ) * c k := by
  have h1 : ∀ k, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 fun y => (P.ρ k y : ℂ) * c k := fun k => by
    have h2 : ContDiff ℝ 1 fun r : ℝ => (r : ℂ) * c k :=
      Complex.ofRealCLM.contDiff.mul contDiff_const
    exact h2.contMDiff.comp (P.smooth k)
  have h3 := ContMDiff.sum (t := Finset.univ) (f := fun k y => (P.ρ k y : ℂ) * c k)
    fun k _ => h1 k
  exact h3

variable (hξ : IsCl ξ)

/-- (D) a primitive near `x` -/
noncomputable def pr (x : S₀) : S₀ → ℂ := (hξ x).choose

lemma pr_hd (x : S₀) : ∀ᶠ y in 𝓝 x, HD (pr hξ x) (ξ y) y := (hξ x).choose_spec.2

/-- (D) the form with the periods `L ∘ (periods of ξ)` -/
noncomputable def η : FF S₀ := fun x => dm (fun y => P.Φ L (pr hξ x y) y) x

/-- `Φ (g, ·)` is a primitive, for every primitive `g` of `ξ` -/
lemma hd_η {g : S₀ → ℂ} {x : S₀} (hg : ∀ᶠ y in 𝓝 x, HD g (ξ y) y) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun y => P.Φ L (g y) y) x ∧
      HD (fun y => P.Φ L (g y) y) (P.η L hξ x) x := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun y => P.Φ L (g y) y) x :=
    ((P.c1_ρ _) x).congr_of_eventuallyEq (P.Φ_near L hg)
  refine ⟨h1, ?_⟩
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun y => P.Φ L (pr hξ x y) y) x :=
    ((P.c1_ρ _) x).congr_of_eventuallyEq (P.Φ_near L (pr_hd hξ x))
  have h3 := (HD.of_contMDiffAt h2).add (HD.const (L (g x - pr hξ x x)) x)
  rw [add_zero] at h3
  refine h3.congr ?_
  filter_upwards [const_of_hd hg (pr_hd hξ x)] with y hy
  rw [← P.Φ_add]
  congr 1
  linear_combination hy

lemma isCl_η : IsCl (P.η L hξ) := fun x => by
  refine ⟨_, (P.hd_η L hξ (pr_hd hξ x)).1, ?_⟩
  filter_upwards [(pr_hd hξ x).eventually_nhds] with y hy using (P.hd_η L hξ hy).2

lemma η_zero (hv : ∀ i, ∀ᶠ y in 𝓝 (p₀ i), ξ y = 0) (i : Fin m) :
    ∀ᶠ y in 𝓝 (p₀ i), P.η L hξ y = 0 := by
  have h0 : ∀ᶠ y in 𝓝 (p₀ i), HD (fun _ : S₀ => (0 : ℂ)) (ξ y) y := by
    filter_upwards [hv i] with y hy
    rw [hy]; exact HD.const 0 y
  have h1 := P.Φ_near L h0
  have h2 : ∀ᶠ y in 𝓝 (p₀ i), P.Φ L 0 y = 0 := by
    have h3 : ∀ᶠ y in 𝓝 (p₀ i), ∀ k, (P.ρ k y : ℂ) * L (0 - P.f k (p₀ i)) = 0 :=
      Filter.eventually_all.2 fun k => by
        by_cases h : p₀ i ∈ P.O k
        · refine Eventually.of_forall fun y => ?_
          rw [P.zero k i h, sub_zero, map_zero, mul_zero]
        · filter_upwards [P.supp k _ h] with y hy
          rw [hy]; simp
    filter_upwards [h1, h3] with y a b
    rw [a]; exact Finset.sum_eq_zero fun k _ => b k
  filter_upwards [h0.eventually_nhds, h2.eventually_nhds] with y a b
  have h3 := (P.hd_η L hξ a).2
  exact h3.unique ((HD.const (0 : ℂ) y).congr b)

/-- **the periods** -/
theorem fP_η {δ : ℝ → S₀} (hδ : Adm p₀ δ) : fP (P.η L hξ) δ = L (fP ξ δ) := by
  obtain ⟨h1, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hδ
  have hc := hξ.continuous_fv h1
  let I : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, fv ξ δ s
  have hI : ∀ t, HasDerivAt I (fv ξ δ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hM : ∀ t, HasDerivAt (fun t => P.Φ L (I t) (δ t)) (fv (P.η L hξ) δ t) t := fun t => by
    have h2 := pr_hd hξ (δ t)
    have h3 := hasDerivAt_fv (P.hd_η L hξ h2).2 (h1.mdifferentiable one_ne_zero t)
    have h4 := run_near hξ h1 h2
    refine (h3.add_const (L (I t - pr hξ (δ t) (δ t)))).congr_of_eventuallyEq ?_
    filter_upwards [h4] with s hs
    rw [show I s = _ from hs, P.Φ_add]
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hM t)
    (((P.isCl_η L hξ).continuous_fv h1).intervalIntegrable 0 1)
  have h3 : I 0 = 0 := intervalIntegral.integral_same
  rw [fP, h2, ← hi, ← hj, P.Φ_marked, P.Φ_marked, h3, map_zero, sub_zero]
  rfl

/-- the relative periods lie in a finitely generated group -/
theorem exists_fg (P : Prs p₀ ξ) (hξ : IsCl ξ) :
    ∃ F : Set ℂ, F.Finite ∧ ∀ δ, Adm p₀ δ → fP ξ δ ∈ AddSubgroup.closure F := by
  classical
  let F : Set ℂ := ⋃ q : P.ι × P.ι, (fun y => P.f q.1 y - P.f q.2 y) '' (P.K q.1 ∩ P.K q.2)
  have hF : F.Finite := by
    refine Set.finite_iUnion fun q => ?_
    -- a locally constant function on a compact set has finitely many values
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
  refine ⟨F, hF, fun δ hδ => ?_⟩
  obtain ⟨h1, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hδ
  set Γ := AddSubgroup.closure F
  let I : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, fv ξ δ s
  let G : Set ℝ := {s | ∀ k, δ s ∈ P.K k → I s - P.f k (δ s) ∈ Γ}
  have hloc : ∀ t, ∃ c : ℂ, ∀ᶠ s in 𝓝 t, ∀ k, δ s ∈ P.K k →
      (I s - P.f k (δ s) ∈ Γ ↔ c ∈ Γ) := fun t => by
    obtain ⟨j, hj⟩ := P.cover (δ t)
    have h2 := run_near hξ h1 (t := t) (g := P.f j) (by
      filter_upwards [(P.isOpen j).mem_nhds (P.sub j (mem_of_mem_nhds hj))] with y hy
        using P.hd j y hy)
    refine ⟨I t - P.f j (δ t), ?_⟩
    filter_upwards [h2, (h1.continuous.tendsto t).eventually hj] with s a b k hk
    have h3 : P.f j (δ s) - P.f k (δ s) ∈ Γ :=
      AddSubgroup.subset_closure (mem_iUnion.2 ⟨(j, k), δ s, ⟨b, hk⟩, rfl⟩)
    have h4 : I s - P.f k (δ s) = (I t - P.f j (δ t)) + (P.f j (δ s) - P.f k (δ s)) := by
      rw [show I s = _ from a]; ring
    rw [h4]
    exact AddSubgroup.add_mem_cancel_right Γ h3
  have hG : IsClopen G := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t ht => ?_),
      isOpen_iff_mem_nhds.2 fun t ht => ?_⟩
    · obtain ⟨c, hc⟩ := hloc t
      obtain ⟨k, hk⟩ := P.cover (δ t)
      have h2 : c ∉ Γ := fun h => ht fun k hk => (hc.self_of_nhds k hk).2 h
      filter_upwards [hc, (h1.continuous.tendsto t).eventually hk] with s a b h
      exact h2 ((a k b).1 (h k b))
    · obtain ⟨c, hc⟩ := hloc t
      obtain ⟨k, hk⟩ := P.cover (δ t)
      have h2 : c ∈ Γ := (hc.self_of_nhds k (mem_of_mem_nhds hk)).1 (ht k (mem_of_mem_nhds hk))
      filter_upwards [hc] with s a k hk using (a k hk).2 h2
  have h0 : (0 : ℝ) ∈ G := fun k hk => by
    have h2 : I 0 = 0 := intervalIntegral.integral_same
    rw [h2, ← hi, P.zero k i (P.sub k (hi ▸ hk)), sub_zero]
    exact Γ.zero_mem
  have h2 := hG.eq_univ ⟨0, h0⟩
  obtain ⟨k, hk⟩ := P.cover (δ 1)
  have h3 : (1 : ℝ) ∈ G := h2 ▸ mem_univ _
  have h4 := h3 k (mem_of_mem_nhds hk)
  rwa [← hj, P.zero k j (P.sub k (hj ▸ mem_of_mem_nhds hk)), sub_zero] at h4

end Prs

/-- **additive maps act on the relative periods** -/
theorem exists_additive {ξ : FF S₀} (hξ : ξ ∈ VF p₀) (L : ℂ →+ ℂ) :
    ∃ η ∈ VF p₀, ∀ δ, Adm p₀ δ → fP η δ = L (fP ξ δ) := by
  obtain ⟨P⟩ := exists_prs (p₀ := p₀) hξ.1
  exact ⟨P.η L hξ.1, ⟨P.isCl_η L hξ.1, P.η_zero L hξ.1 hξ.2⟩, fun δ hδ => P.fP_η L hξ.1 hδ⟩

/-- coordinates of a finitely generated group of complex numbers: additive maps `ℂ → ℂ` with
integral values on the group, from which the elements are recovered -/
theorem exists_coordinates {F : Set ℂ} (hF : F.Finite) : ∃ (r : ℕ) (e : Fin r → ℂ)
    (L : Fin r → ℂ →+ ℂ), ∀ z ∈ AddSubgroup.closure F, (∀ k, ∃ n : ℤ, L k z = n) ∧
      z = ∑ k, e k * L k z := by
  classical
  let E : Submodule ℚ ℂ := Submodule.span ℚ F
  have hfin : Module.Finite ℚ E := Module.Finite.span_of_finite ℚ hF
  let b := Module.finBasis ℚ E
  obtain ⟨P, hP⟩ := E.subtype.exists_leftInverse_of_injective E.ker_subtype
  have hP' : ∀ z : E, P z = z := fun z => congrArg (fun T : E →ₗ[ℚ] E => T z) hP
  -- a common denominator
  have hden : ∃ M : ℕ, 0 < M ∧ ∀ z ∈ F, ∀ k, ∃ n : ℤ, (M : ℚ) * b.repr (P z) k = n := by
    have h1 : ∀ s : Finset ℚ, ∃ M : ℕ, 0 < M ∧ ∀ q ∈ s, ∃ n : ℤ, (M : ℚ) * q = n := fun s => by
      induction s using Finset.induction_on with
      | empty => exact ⟨1, Nat.one_pos, fun q hq => absurd hq (Finset.notMem_empty q)⟩
      | insert q s hq ih =>
        obtain ⟨M, hM, h⟩ := ih
        refine ⟨M * q.den, Nat.mul_pos hM q.den_pos, fun q' hq' => ?_⟩
        rcases Finset.mem_insert.1 hq' with rfl | h'
        · refine ⟨M * q'.num, ?_⟩
          push_cast
          rw [mul_assoc, Rat.den_mul_eq_num]
        · obtain ⟨n, hn⟩ := h q' h'
          refine ⟨q.den * n, ?_⟩
          push_cast
          rw [← hn]; ring
    obtain ⟨M, hM, h⟩ := h1 ((hF.toFinset ×ˢ Finset.univ).image fun q => b.repr (P q.1) q.2)
    exact ⟨M, hM, fun z hz k => h _ (Finset.mem_image.2 ⟨(z, k), by simpa using hz, rfl⟩)⟩
  obtain ⟨M, hM, hMF⟩ := hden
  let L : Fin (Module.finrank ℚ E) → ℂ →+ ℂ := fun k =>
    { toFun := fun z => (((M : ℚ) * b.repr (P z) k : ℚ) : ℂ)
      map_zero' := by simp
      map_add' := fun z w => by
        rw [map_add, map_add, add_apply, mul_add]; push_cast; ring }
  have hL : ∀ k z, L k z = (((M : ℚ) * b.repr (P z) k : ℚ) : ℂ) := fun _ _ => rfl
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨_, fun k => (M : ℂ)⁻¹ * (b k : ℂ), L, fun z hz => ⟨fun k => ?_, ?_⟩⟩
  · induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨n, hn⟩ := hMF z hz k
      exact ⟨n, by rw [hL, hn]; push_cast; rfl⟩
    | zero => exact ⟨0, by rw [map_zero]; simp⟩
    | add z w _ _ h1 h2 =>
      obtain ⟨n, hn⟩ := h1
      obtain ⟨n', hn'⟩ := h2
      exact ⟨n + n', by rw [map_add, hn, hn']; push_cast; rfl⟩
    | neg z _ h1 =>
      obtain ⟨n, hn⟩ := h1
      exact ⟨-n, by rw [map_neg, hn]; push_cast; rfl⟩
  · have hzE : z ∈ E := by
      have : AddSubgroup.closure F ≤ E.toAddSubgroup :=
        (AddSubgroup.closure_le _).2 Submodule.subset_span
      exact this hz
    have h1 := b.sum_repr (P z)
    have h2 : (P z : ℂ) = z := congrArg Subtype.val (hP' ⟨z, hzE⟩)
    have h3 := congrArg (fun w : E => (w : ℂ)) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul, h2] at h3
    conv_lhs => rw [← h3]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hL, Rat.smul_def]
    push_cast
    field_simp

/-- **a closed form has the relative periods of a combination of forms with integral periods** -/
theorem exists_intg_comb {ζ : FF S₀} (hζ : ζ ∈ VF p₀) :
    ∃ (r : ℕ) (e : Fin r → ℂ) (ξ : Fin r → FF S₀), (∀ k, Intg p₀ (ξ k)) ∧
      ∀ δ, Adm p₀ δ → fP ζ δ = ∑ k, e k * fP (ξ k) δ := by
  obtain ⟨P⟩ := exists_prs (p₀ := p₀) hζ.1
  obtain ⟨F, hF, h1⟩ := P.exists_fg hζ.1
  obtain ⟨r, e, L, h2⟩ := exists_coordinates hF
  choose ξ hξ hP using fun k => exists_additive hζ (L k)
  refine ⟨r, e, ξ, fun k => ⟨hξ k, fun δ hδ => ?_⟩, fun δ hδ => ?_⟩
  · obtain ⟨n, hn⟩ := (h2 _ (h1 δ hδ)).1 k
    exact ⟨n, by rw [hP k δ hδ, hn]⟩
  · conv_lhs => rw [(h2 _ (h1 δ hδ)).2]
    exact Finset.sum_congr rfl fun k _ => by rw [hP k δ hδ]

/-- a path of structures stays in a component -/
lemma mkS_path {β : unitInterval → TranslationStructure S₀ p₀ κ}
    (hβ : TranslationStructure.IsContinuousFamily β) :
    mkS (β 1) ∈ connectedComponent (mkS (β 0)) :=
  (isPreconnected_range (continuous_family hβ)).subset_connectedComponent (mem_range_self 0)
    (mem_range_self 1)

/-- multiples of a structure lie in its component -/
lemma scl_mem (hinj : Function.Injective p₀) (b : TranslationStructure S₀ p₀ κ) {M : ℝ}
    (hM : 0 < M) : mkS (scl hinj ⟨M, hM⟩ b) ∈ connectedComponent (mkS b) := by
  have hpos : ∀ s : unitInterval, 0 < 1 + (s : ℝ) * (M - 1) := fun s => by
    have h1 := s.2.1
    have h2 := s.2.2
    rcases h1.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have := mul_pos h hM
      linarith
  let β : unitInterval → TranslationStructure S₀ p₀ κ := fun s =>
    scl hinj ⟨1 + (s : ℝ) * (M - 1), hpos s⟩ b
  have hβ : TranslationStructure.IsContinuousFamily β := family_of_cont fun c hc v => by
    have h1 : ContinuousOn (fun q : unitInterval × ℂ => cvL b c q.2 v) (univ ×ˢ c.target) :=
      (((continuousOn_cvL b hc).clm_apply continuousOn_const).comp continuousOn_snd
        fun q hq => hq.2)
    have h2 : Continuous fun q : unitInterval × ℂ => ((1 + (q.1 : ℝ) * (M - 1) : ℝ) : ℂ) := by
      fun_prop
    refine (h2.continuousOn.mul h1).congr fun q _ => ?_
    exact scl_covector hinj _ b _ _
  have h1 := mkS_path hβ
  have h2 : mkS (β 0) = mkS b := mkS_eq.2 ((Iso₀.of_cv (by
    rw [cv_scl]; simp)).isoL hinj)
  have h3 : mkS (β 1) = mkS (scl hinj ⟨M, hM⟩ b) := mkS_eq.2 ((Iso₀.of_cv (by
    rw [cv_scl, cv_scl]; simp)).isoL hinj)
  rwa [h2, h3] at h1

/-- complex numbers are approximated by Gaussian rationals with a common denominator -/
lemma exists_gauss_near {r : ℕ} (e : Fin r → ℂ) {ε : ℝ} (hε : 0 < ε) : ∃ (M : ℕ) (x y : Fin r → ℤ),
    0 < M ∧ ‖(fun k => ((x k : ℂ) + y k * Complex.I) / M - e k)‖ < ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  have hM0 : (0 : ℝ) < M := (div_pos two_pos hε).trans hM
  refine ⟨M, fun k => ⌊M * (e k).re⌋, fun k => ⌊M * (e k).im⌋, by exact_mod_cast hM0, ?_⟩
  refine (pi_norm_lt_iff hε).2 fun k => ?_
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  have h1 : ∀ t : ℝ, |(⌊(M : ℝ) * t⌋ : ℝ) - M * t| ≤ 1 := fun t => by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le ((M : ℝ) * t), Int.lt_floor_add_one ((M : ℝ) * t)]
  have h2 : ((⌊(M : ℝ) * (e k).re⌋ : ℂ) + (⌊(M : ℝ) * (e k).im⌋ : ℂ) * Complex.I) / M - e k =
      (((⌊(M : ℝ) * (e k).re⌋ - M * (e k).re : ℝ) : ℂ) +
        ((⌊(M : ℝ) * (e k).im⌋ - M * (e k).im : ℝ) : ℂ) * Complex.I) / M := by
    conv_lhs => rw [← Complex.re_add_im (e k)]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    push_cast
    field_simp
    ring
  rw [h2, norm_div, Complex.norm_natCast, div_lt_iff₀ hM0]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have h3 := (div_lt_iff₀ hε).1 hM
  linarith [h1 (e k).re, h1 (e k).im]

/-- **square-tiled structures**: in the component of every structure there is one whose relative
periods are Gaussian integers -/
theorem exists_gauss (hinj : Function.Injective p₀) (a : TranslationStructure S₀ p₀ κ) :
    ∃ b : TranslationStructure S₀ p₀ κ, mkS b ∈ connectedComponent (mkS a) ∧
      ∀ δ, Adm p₀ δ → ∃ x y : ℤ, fP (cv b) δ = x + y * Complex.I := by
  obtain ⟨ζ, hζ, h1⟩ := exists_cut hinj (isCl_cv a)
  obtain ⟨r, e, ξ, hξ, h2⟩ := exists_intg_comb hζ
  obtain ⟨ε, B, hB⟩ := exists_linFam hinj a fun k => (hξ k).1
  obtain ⟨M, x, y, hM, hv⟩ := exists_gauss_near e hB.pos
  set v : Fin r → ℂ := fun k => ((x k : ℂ) + y k * Complex.I) / M - e k with hvd
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨scl hinj ⟨M, hM0⟩ (B v), ?_, fun δ hδ => ?_⟩
  · have hε : ∀ s : unitInterval, ‖((s : ℝ) : ℂ) • v‖ < ε := fun s => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) s.2.2).trans_lt hv
    have h3 := mkS_path (hB.family (T := unitInterval) (g := fun s => ((s : ℝ) : ℂ) • v)
      (by fun_prop) hε)
    have h4 : (mkS (B ((((0 : unitInterval) : ℝ) : ℂ) • v)) : Sp p₀ κ) = mkS a := by
      have : (((0 : unitInterval) : ℝ) : ℂ) • v = 0 := by simp
      rw [this]
      exact mkS_eq.2 ((Iso₀.of_cv hB.cv_zero).isoL hinj)
    have h5 : (((1 : unitInterval) : ℝ) : ℂ) • v = v := by simp
    rw [h4, h5] at h3
    rw [connectedComponent_eq h3]
    exact scl_mem hinj _ hM0
  · choose n hn using fun k => (hξ k).2 δ hδ
    refine ⟨∑ k, x k * n k, ∑ k, y k * n k, ?_⟩
    have hl : ∀ k, IsCl (ξ k) := fun k => (hξ k).1.1
    rw [cv_scl, fP_smul, hB.cv_eq v hv, fP_add (isCl_cv a) (lin_mem (fun k => (hξ k).1) v).1 hδ.1,
      fP_lin hl v hδ.1, ← h1 δ hδ, h2 δ hδ, ← Finset.sum_add_distrib, Finset.mul_sum]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hn, hvd]
    field_simp
    ring

end Sat19
end RationalBilliards
