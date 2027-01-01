/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.MarkedPoints

/-!
# The sheets of an affine invariant submanifold over the marked points

Paper, tex 747–769, 985–990, 1004–1012, 2184–2187; [EMM15, Definitions 1.1–1.2]. A *type* is
`(W, Ω, k₀)`: the row tangent space, the area form, and the value of a flat datum `k` of the marked
points (the classes of the relative kernel, in the labelled frames; it may be trivial).

* `exists_le_of_near`: a subspace covered by finitely many subspaces near one point of the area-one
  locus lies in one of them;
* `branches`: the finitely many branches of `M` at a point, read in any integral period map;
* `IsSh`: near `x` the points with rows in `W` lie in `M`; `IsSh.eq_branch`;
* `MtSet`: **the marked cover of one type**, a subset of the marked points; `isClosed_proj`: its
  image in `X` is closed; `exists_type`: every point of `M` lies in the image for some type;
* **`proper`**: the marked cover is proper over `M` modulo the stabilizer of the type in `GL_d(ℤ)`.
-/

open Set Filter Topology Matrix
open scoped MatrixGroups

namespace RationalBilliards
namespace Sat19Com

open Dynamics

section Cover

variable {d : ℕ}

/-- a subspace that lies in none of finitely many subspaces has a vector in none of them -/
theorem exists_notMem {ι : Type*} [Finite ι] {W : Submodule ℝ (Fin d → ℝ)}
    {V : ι → Submodule ℝ (Fin d → ℝ)} (h : ∀ j, ¬ W ≤ V j) : ∃ w ∈ W, ∀ j, w ∉ V j := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ s : Finset ι, ∃ w ∈ W, ∀ j ∈ s, w ∉ V j by
    obtain ⟨w, h1, h2⟩ := H Finset.univ
    exact ⟨w, h1, fun j => h2 j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, W.zero_mem, fun j hj => absurd hj (Finset.notMem_empty j)⟩
  | insert i s _ ih =>
    obtain ⟨w, hw, hws⟩ := ih
    obtain ⟨u, hu, hui⟩ := not_le_iff_exists_mem_notMem.1 (h i)
    have hone : ∀ j, (u ∈ V j → w ∉ V j) → {t : ℝ | w + t • u ∈ V j}.Subsingleton := by
      intro j hj t ht t' ht'
      by_contra hne
      have h1 := (V j).sub_mem ht ht'
      rw [add_sub_add_left_eq_sub, ← sub_smul] at h1
      have h2 := ((V j).smul_mem_iff (sub_ne_zero.2 hne)).1 h1
      have h3 : w + t • u ∈ V j := ht
      exact hj h2 ((Submodule.add_mem_iff_left _ ((V j).smul_mem t h2)).1 h3)
    have hfin : (⋃ j ∈ insert i s, {t : ℝ | w + t • u ∈ V j}).Finite := by
      refine Set.Finite.biUnion (Finset.finite_toSet _) fun j hj => (hone j ?_).finite
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact fun h1 => absurd h1 hui
      · exact fun _ => hws j hj
    obtain ⟨t, ht⟩ := hfin.exists_notMem
    refine ⟨w + t • u, W.add_mem hw (W.smul_mem t hu), fun j hj h1 => ht ?_⟩
    exact mem_iUnion₂.2 ⟨j, hj, h1⟩

/-- a finite cover of the area-one part of `W ⊗ ℝ²` near one point has a member that contains `W` -/
theorem exists_le_of_near {ι : Type*} [Finite ι] (Om : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ)
    {W : Submodule ℝ (Fin d → ℝ)} {V : ι → Submodule ℝ (Fin d → ℝ)} {z₀ : PeriodSpace d}
    (h0 : z₀ ∈ complexifiedSubspace W) (hOm : Om z₀.1 z₀.2 = 1)
    (h : ∀ᶠ z in 𝓝 z₀, z ∈ complexifiedSubspace W → Om z.1 z.2 = 1 →
      ∃ j, z ∈ complexifiedSubspace (V j)) : ∃ j, W ≤ V j := by
  by_contra hcon
  push Not at hcon
  -- a vector of `W` in none of the `V j`
  obtain ⟨w, hwW, hw⟩ := exists_notMem hcon
  let c : ℝ → ℝ := fun t => 1 + t * Om w z₀.2
  have hc : Continuous c := by fun_prop
  have hc0 : c 0 = 1 := by simp [c]
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), c t ≠ 0 :=
    hc.continuousAt.eventually_ne (by rw [hc0]; exact one_ne_zero)
  have ht : Tendsto (fun t : ℝ => ((c t)⁻¹ • (z₀.1 + t • w), z₀.2)) (𝓝 0)
      (𝓝 z₀) := by
    have h1 : ContinuousAt (fun t : ℝ => ((c t)⁻¹ • (z₀.1 + t • w), z₀.2)) 0 :=
      ((hc.continuousAt.inv₀ (by rw [hc0]; exact one_ne_zero)).smul
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt).prodMk
          continuousAt_const
    have h2 := h1.tendsto
    simp only [hc0, inv_one, one_smul, zero_smul, add_zero] at h2
    exact h2
  have key : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ j, z₀.1 + t • w ∈ V j := by
    filter_upwards [ht.eventually h, hne] with t h1 h2
    have h3 : z₀.1 + t • w ∈ W := W.add_mem h0.1 (W.smul_mem t hwW)
    obtain ⟨j, hj⟩ := h1 ⟨W.smul_mem _ h3, h0.2⟩ (by
      show Om ((c t)⁻¹ • (z₀.1 + t • w)) z₀.2 = 1
      rw [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply, hOm, smul_eq_mul, smul_eq_mul]
      exact inv_mul_cancel₀ h2)
    exact ⟨j, ((V j).smul_mem_iff (inv_ne_zero h2)).1 hj.1⟩
  -- two different parameters with one index
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 key
  have hT : ∀ n : ℕ, ∃ j, z₀.1 + (ε / (n + 2)) • w ∈ V j := fun n => by
    apply hball
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hε hn), div_lt_iff₀ hn]
    nlinarith
  choose j hj using hT
  obtain ⟨a, b, hab, hjab⟩ := Finite.exists_ne_map_eq_of_infinite j
  have h4 := (V (j a)).sub_mem (hj a) (hjab ▸ hj b)
  rw [add_sub_add_left_eq_sub, ← sub_smul] at h4
  refine hw (j a) (((V (j a)).smul_mem_iff ?_).1 h4)
  intro h5
  apply hab
  have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
  have hb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
  rw [sub_eq_zero, div_eq_div_iff ha.ne' hb.ne'] at h5
  have h6 := mul_left_cancel₀ hε.ne' h5
  exact_mod_cast (by linarith : (a : ℝ) = b)

end Cover

section Sheets

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (PeriodSpace d) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

/-- **the branches of `M` at a point in an integral period map** ([EMM15, Definition 1.1]) -/
theorem branches (hP : IsIntegralPeriodManifold d X A) {M : Set (unitAreaLocus A)} {n : ℕ}
    (hM : ∀ x ∈ radialConeMap A '' (Set.univ ×ˢ M),
      ∃ e ∈ atlas (PeriodSpace d) X, x ∈ e.source ∧
        ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X),
          0 < k ∧ (∀ j, Module.finrank ℝ (V j) = n) ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
          e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ M)) =
            e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)))
    {x : unitAreaLocus A} (hx : x ∈ M) {f : X → PeriodSpace d} (hf : IsPer f (x : X)) :
    ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin d → ℝ)), (∀ j, Module.finrank ℝ (V j) = n) ∧
      ∀ᶠ y in 𝓝 (x : X), ∀ hy : A y = 1,
        ((⟨y, hy⟩ : unitAreaLocus A) ∈ M ↔ ∃ j, f y ∈ complexifiedSubspace (V j)) := by
  have hQ : IsQuadraticConeScaling A := hP.isQuadraticConeScaling
  obtain ⟨e, he, hxe, k, V, U, -, hV, hU, hxU, hUe, hcone⟩ :=
    hM (x : X) ⟨(1, x), ⟨trivial, hx⟩, one_smul _ _⟩
  obtain ⟨T, hT⟩ := hf.chart hP he hxe
  have hc : ∀ y, ∀ hy : A y = 1, (y ∈ radialConeMap A '' (Set.univ ×ˢ M) ↔
      (⟨y, hy⟩ : unitAreaLocus A) ∈ M) := by
    intro y hy
    constructor
    · rintro ⟨⟨r, z⟩, ⟨-, hz⟩, e1⟩
      have e1' : r • (z : X) = y := e1
      have h1 : A (r • (z : X)) = (r : ℝ) ^ 2 * A z := hQ.area_smul r z
      have hz1 : A (z : X) = 1 := z.2
      rw [e1', hy, hz1, mul_one] at h1
      have h2 : (r : ℝ) = 1 := by
        have h3 := r.2
        nlinarith
      have h4 : r = 1 := Subtype.ext h2
      rw [h4, one_smul] at e1'
      have h5 : z = ⟨y, hy⟩ := Subtype.ext e1'
      rw [← h5]; exact hz
    · intro h; exact ⟨(1, ⟨y, hy⟩), ⟨trivial, h⟩, one_smul _ _⟩
  refine ⟨k, fun j => (V j).map (gl d T).toLinearMap, fun j => ?_, ?_⟩
  · rw [← hV j]; exact LinearEquiv.finrank_map_eq (gl d T) (V j)
  · filter_upwards [hU.mem_nhds hxU, hT] with y h1 h2 hy
    have h3 : y ∈ radialConeMap A '' (Set.univ ×ˢ M) ↔ ∃ j, e y ∈ complexifiedSubspace (V j) := by
      constructor
      · intro h
        have : e y ∈ e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d)) := by
          rw [← hcone]; exact ⟨y, ⟨h1, h⟩, rfl⟩
        exact mem_iUnion.1 this.2
      · intro h
        have : e y ∈ e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ M)) := by
          rw [hcone]; exact ⟨⟨y, h1, rfl⟩, mem_iUnion.2 h⟩
        obtain ⟨z, ⟨hzU, hz⟩, hzy⟩ := this
        rwa [← e.injOn (hUe hzU) (hUe h1) hzy]
    rw [← hc y hy, h3, h2]
    refine exists_congr fun j => ?_
    have hm : ∀ v, v ∈ V j ↔ gl d T v ∈ (V j).map (gl d T).toLinearMap := fun v =>
      ⟨fun h => ⟨v, h, rfl⟩, by rintro ⟨w, hw, hwv⟩; rwa [← (gl d T).injective hwv]⟩
    exact and_congr (hm _) (hm _)

/-- **a sheet of type `(W, Ω)` at `x`** (tex 757–777): `x` has area one, the rows of `x` lie in `W`,
the area is `Ω` of the rows near `x`, and near `x` the surfaces of area one with rows in `W` lie in
`M` -/
def IsSh (M : Set (unitAreaLocus A)) (W : Submodule ℝ (Fin d → ℝ))
    (Om : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ) (f : X → PeriodSpace d) (x : X) : Prop :=
  A x = 1 ∧ f x ∈ complexifiedSubspace W ∧ (∀ᶠ y in 𝓝 x, A y = Om (f y).1 (f y).2) ∧
    ∀ᶠ y in 𝓝 x, ∀ hy : A y = 1, f y ∈ complexifiedSubspace W → (⟨y, hy⟩ : unitAreaLocus A) ∈ M

variable {M : Set (unitAreaLocus A)} {W : Submodule ℝ (Fin d → ℝ)}
  {Om : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ} {f f' : X → PeriodSpace d} {x : X}

omit [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] in
lemma IsSh.congr (h : IsSh M W Om f x) (hf : f' =ᶠ[𝓝 x] f) : IsSh M W Om f' x := by
  refine ⟨h.1, by rw [hf.self_of_nhds]; exact h.2.1, ?_, ?_⟩
  · filter_upwards [hf, h.2.2.1] with y h1 h2; rw [h1]; exact h2
  · filter_upwards [hf, h.2.2.2] with y h1 h2 hy h3; rw [h1] at h3; exact h2 hy h3

omit [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] in
lemma IsSh.mem (h : IsSh M W Om f x) : (⟨x, h.1⟩ : unitAreaLocus A) ∈ M :=
  h.2.2.2.self_of_nhds h.1 h.2.1

omit [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] in
lemma IsSh.eventually (h : IsSh M W Om f x) :
    ∀ᶠ y in 𝓝 x, A y = 1 → f y ∈ complexifiedSubspace W → IsSh M W Om f y := by
  filter_upwards [h.2.2.1.eventually_nhds, h.2.2.2.eventually_nhds] with y h1 h2 h3 h4
    using ⟨h3, h4, h1, h2⟩

omit [ChartedSpace (PeriodSpace d) X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] in
/-- a change of the marking that preserves `Ω` moves the type -/
lemma isSh_smulZ {S : GZ d} (hS : ∀ u v, Om (gl d S u) (gl d S v) = Om u v) :
    IsSh M W Om (fun y => pm (gl d S) (f y)) x ↔
      IsSh M (W.comap (gl d S).toLinearMap) Om f x := by
  have h1 : ∀ y, Om (pm (gl d S) (f y)).1 (pm (gl d S) (f y)).2 = Om (f y).1 (f y).2 := fun y =>
    hS _ _
  unfold IsSh
  simp only [h1]
  exact Iff.rfl

omit [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] in
/-- **the row space of a sheet of `M` is one of the branches** -/
lemma IsSh.eq_branch (h : IsSh M W Om f x) (hf : IsPer f x) {k : ℕ}
    {V : Fin k → Submodule ℝ (Fin d → ℝ)}
    (hV : ∀ j, Module.finrank ℝ (V j) = Module.finrank ℝ W)
    (hB : ∀ᶠ y in 𝓝 x, ∀ hy : A y = 1, (⟨y, hy⟩ : unitAreaLocus A) ∈ M →
      ∃ j, f y ∈ complexifiedSubspace (V j)) : ∃ j, W = V j := by
  have h1 : Om (f x).1 (f x).2 = 1 := by rw [← h.2.2.1.self_of_nhds]; exact h.1
  obtain ⟨j, hj⟩ := exists_le_of_near Om (V := V) h.2.1 h1 (by
    rw [← hf.map_nhds, eventually_map]
    filter_upwards [h.2.2.1, h.2.2.2, hB] with y h2 h3 h4 h5 h6
    have h7 : A y = 1 := h2.trans h6
    exact h4 h7 (h3 h7 h5))
  exact ⟨j, Submodule.eq_of_le_of_finrank_eq hj (hV j).symm⟩

/-- the area form is a determinant in the two rows, hence invariant under `SL(2, ℝ)` -/
lemma om_sl (hOm : ∀ v, Om v v = 0) (h : SL(2, ℝ)) (z : PeriodSpace d) :
    Om (sl h z).1 (sl h z).2 = Om z.1 z.2 := by
  have h1 : Om z.2 z.1 = -Om z.1 z.2 := by
    have h2 := hOm (z.1 + z.2)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hOm, hOm] at h2
    linarith
  have h3 := h.2
  rw [Matrix.det_fin_two] at h3
  have h4 : h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0 = 1 := h3
  simp only [sl, prodMatTwoRealAct_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hOm, h1]
  linear_combination (Om z.1 z.2) * h4

lemma sl_mem (h : SL(2, ℝ)) {z : PeriodSpace d} (hz : z ∈ complexifiedSubspace W) :
    sl h z ∈ complexifiedSubspace W :=
  mem_complexifiedSubspace_prodMatTwoRealAct W h.val hz

lemma sl_mem_iff (h : SL(2, ℝ)) {z : PeriodSpace d} :
    sl h z ∈ complexifiedSubspace W ↔ z ∈ complexifiedSubspace W :=
  ⟨fun hz => by have := sl_mem h⁻¹ hz; rwa [sl_inv_smul] at this, sl_mem h⟩

/-- **the lifted action preserves the sheets** (tex 757–764) -/
lemma IsSh.act (hP : IsIntegralPeriodManifold d X A) (hOm : ∀ v, Om v v = 0)
    (hMi : ∀ (h : SL(2, ℝ)) (x : unitAreaLocus A), x ∈ M → ∀ hx : h • (x : X) ∈ unitAreaLocus A,
      (⟨h • (x : X), hx⟩ : unitAreaLocus A) ∈ M)
    (h : IsSh M W Om f x) (k : SL(2, ℝ)) : IsSh M W Om (ac k f) (k • x) := by
  have hc : ContinuousSMul SL(2, ℝ) X := hP.continuousSMul_sl2
  have h1 : Tendsto (fun z : X => k⁻¹ • z) (𝓝 (k • x)) (𝓝 x) := by
    have := (continuous_const_smul k⁻¹).tendsto (k • x)
    rwa [inv_smul_smul] at this
  refine ⟨by rw [hP.area_sl2_invariant]; exact h.1, by rw [ac_smul]; exact sl_mem k h.2.1, ?_, ?_⟩
  · filter_upwards [h1.eventually h.2.2.1] with y hy
    rw [hP.area_sl2_invariant] at hy
    rw [ac, om_sl hOm, ← hy]
  · filter_upwards [h1.eventually h.2.2.2] with y hy hy1 hy2
    have h2 : A (k⁻¹ • y) = 1 := by rw [hP.area_sl2_invariant]; exact hy1
    have h3 := hMi k _ (hy h2 ((sl_mem_iff k).1 hy2)) (by
      show A (k • k⁻¹ • y) = 1
      rw [smul_inv_smul]; exact hy1)
    have h4 : (⟨k • k⁻¹ • y, by show A (k • k⁻¹ • y) = 1; rw [smul_inv_smul]; exact hy1⟩ :
        unitAreaLocus A) = ⟨y, hy1⟩ := Subtype.ext (smul_inv_smul k y)
    rw [← h4]; exact h3

/-! ### The marked cover of one type -/

variable {E : Type} [MulAction (GZ d) E]

/-- **the marked points of `M` of type `(W, Ω, k₀)`** -/
def MtSet (M : Set (unitAreaLocus A)) (W : Submodule ℝ (Fin d → ℝ))
    (Om : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ) (k : Fr d X → E) (k₀ : E) : Set (Fr d X) :=
  {p | (∃ f x h, p = Fr.mk f x h ∧ IsSh M W Om f x) ∧ k p = k₀}

variable {k : Fr d X → E} {k₀ : E}

omit [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] [MulAction (GZ d) E] in
lemma mem_MtSet {h : IsPer f x} :
    Fr.mk f x h ∈ MtSet M W Om k k₀ ↔ IsSh M W Om f x ∧ k (Fr.mk f x h) = k₀ := by
  refine and_congr_left fun _ => ⟨?_, fun h' => ⟨f, x, h, rfl, h'⟩⟩
  rintro ⟨f', x', h', e, hs⟩
  obtain ⟨rfl, e'⟩ := Fr.mk_eq.1 e
  exact hs.congr e'

omit [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] [MulAction (GZ d) E] in
/-- near a point of the cover, the points of its sheet with area one and rows in `W` belong to the
cover -/
lemma eventually_mem (hk : IsLocallyConstant k) {h : IsPer f x}
    (hp : Fr.mk f x h ∈ MtSet M W Om k k₀) :
    ∀ᶠ y in 𝓝 x, ∀ h', (Fr.mk f y h' ∈ MtSet M W Om k k₀ ↔
      A y = 1 ∧ f y ∈ complexifiedSubspace W) := by
  obtain ⟨h1, h2⟩ := mem_MtSet.1 hp
  filter_upwards [h1.eventually, Fr.eventually_mk.1 (hk.eventually_eq (Fr.mk f x h))]
    with y h3 h4 h'
  refine mem_MtSet.trans ⟨fun h5 => ⟨h5.1.1, h5.1.2.1⟩, fun h5 => ⟨h3 h5.1 h5.2, ?_⟩⟩
  exact h4.choose_spec.trans h2

/-- **the stabilizer of the type** (the deck group; "Deck matrices form a countable system", tex
2187) -/
def Stab (W : Submodule ℝ (Fin d → ℝ)) (Om : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ) (k₀ : E) :
    Subgroup (GZ d) where
  carrier := {S | (∀ v, gl d S v ∈ W ↔ v ∈ W) ∧ (∀ u v, Om (gl d S u) (gl d S v) = Om u v) ∧
    S • k₀ = k₀}
  one_mem' := ⟨fun v => by rw [gl_one_apply], fun u v => by rw [gl_one_apply, gl_one_apply],
    one_smul _ _⟩
  mul_mem' := fun {S T} hS hT => ⟨fun v => by rw [gl_mul_apply, hS.1, hT.1],
    fun u v => by rw [gl_mul_apply, gl_mul_apply, hS.2.1, hT.2.1],
    by rw [mul_smul, hT.2.2, hS.2.2]⟩
  inv_mem' := fun {S} hS => by
    have h1 : ∀ v, gl d S (gl d S⁻¹ v) = v := fun v => by
      rw [← gl_mul_apply, mul_inv_cancel, gl_one_apply]
    refine ⟨fun v => by rw [← hS.1, h1], fun u v => by rw [← hS.2.1, h1, h1], ?_⟩
    exact inv_smul_eq_iff.2 hS.2.2.symm

omit [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] in
/-- the deck group preserves the cover -/
lemma smul_mem_MtSet (hks : ∀ (S : GZ d) p, k (S • p) = S • k p) {S : GZ d}
    (hS : S ∈ Stab W Om k₀) {p : Fr d X} (hp : p ∈ MtSet M W Om k k₀) :
    S • p ∈ MtSet M W Om k k₀ := by
  induction p using Fr.ind with
  | h f x h =>
  obtain ⟨h1, h2⟩ := mem_MtSet.1 hp
  rw [Fr.smul_mk]
  refine mem_MtSet.2 ⟨(isSh_smulZ hS.2.1).2 ?_, ?_⟩
  · have : W.comap (gl d S).toLinearMap = W := Submodule.ext hS.1
    rw [this]; exact h1
  · rw [← Fr.smul_mk S f x h, hks, h2]; exact hS.2.2

omit [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] in
/-- two markings with the area form `Ω` differ by a matrix that preserves `Ω` -/
lemma om_of_area {S : GZ d} (hf : IsPer f x) (h1 : ∀ᶠ y in 𝓝 x, A y = Om (f y).1 (f y).2)
    (h2 : ∀ᶠ y in 𝓝 x, A y = Om (pm (gl d S) (f y)).1 (pm (gl d S) (f y)).2) (u v : Fin d → ℝ) :
    Om (gl d S u) (gl d S v) = Om u v := by
  have h3 : ∀ᶠ z in 𝓝 (f x), Om (gl d S z.1) (gl d S z.2) = Om z.1 z.2 := by
    rw [← hf.map_nhds, eventually_map]
    filter_upwards [h1, h2] with y h4 h5
    exact h5.symm.trans h4
  -- a bilinear form that vanishes near a pair is zero
  let D : ℝ → ℝ → ℝ := fun s t => Om (gl d S ((f x).1 + s • u)) (gl d S ((f x).2 + t • v)) -
    Om ((f x).1 + s • u) ((f x).2 + t • v)
  have hc : Tendsto (fun q : ℝ × ℝ => ((f x).1 + q.1 • u, (f x).2 + q.2 • v)) (𝓝 (0, 0))
      (𝓝 (f x)) := by
    have : Continuous fun q : ℝ × ℝ => ((f x).1 + q.1 • u, (f x).2 + q.2 • v) := by fun_prop
    simpa using this.tendsto (0, 0)
  have h4 := hc.eventually h3
  rw [nhds_prod_eq] at h4
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 h4
  obtain ⟨s, hs, hs0⟩ := ((hP.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  obtain ⟨t, ht, ht0⟩ := ((hQ.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have e1 := hPQ hs ht
  have e2 := hPQ hs hQ.self_of_nhds
  have e3 := hPQ hP.self_of_nhds ht
  have e4 := hPQ hP.self_of_nhds hQ.self_of_nhds
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, zero_mul,
    add_zero] at e1 e2 e3 e4
  have h5 : s * t * (Om (gl d S u) (gl d S v) - Om u v) = 0 := by
    linear_combination e1 - e2 - e3 + e4
  have h6 := (mul_eq_zero.1 h5).resolve_left (mul_ne_zero hs0 ht0)
  linarith

/-- **the hypotheses on `M`** (`Dynamics.IsAffineInvariantSubmanifold` with its dimension `n`) and
on
the area form: every point has an integral marking in which the area is `Ω` of the rows -/
structure Setting (d : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (PeriodSpace d) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} (M : Set (unitAreaLocus A))
    (n : ℕ) (Om : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ) : Prop where
  period : IsIntegralPeriodManifold d X A
  closed : IsClosed M
  inv : ∀ (h : SL(2, ℝ)) (x : unitAreaLocus A), x ∈ M → ∀ hx : h • (x : X) ∈ unitAreaLocus A,
    (⟨h • (x : X), hx⟩ : unitAreaLocus A) ∈ M
  loc : ∀ x ∈ radialConeMap A '' (Set.univ ×ˢ M),
      ∃ e ∈ atlas (PeriodSpace d) X, x ∈ e.source ∧
        ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin d → ℝ)) (U : Set X),
          0 < k ∧ (∀ j, Module.finrank ℝ (V j) = n) ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
          e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ M)) =
            e '' U ∩ ⋃ j : Fin k, (complexifiedSubspace (V j) : Set (PeriodSpace d))
  alt : ∀ v, Om v v = 0
  area : ∀ x : X, ∃ f, IsPer f x ∧ ∀ᶠ y in 𝓝 x, A y = Om (f y).1 (f y).2

variable {n : ℕ}

omit [MulAction (GZ d) E] in
/-- **every point of `M` lies under a marked point of some type** -/
theorem exists_type (H : Setting d M n Om) (k : Fr d X → E) {x : unitAreaLocus A} (hx : x ∈ M) :
    ∃ (W : Submodule ℝ (Fin d → ℝ)) (k₀ : E), Module.finrank ℝ W = n ∧
      ∃ p ∈ MtSet M W Om k k₀, p.base = (x : X) := by
  obtain ⟨f, hf, ha⟩ := H.area (x : X)
  obtain ⟨N, V, hV, hB⟩ := branches H.period H.loc hx hf
  obtain ⟨j, hj⟩ := (hB.self_of_nhds x.2).1 hx
  refine ⟨V j, k (Fr.mk f x hf), hV j, Fr.mk f x hf, mem_MtSet.2 ⟨⟨x.2, hj, ha, ?_⟩, rfl⟩, rfl⟩
  filter_upwards [hB] with y h1 hy h2 using (h1 hy).2 ⟨j, h2⟩

/-- **the local list of types**: near a point `x` of `M`, in one integral marking `f` of area form
`Ω`, a marked point of type `(W, Ω, k₀)` over a point `y` differs from `(y, [f])` by a matrix `S`
that carries one of the finitely many branches of `M` at `x` to `W` -/
theorem local_types (H : Setting d M n Om) (hW : Module.finrank ℝ W = n)
    (hk : IsLocallyConstant k) (hks : ∀ (S : GZ d) p, k (S • p) = S • k p)
    {x : unitAreaLocus A} (hx : x ∈ M) :
    ∃ (f : X → PeriodSpace d) (hf : IsPer f (x : X)) (N : ℕ)
      (V : Fin N → Submodule ℝ (Fin d → ℝ)),
      (∀ᶠ y in 𝓝 (x : X), A y = Om (f y).1 (f y).2) ∧
      (∀ᶠ y in 𝓝 (x : X), ∀ hy : A y = 1,
        ((⟨y, hy⟩ : unitAreaLocus A) ∈ M ↔ ∃ j, f y ∈ complexifiedSubspace (V j))) ∧
      ∀ᶠ y in 𝓝 (x : X), ∀ h' : IsPer f y, ∀ p ∈ MtSet M W Om k k₀, p.base = y →
        ∃ (j : Fin N) (S : GZ d), S • Fr.mk f y h' = p ∧
          (∀ u v, Om (gl d S u) (gl d S v) = Om u v) ∧ W.comap (gl d S).toLinearMap = V j ∧
          S • k (Fr.mk f x hf) = k₀ ∧ f y ∈ complexifiedSubspace (V j) := by
  obtain ⟨f, hf, ha⟩ := H.area (x : X)
  obtain ⟨N, V, hV, hB⟩ := branches H.period H.loc hx hf
  refine ⟨f, hf, N, V, ha, hB, ?_⟩
  filter_upwards [ha.eventually_nhds, hB.eventually_nhds,
    Fr.eventually_mk.1 (hk.eventually_eq (Fr.mk f x hf))] with y h1 h2 h3 h' p hp hpy
  obtain ⟨S, rfl⟩ := Fr.exists_smul H.period (p := Fr.mk f y h') (p' := p) hpy.symm
  rw [Fr.smul_mk] at hp
  obtain ⟨h4, h5⟩ := mem_MtSet.1 hp
  have h6 := om_of_area h' h1 h4.2.2.1
  have h7 := (isSh_smulZ h6).1 h4
  have h8 : Module.finrank ℝ (W.comap (gl d S).toLinearMap) = n := by
    rw [← hW]
    exact LinearEquiv.finrank_eq ((gl d S).ofSubmodule' W)
  obtain ⟨j, hj⟩ := h7.eq_branch h' (V := V) (fun j => by rw [hV, h8]) (by
    filter_upwards [h2] with z hz hz1 hz2 using (hz hz1).1 hz2)
  refine ⟨j, S, rfl, h6, hj, ?_, hj ▸ h7.2.1⟩
  rw [← Fr.smul_mk S f y h', hks] at h5
  rw [← h5]
  exact congrArg (S • ·) h3.choose_spec.symm

omit [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] in
/-- a matrix of the local list carries the sheet `(y, [f])` of its branch into the cover -/
lemma mem_of_type (hk : IsLocallyConstant k)
    (hks : ∀ (S : GZ d) p, k (S • p) = S • k p) {x : X} {hf : IsPer f x} {N : ℕ}
    {V : Fin N → Submodule ℝ (Fin d → ℝ)} (ha : ∀ᶠ y in 𝓝 x, A y = Om (f y).1 (f y).2)
    (hB : ∀ᶠ y in 𝓝 x, ∀ hy : A y = 1,
        ((⟨y, hy⟩ : unitAreaLocus A) ∈ M ↔ ∃ j, f y ∈ complexifiedSubspace (V j))) :
    ∀ᶠ y in 𝓝 x, ∀ h' : IsPer f y, ∀ (j : Fin N) (S : GZ d),
      (∀ u v, Om (gl d S u) (gl d S v) = Om u v) → W.comap (gl d S).toLinearMap = V j →
      S • k (Fr.mk f x hf) = k₀ → A y = 1 → f y ∈ complexifiedSubspace (V j) →
      S • Fr.mk f y h' ∈ MtSet M W Om k k₀ := by
  filter_upwards [ha.eventually_nhds, hB.eventually_nhds,
    Fr.eventually_mk.1 (hk.eventually_eq (Fr.mk f x hf))] with y h1 h2 h3 h' j S hS hj hSk hy hfy
  have h4 : k (Fr.mk f y h') = k (Fr.mk f x hf) := h3.choose_spec
  rw [Fr.smul_mk]
  refine mem_MtSet.2 ⟨(isSh_smulZ hS).2 ⟨hy, by rw [hj]; exact hfy, h1, ?_⟩, ?_⟩
  · filter_upwards [h2] with z hz hz1 hz2
    rw [hj] at hz2
    exact (hz hz1).2 ⟨j, hz2⟩
  · rw [← Fr.smul_mk S f y h', hks, h4, hSk]

/-- **the image of the marked cover of one type is closed** (tex 1004–1011) -/
theorem isClosed_proj (H : Setting d M n Om) (hW : Module.finrank ℝ W = n)
    (hk : IsLocallyConstant k) (hks : ∀ (S : GZ d) p, k (S • p) = S • k p) :
    IsClosed {x : unitAreaLocus A | ∃ p ∈ MtSet M W Om k k₀, p.base = (x : X)} := by
  refine isClosed_iff_frequently.2 fun x hx => ?_
  have hMc : x ∈ M := by
    refine H.closed.mem_of_frequently_of_tendsto (hx.mono ?_) tendsto_id
    rintro y ⟨p, hp, hpy⟩
    induction p using Fr.ind with
    | h f z h =>
    obtain rfl : z = (y : X) := hpy
    exact (mem_MtSet.1 hp).1.mem
  obtain ⟨f, hf, N, V, ha, hB, hT⟩ := local_types (k₀ := k₀) H hW hk hks hMc
  have hc : Tendsto (Subtype.val : unitAreaLocus A → X) (𝓝 x) (𝓝 (x : X)) :=
    continuous_subtypeVal.tendsto x
  have h1 : ∃ᶠ y : unitAreaLocus A in 𝓝 x, ∃ j : Fin N, (f y ∈ complexifiedSubspace (V j)) ∧
      ∃ S : GZ d, (∀ u v, Om (gl d S u) (gl d S v) = Om u v) ∧
        W.comap (gl d S).toLinearMap = V j ∧ S • k (Fr.mk f x hf) = k₀ := by
    refine (hx.and_eventually (hc.eventually (hT.and hf.eventually))).mono ?_
    rintro y ⟨⟨p, hp, hpy⟩, h2, h3⟩
    obtain ⟨j, S, -, h4, h5, h6, h7⟩ := h2 h3 p hp hpy
    exact ⟨j, h7, S, h4, h5, h6⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin N, ∃ᶠ y : unitAreaLocus A in 𝓝 x,
      (f y ∈ complexifiedSubspace (V j)) ∧
      ∃ S : GZ d, (∀ u v, Om (gl d S u) (gl d S v) = Om u v) ∧
        W.comap (gl d S).toLinearMap = V j ∧ S • k (Fr.mk f x hf) = k₀ := by
    by_contra hcon
    refine h1 ?_
    have := Filter.eventually_all.2 fun j => not_frequently.1 (not_exists.1 hcon j)
    filter_upwards [this] with y hy
    rintro ⟨j, h2⟩
    exact hy j h2
  obtain ⟨y, -, S, h2, h3, h4⟩ := hj.exists
  have h5 : f x ∈ complexifiedSubspace (V j) :=
    (Submodule.isClosed_of_finiteDimensional (complexifiedSubspace
        (V j))).mem_of_frequently_of_tendsto
      (hj.mono fun y hy => hy.1) (hf.continuousAt.tendsto.comp hc)
  exact ⟨S • Fr.mk f x hf, (mem_of_type hk hks (W := W) (k₀ := k₀) ha hB).self_of_nhds hf j S h2 h3
    h4 x.2 h5, Fr.base_smul _ _⟩

/-- **The marked cover is proper over `M` modulo its deck group** ("The intrinsic immersion is
proper", tex 1006–1007): over a compact set, one compact set of the cover meets every deck orbit -/
theorem proper [T2Space X] [LocallyCompactSpace (unitAreaLocus A)] (H : Setting d M n Om)
    (hW : Module.finrank ℝ W = n) (hk : IsLocallyConstant k)
    (hks : ∀ (S : GZ d) p, k (S • p) = S • k p) {K : Set (unitAreaLocus A)} (hK : IsCompact K) :
    ∃ L : Set (Fr d X), IsCompact L ∧ L ⊆ MtSet M W Om k k₀ ∧
      ∀ p ∈ MtSet M W Om k k₀, ∀ x ∈ K, p.base = (x : X) →
        ∃ S ∈ Stab W Om k₀, S • p ∈ L := by
  classical
  -- the statement for a set of points of `M`
  let Q : Set (unitAreaLocus A) → Prop := fun s =>
    ∃ L : Set (Fr d X), IsCompact L ∧ L ⊆ MtSet M W Om k k₀ ∧
      ∀ p ∈ MtSet M W Om k k₀, ∀ x ∈ s, p.base = (x : X) → ∃ S ∈ Stab W Om k₀, S • p ∈ L
  suffices h : Q (K ∩ M) by
    obtain ⟨L, h1, h2, h3⟩ := h
    refine ⟨L, h1, h2, fun p hp x hx hpx => h3 p hp x ⟨hx, ?_⟩ hpx⟩
    induction p using Fr.ind with
    | h f z h =>
    obtain rfl : z = (x : X) := hpx
    exact (mem_MtSet.1 hp).1.mem
  refine (hK.inter_right H.closed).induction_on (p := Q) ⟨∅, isCompact_empty, empty_subset _,
    fun _ _ _ h => h.elim⟩ (fun s t hst ⟨L, h1, h2, h3⟩ => ⟨L, h1, h2, fun p hp x hx =>
      h3 p hp x (hst hx)⟩) ?_ ?_
  · rintro s t ⟨L, h1, h2, h3⟩ ⟨L', h1', h2', h3'⟩
    refine ⟨L ∪ L', h1.union h1', union_subset h2 h2', fun p hp x hx hpx => ?_⟩
    rcases hx with hx | hx
    · obtain ⟨S, hS, h4⟩ := h3 p hp x hx hpx; exact ⟨S, hS, Or.inl h4⟩
    · obtain ⟨S, hS, h4⟩ := h3' p hp x hx hpx; exact ⟨S, hS, Or.inr h4⟩
  · rintro x ⟨-, hx⟩
    obtain ⟨f, hf, N, V, ha, hB, hT⟩ := local_types (k₀ := k₀) H hW hk hks hx
    have hc : Tendsto (Subtype.val : unitAreaLocus A → X) (𝓝 x) (𝓝 (x : X)) :=
      continuous_subtypeVal.tendsto x
    have hev := (hf.eventually.and (hT.and (mem_of_type hk hks (W := W) (k₀ := k₀) (hf := hf)
      ha hB)))
    obtain ⟨C, hC, hCs, hCc⟩ := local_compact_nhds (hc.eventually hev)
    have hfC : ContinuousOn (fun y : unitAreaLocus A => f y) C := fun y hy =>
      ((hCs hy).1.continuousAt.comp continuous_subtypeVal.continuousAt).continuousWithinAt
    -- the good indices and their matrices
    let G : Fin N → GZ d → Prop := fun j S => (∀ u v, Om (gl d S u) (gl d S v) = Om u v) ∧
      W.comap (gl d S).toLinearMap = V j ∧ S • k (Fr.mk f x hf) = k₀
    let C' : Fin N → Set (unitAreaLocus A) := fun j => C ∩ {y | f y ∈ complexifiedSubspace (V j)}
    have hC' : ∀ j, IsCompact (C' j) := fun j => by
      refine hCc.of_isClosed_subset ?_ inter_subset_left
      exact hfC.preimage_isClosed_of_isClosed hCc.isClosed
        (Submodule.isClosed_of_finiteDimensional (complexifiedSubspace (V j)))
    let σ : GZ d → C → Fr d X := fun S y => S • Fr.mk f (y : unitAreaLocus A) (hCs y.2).1
    have hσ : ∀ S, Continuous (σ S) := fun S => by
      refine (Fr.continuous_smulZ S).comp (continuous_iff_continuousAt.2 fun y => ?_)
      exact Fr.tendsto_mk (continuous_subtypeVal.comp continuous_subtypeVal).continuousAt
        (Eventually.of_forall fun z => ⟨(hCs z.2).1, rfl⟩)
    let L : Set (Fr d X) := ⋃ j : Fin N, if h : ∃ S, G j S then
      σ h.choose '' (Subtype.val ⁻¹' C' j) else ∅
    refine ⟨C, mem_nhdsWithin_of_mem_nhds hC, L, isCompact_iUnion fun j => ?_,
      iUnion_subset fun j => ?_, ?_⟩
    · split_ifs with h
      · refine IsCompact.image ?_ (hσ _)
        exact Topology.IsInducing.subtypeVal.isCompact_preimage' (hC' j)
          (by rw [Subtype.range_coe]; exact inter_subset_left)
      · exact isCompact_empty
    · split_ifs with h
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨h1, h2, h3⟩ := h.choose_spec
        exact (hCs y.2).2.2 (hCs y.2).1 j h.choose h1 h2 h3 (y : unitAreaLocus A).2 hy.2
      · exact empty_subset _
    · intro p hp y hy hpy
      obtain ⟨j, S, rfl, h1, h2, h3, h4⟩ := (hCs hy).2.1 (hCs hy).1 p hp hpy
      have hG : ∃ S, G j S := ⟨S, h1, h2, h3⟩
      obtain ⟨g1, g2, g3⟩ := hG.choose_spec
      have hinv : ∀ (T : GZ d) v, gl d T (gl d T⁻¹ v) = v := fun T v => by
        rw [← gl_mul_apply, mul_inv_cancel, gl_one_apply]
      refine ⟨hG.choose * S⁻¹, ⟨fun v => ?_, fun u v => ?_, ?_⟩, mem_iUnion.2 ⟨j, ?_⟩⟩
      · have e1 : ∀ w, gl d hG.choose w ∈ W ↔ gl d S w ∈ W := fun w => by
          have := SetLike.ext_iff.1 (g2.trans h2.symm) w
          exact this
        rw [gl_mul_apply, e1, hinv]
      · rw [gl_mul_apply, gl_mul_apply, g1, ← h1, hinv, hinv]
      · rw [mul_smul, ← h3, inv_smul_smul, g3, h3]
      · rw [dite_eq_left hG]
        exact ⟨⟨y, hy⟩, ⟨hy, h4⟩, by rw [smul_smul, inv_mul_cancel_right]⟩

end Sheets

end Sat19Com
end RationalBilliards
