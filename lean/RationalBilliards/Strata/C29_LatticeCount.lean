/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C27_MasurVeech
import Mathlib.Analysis.BoxIntegral.UnitPartition

/-!
# Construction of a stratum, 29: finite volume from the number of the lattice points

`X` is an integral period manifold.  A point is a lattice point of scale `1 / n` (`IsLat d n`) if
its period coordinates are in `(1 / n) ℤ`: the square-tiled surfaces with squares of side `1 / n`.

* `exists_box`: a compact subset of an open set of `ℝ^ι` lies in a bounded subset for which the
  lattice points of scale `1 / n` have the volume as their asymptotic number (`n ^ ι` times);
* **`finiteVolume_of_count`**: if there are at most `C n ^ (2 d)` lattice points of scale `1 / n` of
  area less than one, the volume of the surfaces of area at most one is finite.

No `sorry`, no axiom.
-/

open Set Filter Topology MeasureTheory Metric
open scoped MatrixGroups ENNReal Pointwise

namespace RationalBilliards
namespace Sat20

open Dynamics Sat19Com

/-! ### Boxes -/

section Box

variable {ι : Type*} [Fintype ι]

/-- (D) the lattice points of scale `1 / n` -/
def Lt (ι : Type*) (n : ℕ) : Set (ι → ℝ) := {y | ∀ i, ∃ k : ℤ, (n : ℝ) * y i = k}

lemma smul_span_eq {n : ℕ} (hn : n ≠ 0) :
    ((n : ℝ)⁻¹ • (Submodule.span ℤ (range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))) = Lt ι n := by
  classical
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  ext y
  rw [mem_inv_smul_set_iff₀ hn', SetLike.mem_coe, (Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ]
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by simpa using hk.symm⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by simpa using hk.symm⟩

/-- **a box between a compact and an open set**, with its number of lattice points -/
lemma exists_box {K W : Set (ι → ℝ)} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ F ⊆ W, K ⊆ F ∧ MeasurableSet F ∧ volume F ≠ ∞ ∧ (∀ n : ℕ, n ≠ 0 → (F ∩ Lt ι n).Finite) ∧
      Tendsto (fun n : ℕ => ((F ∩ Lt ι n).ncard : ℝ) / n ^ Fintype.card ι) atTop
        (𝓝 (volume.real F)) := by
  have h1 : ∀ x ∈ K, ∃ r > 0, closedBall x r ⊆ W := fun x hx =>
    Metric.nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds (hKW hx))
  choose! r hr hrW using h1
  obtain ⟨T, hTK, hT⟩ := hK.elim_nhds_subcover (fun x => ball x (r x)) fun x hx =>
    ball_mem_nhds x (hr x hx)
  let F : Set (ι → ℝ) := ⋃ x ∈ T, closedBall x (r x)
  have hFb : Bornology.IsBounded F :=
    (Bornology.isBounded_biUnion_finset T).2 fun x _ => isBounded_closedBall
  have hFc : IsClosed F := T.finite_toSet.isClosed_biUnion fun x _ => isClosed_closedBall
  have hFf : volume (frontier F) = 0 := by
    have h2 : frontier F ⊆ ⋃ x ∈ T, sphere x (r x) := by
      intro y hy
      have hyF : y ∈ F := hFc.frontier_subset hy
      obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 hyF
      refine mem_iUnion₂.2 ⟨x, hx, ?_⟩
      rw [mem_sphere]
      refine le_antisymm hxy (not_lt.1 fun h3 => hy.2 ?_)
      exact mem_interior.2 ⟨ball x (r x), fun z hz => mem_iUnion₂.2 ⟨x, hx, ball_subset_closedBall hz⟩,
        isOpen_ball, h3⟩
    refine measure_mono_null h2 ((measure_biUnion_null_iff T.countable_toSet).2 fun x hx => ?_)
    exact Measure.addHaar_sphere_of_ne_zero _ _ (hr x (hTK x hx)).ne'
  refine ⟨F, iUnion₂_subset fun x hx => hrW x (hTK x hx), hT.trans
    (iUnion₂_mono fun x _ => ball_subset_closedBall), hFc.measurableSet, hFb.measure_lt_top.ne,
    fun n hn => ?_, ?_⟩
  · rw [← smul_span_eq hn, ← Submodule.coe_pointwise_smul,
      ZSpan.smul _ (inv_ne_zero (Nat.cast_ne_zero.2 hn))]
    exact ZSpan.setFinite_inter _ hFb
  · refine (tendsto_card_div_pow_atTop_volume F hFb hFc.measurableSet hFf).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [smul_span_eq hn, ← Nat.card_coe_set_eq]

end Box

/-! ### Separation -/

/-- finitely many disjoint compact sets have disjoint open neighbourhoods -/
lemma exists_disjoint_open {X : Type*} [TopologicalSpace X] [T2Space X] {K : ℕ → Set X} (N : ℕ)
    (hK : ∀ n, IsCompact (K n)) (hd : Pairwise fun n k => Disjoint (K n) (K k)) :
    ∃ O : ℕ → Set X, (∀ n, IsOpen (O n)) ∧ (∀ n, K n ⊆ O n) ∧
      ∀ n < N, ∀ k < N, n ≠ k → Disjoint (O n) (O k) := by
  classical
  have h1 : ∀ n k, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ (n ≠ k → K n ⊆ U ∧ K k ⊆ V ∧ Disjoint U V) := by
    intro n k
    by_cases h : n = k
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, fun h' => absurd h h'⟩
    · obtain ⟨U, V, hU, hV, h2, h3, h4⟩ := SeparatedNhds.of_isCompact_isCompact (hK n) (hK k) (hd h)
      exact ⟨U, V, hU, hV, fun _ => ⟨h2, h3, h4⟩⟩
  choose U V hU hV h using h1
  refine ⟨fun n => ⋂ k ∈ (Finset.range N).erase n, U n k ∩ V k n, fun n => ?_, fun n x hx => ?_,
    fun n hn k hk hnk => ?_⟩
  · exact isOpen_biInter_finset fun k _ => (hU n k).inter (hV k n)
  · refine mem_iInter₂.2 fun k hk => ?_
    have hkn := (Finset.mem_erase.1 hk).1
    exact ⟨(h n k hkn.symm).1 hx, (h k n hkn).2.1 hx⟩
  · refine disjoint_left.2 fun x hx hx' => ?_
    have h2 := (mem_iInter₂.1 hx k (Finset.mem_erase.2 ⟨hnk.symm, Finset.mem_range.2 hk⟩)).1
    have h3 := (mem_iInter₂.1 hx' n (Finset.mem_erase.2 ⟨hnk, Finset.mem_range.2 hn⟩)).2
    exact disjoint_left.1 (h n k hnk).2.2 h2 h3

/-! ### Lattice points of the manifold -/

section Count

variable {d : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace d) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} {μ : Measure X}

/-- (D) a pair of rows as one row -/
def rows (d : ℕ) : PeriodSpace d ≃ₜ (Fin d ⊕ Fin d → ℝ) :=
  Homeomorph.sumArrowHomeomorphProdArrow.symm

lemma volume_rows (E : Set (PeriodSpace d)) : volume (rows d '' E) = volume E := by
  have h1 : MeasurePreserving (rows d) volume volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm fun _ => ℝ
  have h2 := h1.measure_preimage_emb (rows d).measurableEmbedding (rows d '' E)
  rwa [preimage_image_eq _ (rows d).injective, eq_comm] at h2

/-- (D) **the lattice points of scale `1 / n`**: the period coordinates are in `(1 / n) ℤ` -/
def IsLat (d : ℕ) [ChartedSpace (PeriodSpace d) X] (n : ℕ) (x : X) : Prop :=
  ∃ e ∈ atlas (PeriodSpace d) X, x ∈ e.source ∧ rows d (e x) ∈ Lt (Fin d ⊕ Fin d) n

omit [LocallyCompactSpace X] [SecondCountableTopology X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] in
/-- the volume of finitely many disjoint compact sets in charts -/
lemma sum_le_of_count (hA : Continuous A) (hμ : IsLeb d μ) {C : ℕ}
    (h : ∀ n : ℕ, n ≠ 0 → ∀ T : Finset X, (∀ x ∈ T, A x < 1 ∧ IsLat d n x) →
      T.card ≤ C * n ^ (2 * d)) {K : ℕ → Set X} (N : ℕ) (hK : ∀ n, IsCompact (K n))
    (hd : Pairwise fun n k => Disjoint (K n) (K k)) (hKA : ∀ n, K n ⊆ {x | A x < 1})
    {e : ℕ → OpenPartialHomeomorph X (PeriodSpace d)} (he : ∀ n, e n ∈ atlas (PeriodSpace d) X)
    (hKe : ∀ n, K n ⊆ (e n).source) : ∑ n ∈ Finset.range N, μ (K n) ≤ C := by
  classical
  obtain ⟨O, hO, hKO, hOd⟩ := exists_disjoint_open N hK hd
  let P : ℕ → Set X := fun n => (O n ∩ {x | A x < 1}) ∩ (e n).source
  have hPo : ∀ n, IsOpen (P n) := fun n =>
    ((hO n).inter (isOpen_lt hA continuous_const)).inter (e n).open_source
  have hbox := fun n => exists_box (K := rows d '' (e n '' K n)) (W := rows d '' (e n '' P n))
    (((hK n).image_of_continuousOn ((e n).continuousOn.mono (hKe n))).image (rows d).continuous)
    ((rows d).isOpenMap _ ((e n).isOpen_image_of_subset_source (hPo n) inter_subset_right))
    (image_mono (image_mono fun x hx => ⟨⟨hKO n hx, hKA n hx⟩, hKe n hx⟩))
  choose F hFW hKF hFm hfin hFf hFt using hbox
  -- the count
  have hcount : ∀ n : ℕ, n ≠ 0 →
      ∑ k ∈ Finset.range N, (F k ∩ Lt (Fin d ⊕ Fin d) n).ncard ≤ C * n ^ (2 * d) := by
    intro n hn
    let ψ : ℕ → (Fin d ⊕ Fin d → ℝ) → X := fun k y => (e k).symm ((rows d).symm y)
    have hψ : ∀ k, ∀ y ∈ F k, ψ k y ∈ P k ∧ rows d (e k (ψ k y)) = y := by
      intro k y hy
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hFW k hy
      have h1 : ψ k (rows d (e k x)) = x := by
        simp only [ψ, Homeomorph.symm_apply_apply]
        exact (e k).left_inv hx.2
      rw [h1]; exact ⟨hx, rfl⟩
    let T : ℕ → Finset X := fun k => (hFf k n hn).toFinset.image (ψ k)
    have hTc : ∀ k, (T k).card = (F k ∩ Lt (Fin d ⊕ Fin d) n).ncard := fun k => by
      rw [Finset.card_image_of_injOn, ncard_eq_toFinset_card _ (hFf k n hn)]
      intro y hy z hz hyz
      rw [Finset.mem_coe, Finite.mem_toFinset] at hy hz
      rw [← (hψ k y hy.1).2, ← (hψ k z hz.1).2, hyz]
    have hTm : ∀ k, ∀ x ∈ T k, x ∈ P k ∧ IsLat d n x := by
      intro k x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      rw [Finite.mem_toFinset] at hy
      obtain ⟨h1, h2⟩ := hψ k y hy.1
      exact ⟨h1, e k, he k, h1.2, by rw [h2]; exact hy.2⟩
    have h1 : ((Finset.range N).biUnion T).card = ∑ k ∈ Finset.range N, (T k).card := by
      refine Finset.card_biUnion fun k hk l hl hkl => Finset.disjoint_left.2 fun x hx hx' => ?_
      exact disjoint_left.1 (hOd k (Finset.mem_range.1 hk) l (Finset.mem_range.1 hl) hkl)
        (hTm k x hx).1.1.1 (hTm l x hx').1.1.1
    simp only [hTc] at h1
    rw [← h1]
    refine h n hn _ fun x hx => ?_
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hx
    exact ⟨(hTm k x hk).1.1.2, (hTm k x hk).2⟩
  -- the limit
  have hcard : Fintype.card (Fin d ⊕ Fin d) = 2 * d := by simp [two_mul]
  have hlim : ∑ k ∈ Finset.range N, volume.real (F k) ≤ C := by
    refine le_of_tendsto (tendsto_finsetSum _ fun k _ => hFt k) ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [← Finset.sum_div, hcard, div_le_iff₀ (by positivity)]
    exact_mod_cast hcount n hn
  calc ∑ n ∈ Finset.range N, μ (K n) ≤ ∑ n ∈ Finset.range N, volume (F n) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [hμ _ (he n) _ (hK n).isClosed.measurableSet (hKe n), ← volume_rows]
        exact measure_mono (hKF n)
    _ = ENNReal.ofReal (∑ k ∈ Finset.range N, volume.real (F k)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
        exact Finset.sum_congr rfl fun k _ => (ofReal_measureReal (hfin k)).symm
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hlim
    _ = C := ENNReal.ofReal_natCast C

/-- **finite volume from the number of the lattice points** -/
theorem finiteVolume_of_count [hP : IsIntegralPeriodManifold d X A] {C : ℕ}
    (h : ∀ n : ℕ, n ≠ 0 → ∀ T : Finset X, (∀ x ∈ T, A x < 1 ∧ IsLat d n x) →
      T.card ≤ C * n ^ (2 * d)) : FiniteVolume d A := by
  have hQ : IsQuadraticConeScaling A := hP.isQuadraticConeScaling
  obtain ⟨μ, hμ⟩ := exists_leb hP
  refine ⟨μ, hμ, ?_⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [eq_empty_of_isEmpty {x : X | A x ≤ 1}]; simp
  have hlf := hμ.locallyFinite
  letI := TopologicalSpace.metrizableSpaceMetric X
  have hreg : μ.Regular := inferInstance
  have hAo : IsOpen {x : X | A x < 1} := isOpen_lt hQ.continuous_area continuous_const
  -- a countable cover by charts
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : X => (chartAt (PeriodSpace d) x).source) fun x => (chartAt _ x).open_source
  have hcov : (⋃ x ∈ T, (chartAt (PeriodSpace d) x).source) = univ := by
    rw [hTU]; exact eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩
  have hTn : T.Nonempty := by
    obtain ⟨x⟩ := hX
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ x : x ∈ _)
    exact ⟨y, hy⟩
  obtain ⟨f, rfl⟩ := hT.exists_eq_range hTn
  rw [biUnion_range] at hcov
  let c : ℕ → OpenPartialHomeomorph X (PeriodSpace d) := fun n => chartAt _ (f n)
  let D : ℕ → Set X := disjointed fun n => (c n).source
  have hD : ∀ n, MeasurableSet (D n) :=
    fun n => MeasurableSet.disjointed (fun k => (c k).open_source.measurableSet) n
  have hDd : Pairwise fun n k => Disjoint (D n) (D k) := disjoint_disjointed _
  have hDU : ⋃ n, D n = univ := by rw [iUnion_disjointed]; exact hcov
  -- compact sets
  have hKc : ∀ K : Set X, IsCompact K → K ⊆ {x | A x < 1} → μ K ≤ C := by
    intro K hK hKA
    have h1 : μ K = ∑' n, μ (K ∩ D n) := by
      rw [← measure_iUnion (fun n k hnk => (hDd hnk).mono inter_subset_right inter_subset_right)
        fun n => hK.measurableSet.inter (hD n), ← inter_iUnion, hDU, inter_univ]
    rw [h1]
    refine ENNReal.tsum_le_of_sum_range_le fun N => ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : ((ε / (N + 1) : NNReal) : ℝ≥0∞) ≠ 0 := by
      have : 0 < ε / (N + 1) := by positivity
      exact_mod_cast this.ne'
    have h2 : ∀ n, ∃ L ⊆ K ∩ D n, IsCompact L ∧ μ (K ∩ D n) < μ L + (ε / (N + 1) : NNReal) :=
      fun n => (hK.measurableSet.inter (hD n)).exists_isCompact_lt_add
        ((measure_mono inter_subset_left).trans_lt hK.measure_lt_top).ne hε'
    choose L hLs hLc hL using h2
    have h3 := sum_le_of_count hQ.continuous_area hμ h N hLc
      (fun n k hnk => (hDd hnk).mono ((hLs n).trans inter_subset_right)
        ((hLs k).trans inter_subset_right)) (fun n => (hLs n).trans (inter_subset_left.trans hKA))
      (e := c) (fun n => chart_mem_atlas _ _)
      fun n => (hLs n).trans (inter_subset_right.trans (disjointed_subset _ n))
    calc ∑ n ∈ Finset.range N, μ (K ∩ D n)
        ≤ ∑ n ∈ Finset.range N, (μ (L n) + (ε / (N + 1) : NNReal)) :=
          Finset.sum_le_sum fun n _ => (hL n).le
      _ = ∑ n ∈ Finset.range N, μ (L n) + (N * (ε / (N + 1)) : NNReal) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; rfl
      _ ≤ C + ε := by
          gcongr
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [hε.le, (Nat.cast_nonneg N : (0 : NNReal) ≤ N)]
  have h1 : μ {x : X | A x < 1} ≤ C := by
    rw [hAo.measure_eq_iSup_isCompact]
    exact iSup₂_le fun K hKA => iSup_le fun hK => hKc K hK hKA
  -- area at most one
  have hc2 : ContinuousSMul {r : ℝ // 0 < r} X := hQ.continuousSMul
  let r : {r : ℝ // 0 < r} := ⟨2, two_pos⟩
  have h2 : {x : X | A x ≤ 1} ⊆ r • {x : X | A x < 1} := by
    intro x hx
    refine mem_smul_set_iff_inv_smul_mem.2 ?_
    change A (r⁻¹ • x) < 1
    rw [hQ.area_smul]
    change (2 : ℝ)⁻¹ ^ 2 * A x < 1
    have : A x ≤ 1 := hx
    nlinarith
  refine (measure_mono h2).trans_lt ?_
  rw [hμ.smul_pos hP r hAo.measurableSet]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h1.trans_lt (ENNReal.natCast_lt_top C))

end Count

end Sat20
end RationalBilliards
