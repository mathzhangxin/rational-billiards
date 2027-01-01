/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.LinearStrips

/-!
# Displacement and row forecasts (Lemma 8.8 of the paper): the tests

Proof of Lemma 8.8: the proportion of a set of grid cells is the volume of their union
(`card_div_le_volume`); the cells that meet a strip ("hence `O(ζ+N⁻¹)` throughout its cell");
Fubini over chords cut into boundedly many intervals (`chord_volume_le`, `graph_volume_le`); the
test of the second row at `k = 2n` and "Testing the graph increments" for one alternative
(`graph_test_cells_le`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RationalBilliards

/-! ### Grid cells -/

/-- the grid cell with index `c` in the unit cube `[0,1)^p`, side `1/N` ("Subdivide `I` into
`N^p` equal cubes", Section 8.2) -/
noncomputable def gridCell (N : ℕ) {p : ℕ} (c : Fin p → Fin N) : Set (Fin p → ℝ) :=
  Set.pi univ fun i => Ico ((c i : ℝ) / N) (((c i : ℝ) + 1) / N)

lemma measurableSet_gridCell (N : ℕ) {p : ℕ} (c : Fin p → Fin N) :
    MeasurableSet (gridCell N c) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma volume_gridCell {N : ℕ} (hN : 0 < N) {p : ℕ} (c : Fin p → Fin N) :
    volume (gridCell N c) = ((N : ℝ≥0∞)⁻¹) ^ p := by
  rw [gridCell, Real.volume_pi_Ico]
  have h : ∀ i, ((c i : ℝ) + 1) / N - (c i : ℝ) / N = 1 / N := fun i => by ring
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hN), ENNReal.ofReal_natCast]

lemma gridCell_subset_cube {N : ℕ} (hN : 0 < N) {p : ℕ} (c : Fin p → Fin N) :
    gridCell N c ⊆ Icc (0 : Fin p → ℝ) 1 := by
  intro t ht
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := (ht i (mem_univ i)).1
    exact le_trans (div_nonneg (Nat.cast_nonneg _) hN'.le) this
  · have h1 := (ht i (mem_univ i)).2
    have h2 : ((c i : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_one hN']
      have := (c i).isLt
      exact_mod_cast this
    exact (h1.trans_le h2).le

lemma gridCell_disjoint {N : ℕ} {p : ℕ} {c c' : Fin p → Fin N} (h : c ≠ c') :
    Disjoint (gridCell N c) (gridCell N c') := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  rw [Set.disjoint_left]
  intro t ht ht'
  have h1 := ht i (mem_univ i)
  have h2 := ht' i (mem_univ i)
  have hN : (0 : ℝ) < N := by
    have := (c i).pos
    exact_mod_cast this
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hlt
  · have : ((c i : ℕ) : ℝ) + 1 ≤ (c' i : ℕ) := by exact_mod_cast hlt
    have h3 : ((c i : ℝ) + 1) / N ≤ (c' i : ℝ) / N := div_le_div_of_nonneg_right this hN.le
    linarith [h1.2, h2.1]
  · have : ((c' i : ℕ) : ℝ) + 1 ≤ (c i : ℕ) := by exact_mod_cast hlt
    have h3 : ((c' i : ℝ) + 1) / N ≤ (c i : ℝ) / N := div_le_div_of_nonneg_right this hN.le
    linarith [h1.1, h2.2]

/-- **From cells to volume.**  The proportion of a set of cells is the volume of their union, so
it is at most the volume of any set containing them. -/
theorem card_div_le_volume {N : ℕ} (hN : 0 < N) {p : ℕ} (A : Finset (Fin p → Fin N))
    {S : Set (Fin p → ℝ)} (hA : ∀ c ∈ A, gridCell N c ⊆ S) :
    (A.card : ℝ≥0∞) / (Fintype.card (Fin p → Fin N) : ℝ≥0∞) ≤ volume S := by
  have hU : volume (⋃ c ∈ A, gridCell N c) = A.card * ((N : ℝ≥0∞)⁻¹) ^ p := by
    rw [measure_biUnion_finset (fun c _ c' _ h => gridCell_disjoint h)
      (fun c _ => measurableSet_gridCell N c)]
    simp [volume_gridCell hN]
  have hcard : (Fintype.card (Fin p → Fin N) : ℝ≥0∞) = (N : ℝ≥0∞) ^ p := by
    simp
  calc (A.card : ℝ≥0∞) / (Fintype.card (Fin p → Fin N) : ℝ≥0∞)
      = A.card * ((N : ℝ≥0∞)⁻¹) ^ p := by
        rw [hcard, div_eq_mul_inv, ENNReal.inv_pow]
    _ = volume (⋃ c ∈ A, gridCell N c) := hU.symm
    _ ≤ volume S := measure_mono (iUnion₂_subset hA)

/-! ### Coefficients of a linear map on the section cube -/

/-- **One big coefficient.**  If `x = a₀ x₀ + ∑ aᵢ wᵢ` with `|a₀| + ∑ |aᵢ| ≤ C_b` and
`‖B x‖ ≥ σ > 0`, then one of `‖B x₀‖`, `‖B wᵢ‖` is at least `σ / C_b`. -/
theorem exists_big_coeff {V Λ : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] (B : V →ₗ[ℝ] Λ) {p : ℕ} (x₀ : V) (w : Fin p → V) (x : V) (a₀ : ℝ)
    (a : Fin p → ℝ) (hx : x = a₀ • x₀ + ∑ i, a i • w i) {Cb σ : ℝ} (hCb : 0 < Cb)
    (hab : |a₀| + ∑ i, |a i| ≤ Cb) (hσ : 0 < σ) (hBx : σ ≤ ‖B x‖) :
    σ / Cb ≤ ‖B x₀‖ ∨ ∃ i, σ / Cb ≤ ‖B (w i)‖ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, hi⟩ := hcon
  have hle : ‖B x‖ ≤ (|a₀| + ∑ i, |a i|) * (σ / Cb) := by
    rw [hx, map_add, map_sum]
    refine (norm_add_le _ _).trans ?_
    rw [add_mul, Finset.sum_mul]
    refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
    · rw [map_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h0.le (abs_nonneg _)
    · rw [map_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hi i).le (abs_nonneg _)
  have hq : 0 < σ / Cb := div_pos hσ hCb
  have h2 : (|a₀| + ∑ i, |a i|) * (σ / Cb) ≤ Cb * (σ / Cb) :=
    mul_le_mul_of_nonneg_right hab hq.le
  rw [mul_div_cancel₀ σ hCb.ne'] at h2
  -- strictness: if the sum of coefficients is positive use `h0`, `hi`; else `B x = 0`
  have hpos : 0 < |a₀| + ∑ i, |a i| := by
    by_contra hz
    push Not at hz
    have hz' : (|a₀| + ∑ i, |a i|) * (σ / Cb) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hz hq.le
    linarith
  have hstrict : ‖B x‖ < σ := by
    rw [hx, map_add, map_sum]
    have h3 : ‖B (a₀ • x₀)‖ + ∑ i, ‖B (a i • w i)‖ < (|a₀| + ∑ i, |a i|) * (σ / Cb) := by
      rw [add_mul, Finset.sum_mul]
      simp only [map_smul, norm_smul, Real.norm_eq_abs]
      rcases (lt_or_eq_of_le (abs_nonneg a₀)) with ha₀ | ha₀
      · have h4 : |a₀| * ‖B x₀‖ < |a₀| * (σ / Cb) := mul_lt_mul_of_pos_left h0 ha₀
        have h5 : ∑ i, |a i| * ‖B (w i)‖ ≤ ∑ i, |a i| * (σ / Cb) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i).le (abs_nonneg _)
        linarith
      · rw [← ha₀] at hpos ⊢
        rw [zero_add] at hpos
        obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
          (f := fun _ => (0 : ℝ)) (g := fun i => |a i|) (by simpa using hpos)
        have h5 : ∑ i, |a i| * ‖B (w i)‖ < ∑ i, |a i| * (σ / Cb) :=
          Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hi i).le (abs_nonneg _))
            ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (hi j) hj⟩
        simp only [zero_mul, zero_add]
        exact h5
    refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))) ?_
    linarith
  linarith

/-! ### Linear strips on cells -/

/-- the cells of the grid have diameter `1/N` in each coordinate -/
lemma abs_sub_lt_of_mem_gridCell {N p : ℕ} {c : Fin p → Fin N} {t t' : Fin p → ℝ}
    (ht : t ∈ gridCell N c) (ht' : t' ∈ gridCell N c) (i : Fin p) : |t i - t' i| ≤ 1 / N := by
  have h1 := ht i (mem_univ i)
  have h2 := ht' i (mem_univ i)
  have : ((c i : ℝ) + 1) / N - (c i : ℝ) / N = 1 / N := by ring
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- an affine map varies by at most `∑ ‖wᵢ‖ / N` on a cell -/
lemma norm_affine_sub_le_of_mem_gridCell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N p : ℕ} (w₀ : E) (w : Fin p → E) {c : Fin p → Fin N} {t t' : Fin p → ℝ}
    (ht : t ∈ gridCell N c) (ht' : t' ∈ gridCell N c) :
    ‖(w₀ + ∑ i, t i • w i) - (w₀ + ∑ i, t' i • w i)‖ ≤ (∑ i, ‖w i‖) / N := by
  have h : (w₀ + ∑ i, t i • w i) - (w₀ + ∑ i, t' i • w i) = ∑ i, (t i - t' i) • w i := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    abel
  rw [h, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, div_eq_mul_inv, mul_comm (‖w i‖)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have := abs_sub_lt_of_mem_gridCell ht ht' i
  rwa [one_div] at this

/-- **Strip estimate for cells** ("At the witness the functional is `O(ζ)`, hence `O(ζ+N⁻¹)`
throughout its cell.  The strip estimate bounds the total fraction"): the proportion of the
cells containing a point where the affine map `t ↦ w₀ + ∑ tᵢ wᵢ` (one coefficient of norm
`≥ s`) is at most `v` is at most `(4p+4)(v + ∑ ‖wᵢ‖/N)/s`. -/
theorem strip_cells_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N p : ℕ}
    (hN : 0 < N) (w₀ : E) (w : Fin p → E) {s v : ℝ} (hs : 0 < s) (hv : 0 ≤ v)
    (hbig : s ≤ ‖w₀‖ ∨ ∃ i, s ≤ ‖w i‖) (A : Finset (Fin p → Fin N))
    (hA : ∀ c ∈ A, ∃ t ∈ gridCell N c, ‖w₀ + ∑ i, t i • w i‖ ≤ v) :
    (A.card : ℝ≥0∞) / (Fintype.card (Fin p → Fin N) : ℝ≥0∞) ≤
      ENNReal.ofReal ((4 * p + 4) * (v + (∑ i, ‖w i‖) / N) / s) := by
  have hv' : 0 ≤ v + (∑ i, ‖w i‖) / N :=
    add_nonneg hv (div_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _) (Nat.cast_nonneg _))
  refine (card_div_le_volume hN A (S := {t | t ∈ Icc (0 : Fin p → ℝ) 1 ∧
    ‖w₀ + ∑ i, t i • w i‖ ≤ v + (∑ i, ‖w i‖) / N}) fun c hc t' ht' => ?_).trans
    (strip_measure_le w₀ w hs hv' hbig)
  obtain ⟨t, ht, htv⟩ := hA c hc
  refine ⟨gridCell_subset_cube hN c ht', ?_⟩
  have h1 := norm_affine_sub_le_of_mem_gridCell w₀ w ht' ht
  have h2 := norm_sub_norm_le (w₀ + ∑ i, t' i • w i) (w₀ + ∑ i, t i • w i)
  linarith

/-! ### Testing the second row at `k = 2n` -/

/-- **Lower bound for the second-row functional** (step "Testing the second row at `k=2n`").
If the row test `dist(y', ℝy + S) ≤ τ` fails, `y' = u + e` with `u ∈ D` and `‖e‖ ≤ δ`, and the
form is uniformly nondegenerate on `D/S` with constant `κ`, then for every `c` (in the paper
`c = e^{-r_*}`) the functional `x ↦ Ω(x, y') - c Ω(x, y)` on `D` has a unit vector `x ∈ D` with
`|Ω(x, y') - c Ω(x, y)| ≥ κ (τ - δ) - ‖Ω‖ δ`.

Hypotheses:
* `hy` (D): `y ∈ D = span(x, y, S)`.
* `hy'`, `he` (G): "`y' ∈ D'` is within `o(1)` of `D` by the graph meshes".
* `hnd` (G + D): "`D = span(x,y,S)` has radical `S`, with the induced form uniformly
  nondegenerate on `D/S`": every `v ∈ D` is detected by a unit `x ∈ D` up to `dist(v, S)`.
* `hfail` (D): failure of (8.12), `τ ≤ dist(y', ℝy + S)`. -/
theorem row_functional_lower {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : V →L[ℝ] V →L[ℝ] ℝ) (D S : Submodule ℝ V) (y y' u e : V) (hy : y ∈ D) (hu : u ∈ D)
    (hy' : y' = u + e) {κ τ δ : ℝ} (hκ : 0 ≤ κ) (he : ‖e‖ ≤ δ)
    (hnd : ∀ v ∈ D, ∃ x ∈ D, ‖x‖ ≤ 1 ∧ κ * Metric.infDist v (S : Set V) ≤ |Ω x v|)
    (hfail : τ ≤ Metric.infDist y' ((Submodule.span ℝ {y} ⊔ S : Submodule ℝ V) : Set V))
    (c : ℝ) : ∃ x ∈ D, ‖x‖ ≤ 1 ∧ κ * (τ - δ) - ‖Ω‖ * δ ≤ |Ω x y' - c * Ω x y| := by
  have hv : u - c • y ∈ D := D.sub_mem hu (D.smul_mem c hy)
  obtain ⟨x, hxD, hx1, hx⟩ := hnd _ hv
  refine ⟨x, hxD, hx1, ?_⟩
  -- `dist(u - c y, S) ≥ τ - δ`
  have hdist : τ - δ ≤ Metric.infDist (u - c • y) (S : Set V) := by
    rw [Metric.le_infDist ⟨0, S.zero_mem⟩]
    intro s hs
    have hmem : c • y + s ∈ (Submodule.span ℝ {y} ⊔ S : Submodule ℝ V) :=
      Submodule.add_mem_sup (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self y)) hs
    have h1 := (hfail.trans (Metric.infDist_le_dist_of_mem hmem))
    rw [dist_eq_norm] at h1 ⊢
    have h2 : y' - (c • y + s) = (u - c • y - s) + e := by rw [hy']; abel
    rw [h2] at h1
    have h3 := norm_add_le (u - c • y - s) e
    linarith
  -- `Ω(x, y') - c Ω(x, y) = Ω(x, u - c y) + Ω(x, e)`
  have hsplit : Ω x y' - c * Ω x y = Ω x (u - c • y) + Ω x e := by
    rw [hy', map_add, map_sub, map_smul, smul_eq_mul]
    ring
  have he' : |Ω x e| ≤ ‖Ω‖ * δ := by
    have h1 : ‖Ω x e‖ ≤ ‖Ω x‖ * ‖e‖ := (Ω x).le_opNorm e
    have h2 : ‖Ω x‖ ≤ ‖Ω‖ * ‖x‖ := Ω.le_opNorm x
    rw [Real.norm_eq_abs] at h1
    have h3 : ‖Ω‖ * ‖x‖ ≤ ‖Ω‖ := by
      calc ‖Ω‖ * ‖x‖ ≤ ‖Ω‖ * 1 := mul_le_mul_of_nonneg_left hx1 (norm_nonneg Ω)
        _ = ‖Ω‖ := mul_one _
    calc |Ω x e| ≤ ‖Ω x‖ * ‖e‖ := h1
      _ ≤ ‖Ω‖ * δ := mul_le_mul (h2.trans h3) he (norm_nonneg _) (norm_nonneg Ω)
  rw [hsplit]
  have h4 : |Ω x (u - c • y)| ≤ |Ω x (u - c • y) + Ω x e| + |Ω x e| := by
    have := abs_sub_abs_le_abs_sub (Ω x (u - c • y)) (-(Ω x e))
    rw [abs_neg, sub_neg_eq_add] at this
    linarith
  have h5 := mul_le_mul_of_nonneg_left hdist hκ
  linarith

/-- the witness bound for the row functional: on the section `Ω(x,y) = 1`, if the witness has
`|-log Ω(x, y') - r| ≤ ζ ≤ 1` then `|Ω(x,y') - e^{-r} Ω(x,y)| ≤ 2 e^{-r} ζ`
("At the witness the functional is `O(ζ)`"; the first coordinate of `ξ` is `-log κ`,
`κ = Ω(x,y')`). -/
theorem row_witness_le {a b r ζ : ℝ} (hb : b = 1) (ha : 0 < a) (hw : |-Real.log a - r| ≤ ζ)
    (hζ : ζ ≤ 1) : |a - Real.exp (-r) * b| ≤ 2 * Real.exp (-r) * ζ := by
  rw [hb, mul_one]
  have h1 : a = Real.exp (-r) * Real.exp (-(-Real.log a - r)) := by
    rw [← Real.exp_add]
    have : -r + -(-Real.log a - r) = Real.log a := by ring
    rw [this, Real.exp_log ha]
  have h2 : |(-(-Real.log a - r))| ≤ 1 := by rw [abs_neg]; exact hw.trans hζ
  have h3 := Real.abs_exp_sub_one_le h2
  rw [abs_neg] at h3
  rw [h1, ← mul_sub_one, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-r) * |Real.exp (-(-Real.log a - r)) - 1|
      ≤ Real.exp (-r) * (2 * |-Real.log a - r|) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ ≤ Real.exp (-r) * (2 * ζ) := by gcongr
    _ = 2 * Real.exp (-r) * ζ := by ring

/-- **Step "Testing the second row at `k = 2n`".**  On a data fiber, fix one ball of the cover,
with first coordinate `r` (`r_*` in the paper).  Let `A` be the cells charged to it: each has a
witness `t` on the section (`Ω(x(t), y) = 1`) whose first coordinate `-log Ω(x(t), y')` is
within `ζ ≤ 1` of `r`.  If the row test (8.12) fails, the proportion of these cells is at most
`(4p+4) (2 e^{-r} ζ + ∑ |φ(wᵢ)| / N) / (σ / C_b)`, `σ = κ(τ-δ) - ‖Ω‖δ`, `φ = Ω(·,y') -
e^{-r} Ω(·,y)`: "The strip estimate bounds the total fraction for this ball by
`O_τ(ζ + N⁻¹)`".

Hypotheses beyond those of `row_functional_lower`:
* `x₀`, `w` (D): the section cube `x(t) = x₀ + ∑ tᵢ wᵢ`, `t ∈ [0,1]^p` (Section 8.2, "write the
  old section in affine coordinates `x = x_*(a) + L U(a) z`").
* `hbasis` (G): "the section origin and the direction frame form a basis with bounded inverse"
  (unit vectors of `D` have coefficients of total size `≤ C_b`).
* `hA` (D): the witnesses of the charged cells, "At the witness the functional is `O(ζ)`".
* `hσ` (late visits): `δ` small compared with `τ`. -/
theorem row_test_cells_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : V →L[ℝ] V →L[ℝ] ℝ) (D S : Submodule ℝ V) (y y' u e : V) (hy : y ∈ D) (hu : u ∈ D)
    (hy' : y' = u + e) {κ τ δ : ℝ} (hκ : 0 ≤ κ) (he : ‖e‖ ≤ δ)
    (hnd : ∀ v ∈ D, ∃ x ∈ D, ‖x‖ ≤ 1 ∧ κ * Metric.infDist v (S : Set V) ≤ |Ω x v|)
    (hfail : τ ≤ Metric.infDist y' ((Submodule.span ℝ {y} ⊔ S : Submodule ℝ V) : Set V))
    {p N : ℕ} (hN : 0 < N) (x₀ : V) (w : Fin p → V) {Cb : ℝ} (hCb : 0 < Cb)
    (hbasis : ∀ x ∈ D, ‖x‖ ≤ 1 → ∃ (a₀ : ℝ) (a : Fin p → ℝ),
      x = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb)
    (hσ : 0 < κ * (τ - δ) - ‖Ω‖ * δ) {r ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ 1)
    (A : Finset (Fin p → Fin N))
    (hA : ∀ c ∈ A, ∃ t ∈ gridCell N c, Ω (x₀ + ∑ i, t i • w i) y = 1 ∧
      0 < Ω (x₀ + ∑ i, t i • w i) y' ∧ |-Real.log (Ω (x₀ + ∑ i, t i • w i) y') - r| ≤ ζ) :
    (A.card : ℝ≥0∞) / (Fintype.card (Fin p → Fin N) : ℝ≥0∞) ≤
      ENNReal.ofReal ((4 * p + 4) * (2 * Real.exp (-r) * ζ +
        (∑ i, ‖Ω (w i) y' - Real.exp (-r) * Ω (w i) y‖) / N) /
          ((κ * (τ - δ) - ‖Ω‖ * δ) / Cb)) := by
  set φ : V →L[ℝ] ℝ := Ω.flip y' - Real.exp (-r) • Ω.flip y with hφ
  have hφx : ∀ x, φ x = Ω x y' - Real.exp (-r) * Ω x y := fun x => by
    simp [hφ]
  -- a big coefficient
  obtain ⟨x, hxD, hx1, hxbig⟩ :=
    row_functional_lower Ω D S y y' u e hy hu hy' hκ he hnd hfail (Real.exp (-r))
  obtain ⟨a₀, a, hxa, hab⟩ := hbasis x hxD hx1
  have hbig := exists_big_coeff φ.toLinearMap x₀ w x a₀ a hxa hCb hab hσ
    (by rw [ContinuousLinearMap.coe_coe, hφx, Real.norm_eq_abs]; exact hxbig)
  simp only [ContinuousLinearMap.coe_coe] at hbig
  -- the affine map `t ↦ φ(x(t))`
  have haff : ∀ t : Fin p → ℝ, φ (x₀ + ∑ i, t i • w i) = φ x₀ + ∑ i, t i • φ (w i) := by
    intro t
    simp [map_sum]
  have hv : 0 ≤ 2 * Real.exp (-r) * ζ := by positivity
  have h := strip_cells_le hN (φ x₀) (fun i => φ (w i)) (div_pos hσ hCb) hv hbig A
    (fun c hc => by
      obtain ⟨t, ht, h1, h2, h3⟩ := hA c hc
      refine ⟨t, ht, ?_⟩
      rw [← haff, hφx, Real.norm_eq_abs]
      exact row_witness_le h1 h2 h3 hζ)
  simpa [hφx] using h

/-! ### Testing the graph increments -/

/-- **The reduced strict test on one chord** (two-interval estimate, normalized pencil).  At a
remaining center `x_c`, the pencil `σ ↦ 𝖡(x_c + σ y) = B₀ + σ B₁` has `‖B₀‖ ≥ κ` (the center lies
outside the linear strip: "The pencil `𝖡(x_c+sy)` has initial normalization at least a compact
multiple of `e^{-u}`").  If the transported values at the remaining points of the chord are at
most `η < κ θ` ("the preceding transported bound"), these points lie in the exceptional set of
the normalized pencil, whose length is bounded by the two-interval estimate.  The chord is
parametrized in cube units `s = h σ` (horocycle parameter `σ`), so the bound is `h δ`.

Hypotheses:
* `h2int` (Prop. 6.1 at the center, with "the threshold `e^{Λ_{k-1}R-D₁u}/2`" valid at every point
  of a small cell containing a good center, G): for all normalized affine inputs `‖v‖+‖w‖ = 1`, the
  set of `σ ∈ [-1,1]` with `‖T(σ)(v+σw)‖ < θ` has length `≤ δ`.
* `hA` (G + D): transported bound at the remaining points; `T σ` is the finite transport at
  `x_c + σ y` ("Flat identification on the chord is exactly the initial shear in that test"),
  and `𝖡` is linear. -/
theorem chord_window_le {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (T : ℝ → Λ →L[ℝ] Λ) {θ δ κ η h : ℝ} (hh : 0 < h) (hκ : 0 < κ) (hη : η < κ * θ)
    (h2int : ∀ v w : Λ, ‖v‖ + ‖w‖ = 1 →
      volume {σ : ℝ | σ ∈ Icc (-1 : ℝ) 1 ∧ ‖T σ (v + σ • w)‖ < θ} ≤ ENNReal.ofReal δ)
    (B₀ B₁ : Λ) (hB₀ : κ ≤ ‖B₀‖) (A : Set ℝ)
    (hA : ∀ s ∈ A, s ∈ Icc (-h) h → ‖T (s / h) (B₀ + (s / h) • B₁)‖ ≤ η) :
    volume {s : ℝ | s ∈ Icc (-h) h ∧ s ∈ A} ≤ ENNReal.ofReal (h * δ) := by
  set n := ‖B₀‖ + ‖B₁‖ with hn
  have hnpos : 0 < n := lt_of_lt_of_le hκ (le_add_of_le_of_nonneg hB₀ (norm_nonneg _))
  have hnorm : ‖n⁻¹ • B₀‖ + ‖n⁻¹ • B₁‖ = 1 := by
    rw [norm_smul, norm_smul, ← mul_add, Real.norm_eq_abs, abs_inv, abs_of_pos hnpos,
      inv_mul_cancel₀ hnpos.ne']
  set X := {σ : ℝ | σ ∈ Icc (-1 : ℝ) 1 ∧ ‖T σ (n⁻¹ • B₀ + σ • (n⁻¹ • B₁))‖ < θ} with hX
  have hsub : {s : ℝ | s ∈ Icc (-h) h ∧ s ∈ A} ⊆ (fun s => h⁻¹ * s) ⁻¹' X := by
    rintro s ⟨hs, hsA⟩
    have hσ : s / h ∈ Icc (-1 : ℝ) 1 := by
      constructor
      · rw [le_div_iff₀ hh]; linarith [hs.1]
      · rw [div_le_iff₀ hh]; linarith [hs.2]
    refine ⟨show h⁻¹ * s ∈ Icc (-1 : ℝ) 1 by rw [← div_eq_inv_mul]; exact hσ, ?_⟩
    show ‖T (h⁻¹ * s) (n⁻¹ • B₀ + (h⁻¹ * s) • (n⁻¹ • B₁))‖ < θ
    have hb := hA s hsA hs
    have heq : T (h⁻¹ * s) (n⁻¹ • B₀ + (h⁻¹ * s) • (n⁻¹ • B₁)) =
        n⁻¹ • T (s / h) (B₀ + (s / h) • B₁) := by
      rw [← div_eq_inv_mul, smul_comm (s / h) n⁻¹ B₁, ← smul_add, map_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnpos]
    have hη0 : 0 ≤ η := (norm_nonneg _).trans hb
    calc n⁻¹ * ‖T (s / h) (B₀ + (s / h) • B₁)‖ ≤ n⁻¹ * η :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hnpos.le)
      _ ≤ κ⁻¹ * η := mul_le_mul_of_nonneg_right
          ((inv_le_inv₀ hnpos hκ).2 (le_add_of_le_of_nonneg hB₀ (norm_nonneg _))) hη0
      _ < θ := by rw [inv_mul_lt_iff₀ hκ]; exact hη
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_preimage_mul_left (inv_ne_zero hh.ne'), inv_inv, abs_of_pos hh,
    ENNReal.ofReal_mul hh.le]
  gcongr
  exact h2int _ _ hnorm

/-- **Chords cut into boundedly many intervals** ("Slice the remaining occupied cells by chords
parallel to `y`, subdividing into boundedly many intervals of horocycle length at most one.  In
each nonempty part choose any remaining center `x_c`"): if a subset `A` of a chord of length
`m h` has, around each of its points `c`, at most `δ` of its length within distance `h`, then
its length is at most `m δ`.  No measurable choice of centers is needed. -/
theorem chord_volume_le (A : Set ℝ) {a h δ : ℝ} (hh : 0 < h) (m : ℕ)
    (hA : A ⊆ Icc a (a + m * h))
    (hc : ∀ c ∈ A, volume {s : ℝ | s ∈ Icc (-h) h ∧ c + s ∈ A} ≤ ENNReal.ofReal δ) :
    volume A ≤ m * ENNReal.ofReal δ := by
  classical
  set P : ℕ → Set ℝ := fun k => A ∩ Icc (a + k * h) (a + (k + 1) * h) with hP
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : A ⊆ {a} := fun x hx => by
      have := hA hx
      simp only [Nat.cast_zero, zero_mul, add_zero, Icc_self] at this
      exact this
    rw [Nat.cast_zero, zero_mul]
    exact (measure_mono (μ := volume) this).trans (by simp)
  have hcov : A ⊆ ⋃ k ∈ Finset.range m, P k := by
    intro x hx
    have hxI := hA hx
    set k := min (Nat.floor ((x - a) / h)) (m - 1) with hk
    have hk_lt : k < m := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm one_pos)
    refine mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk_lt, hx, ?_, ?_⟩
    · have h1 : (k : ℝ) ≤ (x - a) / h := by
        have := Nat.floor_le (div_nonneg (by linarith [hxI.1]) hh.le) (a := (x - a) / h)
        exact le_trans (by exact_mod_cast min_le_left _ _) this
      rw [le_div_iff₀ hh] at h1
      linarith
    · rcases le_total (Nat.floor ((x - a) / h)) (m - 1) with h2 | h2
      · rw [hk, min_eq_left h2]
        have h3 := Nat.lt_floor_add_one ((x - a) / h)
        rw [div_lt_iff₀ hh] at h3
        linarith
      · rw [hk, min_eq_right h2]
        have : ((m - 1 : ℕ) : ℝ) + 1 = m := by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hm.ne'), Nat.cast_one]; ring
        rw [this]
        exact hxI.2
  have hpiece : ∀ k, volume (P k) ≤ ENNReal.ofReal δ := by
    intro k
    rcases (P k).eq_empty_or_nonempty with he | ⟨c, hcP⟩
    · rw [he, measure_empty]; exact zero_le
    · refine le_trans (measure_mono (t := (fun x => x + -c) ⁻¹'
        {s : ℝ | s ∈ Icc (-h) h ∧ c + s ∈ A}) ?_) ?_
      · rintro x ⟨hxA, hx1, hx2⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · linarith [hcP.2.2]
        · linarith [hcP.2.1]
        · have : c + (x + -c) = x := by ring
          show c + (x + -c) ∈ A
          rw [this]
          exact hxA
      · rw [measure_preimage_add_right]
        exact hc c hcP.1
  calc volume A ≤ volume (⋃ k ∈ Finset.range m, P k) := measure_mono hcov
    _ ≤ ∑ k ∈ Finset.range m, volume (P k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range m, ENNReal.ofReal δ := Finset.sum_le_sum fun k _ => hpiece k
    _ = m * ENNReal.ofReal δ := by simp

/-- **Fubini over the chords** ("Fubini's theorem applies to the finite union of cells assigned
to the alternative, with the linear strip removed.  No center choice is integrated"): in chord
coordinates `(s, z)`, a measurable set inside `[a, a + m h] × Z_c` whose chord slices satisfy the
hypothesis of `chord_volume_le` has measure at most `m δ ν(Z_c)`. -/
theorem graph_volume_le {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [SFinite ν]
    (E : Set (ℝ × Z)) (hE : MeasurableSet E) {Zc : Set Z} (hZc : MeasurableSet Zc)
    {a h δ : ℝ} (hh : 0 < h) (m : ℕ) (hsub : E ⊆ Icc a (a + m * h) ×ˢ Zc)
    (hc : ∀ c z, (c, z) ∈ E →
      volume {s : ℝ | s ∈ Icc (-h) h ∧ (c + s, z) ∈ E} ≤ ENNReal.ofReal δ) :
    (volume.prod ν) E ≤ m * ENNReal.ofReal δ * ν Zc := by
  rw [Measure.prod_apply_symm hE]
  calc ∫⁻ z, volume ((fun s => (s, z)) ⁻¹' E) ∂ν
      ≤ ∫⁻ z, Zc.indicator (fun _ => (m : ℝ≥0∞) * ENNReal.ofReal δ) z ∂ν := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ Zc
        · rw [indicator_of_mem hz]
          refine chord_volume_le _ hh m (fun s hs => (hsub hs).1) fun c hcE => ?_
          exact hc c z hcE
        · rw [indicator_of_notMem hz]
          have : (fun s => (s, z)) ⁻¹' E = ∅ :=
            eq_empty_of_forall_notMem fun s hs => hz (hsub hs).2
          rw [this, measure_empty]
    _ = m * ENNReal.ofReal δ * ν Zc := by
        rw [lintegral_indicator hZc, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
          univ_inter]

/-- the affine map `t ↦ b₀ + ∑ tᵢ bᵢ` of the section cube (`𝖡(x(t))` for the linear map `𝖡`) -/
def affineCube {Λ : Type*} [AddCommGroup Λ] [Module ℝ Λ] {q : ℕ} (b₀ : Λ) (b : Fin q → Λ)
    (t : Fin q → ℝ) : Λ :=
  b₀ + ∑ i, t i • b i

/-- the remaining points of a set of cells: the cells with the linear strip `‖𝖡x‖ ≤ κ`
removed -/
noncomputable def remSet {Λ : Type*} [NormedAddCommGroup Λ] [Module ℝ Λ] {q N : ℕ}
    (A : Finset (Fin q → Fin N)) (b₀ : Λ) (b : Fin q → Λ) (κ : ℝ) : Set (Fin q → ℝ) :=
  (⋃ c ∈ A, gridCell N c) \ {t | ‖affineCube b₀ b t‖ ≤ κ}

/-- moving along the first coordinate of the cube -/
private lemma affineCube_add_single {Λ : Type*} [AddCommGroup Λ] [Module ℝ Λ] {q : ℕ} (b₀ : Λ)
    (b : Fin (q + 1) → Λ) (x : Fin (q + 1) → ℝ) (s : ℝ) :
    affineCube b₀ b (x + s • Pi.single 0 1) = affineCube b₀ b x + s • b 0 := by
  simp only [affineCube, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  rw [add_assoc]
  congr 2
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- **Step "Testing the graph increments" for one alternative, as a cell proportion.**  The
first cube coordinate runs along `y` (D: the cube is centered "in a local orthonormal frame"
of `D ∩ y^⊥ ∋ y`, chosen with first vector along `y`); a step `s` in it is the horocycle shear
`s / h`.  Let `A` be the cells assigned to one alternative.  If `‖𝖡‖ ≥ σ`
(one coefficient of `t ↦ 𝖡x(t)` has norm `≥ σ`, see `exists_big_coeff`), and at every remaining
point `x` (outside the strip `‖𝖡x‖ ≤ κ`) the two-interval estimate holds for the transports
along the chord through `x`, which are at most `η < κθ` on the pencil at the remaining points
of that chord, then the proportion of the cells is at most
`(4(p+1)+4) κ / σ + m h δ`, `m h ≥ 1`: "the proportion with `‖𝖡x‖ ≤ e^{-u}` is `O_τ(e^{-u})`
... Their length is `O(e^{-cu})`.  Fubini's theorem applies to the finite union of cells
assigned to the alternative, with the linear strip removed."

Hypotheses:
* `hbig` (D + G: "at least one of these maps has norm at least `σ_τ`", with the section basis of
  bounded inverse).
* `htest`: at each remaining point `x`, Prop. 6.1 (two-interval estimate, valid at every point of a
  small cell containing a good center) for the transports `T` along the chord through `x`, and the
  transported bound `‖T(s/h) 𝖡(x + s e₀)‖ ≤ η` at the remaining points of the chord (the estimate
  at the cell witness and continuity of the finite transport in the row: "Thus it is at most
  `c_* e^{Λ_{k-1}R-(D₁+1)u}` throughout a cell having this witness"). -/
theorem graph_test_cells_le {Λ : Type*} [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]
    {N p : ℕ} (hN : 0 < N) (b₀ : Λ) (b : Fin (p + 1) → Λ) {σ κ θ δ η h : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) (hbig : σ ≤ ‖b₀‖ ∨ ∃ i, σ ≤ ‖b i‖) (hh : 0 < h) (m : ℕ)
    (hm : 1 ≤ m * h) (hη : η < κ * θ) (A : Finset (Fin (p + 1) → Fin N))
    (htest : ∀ x ∈ remSet A b₀ b κ, ∃ T : ℝ → Λ →L[ℝ] Λ,
      (∀ v w : Λ, ‖v‖ + ‖w‖ = 1 →
        volume {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧ ‖T σ' (v + σ' • w)‖ < θ} ≤ ENNReal.ofReal δ) ∧
      ∀ s ∈ Icc (-h) h, x + s • Pi.single 0 1 ∈ remSet A b₀ b κ →
        ‖T (s / h) (affineCube b₀ b (x + s • Pi.single 0 1))‖ ≤ η) :
    (A.card : ℝ≥0∞) / (Fintype.card (Fin (p + 1) → Fin N) : ℝ≥0∞) ≤
      ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * κ / σ) + m * ENNReal.ofReal (h * δ) := by
  classical
  set U := ⋃ c ∈ A, gridCell N c with hU
  have hUm : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun c _ => measurableSet_gridCell N c
  have hcont : Continuous (affineCube b₀ b) := by
    unfold affineCube
    fun_prop
  have hRm : MeasurableSet (remSet A b₀ b κ) :=
    hUm.diff (isClosed_le (continuous_norm.comp hcont) continuous_const).measurableSet
  -- the strip
  have hstrip : volume {t : Fin (p + 1) → ℝ | t ∈ Icc (0 : Fin (p + 1) → ℝ) 1 ∧
      ‖b₀ + ∑ i, t i • b i‖ ≤ κ} ≤ ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * κ / σ) :=
    strip_measure_le b₀ b hσ hκ.le hbig
  have hUsub : U ⊆ {t : Fin (p + 1) → ℝ | t ∈ Icc (0 : Fin (p + 1) → ℝ) 1 ∧
      ‖b₀ + ∑ i, t i • b i‖ ≤ κ} ∪ remSet A b₀ b κ := by
    intro t ht
    by_cases hk : ‖affineCube b₀ b t‖ ≤ κ
    · left
      obtain ⟨c, hc, htc⟩ := mem_iUnion₂.1 ht
      exact ⟨gridCell_subset_cube hN c htc, hk⟩
    · exact Or.inr ⟨ht, hk⟩
  -- the remaining set, by Fubini over the chords
  obtain ⟨e, he⟩ : ∃ e : (Fin (p + 1) → ℝ) ≃ᵐ ℝ × (Fin p → ℝ),
      e = MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 := ⟨_, rfl⟩
  have hmp : MeasurePreserving e := by
    rw [he]
    exact volume_preserving_piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) 0
  have hsymm : ∀ c z, e.symm (c, z) = (0 : Fin (p + 1)).insertNth c z := fun c z => by
    rw [he]
    rfl
  have hshift : ∀ c s z, e.symm (c + s, z) = e.symm (c, z) + s • Pi.single 0 1 := by
    intro c s z
    rw [hsymm, hsymm]
    ext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simp [Fin.succ_ne_zero]
  have hRem : volume (remSet A b₀ b κ) ≤ m * ENNReal.ofReal (h * δ) := by
    rw [← (hmp.symm e).measure_preimage_equiv (remSet A b₀ b κ), Measure.volume_eq_prod]
    have hvol1 : volume (Icc (0 : Fin p → ℝ) 1) = 1 := by
      rw [Real.volume_Icc_pi]
      simp
    have hmain := graph_volume_le (volume : Measure (Fin p → ℝ)) (e.symm ⁻¹' remSet A b₀ b κ)
      (e.symm.measurable hRm) (Zc := Icc (0 : Fin p → ℝ) 1) measurableSet_Icc (a := 0)
      (δ := h * δ) hh m ?_ ?_
    · rw [hvol1, mul_one] at hmain
      exact hmain
    · rintro ⟨c, z⟩ hcz
      have hx : e.symm (c, z) ∈ U := hcz.1
      obtain ⟨c', -, hc'⟩ := mem_iUnion₂.1 hx
      have hcube := gridCell_subset_cube hN c' hc'
      rw [hsymm] at hcube
      refine ⟨⟨?_, ?_⟩, ⟨fun k => ?_, fun k => ?_⟩⟩
      · simpa using hcube.1 0
      · have := hcube.2 0
        simp only [Fin.insertNth_apply_same, Pi.one_apply] at this
        linarith
      · simpa using hcube.1 k.succ
      · simpa using hcube.2 k.succ
    · intro c z hcz
      have hx : e.symm (c, z) ∈ remSet A b₀ b κ := hcz
      obtain ⟨T, h2int, htr⟩ := htest _ hx
      have hB₀ : κ ≤ ‖affineCube b₀ b (e.symm (c, z))‖ := by
        have := hx.2
        simp only [mem_ofPred_eq, not_le] at this
        exact this.le
      have hw := chord_window_le T hh hκ hη h2int (affineCube b₀ b (e.symm (c, z))) (h • b 0)
        hB₀ {s | (c + s, z) ∈ e.symm ⁻¹' remSet A b₀ b κ} (fun s hs hsI => by
          have hs' : e.symm (c, z) + s • Pi.single 0 1 ∈ remSet A b₀ b κ := by
            rw [← hshift]; exact hs
          have := htr s hsI hs'
          rwa [smul_smul, div_mul_cancel₀ s hh.ne', ← affineCube_add_single])
      exact hw
  calc (A.card : ℝ≥0∞) / (Fintype.card (Fin (p + 1) → Fin N) : ℝ≥0∞)
      ≤ volume U := card_div_le_volume hN A fun c hc => subset_iUnion₂ (s := fun c _ =>
          gridCell N c) c hc
    _ ≤ volume ({t : Fin (p + 1) → ℝ | t ∈ Icc (0 : Fin (p + 1) → ℝ) 1 ∧
      ‖b₀ + ∑ i, t i • b i‖ ≤ κ} ∪ remSet A b₀ b κ) := measure_mono hUsub
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add hstrip hRem)

end RationalBilliards
