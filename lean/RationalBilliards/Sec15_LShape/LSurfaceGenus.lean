/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.ThreeSquares

/-!
# Three rectangles glued to an L with opposite sides identified: genus and angle

`Dims.surf`: the L-shape with given widths and heights, opposite sides glued by translations (tex
5656-5658: the surface `X` with only its zero marked). `Dims.isDZ`: genus two, one zero of angle
`6π`.
-/

open Set Module MeasureTheory Filter Asymptotics Topology

namespace RationalBilliards
namespace PolySystem

open Three (nx)

namespace Dims

variable (D : Dims)

/-- (D) the sides are numbered by `Fin 4` -/
noncomputable def sE (i : Fin 3) : Fin 4 ≃ {e : ℂ × ℂ // e ∈ D.surf.sides i} :=
  Equiv.ofBijective (fun j => ⟨D.s i j, D.s_mem i j⟩)
    ⟨fun _ _ h => D.s_injective i (congrArg Subtype.val h), fun e =>
      let ⟨j, hj⟩ := D.mem_sides.1 e.2; ⟨j, Subtype.ext hj⟩⟩

lemma s_succ (i : Fin 3) (j : Fin 4) : (D.s i (finRotate 4 j)).1 = (D.s i j).2 := by
  have h : ∀ j : Fin 4, finRotate 4 j = j + 1 := by decide
  rw [h]
  fin_cases j <;> rfl

theorem isPolygonal : D.surf.IsPolygonal := fun i => by
  refine ⟨⟨D.s i 0, D.s_mem i 0⟩, (D.sE i).permCongr (finRotate 4), fun e => ?_, fun e e' => ?_⟩
  · obtain ⟨j, rfl⟩ := (D.sE i).surjective e
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact D.s_succ i j
  · obtain ⟨j, rfl⟩ := (D.sE i).surjective e
    obtain ⟨j', rfl⟩ := (D.sE i).surjective e'
    have h1 : ∀ k : ℕ, ((D.sE i).permCongr (finRotate 4) ^ k) (D.sE i j) =
        D.sE i ((finRotate 4 ^ k) j) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.permCongr_apply, Equiv.symm_apply_apply,
          pow_succ', Equiv.Perm.mul_apply]
    have h2 : ∀ j j' : Fin 4, ∃ k : ℕ, (finRotate 4 ^ k) j = j' := fun j j' =>
      ⟨(j' - j).val, by revert j j'; decide⟩
    obtain ⟨k, hk⟩ := h2 j j'
    exact ⟨k, by rw [h1, hk]⟩

theorem simpleCorners : D.surf.SimpleCorners := fun i e he e' he' h => by
  obtain ⟨j, rfl⟩ := D.mem_sides.1 he
  obtain ⟨j', rfl⟩ := D.mem_sides.1 he'
  rw [D.fst_injective i h]

theorem isLinked : D.surf.IsLinked := by
  have h0 : ∀ i (j : Fin 4), Relation.ReflTransGen
      (fun a b => ∃ e ∈ D.surf.sides a, D.surf.next a e = b) i (nx i j) := fun i j =>
    .single ⟨D.s i j, D.s_mem i j, D.next_s i j⟩
  have h1 : ∀ i, Relation.ReflTransGen
      (fun a b => ∃ e ∈ D.surf.sides a, D.surf.next a e = b) i 0 := fun i => by
    fin_cases i
    exacts [.refl, h0 1 1, h0 2 0]
  have h2 : ∀ i, Relation.ReflTransGen
      (fun a b => ∃ e ∈ D.surf.sides a, D.surf.next a e = b) 0 i := fun i => by
    fin_cases i
    exacts [.refl, h0 0 1, h0 0 0]
  exact fun i j => (h1 i).trans (h2 j)

/-! ### One vertex -/

/-- (D) the corner `j` of the rectangle `i` -/
noncomputable def cn (w : Fin 3 × Fin 4) : Fin 3 × ℂ := (w.1, (D.s w.1 w.2).1)

lemma cn_injective : Function.Injective D.cn := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain rfl : i = i' := h1
  exact Prod.ext rfl (D.fst_injective i h2)

lemma rel1 (i : Fin 3) (j : Fin 4) :
    Relation.EqvGen D.surf.CornerStep (D.cn (i, j)) (D.cn (nx i j, j + 3)) := by
  refine .rel _ _ ⟨D.s i j, D.s_mem i j, Or.inl rfl, Prod.ext (D.next_s i j).symm ?_⟩
  show (D.s (nx i j) (j + 3)).1 = (D.s i j).1 + D.surf.shift i (D.s i j)
  rw [shift_s]
  fin_cases i <;> fin_cases j <;> simp [s, shd, nx, wd, hg, Complex.ext_iff]

lemma all_eqv (w : Fin 3 × Fin 4) :
    Relation.EqvGen D.surf.CornerStep (D.cn (0, 0)) (D.cn w) := by
  -- the rotation around the vertex
  let f : Fin 3 × Fin 4 → Fin 3 × Fin 4 := fun w => (nx w.1 w.2, w.2 + 3)
  have h1 : ∀ k : ℕ, Relation.EqvGen D.surf.CornerStep (D.cn (0, 0)) (D.cn (f^[k] (0, 0))) :=
    fun k => by
      induction k with
      | zero => exact .refl _
      | succ k ih => rw [Function.iterate_succ_apply']; exact .trans _ _ _ ih (D.rel1 _ _)
  have h2 : ∀ w, ∃ k : Fin 12, f^[k.val] (0, 0) = w := by decide
  obtain ⟨k, rfl⟩ := h2 w
  exact h1 k

lemma cornerSet_eq : D.surf.cornerSet = range D.cn := by
  ext v
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨j, rfl⟩ := D.mem_sides.1 he
    rcases h with h | h
    · exact ⟨(v.1, j), Prod.ext rfl h.symm⟩
    · exact ⟨(v.1, finRotate 4 j), Prod.ext rfl ((D.s_succ v.1 j).trans h.symm)⟩
  · rintro ⟨w, rfl⟩
    exact ⟨D.s w.1 w.2, D.s_mem _ _, Or.inl rfl⟩

lemma cornerClass_eq {v : Fin 3 × ℂ} (hv : v ∈ D.surf.cornerSet) :
    D.surf.cornerClass v = range D.cn := by
  refine Subset.antisymm (fun w hw => ?_) ?_
  · rw [← cornerSet_eq]
    exact cornerClass_subset_cornerSet D.surf D.isTranslationSurface hv hw
  · rw [cornerSet_eq] at hv
    obtain ⟨v, rfl⟩ := hv
    rintro _ ⟨w, rfl⟩
    exact .trans _ _ _ (.symm _ _ (D.all_eqv v)) (D.all_eqv w)

lemma ncard_vertex : (D.surf.cornerClass '' D.surf.cornerSet).ncard = 1 := by
  rw [ncard_eq_one]
  refine ⟨range D.cn, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩; exact D.cornerClass_eq hv
  · rintro _ rfl
    have h : D.cn (0, 0) ∈ D.surf.cornerSet := by rw [cornerSet_eq]; exact ⟨_, rfl⟩
    exact ⟨_, h, D.cornerClass_eq h⟩

theorem hasGenus : D.surf.HasGenus 2 := by
  unfold HasGenus
  rw [ncard_vertex]
  have h1 : Nat.card D.surf.Side = 12 := by
    rw [Nat.card_congr (Equiv.sigmaCongrRight fun i => (D.sE i).symm)]
    simp
  rw [h1]
  simp

/-! ### The angle -/

/-- the discs about the four corners of a rectangle add up to a disc -/
lemma sum_quarters (i : Fin 3) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < D.wd i) (h1' : ε < D.hg i) :
    ∑ j, (volume ((Table.rect (D.wd i) (D.hg i)).carrier ∩
      Metric.ball (D.s i j).1 ε)).toReal = Real.pi * ε ^ 2 := by
  let B : Set ℂ := Metric.ball 0 ε
  have hB : (volume B).toReal = Real.pi * ε ^ 2 := by
    rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal h0.le, mul_comm]
    rfl
  have hfin : ∀ A, volume (B ∩ A) ≠ ⊤ := fun A =>
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
  -- translate to the origin
  have htr : ∀ q : ℂ, ∀ A : Set ℂ, (∀ z : ℂ, |z.re| < D.wd i → |z.im| < D.hg i →
      (((0 < z.re + q.re ∧ z.re + q.re < D.wd i) ∧ 0 < z.im + q.im ∧ z.im + q.im < D.hg i) ↔
        z ∈ A)) →
      volume ((Table.rect (D.wd i) (D.hg i)).carrier ∩ Metric.ball q ε) = volume (B ∩ A) := by
    intro q A hA
    rw [← measure_preimage_add_right volume q]
    congr 1
    ext z
    have h2 : z + q ∈ Metric.ball q ε ↔ ‖z‖ < ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
    have h3 : z ∈ B ↔ ‖z‖ < ε := mem_ball_zero_iff
    have hA' : ‖z‖ < ε → (z + q ∈ (Table.rect (D.wd i) (D.hg i)).carrier ↔ z ∈ A) := fun hz =>
      hA z ((Complex.abs_re_le_norm z).trans_lt (hz.trans h1))
        ((Complex.abs_im_le_norm z).trans_lt (hz.trans h1'))
    show z + q ∈ (Table.rect (D.wd i) (D.hg i)).carrier ∧ z + q ∈ Metric.ball q ε ↔ z ∈ B ∧ z ∈ A
    rw [h2, h3]
    exact ⟨fun h => ⟨h.2, (hA' h.2).1 h.1⟩, fun h => ⟨(hA' h.1).2 h.2, h.1⟩⟩
  have e0 := htr (D.s i 0).1 ({z | 0 < z.re} ∩ {z | 0 < z.im}) fun z h2 h3 => by
    rw [abs_lt] at h2 h3
    show ((0 < z.re + 0 ∧ z.re + 0 < _) ∧ 0 < z.im + 0 ∧ z.im + 0 < _) ↔ 0 < z.re ∧ 0 < z.im
    exact ⟨fun h => ⟨by linarith [h.1.1], by linarith [h.2.1]⟩,
      fun h => ⟨⟨by linarith [h.1], by linarith⟩, by linarith [h.2], by linarith⟩⟩
  have e1 := htr (D.s i 1).1 ({z | z.re < 0} ∩ {z | 0 < z.im}) fun z h2 h3 => by
    rw [abs_lt] at h2 h3
    show ((0 < z.re + D.wd i ∧ z.re + D.wd i < _) ∧ 0 < z.im + 0 ∧ z.im + 0 < _) ↔
      z.re < 0 ∧ 0 < z.im
    exact ⟨fun h => ⟨by linarith [h.1.2], by linarith [h.2.1]⟩,
      fun h => ⟨⟨by linarith, by linarith [h.1]⟩, by linarith [h.2], by linarith⟩⟩
  have e2 := htr (D.s i 2).1 ({z | z.re < 0} ∩ {z | z.im < 0}) fun z h2 h3 => by
    rw [abs_lt] at h2 h3
    show ((0 < z.re + D.wd i ∧ z.re + D.wd i < _) ∧ 0 < z.im + D.hg i ∧ z.im + D.hg i < _) ↔
      z.re < 0 ∧ z.im < 0
    exact ⟨fun h => ⟨by linarith [h.1.2], by linarith [h.2.2]⟩,
      fun h => ⟨⟨by linarith, by linarith [h.1]⟩, by linarith, by linarith [h.2]⟩⟩
  have e3 := htr (D.s i 3).1 ({z | 0 < z.re} ∩ {z | z.im < 0}) fun z h2 h3 => by
    rw [abs_lt] at h2 h3
    show ((0 < z.re + 0 ∧ z.re + 0 < _) ∧ 0 < z.im + D.hg i ∧ z.im + D.hg i < _) ↔
      0 < z.re ∧ z.im < 0
    exact ⟨fun h => ⟨by linarith [h.1.1], by linarith [h.2.2]⟩,
      fun h => ⟨⟨by linarith [h.1], by linarith⟩, by linarith, by linarith [h.2]⟩⟩
  rw [Fin.sum_univ_four, e0, e1, e2, e3, ← hB,
    Three.volume_split Complex.measurable_re Three.null_re B,
    Three.volume_split Complex.measurable_im Three.null_im (B ∩ {z | 0 < z.re}),
    Three.volume_split Complex.measurable_im Three.null_im (B ∩ {z | z.re < 0})]
  simp only [inter_assoc]
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hfin _, hfin _⟩)
    (ENNReal.add_ne_top.2 ⟨hfin _, hfin _⟩), ENNReal.toReal_add (hfin _) (hfin _),
    ENNReal.toReal_add (hfin _) (hfin _)]
  ring

/-- **genus two, one double zero, no other marked point** (tex 5656–5658, 6223–6224) -/
theorem isDZ : D.surf.IsDZ 2 where
  surf := D.isTranslationSurface
  polygonal := D.isPolygonal
  simple := D.simpleCorners
  linked := D.isLinked
  convex i := ((convex_Ioo (0 : ℝ) (D.wd i)).linear_preimage Complex.reLm).inter
    ((convex_Ioo (0 : ℝ) (D.hg i)).linear_preimage Complex.imLm)
  marked _ := rfl
  genus := D.hasGenus
  zeros := D.ncard_vertex
  angle v hv := by
    refine ⟨min (min D.a₀ D.a₁) (min D.b₀ D.b₁),
      lt_min (lt_min D.ha₀ D.ha₁) (lt_min D.hb₀ D.hb₁), fun ε h0 h1 => ?_⟩
    rw [lt_min_iff, lt_min_iff, lt_min_iff] at h1
    rw [D.cornerClass_eq hv, finsum_mem_range D.cn_injective, finsum_eq_sum_of_fintype,
      Fintype.sum_prod_type]
    show ∑ i : Fin 3, ∑ j, (volume ((Table.rect (D.wd i) (D.hg i)).carrier ∩
      Metric.ball (D.s i j).1 ε)).toReal = _
    rw [Finset.sum_congr rfl fun i _ => D.sum_quarters i h0
      (by fin_cases i; exacts [h1.1.1, h1.1.2, h1.1.1])
      (by fin_cases i; exacts [h1.2.1, h1.2.1, h1.2.2])]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring

lemma area_surf : D.surf.area = D.a₀ * D.b₀ + D.a₁ * D.b₀ + D.a₀ * D.b₁ := by
  have h : ∀ i, (volume (D.surf.piece i)).toReal = D.wd i * D.hg i := fun i => by
    show (volume (Ioo 0 (D.wd i) ×ℂ Ioo 0 (D.hg i))).toReal = _
    have h1 : Ioo 0 (D.wd i) ×ℂ Ioo 0 (D.hg i) =
        Complex.measurableEquivRealProd ⁻¹' (Ioo 0 (D.wd i) ×ˢ Ioo 0 (D.hg i)) := rfl
    rw [h1, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ENNReal.toReal_mul, sub_zero, sub_zero, ENNReal.toReal_ofReal (D.wd_pos i).le,
      ENNReal.toReal_ofReal (D.hg_pos i).le]
  unfold area
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun i _ => h i, Fin.sum_univ_three]
  rfl

end Dims
end PolySystem
end RationalBilliards
