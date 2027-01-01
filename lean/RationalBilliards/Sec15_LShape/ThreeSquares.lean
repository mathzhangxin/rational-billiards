/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec15_LShape.Scaling
import RationalBilliards.Sec15_LShape.LSurface

/-!
# Three squares glued to an L

Three unit squares, one in the corner, one to its right, one above it, with the remaining sides
glued by horizontal and vertical translations, form a surface of genus two with one double zero
(`Three.isDZ_three`): the twelve corners form one vertex, of angle `6π`. Paper: tex 440–442.
-/

open Set Module MeasureTheory

namespace RationalBilliards
namespace PolySystem
namespace Three

/-- (D) the sides of the unit square: bottom, right, top, left -/
noncomputable def s : Fin 4 → ℂ × ℂ :=
  ![(⟨0, 0⟩, ⟨1, 0⟩), (⟨1, 0⟩, ⟨1, 1⟩), (⟨1, 1⟩, ⟨0, 1⟩), (⟨0, 1⟩, ⟨0, 0⟩)]

/-- (D) the shifts -/
noncomputable def shd : Fin 4 → ℂ := ![⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩]

lemma s_injective : Function.Injective s := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [s, Complex.ext_iff] at h ⊢

lemma fst_injective : Function.Injective fun j => (s j).1 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [s, Complex.ext_iff] at h ⊢

lemma mem_sides {e : ℂ × ℂ} : e ∈ (Table.rect 1 1).sides ↔ ∃ j, s j = e := by
  simp only [Table.rect, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp [s]

/-- (D) the index of a side -/
noncomputable def idx : ℂ × ℂ → Fin 4 := Function.invFun s

@[simp] lemma idx_s (j : Fin 4) : idx (s j) = j := Function.leftInverse_invFun s_injective j

/-- (D) **three squares glued to an L** -/
noncomputable def three : PolySystem (Fin 3) where
  piece _ := (Table.rect 1 1).carrier
  sides _ := (Table.rect 1 1).sides
  marked _ := ∅
  next i e := nx i (idx e)
  lin _ _ := LinearIsometryEquiv.refl ℝ ℂ
  shift _ e := shd (idx e)

lemma s_mem (i : Fin 3) (j : Fin 4) : s j ∈ three.sides i := mem_sides.2 ⟨j, rfl⟩

lemma glue_s (i : Fin 3) (j : Fin 4) : three.glue i (s j) = s (j + 2) := by
  show ((s j).2 + shd (idx (s j)), (s j).1 + shd (idx (s j))) = _
  rw [idx_s]
  fin_cases j <;> simp [s, shd, Prod.ext_iff, Complex.ext_iff]

theorem isTranslationSurface_three : three.IsTranslationSurface where
  wellFormed :=
    have h := (Table.rect_isPolygonalDomain 1 1 one_pos one_pos).billiard_wellFormed
    { isOpen := fun _ => h.isOpen ()
      isBounded := fun _ => h.isBounded ()
      frontier_eq := fun _ => h.frontier_eq ()
      side_ne := fun _ => h.side_ne ()
      sides_disjoint := fun _ => h.sides_disjoint ()
      marked_subset := fun _ => h.marked_subset () }
  leftOriented _ := Table.rect_leftOriented 1 1 one_pos one_pos
  lin_eq _ _ _ := rfl
  glued_mem i e he := by
    obtain ⟨j, rfl⟩ := mem_sides.1 he
    show three.glue i (s j) ∈ _
    rw [glue_s]; exact s_mem _ _
  next_next i e he := by
    obtain ⟨j, rfl⟩ := mem_sides.1 he
    show three.next (three.next i (s j)) (three.glue i (s j)) = i
    rw [glue_s]
    show nx (nx i (idx (s j))) (idx (s (j + 2))) = i
    rw [idx_s, idx_s]
    exact (by decide : ∀ (i : Fin 3) (j : Fin 4), nx (nx i j) (j + 2) = i) i j
  shift_glued i e he := by
    obtain ⟨j, rfl⟩ := mem_sides.1 he
    show three.shift (three.next i (s j)) (three.glue i (s j)) = -three.shift i (s j)
    rw [glue_s]
    show shd (idx (s (j + 2))) = -shd (idx (s j))
    rw [idx_s, idx_s]
    fin_cases j <;> simp [shd, Complex.ext_iff]

/-- (D) the sides are numbered by `Fin 4` -/
noncomputable def sE (i : Fin 3) : Fin 4 ≃ {e : ℂ × ℂ // e ∈ three.sides i} :=
  Equiv.ofBijective (fun j => ⟨s j, s_mem i j⟩)
    ⟨fun _ _ h => s_injective (congrArg Subtype.val h), fun e =>
      let ⟨j, hj⟩ := mem_sides.1 e.2; ⟨j, Subtype.ext hj⟩⟩

lemma s_succ (j : Fin 4) : (s (finRotate 4 j)).1 = (s j).2 := by
  have h : ∀ j : Fin 4, finRotate 4 j = j + 1 := by decide
  rw [h]
  fin_cases j <;> simp [s]

theorem isPolygonal_three : three.IsPolygonal := fun i => by
  refine ⟨⟨s 0, s_mem i 0⟩, (sE i).permCongr (finRotate 4), fun e => ?_, fun e e' => ?_⟩
  · obtain ⟨j, rfl⟩ := (sE i).surjective e
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact s_succ j
  · obtain ⟨j, rfl⟩ := (sE i).surjective e
    obtain ⟨j', rfl⟩ := (sE i).surjective e'
    have h1 : ∀ k : ℕ, ((sE i).permCongr (finRotate 4) ^ k) (sE i j) =
        sE i ((finRotate 4 ^ k) j) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.permCongr_apply, Equiv.symm_apply_apply,
          pow_succ', Equiv.Perm.mul_apply]
    have h2 : ∀ j j' : Fin 4, ∃ k : ℕ, (finRotate 4 ^ k) j = j' := fun j j' =>
      ⟨(j' - j).val, by revert j j'; decide⟩
    obtain ⟨k, hk⟩ := h2 j j'
    exact ⟨k, by rw [h1, hk]⟩

theorem simpleCorners_three : three.SimpleCorners := fun i e he e' he' h => by
  obtain ⟨j, rfl⟩ := mem_sides.1 he
  obtain ⟨j', rfl⟩ := mem_sides.1 he'
  rw [fst_injective h]

theorem isLinked_three : three.IsLinked := by
  have h0 : ∀ i (j : Fin 4), Relation.ReflTransGen
      (fun a b => ∃ e ∈ three.sides a, three.next a e = b) i (nx i j) := fun i j =>
    .single ⟨s j, s_mem i j, by show nx i (idx (s j)) = _; rw [idx_s]⟩
  have h1 : ∀ i, Relation.ReflTransGen
      (fun a b => ∃ e ∈ three.sides a, three.next a e = b) i 0 := fun i => by
    fin_cases i
    exacts [.refl, h0 1 1, h0 2 0]
  have h2 : ∀ i, Relation.ReflTransGen
      (fun a b => ∃ e ∈ three.sides a, three.next a e = b) 0 i := fun i => by
    fin_cases i
    exacts [.refl, h0 0 1, h0 0 0]
  exact fun i j => (h1 i).trans (h2 j)

/-! ### One vertex -/

/-- (D) the corner `j` of the square `i` -/
noncomputable def cn (w : Fin 3 × Fin 4) : Fin 3 × ℂ := (w.1, (s w.2).1)

lemma cn_injective : Function.Injective cn := fun v w h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext h1 (fst_injective h2)

lemma rel1 (i : Fin 3) (j : Fin 4) :
    Relation.EqvGen three.CornerStep (cn (i, j)) (cn (nx i j, j + 3)) := by
  refine .rel _ _ ⟨s j, s_mem i j, Or.inl rfl, Prod.ext ?_ ?_⟩
  · show nx i j = nx i (idx (s j)); rw [idx_s]
  · show (s (j + 3)).1 = (s j).1 + shd (idx (s j))
    rw [idx_s]
    fin_cases j <;> simp [s, shd, Complex.ext_iff]

lemma all_eqv (w : Fin 3 × Fin 4) : Relation.EqvGen three.CornerStep (cn (0, 0)) (cn w) := by
  -- the rotation around the vertex
  let f : Fin 3 × Fin 4 → Fin 3 × Fin 4 := fun w => (nx w.1 w.2, w.2 + 3)
  have h1 : ∀ k : ℕ, Relation.EqvGen three.CornerStep (cn (0, 0)) (cn (f^[k] (0, 0))) := fun k => by
    induction k with
    | zero => exact .refl _
    | succ k ih => rw [Function.iterate_succ_apply']; exact .trans _ _ _ ih (rel1 _ _)
  have h2 : ∀ w, ∃ k : Fin 12, f^[k.val] (0, 0) = w := by decide
  obtain ⟨k, rfl⟩ := h2 w
  exact h1 k

lemma cornerSet_three : three.cornerSet = range cn := by
  ext v
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨j, rfl⟩ := mem_sides.1 he
    rcases h with h | h
    · exact ⟨(v.1, j), Prod.ext rfl h.symm⟩
    · exact ⟨(v.1, finRotate 4 j), Prod.ext rfl ((s_succ j).trans h.symm)⟩
  · rintro ⟨w, rfl⟩
    exact ⟨s w.2, s_mem _ _, Or.inl rfl⟩

lemma cornerClass_three {v : Fin 3 × ℂ} (hv : v ∈ three.cornerSet) :
    three.cornerClass v = range cn := by
  refine Subset.antisymm (fun w hw => ?_) ?_
  · rw [← cornerSet_three]
    exact cornerClass_subset_cornerSet three isTranslationSurface_three hv hw
  · rw [cornerSet_three] at hv
    obtain ⟨v, rfl⟩ := hv
    rintro _ ⟨w, rfl⟩
    exact .trans _ _ _ (.symm _ _ (all_eqv v)) (all_eqv w)

lemma ncard_three : (three.cornerClass '' three.cornerSet).ncard = 1 := by
  rw [ncard_eq_one]
  refine ⟨range cn, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩; exact cornerClass_three hv
  · rintro _ rfl
    have h : cn (0, 0) ∈ three.cornerSet := by rw [cornerSet_three]; exact ⟨_, rfl⟩
    exact ⟨_, h, cornerClass_three h⟩

theorem hasGenus_three : three.HasGenus 2 := by
  unfold HasGenus
  rw [ncard_three]
  have h1 : Nat.card three.Side = 12 := by
    rw [Nat.card_congr (Equiv.sigmaCongrRight fun i => (sE i).symm)]
    simp
  rw [h1]
  simp

/-! ### The angle -/

lemma null_re : volume {z : ℂ | z.re = 0} = 0 := by
  have h := Measure.addHaar_submodule (volume : Measure ℂ) (LinearMap.ker Complex.reLm)
    (fun h => by
      have : (1 : ℂ) ∈ LinearMap.ker Complex.reLm := h ▸ Submodule.mem_top
      simp at this)
  exact h

lemma null_im : volume {z : ℂ | z.im = 0} = 0 := by
  have h := Measure.addHaar_submodule (volume : Measure ℂ) (LinearMap.ker Complex.imLm)
    (fun h => by
      have : Complex.I ∈ LinearMap.ker Complex.imLm := h ▸ Submodule.mem_top
      simp at this)
  exact h

/-- a set is cut in two by a function with null zero set -/
lemma volume_split {φ : ℂ → ℝ} (hφ : Measurable φ) (h0 : volume {z | φ z = 0} = 0) (C : Set ℂ) :
    volume C = volume (C ∩ {z | 0 < φ z}) + volume (C ∩ {z | φ z < 0}) := by
  rw [← measure_inter_add_sdiff C
    (measurableSet_lt measurable_const hφ : MeasurableSet {z | 0 < φ z})]
  congr 1
  apply le_antisymm
  · have h1 : C \ {z | 0 < φ z} ⊆ C ∩ {z | φ z < 0} ∪ {z | φ z = 0} := fun z hz => by
      have h2 : ¬ 0 < φ z := hz.2
      rcases lt_or_eq_of_le (not_lt.1 h2) with h | h
      · exact Or.inl ⟨hz.1, h⟩
      · exact Or.inr h
    calc _ ≤ _ := measure_mono h1
      _ ≤ _ := measure_union_le _ _
      _ = _ := by rw [h0, add_zero]
  · refine measure_mono fun z hz => ⟨hz.1, ?_⟩
    have h2 : φ z < 0 := hz.2
    exact fun h3 : 0 < φ z => absurd h3 h2.not_gt

/-- the discs about the four corners of the square add up to a disc -/
lemma sum_quarters {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∑ j, (volume ((Table.rect 1 1).carrier ∩ Metric.ball (s j).1 ε)).toReal = Real.pi * ε ^ 2 := by
  let B : Set ℂ := Metric.ball 0 ε
  have hB : (volume B).toReal = Real.pi * ε ^ 2 := by
    rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal h0.le, mul_comm]
    rfl
  have hfin : ∀ A, volume (B ∩ A) ≠ ⊤ := fun A =>
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)
  -- translate to the origin
  have htr : ∀ q : ℂ, ∀ A : Set ℂ, (∀ z, |z.re| < 1 → |z.im| < 1 →
      (((0 < z.re + q.re ∧ z.re + q.re < 1) ∧ 0 < z.im + q.im ∧ z.im + q.im < 1) ↔ z ∈ A)) →
      volume ((Table.rect 1 1).carrier ∩ Metric.ball q ε) = volume (B ∩ A) := by
    intro q A hA
    rw [← measure_preimage_add_right volume q]
    congr 1
    ext z
    have h2 : z + q ∈ Metric.ball q ε ↔ ‖z‖ < ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
    have h3 : z ∈ B ↔ ‖z‖ < ε := mem_ball_zero_iff
    have hA' : ‖z‖ < ε → (z + q ∈ (Table.rect 1 1).carrier ↔ z ∈ A) := fun hz =>
      hA z ((Complex.abs_re_le_norm z).trans_lt (hz.trans h1))
        ((Complex.abs_im_le_norm z).trans_lt (hz.trans h1))
    show z + q ∈ (Table.rect 1 1).carrier ∧ z + q ∈ Metric.ball q ε ↔ z ∈ B ∧ z ∈ A
    rw [h2, h3]
    exact ⟨fun h => ⟨h.2, (hA' h.2).1 h.1⟩, fun h => ⟨(hA' h.1).2 h.2, h.1⟩⟩
  have e0 := htr (s 0).1 ({z | 0 < z.re} ∩ {z | 0 < z.im}) fun z h2 h3 => by
    rw [abs_lt] at h2 h3
    show _ ↔ 0 < z.re ∧ 0 < z.im
    simp only [s, Matrix.cons_val_zero]
    exact ⟨fun h => ⟨by linarith [h.1.1], by linarith [h.2.1]⟩,
      fun h => ⟨⟨by linarith [h.1], by linarith⟩, by linarith [h.2], by linarith⟩⟩
  have e1 := htr (s 1).1 ({z | z.re < 0} ∩ {z | 0 < z.im}) fun z h2 h3 => by
    rw [abs_lt] at h2 h3
    show _ ↔ z.re < 0 ∧ 0 < z.im
    simp only [s, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ⟨fun h => ⟨by linarith [h.1.2], by linarith [h.2.1]⟩,
      fun h => ⟨⟨by linarith, by linarith [h.1]⟩, by linarith [h.2], by linarith⟩⟩
  have e2 := htr (s 2).1 ({z | z.re < 0} ∩ {z | z.im < 0}) fun z h2 h3 => by
    rw [abs_lt] at h2 h3
    show _ ↔ z.re < 0 ∧ z.im < 0
    simp only [s, Matrix.cons_val]
    exact ⟨fun h => ⟨by linarith [h.1.2], by linarith [h.2.2]⟩,
      fun h => ⟨⟨by linarith, by linarith [h.1]⟩, by linarith, by linarith [h.2]⟩⟩
  have e3 := htr (s 3).1 ({z | 0 < z.re} ∩ {z | z.im < 0}) fun z h2 h3 => by
    rw [abs_lt] at h2 h3
    show _ ↔ 0 < z.re ∧ z.im < 0
    simp only [s, Matrix.cons_val]
    exact ⟨fun h => ⟨by linarith [h.1.1], by linarith [h.2.2]⟩,
      fun h => ⟨⟨by linarith [h.1], by linarith⟩, by linarith, by linarith [h.2]⟩⟩
  rw [Fin.sum_univ_four, e0, e1, e2, e3, ← hB, volume_split Complex.measurable_re null_re B,
    volume_split Complex.measurable_im null_im (B ∩ {z | 0 < z.re}),
    volume_split Complex.measurable_im null_im (B ∩ {z | z.re < 0})]
  simp only [inter_assoc]
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hfin _, hfin _⟩)
    (ENNReal.add_ne_top.2 ⟨hfin _, hfin _⟩), ENNReal.toReal_add (hfin _) (hfin _),
    ENNReal.toReal_add (hfin _) (hfin _)]
  ring

/-- **three squares glued to an L are a surface of genus two with one double zero** -/
theorem isDZ_three : three.IsDZ 2 where
  surf := isTranslationSurface_three
  polygonal := isPolygonal_three
  simple := simpleCorners_three
  linked := isLinked_three
  convex _ := ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reLm).inter
    ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imLm)
  marked _ := rfl
  genus := hasGenus_three
  zeros := ncard_three
  angle v hv := by
    refine ⟨1, one_pos, fun ε h0 h1 => ?_⟩
    rw [cornerClass_three hv, finsum_mem_range cn_injective, finsum_eq_sum_of_fintype,
      Fintype.sum_prod_type]
    show ∑ _i : Fin 3, ∑ j,
      (volume ((Table.rect 1 1).carrier ∩ Metric.ball (s j).1 ε)).toReal = _
    rw [sum_quarters h0 h1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring

lemma area_three : 0 < three.area := by
  unfold area
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  have hW := isTranslationSurface_three.wellFormed
  exact ENNReal.toReal_pos ((hW.isOpen i).measure_pos volume
    (isPolygonal_three.piece_nonempty isTranslationSurface_three i)).ne'
    (hW.isBounded i).measure_lt_top.ne

end Three

/-- surfaces with `n` double zeros in genus `n + 1` -/
theorem exists_isDZ (n : ℕ) (hn : 1 ≤ n) :
    ∃ (ι : Type) (_ : Finite ι) (S : PolySystem ι), S.IsDZ (n + 1) ∧ 0 < S.area := by
  induction n using induction_on_primes with
  | zero => omega
  | one => exact ⟨_, inferInstance, _, Three.isDZ_three, Three.area_three⟩
  | prime_mul p a hp ih =>
    have ha : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    obtain ⟨ι, _, S, h1, h2⟩ := ih ha
    have : Fact p.Prime := ⟨hp⟩
    have : Nonempty ι := by
      by_contra he
      rw [not_nonempty_iff] at he
      unfold area at h2
      rw [finsum_of_isEmpty] at h2
      exact lt_irrefl _ h2
    obtain ⟨j⟩ := nonempty_class (p := p) h1.surf h1.polygonal h1.linked (by omega) h1.genus
    refine ⟨ι × ZMod p, inferInstance, _, h1.cover j.2.1 j.2.2, ?_⟩
    rw [area_cover]
    exact mul_pos (by exact_mod_cast hp.pos) h2

end PolySystem
end RationalBilliards
