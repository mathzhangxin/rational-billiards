/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi

/-!
# Packing disjoint disks along a chain: the diameter bound of Lemma 5.2

Paper, proof of Lemma 5.2 (tex 1661–1671): "There are disjoint embedded cone disks of radius
`10 r_Z` at the zeros, and embedded flat disks of radius `r_Z` at distance at least `2 r_Z` from
them. … Packing disjoint small disks along a minimizing geodesic bounds the diameter by
`O(r_Z^{-1})`."

Proved here, for any length `ℓ` (symmetric, with the triangle inequality and open balls) on a
connected space of total area at most one: if every point at distance at least `2 r` from the
marked points is the centre of a set of area at least `c r²` inside the ball of radius `r`, then two
marked points have distance at most `6 r (1 / (c r²) + m)`.  Instead of a minimizing geodesic, a
maximal family of disjoint disks is used: the balls of radius `3 r` around their centres and around
the marked points cover the space, their overlap graph is connected, and a path of this graph visits
every ball at most once.  So no geodesics (existence, uniqueness) are needed.

* `exists_maximal_disjoint`, `exists_chain`, `dist_le_of_disks`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace RationalBilliards
namespace Sat12Com

/-- **a maximal family of disjoint disks is finite**, with the area bound for the number of disks -/
theorem exists_maximal_disjoint {Y : Type*} [MeasurableSpace Y] (vol : Measure Y)
    (hv : vol univ ≤ 1) (T : Set Y) (D : Y → Set Y) (hDm : ∀ y ∈ T, MeasurableSet (D y))
    {a : ℝ≥0∞} (ha : a ≠ 0) (hDa : ∀ y ∈ T, a ≤ vol (D y)) :
    ∃ E : Finset Y, (E : Set Y) ⊆ T ∧ (E.card : ℝ≥0∞) * a ≤ 1 ∧
      ∀ y ∈ T, ∃ e ∈ E, ¬ Disjoint (D e) (D y) := by
  classical
  have hne : ∀ y ∈ T, (D y).Nonempty := fun y hy => by
    refine nonempty_of_measure_ne_zero (μ := vol) fun h => ha ?_
    exact le_antisymm (h ▸ hDa y hy) bot_le
  -- the area bound for a disjoint family
  have hcard : ∀ E : Finset Y, (E : Set Y) ⊆ T → (E : Set Y).PairwiseDisjoint D →
      (E.card : ℝ≥0∞) * a ≤ 1 := fun E hE hd => by
    calc (E.card : ℝ≥0∞) * a = ∑ _e ∈ E, a := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ E, vol (D e) := Finset.sum_le_sum fun e he => hDa e (hE he)
      _ = vol (⋃ e ∈ E, D e) := (measure_biUnion_finset hd fun e he => hDm e (hE he)).symm
      _ ≤ 1 := (measure_mono (subset_univ _)).trans hv
  -- a family of the largest number
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt ha ENNReal.one_ne_top
  let Pn : ℕ → Prop := fun k => ∃ E : Finset Y, (E : Set Y) ⊆ T ∧ (E : Set Y).PairwiseDisjoint D ∧
    E.card = k
  have hb : ∀ k, Pn k → k ≤ n := by
    rintro k ⟨E, h1, h2, rfl⟩
    by_contra h
    have h3 : (n : ℝ≥0∞) * a ≤ (E.card : ℝ≥0∞) * a := by
      gcongr
      exact_mod_cast (not_le.1 h).le
    exact absurd (hn.trans_le (h3.trans (hcard E h1 h2))) (lt_irrefl _)
  have h0 : Pn 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨E, hE, hd, hEc⟩ := Nat.findGreatest_spec (P := Pn) (Nat.zero_le n) h0
  refine ⟨E, hE, hcard E hE hd, fun y hy => ?_⟩
  by_contra hcon
  push Not at hcon
  have hyE : y ∉ E := fun h => by
    have := hcon y h
    rw [disjoint_self] at this
    exact (hne y hy).ne_empty this
  have h1 : Pn (E.card + 1) := by
    refine ⟨insert y E, ?_, ?_, Finset.card_insert_of_notMem hyE⟩
    · rw [Finset.coe_insert]; exact insert_subset hy hE
    · rw [Finset.coe_insert]
      exact hd.insert fun e he _ => (hcon e he).symm
  have h2 := Nat.le_findGreatest (hb _ h1) h1
  omega

/-- **a chain through a finite open cover of a connected space**: two of the sets are joined by a
chain of overlapping sets that uses every set at most once (the sets reached from `i` grow one at a
time, until they are all) -/
theorem exists_chain {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] {ι : Type*} [Fintype ι]
    (U : ι → Set Y) (hU : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) (hcov : ⋃ i, U i = univ)
    (d : ι → ι → ℝ≥0∞) {s : ℝ≥0∞} (hd0 : ∀ i, d i i = 0) (htri : ∀ i j k, d i k ≤ d i j + d j k)
    (hs : ∀ i j, (U i ∩ U j).Nonempty → d i j ≤ s) (i j : ι) : d i j ≤ Fintype.card ι * s := by
  classical
  have key : ∀ k : ℕ, ∃ F : Finset ι, i ∈ F ∧ (∀ j ∈ F, d i j ≤ F.card * s) ∧
      (F = Finset.univ ∨ k ≤ F.card) := by
    intro k
    induction k with
    | zero => exact ⟨{i}, by simp, by simp [hd0], Or.inr (Nat.zero_le _)⟩
    | succ k ih =>
      obtain ⟨F, hi, hF, h⟩ := ih
      by_cases hu : F = Finset.univ
      · exact ⟨F, hi, hF, Or.inl hu⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j₀, j₀ ∉ F := by
        by_contra hcon
        push Not at hcon
        exact hu (Finset.eq_univ_iff_forall.2 hcon)
      set A : Set Y := ⋃ k ∈ {k | k ∈ F}, U k with hA
      set B : Set Y := ⋃ k ∈ {k | k ∉ F}, U k with hB
      have hAB : univ ⊆ A ∪ B := fun y _ => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov ▸ mem_univ y)
        by_cases h : k ∈ F
        · exact Or.inl (mem_biUnion h hk)
        · exact Or.inr (mem_biUnion h hk)
      obtain ⟨yi, hyi⟩ := hne i
      obtain ⟨yj, hyj⟩ := hne j₀
      obtain ⟨y, -, hyA, hyB⟩ := isPreconnected_univ A B (isOpen_biUnion fun k _ => hU k)
        (isOpen_biUnion fun k _ => hU k) hAB ⟨yi, mem_univ _, mem_biUnion hi hyi⟩
        ⟨yj, mem_univ _, mem_biUnion hj₀ hyj⟩
      obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 hyA
      obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 hyB
      have hl' : l ∉ F := hl
      have hc : (insert l F).card = F.card + 1 := Finset.card_insert_of_notMem hl'
      have hle : (F.card : ℝ≥0∞) * s ≤ ((insert l F).card : ℝ≥0∞) * s := by
        rw [hc]; gcongr; simp
      refine ⟨insert l F, Finset.mem_insert_of_mem hi, fun j hj => ?_, Or.inr ?_⟩
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · refine (htri i a j).trans ((add_le_add (hF a ha) (hs a j ⟨y, hya, hyl⟩)).trans ?_)
          rw [hc]
          push_cast
          rw [add_mul, one_mul]
        · exact (hF j hj).trans hle
      · rw [hc]
        exact Nat.succ_le_succ (h.resolve_left hu)
  obtain ⟨F, -, hF, h⟩ := key (Fintype.card ι)
  have hu : F = Finset.univ := h.elim id fun h => Finset.eq_univ_of_card _
    (le_antisymm (Finset.card_le_univ F) h)
  have := hF j (hu ▸ Finset.mem_univ j)
  rwa [hu, Finset.card_univ] at this

/-- **The diameter bound of Lemma 5.2** (tex 1668–1671).  `ℓ` is the flat distance, `z` the zeros,
`vol` the flat area; `hD` is the statement on embedded flat disks at the points at distance at
least `2 r` from the zeros -/
theorem dist_le_of_disks {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] [MeasurableSpace Y]
    (vol : Measure Y) (hv : vol univ ≤ 1) {m : ℕ} (z : Fin m → Y) (ℓ : Y → Y → ℝ≥0∞)
    (h0 : ∀ y, ℓ y y = 0) (hsymm : ∀ y y', ℓ y y' = ℓ y' y)
    (htri : ∀ y y' y'', ℓ y y'' ≤ ℓ y y' + ℓ y' y'') (hopen : ∀ y s, IsOpen {y' | ℓ y y' < s})
    {r a : ℝ≥0∞} (hr : r ≠ 0) (hrt : r ≠ ⊤) (ha : a ≠ 0) (hat : a ≠ ⊤)
    (hD : ∀ y, (∀ i, 2 * r ≤ ℓ (z i) y) → ∃ D : Set Y, MeasurableSet D ∧ D ⊆ {y' | ℓ y y' < r} ∧
      a ≤ vol D) (i j : Fin m) : ℓ (z i) (z j) ≤ (a⁻¹ + m) * (6 * r) := by
  classical
  let T : Set Y := {y | ∀ i, 2 * r ≤ ℓ (z i) y}
  choose! D hDm hDs hDa using hD
  obtain ⟨E, hE, hEc, hEm⟩ := exists_maximal_disjoint vol hv T D hDm ha hDa
  let c : E ⊕ Fin m → Y := Sum.elim (fun e => e.1) z
  have h3 : (0 : ℝ≥0∞) < 3 * r := ENNReal.mul_pos (by norm_num) hr
  have h23 : 2 * r < 3 * r := (ENNReal.mul_lt_mul_iff_left hr hrt).2 (by norm_num)
  have key := exists_chain (fun k => {y | ℓ (c k) y < 3 * r}) (fun k => hopen _ _)
    (fun k => ⟨c k, by show ℓ (c k) (c k) < _; rw [h0]; exact h3⟩) ?_ (fun k l => ℓ (c k) (c l))
    (s := 6 * r) (fun k => h0 _) (fun _ _ _ => htri _ _ _) ?_ (Sum.inr i) (Sum.inr j)
  · refine key.trans ?_
    gcongr
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    push_cast
    gcongr
    rw [← ENNReal.div_eq_inv_mul.trans (mul_one _)]
    exact (ENNReal.le_div_iff_mul_le (Or.inl ha) (Or.inl hat)).2 hEc
  · refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ T
    · obtain ⟨e, he, hed⟩ := hEm y hy
      obtain ⟨w, hw1, hw2⟩ := not_disjoint_iff.1 hed
      refine mem_iUnion.2 ⟨Sum.inl ⟨e, he⟩, ?_⟩
      show ℓ e y < 3 * r
      have e1 : ℓ e w < r := hDs e (hE he) hw1
      have e2 : ℓ y w < r := hDs y hy hw2
      calc ℓ e y ≤ ℓ e w + ℓ w y := htri _ _ _
        _ < r + r := ENNReal.add_lt_add e1 (hsymm w y ▸ e2)
        _ = 2 * r := (two_mul r).symm
        _ < 3 * r := h23
    · simp only [T, mem_ofPred_eq, not_forall, not_le] at hy
      obtain ⟨k, hk⟩ := hy
      exact mem_iUnion.2 ⟨Sum.inr k, hk.trans h23⟩
  · rintro k l ⟨y, hy1, hy2⟩
    calc ℓ (c k) (c l) ≤ ℓ (c k) y + ℓ y (c l) := htri _ _ _
      _ ≤ 3 * r + 3 * r := add_le_add (le_of_lt hy1) (hsymm y (c l) ▸ le_of_lt hy2)
      _ = 6 * r := by rw [← add_mul]; norm_num

end Sat12Com
end RationalBilliards
