/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.PatchCharts

/-!
# Lemma 8.2 on a patch: the history of a visit

The history of a visit up to a cutoff (`recP`, tex 2989–2992); the depth difference and the label
are revealed at a hit (`measurableSet_dataOf_recP`, tex 2994–3002); "the trajectory … is determined
by transport to time zero" (tex 2905–2906). `firstRowOfFlat` is the first-row estimate of the
patch.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

namespace RationalBilliards
namespace Sat8Depth

open StratumDisc StratumSkel PatchCharts DiscreteLoss

section Hist

variable {X 𝒜p Xs 𝒜 : Type} [mX : MeasurableSpace X] [MeasurableSpace 𝒜p] [Nonempty 𝒜p]
  [MeasurableSpace Xs] [MeasurableSpace 𝒜] {n d : ℕ}

/-- the space of history records: hit flag and label, code of the cell, matrices -/
abbrev RecS (𝒜p : Type) (n : ℕ) : Type :=
  (ℕ → ℕ × 𝒜p) × (ℕ → ℕ) × (ℕ → ℕ → Fin n → Fin n → ℝ)

open Classical in
/-- the masked record: labels and matrices `T_{J,i}`, `i ≤ J`, at the visits of `s`, cells at the
visits of `u` -/
noncomputable def recS (Hs : ℕ → Set X) (lb : ℕ → X → 𝒜p) (cd : ℕ → X → ℕ)
    (Tm : ℕ → ℕ → X → Matrix (Fin n) (Fin n) ℝ) (s u : Finset ℕ) (ω : X) : RecS 𝒜p n :=
  (fun i => if i ∈ s ∧ ω ∈ Hs i then (1, lb i ω) else (0, Classical.arbitrary 𝒜p),
    fun i => if i ∈ u ∧ ω ∈ Hs i then cd i ω else 0,
    fun J i => if (J ∈ s ∧ i ∈ s ∧ i ≤ J) ∧ (ω ∈ Hs J ∧ ω ∈ Hs i) then
      fun a b => Tm J i ω a b else 0)

variable {Hs : ℕ → Set X} {lb : ℕ → X → 𝒜p} {cd : ℕ → X → ℕ}
  {Tm : ℕ → ℕ → X → Matrix (Fin n) (Fin n) ℝ}

lemma measurable_recS (hHs : ∀ i, MeasurableSet (Hs i)) (hlb : ∀ i, Measurable (lb i))
    (hcd : ∀ i, Measurable (cd i)) (hTm : ∀ J i, Measurable (Tm J i)) (s u : Finset ℕ) :
    Measurable (recS Hs lb cd Tm s u) := by
  classical
  unfold recS
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_) (Measurable.prodMk
    (Measurable.of_eval fun i => ?_) (Measurable.of_eval fun J => Measurable.of_eval fun i => ?_))
  · by_cases h : i ∈ s
    · simp only [h, true_and]
      exact Measurable.ite (hHs i) (measurable_const.prodMk (hlb i)) measurable_const
    · simp only [h, false_and, ↓reduceIte]
      exact measurable_const
  · by_cases h : i ∈ u
    · simp only [h, true_and]
      exact Measurable.ite (hHs i) (hcd i) measurable_const
    · simp only [h, false_and, ↓reduceIte]
      exact measurable_const
  · by_cases h : J ∈ s ∧ i ∈ s ∧ i ≤ J
    · simp only [h, true_and]
      refine Measurable.ite ((hHs J).inter (hHs i)) ?_ measurable_const
      exact Measurable.of_eval fun a => Measurable.of_eval fun b =>
        (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (hTm J i))
    · simp only [h, false_and, ↓reduceIte]
      exact measurable_const

omit mX in
/-- a smaller record is a function of a larger one -/
lemma comap_recS_mono {s s' u u' : Finset ℕ} (hs : s ⊆ s') (hu : u ⊆ u') :
    MeasurableSpace.comap (recS Hs lb cd Tm s u) inferInstance ≤
      MeasurableSpace.comap (recS Hs lb cd Tm s' u') inferInstance := by
  classical
  let G : RecS 𝒜p n → RecS 𝒜p n := fun r =>
    (fun i => if i ∈ s then r.1 i else (0, Classical.arbitrary 𝒜p),
      fun i => if i ∈ u then r.2.1 i else 0,
      fun J i => if J ∈ s ∧ i ∈ s ∧ i ≤ J then r.2.2 J i else 0)
  have hG : Measurable G := by
    refine Measurable.prodMk (Measurable.of_eval fun i => ?_) (Measurable.prodMk
      (Measurable.of_eval fun i => ?_)
      (Measurable.of_eval fun J => Measurable.of_eval fun i => ?_))
    · split_ifs
      · exact (measurable_pi_apply i).comp measurable_fst
      · exact measurable_const
    · split_ifs
      · exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
      · exact measurable_const
    · split_ifs
      · exact (measurable_pi_apply i).comp ((measurable_pi_apply J).comp
          (measurable_snd.comp measurable_snd))
      · exact measurable_const
  have e : recS Hs lb cd Tm s u = G ∘ recS Hs lb cd Tm s' u' := by
    funext ω
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
      (funext fun J => funext fun i => ?_))
    · by_cases h : i ∈ s
      · simp [recS, G, h, hs h]
      · simp [recS, G, h]
    · by_cases h : i ∈ u
      · simp [recS, G, h, hu h]
      · simp [recS, G, h]
    · by_cases h : J ∈ s ∧ i ∈ s ∧ i ≤ J
      · simp [recS, G, h, hs h.1, hs h.2.1]
      · simp only [recS, Function.comp, G, h, false_and, ↓reduceIte]
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hG.comap_le

/-! ### the enumeration of a class from largest to smallest -/

/-- the `k`-th largest element of a finite set (`0` beyond the end) -/
noncomputable def desc (S : Finset ℕ) (k : ℕ) : ℕ :=
  if h : k < S.card then S.orderEmbOfFin rfl ⟨S.card - 1 - k, by omega⟩ else 0

lemma desc_mem {S : Finset ℕ} {k : ℕ} (h : k < S.card) : desc S k ∈ S := by
  rw [desc, dite_eq_left h]
  exact S.orderEmbOfFin_mem rfl _

lemma desc_of_le {S : Finset ℕ} {k : ℕ} (h : S.card ≤ k) : desc S k = 0 := by
  rw [desc, dite_eq_right (not_lt.2 h)]

lemma desc_lt {S : Finset ℕ} (h0 : ∀ i ∈ S, 1 ≤ i) {k k' : ℕ} (hk : k < k') (h : k < S.card) :
    desc S k' < desc S k := by
  by_cases h' : k' < S.card
  · rw [desc, desc, dite_eq_left h, dite_eq_left h']
    refine (S.orderEmbOfFin rfl).lt_iff_lt.2 (Fin.mk_lt_mk.2 ?_)
    omega
  · rw [desc_of_le (not_lt.1 h')]
    exact h0 _ (desc_mem h)

lemma desc_anti {S : Finset ℕ} (h0 : ∀ i ∈ S, 1 ≤ i) : Antitone (desc S) := by
  intro k k' h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · by_cases h1 : k < S.card
    · exact (desc_lt h0 h h1).le
    · rw [desc_of_le (not_lt.1 h1), desc_of_le ((not_lt.1 h1).trans h.le)]

lemma desc_bijOn {S : Finset ℕ} (h0 : ∀ i ∈ S, 1 ≤ i) :
    BijOn (desc S) ((Finset.range S.card : Finset ℕ) : Set ℕ) (S : Set ℕ) := by
  refine ⟨fun k hk => desc_mem (Finset.mem_range.1 hk), fun k hk k' hk' e => ?_, fun i hi => ?_⟩
  · rcases lt_trichotomy k k' with h | h | h
    · exact absurd e (desc_lt h0 h (Finset.mem_range.1 hk)).ne'
    · exact h
    · exact absurd e (desc_lt h0 h (Finset.mem_range.1 hk')).ne
  · have h1 : i ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    obtain ⟨a, ha⟩ := h1
    have h2 := a.2
    refine ⟨S.card - 1 - a, ?_, ?_⟩
    · simp only [Finset.coe_range, mem_Iio]
      omega
    · rw [desc, dite_eq_left (by omega), ← ha]
      congr 1
      ext
      simp only
      omega

/-! ### the first hit -/

omit mX in
lemma le_firstHit {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) {ω : X} (h : ω ∈ Hs i) :
    i ≤ firstHit S Hs ω := by
  classical
  unfold firstHit
  exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hi, h⟩)

omit mX in
lemma firstHit_mem {S : Finset ℕ} (ω : X) :
    firstHit S Hs ω = 0 ∨ (firstHit S Hs ω ∈ S ∧ ω ∈ Hs (firstHit S Hs ω)) := by
  classical
  unfold firstHit
  rcases (S.filter fun i => ω ∈ Hs i).eq_empty_or_nonempty with h | h
  · left
    simp only [h, Finset.sup_empty, bot_eq_zero]
  · right
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup _ h id
    simp only [id] at he
    rw [he]
    exact Finset.mem_filter.1 hi

omit mX in
lemma firstHit_mem_of_hit {S : Finset ℕ} (h0 : ∀ i ∈ S, 1 ≤ i) {i : ℕ} (hi : i ∈ S) {ω : X}
    (h : ω ∈ Hs i) : firstHit S Hs ω ∈ S ∧ ω ∈ Hs (firstHit S Hs ω) := by
  rcases firstHit_mem (Hs := Hs) (S := S) ω with h1 | h1
  · have := le_firstHit hi h
    have := h0 i hi
    omega
  · exact h1

/-! ### the record of a visit of a patch -/

variable {ι : ℕ → X → 𝒜p × Xs} {Hc : ℕ → Set (𝒜p × Xs)}

lemma one_le_of_mem_cls {b N c i : ℕ} (h : i ∈ cls b N c) : 1 ≤ i :=
  (Finset.mem_Icc.1 (Finset.mem_filter.1 h).1).1

open Classical in
/-- "Subdivide `I` into `N^p` equal cubes and call the cell at a hit `C_j`" (tex 2972), a dummy
value
on the misses -/
noncomputable def cellP (ι : ℕ → X → 𝒜p × Xs) (Hc : ℕ → Set (𝒜p × Xs))
    (cc : (N : ℕ) → ℕ → Xs → (Fin d → Fin (N + 1))) (N j : ℕ) (ω : X) : Fin d → Fin (N + 1) :=
  if ω ∈ patchHs ι Hc j then cc N j (ι j ω).2 else fun _ => 0

/-- the code of a cell in `ℕ` -/
noncomputable def cellCode {N : ℕ} (c : Fin d → Fin (N + 1)) : ℕ := Encodable.encode c

/-- **the history of the visit `j`** at the cutoff `N` (tex 2989–2992): the visits of the class of
`j` that are at least `j`, with the cells of those larger than `j` -/
noncomputable def recP (Bst : ℝ) (ι : ℕ → X → 𝒜p × Xs) (Hc : ℕ → Set (𝒜p × Xs))
    (cc : (N : ℕ) → ℕ → Xs → (Fin d → Fin (N + 1)))
    (Tm : ℕ → ℕ → X → Matrix (Fin n) (Fin n) ℝ) (N c j : ℕ) : X → RecS 𝒜p n :=
  recS (patchHs ι Hc) (fun i ω => (ι i ω).1) (fun i ω => cellCode (cellP ι Hc cc N i ω)) Tm
    ((cls (nb Bst N) N c).filter (j ≤ ·)) ((cls (nb Bst N) N c).filter (j < ·))

variable {cc : (N : ℕ) → ℕ → Xs → (Fin d → Fin (N + 1))} {Bst : ℝ}

omit [Nonempty 𝒜p] in
lemma measurable_cellP (hι : ∀ j, Measurable (ι j)) (hHc : ∀ j, MeasurableSet (Hc j))
    (hcc : ∀ N j, Measurable (cc N j)) (N j : ℕ) : Measurable (cellP ι Hc cc N j) :=
  Measurable.ite (hι j (hHc j)) ((hcc N j).comp (measurable_snd.comp (hι j))) measurable_const

lemma measurable_recP (hι : ∀ j, Measurable (ι j)) (hHc : ∀ j, MeasurableSet (Hc j))
    (hcc : ∀ N j, Measurable (cc N j)) (hTm : ∀ J i, Measurable (Tm J i)) (N c j : ℕ) :
    Measurable (recP Bst ι Hc cc Tm N c j) :=
  measurable_recS (fun i => hι i (hHc i)) (fun i => measurable_fst.comp (hι i))
    (fun i => (measurable_of_countable _).comp (measurable_cellP hι hHc hcc N i)) hTm _ _

omit mX [MeasurableSpace Xs] in
lemma comap_recP_mono {N c j j' : ℕ} (h : j' ≤ j) :
    MeasurableSpace.comap (recP Bst ι Hc cc Tm N c j) inferInstance ≤
      MeasurableSpace.comap (recP Bst ι Hc cc Tm N c j') inferInstance :=
  comap_recS_mono (Finset.monotone_filter_right _ fun _ _ hi => h.trans hi)
    (Finset.monotone_filter_right _ fun _ _ hi => lt_of_le_of_lt h hi)

omit mX [MeasurableSpace Xs] in
/-- the hit indicator of the present visit is revealed -/
lemma measurableSet_hit_recP {N c j : ℕ} (hj : j ∈ cls (nb Bst N) N c) :
    MeasurableSet[MeasurableSpace.comap (recP Bst ι Hc cc Tm N c j) inferInstance]
      (patchHs ι Hc j) := by
  classical
  refine ⟨{r | (r.1 j).1 = 1}, (measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst))
    (measurableSet_singleton 1), ?_⟩
  ext ω
  by_cases h : ω ∈ patchHs ι Hc j <;> simp [recP, recS, hj, h]

omit mX [MeasurableSpace Xs] in
/-- the cell of an older visit is revealed -/
lemma measurable_cell_recP {N c j j' : ℕ} (hj : j ∈ cls (nb Bst N) N c) (h : j' < j) :
    Measurable[MeasurableSpace.comap (recP Bst ι Hc cc Tm N c j') inferInstance]
      (cellP ι Hc cc N j) := by
  classical
  let D : ℕ → (Fin d → Fin (N + 1)) := fun k => (Encodable.decode k).getD fun _ => 0
  let G : RecS 𝒜p n → (Fin d → Fin (N + 1)) := fun r =>
    if (r.1 j).1 = 1 then D (r.2.1 j) else fun _ => 0
  have hG : Measurable G := by
    refine Measurable.ite ((measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst))
      (measurableSet_singleton 1)) ?_ measurable_const
    exact (measurable_of_countable D).comp
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
  have e : cellP ι Hc cc N j = G ∘ recP Bst ι Hc cc Tm N c j' := by
    funext ω
    by_cases hh : ω ∈ patchHs ι Hc j
    · simp [recP, recS, G, D, hj, h, h.le, hh, cellCode]
    · simp [recP, recS, G, hh, cellP]
  rw [e]
  exact hG.comp (comap_measurable _)

/-- the visits revealed as hits by a record -/
def hitR (𝒜p : Type) (n : ℕ) (i : ℕ) : Set (RecS 𝒜p n) := {r | (r.1 i).1 = 1}

omit [Nonempty 𝒜p] in
lemma measurableSet_hitR (i : ℕ) : MeasurableSet (hitR 𝒜p n i) :=
  (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)) (measurableSet_singleton 1)

/-- the integer and the label read off a record -/
noncomputable def readR (gl : 𝒜p → 𝒜) (R : 𝒜 → 𝒜 → Matrix (Fin n) (Fin n) ℝ → ℝ) (j : ℕ) (r₀ : ℤ)
    (q : ℕ × RecS 𝒜p n) : ℤ × 𝒜p :=
  (r₀ + ⌊(j : ℝ) - (q.1 : ℝ) + R (gl (q.2.1 j).2) (gl (q.2.1 q.1).2) (Matrix.of (q.2.2.2 q.1 j))⌋,
    (q.2.1 j).2)

omit [Nonempty 𝒜p] in
lemma measurable_readR {gl : 𝒜p → 𝒜} (hgl : Measurable gl)
    {R : 𝒜 → 𝒜 → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hR : Measurable fun q : 𝒜 × 𝒜 × (Fin n → Fin n → ℝ) => R q.1 q.2.1 (Matrix.of q.2.2))
    (j : ℕ) (r₀ : ℤ) : Measurable (readR (n := n) gl R j r₀) := by
  refine measurable_from_prod_countable_right fun k => ?_
  have h1 : Measurable fun r : RecS 𝒜p n =>
      ((gl (r.1 j).2, gl (r.1 k).2, r.2.2 k j) : 𝒜 × 𝒜 × (Fin n → Fin n → ℝ)) := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
    · exact hgl.comp (measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst))
    · exact hgl.comp (measurable_snd.comp ((measurable_pi_apply k).comp measurable_fst))
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply k).comp
        (measurable_snd.comp measurable_snd))
  have h2 : Measurable fun r : RecS 𝒜p n => (j : ℝ) - (k : ℝ) +
      R (gl (r.1 j).2) (gl (r.1 k).2) (Matrix.of (r.2.2 k j)) :=
    (hR.comp h1).const_add _
  exact ((Int.measurable_floor.comp h2).const_add r₀).prodMk
    (measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst))

omit mX [MeasurableSpace Xs] in
/-- **`⌊W_j - W_J⌋` and the label are revealed at a hit** ("In particular the difference in
(eq:WjWJ) is `ℱ_j`-measurable", tex 3003–3004), for a depth whose differences at the hits of the
patch are functions of the labels and of the transport matrix (`exists_depth`, (3)) -/
theorem measurableSet_dataOf_recP {W : ℕ → X → ℝ} {gl : 𝒜p → 𝒜} (hgl : Measurable gl)
    {R : 𝒜 → 𝒜 → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hR : Measurable fun q : 𝒜 × 𝒜 × (Fin n → Fin n → ℝ) => R q.1 q.2.1 (Matrix.of q.2.2))
    (hWd : ∀ J j, 1 ≤ j → j ≤ J → ∀ ω ∈ patchHs ι Hc j, ω ∈ patchHs ι Hc J → W j ω - W J ω =
      (j : ℝ) - J + R (gl (ι j ω).1) (gl (ι J ω).1) (Tm J j ω))
    {N c j : ℕ} (hj : j ∈ cls (nb Bst N) N c) (r₀ : ℤ) {s : Set (ℤ × 𝒜p)} (hs : MeasurableSet s) :
    MeasurableSet[MeasurableSpace.comap (recP Bst ι Hc cc Tm N c j) inferInstance]
      (patchHs ι Hc j ∩ dataOf W Bst (patchHs ι Hc) ι N j r₀ ⁻¹' s) := by
  classical
  set S := cls (nb Bst N) N c with hS
  have hcj : j % nb Bst N = c := (Finset.mem_filter.1 hj).2
  set S1 := S.filter (j ≤ ·) with hS1
  have hG : Measurable fun r : RecS 𝒜p n => readR gl R j r₀ (firstHit S1 (hitR 𝒜p n) r, r) :=
    (measurable_readR hgl hR j r₀).comp
      ((measurable_firstHit S1 measurableSet_hitR).prodMk measurable_id)
  refine ⟨hitR 𝒜p n j ∩ (fun r => readR gl R j r₀ (firstHit S1 (hitR 𝒜p n) r, r)) ⁻¹' s,
    (measurableSet_hitR j).inter (hG hs), ?_⟩
  ext ω
  have hiff : ω ∈ recP Bst ι Hc cc Tm N c j ⁻¹' hitR 𝒜p n j ↔ ω ∈ patchHs ι Hc j := by
    by_cases h : ω ∈ patchHs ι Hc j <;> simp [recP, recS, hitR, ← hS, hj, h]
  rw [preimage_inter, mem_inter_iff, mem_inter_iff, hiff]
  refine and_congr_right fun hω => ?_
  have hHiff : ∀ i ∈ S1, (recP Bst ι Hc cc Tm N c j ω ∈ hitR 𝒜p n i ↔ ω ∈ patchHs ι Hc i) := by
    intro i hi
    have h1 := Finset.mem_filter.1 hi
    by_cases h : ω ∈ patchHs ι Hc i <;> simp [recP, recS, hitR, ← hS, h1.1, h1.2, h]
  have hj1 : j ∈ S1 := Finset.mem_filter.2 ⟨hj, le_rfl⟩
  have h01 : ∀ i ∈ S1, 1 ≤ i := fun i hi => one_le_of_mem_cls (Finset.mem_filter.1 hi).1
  obtain ⟨hJ1, hJ2⟩ := firstHit_mem_of_hit (Hs := patchHs ι Hc) (S := S)
    (fun i hi => one_le_of_mem_cls hi) hj hω
  have hJj : j ≤ firstHit S (patchHs ι Hc) ω := le_firstHit hj hω
  have hJe : firstHit S1 (hitR 𝒜p n) (recP Bst ι Hc cc Tm N c j ω) = firstHit S (patchHs ι Hc) ω
    := by
    refine le_antisymm ?_ ?_
    · obtain ⟨h1, h2⟩ := firstHit_mem_of_hit (Hs := hitR 𝒜p n) h01 hj1 ((hHiff j hj1).2 hω)
      exact le_firstHit (Finset.mem_filter.1 h1).1 ((hHiff _ h1).1 h2)
    · have h1 : firstHit S (patchHs ι Hc) ω ∈ S1 := Finset.mem_filter.2 ⟨hJ1, hJj⟩
      exact le_firstHit h1 ((hHiff _ h1).2 hJ2)
  have hval : readR gl R j r₀ (firstHit S1 (hitR 𝒜p n) (recP Bst ι Hc cc Tm N c j ω),
      recP Bst ι Hc cc Tm N c j ω) = dataOf W Bst (patchHs ι Hc) ι N j r₀ ω := by
    have h2 := hWd _ j (one_le_of_mem_cls hj) hJj ω hω hJ2
    simp only [readR, hJe, dataOf, hcj, ← hS, h2]
    simp only [recP, recS, ← hS, Finset.mem_filter, hj, hJ1, hJj, le_refl, hω, hJ2, and_self,
      ↓reduceIte]
    rfl
  rw [mem_preimage, mem_preimage, mem_preimage, hval]

end Hist

section Build

variable {X 𝒜p Xs 𝒜 : Type} [mX : MeasurableSpace X] [MeasurableSpace 𝒜p] [Nonempty 𝒜p]
  [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs] [MeasurableSpace 𝒜] {n d : ℕ}

/-- **The first-row record of a patch, constructed** from: the reading `ι`, `Hc` of the patch and
its inverse `θ` (G); the label map `gl` of the patch into the plaque labels, the matrices `Tm` (G);
a depth whose differences at the hits of the patch are functions of the labels and matrices, with
`W_0 = 0` and `|W_j| ≤ c j + C` at the hits (from `exists_depth`; tex 3044: `|W_J| ≤ 2N + O(1)`,
here with any rate `c`); and the comparison of the histories of the two trajectories for the record
`recP` (tex 3006–3041). -/
noncomputable def firstRowOfFlat {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ} {Bst : ℝ}
    {ι : ℕ → X → 𝒜p × Xs} {Hc : ℕ → Set (𝒜p × Xs)}
    (hι : ∀ j, Measurable (ι j)) (hHc : ∀ j, MeasurableSet (Hc j))
    (θ : ℕ → 𝒜p × Xs → X) (hθm : ∀ j, Measurable (θ j))
    (hθ : ∀ j, ∀ ω ∈ ι j ⁻¹' Hc j, θ j (ι j ω) = ω) (hιθ : ∀ j, ∀ q ∈ Hc j, ι j (θ j q) = q)
    (hW : ∀ i, Measurable (W i)) (hW0 : ∀ ω, W 0 ω = 0)
    (cc : (N : ℕ) → ℕ → Xs → (Fin d → Fin (N + 1))) (hcc : ∀ N j, Measurable (cc N j))
    {Tm : ℕ → ℕ → X → Matrix (Fin n) (Fin n) ℝ} (hTm : ∀ J i, Measurable (Tm J i))
    {gl : 𝒜p → 𝒜} (hgl : Measurable gl) {R : 𝒜 → 𝒜 → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hR : Measurable fun q : 𝒜 × 𝒜 × (Fin n → Fin n → ℝ) => R q.1 q.2.1 (Matrix.of q.2.2))
    (hWd : ∀ J j, 1 ≤ j → j ≤ J → ∀ ω ∈ patchHs ι Hc j, ω ∈ patchHs ι Hc J → W j ω - W J ω =
      (j : ℝ) - J + R (gl (ι j ω).1) (gl (ι J ω).1) (Tm J j ω))
    {cb Cb : ℝ} (hcb : 0 ≤ cb) (hCb : 0 ≤ Cb)
    (hWb : ∀ j, ∀ ω ∈ patchHs ι Hc j, |W j ω| ≤ cb * j + Cb)
    {Chist : ℝ} (hChist : 0 ≤ Chist)
    (hdiff : ∀ N j, 1 ≤ N → resampleMeasure ρ (hι j) (Hc j) (resampleDiff (ι j) (θ j)
      (recP Bst ι Hc cc Tm N (j % nb Bst N) j)) ≤ ENNReal.ofReal (Chist / N ^ 2)) :
    PatchFirstRow ρ W Bst ι Hc d :=
  let M : ℕ → ℕ := fun N => ⌈cb * (N : ℝ) + Cb⌉₊
  have hM : ∀ N : ℕ, cb * (N : ℝ) + Cb ≤ M N := fun N => Nat.le_ceil _
  have hWJ : ∀ N c ω, |W (firstHit (cls (nb Bst N) N c) (patchHs ι Hc) ω) ω| ≤ M N := by
    intro N c ω
    refine le_trans ?_ (hM N)
    rcases firstHit_mem (Hs := patchHs ι Hc) (S := cls (nb Bst N) N c) ω with h | h
    · rw [h, hW0, abs_zero]
      positivity
    · refine (hWb _ ω h.2).trans ?_
      have h1 : (firstHit (cls (nb Bst N) N c) (patchHs ι Hc) ω : ℝ) ≤ N := by
        exact_mod_cast (Finset.mem_Icc.1 (Finset.mem_filter.1 h.1).1).2
      linarith [mul_le_mul_of_nonneg_left h1 hcb]
  have hfl : ∀ N c ω, -(M N : ℤ) ≤ ⌊W (firstHit (cls (nb Bst N) N c) (patchHs ι Hc) ω) ω⌋ ∧
      ⌊W (firstHit (cls (nb Bst N) N c) (patchHs ι Hc) ω) ω⌋ ≤ M N := fun N c ω => by
    have h := abs_le.1 (hWJ N c ω)
    refine ⟨Int.le_floor.2 (by push_cast; exact h.1), ?_⟩
    have h1 := (Int.floor_le (W (firstHit (cls (nb Bst N) N c) (patchHs ι Hc) ω) ω)).trans h.2
    exact_mod_cast h1
  have hmod : ∀ N c k, k < (cls (nb Bst N) N c).card →
      desc (cls (nb Bst N) N c) k % nb Bst N = c := fun N c k hk =>
    (Finset.mem_filter.1 (desc_mem hk)).2
  have h0 : ∀ N c, ∀ i ∈ cls (nb Bst N) N c, 1 ≤ i := fun N c i hi => one_le_of_mem_cls hi
  { hι := hι
    hHc := hHc
    θ := θ
    hθm := hθm
    hθ := hθ
    hιθ := hιθ
    hW := hW
    cell := cellP ι Hc cc
    hcell := measurable_cellP hι hHc hcc
    nrec := fun N => 2 * M N + 1
    hrec1 := fun N => by omega
    dec := fun N b => (b : ℤ) - M N
    B := fun N c ω =>
      ⟨(⌊W (firstHit (cls (nb Bst N) N c) (patchHs ι Hc) ω) ω⌋ + M N).toNat, by
        have := hfl N c ω
        omega⟩
    hBm := fun N c => by
      have h1 : Measurable fun ω => W (firstHit (cls (nb Bst N) N c) (patchHs ι Hc) ω) ω := by
        have hg : Measurable fun q : ℕ × X => W q.1 q.2 :=
          measurable_from_prod_countable_right fun k => hW k
        have h : Measurable (firstHit (cls (nb Bst N) N c) (patchHs ι Hc)) :=
          measurable_firstHit _ fun i => hι i (hHc i)
        exact hg.comp (h.prodMk measurable_id)
      have h2 : Measurable fun ω =>
          (⌊W (firstHit (cls (nb Bst N) N c) (patchHs ι Hc) ω) ω⌋ + M N).toNat :=
        (measurable_of_countable fun z : ℤ => (z + M N).toNat).comp
          (Int.measurable_floor.comp h1)
      refine measurable_to_countable' fun b => ?_
      have e : (fun ω => (⟨(⌊W (firstHit (cls (nb Bst N) N c) (patchHs ι Hc) ω) ω⌋ + M N).toNat, by
          have := hfl N c ω
          omega⟩ : Fin (2 * M N + 1))) ⁻¹' {b} = (fun ω =>
          (⌊W (firstHit (cls (nb Bst N) N c) (patchHs ι Hc) ω) ω⌋ + M N).toNat) ⁻¹' {(b : ℕ)} := by
        ext ω
        simp [Fin.ext_iff]
      rw [e]
      exact h2 (measurableSet_singleton _)
    hBW := fun N c ω => by
      have := hfl N c ω
      simp only
      omega
    Crec := 2 * cb + 2 * Cb + 5
    hCrec := by linarith
    hrec := fun N => by
      have h1 : (M N : ℝ) < cb * N + Cb + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      push_cast
      nlinarith [mul_nonneg hCb h2, mul_nonneg hcb h2]
    jc := fun N c => desc (cls (nb Bst N) N c)
    hjc := fun N c _ => desc_bijOn (h0 N c)
    Fh := fun N c k => MeasurableSpace.comap
      (recP Bst ι Hc cc Tm N c (desc (cls (nb Bst N) N c) k)) inferInstance
    hFmono := fun N c k k' h => comap_recP_mono (desc_anti (h0 N c) h)
    hFle := fun N c k => (measurable_recP hι hHc hcc hTm N c _).comap_le
    hHF := fun N c k hk => measurableSet_hit_recP (desc_mem hk)
    hCF := fun N c k hk => measurable_cell_recP (desc_mem hk) (desc_lt (h0 N c) (Nat.lt_succ_self k)
      hk)
    hvF := fun N c k b hk s hs => measurableSet_dataOf_recP hgl hR hWd (desc_mem hk) _ hs
    cc := cc
    hcc := hcc
    hcellcc := fun N j ω hω => by
      simp only [cellP, hω, ↓reduceIte]
    Rec := RecS 𝒜p n
    recd := fun N j => recP Bst ι Hc cc Tm N (j % nb Bst N) j
    hFrec := fun N c k hk => by rw [hmod N c k hk]
    Chist := Chist
    hChist := hChist
    hdiff := hdiff }

end Build

end Sat8Depth
end RationalBilliards
