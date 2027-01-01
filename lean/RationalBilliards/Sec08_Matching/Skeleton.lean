/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.DepthComparison
import RationalBilliards.Sec09_Counting.DiscreteLoss
import RationalBilliards.Sec04_Walks.FlatBundle

/-!
# The matching experiment of Section 8.1: kernels, matching rule and losses

The partner kernels by disintegration over the matching cells: "The kernel for each prescribed
integer preserves the outer label measure" (`bind_matchKernel`); the charts of the experiment at
all visits (`ChartData`) and the first-row estimate of Section 8.2 (`FirstRowData`, Lemma 8.2).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace RationalBilliards
namespace StratumSkel

open DiscreteLoss

section Kernels

variable {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜] [Nonempty 𝒜]
  [MeasurableSpace 𝒲] [StandardBorelSpace 𝒲]

/-- the conditional probability measures `κ_{m,v}` of `L_j` given the bins `v = ψ_m(a)` ("With
`σ_m = (ψ_m)_* L_j`, choose conditional probability measures `κ_{m,v}`"): the conditional kernel
of the joint law of `(ψ_m(a), a)` (standard Borel disintegration) -/
noncomputable def condBin (L : Measure 𝒜) [IsFiniteMeasure L] (ψ : 𝒜 → 𝒲) : Kernel 𝒲 𝒜 :=
  (L.map fun a => (ψ a, a)).condKernel

instance (L : Measure 𝒜) [IsFiniteMeasure L] (ψ : 𝒜 → 𝒲) : IsMarkovKernel (condBin L ψ) := by
  unfold condBin; infer_instance

omit [StandardBorelSpace 𝒲] in
/-- the disintegration `L_j = ∫ κ_{m,v} dσ_m(v)` -/
theorem bind_condBin (L : Measure 𝒜) [IsFiniteMeasure L] {ψ : 𝒜 → 𝒲} (hψ : Measurable ψ) :
    (L.map ψ).bind (condBin L ψ) = L := by
  have h1 : (L.map fun a => (ψ a, a)).fst = L.map ψ := Measure.fst_map_prodMk hψ measurable_id
  have h2 := (L.map fun a => (ψ a, a)).disintegrate (L.map fun a => (ψ a, a)).condKernel
  rw [h1] at h2
  have h3 : ((L.map ψ) ⊗ₘ condBin L ψ).snd = (L.map fun a => (ψ a, a)).snd := by
    rw [condBin, h2]
  rw [Measure.snd_compProd] at h3
  rw [Measure.snd, Measure.map_map measurable_snd
    (hψ.prodMk measurable_id : Measurable fun a => (ψ a, a))] at h3
  simpa [Function.comp_def] using h3

/-- the matching kernel `K_m(a, ·) = κ_{m, ψ_m(a)}` at a prescribed integer -/
noncomputable def matchKernel (L : Measure 𝒜) [IsFiniteMeasure L] {ψ : 𝒜 → 𝒲}
    (hψ : Measurable ψ) : Kernel 𝒜 𝒜 :=
  (condBin L ψ).comap ψ hψ

instance (L : Measure 𝒜) [IsFiniteMeasure L] {ψ : 𝒜 → 𝒲} (hψ : Measurable ψ) :
    IsMarkovKernel (matchKernel L hψ) := by
  unfold matchKernel; infer_instance

omit [StandardBorelSpace 𝒲] in
/-- **"The kernel for each prescribed integer preserves the outer label measure"**: the second
marginal of `L_j(da) K_m(a, da')` is `L_j` (`bind_comap_eq_of_disintegration`) -/
theorem bind_matchKernel (L : Measure 𝒜) [IsFiniteMeasure L] {ψ : 𝒜 → 𝒲}
    (hψ : Measurable ψ) : L.bind (matchKernel L hψ) = L :=
  bind_comap_eq_of_disintegration L ψ hψ _ (bind_condBin L hψ)

/-- the kernel of the experiment (8.1) on the data `(m, a)`: `(m, a) ↦ K_m(a, ·)` -/
noncomputable def expKernel (L : Measure 𝒜) [IsFiniteMeasure L] (ψ : ℤ → 𝒜 → 𝒲)
    (hψ : ∀ m, Measurable (ψ m)) : Kernel (ℤ × 𝒜) 𝒜 where
  toFun p := matchKernel L (hψ p.1) p.2
  measurable' := measurable_from_prod_countable_right fun m => (matchKernel L (hψ m)).measurable

instance (L : Measure 𝒜) [IsFiniteMeasure L] (ψ : ℤ → 𝒜 → 𝒲) (hψ : ∀ m, Measurable (ψ m)) :
    IsMarkovKernel (expKernel L ψ hψ) :=
  ⟨fun p => by
    show IsProbabilityMeasure (matchKernel L (hψ p.1) p.2)
    infer_instance⟩

omit [StandardBorelSpace 𝒲] in
lemma expKernel_apply (L : Measure 𝒜) [IsFiniteMeasure L] (ψ : ℤ → 𝒜 → 𝒲)
    (hψ : ∀ m, Measurable (ψ m)) (m : ℤ) (a : 𝒜) :
    expKernel L ψ hψ (m, a) = matchKernel L (hψ m) a := rfl

/-- **"Conditional support on the exact fiber follows by a countable separating class of the
target"** (tex 2907–2908): under `L_j(da) K_m(a, da')` the partner label has the same bins as the
source label, almost surely (`𝒲` standard Borel, hence with measurable diagonal) -/
theorem ae_matchKernel_fiber (L : Measure 𝒜) [IsFiniteMeasure L] {ψ : 𝒜 → 𝒲}
    (hψ : Measurable ψ) : ∀ᵐ p ∂(L ⊗ₘ matchKernel L hψ), ψ p.2 = ψ p.1 := by
  set J := L.map fun a => (ψ a, a) with hJ
  have hJm : Measurable fun a => (ψ a, a) := hψ.prodMk measurable_id
  have h1 : J.fst = L.map ψ := Measure.fst_map_prodMk hψ measurable_id
  have h2 : L.map ψ ⊗ₘ condBin L ψ = J := by
    rw [← h1, condBin]; exact J.disintegrate J.condKernel
  set B : Set (𝒲 × 𝒜) := {q | ψ q.2 ≠ q.1} with hB
  have hBm : MeasurableSet B :=
    (measurableSet_eq_fun (hψ.comp measurable_snd) measurable_fst).compl
  have hJB : J B = 0 := by
    rw [hJ, Measure.map_apply hJm hBm]
    have : (fun a => (ψ a, a)) ⁻¹' B = ∅ := by ext a; simp [hB]
    rw [this, measure_empty]
  set G : Set (𝒜 × 𝒜) := {p | ψ p.2 ≠ ψ p.1} with hG
  have hGm : MeasurableSet G :=
    (measurableSet_eq_fun (hψ.comp measurable_snd) (hψ.comp measurable_fst)).compl
  suffices h0 : (L ⊗ₘ matchKernel L hψ) G = 0 from
    (measure_eq_zero_iff_ae_notMem.1 h0).mono fun p hp => by simpa [hG] using hp
  rw [Measure.compProd_apply hGm]
  have hk : Measurable fun v => condBin L ψ v (Prod.mk v ⁻¹' B) :=
    Kernel.measurable_kernel_prodMk_left hBm
  calc ∫⁻ a, matchKernel L hψ a (Prod.mk a ⁻¹' G) ∂L
      = ∫⁻ a, condBin L ψ (ψ a) (Prod.mk (ψ a) ⁻¹' B) ∂L := by
        refine lintegral_congr fun a => ?_
        rfl
    _ = ∫⁻ v, condBin L ψ v (Prod.mk v ⁻¹' B) ∂(L.map ψ) := (lintegral_map hk hψ).symm
    _ = (L.map ψ ⊗ₘ condBin L ψ) B := (Measure.compProd_apply hBm).symm
    _ = 0 := by rw [h2, hJB]

end Kernels

section Matching

/-- the matching integer (8.4), `m_j = ⌊W_J⌋ + ⌊W_j - W_J⌋` -/
noncomputable def matchIdx (W : ℕ → ℝ) (J j : ℕ) : ℤ := ⌊W J⌋ + ⌊W j - W J⌋

/-- "There is no rounding approximation in this rule.  In particular the bound `0 ≤ W_j - m_j < 2`
follows by adding two fractional parts" (tex 2967–2971) -/
theorem matchIdx_spec (W : ℕ → ℝ) (J j : ℕ) :
    0 ≤ W j - matchIdx W J j ∧ W j - matchIdx W J j < 2 := by
  have h1 := Int.floor_le (W J)
  have h2 := Int.lt_floor_add_one (W J)
  have h3 := Int.floor_le (W j - W J)
  have h4 := Int.lt_floor_add_one (W j - W J)
  unfold matchIdx
  push_cast
  constructor <;> linarith

end Matching

section Occupied

variable {Ω 𝒞 𝒲 ι : Type*} [MeasurableSpace Ω] [Fintype 𝒞] [MeasurableSpace 𝒞]
  [MeasurableSingletonClass 𝒞] [MeasurableSpace 𝒲]

/-- the density, with respect to the law of the data `W`, of the conditional mass of the event
`F` in the cell `c` given the data (`I(v)` of Lemma 8.7 is `{c | 0 < condDens … c v}`) -/
noncomputable def condDens (μ : Measure Ω) (C : Ω → 𝒞) (W : Ω → 𝒲) (F : Set Ω) (c : 𝒞) :
    𝒲 → ℝ≥0∞ :=
  ((μ.restrict (F ∩ C ⁻¹' {c})).map W).rnDeriv (μ.map W)

/-- **Lemma 8.7, the measurable relation of occupied cells** ("The grid is finite, so the relation
`C_j ∈ I(V_j)` is measurable.  It holds almost surely on the event", tex 3316–3318): with `I(v)`
the cells of positive conditional mass, intersected with a conull set of good data values on which
every occupied cell is charged to an alternative (`hcov`, the input "Each cell in `I(v)` then has
an actual witness"), the event lies a.s. in the relation, and the relation is covered by the
alternatives. -/
theorem exists_occupied_rel (μ : Measure Ω) [IsFiniteMeasure μ] {C : Ω → 𝒞}
    {W : Ω → 𝒲} (hW : Measurable W) {F : Set Ω}
    (Alt : ι → 𝒲 → Finset 𝒞)
    (hcov : ∀ᵐ w ∂(μ.map W), ∀ c, 0 < condDens μ C W F c w → ∃ i, c ∈ Alt i w) :
    ∃ R : Set (𝒞 × 𝒲), MeasurableSet R ∧ μ (F \ (fun ω => (C ω, W ω)) ⁻¹' R) = 0 ∧
      ∀ w c, (c, w) ∈ R → ∃ i, c ∈ Alt i w := by
  classical
  set lam := μ.map W with hlam
  set B : Set 𝒲 := {w | ¬ ∀ c, 0 < condDens μ C W F c w → ∃ i, c ∈ Alt i w} with hB
  have hB0 : lam B = 0 := by
    rw [hB]; exact measure_eq_zero_iff_ae_notMem.2 (hcov.mono fun w hw h => h hw)
  set Z := toMeasurable lam B with hZ
  have hZm : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hZ0 : lam Z = 0 := by rw [hZ, measure_toMeasurable, hB0]
  have hfm : ∀ c, Measurable (condDens μ C W F c) := fun c => Measure.measurable_rnDeriv _ _
  set R : Set (𝒞 × 𝒲) := ⋃ c, {c} ×ˢ ({w | 0 < condDens μ C W F c w} \ Z) with hR
  have hRm : MeasurableSet R := MeasurableSet.iUnion fun c =>
    (measurableSet_singleton c).prod ((measurableSet_lt measurable_const (hfm c)).diff hZm)
  refine ⟨R, hRm, ?_, ?_⟩
  · -- the failures outside `R`
    have hsub : F \ (fun ω => (C ω, W ω)) ⁻¹' R ⊆
        ⋃ c, (F ∩ C ⁻¹' {c}) ∩ W ⁻¹' ({w | condDens μ C W F c w = 0} ∪ Z) := by
      intro ω ⟨hωF, hωR⟩
      refine mem_iUnion.2 ⟨C ω, ⟨hωF, rfl⟩, ?_⟩
      by_contra h
      simp only [mem_preimage, mem_union, mem_ofPred_eq, not_or] at h
      exact hωR (mem_iUnion.2 ⟨C ω, ⟨rfl, pos_iff_ne_zero.2 h.1, h.2⟩⟩)
    refine measure_mono_null hsub (measure_iUnion_null fun c => ?_)
    set ν := (μ.restrict (F ∩ C ⁻¹' {c})).map W with hν
    have hS : MeasurableSet ({w | condDens μ C W F c w = 0} ∪ Z) :=
      (measurableSet_eq_fun (hfm c) measurable_const).union hZm
    have e1 : μ ((F ∩ C ⁻¹' {c}) ∩ W ⁻¹' ({w | condDens μ C W F c w = 0} ∪ Z)) =
        ν ({w | condDens μ C W F c w = 0} ∪ Z) := by
      rw [hν, Measure.map_apply hW hS, Measure.restrict_apply (hW hS), inter_comm]
    rw [e1]
    have hνle : ν ≤ lam := Measure.map_mono Measure.restrict_le_self hW
    have hac : ν ≪ lam := Measure.absolutelyContinuous_of_le hνle
    refine measure_union_null ?_ (hac hZ0)
    have hpos := Measure.rnDeriv_pos hac
    exact measure_eq_zero_iff_ae_notMem.2 (hpos.mono fun w hw h => by
      simp only [mem_ofPred_eq] at h
      exact (ne_of_gt hw) h)
  · intro w c hcw
    obtain ⟨c', hc'⟩ := mem_iUnion.1 hcw
    obtain ⟨h1, h2, h3⟩ := hc'
    simp only [mem_singleton_iff] at h1
    subst h1
    have : w ∉ B := fun h => h3 (subset_toMeasurable lam B h)
    simp only [hB, mem_ofPred_eq, not_not] at this
    exact this _ h2

end Occupied

section FirstHit

variable {X : Type*} [MeasurableSpace X]

/-- the first hit of a residue class `s`, in the order "from largest to smallest" (`J` in (8.4));
`0` for an empty class -/
noncomputable def firstHit (s : Finset ℕ) (Hs : ℕ → Set X) (ω : X) : ℕ := by
  classical exact (s.filter fun i => ω ∈ Hs i).sup id

theorem measurable_firstHit (s : Finset ℕ) {Hs : ℕ → Set X} (hHs : ∀ i, MeasurableSet (Hs i)) :
    Measurable (firstHit s Hs) := by
  classical
  refine measurable_to_countable' fun k => ?_
  have e : firstHit s Hs ⁻¹' {k} = ⋃ T ∈ s.powerset.filter (fun T => T.sup id = k),
      ⋂ i ∈ s, {ω | ω ∈ Hs i ↔ i ∈ T} := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_iInter, Finset.mem_filter,
      Finset.mem_powerset, exists_prop]
    constructor
    · intro h
      refine ⟨s.filter fun i => ω ∈ Hs i, ⟨Finset.filter_subset _ _, ?_⟩, fun i hi => ?_⟩
      · rw [← h, firstHit]
      · simp [hi]
    · rintro ⟨T, ⟨hTs, hTk⟩, hT⟩
      have hf : (s.filter fun i => ω ∈ Hs i) = T := by
        ext i
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hi, hω⟩; exact (hT i hi).1 hω
        · intro hi; exact ⟨hTs hi, (hT i (hTs hi)).2 hi⟩
      rw [firstHit, ← hTk, ← hf]
  rw [e]
  refine Finset.measurableSet_biUnion _ fun T _ => Finset.measurableSet_biInter _ fun i _ => ?_
  by_cases hiT : i ∈ T
  · have e : {ω | ω ∈ Hs i ↔ i ∈ T} = Hs i := by ext; simp [hiT]
    rw [e]; exact hHs i
  · have e : {ω | ω ∈ Hs i ↔ i ∈ T} = (Hs i)ᶜ := by ext; simp [hiT]
    rw [e]; exact (hHs i).compl

/-- **the matching integer (8.4)** at the visit `j`, cutoff `N`: `m_j = ⌊W_J⌋ + ⌊W_j - W_J⌋`,
`J` the first hit of the residue class of `j` modulo `b = ⌈B_* log(N+2)⌉` -/
noncomputable def mjOf (W : ℕ → X → ℝ) (Bst : ℝ) (Hs : ℕ → Set X) (N j : ℕ) (ω : X) : ℤ :=
  matchIdx (fun i => W i ω) (firstHit (cls (nb Bst N) N (j % nb Bst N)) Hs ω) j

theorem measurable_mjOf {W : ℕ → X → ℝ} (hW : ∀ i, Measurable (W i)) (Bst : ℝ)
    {Hs : ℕ → Set X} (hHs : ∀ i, MeasurableSet (Hs i)) (N j : ℕ) :
    Measurable (mjOf W Bst Hs N j) := by
  have hg : Measurable fun q : ℕ × X => (⌊W q.1 q.2⌋ + ⌊W j q.2 - W q.1 q.2⌋ : ℤ) := by
    refine measurable_from_prod_countable_right fun k => ?_
    exact (Int.measurable_floor.comp (hW k)).add
      (Int.measurable_floor.comp ((hW j).sub (hW k)))
  unfold mjOf matchIdx
  generalize cls (nb Bst N) N (j % nb Bst N) = s
  exact hg.comp ((measurable_firstHit s hHs).prodMk measurable_id)

omit [MeasurableSpace X] in
theorem mjOf_spec (W : ℕ → X → ℝ) (Bst : ℝ) (Hs : ℕ → Set X) (N j : ℕ) (ω : X) :
    0 ≤ W j ω - mjOf W Bst Hs N j ω ∧ W j ω - mjOf W Bst Hs N j ω < 2 :=
  matchIdx_spec (fun i => W i ω) _ j

end FirstHit

section FirstRow

/-- trivial total variation bound -/
lemma tvLe_top {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : TVLe μ ν ⊤ :=
  fun _ _ => ⟨by simp, by simp⟩

/-- the history comparison on an empty hit event -/
lemma historyTV_empty {Ω 𝒞 : Type*} {m0 : MeasurableSpace Ω} [Fintype 𝒞] (F : MeasurableSpace Ω)
    (ρ : Measure[m0] Ω) (C : Ω → 𝒞) : HistoryTV F ρ ∅ C 0 := by
  intro g _ _
  simp

variable {X : Type} [m0 : MeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
  {𝒞 : ℕ → Type} [∀ N, Fintype (𝒞 N)] [∀ N, Nonempty (𝒞 N)] [∀ N, DecidableEq (𝒞 N)]
  [∀ N, MeasurableSpace (𝒞 N)] [∀ N, MeasurableSingletonClass (𝒞 N)]
  {𝔅 : ℕ → Type} [∀ N, Fintype (𝔅 N)] [∀ N, Nonempty (𝔅 N)] [∀ N, DecidableEq (𝔅 N)]
  [∀ N, MeasurableSpace (𝔅 N)] [∀ N, MeasurableSingletonClass (𝔅 N)]
  {𝒱 : Type} [MeasurableSpace 𝒱] [Nonempty 𝒱]

/-- **Lemma 8.2 on the experiment, all residue classes at once** (proof of Lemma 8.2, tex
2995–3064).  For each `N` and each class `c < b = ⌈B_* log(N+2)⌉`, enumerated by `jc N c` "from
largest to smallest", with the class histories `Fh N c`, the record `B N c` (finite type `𝔅 N`)
and the data `vb` measurable for the history, `first_row_estimate` gives the TV errors of the
class; they are reindexed into one function `eTV N j` for all visits (`⊤` outside `[1, N]`). -/
theorem exists_htv_hclass (Bst : ℝ) (H : ℕ → ℕ → Set X) (cell : (N : ℕ) → ℕ → X → 𝒞 N)
    (B : (N : ℕ) → ℕ → X → 𝔅 N) (hB : ∀ N c, Measurable (B N c))
    (vb : (N : ℕ) → ℕ → 𝔅 N → X → 𝒱)
    (jc : ℕ → ℕ → ℕ → ℕ)
    (hjc : ∀ N c, c < nb Bst N → Set.BijOn (jc N c)
      ((Finset.range (cls (nb Bst N) N c).card : Finset ℕ) : Set ℕ) (cls (nb Bst N) N c : Set ℕ))
    (Fh : ℕ → ℕ → ℕ → MeasurableSpace X) (hFmono : ∀ N c, Monotone (Fh N c))
    (hFle : ∀ N c k, Fh N c k ≤ m0)
    (hH : ∀ N c k, k < (cls (nb Bst N) N c).card → MeasurableSet[Fh N c k] (H N (jc N c k)))
    (hC : ∀ N c k, k < (cls (nb Bst N) N c).card →
      Measurable[Fh N c (k + 1)] (cell N (jc N c k)))
    (hv : ∀ N c k b, k < (cls (nb Bst N) N c).card → Measurable[Fh N c k] (vb N (jc N c k) b))
    (εh : ℕ → ℕ → ℝ≥0∞)
    (hhist : ∀ N c k, k < (cls (nb Bst N) N c).card →
      HistoryTV (Fh N c k) ρ (H N (jc N c k)) (cell N (jc N c k)) (εh N (jc N c k))) :
    ∃ eTV : ℕ → ℕ → ℝ≥0∞,
      (∀ N j, TVLe ((ρ.restrict (H N j)).map
          fun ω => (cell N j ω, vb N j (B N (j % nb Bst N) ω) ω))
        ((unifFin (𝒞 N)).prod ((ρ.restrict (H N j)).map
          fun ω => vb N j (B N (j % nb Bst N) ω) ω)) (eTV N j)) ∧
      ∀ N, ∀ c < nb Bst N, ∑ j ∈ cls (nb Bst N) N c, eTV N j ≤
        ENNReal.ofReal (Real.sqrt ((cls (nb Bst N) N c).card *
          (Real.log (Fintype.card (𝔅 N)) / 2))) + ∑ j ∈ cls (nb Bst N) N c, εh N j := by
  classical
  -- one residue class
  have key : ∀ N c, ∃ e : ℕ → ℝ≥0∞, c < nb Bst N →
      (∀ k < (cls (nb Bst N) N c).card, TVLe ((ρ.restrict (H N (jc N c k))).map
          fun ω => (cell N (jc N c k) ω, vb N (jc N c k) (B N c ω) ω))
        ((unifFin (𝒞 N)).prod ((ρ.restrict (H N (jc N c k))).map
          fun ω => vb N (jc N c k) (B N c ω) ω)) (e k)) ∧
      ∑ k ∈ Finset.range (cls (nb Bst N) N c).card, e k ≤
        ENNReal.ofReal (Real.sqrt ((cls (nb Bst N) N c).card *
          (Real.log (Fintype.card (𝔅 N)) / 2))) + ∑ j ∈ cls (nb Bst N) N c, εh N j := by
    intro N c
    by_cases hc : c < nb Bst N
    swap
    · exact ⟨0, fun h => absurd h hc⟩
    set n := (cls (nb Bst N) N c).card with hn
    let H' : ℕ → Set X := fun k => if k < n then H N (jc N c k) else ∅
    let C' : ℕ → X → 𝒞 N := fun k => if k < n then cell N (jc N c k)
      else fun _ => Classical.arbitrary _
    let v' : ∀ _ : ℕ, 𝔅 N → X → 𝒱 := fun k b => if k < n then vb N (jc N c k) b
      else fun _ => Classical.arbitrary _
    let ε' : ℕ → ℝ≥0∞ := fun k => if k < n then εh N (jc N c k) else 0
    have hH' : ∀ k, MeasurableSet[Fh N c k] (H' k) := by
      intro k
      by_cases hk : k < n
      · simp only [H', hk, ↓reduceIte]; exact hH N c k hk
      · simp only [H', hk, ↓reduceIte]; exact @MeasurableSet.empty _ (Fh N c k)
    have hC' : ∀ k, Measurable[Fh N c (k + 1)] (C' k) := by
      intro k
      by_cases hk : k < n
      · simp only [C', hk, ↓reduceIte]; exact hC N c k hk
      · simp only [C', hk, ↓reduceIte]; exact @measurable_const _ _ _ (Fh N c (k + 1)) _
    have hv' : ∀ k b, Measurable[Fh N c k] (v' k b) := by
      intro k b
      by_cases hk : k < n
      · simp only [v', hk, ↓reduceIte]; exact hv N c k b hk
      · simp only [v', hk, ↓reduceIte]; exact @measurable_const _ _ _ (Fh N c k) _
    have hhist' : ∀ k, HistoryTV (Fh N c k) ρ (H' k) (C' k) (ε' k) := by
      intro k
      by_cases hk : k < n
      · simp only [H', C', ε', hk, ↓reduceIte]; exact hhist N c k hk
      · simp only [H', C', ε', hk, ↓reduceIte]; exact historyTV_empty _ ρ _
    obtain ⟨e, he, hsum⟩ := first_row_estimate ρ n (Fh N c) (hFmono N c) (hFle N c) H' hH' C'
      hC' (B N c) (hB N c) (fun _ => 𝒱) v' hv' ε' hhist'
    refine ⟨e, fun _ => ⟨fun k hk => ?_, ?_⟩⟩
    · have := he k
      simp only [H', C', v', hk, ↓reduceIte] at this
      exact this
    · refine hsum.trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
      · rw [mul_div_assoc]
      · rw [Finset.sum_nbij (jc N c) (fun k hk => (hjc N c hc).1 hk) (hjc N c hc).2.1
          (hjc N c hc).2.2 (g := fun j => εh N j) (fun k hk => by
            have hk' : k < n := Finset.mem_range.1 hk
            simp [ε', hk'])]
  choose e he using key
  -- the position of an index in its class
  have hpos : ∀ N j, ∃ k, (j ∈ Finset.Icc 1 N ∧ 0 < nb Bst N) →
      k < (cls (nb Bst N) N (j % nb Bst N)).card ∧ jc N (j % nb Bst N) k = j := by
    intro N j
    by_cases hj : j ∈ Finset.Icc 1 N ∧ 0 < nb Bst N
    · have hjm : j ∈ (cls (nb Bst N) N (j % nb Bst N) : Set ℕ) := by
        simp only [Finset.mem_coe, cls, Finset.mem_filter]
        exact ⟨hj.1, trivial⟩
      obtain ⟨k, hk, hkj⟩ := (hjc N _ (Nat.mod_lt j hj.2)).2.2 hjm
      exact ⟨k, fun _ => ⟨by simpa using hk, hkj⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose pos hpos using hpos
  refine ⟨fun N j => if j ∈ Finset.Icc 1 N ∧ 0 < nb Bst N then
    e N (j % nb Bst N) (pos N j) else ⊤, fun N j => ?_, fun N c hc => ?_⟩
  · by_cases hj : j ∈ Finset.Icc 1 N ∧ 0 < nb Bst N
    · simp only [hj, and_self, ↓reduceIte]
      obtain ⟨hk, hkj⟩ := hpos N j hj
      have := ((he N (j % nb Bst N)) (Nat.mod_lt j hj.2)).1 (pos N j) hk
      rw [hkj] at this
      exact this
    · simp only [hj, ↓reduceIte]; exact tvLe_top _ _
  · have hb : 0 < nb Bst N := lt_of_le_of_lt (Nat.zero_le c) hc
    refine le_trans (le_of_eq ?_) ((he N c) hc).2
    refine (Finset.sum_nbij (jc N c) (fun k hk => (hjc N c hc).1 hk) (hjc N c hc).2.1
      (hjc N c hc).2.2 (fun k hk => ?_)).symm
    have hjm : jc N c k ∈ cls (nb Bst N) N c := (hjc N c hc).1 hk
    simp only [cls, Finset.mem_filter] at hjm
    have hcond : jc N c k ∈ Finset.Icc 1 N ∧ 0 < nb Bst N := ⟨hjm.1, hb⟩
    simp only [hcond, and_self, ↓reduceIte]
    obtain ⟨hk', hkj⟩ := hpos N (jc N c k) hcond
    rw [hjm.2] at hk' hkj ⊢
    have hk2 : k < (cls (nb Bst N) N c).card := by simpa using hk
    rw [(hjc N c hc).2.1 (by simpa using hk') (by simpa using hk2) hkj]

end FirstRow

section Domination

variable {X 𝒜 Xs : Type*} [MeasurableSpace X] [MeasurableSpace 𝒜] [MeasurableSpace Xs]

/-- the density of the `m`-th term of (8.1) in coordinates: `u 1_{m_j = m}` -/
noncomputable def termDens (ut : 𝒜 × Xs → ℝ) (mt : 𝒜 × Xs → ℤ) (m : ℤ) (p : (𝒜 × Xs) × 𝒜) :
    ℝ≥0∞ :=
  ENNReal.ofReal (ut p.1) * ({q | mt q = m}.indicator 1 p.1)

lemma measurable_termDens {ut : 𝒜 × Xs → ℝ} (hut : Measurable ut) {mt : 𝒜 × Xs → ℤ}
    (hmt : Measurable mt) (m : ℤ) : Measurable (termDens ut mt m) := by
  unfold termDens
  refine (ENNReal.measurable_ofReal.comp (hut.comp measurable_fst)).mul ?_
  exact (measurable_const.indicator (hmt (measurableSet_singleton m))).comp measurable_fst

/-- **The experiment (8.1) in the coordinates of the earlier point** (the hypothesis `hexp` of
`partner_law_le`, proved): if the retained source measure maps to `(L ⊗ ℓ).withDensity ut` and the
matching integer is a function `mt` of the earlier point on the hits, then the experiment
`u ρ(dω) K_{m_j}(a, da')`, mapped to `((a, x), a')`, is `∑_m 1_{m_t = m} ut 𝔪_j(da dx) K_m(a, da')`
— "the experiment is the measure `∑_m 1_{H_j} u 1_{m_j = m} 𝔪_j(dω) K_m(a, da')`" (8.1). -/
theorem experiment_map_eq (ρ : Measure X) [SFinite ρ] {u : X → ℝ} (hu : Measurable u)
    {H : Set X} (huH : ∀ ω ∉ H, u ω = 0) {ι : X → 𝒜 × Xs} (hι : Measurable ι)
    {mj : X → ℤ} (hmj : Measurable mj) {ut : 𝒜 × Xs → ℝ} (hut : Measurable ut)
    {mt : 𝒜 × Xs → ℤ} (hmt : Measurable mt) (hmtH : ∀ ω ∈ H, mt (ι ω) = mj ω)
    (L : Measure 𝒜) (ℓ : Kernel 𝒜 Xs) [IsSFiniteKernel ℓ] [SFinite L]
    (K : ℤ → Kernel 𝒜 𝒜) [∀ m, IsSFiniteKernel (K m)]
    (κ : Kernel (ℤ × 𝒜) 𝒜) [IsSFiniteKernel κ] (hκ : ∀ m a, κ (m, a) = K m a)
    (hm' : (ρ.withDensity fun ω => ENNReal.ofReal (u ω)).map ι =
      (L ⊗ₘ ℓ).withDensity fun p => ENNReal.ofReal (ut p)) :
    (experiment ρ u (fun ω => (mj ω, (ι ω).1)) (hmj.prodMk (measurable_fst.comp hι)) κ).map
        (fun q => (ι q.1, q.2)) =
      Measure.sum (fun m : ℤ => ((L ⊗ₘ ℓ) ⊗ₘ ((K m).prodMkRight Xs)).withDensity
        (termDens ut mt m)) := by
  have hT : Measurable fun q : X × 𝒜 => (ι q.1, q.2) :=
    (hι.comp measurable_fst).prodMk measurable_snd
  have hv : Measurable fun ω => (mj ω, (ι ω).1) := hmj.prodMk (measurable_fst.comp hι)
  have hvt : Measurable fun p : 𝒜 × Xs => (mt p, p.1) := hmt.prodMk measurable_fst
  ext S hS
  -- the kernel term at an earlier point
  set k : 𝒜 × Xs → ℝ≥0∞ := fun p => κ (mt p, p.1) (Prod.mk p ⁻¹' S) with hkdef
  have hk : Measurable k := Kernel.measurable_kernel_prodMk_left (κ := κ.comap _ hvt) hS
  rw [Measure.map_apply hT hS, experiment, Measure.compProd_apply (hT hS)]
  have e1 : ∫⁻ ω, (κ.comap _ hv) ω (Prod.mk ω ⁻¹' ((fun q : X × 𝒜 => (ι q.1, q.2)) ⁻¹' S))
      ∂(ρ.withDensity fun ω => ENNReal.ofReal (u ω)) =
      ∫⁻ ω, k (ι ω) ∂(ρ.withDensity fun ω => ENNReal.ofReal (u ω)) := by
    refine lintegral_congr_ae ?_
    rw [EventuallyEq, ae_withDensity_iff (f := fun ω => ENNReal.ofReal (u ω))
      (ENNReal.measurable_ofReal.comp hu)]
    refine ae_of_all _ fun ω hω => ?_
    have hωH : ω ∈ H := by
      by_contra h
      exact hω (by rw [huH ω h, ENNReal.ofReal_zero])
    simp only [hkdef, Kernel.comap_apply, hmtH ω hωH]
    rfl
  rw [e1, ← lintegral_map hk hι, hm', lintegral_withDensity_eq_lintegral_mul _
    (f := fun p => ENNReal.ofReal (ut p)) (ENNReal.measurable_ofReal.comp hut) hk,
    Measure.sum_apply _ hS]
  -- the right-hand side, term by term
  have e2 : ∀ m : ℤ, ((L ⊗ₘ ℓ) ⊗ₘ ((K m).prodMkRight Xs)).withDensity (termDens ut mt m) S =
      ∫⁻ p, ENNReal.ofReal (ut p) * ({q | mt q = m}.indicator 1 p) *
        K m p.1 (Prod.mk p ⁻¹' S) ∂(L ⊗ₘ ℓ) := by
    intro m
    rw [withDensity_apply _ hS, ← lintegral_indicator hS,
      Measure.lintegral_compProd ((measurable_termDens hut hmt m).indicator hS)]
    refine lintegral_congr fun p => ?_
    rw [Kernel.prodMkRight_apply, ← lintegral_indicator_const (measurable_prodMk_left hS)]
    refine lintegral_congr fun a' => ?_
    by_cases ha : (p, a') ∈ S
    · rw [indicator_of_mem ha, indicator_of_mem (show a' ∈ Prod.mk p ⁻¹' S from ha)]
      rfl
    · rw [indicator_of_notMem ha, indicator_of_notMem (show a' ∉ Prod.mk p ⁻¹' S from ha)]
  simp_rw [e2]
  rw [← lintegral_tsum fun m => ?_]
  · refine lintegral_congr fun p => ?_
    rw [tsum_eq_single (mt p) fun m hm => ?_]
    · simp [hkdef, hκ]
    · have : p ∉ {q | mt q = m} := fun h => hm h.symm
      simp [indicator_of_notMem this]
  · exact (((ENNReal.measurable_ofReal.comp hut).mul
      (measurable_const.indicator (hmt (measurableSet_singleton m)))).mul
      (Kernel.measurable_kernel_prodMk_left (κ := (K m).prodMkRight Xs) hS)).aemeasurable

/-- **The retained source measure in coordinates**: a density supported on the hits, mapped to
the earlier point, is a density with respect to `𝔪_j = L_j ⊗ ℓ` ("Disintegrating the restriction
of `ρ_j` to the outer sections gives `d𝔪_j(a,x) = L_j(da) ℓ_a(dx)`"), using that the source is
determined by its earlier point on the hits. -/
theorem map_withDensity_eq (ρ : Measure X) {ι : X → 𝒜 × Xs} (hι : Measurable ι)
    {θ : 𝒜 × Xs → X} (hθm : Measurable θ) {Hc Outer : Set (𝒜 × Xs)} (hHc : MeasurableSet Hc)
    (hO : MeasurableSet Outer) (hHO : Hc ⊆ Outer) (hθ : ∀ ω ∈ ι ⁻¹' Hc, θ (ι ω) = ω)
    (𝔪 : Measure (𝒜 × Xs)) (hdis : 𝔪 = (ρ.map ι).restrict Outer) {f : X → ℝ≥0∞}
    (hf : Measurable f) (hf0 : ∀ ω ∉ ι ⁻¹' Hc, f ω = 0) :
    (ρ.withDensity f).map ι = 𝔪.withDensity (Hc.indicator fun p => f (θ p)) := by
  ext S hS
  have hg : Measurable (Hc.indicator fun p => f (θ p)) := (hf.comp hθm).indicator hHc
  rw [Measure.map_apply hι hS, withDensity_apply _ (hι hS), withDensity_apply _ hS, hdis,
    Measure.restrict_restrict hS, ← lintegral_indicator (hS.inter hO),
    lintegral_map (hg.indicator (hS.inter hO)) hι, ← lintegral_indicator (hι hS)]
  refine lintegral_congr fun ω => ?_
  by_cases h1 : ι ω ∈ S
  · by_cases h2 : ι ω ∈ Hc
    · rw [indicator_of_mem (show ω ∈ ι ⁻¹' S from h1),
        indicator_of_mem (show ι ω ∈ S ∩ Outer from ⟨h1, hHO h2⟩), indicator_of_mem h2, hθ ω h2]
    · rw [indicator_of_mem (show ω ∈ ι ⁻¹' S from h1), hf0 ω h2]
      by_cases h3 : ι ω ∈ S ∩ Outer
      · rw [indicator_of_mem h3, indicator_of_notMem h2]
      · rw [indicator_of_notMem h3]
  · rw [indicator_of_notMem (show ω ∉ ι ⁻¹' S from h1),
      indicator_of_notMem (show ι ω ∉ S ∩ Outer from fun h => h1 h.1)]

end Domination

section Lift

variable {𝒜 Xs : Type*} [MeasurableSpace 𝒜] [MeasurableSpace Xs]

/-- an a.e. property of the labels `(a, a')` under `L ⊗ K` lifts to the experiment -/
theorem ae_compProd_prodMkRight (L : Measure 𝒜) [SFinite L] (ℓ : Kernel 𝒜 Xs)
    [IsMarkovKernel ℓ] (K : Kernel 𝒜 𝒜) [IsSFiniteKernel K] {P : 𝒜 × 𝒜 → Prop}
    (hP : MeasurableSet {p | P p}) (h : ∀ᵐ p ∂(L ⊗ₘ K), P p) :
    ∀ᵐ p ∂((L ⊗ₘ ℓ) ⊗ₘ (K.prodMkRight Xs)), P (p.1.1, p.2) := by
  have hQ : MeasurableSet {p : (𝒜 × Xs) × 𝒜 | ¬ P (p.1.1, p.2)} :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hP.compl
  suffices hz : ((L ⊗ₘ ℓ) ⊗ₘ (K.prodMkRight Xs)) {p | ¬ P (p.1.1, p.2)} = 0 from
    (measure_eq_zero_iff_ae_notMem.1 hz).mono fun p hp => by simpa using hp
  have h0 : (L ⊗ₘ K) {p | ¬ P p} = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (h.mono fun p hp hn => hn hp)
  rw [Measure.compProd_apply hQ, Measure.lintegral_compProd
    (Kernel.measurable_kernel_prodMk_left hQ)]
  rw [Measure.compProd_apply (s := {p | ¬ P p}) hP.compl] at h0
  refine le_antisymm (le_trans (le_of_eq ?_) h0.le) zero_le
  refine lintegral_congr fun a => ?_
  simp only [Kernel.prodMkRight_apply]
  have e : ∀ b : Xs, Prod.mk (a, b) ⁻¹' {p : (𝒜 × Xs) × 𝒜 | ¬ P (p.1.1, p.2)} =
      Prod.mk a ⁻¹' {p | ¬ P p} := fun b => rfl
  simp_rw [e]
  rw [lintegral_const, measure_univ, mul_one]

end Lift

section PartnerLaw

variable {X 𝒜 Xs 𝒲 : Type*} [MeasurableSpace X] [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜]
  [Nonempty 𝒜] [MeasurableSpace Xs] [MeasurableSpace 𝒲] [StandardBorelSpace 𝒲]

/-- **Lemma 8.5 on the experiment of the chart model**: the law of the corrected partner
`(a', x')` under the experiment (8.1) is at most `C₁ (2⌈C₂⌉ + 1)` times the law `ρ_j` of the
earlier point. Proof as in the paper: `experiment_map_eq` (the experiment in coordinates), the
kernel is supported on the matched pairs (`ae_matchKernel_fiber`), the slice bound from the
branches (`measure_iUnion_inter_preimage_le`), the matching rule (`hmjs`: `0 ≤ W_j - m_j < 2`),
then `corrected_partner_le` and `partner_law_le`. Hypotheses: as the fields of `ChartData` (see
there); `u` (D) the retained density, in `[0,1]`, vanishing off the hits. -/
theorem partner_law_le_of_charts (ρ : Measure X) [IsFiniteMeasure ρ] {u : X → ℝ}
    (hu : Measurable u) (hu01 : ∀ ω, u ω ∈ Icc (0 : ℝ) 1) {ι : X → 𝒜 × Xs} (hι : Measurable ι)
    {θ : 𝒜 × Xs → X} (hθm : Measurable θ) {Hc Outer : Set (𝒜 × Xs)} (hHc : MeasurableSet Hc)
    (hO : MeasurableSet Outer) (hHO : Hc ⊆ Outer) (hθ : ∀ ω ∈ ι ⁻¹' Hc, θ (ι ω) = ω)
    (huH : ∀ ω ∉ ι ⁻¹' Hc, u ω = 0)
    (L : Measure 𝒜) [IsFiniteMeasure L] (ℓ : Kernel 𝒜 Xs) [IsMarkovKernel ℓ]
    (hdis : L ⊗ₘ ℓ = (ρ.map ι).restrict Outer)
    (Wd : X → ℝ) {mj : X → ℤ} (hmj : Measurable mj)
    (hmjs : ∀ ω, 0 ≤ Wd ω - mj ω ∧ Wd ω - mj ω < 2)
    (ψ : ℤ → 𝒜 → 𝒲) (hψ : ∀ m, Measurable (ψ m))
    (Φp : (𝒜 × Xs) × 𝒜 → Xs) (hΦp : Measurable Φp) {𝒯 : Type*} [Countable 𝒯] (C₁ : ℝ≥0∞)
    (hbranch : ∀ m, ∀ᵐ p ∂(L ⊗ₘ matchKernel L (hψ m)), ∃ (Dom : 𝒯 → Set Xs)
      (Φb : 𝒯 → Xs → Xs) (Im : 𝒯 → Set Xs), (∀ T, MeasurableSet (Im T)) ∧
      Pairwise (Function.onFun Disjoint Im) ∧ (∀ T, MapsTo (Φb T) (Dom T) (Im T)) ∧
      (∀ T (E : Set Xs), MeasurableSet E → ℓ p.1 (Dom T ∩ Φb T ⁻¹' E) ≤ C₁ * ℓ p.2 E) ∧
      ∀ x, (p.1, x) ∈ Hc → ∃ T, x ∈ Dom T ∧ Φp ((p.1, x), p.2) = Φb T x)
    (β : 𝒜 × Xs → ℝ) (hβ : Measurable β) (Nn : Set (𝒜 × Xs)) (hNn : (L ⊗ₘ ℓ) Nn = 0) (C₂ : ℝ)
    (hdepth : ∀ p : (𝒜 × Xs) × 𝒜, p.1 ∈ Hc → ψ (mj (θ p.1)) p.2 = ψ (mj (θ p.1)) p.1.1 →
      (p.2, Φp p) ∉ Nn → |Wd (θ p.1) + β (p.2, Φp p)| ≤ C₂ - 2) :
    (experiment ρ u (fun ω => (mj ω, (ι ω).1)) (hmj.prodMk (measurable_fst.comp hι))
        (expKernel L ψ hψ)).map (fun q => (q.2, Φp (ι q.1, q.2))) ≤
      (C₁ * ((2 * ⌈C₂⌉₊ + 1 : ℕ) : ℝ≥0∞)) • ρ.map ι := by
  classical
  set ut : 𝒜 × Xs → ℝ := Hc.indicator fun p => u (θ p) with hutdef
  set mt : 𝒜 × Xs → ℤ := fun p => mj (θ p) with hmtdef
  have hut : Measurable ut := (hu.comp hθm).indicator hHc
  have hmt : Measurable mt := hmj.comp hθm
  have hut1 : ∀ p, ut p ≤ 1 := fun p => by
    by_cases hp : p ∈ Hc
    · rw [hutdef, indicator_of_mem hp]; exact (hu01 _).2
    · rw [hutdef, indicator_of_notMem hp]; exact zero_le_one
  -- the retained source measure in coordinates
  have hm' : (ρ.withDensity fun ω => ENNReal.ofReal (u ω)).map ι =
      (L ⊗ₘ ℓ).withDensity fun p => ENNReal.ofReal (ut p) := by
    rw [map_withDensity_eq ρ hι hθm hHc hO hHO hθ (L ⊗ₘ ℓ) hdis
      (f := fun ω => ENNReal.ofReal (u ω)) (ENNReal.measurable_ofReal.comp hu) (fun ω hω => by
        simp only [huH ω hω, ENNReal.ofReal_zero])]
    congr 1
    funext p
    by_cases hp : p ∈ Hc
    · simp [hutdef, hp]
    · simp [hutdef, hp]
  have hexp0 := experiment_map_eq ρ hu (H := ι ⁻¹' Hc) huH hι hmj hut hmt
    (fun ω hω => by simp only [hmtdef, hθ ω hω]) L ℓ (fun m => matchKernel L (hψ m))
    (expKernel L ψ hψ) (fun m a => rfl) hm'
  -- the matched pairs (the kernel is supported on the exact fiber)
  set um : ℤ → (𝒜 × Xs) × 𝒜 → ℝ≥0∞ := fun m p =>
    termDens ut mt m p * {p : (𝒜 × Xs) × 𝒜 | ψ m p.2 = ψ m p.1.1}.indicator 1 p with humdef
  have hMm : ∀ m, MeasurableSet {p : (𝒜 × Xs) × 𝒜 | ψ m p.2 = ψ m p.1.1} := fun m =>
    measurableSet_eq_fun ((hψ m).comp measurable_snd)
      ((hψ m).comp (measurable_fst.comp measurable_fst))
  have hexp : (experiment ρ u (fun ω => (mj ω, (ι ω).1)) (hmj.prodMk (measurable_fst.comp hι))
        (expKernel L ψ hψ)).map (fun q => (ι q.1, q.2)) =
      Measure.sum (fun m : ℤ => ((L ⊗ₘ ℓ) ⊗ₘ ((matchKernel L (hψ m)).prodMkRight Xs)).withDensity
        (um m)) := by
    rw [hexp0]
    congr 1
    funext m
    refine withDensity_congr_ae ?_
    have hfib := ae_compProd_prodMkRight (L := L) (ℓ := ℓ) (K := matchKernel L (hψ m))
      (P := fun p => ψ m p.2 = ψ m p.1)
      (measurableSet_eq_fun ((hψ m).comp measurable_snd) ((hψ m).comp measurable_fst))
      (ae_matchKernel_fiber L (hψ m))
    filter_upwards [hfib] with p hp
    have hpM : p ∈ {p : (𝒜 × Xs) × 𝒜 | ψ m p.2 = ψ m p.1.1} := hp
    simp only [humdef, indicator_of_mem hpM, Pi.one_apply, mul_one]
  -- the retained pairs at the prescribed integer
  set Ret : ℤ → Set ((𝒜 × Xs) × 𝒜) := fun m =>
    {p | 0 < ut p.1} ∩ {p | mt p.1 = m} ∩ {p | ψ m p.2 = ψ m p.1.1} with hRetdef
  have hRet : ∀ m, MeasurableSet (Ret m) := fun m =>
    ((measurableSet_lt measurable_const (hut.comp measurable_fst)).inter
      (hmt.comp measurable_fst (measurableSet_singleton m))).inter (hMm m)
  have hRetHc : ∀ m p, p ∈ Ret m → p.1 ∈ Hc := by
    intro m p hp
    by_contra h
    have := hp.1.1
    simp only [mem_ofPred_eq, hutdef, indicator_of_notMem h, lt_self_iff_false] at this
  have hum : ∀ m p, um m p ≤ (Ret m).indicator 1 p := by
    intro m p
    by_cases hp : p ∈ Ret m
    · rw [indicator_of_mem hp, Pi.one_apply, humdef]
      simp only [termDens]
      calc ENNReal.ofReal (ut p.1) * {q | mt q = m}.indicator 1 p.1 *
            {p : (𝒜 × Xs) × 𝒜 | ψ m p.2 = ψ m p.1.1}.indicator 1 p ≤ 1 * 1 * 1 := by
            gcongr
            · exact ENNReal.ofReal_le_one.2 (hut1 _)
            · exact indicator_le_self' (fun _ _ => zero_le_one) _ |>.trans (by simp)
            · exact indicator_le_self' (fun _ _ => zero_le_one) _ |>.trans (by simp)
        _ = 1 := by simp
    · rw [indicator_of_notMem hp, humdef]
      simp only [termDens]
      simp only [hRetdef, mem_inter_iff, mem_ofPred_eq, not_and_or, not_lt] at hp
      rcases hp with (h | h) | h
      · simp [ENNReal.ofReal_of_nonpos h]
      · have : p.1 ∉ {q | mt q = m} := h
        simp [indicator_of_notMem this]
      · have : p ∉ {p : (𝒜 × Xs) × 𝒜 | ψ m p.2 = ψ m p.1.1} := h
        simp [indicator_of_notMem this]
  -- the slice bound from the branches (`measure_iUnion_inter_preimage_le`)
  have hslice : ∀ m, ∀ᵐ p ∂(L ⊗ₘ matchKernel L (hψ m)), ∀ E : Set Xs, MeasurableSet E →
      ℓ p.1 {x | ((p.1, x), p.2) ∈ Ret m ∧ Φp ((p.1, x), p.2) ∈ E} ≤ C₁ * ℓ p.2 E := by
    intro m
    filter_upwards [hbranch m] with p ⟨Dom, Φb, Im, hIm, hdisj, hmaps, hJac, hcov⟩ E hE
    refine le_trans (measure_mono ?_) (measure_iUnion_inter_preimage_le (ℓ p.1) (ℓ p.2) C₁ Dom
      Φb Im hIm hdisj hmaps hJac E hE)
    rintro x ⟨hxR, hxE⟩
    obtain ⟨T, hxT, hΦ⟩ := hcov x (hRetHc m _ hxR)
    exact mem_iUnion.2 ⟨T, hxT, by rw [mem_preimage, ← hΦ]; exact hxE⟩
  have hW : ∀ m p, p ∈ Ret m → 0 ≤ Wd (θ p.1) - m ∧ Wd (θ p.1) - m < 2 := by
    intro m p hp
    have hm : mj (θ p.1) = m := hp.1.2
    rw [← hm]; exact hmjs _
  have hdep : ∀ m p, p ∈ Ret m → (p.2, Φp p) ∉ Nn → |Wd (θ p.1) + β (p.2, Φp p)| ≤ C₂ - 2 := by
    intro m p hp hpN
    have hm : mj (θ p.1) = m := hp.1.2
    refine hdepth p (hRetHc m p hp) ?_ hpN
    rw [hm]; exact hp.2
  have hlemma := corrected_partner_le L ℓ (fun m => matchKernel L (hψ m))
    (fun m => bind_matchKernel L (hψ m)) Ret hRet Φp hΦp um hum C₁ hslice
    (fun p => Wd (θ p)) hW β hβ Nn hNn C₂ hdep
  have hm : L ⊗ₘ ℓ ≤ ρ.map ι := by rw [hdis]; exact Measure.restrict_le_self
  exact partner_law_le _ ι hι ρ L ℓ (fun m => matchKernel L (hψ m)) um Φp hΦp _ hlemma hexp hm

end PartnerLaw

/-! ## The charts of Section 8.1 and the experiment (8.1) -/

section Model

/-- the data revealed at a visit: the matching integer computed from the record `r = ⌊W_J⌋` and
the history, and the plaque label of the earlier point -/
noncomputable def dataOf {X 𝒜 Xs : Type*} (W : ℕ → X → ℝ) (Bst : ℝ) (Hs : ℕ → Set X)
    (ι : ℕ → X → 𝒜 × Xs) (N j : ℕ) (r : ℤ) (ω : X) : ℤ × 𝒜 :=
  (r + ⌊W j ω - W (firstHit (cls (nb Bst N) N (j % nb Bst N)) Hs ω) ω⌋, (ι j ω).1)

/-- **The charts of the matching experiment (Section 8.1), at all visits `j` and cutoffs `N`.**
`X` is the space of sources with the original terminal probability measure `ρ`, `W j` the depth
`W_j = -log D_j` at the visit `j` (on the stratum: built from the canonical flag of Corollary 5.9).
All fields are (D) objects of Section 8.1, (G) flat geometry of the actual surfaces, or Lemma 8.4;
see the docstrings. No field is a conclusion of Lemmas 8.2, 8.5, 8.7 or 8.8. -/
structure ChartData {X : Type} [mX : MeasurableSpace X] (ρ : Measure X) (W : ℕ → X → ℝ)
    (Bst : ℝ) where
  /-- (D) plaque data: "Denote by `𝒜` the standard Borel space of plaque data `a` ... one may take
  the ambient product of row, component, probability, plane and frame spaces" -/
  𝒜 : Type
  [m𝒜 : MeasurableSpace 𝒜]
  [t𝒜 : TopologicalSpace 𝒜]
  [p𝒜 : PolishSpace 𝒜]
  [b𝒜 : BorelSpace 𝒜]
  [n𝒜 : Nonempty 𝒜]
  /-- (D) first-row coordinates of the points of a section -/
  Xs : Type
  [mXs : MeasurableSpace Xs]
  [tXs : TopologicalSpace Xs]
  [pXs : PolishSpace Xs]
  [bXs : BorelSpace Xs]
  /-- (D) the matching bins: "`ψ_m(a)` the tuple consisting of `η`, the common patch indices and
  the matching bins at the prescribed integer `m`" -/
  𝒲 : Type
  [m𝒲 : MeasurableSpace 𝒲]
  [s𝒲 : StandardBorelSpace 𝒲]
  /-- (D) the earlier point `(a, x)` of a source at time `-j`: "At a source `ω = (a,x)`" -/
  ι : ℕ → X → 𝒜 × Xs
  hι : ∀ j, Measurable (ι j)
  /-- (G) "At a source `ω = (a,x)` the trajectory, hence its history, is determined by transport
  to time zero" (the inverse on the hits) -/
  θ : ℕ → 𝒜 × Xs → X
  hθm : ∀ j, Measurable (θ j)
  /-- (D) the hit region in coordinates: "A hit `H_j` requires that the earlier label belongs to
  the patch and `z ∈ I`" (all patches of the countable family together) -/
  Hc : ℕ → Set (𝒜 × Xs)
  hHc : ∀ j, MeasurableSet (Hc j)
  /-- (G) -/
  hθ : ∀ j, ∀ ω ∈ ι j ⁻¹' Hc j, θ j (ι j ω) = ω
  /-- (G) "Thus any inner point is covered ... A finite family suffices on the retained compact
  sets": the patches of the countable family cover the earlier points almost surely -/
  hHc_ae : ∀ j, ρ (ι j ⁻¹' (Hc j)ᶜ) = 0
  /-- (D) "the outer label measure for the full sections meeting a fixed inner region" -/
  Outer : ℕ → Set (𝒜 × Xs)
  hO : ∀ j, MeasurableSet (Outer j)
  hHO : ∀ j, Hc j ⊆ Outer j
  /-- (D) "Disintegrating the restriction of `ρ_j` to the outer sections gives
  `d𝔪_j(a,x) = L_j(da) ℓ_a(dx)`", `ℓ_a` "normalized flat section volume" -/
  L : ℕ → Measure 𝒜
  [fL : ∀ j, IsFiniteMeasure (L j)]
  ℓ : ℕ → Kernel 𝒜 Xs
  [mℓ : ∀ j, IsMarkovKernel (ℓ j)]
  hdis : ∀ j, L j ⊗ₘ ℓ j = (ρ.map (ι j)).restrict (Outer j)
  /-- (D) the depths are measurable functions of the source -/
  hW : ∀ i, Measurable (W i)
  /-- (D) the matching bins at the prescribed integer (they may vary with `N`) -/
  ψ : ℕ → ℕ → ℤ → 𝒜 → 𝒲
  hψ : ∀ N j m, Measurable (ψ N j m)
  /-- (D) the late visits ("At fixed widths the starting index can depend on the widths") -/
  j₀ : ℕ
  /-- (D) the corrected partner row `x'` (Section 8.3), "computed after this draw" -/
  Φp : ℕ → ℕ → (𝒜 × Xs) × 𝒜 → Xs
  hΦp : ∀ N j, Measurable (Φp N j)
  /-- (G) the countable deck system of transport matrices -/
  𝒯 : Type
  [c𝒯 : Countable 𝒯]
  /-- (G) "`C_1` bounds the inverse section Jacobian times the ratio of the two normalizing
  volumes" -/
  C₁ : ℝ≥0∞
  hC₁ : C₁ ≠ ⊤
  /-- (G) proof of Lemma 8.5: "On the earlier chart the time-`j` map with target in the terminal
chart has a countable Borel partition by the transport matrix ... let `Φ_T` denote the projective
section map ... The images of the retained domains for distinct `T` are disjoint ... The branch
images can be tested by the explicit inverse on its domain"; the Jacobian bound of one branch is in
`Sec08_Matching/LinearCorrection.lean` -/
  hbranch : ∀ N j m, j₀ ≤ j → ∀ᵐ p ∂(L j ⊗ₘ matchKernel (L j) (hψ N j m)),
    ∃ (Dom : 𝒯 → Set Xs) (Φb : 𝒯 → Xs → Xs) (Im : 𝒯 → Set Xs), (∀ T, MeasurableSet (Im T)) ∧
      Pairwise (Function.onFun Disjoint Im) ∧ (∀ T, MapsTo (Φb T) (Dom T) (Im T)) ∧
      (∀ T (E : Set Xs), MeasurableSet E → ℓ j p.1 (Dom T ∩ Φb T ⁻¹' E) ≤ C₁ * ℓ j p.2 E) ∧
      ∀ x, (p.1, x) ∈ Hc j → ∃ T, x ∈ Dom T ∧ Φp N j ((p.1, x), p.2) = Φb T x
  /-- (G) `β(a', x') = log(d b_j')`: "Here `b_j'` is computed on the actual partner orbit in the
  fixed frames ... independent of the source once the partner is specified" -/
  β : ℕ → ℕ → 𝒜 × Xs → ℝ
  hβ : ∀ N j, Measurable (β N j)
  /-- (D) "exceptional partner set of zero section volume" -/
  Nexc : ℕ → ℕ → Set (𝒜 × Xs)
  hNexc : ∀ N j, (L j ⊗ₘ ℓ j) (Nexc N j) = 0
  /-- **Lemma 8.4** at matched pairs ("`b_j' ≍ b_j` on a fixed small common row patch at late
  visits"), in the form "`|m + log(d b_j')| ≤ 2 + |log(b_j'/b_j)| ≤ C_2`" -/
  C₂ : ℝ
  hdepth : ∀ N j, j₀ ≤ j → ∀ p : (𝒜 × Xs) × 𝒜, p.1 ∈ Hc j →
    ψ N j (mjOf W Bst (fun i => ι i ⁻¹' Hc i) N j (θ j p.1)) p.2 =
      ψ N j (mjOf W Bst (fun i => ι i ⁻¹' Hc i) N j (θ j p.1)) p.1.1 →
    (p.2, Φp N j p) ∉ Nexc N j → |W j (θ j p.1) + β N j (p.2, Φp N j p)| ≤ C₂ - 2

attribute [instance] ChartData.m𝒜 ChartData.t𝒜 ChartData.p𝒜 ChartData.b𝒜 ChartData.n𝒜
  ChartData.mXs ChartData.tXs ChartData.pXs ChartData.bXs ChartData.m𝒲 ChartData.s𝒲
  ChartData.fL ChartData.mℓ ChartData.c𝒯

namespace ChartData

variable {X : Type} [MeasurableSpace X] {ρ : Measure X} {W : ℕ → X → ℝ} {Bst : ℝ}
  (D : ChartData ρ W Bst)

/-- the hit events `H_j` -/
def Hs (i : ℕ) : Set X := D.ι i ⁻¹' D.Hc i

end ChartData

/-- **The data of the first-row estimate (Section 8.2, Lemma 8.2).** -/
structure FirstRowData {X : Type} [mX : MeasurableSpace X] {ρ : Measure X} {W : ℕ → X → ℝ}
    {Bst : ℝ} (D : ChartData ρ W Bst) where
  /-- (D) "Subdivide `I` into `N^p` equal cubes and call the cell at a hit `C_j`" (here
  `(N+1)^{p+1}` cells, `p + 1 = dim D - 1`) -/
  p : ℕ
  cell : (N : ℕ) → ℕ → X → (Fin (p + 1) → Fin (N + 1))
  hcell : ∀ N j, Measurable (cell N j)
  /-- (D) the record `𝖡 = ⌊W_J⌋` of a class, with (G) its finite range: "Hodge distortion,
  compact comparison at a hit and the terminal norm convention give `|W_J| ≤ 2N + O(1)`" -/
  nrec : ℕ → ℕ
  hrec1 : ∀ N, 1 ≤ nrec N
  dec : (N : ℕ) → Fin (nrec N) → ℤ
  B : (N : ℕ) → ℕ → X → Fin (nrec N)
  hBm : ∀ N c, Measurable (B N c)
  hBW : ∀ N c ω, dec N (B N c ω) = ⌊W (firstHit (cls (nb Bst N) N c) D.Hs ω) ω⌋
  Crec : ℝ
  hCrec : 1 ≤ Crec
  hrec : ∀ N, (nrec N : ℝ) ≤ Crec * (N + 2)
  /-- (D) "Work separately on the indices in each residue class modulo `b`, from largest to
  smallest" -/
  jc : ℕ → ℕ → ℕ → ℕ
  hjc : ∀ N c, c < nb Bst N → Set.BijOn (jc N c)
    ((Finset.range (cls (nb Bst N) N c).card : Finset ℕ) : Set ℕ) (cls (nb Bst N) N c : Set ℕ)
  /-- (D) "In each class reveal the hit indicator, then on a hit the exact current label and the
  transition matrix from the preceding hit ... Denote the history up to this point by `𝓕_j`.
  Finally reveal `C_j` and continue" -/
  Fh : ℕ → ℕ → ℕ → MeasurableSpace X
  hFmono : ∀ N c, Monotone (Fh N c)
  hFle : ∀ N c k, Fh N c k ≤ mX
  hHF : ∀ N c k, k < (cls (nb Bst N) N c).card → MeasurableSet[Fh N c k] (D.Hs (jc N c k))
  hCF : ∀ N c k, k < (cls (nb Bst N) N c).card →
    Measurable[Fh N c (k + 1)] (cell N (jc N c k))
  /-- (D + G (8.5)) "the difference in (8.5) is `𝓕_j`-measurable", the label is revealed -/
  hvF : ∀ N c k (b : Fin (nrec N)), k < (cls (nb Bst N) N c).card →
    Measurable[Fh N c k] (dataOf W Bst D.Hs D.ι N (jc N c k) (dec N b))
  /-- (G) step "Comparison with the history alone": the exchangeable coupling `z ↦ z̃` gives
  `‖𝓛(C_j, f_j) - Unif ⊗ 𝓛(f_j)‖ ≤ Pr(H_j, f_j ≠ f̃_j) ≪ N^{-2}`, "uniform in `j`" -/
  εh : ℕ → ℕ → ℝ≥0∞
  Chist : ℝ
  hChist : 0 ≤ Chist
  hεh : ∀ N j, 1 ≤ N → εh N j ≤ ENNReal.ofReal (Chist / N ^ 2)
  hhist : ∀ N c k, k < (cls (nb Bst N) N c).card →
    HistoryTV (Fh N c k) ρ (D.Hs (jc N c k)) (cell N (jc N c k)) (εh N (jc N c k))

end Model

end StratumSkel

end RationalBilliards
