/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C15_LevelStructure
import RationalBilliards.Strata.C16_LinearMapAtZero

/-!
# Construction of a stratum, 17: linear maps near `1` act on the structures of one smooth surface

`B ω` is not a translation structure on the smooth surface `S₀`: near a zero of order `k` its
natural coordinate `(B z ^ (k + 1)) ^ (1 / (k + 1))` is not smooth.  With the map of
`Strata/C16_LinearMapAtZero.lean` near each zero:

* **`exists_twist`**: there is a neighbourhood of `1` in the matrices such that for every `B` in it
  and every structure `a` on `S₀` there are a structure `b` on the same smooth surface, near `a`,
  and an affine homeomorphism `a → b` with derivative `B` (tex 748–752) that is trivial on
  `H₁(S₀, Σ; ℤ/3)`; the relative periods of `b` are `B` times those of `a`.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat13

set_option linter.unusedSectionVars false

/-! ### Matrices as linear maps of the plane -/

/-- (D) the real-linear map of a matrix -/
noncomputable def lm (B : Matrix (Fin 2) (Fin 2) ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (⟨B 0 0, B 1 0⟩ : ℂ) + Complex.imCLM.smulRight (⟨B 0 1, B 1 1⟩ : ℂ)

lemma lm_re (B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) : (lm B z).re = B 0 0 * z.re + B 0 1 * z.im := by
  simp [lm, mul_comm]

lemma lm_im (B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) : (lm B z).im = B 1 0 * z.re + B 1 1 * z.im := by
  simp [lm, mul_comm]

lemma lm_vec (B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    B.mulVec ![z.re, z.im] = ![(lm B z).re, (lm B z).im] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lm_re, lm_im]

lemma lm_mul (B B' : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) : lm (B * B') z = lm B (lm B' z) := by
  apply Complex.ext
  · simp only [lm_re, lm_im, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp only [lm_re, lm_im, Matrix.mul_apply, Fin.sum_univ_two]; ring

lemma lm_one (z : ℂ) : lm 1 z = z := by
  apply Complex.ext
  · simp [lm_re]
  · simp [lm_im]

lemma continuous_lm : Continuous lm := by
  have h : ∀ i j : Fin 2, Continuous fun B : Matrix (Fin 2) (Fin 2) ℝ => B i j := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  have e : lm = fun B => B 0 0 • Complex.reCLM.smulRight (1 : ℂ) +
      B 1 0 • Complex.reCLM.smulRight Complex.I + (B 0 1 • Complex.imCLM.smulRight (1 : ℂ) +
        B 1 1 • Complex.imCLM.smulRight Complex.I) := by
    funext B; ext z
    apply Complex.ext
    · simp [lm_re]
    · simp [lm_im]
  rw [e]
  exact (((h 0 0).smul continuous_const).add ((h 1 0).smul continuous_const)).add
    (((h 0 1).smul continuous_const).add ((h 1 1).smul continuous_const))

/-! ### Forms composed with linear maps -/

section Post

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- (D) a linear map applied to the values of a form -/
noncomputable def post (L : ℂ →L[ℝ] ℂ) (ξ : FF S) : FF S := fun x => L.comp (ξ x)

lemma isCl_post (L : ℂ →L[ℝ] ℂ) {ξ : FF S} (h : IsCl ξ) : IsCl (post L ξ) := fun x => by
  obtain ⟨f, hf, hfd⟩ := h x
  refine ⟨fun y => L (f y), (L.contDiff.contMDiff.contMDiffAt).comp x hf, ?_⟩
  filter_upwards [hfd] with y hy using hy.outer L.hasFDerivAt

lemma fP_post (L : ℂ →L[ℝ] ℂ) {ξ : FF S} (h : IsCl ξ) {δ : ℝ → S}
    (hδ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ) : fP (post L ξ) δ = L (fP ξ δ) :=
  L.intervalIntegral_comp_comm ((h.continuous_fv hδ).intervalIntegrable _ _)

end Post

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-! ### Discs at the zeros -/

/-- (D) disjoint discs of natural coordinates at the marked points -/
structure Dsc (a : TranslationStructure S₀ p₀ κ) where
  /-- the coordinates -/
  c : Fin m → OpenPartialHomeomorph S₀ ℂ
  /-- the radii -/
  ρ : Fin m → ℝ
  pos : ∀ i, 0 < ρ i
  sub : ∀ i, ball 0 (ρ i) ⊆ (c i).target
  mem : ∀ i, p₀ i ∈ (c i).source
  zero : ∀ i, c i (p₀ i) = 0
  hd : ∀ i, ∀ y ∈ (c i).source, ‖c i y‖ < ρ i → HD (fun y => c i y ^ (κ i + 1)) (cv a y) y
  c1 : ∀ i, ∀ y ∈ (c i).source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (c i) y
  cs : ∀ i, ∀ z ∈ (c i).target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (c i).symm z
  disj : ∀ i j, ∀ y, y ∈ (c i).source → ‖c i y‖ < ρ i → y ∈ (c j).source → ‖c j y‖ < ρ j → i = j

lemma exists_dsc (hinj : Function.Injective p₀) (a : TranslationStructure S₀ p₀ κ)
    {O : Fin m → Set S₀} (hO : ∀ i, O i ∈ 𝓝 (p₀ i)) :
    ∃ D : Dsc a, ∀ i y, y ∈ (D.c i).source → ‖D.c i y‖ < D.ρ i → y ∈ O i := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural a
  obtain ⟨U, hU, hUd⟩ := (finite_range p₀).t2_separation
  have h1 : ∀ i, ∃ r > 0, r ≤ 𝓛.δ (p₀ i) ∧
      ∀ z ∈ ball (0 : ℂ) r, (𝓛.c (p₀ i)).symm z ∈ U (p₀ i) ∩ O i := fun i => by
    have h2 : Tendsto (𝓛.c (p₀ i)).symm (𝓝 0) (𝓝 (p₀ i)) := by
      have := (𝓛.continuousAt_symm (p₀ i) (mem_ball_self (𝓛.δ_pos _))).tendsto
      rwa [𝓛.symm_zero] at this
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
      (h2.eventually (inter_mem ((hU (p₀ i)).2.mem_nhds (hU (p₀ i)).1) (hO i)))
    exact ⟨min r (𝓛.δ (p₀ i)), lt_min hr (𝓛.δ_pos _), min_le_right _ _,
      fun z hz => hb z (ball_subset_ball (min_le_left _ _) hz)⟩
  choose ρ hρ hρδ hρU using h1
  have hk : ∀ i, 𝓛.k (p₀ i) = κ i := fun i => by rw [h𝓛.1, ordFun_marked hinj]
  refine ⟨⟨fun i => 𝓛.c (p₀ i), ρ, hρ, fun i => (ball_subset_ball (hρδ i)).trans (𝓛.ball_sub _),
    fun i => 𝓛.mem _, fun i => 𝓛.c_self _, fun i y hy hyr => ?_,
    fun i y hy => contMDiffAt_nat a (h𝓛.2 _).1 hy,
    fun i z hz => contMDiffAt_nat_symm a (h𝓛.2 _).1 hz, fun i j y h1 h2 h3 h4 => ?_⟩,
    fun i y h1 h2 => ?_⟩
  · have := hd_natural h𝓛 (p₀ i) hy (mem_ball_zero_iff.2 (hyr.trans_le (hρδ i)))
    rwa [hk] at this
  · by_contra hij
    have a1 := (hρU i _ (mem_ball_zero_iff.2 h2)).1
    have a2 := (hρU j _ (mem_ball_zero_iff.2 h4)).1
    rw [(𝓛.c (p₀ i)).left_inv h1] at a1
    rw [(𝓛.c (p₀ j)).left_inv h3] at a2
    exact disjoint_left.1 (hUd (mem_range_self i) (mem_range_self j) fun h => hij (hinj h)) a1 a2
  · have a1 := (hρU i _ (mem_ball_zero_iff.2 h2)).2
    rwa [(𝓛.c (p₀ i)).left_inv h1] at a1

namespace Dsc

variable {a : TranslationStructure S₀ p₀ κ} (D : Dsc a)

/-- (D) the open disc -/
def E (i : Fin m) : Set S₀ := {y | y ∈ (D.c i).source ∧ ‖D.c i y‖ < D.ρ i}

/-- (D) the closed disc of half the radius -/
noncomputable def F (i : Fin m) : Set S₀ := (D.c i).symm '' closedBall 0 (D.ρ i / 2)

/-- (D) the scale of the twist -/
noncomputable def s (i : Fin m) : ℝ := (D.ρ i / 2) ^ (κ i + 1)

lemma s_pos (i : Fin m) : 0 < D.s i := pow_pos (half_pos (D.pos i)) _

lemma isOpen_E (i : Fin m) : IsOpen (D.E i) := by
  have h : D.E i = (D.c i).source ∩ D.c i ⁻¹' ball 0 (D.ρ i) := by
    ext y; simp [E]
  rw [h]; exact (D.c i).isOpen_inter_preimage isOpen_ball

lemma half_sub (i : Fin m) : closedBall (0 : ℂ) (D.ρ i / 2) ⊆ (D.c i).target :=
  (closedBall_subset_ball (half_lt_self (D.pos i))).trans (D.sub i)

lemma isClosed_F (i : Fin m) : IsClosed (D.F i) :=
  ((isCompact_closedBall _ _).image_of_continuousOn
    ((D.c i).continuousOn_symm.mono (D.half_sub i))).isClosed

lemma F_sub (i : Fin m) : D.F i ⊆ D.E i := by
  rintro _ ⟨z, hz, rfl⟩
  have h1 := D.half_sub i hz
  refine ⟨(D.c i).map_target h1, ?_⟩
  rw [(D.c i).right_inv h1]
  exact (mem_closedBall_zero_iff.1 hz).trans_lt (half_lt_self (D.pos i))

lemma mem_F {i : Fin m} {y : S₀} (hy : y ∈ D.E i) (h : ‖D.c i y‖ ≤ D.ρ i / 2) : y ∈ D.F i :=
  ⟨D.c i y, mem_closedBall_zero_iff.2 h, (D.c i).left_inv hy.1⟩

lemma out_F {i : Fin m} {y : S₀} (hy : y ∈ D.E i) (h : y ∉ D.F i) :
    D.s i ≤ ‖D.c i y‖ ^ (κ i + 1) :=
  pow_le_pow_left₀ (half_pos (D.pos i)).le (not_lt.1 fun h1 => h (D.mem_F hy h1.le)) _

lemma pt_mem (i : Fin m) : p₀ i ∈ D.E i := ⟨D.mem i, by rw [D.zero, norm_zero]; exact D.pos i⟩

lemma isOpen_out : IsOpen (⋃ i, D.F i)ᶜ := (isClosed_iUnion_of_finite D.isClosed_F).isOpen_compl

/-- the only marked point of a disc is the centre -/
lemma notMem_range {i : Fin m} {y : S₀} (hy : y ∈ D.E i) (h : y ∉ range p₀) : D.c i y ≠ 0 :=
  fun h1 => by
  refine h ⟨i, ?_⟩
  rw [← (D.c i).left_inv (D.mem i), D.zero, ← h1, (D.c i).left_inv hy.1]

variable (M : ℂ →L[ℝ] ℂ)

open Classical in
/-- (D) the twist: the lift of `1 - M` in the discs, the identity outside -/
noncomputable def tm (y : S₀) : S₀ :=
  if h : ∃ i, y ∈ D.E i then
    (D.c h.choose).symm (tw (κ h.choose + 1) M (D.s h.choose) (D.c h.choose y)) else y

lemma tm_in {i : Fin m} {y : S₀} (hy : y ∈ D.E i) :
    D.tm M y = (D.c i).symm (tw (κ i + 1) M (D.s i) (D.c i y)) := by
  have h : ∃ i, y ∈ D.E i := ⟨i, hy⟩
  have h1 : h.choose = i := D.disj _ _ y h.choose_spec.1 h.choose_spec.2 hy.1 hy.2
  rw [tm, dif_pos h, h1]

lemma tm_out {y : S₀} (hy : y ∉ ⋃ i, D.F i) : D.tm M y = y := by
  by_cases h : ∃ i, y ∈ D.E i
  · obtain ⟨i, hi⟩ := h
    rw [D.tm_in M hi, tw_out (D.s_pos i) (Nat.succ_ne_zero _)
      (D.out_F hi fun h => hy (mem_iUnion.2 ⟨i, h⟩)), (D.c i).left_inv hi.1]
  · rw [tm, dif_neg h]

lemma tm_pt (i : Fin m) : D.tm M (p₀ i) = p₀ i := by
  rw [D.tm_in M (D.pt_mem i), D.zero, tw_zero (Nat.succ_ne_zero _), ← D.zero i,
    (D.c i).left_inv (D.mem i)]

variable {M} (hM : ‖M‖ * cth ≤ 1 / 2)

include hM

lemma tw_ball {i : Fin m} {z : ℂ} (hz : ‖z‖ < D.ρ i) :
    ‖tw (κ i + 1) M (D.s i) z‖ < D.ρ i := by
  by_cases h : D.s i ≤ ‖z‖ ^ (κ i + 1)
  · rw [tw_out (D.s_pos i) (Nat.succ_ne_zero _) h]; exact hz
  · have h1 := tw_lt (D.s_pos i) hM (Nat.succ_ne_zero _) (not_le.1 h)
    have h2 := lt_of_pow_lt_pow_left₀ _ (half_pos (D.pos i)).le h1
    exact h2.trans (half_lt_self (D.pos i))

lemma tm_mem {i : Fin m} {y : S₀} (hy : y ∈ D.E i) : D.tm M y ∈ D.E i ∧
    D.c i (D.tm M y) = tw (κ i + 1) M (D.s i) (D.c i y) := by
  have h1 := D.tw_ball hM hy.2
  have h2 := D.sub i (mem_ball_zero_iff.2 h1)
  rw [D.tm_in M hy]
  refine ⟨⟨(D.c i).map_target h2, ?_⟩, (D.c i).right_inv h2⟩
  rwa [(D.c i).right_inv h2]

lemma tm_inj : Function.Injective (D.tm M) := by
  have key : ∀ y y', D.tm M y = D.tm M y' → ∀ i, y ∈ D.E i → y = y' := by
    intro y y' h i hi
    obtain ⟨h1, h2⟩ := D.tm_mem hM hi
    by_cases h' : ∃ j, y' ∈ D.E j
    · obtain ⟨j, hj⟩ := h'
      obtain ⟨h3, h4⟩ := D.tm_mem hM hj
      rw [← h] at h3 h4
      obtain rfl : i = j := D.disj _ _ _ h1.1 h1.2 h3.1 h3.2
      rw [h2] at h4
      exact (D.c i).injOn hi.1 hj.1 (tw_inj (D.s_pos i) hM (Nat.succ_ne_zero _) h4)
    · have h3 : D.tm M y' = y' := by rw [tm, dif_neg h']
      rw [h, h3] at h1
      exact absurd ⟨i, h1⟩ h'
  intro y y' h
  by_cases h1 : ∃ i, y ∈ D.E i
  · obtain ⟨i, hi⟩ := h1; exact key y y' h i hi
  · by_cases h2 : ∃ i, y' ∈ D.E i
    · obtain ⟨i, hi⟩ := h2; exact (key y' y h.symm i hi).symm
    · rwa [tm, dif_neg h1, tm, dif_neg h2] at h

lemma tm_surj : Function.Surjective (D.tm M) := by
  intro y
  by_cases h1 : ∃ i, y ∈ D.E i
  · obtain ⟨i, hi⟩ := h1
    obtain ⟨z, hz⟩ := tw_surj (D.s_pos i) hM (Nat.succ_ne_zero (κ i)) (D.c i y)
    have h2 : ‖z‖ < D.ρ i := by
      by_cases h : D.s i ≤ ‖z‖ ^ (κ i + 1)
      · rw [tw_out (D.s_pos i) (Nat.succ_ne_zero _) h] at hz
        rw [hz]; exact hi.2
      · exact (lt_of_pow_lt_pow_left₀ _ (half_pos (D.pos i)).le (not_le.1 h)).trans
          (half_lt_self (D.pos i))
    have h3 := D.sub i (mem_ball_zero_iff.2 h2)
    have h4 : (D.c i).symm z ∈ D.E i :=
      ⟨(D.c i).map_target h3, by rwa [(D.c i).right_inv h3]⟩
    exact ⟨_, by rw [D.tm_in M h4, (D.c i).right_inv h3, hz, (D.c i).left_inv hi.1]⟩
  · exact ⟨y, by rw [tm, dif_neg h1]⟩

/-- the twists for the multiples of `M` are continuous together -/
lemma continuous_tm : Continuous fun q : unitInterval × S₀ => D.tm ((q.1 : ℝ) • M) q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t, y⟩ => ?_
  by_cases h : ∃ i, y ∈ D.E i
  · obtain ⟨i, hi⟩ := h
    have hM' : ‖(t : ℝ) • M‖ * cth ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg t.2.1]
      have h1 : 0 ≤ ‖M‖ * cth := mul_nonneg (norm_nonneg _) (zero_le_one.trans one_le_cth)
      calc (t : ℝ) * ‖M‖ * cth = t * (‖M‖ * cth) := by ring
        _ ≤ 1 * (‖M‖ * cth) := mul_le_mul_of_nonneg_right t.2.2 h1
        _ ≤ 1 / 2 := by rw [one_mul]; exact hM
    have h1 : ContinuousAt (fun q : unitInterval × S₀ => (D.c i).symm
        (tw (κ i + 1) ((q.1 : ℝ) • M) (D.s i) (D.c i q.2))) (t, y) := by
      have h2 : ContinuousAt (fun q : unitInterval × S₀ => (q.1, D.c i q.2)) (t, y) :=
        continuousAt_fst.prodMk (((D.c i).continuousAt hi.1).comp continuousAt_snd)
      have h3 := (continuous_tw (D.s_pos i) hM (Nat.succ_ne_zero (κ i))).continuousAt
        (x := (t, D.c i y))
      have h4 : ContinuousAt (fun q : unitInterval × S₀ =>
          tw (κ i + 1) ((q.1 : ℝ) • M) (D.s i) (D.c i q.2)) (t, y) :=
        ContinuousAt.comp (g := fun q : unitInterval × ℂ => tw (κ i + 1) ((q.1 : ℝ) • M) (D.s i) q.2)
          (f := fun q : unitInterval × S₀ => (q.1, D.c i q.2)) h3 h2
      exact ContinuousAt.comp ((D.c i).continuousAt_symm
        (D.sub i (mem_ball_zero_iff.2 (D.tw_ball hM' hi.2)))) h4
    refine h1.congr ?_
    filter_upwards [continuousAt_snd.eventually ((D.isOpen_E i).mem_nhds hi)] with q hq
    exact (D.tm_in _ hq).symm
  · have h1 : y ∈ (⋃ i, D.F i)ᶜ := fun h1 => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h1; exact h ⟨i, D.F_sub i hi⟩
    refine continuousAt_snd.congr ?_
    filter_upwards [continuousAt_snd.eventually (D.isOpen_out.mem_nhds h1)] with q hq
    exact (D.tm_out _ hq).symm

/-- (D) the twist as a homeomorphism -/
noncomputable def tmh : S₀ ≃ₜ S₀ :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (D.tm M) ⟨D.tm_inj hM, D.tm_surj hM⟩) (by
      have h1 := (D.continuous_tm hM).comp (continuous_const (y := (1 : unitInterval)).prodMk
        continuous_id)
      have e : D.tm M = fun y => D.tm (((1 : unitInterval) : ℝ) • M) y := by simp
      change Continuous (D.tm M)
      rw [e]; exact h1)

lemma tmh_apply (y : S₀) : D.tmh hM y = D.tm M y := rfl

lemma levT_tmh : LevT p₀ (D.tmh hM) := by
  have h1 := levT_of_homotopy (p₀ := p₀) (D.continuous_tm hM) (fun x => by
    simp only [Set.Icc.coe_zero, zero_smul]
    by_cases h : ∃ i, x ∈ D.E i
    · obtain ⟨i, hi⟩ := h
      rw [D.tm_in _ hi, tw, tq]
      simp [(D.c i).left_inv hi.1]
    · rw [tm, dif_neg h]) (fun s i => D.tm_pt _ i)
  have e : (D.tmh hM : S₀ → S₀) = fun y => D.tm (((1 : unitInterval) : ℝ) • M) y := by
    funext y; rw [tmh_apply]; simp
  rw [e]; exact h1

omit hM

/-! ### The cut-off primitive -/

open Classical in
/-- (D) the cut-off primitive of the form at the zeros -/
noncomputable def Hf (y : S₀) : ℂ :=
  if h : ∃ i, y ∈ D.E i then ths (D.s h.choose) (D.c h.choose y ^ (κ h.choose + 1)) else 0

lemma hf_in {i : Fin m} {y : S₀} (hy : y ∈ D.E i) :
    D.Hf y = ths (D.s i) (D.c i y ^ (κ i + 1)) := by
  have h : ∃ i, y ∈ D.E i := ⟨i, hy⟩
  have h1 : h.choose = i := D.disj _ _ y h.choose_spec.1 h.choose_spec.2 hy.1 hy.2
  rw [Hf, dif_pos h, h1]

lemma hf_out {y : S₀} (hy : y ∉ ⋃ i, D.F i) : D.Hf y = 0 := by
  by_cases h : ∃ i, y ∈ D.E i
  · obtain ⟨i, hi⟩ := h
    rw [D.hf_in hi, ths_out (D.s_pos i)]
    rw [norm_pow]
    exact D.out_F hi fun h => hy (mem_iUnion.2 ⟨i, h⟩)
  · rw [Hf, dif_neg h]

lemma cases (y : S₀) : (∃ i, y ∈ D.E i) ∨ y ∈ (⋃ i, D.F i)ᶜ := by
  by_cases h : ∃ i, y ∈ D.E i
  · exact Or.inl h
  · exact Or.inr fun h1 => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h1; exact h ⟨i, D.F_sub i hi⟩

lemma c1_hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 D.Hf := fun y => by
  rcases D.cases y with ⟨i, hi⟩ | h
  · have h1 : ContDiff ℝ 1 fun z : ℂ => ths (D.s i) (z ^ (κ i + 1)) :=
      (contDiff_ths (D.s_pos i)).comp (contDiff_id.pow _)
    refine (h1.contMDiff.contMDiffAt.comp y (D.c1 i y hi.1)).congr_of_eventuallyEq ?_
    filter_upwards [(D.isOpen_E i).mem_nhds hi] with z hz using D.hf_in hz
  · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [D.isOpen_out.mem_nhds h] with z hz using D.hf_out hz

lemma dm_hf_in {i : Fin m} {y : S₀} (hy : y ∈ D.E i) : dm D.Hf y =
    (fderiv ℝ th (((D.s i : ℝ) : ℂ)⁻¹ * D.c i y ^ (κ i + 1))).comp (cv a y) := by
  refine ((HD.outer (f := fun y => D.c i y ^ (κ i + 1)) (φ := ths (D.s i))
    (hasFDerivAt_ths (D.s_pos i) _) (D.hd i y hy.1 hy.2)).congr ?_).dm_eq
  filter_upwards [(D.isOpen_E i).mem_nhds hy] with z hz using D.hf_in hz

lemma dm_hf_out {y : S₀} (hy : y ∈ (⋃ i, D.F i)ᶜ) : dm D.Hf y = 0 := by
  refine ((HD.const (0 : ℂ) y).congr ?_).dm_eq
  filter_upwards [D.isOpen_out.mem_nhds hy] with z hz using D.hf_out hz

lemma dm_hf_le (y : S₀) (v : ℂ) : ‖dm D.Hf y v‖ ≤ cth * ‖cv a y v‖ := by
  rcases D.cases y with ⟨i, hi⟩ | h
  · set L : ℂ →L[ℝ] ℂ := fderiv ℝ th (((D.s i : ℝ) : ℂ)⁻¹ * D.c i y ^ (κ i + 1)) with hL
    have h1 : dm D.Hf y v = L (cv a y v) :=
      congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (D.dm_hf_in hi)
    have h2 : ‖L‖ ≤ cth := cth_bound _
    rw [h1]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  · rw [D.dm_hf_out h]
    have := one_le_cth
    change ‖(0 : ℂ)‖ ≤ _
    rw [norm_zero]; positivity

lemma hf_pt (i : Fin m) : D.Hf (p₀ i) = 0 := by
  rw [D.hf_in (D.pt_mem i), D.zero, zero_pow (Nat.succ_ne_zero _), ths_zero (D.s_pos i)]

/-- near the zeros it is a primitive of the form -/
lemma dm_hf_near (i : Fin m) : ∀ᶠ y in 𝓝 (p₀ i), dm D.Hf y = cv a y := by
  have h1 : ∀ᶠ y in 𝓝 (p₀ i), ‖D.c i y ^ (κ i + 1)‖ < D.s i / 2 := by
    have h2 : ContinuousAt (fun y => ‖D.c i y ^ (κ i + 1)‖) (p₀ i) :=
      (((D.c i).continuousAt (D.mem i)).pow _).norm
    refine h2.eventually (gt_mem_nhds ?_)
    change ‖D.c i (p₀ i) ^ (κ i + 1)‖ < _
    rw [D.zero, zero_pow (Nat.succ_ne_zero _), norm_zero]
    exact half_pos (D.s_pos i)
  filter_upwards [h1.eventually_nhds, (D.isOpen_E i).mem_nhds (D.pt_mem i)] with y h2 h3
  refine ((D.hd i y h3.1 h3.2).congr ?_).dm_eq
  filter_upwards [h2, (D.isOpen_E i).mem_nhds h3] with z a1 a2
  rw [D.hf_in a2, ths_in (D.s_pos i) a1.le]

/-- the form at the twisted point -/
lemma hd_tm (hM : ‖M‖ * cth ≤ 1 / 2) {y : S₀} (hy : y ∉ range p₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (D.tm M) y ∧
      ∀ v, cv a (D.tm M y) (dm (D.tm M) y v) = cv a y v - M (dm D.Hf y v) := by
  rcases D.cases y with ⟨i, hi⟩ | h
  · have hz := D.notMem_range hi hy
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (D.tm M) y := by
      have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1
          (fun y => tw (κ i + 1) M (D.s i) (D.c i y)) y :=
        (contDiffAt_tw (D.s_pos i) hM (Nat.succ_ne_zero _) hz).contMDiffAt.comp y
          (D.c1 i y hi.1)
      refine ((D.cs i _ (D.sub i (mem_ball_zero_iff.2 (D.tw_ball hM hi.2)))).comp y
        h2).congr_of_eventuallyEq ?_
      filter_upwards [(D.isOpen_E i).mem_nhds hi] with z hz using D.tm_in M hz
    refine ⟨h1, fun v => ?_⟩
    obtain ⟨h3, h4⟩ := D.tm_mem hM hi
    have h5 := (D.hd i _ h3.1 h3.2).comp (HD.of_contMDiffAt h1)
    have h6 := (D.hd i y hi.1 hi.2).add
      (((HD.of_contMDiffAt (D.c1_hf y)).outer M.hasFDerivAt).const_smul (-1))
    have h7 : (fun y => D.c i (D.tm M y) ^ (κ i + 1)) =ᶠ[𝓝 y]
        fun y => D.c i y ^ (κ i + 1) + (-1) * M (D.Hf y) := by
      filter_upwards [(D.isOpen_E i).mem_nhds hi] with z hz
      rw [(D.tm_mem hM hz).2, tw_pow (D.s_pos i) hM (Nat.succ_ne_zero _), tK, D.hf_in hz]
      change D.c i z ^ (κ i + 1) - M (ths (D.s i) (D.c i z ^ (κ i + 1))) = _
      ring
    have h8 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h5.unique (h6.congr h7))
    refine h8.trans ?_
    change cv a y v + (-1 : ℂ) * M (dm D.Hf y v) = _
    ring
  · have h1 : D.tm M =ᶠ[𝓝 y] fun y => y := by
      filter_upwards [D.isOpen_out.mem_nhds h] with z hz using D.tm_out M hz
    refine ⟨contMDiffAt_id.congr_of_eventuallyEq h1, fun v => ?_⟩
    rw [((HD.id y).congr h1).dm_eq, D.dm_hf_out h, D.tm_out M h]
    change cv a y v = cv a y v - M 0
    rw [map_zero, sub_zero]

end Dsc

/-! ### The inverse of a homeomorphism that is affine in flat charts -/

/-- a homeomorphism that is an invertible linear map in flat charts has a `C¹` inverse -/
lemma c1_symm_of_flat {a b : TranslationStructure S₀ p₀ κ} {h : S₀ ≃ₜ S₀} {N N' : ℂ →L[ℝ] ℂ}
    (hN : ∀ z, N' (N z) = z) {y : S₀} (hy : y ∉ range p₀) (hhy : h y ∉ range p₀)
    (h1 : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h z)
    (h2 : ∀ᶠ z in 𝓝 y, ∀ v, cv a (h z) (dm h z v) = N (cv b z v)) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h.symm (h y) := by
  obtain ⟨f, hf, hfd⟩ := isCl_cv b y
  obtain ⟨g, hg, hgd⟩ := isCl_cv a (h y)
  obtain ⟨e, e1, e2, e3, e4, e5⟩ := exists_flat_chart hf hfd fun v => cv_inj b hy
  obtain ⟨e', e1', e2', e3', e4', e5'⟩ := exists_flat_chart hg hgd fun v => cv_inj a hhy
  have h3 : ∀ᶠ z in 𝓝 y, e' (h z) = N (e z) := by
    have k1 : ∀ᶠ z in 𝓝 y, HD (fun z => e' (h z)) (N.comp (cv b z)) z := by
      filter_upwards [h1, h2, h.continuous.continuousAt.eventually
        (e'.open_source.mem_nhds e1')] with z a1 a2 a3
      have := (e3' (h z) a3).comp (HD.of_contMDiffAt a1)
      rwa [show (cv a (h z)).comp (dm h z) = N.comp (cv b z) from
        ContinuousLinearMap.ext a2] at this
    have k2 : ∀ᶠ z in 𝓝 y, HD (fun z => N (e z)) (N.comp (cv b z)) z := by
      filter_upwards [e.open_source.mem_nhds e1] with z a1 using (e3 z a1).outer N.hasFDerivAt
    have k3 := const_of_hd (η := fun z => N.comp (cv b z)) k1 k2
    filter_upwards [k3] with z hz
    rw [e2', e2, map_zero, sub_zero] at hz
    exact sub_eq_zero.1 hz
  have h4 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun x => e.symm (N' (e' x))) (h y) := by
    have k1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun x => N' (e' x)) (h y) :=
      N'.contDiff.contMDiff.contMDiffAt.comp (h y) e4'
    have k2 : N' (e' (h y)) = 0 := by rw [e2', map_zero]
    exact ContMDiffAt.comp (h y) (by rw [k2]; exact e5) k1
  refine h4.congr_of_eventuallyEq ?_
  have h5 : Tendsto h.symm (𝓝 (h y)) (𝓝 y) := by
    have := h.symm.continuous.tendsto (h y)
    rwa [h.symm_apply_apply] at this
  filter_upwards [h5.eventually (h3.and (e.open_source.mem_nhds e1))] with x ⟨a1, a2⟩
  rw [h.apply_symm_apply] at a1
  rw [a1, hN, e.left_inv a2]

/-! ### The twist -/

/-- (D) the matrices near `1` -/
def Nr (B : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  IsUnit B.det ∧ ‖lm B - ContinuousLinearMap.id ℝ ℂ‖ * (1 + cth) < 1 / 2 ∧
    ‖ContinuousLinearMap.id ℝ ℂ - lm B⁻¹‖ * cth < 1 / 2

/-- **matrices near `1` act**: a structure `b` on the same smooth surface, near `a`, an affine
homeomorphism with derivative `B`, and `B` on the relative periods -/
theorem exists_twist (hinj : Function.Injective p₀) {a : TranslationStructure S₀ p₀ κ}
    (D : Dsc a) {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : Nr B) :
    ∃ (b : TranslationStructure S₀ p₀ κ) (η : FF S₀) (f : S₀ ≃ₜ S₀),
      η = post (lm B - ContinuousLinearMap.id ℝ ℂ) (cv a + (-1 : ℂ) • dm D.Hf) ∧
      η ∈ VF p₀ ∧ Small a η ∧ cv b = cv a + η ∧
        (∀ δ, Adm p₀ δ → b.pathPeriod δ = lm B (a.pathPeriod δ)) ∧
          IsAffineHomeo a b B f ∧ LevT p₀ f := by
  obtain ⟨hu, h1', h2'⟩ := hB
  have h1 := h1'.le
  have h2 := h2'.le
  set N : ℂ →L[ℝ] ℂ := lm B - ContinuousLinearMap.id ℝ ℂ with hN
  set M : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ - lm B⁻¹ with hMd
  have hBB : ∀ z, lm B (lm B⁻¹ z) = z := fun z => by
    rw [← lm_mul, Matrix.mul_nonsing_inv _ hu, lm_one]
  have hBB' : ∀ z, lm B⁻¹ (lm B z) = z := fun z => by
    rw [← lm_mul, Matrix.nonsing_inv_mul _ hu, lm_one]
  have hNa : ∀ z, N z = lm B z - z := fun z => rfl
  have hMa : ∀ z, M z = z - lm B⁻¹ z := fun z => rfl
  let η : FF S₀ := post N (cv a + (-1 : ℂ) • dm D.Hf)
  have hη : ∀ x v, η x v = N (cv a x v + (-1 : ℂ) * dm D.Hf x v) := fun x v => rfl
  have hcl : IsCl (cv a + (-1 : ℂ) • dm D.Hf) := (isCl_cv a).add ((isCl_dm D.c1_hf).smul _)
  have hηV : η ∈ VF p₀ := by
    refine ⟨isCl_post N hcl, fun i => ?_⟩
    filter_upwards [D.dm_hf_near i] with y hy
    ext v
    rw [hη, hy]
    change N (cv a y v + (-1 : ℂ) * cv a y v) = 0
    rw [neg_one_mul, add_neg_cancel, map_zero]
  have hs : Small a η := fun x v => by
    rw [hη]
    have h3 : ‖cv a x v + (-1 : ℂ) * dm D.Hf x v‖ ≤ (1 + cth) * ‖cv a x v‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_neg, norm_one, one_mul, add_mul, one_mul]
      exact add_le_add le_rfl (D.dm_hf_le x v)
    calc ‖N _‖ ≤ ‖N‖ * ((1 + cth) * ‖cv a x v‖) :=
          (N.le_opNorm _).trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
      _ = ‖N‖ * (1 + cth) * ‖cv a x v‖ := by ring
      _ ≤ 1 / 2 * ‖cv a x v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  obtain ⟨b, hb⟩ := exists_add hinj a hηV hs
  have hbv : ∀ x v, cv b x v = lm B (cv a x v) - N (dm D.Hf x v) := fun x v => by
    rw [hb]
    change cv a x v + η x v = _
    rw [hη, neg_one_mul, map_add, map_neg, hNa (cv a x v)]; ring
  -- the inverse map
  let h := D.tmh h2
  have hform : ∀ x, x ∉ range p₀ → ∀ v, cv a (h x) (dm h x v) = lm B⁻¹ (cv b x v) := by
    intro x hx v
    have h3 := (D.hd_tm h2 hx).2 v
    refine h3.trans ?_
    rw [hbv, map_sub, hBB', hMa, hNa, map_sub, hBB']
  have hmk : ∀ i, h (p₀ i) = p₀ i := fun i => D.tm_pt M i
  have hnm : ∀ x, x ∉ range p₀ → h x ∉ range p₀ := by
    rintro x hx ⟨i, hi⟩
    exact hx ⟨i, h.injective ((hmk i).trans hi)⟩
  have hopen := (finite_range p₀).isClosed.isOpen_compl
  have hc1 : ∀ x, x ∉ range p₀ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h x := fun x hx =>
    (D.hd_tm h2 hx).1
  have haff : IsAffineHomeo b a B⁻¹ h := by
    refine ⟨hmk, fun x hx => (hc1 x hx).contMDiffWithinAt, fun x hx => ?_, fun x hx v => ?_⟩
    · have hy : h.symm x ∉ range p₀ := by
        rintro ⟨i, hi⟩
        exact hx ⟨i, by rw [← hmk i, hi, h.apply_symm_apply]⟩
      have h3 := c1_symm_of_flat (a := a) (b := b) (h := h) (N := lm B⁻¹) (N' := lm B) hBB hy
        (hnm _ hy) (by filter_upwards [hopen.mem_nhds hy] with z hz using hc1 z hz)
        (by filter_upwards [hopen.mem_nhds hy] with z hz using hform z hz)
      rw [h.apply_symm_apply] at h3
      exact h3.contMDiffWithinAt
    · have h3 : a.complexCovector (h x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x v) =
          lm B⁻¹ (b.complexCovector x v) := hform x hx v
      rw [TranslationStructure.realCovector_def, TranslationStructure.realCovector_def, h3, lm_vec]
  have hdet : IsUnit (B⁻¹).det := by rw [Matrix.det_nonsing_inv]; exact hu.ringInverse
  have haff' := haff.symm hdet
  rw [Matrix.nonsing_inv_nonsing_inv _ hu] at haff'
  refine ⟨b, η, h.symm, rfl, hηV, hs, hb, fun δ hδ => ?_, haff', (D.levT_tmh h2).symm hmk⟩
  have e0 : fP (dm D.Hf) δ = 0 := by
    rw [fP_dm D.c1_hf hδ.1]
    obtain ⟨-, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hδ
    rw [← hi, ← hj, D.hf_pt, D.hf_pt, sub_zero]
  rw [← fP_cv, hb, fP_add (isCl_cv a) hηV.1 hδ.1, fP_post N hcl hδ.1,
    fP_add (isCl_cv a) ((isCl_dm D.c1_hf).smul _) hδ.1, fP_smul, e0, mul_zero, add_zero, fP_cv, hNa]
  ring

end Sat19
end RationalBilliards
