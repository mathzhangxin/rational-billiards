/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.Cylinders
import RationalBilliards.Strata.SystoleCompactBound
import RationalBilliards.Axioms.ExternalCited

/-!
# Proposition 14.1 with its constant, for a family of cylinder vectors

Proposition 14.1 (tex 5300–5327) for a family `z ↦ (vec z i)_i` of vectors over an orbit closure,
from finiteness and persistence of the vectors under convergence (`PersistAt`, tex 5376–5391):
`prop141`. `ccyl` is the constant `c_cyl(μ)`, with `π c_cyl(μ) = ∫ N_Y(1) dμ(Y)`.
-/

open MeasureTheory Filter Topology Set Real
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat18Cnt

open Squeeze

/-- `u` is close to `w` or to `-w` -/
def Near (u w : ℂ) (ε : ℝ) : Prop := ‖u - w‖ < ε ∨ ‖u + w‖ < ε

section Local

variable {Y : Type*} [TopologicalSpace Y] {M : Set Y} {Cyl : Y → Type*} (vec : ∀ z, Cyl z → ℂ)

/-- (D) **distinct cylinders persist distinctly** (tex 5376–5391) -/
def PersistAt (M : Set Y) (vec : ∀ z, Cyl z → ℂ) (z : Y) : Prop :=
  ∀ (F : Finset (Cyl z)) (ε : ℝ), 0 < ε → ∀ᶠ y in 𝓝[M] z, ∃ j : Cyl z → Cyl y, InjOn j F ∧
    ∀ i ∈ F, Near (vec y (j i)) (vec z i) ε

/-- (D) **cylinders of bounded circumference converge, and different ones to different ones**
(tex 5394–5405) -/
def UpperAt (M : Set Y) (vec : ∀ z, Cyl z → ℂ) (z : Y) : Prop :=
  ∀ B ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[M] z, ∃ j : Cyl y → Cyl z, InjOn j {c | ‖vec y c‖ ≤ B} ∧
    ∀ c, ‖vec y c‖ ≤ B → Near (vec y c) (vec z (j c)) ε

/-- the weight of a vector and its opposite -/
noncomputable def wt (E : Set ℂ) (u : ℂ) : ℝ≥0∞ := E.indicator 1 u + E.indicator 1 (-u)

lemma xiM_eq_wt {ι : Type*} (w : ι → ℂ) {E : Set ℂ} (hE : MeasurableSet E) :
    xiM w E = 2⁻¹ * ∑' i, wt E (w i) := xiM_apply w hE

lemma exists_wt_open {U : Set ℂ} (hU : IsOpen U) (w : ℂ) :
    ∃ ε > 0, ∀ u, Near u w ε → wt U w ≤ wt U u := by
  have h1 : ∀ w : ℂ, ∃ ε > 0, ∀ u, ‖u - w‖ < ε → U.indicator (1 : ℂ →
      ℝ≥0∞) w ≤ U.indicator 1 u := by
    intro w
    by_cases hw : w ∈ U
    · obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hU w hw
      refine ⟨ε, hε, fun u hu => ?_⟩
      rw [indicator_of_mem hw, indicator_of_mem (h (by rwa [Metric.mem_ball, dist_eq_norm]))]
      exact le_rfl
    · exact ⟨1, one_pos, fun u _ => by rw [indicator_of_notMem hw]; exact zero_le⟩
  obtain ⟨a, ha, h2⟩ := h1 w
  obtain ⟨b, hb, h3⟩ := h1 (-w)
  refine ⟨min a b, lt_min ha hb, ?_⟩
  rintro u (hu | hu)
  · refine add_le_add (h2 u (hu.trans_le (min_le_left _ _))) (h3 (-u) ?_)
    rw [show -u - -w = -(u - w) by ring, norm_neg]
    exact hu.trans_le (min_le_right _ _)
  · rw [wt, wt, add_comm (U.indicator 1 u)]
    refine add_le_add (h2 (-u) ?_) (h3 u ?_)
    · rw [show -u - w = -(u + w) by ring, norm_neg]
      exact hu.trans_le (min_le_left _ _)
    · rw [sub_neg_eq_add]
      exact hu.trans_le (min_le_right _ _)

lemma exists_wt_closed {K : Set ℂ} (hK : IsClosed K) (w : ℂ) :
    ∃ ε > 0, ∀ u, Near u w ε → wt K u ≤ wt K w := by
  have h1 : ∀ w : ℂ, ∃ ε > 0, ∀ u, ‖u - w‖ < ε → K.indicator (1 : ℂ →
      ℝ≥0∞) u ≤ K.indicator 1 w := by
    intro w
    by_cases hw : w ∈ K
    · refine ⟨1, one_pos, fun u _ => ?_⟩
      rw [indicator_of_mem hw]
      exact indicator_le_self' (fun _ _ => zero_le) u
    · obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hK.isOpen_compl w hw
      refine ⟨ε, hε, fun u hu => ?_⟩
      rw [indicator_of_notMem (h (by rwa [Metric.mem_ball, dist_eq_norm]) : u ∉ K)]
      exact zero_le
  obtain ⟨a, ha, h2⟩ := h1 w
  obtain ⟨b, hb, h3⟩ := h1 (-w)
  refine ⟨min a b, lt_min ha hb, ?_⟩
  rintro u (hu | hu)
  · refine add_le_add (h2 u (hu.trans_le (min_le_left _ _))) (h3 (-u) ?_)
    rw [show -u - -w = -(u - w) by ring, norm_neg]
    exact hu.trans_le (min_le_right _ _)
  · rw [wt, wt, add_comm (K.indicator 1 u)]
    refine add_le_add (h2 (-u) ?_) (h3 u ?_)
    · rw [show -u - w = -(u + w) by ring, norm_neg]
      exact hu.trans_le (min_le_left _ _)
    · rw [sub_neg_eq_add]
      exact hu.trans_le (min_le_right _ _)

/-- one `ε` for finitely many vectors -/
lemma exists_eps {ι : Type*} (F : Finset ι) {p : ι → ℝ → Prop}
    (hp : ∀ i a b, a ≤ b → p i b → p i a) (h : ∀ i, ∃ ε > 0, p i ε) : ∃ ε > 0, ∀ i ∈ F, p i ε := by
  classical
  choose e he hpe using h
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert i F _ ih =>
    obtain ⟨ε, hε, h1⟩ := ih
    refine ⟨min ε (e i), lt_min hε (he i), fun k hk => ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact hp _ _ _ (min_le_right _ _) (hpe _)
    · exact hp _ _ _ (min_le_left _ _) (h1 k hk)

lemma Near.mono {u w : ℂ} {a b : ℝ} (h : Near u w a) (hab : a ≤ b) : Near u w b :=
  h.imp (·.trans_le hab) (·.trans_le hab)

/-- **persistence makes `ξ(U)` lower semicontinuous for open `U`** -/
lemma PersistAt.eventually_lt {z : Y} (h : PersistAt M vec z) {U : Set ℂ} (hU : IsOpen U)
    {a : ℝ≥0∞} (ha : a < xiM (vec z) U) : ∀ᶠ y in 𝓝[M] z, a < xiM (vec y) U := by
  rw [xiM_eq_wt _ hU.measurableSet] at ha
  have h1 : ∃ F : Finset (Cyl z), a < 2⁻¹ * ∑ i ∈ F, wt U (vec z i) := by
    rw [tsum_eq_iSup_sum, ENNReal.mul_iSup, lt_iSup_iff] at ha
    exact ha
  obtain ⟨F, hF⟩ := h1
  obtain ⟨ε, hε, hε'⟩ := exists_eps F
    (p := fun i ε => ∀ u, Near u (vec z i) ε → wt U (vec z i) ≤ wt U u)
    (fun i a b hab h u hu => h u (hu.mono hab)) (fun i => exists_wt_open hU _)
  filter_upwards [h F ε hε] with y ⟨j, hj, hn⟩
  rw [xiM_eq_wt _ hU.measurableSet]
  refine hF.trans_le ?_
  gcongr
  classical
  calc ∑ i ∈ F, wt U (vec z i) ≤ ∑ i ∈ F, wt U (vec y (j i)) :=
        Finset.sum_le_sum fun i hi => hε' i hi _ (hn i hi)
    _ = ∑ c ∈ F.image j, wt U (vec y c) := (Finset.sum_image (f := fun c => wt U (vec y c))
        fun _ h _ h' e => hj h h' e).symm
    _ ≤ _ := sum_le_tsum _

/-- **`ξ(K)` is upper semicontinuous for compact `K`** -/
lemma UpperAt.eventually_le {z : Y} (h : UpperAt M vec z)
    (hfin : ∀ L : ℝ, {i | ‖vec z i‖ ≤ L}.Finite) {K : Set ℂ} (hK : IsClosed K) {B : ℝ}
    (hB : ∀ u ∈ K, ‖u‖ ≤ B) : ∀ᶠ y in 𝓝[M] z, xiM (vec y) K ≤ xiM (vec z) K := by
  obtain ⟨ε, hε, hε'⟩ := exists_eps (hfin (B + 1)).toFinset
    (p := fun i ε => ∀ u, Near u (vec z i) ε → wt K u ≤ wt K (vec z i))
    (fun i a b hab h u hu => h u (hu.mono hab)) (fun i => exists_wt_closed hK _)
  filter_upwards [h B (min ε 1) (lt_min hε one_pos)] with y ⟨j, hj, hn⟩
  rw [xiM_eq_wt _ hK.measurableSet, xiM_eq_wt _ hK.measurableSet]
  gcongr
  have h0 : ∀ c, c ∉ {c | ‖vec y c‖ ≤ B} → wt K (vec y c) = 0 := fun c hc => by
    rw [wt, indicator_of_notMem fun h => hc (hB _ h), indicator_of_notMem fun h => hc ?_, add_zero]
    have := hB _ h
    rwa [norm_neg] at this
  calc ∑' c, wt K (vec y c) = ∑' c : {c | ‖vec y c‖ ≤ B}, wt K (vec y c) := by
        rw [tsum_subtype {c | ‖vec y c‖ ≤ B} (fun c => wt K (vec y c))]
        refine tsum_congr fun c => ?_
        by_cases hc : c ∈ {c | ‖vec y c‖ ≤ B}
        · rw [indicator_of_mem hc]
        · rw [indicator_of_notMem hc, h0 c hc]
    _ ≤ ∑' c : {c | ‖vec y c‖ ≤ B}, wt K (vec z (j c)) := by
        refine tsum_le_tsum fun c => hε' _ ?_ _ ((hn c.1 c.2).mono (min_le_left _ _))
        rw [Set.Finite.mem_toFinset]
        show ‖vec z (j c)‖ ≤ B + 1
        have hc : ‖vec y c‖ ≤ B := c.2
        rcases hn c.1 c.2 with h | h
        · have h2 := norm_sub_norm_le (vec z (j c)) (vec y c)
          rw [norm_sub_rev] at h2
          have := h.trans_le (min_le_right _ _)
          linarith
        · have h2 := norm_sub_norm_le (vec z (j c)) (-vec y c)
          rw [norm_neg, sub_neg_eq_add, add_comm (vec z (j c))] at h2
          have := h.trans_le (min_le_right _ _)
          linarith
    _ ≤ ∑' i, wt K (vec z i) :=
        tsum_comp_le_tsum_of_injective (f := fun c : {c | ‖vec y c‖ ≤ B} => j c)
          (fun a b h => Subtype.ext (hj a.2 b.2 h)) (fun i => wt K (vec z i))

lemma xiM_ne_zero_iff {ι : Type*} (w : ι → ℂ) {E : Set ℂ} (hE : MeasurableSet E) :
    xiM w E ≠ 0 ↔ ∃ i, w i ∈ E ∨ -w i ∈ E := by
  rw [xiM_eq_wt _ hE, Ne, mul_eq_zero, tsum_eq_zero_iff]
  simp only [ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or, not_forall]
  refine exists_congr fun i => ?_
  rw [wt, add_eq_zero, not_and_or]
  simp

lemma window_subset_ball {u : ℂ} (hu : u ∈ closure window) : ‖u‖ ≤ 2 :=
  closure_minimal (t := {u : ℂ | ‖u‖ ≤ 2}) (fun _ h => norm_le_two_of_mem_window h)
    (isClosed_le continuous_norm continuous_const) hu

/-- **Step "Continuity"** (tex 5354–5405), for the window of the squeeze -/
lemma continuousWithinAt_xiM {z : Y} (hp : PersistAt M vec z) (hu : UpperAt M vec z)
    (hfin : ∀ L : ℝ, {i | ‖vec z i‖ ≤ L}.Finite) (hbd : xiM (vec z) (frontier window) = 0) :
    ContinuousWithinAt (fun y => xiM (vec y) window) M z := by
  have h1 : xiM (vec z) (interior window) = xiM (vec z) window := by
    refine le_antisymm (measure_mono interior_subset) ?_
    calc xiM (vec z) window ≤ xiM (vec z) (interior window ∪ frontier window) :=
          measure_mono (by rw [← closure_eq_interior_union_frontier]; exact subset_closure)
      _ ≤ _ := measure_union_le _ _
      _ = _ := by rw [hbd, add_zero]
  have h2 : xiM (vec z) (closure window) = xiM (vec z) window := by
    refine le_antisymm ?_ (measure_mono subset_closure)
    rw [closure_eq_self_union_frontier]
    refine (measure_union_le _ _).trans ?_
    rw [hbd, add_zero]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · change a < xiM (vec z) window at ha
    rw [← h1] at ha
    filter_upwards [hp.eventually_lt vec isOpen_interior ha] with y hy
    exact hy.trans_le (measure_mono interior_subset)
  · filter_upwards [hu.eventually_le vec hfin isClosed_closure (fun u => window_subset_ball)]
      with y hy
    exact ((measure_mono subset_closure).trans (hy.trans h2.le)).trans_lt hb

/-- **measurability of `z ↦ ξ_z(E)`** from persistence -/
theorem measurable_xiOn [MeasurableSpace Y] [BorelSpace Y] (hM : IsClosed M)
    (hp : ∀ z ∈ M, PersistAt M vec z) (hfin : ∀ z ∈ M, ∀ L : ℝ, {i | ‖vec z i‖ ≤ L}.Finite)
    (E : Set ℂ) (hE : MeasurableSet E) : Measurable fun z => xiOn M vec z E := by
  -- open sets
  have hop : ∀ U : Set ℂ, IsOpen U → Measurable fun z => xiOn M vec z U := by
    intro U hU
    refine measurable_of_Ioi fun a => ?_
    have : (fun z => xiOn M vec z U) ⁻¹' Ioi a = M ∩ {z | z ∈ M ∧ a < xiM (vec z) U} := by
      ext z
      by_cases hz : z ∈ M <;> simp [xiOn, hz]
    rw [this]
    obtain ⟨O, hO, hOe⟩ : ∃ O, IsOpen O ∧ M ∩ {z | z ∈ M ∧ a < xiM (vec z) U} = O ∩ M := by
      have h1 : ∀ z ∈ {z | z ∈ M ∧ a < xiM (vec z) U}, ∃ O, IsOpen O ∧ z ∈ O ∧
          O ∩ M ⊆ {z | z ∈ M ∧ a < xiM (vec z) U} := by
        rintro z ⟨hz, ha⟩
        obtain ⟨O, hO, hzO, h⟩ := mem_nhdsWithin.1 ((hp z hz).eventually_lt vec hU ha)
        exact ⟨O, hO, hzO, fun y hy => ⟨hy.2, h hy⟩⟩
      choose! O hO hzO hOs using h1
      refine ⟨⋃ z ∈ {z | z ∈ M ∧ a < xiM (vec z) U}, O z, isOpen_biUnion hO, ?_⟩
      ext y
      constructor
      · rintro ⟨hy, hy'⟩
        exact ⟨mem_biUnion hy' (hzO y hy'), hy⟩
      · rintro ⟨hy, hyM⟩
        obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hy
        exact ⟨hyM, hOs z hz ⟨hyz, hyM⟩⟩
    rw [hOe]
    exact hO.measurableSet.inter hM.measurableSet
  -- bounded sets, by the monotone class theorem
  have hbd : ∀ n : ℕ, ∀ E, MeasurableSet E →
      Measurable fun z => xiOn M vec z (E ∩ Metric.ball 0 n) := by
    intro n E hE
    have hball : IsOpen (Metric.ball (0 : ℂ) n) := Metric.isOpen_ball
    have hlt : ∀ z, xiOn M vec z (Metric.ball 0 n) ≠ ⊤ := by
      intro z
      by_cases hz : z ∈ M
      · rw [xiOn, ite_eq_left hz]
        refine ne_top_of_le_ne_top ?_ (measure_mono Metric.ball_subset_closedBall)
        rw [xiM_closedBall]
        have := (hfin z hz n).encard_lt_top.ne
        exact_mod_cast this
      · rw [xiOn, ite_eq_right hz]; simp
    have hgen : (inferInstance : MeasurableSpace ℂ) =
        MeasurableSpace.generateFrom {s | IsOpen s} := BorelSpace.measurable_eq
    induction E, hE using MeasurableSpace.induction_on_inter hgen isPiSystem_isOpen with
    | empty => simp
    | basic U hU => exact hop _ (IsOpen.inter (s := U) hU hball)
    | compl E hE ih =>
      have : (fun z => xiOn M vec z (Eᶜ ∩ Metric.ball 0 n)) = fun z =>
          xiOn M vec z (Metric.ball 0 n) - xiOn M vec z (E ∩ Metric.ball 0 n) := by
        ext z
        have h1 : Eᶜ ∩ Metric.ball (0 : ℂ) n = Metric.ball 0 n \ (E ∩ Metric.ball 0 n) := by
          ext u; simp; tauto
        rw [h1, measure_sdiff inter_subset_right (hE.inter hball.measurableSet).nullMeasurableSet
          (ne_top_of_le_ne_top (hlt z) (measure_mono inter_subset_right))]
      rw [this]
      exact (hop _ hball).sub ih
    | iUnion f hd hf ih =>
      have : (fun z => xiOn M vec z ((⋃ i, f i) ∩ Metric.ball 0 n)) = fun z =>
          ∑' i, xiOn M vec z (f i ∩ Metric.ball 0 n) := by
        ext z
        rw [iUnion_inter, measure_iUnion
          (fun i k hik => ((hd hik).mono inter_subset_left inter_subset_left))
          (fun i => (hf i).inter hball.measurableSet)]
      rw [this]
      exact Measurable.tsum ih
  have : (fun z => xiOn M vec z E) = fun z => ⨆ n : ℕ, xiOn M vec z (E ∩ Metric.ball 0 n) := by
    ext z
    rw [← Monotone.measure_iUnion]
    · rw [← inter_iUnion, Metric.iUnion_ball_nat, inter_univ]
    · intro a b hab
      exact inter_subset_inter_right _ (Metric.ball_subset_ball (by exact_mod_cast hab))
  rw [this]
  exact Measurable.iSup fun n => hbd n E hE

end Local

/-! ### Proposition 14.1 on an ordinary stratum -/

section Stratum

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]

/-- (D) **the cylinder Siegel–Veech constant** `π c_cyl(μ) = ∫ N_Y(1) dμ(Y)` (tex 288–291), for a
counting function `N` -/
noncomputable def ccyl {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (N : Y → ℝ → ℕ∞) : ℝ≥0∞ :=
  (∫⁻ y, (N y 1 : ℝ≥0∞) ∂μ) / ENNReal.ofReal π

/-- **Proposition 14.1** (tex 5300–5321), for a family of cylinder vectors over the orbit closure of
`x₀`: with `c = c_cyl(μ)`, `0 < c < ∞`, the mean of `N(L)` is `π c L²` for every `L > 0`, the
mean measure is `c · area`, and `N_{x₀}(L) ~ π c L²`. -/
theorem prop141 (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A) (x₀ : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hlim : Tendsto (fun t : ℝ => circleProb t x₀) atTop
      (𝓝 (⟨μ, hμ.isProbabilityMeasure⟩ : ProbabilityMeasure (unitAreaLocus A))))
    (Cyl : unitAreaLocus A → Type) (vec : ∀ z, Cyl z → ℂ) (hvec0 : ∀ z i, vec z i ≠ 0)
    (hsmul : ∀ z ∈ closure (MulAction.orbit SL(2, ℝ) x₀), ∀ g' : SL(2, ℝ),
      ∃ e : Cyl (g' • z) ≃ Cyl z, ∀ i,
        vec (g' • z) i = matAct g' (vec z (e i)) ∨ vec (g' • z) i = -matAct g' (vec z (e i)))
    (hpers : ∀ z ∈ closure (MulAction.orbit SL(2, ℝ) x₀),
      PersistAt (closure (MulAction.orbit SL(2, ℝ) x₀)) vec z)
    (hupp : ∀ᵐ z ∂μ, UpperAt (closure (MulAction.orbit SL(2, ℝ) x₀)) vec z)
    (hcharge : ∀ L : ℝ, ∃ (R : ℝ) (K : ℝ≥0∞), K ≠ ⊤ ∧
      ∀ z ∈ closure (MulAction.orbit SL(2, ℝ) x₀), ({i | ‖vec z i‖ ≤ L}.encard : ℝ≥0∞) ≤
        K * ((saddleHol (𝔐.α (z : X)) ∩ Metric.closedBall 0 R).encard : ℝ≥0∞))
    (hne : ∀ z ∈ closure (MulAction.orbit SL(2, ℝ) x₀), Nonempty (Cyl z)) :
    let N : unitAreaLocus A → ℝ → ℕ∞ := fun z L => {i | ‖vec z i‖ ≤ L}.encard
    0 < ccyl μ N ∧ ccyl μ N < ⊤ ∧
      (∀ L : ℝ, 0 < L → ∫⁻ z, (N z L : ℝ≥0∞) ∂μ = ENNReal.ofReal (π * L ^ 2) * ccyl μ N) ∧
      (∀ L : ℝ, N x₀ L < ⊤) ∧
      Tendsto (fun L : ℝ => ((N x₀ L).toNat : ℝ) / L ^ 2) atTop (𝓝 (π * (ccyl μ N).toReal)) := by
  intro N
  set M := closure (MulAction.orbit SL(2, ℝ) x₀) with hMdef
  have hMcl : IsClosed M := isClosed_closure
  have hPr : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hInv : SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) μ := hμ.smulInvariantMeasure_sl2
  have hsmM : ∀ (g' : SL(2, ℝ)) z, z ∈ M → g' • z ∈ M := fun g' z hz =>
    map_mem_closure (continuous_const_smul g') hz fun y ⟨h, hh⟩ =>
      ⟨g' * h, by rw [← hh]; exact mul_smul g' h x₀⟩
  have hMinv : ∀ (g' : SL(2, ℝ)) z, g' • z ∈ M ↔ z ∈ M := fun g' z =>
    ⟨fun h => by have := hsmM g'⁻¹ _ h; rwa [inv_smul_smul] at this, hsmM g' z⟩
  have hx₀M : x₀ ∈ M := subset_closure (MulAction.mem_orbit_self _)
  have hMc : μ Mᶜ = 0 := by rw [← hsupp]; exact Measure.measure_compl_support
  -- local finiteness, from the count of saddle connections
  have h22 := NRW20.thm22
  have hfin : ∀ z ∈ M, ∀ L : ℝ, {i | ‖vec z i‖ ≤ L}.Finite := by
    intro z hz L
    obtain ⟨R, K, hK, h⟩ := hcharge L
    obtain ⟨C, hC, hb⟩ := h22 g m κ X A hg hκ 𝔐 R (5 / 4) (by norm_num)
    have hsys := Sat10Top.sys_pos_of_mem_support hg hκ 𝔐 hμ herg (x₀ := z) (by rw [hsupp]; exact hz)
    have h1 : 𝔐.sysInv (5 / 4) z ≠ ⊤ := by
      unfold SurfaceModel.sysInv
      refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
      rw [ENNReal.inv_ne_top]
      exact (ENNReal.ofReal_pos.2 hsys).ne'
    have h2 := (h z hz).trans (mul_le_mul_right (hb z) K)
    have h3 := ne_top_of_le_ne_top (ENNReal.mul_ne_top hK (ENNReal.mul_ne_top hC h1)) h2
    rw [← encard_lt_top_iff]
    exact lt_top_iff_ne_top.2 fun h => h3 (by rw [h]; rfl)
  have hcount : ∀ z ∈ M, Countable (Cyl z) := fun z hz => by
    have h : (⋃ n : ℕ, {i | ‖vec z i‖ ≤ n}) = univ := by
      ext i
      simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      exact exists_nat_ge _
    have hc : (⋃ n : ℕ, {i | ‖vec z i‖ ≤ n}).Countable :=
      countable_iUnion fun n => (hfin z hz n).countable
    rw [h] at hc
    exact countable_univ_iff.1 hc
  have hmeas := measurable_xiOn vec hMcl hpers hfin
  have hwin := hmeas _ measurableSet_window
  set Ξ : unitAreaLocus A → ℝ≥0∞ := fun z => xiOn M vec z window with hΞ
  have hΞM : ∀ z ∈ M, Ξ z = ENNReal.ofReal (xi (vec z)) := fun z hz => by
    rw [hΞ]; simp only
    rw [xiOn, ite_eq_left hz, xiM_window _ (hfin z hz)]
  have hΞsmul : ∀ z ∈ M, ∀ g' : SL(2, ℝ),
      Ξ (g' • z) = ENNReal.ofReal (xi fun i => matAct g' (vec z i)) := fun z hz g' => by
    obtain ⟨e, he⟩ := hsmul z hz g'
    have h1 : xiM (vec (g' • z)) = xiM fun i => matAct g' (vec z i) := xiM_congr _ _ e he
    rw [← xiM_window _ fun L => ?_, ← h1]
    · simp only [hΞ]
      rw [xiOn, ite_eq_left (hsmM g' z hz)]
    · refine ((hfin _ (hsmM g' z hz) L).image e).subset fun i hi => ⟨e.symm i, ?_, by simp⟩
      have h2 := he (e.symm i)
      rw [e.apply_symm_apply] at h2
      show ‖vec (g' • z) (e.symm i)‖ ≤ L
      rcases h2 with h2 | h2 <;> rw [h2]
      · exact hi
      · rw [norm_neg]; exact hi
  -- continuity almost everywhere
  have hbd : μ {z | z ∈ M ∧ xiM (vec z) (frontier window) ≠ 0} = 0 := by
    have hfm : MeasurableSet (frontier window) := isClosed_frontier.measurableSet
    refine measure_boundary_null μ M hMc Cyl vec hvec0 hcount (fun z hz g' => hsmul z hz g') _ ?_
      fun z hz => (xiM_ne_zero_iff _ hfm).1 hz.2
    have : {z | z ∈ M ∧ xiM (vec z) (frontier window) ≠ 0} =
        (fun z => xiOn M vec z (frontier window)) ⁻¹' {0}ᶜ := by
      ext z
      by_cases hz : z ∈ M <;> simp [xiOn, hz]
    rw [this]
    exact hmeas _ hfm (measurableSet_singleton _).compl
  have hcont : ∀ᵐ z ∂μ, ContinuousWithinAt Ξ M z := by
    filter_upwards [ae_iff.2 hMc, measure_eq_zero_iff_ae_notMem.1 hbd, hupp] with z hz hzb hzu
    have h1 : xiM (vec z) (frontier window) = 0 := by
      by_contra h; exact hzb ⟨hz, h⟩
    refine (continuousWithinAt_xiM vec (hpers z hz) hzu (hfin z hz) h1).congr (fun y hy => ?_) ?_
    · simp only [hΞ]; rw [xiOn, ite_eq_left hy]
    · simp only [hΞ]; rw [xiOn, ite_eq_left hz]
  -- the moment bound
  obtain ⟨R, K, hK, hch⟩ := hcharge 2
  have hchΞ : ∀ z ∈ M, Ξ z ≤ K * ((saddleHol (𝔐.α (z : X)) ∩ Metric.closedBall 0 R).encard :
      ℝ≥0∞) := fun z hz => by
    refine le_trans ?_ (hch z hz)
    simp only [hΞ]
    rw [xiOn, ite_eq_left hz, ← xiM_closedBall]
    exact measure_mono fun u hu => by
      rw [mem_closedBall_zero_iff]; exact norm_le_two_of_mem_window hu
  obtain ⟨C, hC, hmom⟩ := circle_moment_of_charge h22 hg hκ 𝔐 x₀ Ξ hwin R K hK hchΞ
  obtain ⟨hI, hT⟩ := count_tendsto_of_circle_limit_within x₀ ⟨μ, hPr⟩ hlim M hMcl
    (fun g' => hsmM g' _ hx₀M) hMc (vec x₀) (hvec0 _) (hfin _ hx₀M) Ξ hwin hcont
    (fun t θ => by rw [hΞsmul _ hx₀M]; simp only [matAct_circle]) (p := 6 / 5) (by norm_num) hC hmom
  have hI' : ∫⁻ z, Ξ z ∂μ ≠ ⊤ := hI
  have h0 : ∫⁻ z, Ξ z ∂μ ≠ 0 :=
    lintegral_ne_zero_of_cylinders μ M hsupp Cyl vec hvec0 hfin Ξ hwin hΞsmul hne
  -- the mean
  have hmean : ∀ L : ℝ, 0 < L → ∫⁻ z, (N z L : ℝ≥0∞) ∂μ =
      (∫⁻ z, Ξ z ∂μ) * ENNReal.ofReal (π * L ^ 2) := fun L hL =>
    lintegral_encard_eq μ (fun g' => measurePreserving_smul g' μ) hMinv hMc vec hvec0 hsmul hmeas
      hI' hL
  have hπ : ENNReal.ofReal π ≠ 0 := (ENNReal.ofReal_pos.2 Real.pi_pos).ne'
  have hc : ccyl μ N = ∫⁻ z, Ξ z ∂μ := by
    rw [ccyl, hmean 1 one_pos, one_pow, mul_one,
        ENNReal.mul_div_cancel_right hπ ENNReal.ofReal_ne_top]
  refine ⟨?_, ?_, fun L hL => ?_, fun L => (hfin _ hx₀M L).encard_lt_top, ?_⟩
  · rw [hc]; exact pos_iff_ne_zero.2 h0
  · rw [hc]; exact hI'.lt_top
  · rw [hc, hmean L hL, mul_comm]
  · rw [hc]
    exact hT

end Stratum

end Sat18Cnt
end RationalBilliards
