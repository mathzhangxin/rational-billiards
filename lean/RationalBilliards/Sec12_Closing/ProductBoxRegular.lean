/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec12_Closing.AffineMeasureInChart
import RationalBilliards.Sec07_Leaves.BorelChoices

/-!
# The regular product box of Section 12

`BoxChart.box`: the product box of tex 4997–5012; the affine measure has the normalized section
volumes as conditional measures (`BoxChart.disintegrates`), and the box is regular
(`BoxChart.isRegular`). At points outside `M` the coordinate of the second row is an arbitrary
Borel extension.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal MatrixGroups

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace RationalBilliards
namespace Sat9Box

open Dynamics Moduli Thm18 SectionToBox

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

namespace BoxChart

variable {G : Cover (g := g) (κ := κ) μ} (b : BoxChart G)

/-! ### The open box downstairs -/

/-- the largest open set of the unit-area locus whose part in `M` lies in the image of the part of
the lifted box over `S` -/
def amb (S : Set ((Fin (G.V.dV - 1) → ℝ) × (Fin G.V.dV → ℝ))) : Set (unitAreaLocus A) :=
  interior {x | x ∈ μ.support → x ∈ G.pr '' (b.Wt ∩ b.cd ⁻¹' S)}

lemma isOpen_amb (S) : IsOpen (b.amb S) := isOpen_interior

lemma amb_mono {S S'} (h : S ⊆ S') : b.amb S ⊆ b.amb S' :=
  interior_mono fun _ hx hs => image_mono (inter_subset_inter_right _ (preimage_mono h)) (hx hs)

lemma pr_mem_amb (hG : Sat7.ProperMod G) {S} (hS : IsOpen S) {q : G.Mt} (hq : q ∈ b.Wt)
    (hqS : b.cd q ∈ S) : G.pr q ∈ b.amb S := by
  have h := Sat7.eventually_lift G hG q (b.single q (b.Wt_subset hq))
    ((b.isOpen_part hS).mem_nhds ⟨hq, hqS⟩)
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [h] with y hy hs
  obtain ⟨q', hq', rfl⟩ := hy hs
  exact ⟨q', hq', rfl⟩

lemma exists_of_mem_amb {S} {x : unitAreaLocus A} (hx : x ∈ b.amb S) (hs : x ∈ μ.support) :
    ∃ q ∈ b.Wt, b.cd q ∈ S ∧ G.pr q = x := by
  obtain ⟨q, hq, h⟩ := interior_subset hx hs
  exact ⟨q, hq.1, hq.2, h⟩

/-- the smaller transverse ball -/
noncomputable def S₀ : Set ((Fin (G.V.dV - 1) → ℝ) × (Fin G.V.dV → ℝ)) :=
  univ ×ˢ Metric.ball b.y₀ (b.ρ / 2)

lemma isOpen_S₀ : IsOpen b.S₀ := isOpen_univ.prod Metric.isOpen_ball

lemma exists_y₁ : ∃ y₁ ∈ Metric.ball b.y₀ b.ρ, y₁ ∉ Metric.ball b.y₀ (b.ρ / 2) := by
  have hρ := b.hρ
  have hy : b.y₀ ≠ 0 := fun h => by
    have := b.hx₀; rw [h, map_zero] at this; exact zero_ne_one this
  have : Nontrivial (Fin G.V.dV → ℝ) := ⟨b.y₀, 0, hy⟩
  obtain ⟨e, he⟩ := exists_norm_eq (Fin G.V.dV → ℝ) (show 0 ≤ 3 * b.ρ / 4 by positivity)
  refine ⟨b.y₀ + e, ?_, ?_⟩
  · rw [mem_ball_iff_norm, add_sub_cancel_left, he]; linarith
  · rw [mem_ball_iff_norm, add_sub_cancel_left, he]; linarith

open Classical in
/-- the second-row coordinate downstairs -/
noncomputable def yc (x : unitAreaLocus A) : Fin G.V.dV → ℝ :=
  haveI : Nonempty G.Mt := ⟨b.Zt (0, b.y₀)⟩
  if x ∈ μ.support ∩ b.amb univ then (G.dev (Function.invFunOn G.pr b.Wt x)).2
  else if x ∈ b.amb b.S₀ then b.y₀ else b.exists_y₁.choose

lemma measurable_yc : Measurable b.yc := by
  classical
  have := G.locallyCompactSpace_Mt
  have : PolishSpace G.Mt := Labels.polishSpace_of_locallyCompact G.Mt
  have : Nonempty G.Mt := ⟨b.Zt (0, b.y₀)⟩
  have h1 : Measurable (Function.invFunOn G.pr b.Wt) :=
    Sat9Top.measurable_invFunOn G.pr_cont.measurable b.isOpen_Wt.measurableSet
      (b.inj_pr.mono b.Wt_subset)
  have h2 : Measurable fun q : G.Mt => (G.dev q).2 := (continuous_snd.comp G.dev_cont).measurable
  exact Measurable.ite (Measure.isClosed_support.measurableSet.inter
    (b.isOpen_amb _).measurableSet) (h2.comp h1)
    (Measurable.ite (b.isOpen_amb _).measurableSet measurable_const measurable_const)

lemma yc_pr (hG : Sat7.ProperMod G) {q : G.Mt} (hq : q ∈ b.Wt) : b.yc (G.pr q) = (G.dev q).2 := by
  have : Nonempty G.Mt := ⟨q⟩
  have h1 : G.pr q ∈ μ.support ∩ b.amb univ := ⟨G.pr_mem q, b.pr_mem_amb hG isOpen_univ hq trivial⟩
  rw [yc, ite_eq_left h1, (b.inj_pr.mono b.Wt_subset).leftInvOn_invFunOn hq]

lemma yc_mem (hG : Sat7.ProperMod G) {x : unitAreaLocus A} (hx : x ∈ b.amb univ) :
    b.yc x ∈ Metric.ball b.y₀ b.ρ := by
  by_cases hs : x ∈ μ.support
  · obtain ⟨q, hq, -, rfl⟩ := b.exists_of_mem_amb hx hs
    rw [b.yc_pr hG hq]
    exact (b.mem_Wt.1 hq).2.2.2
  · rw [yc, ite_eq_right (fun h => hs h.1)]
    split_ifs
    · exact Metric.mem_ball_self b.hρ
    · exact b.exists_y₁.choose_spec.1

lemma sub_eq (hG : Sat7.ProperMod G) :
    b.amb univ ∩ b.yc ⁻¹' Metric.ball b.y₀ (b.ρ / 2) = b.amb b.S₀ := by
  ext x
  by_cases hs : x ∈ μ.support
  · constructor
    · rintro ⟨hx, hy⟩
      obtain ⟨q, hq, -, rfl⟩ := b.exists_of_mem_amb hx hs
      rw [mem_preimage, b.yc_pr hG hq] at hy
      exact b.pr_mem_amb hG b.isOpen_S₀ hq ⟨trivial, hy⟩
    · intro hx
      obtain ⟨q, hq, hqS, rfl⟩ := b.exists_of_mem_amb hx hs
      refine ⟨b.amb_mono (subset_univ _) hx, ?_⟩
      rw [mem_preimage, b.yc_pr hG hq]
      exact hqS.2
  · constructor
    · rintro ⟨-, hy⟩
      by_contra hx
      rw [mem_preimage, yc, ite_eq_right (fun h => hs h.1), ite_eq_right hx] at hy
      exact b.exists_y₁.choose_spec.2 hy
    · intro hx
      refine ⟨b.amb_mono (subset_univ _) hx, ?_⟩
      rw [mem_preimage, yc, ite_eq_right (fun h => hs h.1), ite_eq_left hx]
      exact Metric.mem_ball_self (half_pos b.hρ)

/-! ### The normalized density -/

/-- the bound of the density -/
noncomputable def kb (_b : BoxChart G) : ℝ := 2 ^ (G.V.dV - 1 + 1)

lemma kb_pos : 0 < b.kb := by unfold kb; positivity

lemma w_bounds {z} (hz : z ∈ b.Qc) : b.kb⁻¹ ≤ b.w z ∧ b.w z ≤ b.kb := by
  obtain ⟨h1, h2⟩ := b.hD _ hz.1 _ hz.2
  have h0 := b.D_pos hz
  have h1' : 1 / 2 < b.D z := h1
  have h2' : b.D z < 2 := h2
  constructor
  · unfold w kb
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ h0.le h2'.le _)
  · unfold w kb
    rw [← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [inv_le_comm₀ h0 two_pos]; linarith

lemma w_pos {z} (hz : z ∈ b.Qc) : 0 < b.w z := (inv_pos.2 b.kb_pos).trans_le (b.w_bounds hz).1

/-- the integral of the density over the first rows -/
noncomputable def Nr (y : Fin G.V.dV → ℝ) : ℝ :=
  ∫ u in Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ, b.w (u, y)

/-- the volume of `O` -/
noncomputable def v : ℝ := (volume : Measure (Fin (G.V.dV - 1) → ℝ)).real (Metric.ball 0 b.ρ)

lemma v_pos : 0 < b.v :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ b.hρ).ne' measure_ball_lt_top.ne

lemma integrableOn_w {y} (hy : y ∈ Metric.closedBall b.y₀ b.ρ) :
    IntegrableOn (fun u => b.w (u, y)) (Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ) := by
  have hm : Measurable fun u => b.w (u, y) :=
    b.measurable_w.comp (measurable_id.prodMk measurable_const)
  refine Measure.integrableOn_of_bounded (M := b.kb) measure_ball_lt_top.ne
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
  have hz : (u, y) ∈ b.Qc := ⟨Metric.ball_subset_closedBall hu, hy⟩
  rw [Real.norm_eq_abs, abs_of_pos (b.w_pos hz)]
  exact (b.w_bounds hz).2

lemma Nr_ge {y} (hy : y ∈ Metric.closedBall b.y₀ b.ρ) : b.kb⁻¹ * b.v ≤ b.Nr y := by
  have hf := b.integrableOn_w hy
  have hc : IntegrableOn (fun _ : Fin (G.V.dV - 1) → ℝ => b.kb⁻¹) (Metric.ball 0 b.ρ) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hle : ∀ u ∈ Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ, b.kb⁻¹ ≤ b.w (u, y) := fun u hu =>
    (b.w_bounds (z := (u, y)) ⟨Metric.ball_subset_closedBall hu, hy⟩).1
  have h := setIntegral_mono_on hc hf measurableSet_ball hle
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h
  exact h

lemma Nr_pos {y} (hy : y ∈ Metric.closedBall b.y₀ b.ρ) : 0 < b.Nr y :=
  (mul_pos (inv_pos.2 b.kb_pos) b.v_pos).trans_le (b.Nr_ge hy)

lemma measurable_Nr : Measurable b.Nr := by
  have h : StronglyMeasurable fun z : (Fin G.V.dV → ℝ) × (Fin (G.V.dV - 1) → ℝ) =>
      b.w (z.2, z.1) := (b.measurable_w.comp measurable_swap).stronglyMeasurable
  exact h.integral_prod_right'.measurable

lemma ofReal_Nr {y} (hy : y ∈ Metric.closedBall b.y₀ b.ρ) : ENNReal.ofReal (b.Nr y) =
    ∫⁻ u in Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ, ENNReal.ofReal (b.w (u, y)) := by
  refine ofReal_integral_eq_lintegral_ofReal (b.integrableOn_w hy) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
  exact (b.w_pos ⟨Metric.ball_subset_closedBall hu, hy⟩).le

open Classical in
/-- the normalized density -/
noncomputable def dens (u : Fin (G.V.dV - 1) → ℝ) (y : Fin G.V.dV → ℝ) : ℝ≥0 :=
  if (u, y) ∈ b.Q then (b.w (u, y) / b.Nr y).toNNReal else 0

lemma mem_cb {y} (hy : y ∈ Metric.ball b.y₀ b.ρ) : y ∈ Metric.closedBall b.y₀ b.ρ :=
  Metric.ball_subset_closedBall hy

lemma dens_eq {u y} (h : (u, y) ∈ b.Q) : (b.dens u y : ℝ) = b.w (u, y) / b.Nr y := by
  rw [dens, ite_eq_left h, Real.coe_toNNReal]
  exact (div_pos (b.w_pos (b.Q_subset h)) (b.Nr_pos (b.mem_cb h.2))).le

lemma dens_eq' {u y} (h : (u, y) ∈ b.Q) :
    ENNReal.ofReal (b.Nr y) * (b.dens u y : ℝ≥0∞) = ENNReal.ofReal (b.w (u, y)) := by
  have hN := b.Nr_pos (b.mem_cb h.2)
  rw [← ENNReal.ofReal_coe_nnreal, b.dens_eq h, ← ENNReal.ofReal_mul hN.le,
    mul_div_cancel₀ _ hN.ne']

lemma measurable_dens : Measurable (Function.uncurry b.dens) := by
  classical
  have h : Function.uncurry b.dens = fun z =>
      if z ∈ b.Q then (b.w z / b.Nr z.2).toNNReal else 0 := by ext ⟨u, y⟩; rfl
  rw [h]
  exact Measurable.ite b.isOpen_Q.measurableSet
    (b.measurable_w.div (b.measurable_Nr.comp measurable_snd)).real_toNNReal measurable_const

lemma continuousOn_w : ContinuousOn b.w b.Qc := by
  unfold w
  exact (b.continuous_D.pow _).continuousOn.inv₀ fun z hz => pow_ne_zero _ (b.D_pos hz).ne'

lemma isCompact_Qc : IsCompact b.Qc := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

/-- uniform continuity in `y` -/
lemma dens_unif {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ u ∈ Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ,
    ∀ y ∈ Metric.ball b.y₀ b.ρ, ∀ y' ∈ Metric.ball b.y₀ b.ρ, dist y y' < δ →
      |(b.dens u y : ℝ) - b.dens u y'| < ε := by
  have hk := b.kb_pos
  have hv := b.v_pos
  set c := b.kb⁻¹ * b.v with hc
  have hc0 : 0 < c := mul_pos (inv_pos.2 hk) hv
  -- the modulus of continuity needed for `w`
  set η := ε / (2 * (1 / c + b.kb * b.v / c ^ 2)) with hη
  have hden : 0 < 1 / c + b.kb * b.v / c ^ 2 := by positivity
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hδw⟩ := Metric.uniformContinuousOn_iff.1
    (b.isCompact_Qc.uniformContinuousOn_of_continuous b.continuousOn_w) η hη0
  refine ⟨δ, hδ, fun u hu y hy y' hy' hd => ?_⟩
  have hw : ∀ u ∈ Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ,
      |b.w (u, y) - b.w (u, y')| ≤ η := fun u hu => by
    refine (hδw (u, y) ⟨Metric.ball_subset_closedBall hu, b.mem_cb hy⟩ (u, y')
      ⟨Metric.ball_subset_closedBall hu, b.mem_cb hy'⟩ ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hd
  have hN : |b.Nr y - b.Nr y'| ≤ η * b.v := by
    unfold Nr
    rw [← integral_sub (b.integrableOn_w (b.mem_cb hy)) (b.integrableOn_w (b.mem_cb hy')),
      ← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun u hu => hw u hu
  have hz : (u, y) ∈ b.Q := ⟨hu, hy⟩
  have hz' : (u, y') ∈ b.Q := ⟨hu, hy'⟩
  rw [b.dens_eq hz, b.dens_eq hz']
  have hN1 := b.Nr_ge (b.mem_cb hy)
  have hN2 := b.Nr_ge (b.mem_cb hy')
  have hN1' := b.Nr_pos (b.mem_cb hy)
  have hN2' := b.Nr_pos (b.mem_cb hy')
  have hwb := b.w_bounds (b.Q_subset hz')
  have hw0 := b.w_pos (b.Q_subset hz')
  have e : b.w (u, y) / b.Nr y - b.w (u, y') / b.Nr y' =
      (b.w (u, y) - b.w (u, y')) / b.Nr y +
        b.w (u, y') * (b.Nr y' - b.Nr y) / (b.Nr y * b.Nr y') := by
    field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_div, abs_div, abs_mul, abs_of_pos hN1', abs_of_pos hw0, abs_of_pos (mul_pos hN1' hN2')]
  have h1 : |b.w (u, y) - b.w (u, y')| / b.Nr y ≤ η / c := by
    gcongr
    · exact hw u hu
  have h2 : b.w (u, y') * |b.Nr y' - b.Nr y| / (b.Nr y * b.Nr y') ≤ b.kb * (η * b.v) / c ^ 2 := by
    rw [abs_sub_comm, sq]
    gcongr
    · exact hwb.2
  have h3 : η / c + b.kb * (η * b.v) / c ^ 2 = ε / 2 := by
    have : η / c + b.kb * (η * b.v) / c ^ 2 = η * (1 / c + b.kb * b.v / c ^ 2) := by ring
    rw [this, hη]; field_simp
  linarith

/-! ### The box -/

/-- **The product box** (tex 4997–5007) -/
noncomputable def box : Theorem18Top.ProductBox (unitAreaLocus A) where
  P := Fin (G.V.dV - 1) → ℝ
  T := Fin G.V.dV → ℝ
  vol := volume
  O := Metric.ball 0 b.ρ
  I := Metric.ball b.y₀ b.ρ
  I₀ := Metric.ball b.y₀ (b.ρ / 2)
  Z u y := G.pr (b.Zm (u, y))
  dens := b.dens
  W := b.amb univ
  yc := b.yc

lemma measurable_Z : Measurable fun z => G.pr (b.Zm z) := G.pr_cont.measurable.comp b.measurable_Zm

lemma Zm_mem {z} (hz : z ∈ b.Q) : b.Zm z ∈ b.Wt := by rw [b.Zm_eq hz]; exact ⟨z, hz, rfl⟩

lemma yc_Z (hG : Sat7.ProperMod G) {z} (hz : z ∈ b.Q) : b.yc (G.pr (b.Zm z)) = z.2 := by
  rw [b.yc_pr hG (b.Zm_mem hz), b.Zm_eq hz, b.dev_Zt' (b.Q_subset hz)]

/-- **The affine measure on the box in the product coordinates** -/
theorem exists_restrict (hG : Sat7.ProperMod G) : ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ∞ ∧
    ∀ f : unitAreaLocus A → ℝ≥0∞, Measurable f → ∫⁻ x in b.amb univ, f x ∂μ =
      K * ∫⁻ z in b.Q, ENNReal.ofReal (b.w z) * f (G.pr (b.Zm z)) := by
  obtain ⟨K, hK0, hKt, hK⟩ := b.exists_density
  have hwm : Measurable fun z => ENNReal.ofReal (b.w z) :=
    ENNReal.measurable_ofReal.comp b.measurable_w
  have h : μ.restrict (b.amb univ) = (K • ((volume.restrict b.Q).withDensity
      fun z => ENNReal.ofReal (b.w z))).map fun z => G.pr (b.Zm z) := by
    ext E hE
    rw [Measure.map_apply b.measurable_Z hE, smul_apply, smul_eq_mul,
      withDensity_apply _ (b.measurable_Z hE), Measure.restrict_restrict (b.measurable_Z hE),
      Measure.restrict_apply hE]
    have h1 : μ (E ∩ b.amb univ) = μ (G.pr '' (b.Wt ∩ G.pr ⁻¹' E)) := by
      refine measure_congr ?_
      filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
      refine ⟨fun h => ?_, ?_⟩
      · obtain ⟨q, hq, -, rfl⟩ := b.exists_of_mem_amb h.2 hx
        exact ⟨q, ⟨hq, h.1⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hqE⟩, rfl⟩
        exact ⟨hqE, b.pr_mem_amb hG isOpen_univ hq trivial⟩
    rw [h1, hK _ inter_subset_left (b.isOpen_Wt.measurableSet.inter (G.pr_cont.measurable hE))]
    congr 3
    ext z
    constructor
    · rintro ⟨hz, h2⟩; exact ⟨h2.2, hz⟩
    · rintro ⟨h2, hz⟩; exact ⟨hz, b.Zm_mem hz, h2⟩
  refine ⟨K, hK0, hKt, fun f hf => ?_⟩
  rw [h, lintegral_map hf b.measurable_Z, lintegral_smul_measure, smul_eq_mul]
  congr 1
  exact lintegral_withDensity_eq_lintegral_mul _ hwm (hf.comp b.measurable_Z)

/-- integration over the coordinate box, second rows outside -/
lemma lintegral_Q {f : (Fin (G.V.dV - 1) → ℝ) × (Fin G.V.dV → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in b.Q, f z = ∫⁻ y in Metric.ball b.y₀ b.ρ,
      ∫⁻ u in Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ, f (u, y) := by
  rw [Q, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact lintegral_prod_symm' _ hf

/-- the integral against the normalized section volume -/
lemma lintegral_L {f : unitAreaLocus A → ℝ≥0∞} (hf : Measurable f) (y : Fin G.V.dV → ℝ) :
    ∫⁻ x, f x ∂(b.box.L y) = ∫⁻ u in Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ,
      (b.dens u y : ℝ≥0∞) * f (G.pr (b.Zm (u, y))) := by
  have h1 : Measurable fun u => G.pr (b.Zm (u, y)) :=
    b.measurable_Z.comp (measurable_id.prodMk measurable_const)
  have h2 : Measurable fun u => (b.dens u y : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp
    (b.measurable_dens.comp (measurable_id.prodMk measurable_const))
  show ∫⁻ x, f x ∂(((volume.restrict (Metric.ball 0 b.ρ)).withDensity
    fun u => (b.dens u y : ℝ≥0∞)).map fun u => G.pr (b.Zm (u, y))) = _
  rw [lintegral_map hf h1]
  exact lintegral_withDensity_eq_lintegral_mul _ h2 (hf.comp h1)

/-- **The affine measure has the normalized section volumes as conditional measures** (tex
5009–5012) -/
theorem disintegrates (hG : Sat7.ProperMod G) : b.box.Disintegrates μ := by
  obtain ⟨K, -, -, hK⟩ := b.exists_restrict hG
  intro f hf
  set F : (Fin G.V.dV → ℝ) → ℝ≥0∞ := fun y => ∫⁻ x, f x ∂(b.box.L y) with hF
  have hdm : Measurable fun z : (Fin (G.V.dV - 1) → ℝ) × (Fin G.V.dV → ℝ) =>
      (b.dens z.1 z.2 : ℝ≥0∞) * f (G.pr (b.Zm z)) :=
    (measurable_coe_nnreal_ennreal.comp b.measurable_dens).mul (hf.comp b.measurable_Z)
  have hFm : Measurable F := by
    have : F = fun y => ∫⁻ u in Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ,
        (b.dens u y : ℝ≥0∞) * f (G.pr (b.Zm (u, y))) := funext fun y => b.lintegral_L hf y
    rw [this]
    exact hdm.lintegral_prod_left'
  have hwm : Measurable fun z => ENNReal.ofReal (b.w z) :=
    ENNReal.measurable_ofReal.comp b.measurable_w
  show ∫⁻ x in b.amb univ, f x ∂μ = ∫⁻ y, F y ∂((μ.restrict (b.amb univ)).map b.yc)
  rw [lintegral_map hFm b.measurable_yc, hK f hf,
    show ∫⁻ x in b.amb univ, F (b.yc x) ∂μ = _ from hK _ (hFm.comp b.measurable_yc)]
  congr 1
  have hA : ∫⁻ z in b.Q, ENNReal.ofReal (b.w z) * f (G.pr (b.Zm z)) =
      ∫⁻ y in Metric.ball b.y₀ b.ρ, ∫⁻ u in Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ,
        ENNReal.ofReal (b.w (u, y)) * f (G.pr (b.Zm (u, y))) :=
    b.lintegral_Q (hwm.mul (hf.comp b.measurable_Z))
  have hB : ∫⁻ z in b.Q, ENNReal.ofReal (b.w z) * F (b.yc (G.pr (b.Zm z))) =
      ∫⁻ y in Metric.ball b.y₀ b.ρ, ∫⁻ u in Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ,
        ENNReal.ofReal (b.w (u, y)) * F (b.yc (G.pr (b.Zm (u, y)))) :=
    b.lintegral_Q (hwm.mul ((hFm.comp b.measurable_yc).comp b.measurable_Z))
  rw [hA, hB]
  refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
  have hy' := b.mem_cb hy
  have h1 : ∫⁻ u in Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ, ENNReal.ofReal (b.w (u, y)) *
      F (b.yc (G.pr (b.Zm (u, y)))) = ENNReal.ofReal (b.Nr y) * F y := by
    have hwu : Measurable fun u => ENNReal.ofReal (b.w (u, y)) :=
      hwm.comp (measurable_id.prodMk measurable_const)
    rw [b.ofReal_Nr hy', ← lintegral_mul_const _ hwu]
    refine setLIntegral_congr_fun measurableSet_ball fun u hu => ?_
    show _ * F (b.yc (G.pr (b.Zm (u, y)))) = _
    rw [b.yc_Z hG (show (u, y) ∈ b.Q from ⟨hu, hy⟩)]
  refine Eq.trans ?_ h1.symm
  rw [hF]
  simp only
  rw [b.lintegral_L hf y, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_ball fun u hu => ?_
  show ENNReal.ofReal (b.w (u, y)) * f (G.pr (b.Zm (u, y))) = _
  rw [← mul_assoc, b.dens_eq' (show (u, y) ∈ b.Q from ⟨hu, hy⟩)]

/-- "Its transverse marginal has full support on `I`" (tex 5012) -/
theorem transverse (hG : Sat7.ProperMod G) {y : Fin G.V.dV → ℝ} (hy : y ∈ Metric.ball b.y₀ b.ρ)
    {r : ℝ} (hr : 0 < r) :
    0 < ((μ.restrict (b.amb univ)).map b.yc) (Metric.ball y r ∩ Metric.ball b.y₀ b.ρ) := by
  obtain ⟨K, hK0, -, hK⟩ := b.exists_restrict hG
  have hB : MeasurableSet (Metric.ball y r ∩ Metric.ball b.y₀ b.ρ) :=
    measurableSet_ball.inter measurableSet_ball
  rw [Measure.map_apply b.measurable_yc hB, ← lintegral_indicator_one (b.measurable_yc hB),
    hK _ (measurable_one.indicator (b.measurable_yc hB))]
  refine ENNReal.mul_pos hK0 (ne_of_gt ?_)
  set S : Set ((Fin (G.V.dV - 1) → ℝ) × (Fin G.V.dV → ℝ)) :=
    Metric.ball 0 b.ρ ×ˢ (Metric.ball y r ∩ Metric.ball b.y₀ b.ρ) with hS
  have hSo : IsOpen S := Metric.isOpen_ball.prod (Metric.isOpen_ball.inter Metric.isOpen_ball)
  have hSQ : S ⊆ b.Q := fun z hz => ⟨hz.1, hz.2.2⟩
  have h1 : 0 < ∫⁻ _ in S, ENNReal.ofReal b.kb⁻¹ := by
    rw [setLIntegral_const]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (inv_pos.2 b.kb_pos)).ne'
      (hSo.measure_pos volume ⟨(0, y), Metric.mem_ball_self b.hρ, Metric.mem_ball_self hr, hy⟩).ne'
  refine h1.trans_le ((setLIntegral_mono' hSo.measurableSet fun z hz => ?_).trans
    (lintegral_mono_set hSQ))
  have hz' := hSQ hz
  rw [indicator_of_mem, Pi.one_apply, mul_one]
  · exact ENNReal.ofReal_le_ofReal (b.w_bounds (b.Q_subset hz')).1
  · rw [mem_preimage, b.yc_Z hG hz']; exact hz.2

/-- **The box is regular**, given the equicontinuity step `terminal`. -/
theorem isRegular (hG : Sat7.ProperMod G)
    (hterm : ∀ f : unitAreaLocus A → ℝ, Continuous f → HasCompactSupport f → ∀ ε > 0, ∃ δ > 0,
      ∀ t : ℝ, 0 ≤ t → ∀ u ∈ Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ,
        ∀ y ∈ Metric.ball b.y₀ b.ρ, ∀ y' ∈ Metric.ball b.y₀ b.ρ, dist y y' < δ →
          |f (SL2.aSL t • G.pr (b.Zm (u, y))) - f (SL2.aSL t • G.pr (b.Zm (u, y')))| < ε) :
    b.box.IsRegular μ where
  measurable_Z := b.measurable_Z
  measurable_dens := b.measurable_dens
  measurable_yc := b.measurable_yc
  sFinite_vol := inferInstanceAs (SFinite (volume : Measure (Fin (G.V.dV - 1) → ℝ)))
  measurableSet_O := show MeasurableSet (Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ) from
    measurableSet_ball
  vol_O := show (volume : Measure (Fin (G.V.dV - 1) → ℝ)) (Metric.ball 0 b.ρ) ≠ ∞ from
    measure_ball_lt_top.ne
  isOpen_I := Metric.isOpen_ball
  isOpen_W := b.isOpen_amb _
  mapsTo y hy u hu := ⟨b.pr_mem_amb hG isOpen_univ (b.Zm_mem ⟨hu, hy⟩) trivial,
    b.yc_Z hG (z := (u, y)) ⟨hu, hy⟩⟩
  yc_mem _ hx := b.yc_mem hG hx
  dens_normalized y hy := by
    have h := b.Nr_pos (b.mem_cb hy)
    have h2 : Measurable fun u => (b.dens u y : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp
      (b.measurable_dens.comp (measurable_id.prodMk measurable_const))
    have h1 : ENNReal.ofReal (b.Nr y) * ∫⁻ u in Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ,
        (b.dens u y : ℝ≥0∞) = ENNReal.ofReal (b.Nr y) * 1 := by
      rw [← lintegral_const_mul _ h2, mul_one, b.ofReal_Nr (b.mem_cb hy)]
      refine setLIntegral_congr_fun measurableSet_ball fun u hu => ?_
      show _ * (b.dens u y : ℝ≥0∞) = _
      rw [← b.ofReal_Nr (b.mem_cb hy)]
      exact b.dens_eq' (show (u, y) ∈ b.Q from ⟨hu, hy⟩)
    exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 h).ne' ENNReal.ofReal_ne_top).1 h1
  dens_bdd := by
    refine ⟨b.kb / (b.kb⁻¹ * b.v), fun u y => ?_⟩
    have h0 : 0 < b.kb⁻¹ * b.v := mul_pos (inv_pos.2 b.kb_pos) b.v_pos
    by_cases h : (u, y) ∈ b.Q
    · show (b.dens u y : ℝ) ≤ _
      rw [b.dens_eq h]
      have := b.kb_pos
      exact div_le_div₀ this.le (b.w_bounds (b.Q_subset h)).2 h0 (b.Nr_ge (b.mem_cb h.2))
    · show (b.dens u y : ℝ) ≤ _
      have h1 : b.dens u y = 0 := ite_eq_right h
      rw [h1]
      exact (div_pos b.kb_pos h0).le
  dens_unif _ hε := b.dens_unif hε
  affine := b.disintegrates hG
  transverse_support y hy r hr := b.transverse hG hy hr
  terminal := hterm
  isOpen_I₀ := Metric.isOpen_ball
  nonempty_I₀ := ⟨b.y₀, Metric.mem_ball_self (half_pos b.hρ)⟩
  isCompact_closure_I₀ := (isCompact_closedBall b.y₀ (b.ρ / 2)).of_isClosed_subset isClosed_closure
    Metric.closure_ball_subset_closedBall
  closure_I₀_subset := Metric.closure_ball_subset_closedBall.trans
    (Metric.closedBall_subset_ball (half_lt_self b.hρ))
  isOpen_sub := by
    have h := b.sub_eq hG
    show IsOpen (b.amb univ ∩ b.yc ⁻¹' Metric.ball b.y₀ (b.ρ / 2))
    rw [h]; exact b.isOpen_amb _

end BoxChart

end Sat9Box
end RationalBilliards
