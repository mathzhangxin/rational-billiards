/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec12_Closing.ProductChart

/-!
# The affine measure in a product chart

For a product chart `b : BoxChart G` the lifted box is `W̃ = Z̃(O × I)`, open in the marked cover
(`isOpen_Wt`), with coordinates `cd q = (u, y)`.  `exists_density`: there is a constant
`0 < K < ∞` with `μ (pr '' T) = K ∫_{(u, y) ∈ O × I, Z̃(u, y) ∈ T} Ω(x₀ + ι u, y)^{-dim V} du dy`
for every Borel `T ⊆ W̃` ("Its density in `p` is proportional to `Ω(p, y)^{-dim V}`, by the radial
Jacobian … slicing the coned Lebesgue measure at area one contributes a factor depending only on
`y`").
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal MatrixGroups

set_option linter.unusedSectionVars false

namespace RationalBilliards
namespace Sat9Box

open Dynamics Moduli Thm18 SectionToBox

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the pairing of two continuous maps is continuous -/
lemma continuous_Ω₂ (V : VModel) {Z : Type*} [TopologicalSpace Z] {f f' : Z → (Fin V.dV → ℝ)}
    (hf : Continuous f) (hf' : Continuous f') : Continuous fun z => V.Ωf (f z) (f' z) := by
  have habs : Continuous V.absP := LinearMap.continuous_of_finiteDimensional _
  simp only [VModel.Ωf_apply]
  exact (habs.comp hf).dotProduct (Continuous.matrix_mulVec continuous_const (habs.comp hf'))

namespace BoxChart

variable {G : Cover (g := g) (κ := κ) μ} (b : BoxChart G)

/-- the closed coordinate box -/
def Qc : Set ((Fin (G.V.dV - 1) → ℝ) × (Fin G.V.dV → ℝ)) :=
  Metric.closedBall 0 b.ρ ×ˢ Metric.closedBall b.y₀ b.ρ

/-- the open coordinate box `O × I` -/
def Q : Set ((Fin (G.V.dV - 1) → ℝ) × (Fin G.V.dV → ℝ)) :=
  Metric.ball 0 b.ρ ×ˢ Metric.ball b.y₀ b.ρ

/-- the denominator `Ω(p, y)`, `p = x₀ + ι u` -/
noncomputable def D (z : (Fin (G.V.dV - 1) → ℝ) × (Fin G.V.dV → ℝ)) : ℝ :=
  G.V.Ωf (b.x₀ + b.ι z.1) z.2

/-- the density `Ω(p, y)^{-dim V}` -/
noncomputable def w (z : (Fin (G.V.dV - 1) → ℝ) × (Fin G.V.dV → ℝ)) : ℝ :=
  (b.D z ^ (G.V.dV - 1 + 1))⁻¹

/-- the coordinates of a point of the cover -/
noncomputable def cd (q : G.Mt) : (Fin (G.V.dV - 1) → ℝ) × (Fin G.V.dV → ℝ) :=
  (b.l ((G.V.Ωf (G.dev q).1 b.y₀)⁻¹ • (G.dev q).1 - b.x₀), (G.dev q).2)

/-- the lifted box -/
def Wt : Set G.Mt := b.Zt '' b.Q

lemma Q_subset : b.Q ⊆ b.Qc := prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall

lemma isOpen_Q : IsOpen b.Q := Metric.isOpen_ball.prod Metric.isOpen_ball

lemma continuous_D : Continuous b.D := by
  have h1 : Continuous b.ι := b.ι.continuous_of_finiteDimensional
  exact continuous_Ω₂ G.V (continuous_const.add (h1.comp continuous_fst)) continuous_snd

lemma D_pos {z} (hz : z ∈ b.Qc) : 0 < b.D z := lt_trans (by norm_num) (b.hD _ hz.1 _ hz.2).1

lemma dev_Zt' {z} (hz : z ∈ b.Qc) : G.dev (b.Zt z) = ((b.D z)⁻¹ • (b.x₀ + b.ι z.1), z.2) :=
  b.dev_Zt z hz

lemma Ω_p (u) : G.V.Ωf (b.x₀ + b.ι u) b.y₀ = 1 := by
  rw [LinearMap.map_add₂, b.hx₀, b.hιy, add_zero]

include b in
lemma dim_eq : G.V.dV = G.V.dV - 1 + 1 := by
  have h : b.x₀ ≠ 0 := fun h => by
    have := b.hx₀; rw [h, map_zero, LinearMap.zero_apply] at this; exact zero_ne_one this
  have : G.V.dV ≠ 0 := fun h0 => h (funext fun i => absurd i.2 (by omega))
  omega

lemma Ω_dev_Zt {z} (hz : z ∈ b.Qc) : G.V.Ωf (G.dev (b.Zt z)).1 b.y₀ = (b.D z)⁻¹ := by
  rw [b.dev_Zt' hz, LinearMap.map_smul₂, b.Ω_p, smul_eq_mul, mul_one]

lemma cd_Zt {z} (hz : z ∈ b.Qc) : b.cd (b.Zt z) = z := by
  have h0 := (b.D_pos hz).ne'
  rw [cd, b.Ω_dev_Zt hz, b.dev_Zt' hz, inv_inv, smul_inv_smul₀ h0, add_sub_cancel_left, b.hlι]

/-- the lifted box in terms of the coordinates -/
lemma mem_Wt {q : G.Mt} : q ∈ b.Wt ↔ q ∈ b.Oo ∧ 0 < G.V.Ωf (G.dev q).1 b.y₀ ∧ b.cd q ∈ b.Q := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' := b.Q_subset hz
    exact ⟨b.Zt_mem z hz', by rw [b.Ω_dev_Zt hz']; exact inv_pos.2 (b.D_pos hz'),
      by rw [b.cd_Zt hz']; exact hz⟩
  · rintro ⟨hq, ha, hz⟩
    refine ⟨b.cd q, hz, ?_⟩
    have hz' := b.Q_subset hz
    refine b.inj_dev (b.Zt_mem _ hz') hq ?_
    set a := G.V.Ωf (G.dev q).1 b.y₀ with had
    have h1 : b.ι (b.cd q).1 = a⁻¹ • (G.dev q).1 - b.x₀ := by
      refine b.hιl _ ?_
      rw [map_sub, LinearMap.sub_apply, LinearMap.map_smul₂, b.hx₀, ← had, smul_eq_mul,
        inv_mul_cancel₀ ha.ne', sub_self]
    have h2 : b.x₀ + b.ι (b.cd q).1 = a⁻¹ • (G.dev q).1 := by rw [h1]; abel
    have h3 : b.D (b.cd q) = a⁻¹ := by
      rw [D, h2, LinearMap.map_smul₂, show (b.cd q).2 = (G.dev q).2 from rfl, G.dev_area,
        smul_eq_mul, mul_one]
    rw [b.dev_Zt' hz', h2, h3, inv_inv, smul_inv_smul₀ ha.ne']
    rfl

lemma Zt_cd {q : G.Mt} (hq : q ∈ b.Wt) : b.Zt (b.cd q) = q := by
  obtain ⟨z, hz, rfl⟩ := hq
  rw [b.cd_Zt (b.Q_subset hz)]

lemma continuousOn_cd : ContinuousOn b.cd {q | 0 < G.V.Ωf (G.dev q).1 b.y₀} := by
  have h1 : Continuous fun q : G.Mt => (G.dev q).1 := continuous_fst.comp G.dev_cont
  have h2 : Continuous fun q : G.Mt => G.V.Ωf (G.dev q).1 b.y₀ :=
    continuous_Ω₂ G.V h1 continuous_const
  have h3 : Continuous b.l := b.l.continuous_of_finiteDimensional
  have h4 : ContinuousOn (fun q : G.Mt => (G.V.Ωf (G.dev q).1 b.y₀)⁻¹ • (G.dev q).1 - b.x₀)
      {q | 0 < G.V.Ωf (G.dev q).1 b.y₀} :=
    ((h2.continuousOn.inv₀ fun q hq => ne_of_gt hq).smul h1.continuousOn).sub continuousOn_const
  have h5 : Continuous fun q : G.Mt => (G.dev q).2 := continuous_snd.comp G.dev_cont
  exact (h3.comp_continuousOn h4).prodMk h5.continuousOn

lemma isOpen_pos : IsOpen {q : G.Mt | 0 < G.V.Ωf (G.dev q).1 b.y₀} :=
  isOpen_lt continuous_const (continuous_Ω₂ G.V (continuous_fst.comp G.dev_cont) continuous_const)

/-- the part of the lifted box over an open set of coordinates is open -/
lemma isOpen_part {S : Set ((Fin (G.V.dV - 1) → ℝ) × (Fin G.V.dV → ℝ))} (hS : IsOpen S) :
    IsOpen (b.Wt ∩ b.cd ⁻¹' S) := by
  have h : b.Wt ∩ b.cd ⁻¹' S =
      b.Oo ∩ ({q : G.Mt | 0 < G.V.Ωf (G.dev q).1 b.y₀} ∩ b.cd ⁻¹' (b.Q ∩ S)) := by
    ext q
    simp only [mem_inter_iff, b.mem_Wt, mem_preimage, mem_ofPred_eq]
    tauto
  rw [h]
  exact b.isOpen_Oo.inter (b.continuousOn_cd.isOpen_inter_preimage b.isOpen_pos
    (b.isOpen_Q.inter hS))

lemma isOpen_Wt : IsOpen b.Wt := by
  have := b.isOpen_part isOpen_univ
  rwa [preimage_univ, inter_univ] at this

lemma Wt_subset : b.Wt ⊆ b.Oo := fun _ hq => (b.mem_Wt.1 hq).1

lemma center_mem : ((0 : Fin (G.V.dV - 1) → ℝ), b.y₀) ∈ b.Q :=
  ⟨Metric.mem_ball_self b.hρ, Metric.mem_ball_self b.hρ⟩

open Classical in
/-- the chart, extended by a constant: a Borel map -/
noncomputable def Zm : (Fin (G.V.dV - 1) → ℝ) × (Fin G.V.dV → ℝ) → G.Mt :=
  b.Q.piecewise b.Zt fun _ => b.Zt (0, b.y₀)

lemma Zm_eq {z} (hz : z ∈ b.Q) : b.Zm z = b.Zt z := by
  classical exact piecewise_eq_of_mem _ _ _ hz

lemma measurable_Zm : Measurable b.Zm := by
  classical
  exact (b.Zt_cont.mono b.Q_subset).measurable_piecewise continuousOn_const
    b.isOpen_Q.measurableSet

lemma measurable_D : Measurable b.D := b.continuous_D.measurable

lemma measurable_w : Measurable b.w := (b.measurable_D.pow_const _).inv

/-- the constant of the radial interval -/
noncomputable def cJ : ℝ≥0∞ := ∫⁻ r in Ioo (1 - b.ε) (1 + b.ε),
  ENNReal.ofReal (2 * r ^ (2 * (G.V.dV - 1) + 1))

lemma cJ_ne_top : b.cJ ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioo (1 - b.ε) (1 + b.ε),
    ENNReal.ofReal (2 * 2 ^ (2 * (G.V.dV - 1) + 1))) ?_ ?_
  · rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · refine setLIntegral_mono measurable_const fun r hr => ENNReal.ofReal_le_ofReal ?_
    have h1 := b.hε1
    have h2 : 0 < r := by linarith [hr.1]
    have h3 : r ≤ 2 := by linarith [hr.2]
    gcongr

lemma cJ_ne_zero : b.cJ ≠ 0 := by
  have hm : Measurable fun r : ℝ => ENNReal.ofReal (2 * r ^ (2 * (G.V.dV - 1) + 1)) := by fun_prop
  refine ((setLIntegral_pos_iff hm).2 ?_).ne'
  have h1 : Ioo (1 - b.ε) (1 + b.ε) ⊆
      Function.support (fun r : ℝ => ENNReal.ofReal (2 * r ^ (2 * (G.V.dV - 1) + 1))) ∩
        Ioo (1 - b.ε) (1 + b.ε) := fun r hr => by
    refine ⟨?_, hr⟩
    have h2 : 0 < r := by linarith [hr.1, b.hε1]
    rw [Function.mem_support]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono h1)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.2 (by linarith [b.hε])

set_option maxHeartbeats 1600000 in
/-- the volume of a cone in the coordinates -/
theorem exists_cone : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ T ⊆ b.Wt, MeasurableSet T →
    volume (coneSet G (Ioo (1 - b.ε) (1 + b.ε)) T) =
      c * ∫⁻ z in b.Q ∩ b.Zm ⁻¹' T, ENNReal.ofReal (b.w z) := by
  classical
  have := G.locallyCompactSpace_Mt
  have : PolishSpace G.Mt := Labels.polishSpace_of_locallyCompact G.Mt
  have hιi : Function.Injective b.ι := fun u u' h => by rw [← b.hlι u, h, b.hlι]
  obtain ⟨c, hc0, hct, hc⟩ := lintegral_cone b.dim_eq hιi b.hx₀ b.hιy
  refine ⟨c * b.cJ, mul_ne_zero hc0 b.cJ_ne_zero, ENNReal.mul_ne_top hct b.cJ_ne_top,
    fun T hT hTm => ?_⟩
  set J := Ioo (1 - b.ε) (1 + b.ε) with hJ
  have hJpos : ∀ r ∈ J, 0 < r := fun r hr => by linarith [hr.1, b.hε1]
  have hsq : ∀ (r : ℝ) (q : G.Mt), G.V.Ωf (r • (G.dev q).1) (r • (G.dev q).2) = r ^ 2 :=
      fun r q => by
    rw [LinearMap.map_smul₂, map_smul, G.dev_area, smul_eq_mul, smul_eq_mul]; ring
  -- the cone is a Borel set
  have hZm : MeasurableSet (coneSet G J T) := by
    have h1 : coneSet G J T =
        (fun x : ℝ × G.Mt => (x.1 • (G.dev x.2).2, x.1 • (G.dev x.2).1)) '' (J ×ˢ T) := by
      ext z
      constructor
      · rintro ⟨r, hr, q, hq, rfl⟩; exact ⟨(r, q), ⟨hr, hq⟩, rfl⟩
      · rintro ⟨⟨r, q⟩, ⟨hr, hq⟩, rfl⟩; exact ⟨r, hr, q, hq, rfl⟩
    rw [h1]
    refine (measurableSet_Ioo.prod hTm).image_of_continuousOn_injOn (Continuous.continuousOn ?_) ?_
    · exact (continuous_fst.smul (continuous_snd.comp (G.dev_cont.comp continuous_snd))).prodMk
        (continuous_fst.smul (continuous_fst.comp (G.dev_cont.comp continuous_snd)))
    · rintro ⟨r, q⟩ ⟨hr, hq⟩ ⟨r', q'⟩ ⟨hr', hq'⟩ h
      have ha := congrArg Prod.fst h
      have hb := congrArg Prod.snd h
      simp only at ha hb hr hr' hq hq'
      have e : r = r' := by
        have h2 := hsq r q
        rw [ha, hb, hsq] at h2
        exact ((sq_eq_sq₀ (hJpos _ hr').le (hJpos _ hr).le).1 h2).symm
      subst e
      have h3 := smul_right_injective _ (hJpos _ hr).ne' ha
      have h4 := smul_right_injective _ (hJpos _ hr).ne' hb
      exact Prod.ext rfl (b.inj_dev (b.Wt_subset (hT hq)) (b.Wt_subset (hT hq')) (Prod.ext h4 h3))
  set S := b.Q ∩ b.Zm ⁻¹' T with hSd
  have hSm : MeasurableSet S := b.isOpen_Q.measurableSet.inter (b.measurable_Zm hTm)
  have hφ : Measurable (S.indicator fun z => ENNReal.ofReal (b.w z)) :=
    (ENNReal.measurable_ofReal.comp b.measurable_w).indicator hSm
  rw [← lintegral_indicator_one hZm, hc _ (measurable_one.indicator hZm) ?_]
  swap
  · intro z hz
    have hz' : z ∈ coneSet G J T := by
      by_contra h; exact hz (indicator_of_notMem h _)
    obtain ⟨r, hr, q, hq, rfl⟩ := hz'
    refine ⟨?_, ?_⟩
    · show 0 < G.V.Ωf (r • (G.dev q).1) b.y₀
      rw [LinearMap.map_smul₂]
      exact mul_pos (hJpos r hr) (b.mem_Wt.1 (hT hq)).2.1
    · show 0 < G.V.Ωf (r • (G.dev q).1) (r • (G.dev q).2)
      rw [hsq]; exact pow_pos (hJpos r hr) 2
  -- membership in the cone in the coordinates
  have hmem : ∀ u, ∀ r ∈ Ioi (0 : ℝ), ∀ y ∈ {y | 0 < G.V.Ωf (b.x₀ + b.ι u) y},
      ((r • y, (r / G.V.Ωf (b.x₀ + b.ι u) y) • (b.x₀ + b.ι u)) ∈ coneSet G J T ↔
        r ∈ J ∧ (u, y) ∈ S) := by
    intro u r hr y hy
    have hr' : 0 < r := hr
    have hy' : 0 < G.V.Ωf (b.x₀ + b.ι u) y := hy
    set d := G.V.Ωf (b.x₀ + b.ι u) y with hd
    constructor
    · rintro ⟨r', hr'J, q, hq, h⟩
      have ha := congrArg Prod.fst h
      have hb := congrArg Prod.snd h
      simp only at ha hb
      have e : r = r' := by
        have h2 := hsq r' q
        rw [← ha, ← hb, LinearMap.map_smul₂, map_smul, ← hd, smul_eq_mul, smul_eq_mul] at h2
        have h3 : r ^ 2 = r' ^ 2 := by rw [← h2]; field_simp
        exact (sq_eq_sq₀ hr'.le (hJpos _ hr'J).le).1 h3
      subst e
      have h3 : y = (G.dev q).2 := smul_right_injective _ hr'.ne' ha
      have h4 : (G.dev q).1 = d⁻¹ • (b.x₀ + b.ι u) := by
        refine smul_right_injective _ hr'.ne' ?_
        show r • (G.dev q).1 = r • d⁻¹ • (b.x₀ + b.ι u)
        rw [← hb, smul_smul, div_eq_mul_inv]
      have h5 : b.cd q = (u, y) := by
        rw [cd, h4, LinearMap.map_smul₂, b.Ω_p, smul_eq_mul, mul_one, inv_inv,
          smul_inv_smul₀ hy'.ne', add_sub_cancel_left, b.hlι, ← h3]
      have h6 : (u, y) ∈ b.Q := h5 ▸ (b.mem_Wt.1 (hT hq)).2.2
      refine ⟨hr'J, h6, ?_⟩
      show b.Zm (u, y) ∈ T
      rw [b.Zm_eq h6, ← h5, b.Zt_cd (hT hq)]; exact hq
    · rintro ⟨hrJ, hQ, hT'⟩
      have hT'' : b.Zt (u, y) ∈ T := by rw [← b.Zm_eq hQ]; exact hT'
      refine ⟨r, hrJ, _, hT'', ?_⟩
      rw [b.dev_Zt' (b.Q_subset hQ)]
      show _ = (r • y, r • (b.D (u, y))⁻¹ • (b.x₀ + b.ι u))
      rw [smul_smul, ← div_eq_mul_inv]
      rfl
  have hint : ∀ u, ∫⁻ r in Ioi (0 : ℝ), ∫⁻ y in {y | 0 < G.V.Ωf (b.x₀ + b.ι u) y},
      ENNReal.ofReal (2 * r ^ (2 * (G.V.dV - 1) + 1)) *
        ENNReal.ofReal ((G.V.Ωf (b.x₀ + b.ι u) y ^ (G.V.dV - 1 + 1))⁻¹) *
          (coneSet G J T).indicator (1 : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) → ℝ≥0∞)
            (r • y, (r / G.V.Ωf (b.x₀ + b.ι u) y) • (b.x₀ + b.ι u)) =
      b.cJ * ∫⁻ y, S.indicator (fun z => ENNReal.ofReal (b.w z)) (u, y) := by
    intro u
    have hPm : MeasurableSet {y | 0 < G.V.Ωf (b.x₀ + b.ι u) y} :=
      measurableSet_lt measurable_const
        (G.V.Ωf (b.x₀ + b.ι u)).continuous_of_finiteDimensional.measurable
    have h1 : ∀ r ∈ Ioi (0 : ℝ), ∫⁻ y in {y | 0 < G.V.Ωf (b.x₀ + b.ι u) y},
        ENNReal.ofReal (2 * r ^ (2 * (G.V.dV - 1) + 1)) *
          ENNReal.ofReal ((G.V.Ωf (b.x₀ + b.ι u) y ^ (G.V.dV - 1 + 1))⁻¹) *
            (coneSet G J T).indicator (1 : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) → ℝ≥0∞)
              (r • y, (r / G.V.Ωf (b.x₀ + b.ι u) y) • (b.x₀ + b.ι u)) =
        J.indicator (fun r => ENNReal.ofReal (2 * r ^ (2 * (G.V.dV - 1) + 1))) r *
          ∫⁻ y, S.indicator (fun z => ENNReal.ofReal (b.w z)) (u, y) := by
      intro r hr
      have hφu : Measurable fun y => S.indicator (fun z => ENNReal.ofReal (b.w z)) (u, y) :=
        hφ.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_const_mul _ hφu, ← lintegral_indicator hPm]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ {y | 0 < G.V.Ωf (b.x₀ + b.ι u) y}
      · rw [indicator_of_mem hy]
        by_cases h2 : r ∈ J ∧ (u, y) ∈ S
        · rw [indicator_of_mem ((hmem u r hr y hy).2 h2), indicator_of_mem h2.1,
            indicator_of_mem h2.2, Pi.one_apply, mul_one]
          rfl
        · rw [indicator_of_notMem (fun h => h2 ((hmem u r hr y hy).1 h)), mul_zero]
          rcases not_and_or.1 h2 with h3 | h3
          · rw [indicator_of_notMem h3, zero_mul]
          · rw [indicator_of_notMem h3, mul_zero]
      · have hnS : (u, y) ∉ S := fun h => hy (b.D_pos (b.Q_subset h.1))
        have h0 : S.indicator (fun z => ENNReal.ofReal (b.w z)) (u, y) = 0 :=
          indicator_of_notMem hnS _
        rw [indicator_of_notMem hy, h0, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_mul_const'' _
      (((by fun_prop : Measurable fun r : ℝ =>
        ENNReal.ofReal (2 * r ^ (2 * (G.V.dV - 1) + 1))).indicator measurableSet_Ioo).aemeasurable)]
    congr 1
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.2 fun r hr => hJpos r hr]
    rfl
  simp only [hint]
  rw [lintegral_const_mul' _ _ b.cJ_ne_top, mul_assoc]
  congr 2
  rw [← lintegral_indicator hSm, Measure.volume_eq_prod, lintegral_prod _ hφ.aemeasurable]

/-- **The affine measure in the product chart** (tex 5007–5012) -/
theorem exists_density : ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ∞ ∧ ∀ T ⊆ b.Wt, MeasurableSet T →
    μ (G.pr '' T) = K * ∫⁻ z in b.Q ∩ b.Zm ⁻¹' T, ENNReal.ofReal (b.w z) := by
  obtain ⟨c, hc0, hct, hc⟩ := b.exists_cone
  have h : ∀ T ⊆ b.Wt, MeasurableSet T →
      μ (G.pr '' T) = b.C * c * ∫⁻ z in b.Q ∩ b.Zm ⁻¹' T, ENNReal.ofReal (b.w z) :=
    fun T hT hTm => by rw [b.sheet T (hT.trans b.Wt_subset) hTm, hc T hT hTm, mul_assoc]
  refine ⟨b.C * c, fun h0 => ?_, ENNReal.mul_ne_top b.hC hct, h⟩
  refine b.pos b.Wt b.isOpen_Wt ⟨_, b.center_mem, rfl⟩ ?_
  rw [h _ Subset.rfl b.isOpen_Wt.measurableSet, h0, zero_mul]

end BoxChart

end Sat9Box
end RationalBilliards
