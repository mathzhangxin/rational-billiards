/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.CoverSections

/-!
# Section 13: a marked surface has finitely many cyclic triple covers

* `exists_goodCov`: the punctured surface has a finite cover as in `GoodCov`: small disks, and
  four half-disks at every marked point, two of which lie in a disk with a radius removed;
* **`finite_covers`** (tex 5190–5192): "A marked surface has only finitely many such covers": the
  points of the stratum upstairs that cover a given surface are finitely many.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Sat13 Moduli

set_option linter.unusedSectionVars false

section Good

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀}

/-- the preimage of a set of the plane in a chart -/
noncomputable def cd (c : OpenPartialHomeomorph S₀ ℂ) (V : Set ℂ) : Set S₀ := c.source ∩ c ⁻¹' V

lemma cd_open (c : OpenPartialHomeomorph S₀ ℂ) {V : Set ℂ} (hV : IsOpen V) : IsOpen (cd c V) :=
  c.isOpen_inter_preimage hV

lemma cd_image (c : OpenPartialHomeomorph S₀ ℂ) {V : Set ℂ} (hV : V ⊆ c.target) :
    c.symm '' V = cd c V := by
  ext s
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨c.map_target (hV hz), by rw [mem_preimage, c.right_inv (hV hz)]; exact hz⟩
  · rintro ⟨hs, hsV⟩
    exact ⟨c s, hsV, c.left_inv hs⟩

lemma cd_conn (c : OpenPartialHomeomorph S₀ ℂ) {V : Set ℂ} (hV : V ⊆ c.target)
    (hc : Convex ℝ V) : IsPreconnected (cd c V) := by
  rw [← cd_image c hV]
  exact hc.isPreconnected.image _ (c.continuousOn_symm.mono hV)

/-- a convex disk of a chart -/
lemma par_disk (c : OpenPartialHomeomorph S₀ ℂ) {V : Set ℂ} (hVo : IsOpen V) (hc : Convex ℝ V)
    (hV : V ⊆ c.target) (hp : ∀ z ∈ V, c.symm z ∉ range p₀) : Par p₀ (cd c V) :=
  ⟨V, c.symm, c, hVo, hc, c.continuousOn_symm.mono hV, hp, c.continuousOn.mono inter_subset_left,
    fun _ hs => hs.2, fun _ hs => c.left_inv hs.1⟩

/-- the disk about `w₀` without the radius in the direction `- u⁻¹` -/
noncomputable def slitD (w₀ : ℂ) (ρ : ℝ) (u : ℂ) : Set ℂ :=
  ball w₀ ρ ∩ {w | (w - w₀) * u ∈ Complex.slitPlane}

lemma slitD_open (w₀ : ℂ) (ρ : ℝ) (u : ℂ) : IsOpen (slitD w₀ ρ u) :=
  isOpen_ball.inter (Complex.isOpen_slitPlane.preimage (by fun_prop))

/-- a disk of a chart without a radius is parametrized by a strip -/
lemma par_slit (c : OpenPartialHomeomorph S₀ ℂ) {w₀ u : ℂ} {ρ : ℝ} (hu : u ≠ 0)
    (hV : ball w₀ ρ ⊆ c.target) (hp : ∀ z ∈ ball w₀ ρ, z ≠ w₀ → c.symm z ∉ range p₀) :
    Par p₀ (cd c (slitD w₀ ρ u)) := by
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  let Q : Set ℂ := {z | z.re < Real.log (ρ * ‖u‖)} ∩ {z | |z.im| < Real.pi}
  let G : ℂ → ℂ := fun z => w₀ + u⁻¹ * Complex.exp z
  have hGc : Continuous G := by simp only [G]; fun_prop
  rcases le_or_gt ρ 0 with hρ | hρ
  · refine ⟨∅, c.symm, c, isOpen_empty, convex_empty, continuousOn_empty _, fun z hz => hz.elim,
      ?_, ?_, ?_⟩ <;> simp [cd, slitD, ball_eq_empty.2 hρ]
  have hGb : ∀ z ∈ Q, G z ∈ ball w₀ ρ ∧ G z ≠ w₀ := fun z hz => by
    have h1 : ‖u⁻¹ * Complex.exp z‖ < ρ := by
      rw [norm_mul, norm_inv, Complex.norm_exp, inv_mul_lt_iff₀ hun, mul_comm]
      exact (Real.lt_log_iff_exp_lt (by positivity)).1 hz.1
    refine ⟨by rw [mem_ball, dist_eq_norm]; simpa [G] using h1, fun h2 => ?_⟩
    have h3 : u⁻¹ * Complex.exp z = 0 := by simpa [G] using h2
    exact (mul_ne_zero (inv_ne_zero hu) (Complex.exp_ne_zero z)) h3
  refine ⟨Q, fun z => c.symm (G z), fun s => Complex.log ((c s - w₀) * u), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · exact (isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  · refine (convex_halfSpace_lt Complex.reCLM.isBoundedLinearMap.toIsLinearMap _).inter ?_
    have : {z : ℂ | |z.im| < Real.pi} = {z | -Real.pi < z.im} ∩ {z | z.im < Real.pi} := by
      ext z
      change |z.im| < Real.pi ↔ -Real.pi < z.im ∧ z.im < Real.pi
      exact abs_lt
    rw [this]
    exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
  · exact c.continuousOn_symm.comp hGc.continuousOn fun z hz => hV (hGb z hz).1
  · exact fun z hz => hp _ (hGb z hz).1 (hGb z hz).2
  · intro s hs
    refine ContinuousAt.continuousWithinAt (ContinuousAt.clog ?_ hs.2.2)
    exact ((c.continuousAt hs.1).sub continuousAt_const).mul continuousAt_const
  · intro s hs
    have h0 : (c s - w₀) * u ≠ 0 := Complex.slitPlane_ne_zero hs.2.2
    have hb : ‖c s - w₀‖ < ρ := by have := hs.2.1; rwa [mem_ball, dist_eq_norm] at this
    refine ⟨?_, ?_⟩
    · change (Complex.log _).re < _
      rw [Complex.log_re, norm_mul]
      exact Real.log_lt_log (by rw [← norm_mul]; exact norm_pos_iff.2 h0)
        (mul_lt_mul_of_pos_right hb hun)
    · change |(Complex.log _).im| < _
      rw [Complex.log_im, abs_lt]
      exact ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _)
        (Complex.mem_slitPlane_iff_arg.1 hs.2.2).1⟩
  · intro s hs
    have h0 : (c s - w₀) * u ≠ 0 := Complex.slitPlane_ne_zero hs.2.2
    have h1 : G (Complex.log ((c s - w₀) * u)) = c s := by
      simp only [G]
      rw [Complex.exp_log h0]; field_simp; ring
    change c.symm (G _) = s
    rw [h1, c.left_inv hs.1]

/-! ### Half-disks -/

/-- the four directions -/
noncomputable def dir : Fin 4 → ℂ := ![1, -Complex.I, -1, Complex.I]

/-- the half-disk in the direction `k` -/
noncomputable def halfD (w₀ : ℂ) (r : ℝ) (k : Fin 4) : Set ℂ :=
  ball w₀ r ∩ {w | 0 < ((w - w₀) * dir k).re}

lemma dir_ne (k : Fin 4) : dir k ≠ 0 := by
  fin_cases k <;> simp [dir, Complex.I_ne_zero]

lemma dir_re (k : Fin 4) (w : ℂ) : (w * dir k).re = ![w.re, w.im, -w.re, -w.im] k := by
  fin_cases k <;> simp [dir]

lemma halfD_open (w₀ : ℂ) (r : ℝ) (k : Fin 4) : IsOpen (halfD w₀ r k) :=
  isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))

lemma halfD_convex (w₀ : ℂ) (r : ℝ) (k : Fin 4) : Convex ℝ (halfD w₀ r k) := by
  refine (convex_ball w₀ r).inter ?_
  have h : {w : ℂ | 0 < ((w - w₀) * dir k).re} =
      {w | (w₀ * dir k).re < ((ContinuousLinearMap.mul ℝ ℂ).flip (dir k) |>
        fun L => Complex.reCLM.comp L) w} := by
    ext w; simp [sub_mul, mul_comm (dir k).re, mul_comm (dir k).im]
  rw [h]
  exact convex_halfSpace_gt (ContinuousLinearMap.isBoundedLinearMap _).toIsLinearMap _

lemma halfD_sub (w₀ : ℂ) {r ρ : ℝ} (h : r ≤ ρ) (k : Fin 4) : halfD w₀ r k ⊆ slitD w₀ ρ (dir k) :=
  fun _ hw => ⟨ball_subset_ball h hw.1, Complex.mem_slitPlane_iff.2 (Or.inl hw.2)⟩

/-- two half-disks that meet lie in a disk without a radius -/
lemma halfD_pair (w₀ : ℂ) {r ρ : ℝ} (h : r ≤ ρ) (k l : Fin 4)
    (hne : (halfD w₀ r k ∩ halfD w₀ r l).Nonempty) :
    ∃ u ≠ 0, halfD w₀ r k ⊆ slitD w₀ ρ u ∧ halfD w₀ r l ⊆ slitD w₀ ρ u := by
  obtain ⟨z, ⟨-, hz1⟩, ⟨-, hz2⟩⟩ := hne
  have key : ∀ k l : Fin 4, 0 < ((z - w₀) * dir k).re → 0 < ((z - w₀) * dir l).re →
      dir k + dir l ≠ 0 ∧ ∀ w : ℂ, 0 < (w * dir k).re → w * (dir k + dir l) ∈ Complex.slitPlane :=
          by
    intro k l h1 h2
    refine ⟨fun h3 => ?_, fun w hw => ?_⟩
    · have : ((z - w₀) * dir k).re + ((z - w₀) * dir l).re = 0 := by
        rw [← Complex.add_re, ← mul_add, h3]; simp
      linarith
    · rw [Complex.mem_slitPlane_iff]
      rw [dir_re] at h1 h2 hw
      fin_cases k <;> fin_cases l <;>
        simp [dir, Complex.add_re, Complex.mul_re, Complex.mul_im] at h1 h2 hw ⊢ <;>
        first
        | exact Or.inl (by linarith)
        | (exfalso; linarith)
        | (by_contra hcon; push Not at hcon; obtain ⟨a, b⟩ := hcon; linarith)
  obtain ⟨a1, a2⟩ := key k l hz1 hz2
  obtain ⟨-, a3⟩ := key l k hz2 hz1
  refine ⟨_, a1, fun w hw => ⟨ball_subset_ball h hw.1, a2 _ hw.2⟩, fun w hw =>
    ⟨ball_subset_ball h hw.1, ?_⟩⟩
  rw [add_comm]; exact a3 _ hw.2

lemma exists_halfD {w₀ w : ℂ} {r : ℝ} (hw : w ∈ ball w₀ r) (h : w ≠ w₀) :
    ∃ k, w ∈ halfD w₀ r k := by
  have h0 : w - w₀ ≠ 0 := sub_ne_zero.2 h
  rcases lt_trichotomy (w - w₀).re 0 with h1 | h1 | h1
  · exact ⟨2, hw, by rw [mem_setOf_eq, dir_re]; simpa using h1⟩
  · rcases lt_trichotomy (w - w₀).im 0 with h2 | h2 | h2
    · exact ⟨3, hw, by rw [mem_setOf_eq, dir_re]; simpa using h2⟩
    · exact absurd (Complex.ext h1 h2) h0
    · exact ⟨1, hw, by rw [mem_setOf_eq, dir_re]; simpa using h2⟩
  · exact ⟨0, hw, by rw [mem_setOf_eq, dir_re]; simpa using h1⟩

/-! ### The cover -/

theorem exists_goodCov (hinj : Function.Injective p₀) :
    ∃ (I : Type) (_ : Finite I), Nonempty (GoodCov p₀ I) := by
  classical
  -- disks about the marked points
  obtain ⟨U, hU, hUd⟩ := (finite_range p₀).t2_separation
  let c : Fin m → OpenPartialHomeomorph S₀ ℂ := fun i => chartAt ℂ (p₀ i)
  let w : Fin m → ℂ := fun i => c i (p₀ i)
  have hcs : ∀ i, p₀ i ∈ (c i).source := fun i => mem_chart_source ℂ _
  have hρ : ∀ i, ∃ ρ > 0, closedBall (w i) ρ ⊆ (c i).target ∧
      ∀ z ∈ closedBall (w i) ρ, (c i).symm z ∈ U (p₀ i) := fun i => by
    have h1 : Tendsto (c i).symm (𝓝 (w i)) (𝓝 (p₀ i)) := by
      have := ((c i).continuousAt_symm ((c i).map_source (hcs i))).tendsto
      rwa [(c i).left_inv (hcs i)] at this
    obtain ⟨ρ, h2, h3⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (((c i).open_target.eventually_mem ((c i).map_source (hcs i))).and
        (h1.eventually ((hU (p₀ i)).2.mem_nhds (hU (p₀ i)).1)))
    exact ⟨ρ, h2, fun z hz => (h3 hz).1, fun z hz => (h3 hz).2⟩
  choose ρ hρ0 hρt hρU using hρ
  have hUmark : ∀ i j, p₀ j ∈ U (p₀ i) → j = i := fun i j hj => by
    by_contra hne
    exact (hUd (mem_range_self j) (mem_range_self i) (hinj.ne hne)).le_bot
      ⟨(hU (p₀ j)).1, hj⟩
  have hpun : ∀ i, ∀ z ∈ ball (w i) (ρ i), z ≠ w i → (c i).symm z ∉ range p₀ := by
    rintro i z hz hne ⟨j, hj⟩
    have h1 := hUmark i j (hj ▸ hρU i z (ball_subset_closedBall hz))
    subst h1
    refine hne ?_
    rw [← (c j).right_inv (hρt j (ball_subset_closedBall hz)), ← hj]
  let N : Fin m → Set S₀ := fun i => cd (c i) (ball (w i) (ρ i / 3))
  have hNo : ∀ i, IsOpen (N i) := fun i => cd_open _ isOpen_ball
  have hNp : ∀ i, p₀ i ∈ N i := fun i => ⟨hcs i, mem_ball_self (x :=
      w i) (div_pos (hρ0 i) three_pos)⟩
  let K : Set S₀ := (⋃ i, N i)ᶜ
  have hK : IsCompact K := (isOpen_iUnion hNo).isClosed_compl.isCompact
  have hKp : K ⊆ (range p₀)ᶜ := by
    rintro s hs ⟨i, rfl⟩
    exact hs (mem_iUnion.2 ⟨i, hNp i⟩)
  have hsl : ∀ i u, u ≠ 0 → Par p₀ (cd (c i) (slitD (w i) (ρ i) u)) := fun i u hu =>
    par_slit (c i) hu (ball_subset_closedBall.trans (hρt i)) (hpun i)
  -- regular disks
  have hdisk : ∀ s, s ∉ range p₀ → ∀ O ∈ 𝓝 s, ∃ V : Set ℂ, IsOpen V ∧ Convex ℝ V ∧
      V ⊆ (chartAt ℂ s).target ∧ s ∈ cd (chartAt ℂ s) V ∧ cd (chartAt ℂ s) V ⊆ O ∩ (range p₀)ᶜ := by
    intro s hs O hO
    have hs1 : s ∈ (chartAt ℂ s).source := mem_chart_source ℂ s
    have h1 : Tendsto (chartAt ℂ s).symm (𝓝 (chartAt ℂ s s)) (𝓝 s) := by
      have := ((chartAt ℂ s).continuousAt_symm ((chartAt ℂ s).map_source hs1)).tendsto
      rwa [(chartAt ℂ s).left_inv hs1] at this
    obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1
      (((chartAt ℂ s).open_target.eventually_mem ((chartAt ℂ s).map_source hs1)).and
        (h1.eventually (inter_mem hO ((isOpen_unmarked p₀).mem_nhds hs))))
    refine ⟨ball (chartAt ℂ s s) r, isOpen_ball, convex_ball _ _, fun z hz => (h3 z hz).1,
      ⟨hs1, mem_ball_self (x := chartAt ℂ s s) hr⟩, ?_⟩
    rw [← cd_image _ fun z hz => (h3 z hz).1]
    rintro _ ⟨z, hz, rfl⟩
    exact (h3 z hz).2
  -- the Lebesgue number
  let _ : MetricSpace S₀ :=
    haveI : SecondCountableTopology S₀ := ChartedSpace.secondCountable_of_sigmaCompact ℂ S₀
    TopologicalSpace.metrizableSpaceMetric S₀
  choose! V hVo hVc hVt hVs hVO using fun s (hs : s ∉ range p₀) => hdisk s hs univ univ_mem
  obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric (s := K)
    (c := fun s : K => cd (chartAt ℂ (s : S₀)) (V s)) hK (fun s => cd_open _ (hVo s (hKp s.2)))
    fun s hs => mem_iUnion.2 ⟨⟨s, hs⟩, hVs s (hKp hs)⟩
  -- small sets near the half-disks
  let H : Fin m × Fin 4 → Set S₀ := fun q => cd (c q.1) (halfD (w q.1) (ρ q.1 / 2) q.2)
  have hHsub : ∀ q : Fin m × Fin 4, halfD (w q.1) (ρ q.1 / 2) q.2 ⊆ (c q.1).target := fun q z hz =>
    hρt q.1 (ball_subset_closedBall (ball_subset_ball (half_le_self (hρ0 q.1).le) hz.1))
  have hnear : ∀ s ∈ K, ∀ q : Fin m × Fin 4, ∃ O ∈ 𝓝 s, (O ∩ H q).Nonempty → ∃ D, Par p₀ D ∧
      O ⊆ D ∧ H q ⊆ D := by
    intro s hs q
    let F : Set S₀ := (c q.1).symm '' (closedBall (w q.1) (ρ q.1 / 2) ∩
      {z | 0 ≤ ((z - w q.1) * dir q.2).re})
    have hsubt : closedBall (w q.1) (ρ q.1 / 2) ⊆ (c q.1).target :=
      (closedBall_subset_closedBall (half_le_self (hρ0 q.1).le)).trans (hρt q.1)
    have hF : IsClosed F := (((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (by fun_prop))).image_of_continuousOn
        ((c q.1).continuousOn_symm.mono (inter_subset_left.trans hsubt))).isClosed
    by_cases hsF : s ∈ F
    · obtain ⟨z, ⟨hz, hzr⟩, rfl⟩ := hsF
      have hzt := hsubt hz
      have hzw : z ≠ w q.1 := by
        rintro rfl
        refine hs (mem_iUnion.2 ⟨q.1, ?_⟩)
        rw [show (c q.1).symm (w q.1) = p₀ q.1 from (c q.1).left_inv (hcs q.1)]
        exact hNp q.1
      have hzs : z ∈ slitD (w q.1) (ρ q.1) (dir q.2) := by
        refine ⟨(mem_closedBall.1 hz).trans_lt (half_lt_self (hρ0 q.1)), ?_⟩
        rw [mem_setOf_eq, Complex.mem_slitPlane_iff]
        by_contra hcon
        push Not at hcon
        exact mul_ne_zero (sub_ne_zero.2 hzw) (dir_ne q.2)
          (Complex.ext (le_antisymm hcon.1 hzr) hcon.2)
      refine ⟨cd (c q.1) (slitD (w q.1) (ρ q.1) (dir q.2)),
        (cd_open _ (slitD_open _ _ _)).mem_nhds ⟨(c q.1).map_target hzt, ?_⟩, fun _ =>
          ⟨_, hsl q.1 _ (dir_ne q.2), subset_rfl, fun t ht => ⟨ht.1,
            halfD_sub _ (half_le_self (hρ0 q.1).le) q.2 ht.2⟩⟩⟩
      rw [mem_preimage, (c q.1).right_inv hzt]; exact hzs
    · refine ⟨Fᶜ, hF.isOpen_compl.mem_nhds hsF, fun ⟨t, ht, htH⟩ => absurd ?_ ht⟩
      have h5 : 0 < ((c q.1 t - w q.1) * dir q.2).re := htH.2.2
      exact ⟨c q.1 t, ⟨ball_subset_closedBall htH.2.1, h5.le⟩, (c q.1).left_inv htH.1⟩
  choose! O hO hOH using hnear
  choose! V' hV'o hV'c hV't hV's hV'O using fun s (hs : s ∈ K) => hdisk s (hKp hs)
    (ball s (δ / 4) ∩ ⋂ q, O s q)
    (inter_mem (ball_mem_nhds _ (by positivity)) (iInter_mem.2 fun q => hO s hs q))
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun s => cd (chartAt ℂ s) (V' s))
    fun s hs => (cd_open _ (hV'o s hs)).mem_nhds (hV's s hs)
  refine ⟨t ⊕ (Fin m × Fin 4), inferInstance, ⟨{
    W := Sum.elim (fun s => cd (chartAt ℂ (s : S₀)) (V' s)) H
    x := Sum.elim (fun s => s) fun q =>
      (c q.1).symm (w q.1 + ((ρ q.1 / 4 : ℝ) : ℂ) * (starRingEnd ℂ) (dir q.2))
    open_ := ?_
    conn := ?_
    mem := ?_
    sub := ?_
    cover := ?_
    par := ?_ }⟩⟩
  · rintro (s | q)
    · exact cd_open _ (hV'o s (htK s s.2))
    · exact cd_open _ (halfD_open _ _ _)
  · rintro (s | q)
    · exact cd_conn _ (hV't s (htK s s.2)) (hV'c s (htK s s.2))
    · exact cd_conn _ (hHsub q) (halfD_convex _ _ _)
  · rintro (s | q)
    · exact hV's s (htK s s.2)
    · change _ ∈ cd _ _
      rw [← cd_image _ (hHsub q)]
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩
      · have h1 : ‖(starRingEnd ℂ) (dir q.2)‖ = 1 := by
          rw [Complex.norm_conj]; rcases q with ⟨i, k⟩; fin_cases k <;> simp [dir]
        have := hρ0 q.1
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, h1, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        linarith
      · have h1 : (starRingEnd ℂ) (dir q.2) * dir q.2 = 1 := by
          rcases q with ⟨i, k⟩; fin_cases k <;> simp [dir]
        have := hρ0 q.1
        rw [mem_setOf_eq, add_sub_cancel_left, mul_assoc, h1, mul_one, Complex.ofReal_re]
        positivity
  · rintro (s | q)
    · exact fun u hu => (hV'O s (htK s s.2) hu).2
    · intro u hu
      have hu : u ∈ cd (c q.1) _ := hu
      rw [← cd_image _ (hHsub q)] at hu
      obtain ⟨z, hz, rfl⟩ := hu
      refine hpun q.1 z (ball_subset_ball (half_le_self (hρ0 q.1).le) hz.1) ?_
      rintro rfl
      have := hz.2
      simp at this
  · intro s hs
    by_cases hsK : s ∈ K
    · obtain ⟨u, hu, hsu⟩ := mem_iUnion₂.1 (ht hsK)
      exact ⟨Sum.inl ⟨u, hu⟩, hsu⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 hsK)
      have hne : c i s ≠ w i := fun h => hs ⟨i, ((c i).injOn hi.1 (hcs i) h).symm⟩
      obtain ⟨k, hk⟩ := exists_halfD (r := ρ i / 2)
        (ball_subset_ball (show ρ i / 3 ≤ ρ i / 2 by have := hρ0 i; linarith) hi.2) hne
      exact ⟨Sum.inr (i, k), hi.1, hk⟩
  · have hmix : ∀ (s : t) q, (cd (chartAt ℂ (s : S₀)) (V' s) ∩ H q).Nonempty →
        ∃ D, Par p₀ D ∧ cd (chartAt ℂ (s : S₀)) (V' s) ⊆ D ∧ H q ⊆ D := fun s q ⟨u, hu1, hu2⟩ => by
      have h1 : cd (chartAt ℂ (s : S₀)) (V' s) ⊆ O s q := fun u hu =>
        mem_iInter.1 (hV'O s (htK s s.2) hu).1.2 q
      obtain ⟨D, a, b, d⟩ := hOH s (htK s s.2) q ⟨u, h1 hu1, hu2⟩
      exact ⟨D, a, h1.trans b, d⟩
    rintro (s | q) (s' | q') hne
    · obtain ⟨u, hu1, hu2⟩ := hne
      obtain ⟨k, hk⟩ := hLeb s (htK s s.2)
      have b1 := (hV'O s (htK s s.2) hu1).1.1
      have b2 := (hV'O s' (htK s' s'.2) hu2).1.1
      have hkp : (k : S₀) ∉ range p₀ := hKp k.2
      refine ⟨_, par_disk (chartAt ℂ (k : S₀)) (hVo k hkp) (hVc k hkp) (hVt k hkp) ?_,
        fun y hy => hk ?_, fun y hy => hk ?_⟩
      · intro z hz
        have : (chartAt ℂ (k : S₀)).symm z ∈ cd (chartAt ℂ (k : S₀)) (V k) := by
          rw [← cd_image _ (hVt k hkp)]; exact ⟨z, hz, rfl⟩
        exact (hVO k hkp this).2
      · have := (hV'O s (htK s s.2) hy).1.1
        rw [mem_ball] at this ⊢
        linarith
      · have b3 := (hV'O s' (htK s' s'.2) hy).1.1
        rw [mem_ball] at b1 b2 b3 ⊢
        have e1 := dist_triangle y (s' : S₀) s
        have e2 := dist_triangle_left (s' : S₀) s u
        linarith
    · exact hmix s q' hne
    · obtain ⟨D, a, b, d⟩ := hmix s' q (by rwa [inter_comm] at hne)
      exact ⟨D, a, d, b⟩
    · obtain ⟨u, hu1, hu2⟩ := hne
      have hu1 : u ∈ H q := hu1
      have hu2 : u ∈ H q' := hu2
      have hin : ∀ q : Fin m × Fin 4, ∀ u ∈ H q, u ∈ U (p₀ q.1) := fun q u hu => by
        have := hρU q.1 (c q.1 u) (ball_subset_closedBall
          (ball_subset_ball (half_le_self (hρ0 q.1).le) hu.2.1))
        rwa [(c q.1).left_inv hu.1] at this
      obtain ⟨i, k⟩ := q
      obtain ⟨j, l⟩ := q'
      have hij : i = j := by
        by_contra hne
        exact (hUd (mem_range_self i) (mem_range_self j) (hinj.ne hne)).le_bot
          ⟨hin _ u hu1, hin _ u hu2⟩
      subst hij
      obtain ⟨v, hv, a1, a2⟩ := halfD_pair (w i) (half_le_self (hρ0 i).le) k l
        ⟨c i u, hu1.2, hu2.2⟩
      exact ⟨_, hsl i v hv, fun y hy => ⟨hy.1, a1 hy.2⟩, fun y hy => ⟨hy.1, a2 hy.2⟩⟩

end Good

section Setting

variable {g m : ℕ} {κ : Fin m → ℕ}
  {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {X' : Type} [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X']
  [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X']
  [ChartedSpace (PeriodSpace (abelianPeriodDim (upGenus g m) m)) X']
  [MulAction SL(2, ℝ) X'] [MulAction {r : ℝ // 0 < r} X'] {A' : X' → ℝ}
  [hS' : IsAbelianStratum (upGenus g m) (upOrder κ) A']
  {𝔐 : SurfaceModel g κ A} {𝔐' : SurfaceModel (upGenus g m) (upOrder κ) A'}

/-- **"A marked surface has only finitely many such covers"** (tex 5190–5192) -/
theorem finite_covers (y : X) : {z : X' | CovX 𝔐 𝔐' z y}.Finite := by
  classical
  obtain ⟨I, hI, ⟨𝒲⟩⟩ := exists_goodCov 𝔐.spec.1
  choose! π τ hc using fun z (hz : CovX 𝔐 𝔐' z y) => hz
  choose! d hd using fun z (hz : CovX 𝔐 𝔐' z y) => 𝒲.exists_data (hc z hz)
  have : Finite (I → I → ZMod 3) := inferInstance
  refine Set.Finite.of_finite_fibers d (Set.toFinite _) fun e _ => ?_
  rcases (({z : X' | CovX 𝔐 𝔐' z y} ∩ d ⁻¹' {e})).eq_empty_or_nonempty with h0 | ⟨z₀, hz₀, hd₀⟩
  · rw [h0]; exact finite_empty
  · refine (𝔐'.spec.2.1 (𝔐'.α z₀)).subset fun z hz => ?_
    refine 𝒲.equiv (hc z hz.1) (hc z₀ hz₀) (hd z hz.1) ?_
    rw [show d z = d z₀ from (show d z = e from hz.2).trans (show d z₀ = e from hd₀).symm]
    exact hd z₀ hz₀

end Setting

end Sec13
end RationalBilliards
