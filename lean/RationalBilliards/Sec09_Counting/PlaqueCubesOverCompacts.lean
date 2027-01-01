/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.HitUniformity

/-!
# The part of a plaque cube that stays over a compact set

"Its normalizing volume lies between two positive patch constants" (tex 2891–2892); "The entire
closed cube has a fixed margin inside the chart" (tex 2943–2944).  Here the patch constants are
proved from period coordinates, for cubes of any side and planes of any kind:

* `exists_margin`: over a compact set `K` of the marked cover there are a set `G` whose counting
  lift has mass at most `N` for every probability measure, and `δ > 0`, such that every
  displacement of the first row of developed size at most `δ` from a complete point of `K` stays in
  `G` (continuation along a segment: lifts of paths through the local homeomorphism `dev` are
  unique);
* `SecIotaBdd`: the linear coordinates of `y^⊥` are bounded over compact sets (for the paper's
  choice, isometric coordinates, tex 2207–2215, 2964, the constant is absolute);
* `volume_cube_near`: the points of `[0,1)^p` at sup distance at most `r ≤ 1` from a point of it
  have volume at least `(r/2)^p`;
* `exists_portion`: hence at least a fixed portion `c > 0` of the cube through any complete point of
  `K` lies in `G`, whatever the orthonormal frame.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat10Inc

open GeomCharts GeomAtlas Dynamics Moduli Thm18 StratumCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)}

/-- one point: small displacements from nearby points stay in an injective patch, inside any given
neighbourhood `V'` of the point -/
theorem exists_margin_at_sub (G : Cover (g := g) (κ := κ) μ)
    (hΦ : ∀ b ∈ G.completeC, Continuous (G.Φ b)) (q₀ : G.Mt) {V' : Set G.Mt} (hV' : IsOpen V')
    (hq' : q₀ ∈ V') :
    ∃ (U V : Set G.Mt) (δ : ℝ), IsOpen U ∧ q₀ ∈ U ∧ IsOpen V ∧ V ⊆ V' ∧ InjOn G.pr V ∧ 0 < δ ∧
      ∀ b ∈ G.completeC, ∀ w, G.Φ b w ∈ U → ∀ v, ‖G.secι b v‖ ≤ δ → G.Φ b (w + v) ∈ V := by
  classical
  obtain ⟨V₁, hV₁, hq₁, hinj₁⟩ := G.pr_injPatch q₀
  set V₀ := V₁ ∩ V' with hV₀d
  have hV₀ : IsOpen V₀ := hV₁.inter hV'
  have hq₀ : q₀ ∈ V₀ := ⟨hq₁, hq'⟩
  have hinj : InjOn G.pr V₀ := hinj₁.mono inter_subset_left
  obtain ⟨e, he, hfe⟩ := G.dev_local q₀
  set f : G.Mt → {q : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) // G.V.Ωf q.1 q.2 = 1} :=
    fun p => ⟨G.dev p, G.dev_area p⟩ with hf
  have hef : ∀ q, e q = f q := fun q => (congrFun hfe q).symm
  -- the sheet `V = e.source ∩ V₀`
  set V : Set G.Mt := e.source ∩ V₀ with hV
  have hVo : IsOpen V := e.open_source.inter hV₀
  have hfO : IsOpen (e.target ∩ e.symm ⁻¹' V₀) := e.isOpen_inter_preimage_symm hV₀
  have hf0 : f q₀ ∈ e.target ∩ e.symm ⁻¹' V₀ := by
    rw [← hef]
    exact ⟨e.map_source he, by rw [mem_preimage, e.left_inv he]; exact hq₀⟩
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, Metric.ball (f q₀) r ⊆ e.target ∩ e.symm ⁻¹' V₀ :=
    Metric.isOpen_iff.1 hfO _ hf0
  refine ⟨V ∩ f ⁻¹' Metric.ball (f q₀) (r / 2), V, r / 4,
    hVo.inter (Metric.isOpen_ball.preimage G.dev_local.continuous), ⟨⟨he, hq₀⟩, ?_⟩, hVo,
    fun q hq => hq.2.2, hinj.mono inter_subset_right, by positivity, fun b hb w hw v hv => ?_⟩
  · show f q₀ ∈ Metric.ball (f q₀) (r / 2)
    exact Metric.mem_ball_self (by positivity)
  obtain ⟨-, hs1, hs2, hdev⟩ := G.sec_spec hb
  -- the path and its lift through the sheet
  set γ : ℝ → G.Mt := fun t => G.Φ b (w + t • v) with hγ
  have hγc : Continuous γ := (hΦ b hb).comp (by fun_prop)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, f (γ t) ∈ Metric.ball (f q₀) r := by
    intro t ht
    have h1 : dist (f (γ t)) (f (γ 0)) ≤ r / 4 := by
      rw [Subtype.dist_eq]
      show dist (G.dev (γ t)) (G.dev (γ 0)) ≤ r / 4
      simp only [hγ, hdev, Prod.dist_eq, dist_self, zero_smul, add_zero, map_add, map_smul]
      rw [max_eq_left dist_nonneg, dist_eq_norm]
      have e1 : G.secX b + (G.secι b w + t • G.secι b v) - (G.secX b + G.secι b w) =
          t • G.secι b v := by abel
      rw [e1, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv
    have h2 : dist (f (γ 0)) (f q₀) < r / 2 := by
      have := hw.2
      simpa [hγ] using this
    rw [Metric.mem_ball]
    calc dist (f (γ t)) (f q₀) ≤ dist (f (γ t)) (f (γ 0)) + dist (f (γ 0)) (f q₀) :=
          dist_triangle _ _ _
      _ < r := by linarith
  have h01 : EqOn γ (fun t => e.symm (f (γ t))) (Icc (0 : ℝ) 1) := by
    have hsep : IsSeparatedMap f := T2Space.isSeparatedMap f
    have hli : IsLocallyInjective f := fun q => by
      obtain ⟨e', he', hfe'⟩ := G.dev_local q
      exact ⟨e'.source, e'.open_source, he', by
        have := e'.injOn
        rw [← hfe'] at this
        exact this⟩
    refine hsep.eqOn_of_comp_eqOn hli isPreconnected_Icc hγc.continuousOn ?_ ?_
      (left_mem_Icc.2 zero_le_one) ?_
    · refine e.continuousOn_symm.comp (G.dev_local.continuous.comp hγc).continuousOn fun t ht => ?_
      exact (hball (hmem t ht)).1
    · intro t ht
      show f (γ t) = f (e.symm (f (γ t)))
      rw [← hef (e.symm _), e.right_inv (hball (hmem t ht)).1]
    · have h3 : γ 0 ∈ e.source := by
        have := hw.1.1
        simpa [hγ] using this
      show γ 0 = e.symm (f (γ 0))
      rw [← hef, e.left_inv h3]
  have h1 : γ 1 = e.symm (f (γ 1)) := h01 (right_mem_Icc.2 zero_le_one)
  have h2 := hball (hmem 1 (right_mem_Icc.2 zero_le_one))
  have h3 : G.Φ b (w + v) = e.symm (f (γ 1)) := by
    rw [← h1]; simp [hγ]
  rw [h3]
  exact ⟨e.map_target h2.1, h2.2⟩

/-- one point: small displacements from nearby points stay in an injective patch -/
theorem exists_margin_at (G : Cover (g := g) (κ := κ) μ)
    (hΦ : ∀ b ∈ G.completeC, Continuous (G.Φ b)) (q₀ : G.Mt) :
    ∃ (U V : Set G.Mt) (δ : ℝ), IsOpen U ∧ q₀ ∈ U ∧ IsOpen V ∧ InjOn G.pr V ∧ 0 < δ ∧
      ∀ b ∈ G.completeC, ∀ w, G.Φ b w ∈ U → ∀ v, ‖G.secι b v‖ ≤ δ → G.Φ b (w + v) ∈ V := by
  obtain ⟨U, V, δ, h1, h2, h3, -, h4⟩ := exists_margin_at_sub G hΦ q₀ isOpen_univ (mem_univ _)
  exact ⟨U, V, δ, h1, h2, h3, h4⟩

/-- **the margin inside an open set over a compact subset of it** (tex 2943–2944 "The entire closed
cube has a fixed margin inside the chart") -/
theorem exists_margin_sub (G : Cover (g := g) (κ := κ) μ)
    (hΦ : ∀ b ∈ G.completeC, Continuous (G.Φ b)) {K V' : Set G.Mt} (hK : IsCompact K)
    (hV' : IsOpen V') (hKV : K ⊆ V') :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ G.completeC, ∀ w, G.Φ b w ∈ K → ∀ v, ‖G.secι b v‖ ≤ δ →
      G.Φ b (w + v) ∈ V' := by
  classical
  have h : ∀ q : G.Mt, ∃ (U : Set G.Mt) (δ : ℝ), IsOpen U ∧ q ∈ U ∧ 0 < δ ∧ (q ∈ V' →
      ∀ b ∈ G.completeC, ∀ w, G.Φ b w ∈ U → ∀ v, ‖G.secι b v‖ ≤ δ → G.Φ b (w + v) ∈ V') := by
    intro q
    by_cases hq : q ∈ V'
    · obtain ⟨U, V, δ, h1, h2, -, h3, -, h4, h5⟩ := exists_margin_at_sub G hΦ q hV' hq
      exact ⟨U, δ, h1, h2, h4, fun _ b hb w hw v hv => h3 (h5 b hb w hw v hv)⟩
    · exact ⟨univ, 1, isOpen_univ, mem_univ _, one_pos, fun h => absurd h hq⟩
  choose U δ hU hqU hδ hmar using h
  obtain ⟨T, hTK, hT⟩ := hK.elim_nhds_subcover U fun q _ => (hU q).mem_nhds (hqU q)
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · subst hTe
    refine ⟨1, one_pos, fun b _ w hw => ?_⟩
    have := hT hw
    simp at this
  · refine ⟨T.inf' hTne δ, (Finset.lt_inf'_iff _).2 fun q _ => hδ q, fun b hb w hw v hv => ?_⟩
    obtain ⟨q, hq, hwq⟩ := mem_iUnion₂.1 (hT hw)
    exact hmar q (hKV (hTK q hq)) b hb w hwq v (hv.trans (Finset.inf'_le _ hq))

/-- **The margin over a compact set of the marked cover** (tex 2373–2374: "the counting lift is
finite on compact sets by finite covering with injective patches"; tex 2943–2950) -/
theorem exists_margin (G : Cover (g := g) (κ := κ) μ)
    (hΦ : ∀ b ∈ G.completeC, Continuous (G.Φ b)) {K : Set G.Mt} (hK : IsCompact K) :
    ∃ (B : Set G.Mt) (N : ℕ) (δ : ℝ), MeasurableSet B ∧ 0 < δ ∧
      (∀ η : Measure (unitAreaLocus A), G.lift η B ≤ N * η univ) ∧
      ∀ b ∈ G.completeC, ∀ w, G.Φ b w ∈ K → ∀ v, ‖G.secι b v‖ ≤ δ → G.Φ b (w + v) ∈ B := by
  classical
  choose U V δ hU hqU hV hinj hδ hmar using exists_margin_at G hΦ
  obtain ⟨T, hT⟩ := hK.elim_nhds_subcover U fun q _ => (hU q).mem_nhds (hqU q)
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · subst hTe
    refine ⟨∅, 0, 1, MeasurableSet.empty, one_pos, fun η => by simp, fun b _ w hw => ?_⟩
    have := hT.2 hw
    simp at this
  · refine ⟨⋃ q ∈ T, V q, T.card, T.inf' hTne δ,
      Finset.measurableSet_biUnion T fun q _ => (hV q).measurableSet, ?_, fun η => ?_,
      fun b hb w hw v hv => ?_⟩
    · rw [Finset.lt_inf'_iff]; exact fun q _ => hδ q
    · refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum fun q _ => G.lift_le_of_injOn η (hV q).measurableSet (hinj q)).trans
        ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    · obtain ⟨q, hq, hwq⟩ := mem_iUnion₂.1 (hT.2 hw)
      exact mem_iUnion₂.2 ⟨q, hq, hmar q b hb w hwq v (hv.trans (Finset.inf'_le _ hq))⟩

/-- (G) **the linear coordinates `ι_b` of `y^⊥` are bounded over compact sets** (tex 2207–2215: the
developed rows of `Φ(w)` are `(x + w, y)`; tex 2964: `𝖴(a)` is an isometric frame of `D ∩ y^⊥`):
for isometric coordinates the constant is absolute.  A property of the evaluation map `Φ`, which
determines `ι_b`, like `GeomAtlas.PhiLocBdd`. -/
def SecIotaBdd (G : Cover (g := g) (κ := κ) μ) : Prop :=
  ∀ K : Set G.Mt, IsCompact K → ∃ C : ℝ, ∀ q ∈ K, G.comp q ∈ G.completeC →
    ∀ v, ‖G.secι (G.comp q) v‖ ≤ C * ‖v‖

/-- the part of the unit cube near one of its points -/
theorem volume_cube_near {p : ℕ} {z₀ : Fin p → ℝ} (hz : z₀ ∈ Ib p) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) :
    ENNReal.ofReal (r / 2) ^ p ≤ volume (Ib p ∩ {z | ∀ k, |z k - z₀ k| ≤ r}) := by
  have hsub : Set.pi univ (fun k => Ico (max 0 (z₀ k - r / 2)) (max 0 (z₀ k - r / 2) + r / 2)) ⊆
      Ib p ∩ {z | ∀ k, |z k - z₀ k| ≤ r} := by
    intro z hzm
    have h : ∀ k, (0 ≤ z k ∧ z k < 1) ∧ |z k - z₀ k| ≤ r := by
      intro k
      have h1 : z k ∈ Ico (max 0 (z₀ k - r / 2)) (max 0 (z₀ k - r / 2) + r / 2) :=
        hzm k (mem_univ _)
      have h2 : z₀ k ∈ Ico (0 : ℝ) 1 := hz k (mem_univ _)
      have h3 := le_max_left 0 (z₀ k - r / 2)
      have h4 := le_max_right 0 (z₀ k - r / 2)
      rcases max_cases 0 (z₀ k - r / 2) with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · rw [h5] at h1
        have := h1.1; have := h1.2; have := h2.1; have := h2.2
        refine ⟨⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
      · rw [h5] at h1
        have := h1.1; have := h1.2; have := h2.1; have := h2.2
        refine ⟨⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    exact ⟨fun k _ => (h k).1, fun k => (h k).2⟩
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  rw [Real.volume_pi_Ico]
  simp

/-- **A fixed portion of the cube through a point of `K` lies in `B`**, for every orthonormal frame
of any dimension `p` in the section coordinates.  `z₀` is the cube coordinate of the point, `w₀`
the base point of the cube, `L` the side. -/
theorem exists_portion (G : Cover (g := g) (κ := κ) μ)
    (hΦ : ∀ b ∈ G.completeC, Continuous (G.Φ b)) (hι : SecIotaBdd G) {K : Set G.Mt}
    (hK : IsCompact K) (p : ℕ) {L : ℝ} (hL : 0 < L) :
    ∃ (B : Set G.Mt) (N : ℕ) (c : ℝ≥0∞), MeasurableSet B ∧ c ≠ 0 ∧ c ≠ ∞ ∧
      (∀ η : Measure (unitAreaLocus A), G.lift η B ≤ N * η univ) ∧
      ∀ b ∈ G.completeC, ∀ (F : Fin p → Fin (G.V.dV - 1) → ℝ),
        (∀ k l, F k ⬝ᵥ F l = if k = l then 1 else 0) → ∀ (w₀ : Fin (G.V.dV - 1) → ℝ),
        ∀ z₀ ∈ Ib p, G.Φ b (w₀ + sh F L z₀) ∈ K →
          c ≤ volume (Ib p ∩ {z | G.Φ b (w₀ + sh F L z) ∈ B}) := by
  obtain ⟨B, N, δ, hB, hδ, hN, hmar⟩ := exists_margin G hΦ hK
  obtain ⟨C, hC⟩ := hι K hK
  set M : ℝ := (|C| + 1) * (L * (p + 1)) with hM
  have hM0 : 0 < M := by positivity
  set r : ℝ := min 1 (δ / M) with hr
  have hr0 : 0 < r := lt_min one_pos (div_pos hδ hM0)
  refine ⟨B, N, ENNReal.ofReal (r / 2) ^ p, hB, ?_, by simp, hN, fun b hb F horth w₀ z₀ hz₀ hq =>
    ?_⟩
  · exact pow_ne_zero _ (by simpa using hr0)
  refine (volume_cube_near hz₀ hr0 (min_le_left _ _)).trans (measure_mono fun z hz => ?_)
  refine ⟨hz.1, ?_⟩
  have e1 : w₀ + sh F L z = w₀ + sh F L z₀ + sh F L (z - z₀) := by
    simp only [sh, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, smul_sub]; abel
  show G.Φ b (w₀ + sh F L z) ∈ B
  rw [e1]
  refine hmar b hb _ hq _ ?_
  have hcb : G.comp (G.Φ b (w₀ + sh F L z₀)) = b := G.comp_Φ b hb _
  have h1 := hC _ hq (by rw [hcb]; exact hb) (sh F L (z - z₀))
  rw [hcb] at h1
  have hF1 : ∀ k, ‖F k‖ ≤ 1 := by
    intro k
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have h2 := horth k k
    rw [ite_eq_left rfl] at h2
    have h3 : F k i * F k i ≤ F k ⬝ᵥ F k :=
      Finset.single_le_sum (f := fun j => F k j * F k j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    exact abs_le_one_iff_mul_self_le_one.2 (h3.trans h2.le)
  have h2 : ‖sh F L (z - z₀)‖ ≤ L * (p * r) := by
    unfold sh
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hL.le
    calc ∑ k, ‖(z - z₀) k • F k‖ ≤ ∑ _k : Fin p, r := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hF1 k)).trans (hz.2 k)
      _ = p * r := by simp
  calc _ ≤ C * ‖sh F L (z - z₀)‖ := h1
    _ ≤ (|C| + 1) * (L * ((p + 1) * r)) := by
        have h4 : C ≤ |C| + 1 := (le_abs_self C).trans (by linarith)
        have h5 : L * (p * r) ≤ L * ((p + 1) * r) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hr0.le) hL.le
        exact mul_le_mul h4 (h2.trans h5) (norm_nonneg _) (by positivity)
    _ = M * r := by rw [hM]; ring
    _ ≤ M * (δ / M) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM0.le
    _ = δ := mul_div_cancel₀ _ hM0.ne'

end Sat10Inc
end RationalBilliards
