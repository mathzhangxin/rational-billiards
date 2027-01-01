/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.DepthOnPatch
import RationalBilliards.Sec08_Matching.QuotientLateVisits

/-!
# The terminal norm of the depth and the smallness conditions

The terminal norm of tex 1946–1957 on `F/G` can be chosen from the flags alone (`exists_termNorm`),
and the smallness conditions of the depth comparison can be met (`hsm_ok`, tex 3152–3211).
-/

open MeasureTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology
namespace RationalBilliards
namespace Sat16Com

open Sat14Disc Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 StageCodingV3
  StageTestsV4 StratumDisc2 Sat8Depth FlatGr Cor59Alg Thm18.Cover Thm18.Cover.FlatBundle
open Sat10Inc GeomAtlas MixedCase Sat13Disc Sat11Com Sat9Box Sat11Depth

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

section Alg
variable {n r : ℕ}

/-- distance of `v` to `range V + ℝ y`, all read through `C`, along a dense sequence -/
@[irreducible] noncomputable def dd (C : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (v y : Fin n → ℝ) : ℝ :=
  ⨅ k : ℕ, eucl (C *ᵥ (v - (V *ᵥ (TopologicalSpace.denseSeq ((Fin r → ℝ) × ℝ) k).1 +
    (TopologicalSpace.denseSeq ((Fin r → ℝ) × ℝ) k).2 • y)))

lemma dd_def (C : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (v y : Fin n → ℝ) : dd C V v y = ⨅ k : ℕ, eucl (C *ᵥ (v - (V *ᵥ (TopologicalSpace.denseSeq
      ((Fin r → ℝ) × ℝ) k).1 + (TopologicalSpace.denseSeq ((Fin r → ℝ) × ℝ) k).2 • y))) := by
  rw [dd]

lemma dd_bdd (C : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (v y : Fin n → ℝ) :
    BddBelow (range fun k : ℕ => eucl (C *ᵥ (v - (V *ᵥ (TopologicalSpace.denseSeq
      ((Fin r → ℝ) × ℝ) k).1 + (TopologicalSpace.denseSeq ((Fin r → ℝ) × ℝ) k).2 • y)))) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact eucl_nonneg _⟩

lemma dd_le (C : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (v y : Fin n → ℝ)
    (c : Fin r → ℝ) (t : ℝ) : dd C V v y ≤ eucl (C *ᵥ (v - (V *ᵥ c + t • y))) := by
  have hc : IsClosed {q : (Fin r → ℝ) × ℝ | dd C V v y ≤
      eucl (C *ᵥ (v - (V *ᵥ q.1 + q.2 • y)))} := by
    refine isClosed_le continuous_const (continuous_eucl.comp ?_)
    exact continuous_const.matrix_mulVec (continuous_const.sub
      ((continuous_const.matrix_mulVec continuous_fst).add (continuous_snd.smul continuous_const)))
  exact (TopologicalSpace.denseRange_denseSeq ((Fin r → ℝ) × ℝ)).induction_on
    (p := fun q : (Fin r → ℝ) × ℝ => dd C V v y ≤ eucl (C *ᵥ (v - (V *ᵥ q.1 + q.2 • y)))) (c, t) hc
    fun k => (dd_def C V v y).trans_le (ciInf_le (dd_bdd C V v y) k)

lemma le_dd (C : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (v y : Fin n → ℝ) {a : ℝ}
    (h : ∀ (c : Fin r → ℝ) (t : ℝ), a ≤ eucl (C *ᵥ (v - (V *ᵥ c + t • y)))) : a ≤ dd C V v y := by
  rw [dd_def]; exact le_ciInf fun _ => h _ _

/-- `dd` is the distance of tex 1948 -/
lemma dd_eq (C : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (v y : Fin n → ℝ)
    {U : Submodule ℝ (Fin n → ℝ)} (hU : ∀ u, u ∈ U ↔ ∃ c, V *ᵥ c = u) :
    dd C V v y = infDist (WithLp.toLp 2 (C *ᵥ v) : EN n)
      (((SE U).map (TE C : EN n →ₗ[ℝ] EN n) ⊔ LE (C *ᵥ y) : Submodule ℝ (EN n)) : Set (EN n)) := by
  have key : ∀ (u : Fin n → ℝ) (t : ℝ), eucl (C *ᵥ (v - (u + t • y))) =
      dist (WithLp.toLp 2 (C *ᵥ v) : EN n)
        (TE C (WithLp.toLp 2 u) + t • (WithLp.toLp 2 (C *ᵥ y) : EN n)) := fun u t => by
    rw [dist_eq_norm, eucl_eq_norm, TE_toLp, mulVec_sub, mulVec_add, mulVec_smul]
    rfl
  refine le_antisymm ?_ ?_
  · refine (le_infDist ⟨0, Submodule.zero_mem _⟩).2 ?_
    intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hs
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := ha
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
    obtain ⟨c, rfl⟩ := (hU u).1 hu
    exact (dd_le C V v y c t).trans_eq (key _ t)
  · refine le_dd C V v y fun c t => ?_
    rw [key]
    refine infDist_le_dist_of_mem (Submodule.add_mem_sup ?_ ?_)
    · exact ⟨_, ⟨V *ᵥ c, (hU _).2 ⟨c, rfl⟩, rfl⟩, rfl⟩
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

lemma measurable_dd {Ω : Type*} [MeasurableSpace Ω] {C : Ω → Matrix (Fin n) (Fin n) ℝ}
    {V : Ω → Matrix (Fin n) (Fin r) ℝ} {v y : Ω → Fin n → ℝ} (hC : Measurable C)
    (hV : Measurable V) (hv : Measurable v) (hy : Measurable y) :
    Measurable fun ω => dd (C ω) (V ω) (v ω) (y ω) := by
  simp only [dd_def]
  refine Measurable.iInf fun k => measurable_eucl' ?_
  refine StratumInputs.CoordData.measurable_mulVec_gen hC (hv.sub
    ((StratumInputs.CoordData.measurable_mulVec_gen hV measurable_const).add
      (hy.const_smul (TopologicalSpace.denseSeq ((Fin r → ℝ) × ℝ) k).2)))
end Alg

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}

set_option maxHeartbeats 1600000 in
/-- **the terminal norm of tex 1946-1957 can be named before the flag data** -/
theorem exists_termNorm (GD : GeomData I) (hm : ∀ k hk, Measurable (Fl k hk))
    (hπ : ∀ k hk ω, piB FI k (Fl k hk ω).1 = ω) {r : ℕ} (hr : r + 1 ≤ I.G.V.N - 2)
    {Ct : Set (unitAreaLocus A)} (hCt : IsCompact Ct)
    {Ch : unitAreaLocus A → Matrix (Fin I.G.V.N) (Fin I.G.V.N) ℝ} (hCm : Measurable Ch) {Cc : ℝ≥0}
    (hCh : ∀ ω ∈ Ct, ω ∈ I.G.good → ∀ u : Fin I.G.V.N → ℝ,
      eucl (Ch ω *ᵥ u) ≤ Cc * eucl u ∧ eucl u ≤ Cc * eucl (Ch ω *ᵥ u)) :
    ∃ tF, TermNorm I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) tF ∧
      ∀ {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}
        {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
        (T : FlagLabelIn I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) P Kr),
        ∀ ω ∈ T.H 0, ω ∈ Ct → Real.exp (tF ω) = infDist (WithLp.toLp 2 (Ch ω *ᵥ
          flatRep I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) 0 ω) : EN I.G.V.N)
          (((SE (T.Gp (PlaqueAtlasT.earlyPt P 0 ω).1)).map
            (TE (Ch ω) : EN I.G.V.N →ₗ[ℝ] EN I.G.V.N) ⊔
              LE (Ch ω *ᵥ I.G.V.absP (rows I.G 0 ω).2) : Submodule ℝ (EN I.G.V.N)) :
                Set (EN I.G.V.N)) := by
  classical
  obtain ⟨L, hL, hLs⟩ := GD.sec_bdd Ct hCt
  obtain ⟨C, hC, hq⟩ := Sat10Mix.exists_quad_bounds_of hL (fun q => I.G.hodgeG q) I.G.hodgeG_cont
    fun q v hv => by
      rw [← Sat10Mix.hL_quad]
      refine RelFlat.dot_self_pos fun h0 => hv ?_
      have h1 := congrArg ((I.G.hL q)⁻¹ *ᵥ ·) h0
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (I.G.isUnit_hL q)] using h1
  obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn
    (f := fun q => max (eucl (I.G.V.J.transpose *ᵥ I.G.V.absP (I.G.dev q).1))
      (eucl (I.G.V.absP (I.G.dev q).2)))
    (Continuous.continuousOn (((continuous_eucl.comp ((continuous_const.matrix_mulVec
      ((LinearMap.continuous_of_finiteDimensional I.G.V.absP).comp
        (continuous_fst.comp I.G.dev_cont)))))).max
      (continuous_eucl.comp ((LinearMap.continuous_of_finiteDimensional I.G.V.absP).comp
        (continuous_snd.comp I.G.dev_cont)))))
  set B' := max B 1 with hB'
  have hB1 : 1 ≤ B' := le_max_right _ _
  have hC0 : 0 < C := by linarith
  set z : unitAreaLocus A → unitAreaLocus A := fun ω => SL2.aSL (-((0 : ℕ) : ℝ)) • ω with hz
  have hzm : Measurable z := (continuous_const_smul _).measurable
  set V : unitAreaLocus A → Matrix (Fin I.G.V.N) (Fin r) ℝ := fun ω =>
    I.G.bframe (I.G.sec (z ω)) * I.canonFrames FI Fl r (z ω) with hV
  have hVm : Measurable V := measurable_matrix_mul (I.G.bframe_meas.comp (I.G.sec_meas.comp hzm))
    ((measurable_canonFrames I FI Fl hm r).comp hzm)
  set v0 := flatRep I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) 0 with hv0
  have hv0m : Measurable v0 := FlagLabelIn.measurable_flatRep (hm _ _) (hm _ _) 0
  set y : unitAreaLocus A → Fin I.G.V.N → ℝ := fun ω => I.G.V.absP (rows I.G 0 ω).2 with hy
  have hym : Measurable y := (LinearMap.continuous_of_finiteDimensional I.G.V.absP).measurable.comp
    (measurable_snd.comp (I.G.dev_cont.measurable.comp (I.G.sec_meas.comp hzm)))
  set D : unitAreaLocus A → ℝ := fun ω => dd (Ch ω) (V ω) (v0 ω) (y ω) with hD
  have hDm : Measurable D := measurable_dd hCm hVm hv0m hym
  set e : unitAreaLocus A → ℝ := fun ω =>
    eucl (I.wCan FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) (τB FI ω)) with he
  have hem : Measurable e := (measurable_eucl' (I.measurable_wCan FI (hm _ _) (hm _ _))).comp
    (measurable_τB FI)
  set M : ℝ := (Cc + 1) * C * (1 + 2 * (B' * B')) with hM
  have hBB0 : 0 ≤ B' * B' := by positivity
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ Cc + 1 := by have := Cc.2; linarith [NNReal.coe_nonneg Cc]
    have h2 : 1 ≤ ((Cc : ℝ) + 1) * C := one_le_mul_of_one_le_of_one_le h1 (by linarith)
    exact one_le_mul_of_one_le_of_one_le h2 (by linarith)
  have hsm : MeasurableSet {ω | |Real.log (D ω) - Real.log (e ω)| ≤ Real.log M} :=
    measurableSet_le (hDm.log.sub hem.log).norm measurable_const
  refine ⟨fun ω => if |Real.log (D ω) - Real.log (e ω)| ≤ Real.log M then Real.log (D ω)
    else Real.log (e ω), ⟨Measurable.ite hsm hDm.log hem.log, Real.log M, fun ω => ?_⟩, ?_⟩
  · show |(if _ then _ else _) - Real.log (e ω)| ≤ _
    split_ifs with h
    · exact h
    · rw [sub_self, abs_zero]; exact Real.log_nonneg hM1
  intro Wf p P Kr T ω hω hK
  have hg := T.hHg 0 hω
  have hzω : z ω = ω := by simp only [hz]; rw [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul]
  have hqL : I.G.sec (z ω) ∈ L := by rw [hzω]; exact hLs _ hK hg.2
  set q := I.G.sec (z ω) with hqd
  have he0 : 0 < e ω := (T.hpos 0 ω hω).1
  have hUg : T.Gp (PlaqueAtlasT.earlyPt P 0 ω).1 = UB I FI Fl r (z ω) :=
    (T.hGp 0 ω hω).unique (flatPlaneAt_UB I FI Fl hπ _ _)
  have hU : ∀ u, u ∈ T.Gp (PlaqueAtlasT.earlyPt P 0 ω).1 ↔ ∃ c, V ω *ᵥ c = u := fun u => by
    rw [hUg, mem_UB]
    simp only [hV, mulVec_mulVec]
  have hDd := dd_eq (Ch ω) (V ω) (v0 ω) (y ω) hU
  -- the representative and the plane `G`, in the Hodge frame
  have hv : v0 ω = VisitFlag.frM I FI (z ω) *ᵥ
      I.wCan FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) (τB FI ω) := by
    have h := VisitFlag.flatRep_eq hg 0 (T.hpos 0 ω hω).2
    rwa [Abw_zero, one_mulVec] at h
  have hnv : ∀ b, nHod I.G 0 ω (VisitFlag.frM I FI (z ω) *ᵥ b) = eucl b := fun b => nHod_frM 0 ω b
  have hHl : ∀ v, eucl v ≤ C * nHod I.G 0 ω v := fun v => by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hC0.le (nHod_nonneg _ _ _ _), ?_⟩
    have h4 := (hq q hqL v).2
    have h5 : 0 ≤ v ⬝ᵥ (I.G.hodgeG q *ᵥ v) := by
      have : 0 ≤ v ⬝ᵥ v := by rw [← eucl_sq]; positivity
      exact (mul_nonneg_iff_of_pos_left hC0).1 (this.trans h4)
    rw [mul_pow, nHod, Real.sq_sqrt h5]
    exact h4.trans (mul_le_mul_of_nonneg_right (by nlinarith) h5)
  have hHu : ∀ v, nHod I.G 0 ω v ≤ C * eucl v := fun v => by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hC0.le (eucl_nonneg _), ?_⟩
    refine ((hq q hqL v).1).trans ?_
    rw [mul_pow, eucl_sq]
    refine mul_le_mul_of_nonneg_right ?_ (by rw [← eucl_sq]; positivity)
    nlinarith
  -- the angle with `πy`
  set x := I.G.V.absP (I.G.dev q).1 with hx
  have hyq : y ω = I.G.V.absP (I.G.dev q).2 := rfl
  have hb := (le_abs_self _).trans (hB q hqL)
  have hbx : eucl (I.G.V.J.transpose *ᵥ x) ≤ B' :=
    ((le_max_left _ _).trans hb).trans (le_max_left _ _)
  have hby : eucl (y ω) ≤ B' := ((le_max_right _ _).trans hb).trans (le_max_left _ _)
  have hpair : ∀ w, x ⬝ᵥ (I.G.V.J *ᵥ w) = (I.G.V.J.transpose *ᵥ x) ⬝ᵥ w := fun w => by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have hxy : x ⬝ᵥ (I.G.V.J *ᵥ y ω) = 1 := by
    have h := I.G.dev_area q
    rwa [VModel.Ωf_apply] at h
  have hle : ∀ w, |x ⬝ᵥ (I.G.V.J *ᵥ w)| ≤ B' * eucl w := fun w => by
    rw [hpair]
    exact (RelPrefix58.abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right hbx (eucl_nonneg _))
  have hang : ∀ (b : Fin (I.G.V.N - 2) → ℝ) (t : ℝ),
      eucl (VisitFlag.frM I FI (z ω) *ᵥ b) ≤ (1 + 2 * (B' * B')) *
        eucl (VisitFlag.frM I FI (z ω) *ᵥ b - t • y ω) := fun b t => by
    set u := VisitFlag.frM I FI (z ω) *ᵥ b with hu
    have h1 : x ⬝ᵥ (I.G.V.J *ᵥ u) = 0 := by
      rw [hu, VisitFlag.frM, ← mulVec_mulVec]; exact (I.G.bframe_perp q _).1
    have h2 : x ⬝ᵥ (I.G.V.J *ᵥ (u - t • y ω)) = -t := by
      rw [mulVec_sub, dotProduct_sub, h1, mulVec_smul, dotProduct_smul, hxy, zero_sub, smul_eq_mul,
        mul_one]
    have h3 := hle (u - t • y ω)
    rw [h2, abs_neg] at h3
    have h4 : eucl (t • y ω) = |t| * eucl (y ω) := by
      rw [eucl_eq_norm, eucl_eq_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
    have hs := eucl_nonneg (u - t • y ω)
    have h5 : eucl (t • y ω) ≤ B' * B' * eucl (u - t • y ω) := by
      rw [h4]
      calc |t| * eucl (y ω) ≤ (B' * eucl (u - t • y ω)) * B' :=
            mul_le_mul h3 hby (eucl_nonneg _) (by positivity)
        _ = _ := by ring
    have h6 : eucl u ≤ eucl (u - t • y ω) + eucl (t • y ω) := by
      have h7 := norm_add_le (WithLp.toLp 2 (u - t • y ω) : EN I.G.V.N) (WithLp.toLp 2 (t • y ω))
      rw [← WithLp.toLp_add, sub_add_cancel] at h7
      simpa only [eucl_eq_norm] using h7
    have := mul_nonneg hBB0 hs
    linarith
  -- upper and lower bound of the distance
  have hcc := NNReal.coe_nonneg Cc
  have hup : D ω ≤ M * e ω := by
    have h1 := dd_le (Ch ω) (V ω) (v0 ω) (y ω) 0 0
    rw [mulVec_zero, zero_smul, add_zero, sub_zero] at h1
    refine h1.trans (((hCh ω hK hg _).1).trans ?_)
    have h2 := hHl (v0 ω)
    rw [hv, hnv, ← hv] at h2
    calc (Cc : ℝ) * eucl (v0 ω) ≤ Cc * (C * e ω) := mul_le_mul_of_nonneg_left h2 hcc
      _ = (Cc * C) * e ω := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ he0.le
          have := mul_nonneg (mul_nonneg hcc hC0.le) hBB0
          have := mul_nonneg hC0.le hBB0
          rw [hM]; nlinarith
  have hlo : e ω ≤ M * D ω := by
    have hM0 : 0 < M := by linarith
    rw [← div_le_iff₀' hM0]
    refine le_dd _ _ _ _ fun c t => ?_
    rw [div_le_iff₀' hM0]
    set b := I.wCan FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) (τB FI ω) -
      frS FI r (Fl r (Nat.le_of_succ_le hr) (τB FI ω)).1 *ᵥ c with hbd
    have h1 : v0 ω - (V ω *ᵥ c + t • y ω) = VisitFlag.frM I FI (z ω) *ᵥ b - t • y ω := by
      have h2 : V ω *ᵥ c = VisitFlag.frM I FI (z ω) *ᵥ
          (frS FI r (Fl r (Nat.le_of_succ_le hr) (τB FI ω)).1 *ᵥ c) := by
        have h3 : τB FI (z ω) = τB FI ω := by rw [hzω]
        simp only [hV, canonFrames_eq I FI Fl (Nat.le_of_succ_le hr), VisitFlag.frM, mulVec_mulVec,
          Matrix.mul_assoc, h3]
      rw [hbd, mulVec_sub, ← hv, h2]; abel
    rw [h1]
    have h2 : e ω ≤ eucl b := by
      have h3 : (frS FI r (Fl r (Nat.le_of_succ_le hr) (τB FI ω)).1).transpose *ᵥ
          I.wCan FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) (τB FI ω) = 0 :=
        termRep_orth (frS_pos FI r (Fl r (Nat.le_of_succ_le hr) (τB FI ω))) _
      set w := I.wCan FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) (τB FI ω)
      set u := frS FI r (Fl r (Nat.le_of_succ_le hr) (τB FI ω)).1 *ᵥ c with hud
      have h4 : w ⬝ᵥ u = 0 := by rw [hud, dotProduct_mulVec, ← mulVec_transpose, h3,
          zero_dotProduct]
      have h5 : w ⬝ᵥ w ≤ b ⬝ᵥ b := by
        rw [hbd, sub_dotProduct, dotProduct_sub, dotProduct_sub, h4, dotProduct_comm u w, h4]
        have : 0 ≤ u ⬝ᵥ u := by rw [← eucl_sq]; positivity
        linarith
      exact Real.sqrt_le_sqrt h5
    have h3 := hHu (VisitFlag.frM I FI (z ω) *ᵥ b)
    rw [hnv] at h3
    have h4 := hang b t
    have h5 := (hCh ω hK hg (VisitFlag.frM I FI (z ω) *ᵥ b - t • y ω)).2
    set s := eucl (Ch ω *ᵥ (VisitFlag.frM I FI (z ω) *ᵥ b - t • y ω)) with hs
    have hs0 : 0 ≤ s := eucl_nonneg _
    calc e ω ≤ C * eucl (VisitFlag.frM I FI (z ω) *ᵥ b) := h2.trans h3
      _ ≤ C * ((1 + 2 * (B' * B')) * (Cc * s)) := by
          refine mul_le_mul_of_nonneg_left (h4.trans ?_) hC0.le
          exact mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = (Cc * C * (1 + 2 * (B' * B'))) * s := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hs0
          rw [hM]
          have : 0 ≤ C * (1 + 2 * (B' * B')) := by positivity
          nlinarith
  have hD0 : 0 < D ω := by
    have hM0 : 0 < M := by linarith
    exact (mul_pos_iff_of_pos_left hM0).1 (he0.trans_le hlo)
  have habs : |Real.log (D ω) - Real.log (e ω)| ≤ Real.log M := by
    have hM0 : 0 < M := by linarith
    rw [abs_sub_le_iff]
    constructor
    · have := Real.log_le_log hD0 hup
      rw [Real.log_mul hM0.ne' he0.ne'] at this; linarith
    · have := Real.log_le_log he0 hlo
      rw [Real.log_mul hM0.ne' hD0.ne'] at this; linarith
  refine (congrArg Real.exp (if_pos habs)).trans ((Real.exp_log hD0).trans ?_)
  exact hDd

/-- **the smallness conditions of the depth comparison can be met** (field `hsm` of
`PatchDepthLow`;
tex 3180, 3207–3211): `C₁` and one bound `ε` depend on the constants of the comparisons only -/
theorem hsm_ok (Cf Ce Cc LF : ℝ≥0) (Cq : ℝ) : ∃ C₁ : ℝ≥0, (Cc * Ce ≤ C₁ ∧ Cc * Cc * Ce ≤ C₁) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ δy γ c₁ : ℝ, 0 ≤ δ → δ ≤ ε → 0 ≤ δy → δy ≤ ε → 0 ≤ γ → γ ≤ ε → 0 ≤ c₁ →
      c₁ ≤ ε → 6 * (Cf * Cq) * (2 * δ + C₁ * (C₁ * δy) + LF * c₁ * Real.exp 2 * (C₁ * (Cf * Cq))) +
      2 * (C₁ * (LF * c₁ * Real.exp 2) * (Cf * Cq)) +
      8 * (C₁ + 1) * ((C₁ + C₁ * (LF * c₁ * Real.exp 2)) * (1 + Cf * Cq)) *
        (2 * (γ * ((C₁ + C₁ * (LF * c₁ * Real.exp 2)) * (5 + 4 * (Cf * Cq)))) +
        (2 * δ + C₁ * (C₁ * δy) + LF * c₁ * Real.exp 2 * (C₁ * (Cf * Cq)))) ≤ 1 / 2 := by
  refine ⟨Cc * Ce + Cc * Cc * Ce, ⟨le_self_add, le_add_self⟩, ?_⟩
  set C₁ : ℝ≥0 := Cc * Ce + Cc * Cc * Ce
  let F : ℝ × ℝ × ℝ × ℝ → ℝ := fun q =>
    6 * (Cf * Cq) * (2 * q.1 + C₁ * (C₁ * q.2.1) + LF * q.2.2.2 * Real.exp 2 * (C₁ * (Cf * Cq))) +
      2 * (C₁ * (LF * q.2.2.2 * Real.exp 2) * (Cf * Cq)) +
      8 * (C₁ + 1) * ((C₁ + C₁ * (LF * q.2.2.2 * Real.exp 2)) * (1 + Cf * Cq)) *
        (2 * (q.2.2.1 * ((C₁ + C₁ * (LF * q.2.2.2 * Real.exp 2)) * (5 + 4 * (Cf * Cq)))) +
        (2 * q.1 + C₁ * (C₁ * q.2.1) + LF * q.2.2.2 * Real.exp 2 * (C₁ * (Cf * Cq))))
  have hF : Continuous F := by fun_prop
  have h0 : F 0 = 0 := by simp [F]
  have h1 : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ × ℝ × ℝ), F q < 1 / 2 :=
    hF.continuousAt.eventually_lt continuousAt_const (by rw [h0]; norm_num)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε / 2, by linarith, fun δ δy γ c₁ a1 a2 b1 b2 d1 d2 e1 e2 => ?_⟩
  refine (h2 (y := (δ, δy, γ, c₁)) ?_).le
  simp only [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg a1, abs_of_nonneg b1,
    abs_of_nonneg d1, abs_of_nonneg e1]
  refine max_lt ?_ (max_lt ?_ (max_lt ?_ ?_)) <;> linarith

end Sat16Com
end RationalBilliards
