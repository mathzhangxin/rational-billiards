/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.VectorAtVisits

/-!
# The transversality of the mixed vector at the terminal point

At almost every terminal point `v̂ + z₀` is not in `span(x, y, S, Ê_ℓ)` (`mixU_notMem`), so off a
set of small mass its distance to that plane is at least `δ` (`exists_termFar_mass`). Then the
transport of `v̂ + z₀` from the earlier point has this distance too, at every visit (tex
4408–4414).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix

namespace RationalBilliards
namespace Sat12Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Centered Units2 CaseQFree CaseMeas
  CoordData Sat10Mix GeomCoords MixedCoset StageCodingV3 Sat10Inc StratumCharts Sat8Rel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-! ## 1. The transversality at the terminal label and the transported vector -/

section At

variable (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (Dl : Lbl I → I.CoordData dw dq)
  {dq' : ℕ} (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')

/-- (C) **the transversality of the terminal frame** (tex 4408–4414: "the last vector maps to the
terminal mixed vector modulo `T Ê_ℓ`.  All these frames are uniformly transverse on our
restrictions"): at the terminal point `ω` the vector `v̂ + z₀` has distance at least `δ` from
`span(x, W) = D`.  A condition on the terminal label and its point alone; no visit enters.  It is
not the truncation of the absolute quotient norm of `v̂_Y` away from zero (tex 4140–4142), which is
`Sat10Mix.TermCut.low`: the vector `z₀` alone can keep `v̂ + z₀` away from the plane. -/
def TermFar (δ : ℝ) (ω : unitAreaLocus A) : Prop :=
  ∀ (t : ℝ) (u : Fin (dw + 1) → ℝ), δ ≤ eucl (mixAt lab Dl Dq (I.G.sec ω) -
    t • (I.G.dev (I.G.sec ω)).1 - planeAt lab Dl (I.G.sec ω) *ᵥ u)

variable {lab Dl Dq}

lemma rows_zero (ω : unitAreaLocus A) : rows I.G 0 ω = I.G.dev (I.G.sec ω) := by
  simp [rows, SL2.aSL_zero]

/-- **At every visit the transported vector is as far from the transported plane as the terminal
vector from the terminal plane** (tex 4408–4412: "the last vector maps to the terminal mixed vector
modulo `T Ê_ℓ`.  All these frames are uniformly transverse on our restrictions") -/
theorem TermVec.dist_le {j : ℕ} {ω : unitAreaLocus A} {δ : ℝ} (h : TermVec lab Dl Dq j ω)
    (hf : TermFar lab Dl Dq δ ω) (hg : ω ∈ I.G.good) (t : ℝ) (u : Fin (dw + 1) → ℝ) :
    δ ≤ eucl (I.G.ρ (γret I.G j ω)⁻¹ (mixAt lab Dl Dq (secAtJ I.G j ω) -
      t • (I.G.dev (secAtJ I.G j ω)).1 - planeAt lab Dl (secAtJ I.G j ω) *ᵥ u)) := by
  obtain ⟨r, hr, c, hc⟩ := h.vec
  obtain ⟨d, hd⟩ := h.plane u
  have hx : I.G.ρ (γret I.G j ω)⁻¹ (I.G.dev (secAtJ I.G j ω)).1 =
      Real.exp (-((j : ℝ) - ((0 : ℕ) : ℝ))) • (I.G.dev (I.G.sec ω)).1 := by
    have h1 := (rows_transport I.G 0 j hg).2
    rw [StageCodingV3.γint_zero, rows_zero] at h1
    have h2 : (I.G.dev (secAtJ I.G j ω)).1 = (rows I.G j ω).1 := rfl
    rw [h2, h1, map_smul, map_inv]
    congr 1
    exact (I.G.ρ (γret I.G j ω)).symm_apply_apply _
  have hrr : r * r = 1 := by rw [← abs_mul_abs_self, hr, one_mul]
  set a := Real.exp (-((j : ℝ) - ((0 : ℕ) : ℝ)))
  have e : I.G.ρ (γret I.G j ω)⁻¹ (mixAt lab Dl Dq (secAtJ I.G j ω) -
      t • (I.G.dev (secAtJ I.G j ω)).1 - planeAt lab Dl (secAtJ I.G j ω) *ᵥ u) =
      r • (mixAt lab Dl Dq (I.G.sec ω) - (r * (t * a)) • (I.G.dev (I.G.sec ω)).1 -
        planeAt lab Dl (I.G.sec ω) *ᵥ (r • (d - c))) := by
    have hc' : I.G.ρ (γret I.G j ω)⁻¹ (mixAt lab Dl Dq (secAtJ I.G j ω)) =
        r • mixAt lab Dl Dq (I.G.sec ω) + planeAt lab Dl (I.G.sec ω) *ᵥ c := by
      rw [← sub_eq_iff_eq_add']; exact hc.symm
    have hd' : I.G.ρ (γret I.G j ω)⁻¹ (planeAt lab Dl (secAtJ I.G j ω) *ᵥ u) =
        planeAt lab Dl (I.G.sec ω) *ᵥ d := hd.symm
    rw [map_sub, map_sub, map_smul, hx, hc', hd', Matrix.mulVec_smul, Matrix.mulVec_sub,
      smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, ← mul_assoc r r, hrr, one_mul, one_smul]
    abel
  rw [e, Sat11Mix.eucl_smul, hr, one_mul]
  exact hf _ _

end At

/-! ## 2. The truncation costs little mass, for one law -/

section Mass

lemma area_one {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC) :
    I.G.V.Ωf (I.G.dev q).1 (I.G.dev q).2 = 1 := by
  obtain ⟨-, hxy, hιy, h4⟩ := I.G.sec_spec hq
  have h := (GeomAtlas.winv_spec I.G (I.G.comp q) hq).2
  rw [← h, h4]
  rw [map_add, LinearMap.add_apply, hxy, hιy, add_zero]

/-- **`v̂ + z₀` is not in `span(x, y, S, Ê_ℓ)`** at a point where the frame is direct (tex
4111–4117): pair with the second row, then read the coordinate of the last quotient -/
theorem mixU_notMem {Dl : I.CoordData dw dq} {dq' : ℕ} (Dq : CDQ.CoordDataQ Dl dq') {q : I.G.Mt}
    (hq : I.G.comp q ∈ I.G.completeC) (hF : Dl.Full q)
    (hy : ∀ c, I.G.V.Ωf (Dl.Z q *ᵥ c) (I.G.dev q).2 = 0) (t : ℝ) (u : Fin (dw + 1) → ℝ) :
    Sat11Mix.mixU Dq q ≠ t • (I.G.dev q).1 + Mw Dl q *ᵥ u := by
  intro h
  set k := Sat11Mix.unitS (Sat11Mix.relQ Dq (Dl.qc q)) with hk
  have hk0 : k ≠ 0 := (Sat11Mix.unitS_pos _).ne'
  have h0 : Sat11Mix.mixU Dq q = k • (Dl.Z q *ᵥ cmvQ dw (Dq.lq (Dl.qc q))) := by
    rw [← mixQ_eq_Z]; rfl
  have h1 := congrArg (fun v => I.G.V.Ωf v (I.G.dev q).2) h
  simp only [h0, Mw_mulVec_eq_Z, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, hy,
    area_one hq, smul_eq_mul, mul_zero, mul_one, add_zero] at h1
  rw [← h1, zero_smul, zero_add, h0, Mw_mulVec_eq_Z] at h
  have h2 := congrArg (Dl.Lm q *ᵥ ·) h
  simp only [Matrix.mulVec_smul, Dl.Lm_Z_mulVec hF] at h2
  have h3 := congrFun h2 (Sum.inr (Sum.inl ()))
  simp [cz, cmvQ, hk0] at h3

variable (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (Pc : CaseParam.PCoord I (Lbl I) dw dq)
  (lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ)
  (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
  (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ)

lemma continuous_eucl {n : ℕ} : Continuous fun v : Fin n → ℝ => eucl v :=
  Real.continuous_sqrt.comp (continuous_id.dotProduct continuous_id)

/-- the distance of a measurable vector to the span of a measurable vector and the columns of a
measurable matrix is a measurable condition: rational coefficients are enough -/
lemma measurableSet_far {Y : Type} [MeasurableSpace Y] {n k : ℕ} {v x : Y → Fin n → ℝ}
    {M : Y → Matrix (Fin n) (Fin k) ℝ} (hv : Measurable v) (hx : Measurable x) (hM : Measurable M)
    (δ : ℝ) : MeasurableSet {ω | ∀ (t : ℝ) (u : Fin k → ℝ),
      δ ≤ eucl (v ω - t • x ω - M ω *ᵥ u)} := by
  set s := TopologicalSpace.denseSeq (ℝ × (Fin k → ℝ)) with hs
  have e : {ω | ∀ (t : ℝ) (u : Fin k → ℝ), δ ≤ eucl (v ω - t • x ω - M ω *ᵥ u)} = ⋂ n : ℕ,
      {ω | δ ≤ eucl (v ω - (s n).1 • x ω - M ω *ᵥ (s n).2)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h n => h _ _, fun h t u => ?_⟩
    have hc : IsClosed {z : ℝ × (Fin k → ℝ) | δ ≤ eucl (v ω - z.1 • x ω - M ω *ᵥ z.2)} := by
      refine isClosed_le continuous_const (continuous_eucl.comp ?_)
      exact (continuous_const.sub (continuous_fst.smul continuous_const)).sub
        (continuous_const.matrix_mulVec continuous_snd)
    have h1 : closure (range s) ⊆
        {z : ℝ × (Fin k → ℝ) | δ ≤ eucl (v ω - z.1 • x ω - M ω *ᵥ z.2)} :=
      closure_minimal (by rintro _ ⟨n, rfl⟩; exact h n) hc
    have h2 : ((t, u) : ℝ × (Fin k → ℝ)) ∈ closure (range s) :=
      TopologicalSpace.denseRange_denseSeq _ (t, u)
    have h3 := h1 h2
    simpa only [mem_ofPred_eq] using h3
  rw [e]
  refine MeasurableSet.iInter fun n => ?_
  have h2 : Measurable fun ω => M ω *ᵥ (s n).2 :=
    CoordData.measurable_mulVec_gen hM measurable_const
  have h3 : Measurable fun ω => (s n).1 • x ω :=
    measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp hx).const_mul _
  have h4 : Measurable fun ω => v ω - (s n).1 • x ω - M ω *ᵥ (s n).2 := (hv.sub h3).sub h2
  have h5 : Measurable fun ω => eucl (v ω - (s n).1 • x ω - M ω *ᵥ (s n).2) :=
    continuous_eucl.measurable.comp h4
  exact h5 measurableSet_Ici

variable {lab} in
theorem measurableSet_termFar (hlab : Measurable lab) (δ : ℝ) :
    MeasurableSet {ω | TermFar lab Pc.D (DmL Pc.D lq hlq Bq) δ ω} := by
  have hU : Measurable fun ω => mixAt lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω) :=
    (measurable_mixAt Pc lq hlq Bq hlab).comp I.G.sec_meas
  have hW : Measurable fun ω => planeAt lab Pc.D (I.G.sec ω) :=
    (measurable_planeAt (I := I) Pc hlab).comp I.G.sec_meas
  have hx : Measurable fun ω => (I.G.dev (I.G.sec ω)).1 :=
    measurable_fst.comp (I.G.dev_cont.measurable.comp I.G.sec_meas)
  exact measurableSet_far hU hx hW δ

/-- a vector outside `span(x, W)` has a positive distance from it -/
lemma exists_termFar {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ}
    {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {ω : unitAreaLocus A}
    (h : ∀ (t : ℝ) (u : Fin (dw + 1) → ℝ), mixAt lab Dl Dq (I.G.sec ω) ≠
      t • (I.G.dev (I.G.sec ω)).1 + planeAt lab Dl (I.G.sec ω) *ᵥ u) :
    ∃ n : ℕ, TermFar lab Dl Dq (1 / ((n : ℝ) + 1)) ω := by
  set v := mixAt lab Dl Dq (I.G.sec ω) with hv
  set F : (ℝ × (Fin (dw + 1) → ℝ)) →ₗ[ℝ] (Fin I.G.V.dV → ℝ) :=
    (LinearMap.toSpanSingleton ℝ _ (I.G.dev (I.G.sec ω)).1).coprod
      (planeAt lab Dl (I.G.sec ω)).mulVecLin with hF
  have hFa : ∀ t u, F (t, u) =
      t • (I.G.dev (I.G.sec ω)).1 + planeAt lab Dl (I.G.sec ω) *ᵥ u := fun t u => by
    simp [hF, LinearMap.coprod_apply]
  set R := (LinearMap.range F).map (WithLp.linearEquiv 2 ℝ (Fin I.G.V.dV → ℝ)).symm.toLinearMap
    with hR
  have hvR : WithLp.toLp 2 v ∉ (R : Set (EuclideanSpace ℝ (Fin I.G.V.dV))) := by
    rintro ⟨w, ⟨⟨t, u⟩, rfl⟩, hw⟩
    refine h t u ?_
    rw [← hFa]
    exact (congrArg WithLp.ofLp hw).symm
  have hcl : IsClosed (R : Set (EuclideanSpace ℝ (Fin I.G.V.dV))) := R.isClosed_of_finiteDimensional
  have hpos := (hcl.notMem_iff_infDist_pos ⟨0, R.zero_mem⟩).1 hvR
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  refine ⟨n, fun t u => hn.le.trans ?_⟩
  rw [sub_sub, ← hFa, eucl_eq_norm, WithLp.toLp_sub, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem ⟨F (t, u), ⟨_, rfl⟩, rfl⟩

/-- **The transversality at the terminal label costs arbitrarily little mass, for the one law `ν`**
(tex 4411–4414): if at almost every source of the stage the vector `v̂ + z₀` is not in
`span(x, W)`, then for every `ε > 0` there is `δ > 0` with `TermFar δ` off a set of mass at most
`ε` -/
theorem exists_termFar_mass {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (h : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ (t : ℝ) (u : Fin (dw + 1) → ℝ),
      mixAt lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω) ≠
        t • (I.G.dev (I.G.sec ω)).1 + planeAt lab Pc.D (I.G.sec ω) *ᵥ u)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ν {ω | lab ω ∈ S ∧ ¬ TermFar lab Pc.D (DmL Pc.D lq hlq Bq) δ ω} ≤ ε := by
  set B : ℕ → Set (unitAreaLocus A) := fun n =>
    {ω | lab ω ∈ S ∧ ¬ TermFar lab Pc.D (DmL Pc.D lq hlq Bq) (1 / ((n : ℝ) + 1)) ω} with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n =>
    (hlab hSm).inter (measurableSet_termFar Pc lq hlq Bq hlab _).compl
  have hanti : Antitone B := by
    rintro a b hab ω ⟨h1, h2⟩
    refine ⟨h1, fun h3 => h2 fun t u => ?_⟩
    refine le_trans ?_ (h3 t u)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  have h0 : ν (⋂ n, B n) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h)
    rw [mem_ofPred_eq]
    push Not
    have h1 := mem_iInter.1 hω
    refine ⟨(h1 0).1, ?_⟩
    by_contra hn
    push Not at hn
    obtain ⟨n, hn'⟩ := exists_termFar lab hn
    exact (h1 n).2 hn'
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hBm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [h0] at ht
  obtain ⟨n, hn⟩ := ((tendsto_order.1 ht).2 ε hε).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn.le⟩

end Mass

end Sat12Mix
end RationalBilliards
