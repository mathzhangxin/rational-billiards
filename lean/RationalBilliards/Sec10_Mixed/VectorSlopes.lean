/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec05_Flags.PrefixRelativeRow
import RationalBilliards.Sec10_Mixed.VectorAtVisits
import RationalBilliards.Sec05_Flags.LiftsContracted
import RationalBilliards.Sec07_Leaves.DirectionOrthogonal
import RationalBilliards.Sec08_Matching.CommonDepth

/-!
# The slopes of the mixed vector at the earlier hits

"At retained earlier hits all lifted slopes are bounded … These bounds lose arbitrarily little mass
… `|α| ≍ b_j`, `log|α| = -λ_{ℓ+1} j + o_ℙ(j)` … We work at late retained hits" (tex 4111–4117,
4140–4150). `hatU` is the vector `v̂` that goes with the unit vector `z₀`; `exists_late_slope`: off
a set of mass at most `η` the bounds hold at every late visit.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix

namespace RationalBilliards
namespace Sat13Com

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Centered Units2 CaseQFree CaseMeas
  CoordData Sat10Mix GeomCoords MixedCoset StageCodingV3 Sat10Inc StratumCharts Sat8Rel Sat12Mix
  StageChartsV2 StratumDisc2 CD2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-! ## 1. The vector of the last quotient at one centre -/

/-- **the vector `v̂` that goes with the unit vector `z₀`** (tex 4111–4115): `e/|ι_Q lq|` -/
noncomputable def hatU {D : I.CoordData dw dq} {dq' : ℕ} (Dq : CDQ.CoordDataQ D dq') (p : I.G.Mt) :
    Fin I.G.V.dV → ℝ := Sat11Mix.unitS (Sat11Mix.relQ Dq (D.qc p)) • D.e p

/-- **the transport carries `v̂` to `±v̂` modulo `W`** (tex 4408–4412): the part of
`Sat12Mix.VecTransport.unit` for the last quotient alone (`T` fixes `K`, and the scalars of the two
parts of `v̂ + z₀` agree since the frame (7.3) is direct) -/
theorem VecTransport.unit_dir {s ℓ dq' dq'' : ℕ} {η η' : Measure (unitAreaLocus A)}
    {D D' : I.CoordData (s + ℓ) (I.G.V.r - s)} {Dq : CDQ.CoordDataQ D dq'}
    {Dq' : CDQ.CoordDataQ D' dq''} {T : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)}
    {p q : I.G.Mt} (H : VecTransport Dq Dq' T p q) (hTK : ∀ v ∈ I.G.V.K, T v = v)
    (hs : Module.finrank ℝ (I.relStab η) = s) (hSS : I.relStab η' = I.relStab η)
    (hQ : QFrame I η D.ιQ) (hQ' : QFrame I η' D'.ιQ) (hO : OrthQ I η D) (hO' : OrthQ I η' D')
    (hF : CentreFacts η D p) (h0 : Sat11Mix.relQ Dq (D.qc p) ≠ 0)
    (h0' : Sat11Mix.relQ Dq' (D'.qc q) ≠ 0) :
    ∃ r : ℝ, |r| = 1 ∧ T (hatU Dq' q) - r • hatU Dq p ∈ LinearMap.range (Mw D p).mulVecLin := by
  obtain ⟨c, hc, hv⟩ := H.vec
  obtain ⟨b, hb⟩ := H.dir
  set k := Sat11Mix.relQ Dq (D.qc p) with hk
  set k' := Sat11Mix.relQ Dq' (D'.qc q) with hk'
  have hkK : k ∈ I.G.V.K := hQ.1 _
  have hkK' : k' ∈ I.G.V.K := hQ'.1 _
  have hm : mixQ Dq p = D.e p + k := rfl
  have hm' : mixQ Dq' q = D'.e q + k' := rfl
  have h1 : k' - c • k + (b - c) • D.e p ∈ LinearMap.range (Mw D p).mulVecLin := by
    have e : k' - c • k + (b - c) • D.e p =
        (T (mixQ Dq' q) - c • mixQ Dq p) - (T (D'.e q) - b • D.e p) := by
      rw [hm, hm', map_add, hTK k' hkK', smul_add, sub_smul]; abel
    rw [e]
    exact Submodule.sub_mem _ hv hb
  obtain ⟨u, hu, z, hz⟩ := exists_decomp_K hs hQ
    (I.G.V.K.sub_mem hkK' (I.G.V.K.smul_mem c hkK))
  have h2 : b - c = 0 ∧ z = 0 := by
    obtain ⟨w, hw⟩ := (Submodule.sub_mem _ h1 (hF.stab hu) :
      k' - c • k + (b - c) • D.e p - u ∈ LinearMap.range (Mw D p).mulVecLin)
    have hw' : Mw D p *ᵥ w = k' - c • k + (b - c) • D.e p - u := hw
    have h3 : D.Z p *ᵥ cz (b - c) z 0 = D.Z p *ᵥ cz 0 0 w := by
      rw [Z_cz, Z_cz, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_smul, hw', hz]; abel
    have h4 := congrArg (D.Lm p *ᵥ ·) h3
    simp only [D.Lm_Z_mulVec hF.full] at h4
    exact ⟨(cz_injective h4).1, (cz_injective h4).2.1⟩
  have h3 : k' - c • k = u := by rw [hz, h2.2, Matrix.mulVec_zero, add_zero]
  have h4 : u ⬝ᵥ u = 0 := by
    have e1 : u ⬝ᵥ k' = 0 := hO' u (hSS ▸ hu) _
    have e2 : u ⬝ᵥ k = 0 := hO u hu _
    calc u ⬝ᵥ u = u ⬝ᵥ (k' - c • k) := by rw [h3]
      _ = 0 := by rw [dotProduct_sub, dotProduct_smul, e1, e2, smul_zero, sub_zero]
  have h5 : k' = c • k := by
    rw [dotProduct_self_eq_zero.1 h4] at h3
    exact sub_eq_zero.1 h3
  have hbc : b = c := sub_eq_zero.1 h2.1
  have hs0 := Sat11Mix.unitS_pos k
  refine ⟨Sat11Mix.unitS k' * c / Sat11Mix.unitS k, ?_, ?_⟩
  · have e1 := Sat11Mix.eucl_unitS_smul h0'
    have e2 := Sat11Mix.eucl_unitS_smul h0
    have e0 : eucl k' = |c| * eucl k := by rw [h5, Sat11Mix.eucl_smul]
    rw [Sat11Mix.eucl_smul, abs_of_pos (Sat11Mix.unitS_pos _), e0] at e1
    rw [Sat11Mix.eucl_smul, abs_of_pos (Sat11Mix.unitS_pos _)] at e2
    rw [abs_div, abs_mul, abs_of_pos (Sat11Mix.unitS_pos _), abs_of_pos hs0,
      div_eq_one_iff_eq hs0.ne']
    have hek : eucl k ≠ 0 := Sat11Mix.eucl_ne_zero h0
    refine mul_right_cancel₀ hek ?_
    rw [mul_assoc, e1, e2]
  · have e : T (hatU Dq' q) - (Sat11Mix.unitS k' * c / Sat11Mix.unitS k) • hatU Dq p =
        Sat11Mix.unitS k' • (T (D'.e q) - b • D.e p) := by
      rw [hatU, hatU, map_smul, smul_smul, smul_sub, smul_smul, div_mul_cancel₀ _ hs0.ne', hbc]
    rw [e]
    exact Submodule.smul_mem _ _ hb

/-! ## 2. The relations along a source -/

section Rel

variable (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)

/-- `v̂` at a point of the cover, read at the label of the point -/
noncomputable def hatV (Dl : Lbl I → I.CoordData dw dq) {dq' : ℕ}
    (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (q : I.G.Mt) : Fin I.G.V.dV → ℝ :=
  hatU (Dq (lab (I.G.pr q))) q

/-- **The vector `v̂` along the source `ω` from the visit `j` to the time zero** (tex 4111–4117,
4140–4150, 4408–4412); `k = ℓ + 1`.  A theorem at almost every source (`ae_liftRel`). -/
structure LiftRel (Dl : Lbl I → I.CoordData dw dq) {dq' : ℕ}
    (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (k j : ℕ) (ω : unitAreaLocus A) : Prop where
  plane : ∀ u, I.G.ρ (γret I.G j ω)⁻¹ (planeAt lab Dl (secAtJ I.G j ω) *ᵥ u) ∈
    LinearMap.range (planeAt lab Dl (I.G.sec ω)).mulVecLin
  vec : ∃ r : ℝ, |r| = 1 ∧ I.G.ρ (γret I.G j ω)⁻¹ (hatV lab Dl Dq (secAtJ I.G j ω)) -
    r • hatV lab Dl Dq (I.G.sec ω) ∈ LinearMap.range (planeAt lab Dl (I.G.sec ω)).mulVecLin
  inj₀ : 0 < gramDet (planeAt lab Dl (I.G.sec ω))
  inj : 0 < gramDet (planeAt lab Dl (secAtJ I.G j ω))
  orth : ∀ i, hatV lab Dl Dq (secAtJ I.G j ω) ⬝ᵥ (planeAt lab Dl (secAtJ I.G j ω)).col i = 0
  lift : hatV lab Dl Dq (I.G.sec ω) ∈ LinearMap.range
    (appendCols (planeAt lab Dl (I.G.sec ω)) (I.ptLift FI Fl k (I.G.sec ω))).mulVecLin
  nz : Sat11Mix.relQ (Dq (lab (I.G.pr (secAtJ I.G j ω))))
    ((Dl (lab (I.G.pr (secAtJ I.G j ω)))).qc (secAtJ I.G j ω)) ≠ 0

variable {lab FI Fl} {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ}
  {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'}

/-- **the slope at an earlier visit is at most the length of the transported lift**: with one vector
`w = Ê u` of the canonical lift at the terminal point for all visits (tex 4140–4147) -/
theorem LiftRel.eucl_hatV_le {k : ℕ} {ω : unitAreaLocus A}
    (h : ∀ j, LiftRel lab FI Fl Dl Dq k j ω) :
    ∃ u : Fin k → ℝ, ∀ j, eucl (hatV lab Dl Dq (secAtJ I.G j ω)) ≤
      eucl (I.G.ρ (γret I.G j ω) (I.ptLift FI Fl k (I.G.sec ω) *ᵥ u)) := by
  obtain ⟨c, hc⟩ := (h 0).lift
  rw [Matrix.mulVecLin_apply, appendCols_mulVec] at hc
  refine ⟨fun j => c (Fin.natAdd _ j), fun j => ?_⟩
  set w := I.ptLift FI Fl k (I.G.sec ω) *ᵥ fun j => c (Fin.natAdd (dw + 1) j) with hw
  set P₀ := planeAt lab Dl (I.G.sec ω)
  set P := planeAt lab Dl (secAtJ I.G j ω)
  set γ := γret I.G j ω
  set v := hatV lab Dl Dq (secAtJ I.G j ω)
  have H := h j
  obtain ⟨r, hr, hv⟩ := H.vec
  -- the transport maps the plane at the visit onto the plane at the terminal point
  have hinj : Function.Injective (I.G.ρ γ⁻¹).toLinearMap := (I.G.ρ γ⁻¹).injective
  have hon : (LinearMap.range P.mulVecLin).map (I.G.ρ γ⁻¹).toLinearMap =
      LinearMap.range P₀.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact H.plane u
    · rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq]
      rw [LinearMap.finrank_range_of_inj (f := P.mulVecLin) ((gramDet_pos_iff _).1 H.inj),
        LinearMap.finrank_range_of_inj (f := P₀.mulVecLin) ((gramDet_pos_iff _).1 H.inj₀)]
  have hback : ∀ x, I.G.ρ γ (I.G.ρ γ⁻¹ x) = x := fun x => by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
  -- `v ≡ r ρ(γ) w` modulo the plane at the visit
  have h1 : I.G.ρ γ⁻¹ v - r • w ∈ LinearMap.range P₀.mulVecLin := by
    have e : I.G.ρ γ⁻¹ v - r • w = (I.G.ρ γ⁻¹ v - r • hatV lab Dl Dq (I.G.sec ω)) +
        r • (P₀ *ᵥ fun j => c (Fin.castAdd k j)) := by
      rw [← hc, smul_add]; abel
    rw [e]
    exact Submodule.add_mem _ hv (Submodule.smul_mem _ _ ⟨_, rfl⟩)
  rw [← hon] at h1
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := h1
  have h2 : v = r • I.G.ρ γ w + P *ᵥ u := by
    have h3 := congrArg (I.G.ρ γ) hu
    rw [map_sub, map_smul, hback] at h3
    have h4 : I.G.ρ γ ((I.G.ρ γ⁻¹).toLinearMap (P.mulVecLin u)) = P *ᵥ u := hback _
    rw [h4] at h3
    rw [h3]; abel
  have h3 : v ⬝ᵥ (P *ᵥ u) = 0 := by
    have e : P *ᵥ u = ∑ i, u i • P.col i := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [e, dotProduct_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [dotProduct_smul, H.orth i, smul_zero]
  have h4 : v ⬝ᵥ v = r * (v ⬝ᵥ I.G.ρ γ w) := by
    calc v ⬝ᵥ v = v ⬝ᵥ (r • I.G.ρ γ w + P *ᵥ u) := congrArg (v ⬝ᵥ ·) h2
      _ = r * (v ⬝ᵥ I.G.ρ γ w) := by
        rw [dotProduct_add, dotProduct_smul, h3, add_zero, smul_eq_mul]
  have h5 : eucl v ^ 2 ≤ eucl v * eucl (I.G.ρ γ w) := by
    rw [MixedCase.eucl_sq, h4]
    calc r * (v ⬝ᵥ I.G.ρ γ w) ≤ |r * (v ⬝ᵥ I.G.ρ γ w)| := le_abs_self _
      _ = |v ⬝ᵥ I.G.ρ γ w| := by rw [abs_mul, hr, one_mul]
      _ ≤ _ := RelPrefix58.abs_dot_le _ _
  rcases (eucl_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]; exact eucl_nonneg _
  · rw [sq] at h5
    exact le_of_mul_le_mul_left h5 h0

end Rel

/-! ## 3. Measurability -/

section Meas

variable (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (Pc : CaseParam.PCoord I (Lbl I) dw dq)
  (lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ)
  (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
  (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ)

variable {lab}

/-- the `Q`-part of the mixed line at a point is measurable in the point -/
theorem measurable_relAt (hlab : Measurable lab) :
    Measurable fun q : I.G.Mt => Sat11Mix.relQ (DmL Pc.D lq hlq Bq (lab (I.G.pr q)))
      ((Pc.D (lab (I.G.pr q))).qc q) := by
  have hη : Measurable fun q : I.G.Mt => lab (I.G.pr q) := hlab.comp I.G.pr_cont.measurable
  have hq : Measurable fun q : I.G.Mt => (lab (I.G.pr q), q) := hη.prodMk measurable_id
  exact CoordData.measurable_mulVec_gen (Pc.measurable_ιQ.comp hη)
    (hlq.comp (hη.prodMk (Pc.measurable_qcP.comp hq)))

/-- the scalar direction at a point is measurable in the point -/
theorem measurable_eAt (hlab : Measurable lab) :
    Measurable fun q : I.G.Mt => (Pc.D (lab (I.G.pr q))).e q :=
  Pc.measurable_e.comp ((hlab.comp I.G.pr_cont.measurable).prodMk measurable_id)

theorem measurable_hatV (hlab : Measurable lab) :
    Measurable (hatV lab Pc.D (DmL Pc.D lq hlq Bq)) :=
  (Sat11Mix.measurable_unitS.comp (measurable_relAt Pc lq hlq Bq hlab)).smul
    (measurable_eAt Pc hlab)

theorem measurableSet_liftRel (hlab : Measurable lab) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (hFl : ∀ k hk, Measurable (Fl k hk)) (k j : ℕ) :
    MeasurableSet {ω | LiftRel lab FI Fl Pc.D (DmL Pc.D lq hlq Bq) k j ω} := by
  have hγ : ∀ f : unitAreaLocus A → (Fin I.G.V.dV → ℝ), Measurable f →
      Measurable fun ω => I.G.ρ (γret I.G j ω)⁻¹ (f ω) := fun f hf => by
    have h1 : Measurable fun ω => (flatOf I.G (γret I.G j ω)⁻¹).mat :=
      (measurable_from_top (f := fun t : FlatT I.G => t.mat)).comp
        (measurable_flat_deck I.G (SL2.aSL (j : ℝ)) (SL2.aSL (-(j : ℝ))) fun γ => flatOf I.G γ⁻¹)
    have h2 := CoordData.measurable_mulVec_gen h1 hf
    have e : (fun ω => I.G.ρ (γret I.G j ω)⁻¹ (f ω)) =
        fun ω => (flatOf I.G (γret I.G j ω)⁻¹).mat *ᵥ f ω := by
      funext ω
      rw [flatOf_mat, flatHom_mulVec]
    rw [e]
    exact h2
  have hsj := measurable_secAtJ I.G j
  have hP := measurable_planeAt (I := I) Pc hlab
  have hU := measurable_hatV Pc lq hlq Bq hlab
  have hW : Measurable fun ω => planeAt lab Pc.D (I.G.sec ω) := hP.comp I.G.sec_meas
  have hWj : Measurable fun ω => planeAt lab Pc.D (secAtJ I.G j ω) := hP.comp hsj
  have hUj : Measurable fun ω => hatV lab Pc.D (DmL Pc.D lq hlq Bq) (secAtJ I.G j ω) := hU.comp hsj
  have hU0 : Measurable fun ω => hatV lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω) :=
    hU.comp I.G.sec_meas
  have hcol : ∀ i, Measurable fun ω => (planeAt lab Pc.D (secAtJ I.G j ω)).col i := fun i =>
    measurable_pi_iff.2 fun a => hWj.eval_matrix
  have hE : Measurable fun ω => I.ptLift FI Fl k (I.G.sec ω) :=
    (I.measurable_ptLift FI Fl hFl k).comp I.G.sec_meas
  have hap : Measurable fun ω => appendCols (planeAt lab Pc.D (I.G.sec ω))
      (I.ptLift FI Fl k (I.G.sec ω)) := by
    refine Measurable.of_eval_matrix _ fun i a => ?_
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simpa [appendCols] using hW.eval_matrix (i := i) (j := a)
    · simpa [appendCols] using hE.eval_matrix (i := i) (j := a)
  have hrel : Measurable fun ω => Sat11Mix.relQ
      (DmL Pc.D lq hlq Bq (lab (I.G.pr (secAtJ I.G j ω))))
      ((Pc.D (lab (I.G.pr (secAtJ I.G j ω)))).qc (secAtJ I.G j ω)) :=
    (measurable_relAt Pc lq hlq Bq hlab).comp hsj
  have m1 : MeasurableSet (⋂ i : Fin (dw + 1), {ω | I.G.ρ (γret I.G j ω)⁻¹
        ((planeAt lab Pc.D (secAtJ I.G j ω)).col i) ∈
          LinearMap.range (planeAt lab Pc.D (I.G.sec ω)).mulVecLin}) :=
    MeasurableSet.iInter fun i => measurableSet_mem_range.preimage ((hγ _ (hcol i)).prodMk hW)
  have m2 : MeasurableSet (⋃ r ∈ ({1, -1} : Finset ℝ), {ω | I.G.ρ (γret I.G j ω)⁻¹
        (hatV lab Pc.D (DmL Pc.D lq hlq Bq) (secAtJ I.G j ω)) -
          r • hatV lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω) ∈
          LinearMap.range (planeAt lab Pc.D (I.G.sec ω)).mulVecLin}) :=
    Finset.measurableSet_biUnion _ fun r _ =>
      measurableSet_mem_range.preimage (((hγ _ hUj).sub (hU0.const_smul r)).prodMk hW)
  have m3 : MeasurableSet {ω | 0 < gramDet (planeAt lab Pc.D (I.G.sec ω))} :=
    measurableSet_lt measurable_const (RelPlanes.continuous_gramDet.measurable.comp hW)
  have m4 : MeasurableSet {ω | 0 < gramDet (planeAt lab Pc.D (secAtJ I.G j ω))} :=
    measurableSet_lt measurable_const (RelPlanes.continuous_gramDet.measurable.comp hWj)
  have m5 : MeasurableSet (⋂ i : Fin (dw + 1), {ω | hatV lab Pc.D (DmL Pc.D lq hlq Bq)
      (secAtJ I.G j ω) ⬝ᵥ (planeAt lab Pc.D (secAtJ I.G j ω)).col i = 0}) :=
    MeasurableSet.iInter fun i => measurableSet_eq_fun
      (Sat8Depth.FlatLineIn.measurable_dot hUj (hcol i)) measurable_const
  have m6 : MeasurableSet {ω | hatV lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω) ∈ LinearMap.range
      (appendCols (planeAt lab Pc.D (I.G.sec ω)) (I.ptLift FI Fl k (I.G.sec ω))).mulVecLin} :=
    measurableSet_mem_range.preimage (hU0.prodMk hap)
  have m7 : MeasurableSet {ω | Sat11Mix.relQ
      (DmL Pc.D lq hlq Bq (lab (I.G.pr (secAtJ I.G j ω))))
      ((Pc.D (lab (I.G.pr (secAtJ I.G j ω)))).qc (secAtJ I.G j ω)) ≠ 0} :=
    (measurableSet_eq_fun hrel measurable_const).compl
  convert (((((m1.inter m2).inter m3).inter m4).inter m5).inter m6).inter m7 using 1
  ext ω
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨h1, ⟨r, hr, h2⟩, h3, h4, h5, h6, h7⟩
    refine ⟨⟨⟨⟨⟨⟨fun i => ?_, r, ?_, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    · have := h1 (Pi.single i 1)
      rwa [Matrix.mulVec_single_one] at this
    · rcases (abs_eq one_pos.le).1 hr with h | h <;> simp [h]
  · rintro ⟨⟨⟨⟨⟨⟨h1, r, hr, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    refine ⟨fun u => ?_, ⟨r, ?_, h2⟩, h3, h4, h5, h6, h7⟩
    · have e2 : planeAt lab Pc.D (secAtJ I.G j ω) *ᵥ u =
          ∑ i, u i • (planeAt lab Pc.D (secAtJ I.G j ω)).col i := by
        ext i
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [e2, map_sum]
      exact Submodule.sum_mem _ fun i _ => by
        rw [map_smul]; exact Submodule.smul_mem _ _ (h1 i)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with h | h <;> simp [h]

end Meas

/-! ## 4. The relations hold at almost every source and every visit -/

section Stage

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) {s ℓ : ℕ}

/-- `v̂` is a vector of the canonical lift `Ê_{ℓ+1}` modulo `W_ℓ` (tex 2457–2482: `e ∈ W_{ℓ+1}`,
`W_{ℓ+1} = span(y, S, Ê_{ℓ+1})`) -/
lemma hatU_mem_lift {η : Measure (unitAreaLocus A)} (hs : Module.finrank ℝ (I.relStab η) = s)
    {D : I.CoordData (s + ℓ) (I.G.V.r - s)} {dq' : ℕ} (Dq : CDQ.CoordDataQ D dq') {p : I.G.Mt}
    (hF : CentreFacts η D p)
    (he : D.e p ∈ LinearMap.range (I.WposF FI Fl η s (ℓ + 1) p).mulVecLin) :
    hatU Dq p ∈ LinearMap.range
      (appendCols (Mw D p) (I.ptLift FI Fl (ℓ + 1) p)).mulVecLin := by
  refine Submodule.smul_mem _ _ ?_
  have hW : LinearMap.range (Mw D p).mulVecLin ≤ LinearMap.range
      (appendCols (Mw D p) (I.ptLift FI Fl (ℓ + 1) p)).mulVecLin := by
    rintro _ ⟨u, rfl⟩
    refine ⟨Fin.append u 0, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, appendCols_mulVec]
    have e2 : (fun j => (Fin.append u (0 : Fin (ℓ + 1) → ℝ)) (Fin.natAdd (s + ℓ + 1) j)) = 0 := by
      funext j; simp
    rw [e2, Matrix.mulVec_zero, add_zero]
    congr 1
    funext j; simp
  rw [I.range_WposF FI Fl hs] at he
  refine (sup_le (hF.stab.trans hW) ?_) he
  rintro _ ⟨c, rfl⟩
  rw [Matrix.mulVecLin_apply, StratumInputs.relPl, snocCol_mulVec]
  refine Submodule.add_mem _ ⟨Fin.append 0 fun k => c k.castSucc, ?_⟩
    (Submodule.smul_mem _ _ (hW ⟨Pi.single 0 1, ?_⟩))
  · rw [Matrix.mulVecLin_apply, appendCols_mulVec]
    have e2 : (fun j => (Fin.append (0 : Fin (s + ℓ + 1) → ℝ) fun k : Fin (ℓ + 1) => c k.castSucc)
        (Fin.castAdd (ℓ + 1) j)) = 0 := by
      funext j; simp
    rw [e2, Matrix.mulVec_zero, zero_add]
    congr 1
    funext j; simp
  · rw [Matrix.mulVecLin_apply, Mw_mulVec]
    have e2 : (fun k : Fin (s + ℓ) => (Pi.single 0 1 : Fin (s + ℓ + 1) → ℝ) k.succ) = 0 := by
      funext j; simp [Fin.succ_ne_zero]
    rw [e2, Matrix.mulVec_zero, add_zero, Pi.single_eq_same, one_smul]

/-- **The relations of `LiftRel` hold** at almost every source with label in the stage set and at
every visit. Hypotheses: those of `Sat12Mix.ae_termVec`, and `hE` (D: `e ⟂ W` at the labels of the
visits; data with it exist). -/
theorem ae_liftRel (hdeck : I.G.DeckPermutesComponents)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : ∀ k hk, Measurable (Fl k hk))
    (hℓ : ℓ < (I.G.V.N - 2) / 2) (ν : Measure (unitAreaLocus A))
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : IsLabelling ν lab)
    (hL : StratumDisc2.LabelData ν lab)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (Pc : CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (hPc : Top38D.PosStageData FI Fl Kc Γm Γp (mixEarlier ν) lab s ℓ Pc.D)
    (hO : ∀ᵐ η ∂((mixEarlier ν).map lab), Module.finrank ℝ (I.relStab η) = s → OrthQ I η (Pc.D η))
    (hE : ∀ᵐ η ∂((mixEarlier ν).map lab), Module.finrank ℝ (I.relStab η) = s → OrthE I η (Pc.D η))
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hst : ∀ᵐ z ∂ν, lab z ∈ S → ∀ j : ℕ, MixStage FI Fl Kc Γm Γp (lab (SL2.aSL (-(j : ℝ)) • z))
      (Pc.D (lab (SL2.aSL (-(j : ℝ)) • z))))
    (hRν : ∀ᵐ z ∂(mixEarlier ν), ∀ᵐ x ∂(lab z), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcν : ∀ᵐ z ∂(mixEarlier ν), ∀ᵐ x ∂(lab z), ∀ p : I.G.Mt, I.G.pr p = x →
      I.G.comp p ∈ I.G.completeC)
    (hgν : ∀ᵐ x ∂ν, x ∈ I.G.good) :
    ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j : ℕ,
      LiftRel lab FI Fl Pc.D
        (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) (ℓ + 1) j ω := by
  -- the facts at the label of the earlier point of every visit
  have hall : ∀ j : ℕ, ∀ᵐ z ∂ν, ∀ η, η = lab (SL2.aSL (-(j : ℝ)) • z) →
      IsProbabilityMeasure η ∧
      (Module.finrank ℝ (I.relStab η) = s → PosDataQ FI Fl Kc Γm Γp s ℓ η (Pc.D η)) ∧
      (Module.finrank ℝ (I.relStab η) = s → OrthQ I η (Pc.D η) ∧ OrthE I η (Pc.D η)) ∧
      (∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) ∧
      (∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) := by
    intro j
    have hm : AEMeasurable (fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y) ν :=
      (continuous_const_smul _).measurable.aemeasurable
    have hD := ae_of_ae_map hlab.1.aemeasurable hPc
    have hO' := ae_of_ae_map hlab.1.aemeasurable (hO.and hE)
    filter_upwards [ae_of_ae_map hm (hlabE j).2, ae_of_ae_map hm (ae_mixEarlier_iff.1 hD j),
      ae_of_ae_map hm (ae_mixEarlier_iff.1 hO' j), ae_of_ae_map hm (ae_mixEarlier_iff.1 hRν j),
      ae_of_ae_map hm (ae_mixEarlier_iff.1 hcν j)] with z h1 h2 h3 h4 h5
    rintro η rfl
    exact ⟨h1.1, h2, fun h => ⟨h3.1 h, h3.2 h⟩, h4, h5⟩
  have hvis := ae_label_at_visit ν hlab hlabE
  have hvis' := ae_ae_of_bind ν lab hL.meas hL.bind hvis
  have hgν' := ae_ae_of_bind ν lab hL.meas hL.bind hgν
  rw [← ae_all_iff] at hall
  -- one visit
  suffices h : ∀ j : ℕ, ∀ᵐ ω ∂ν, lab ω ∈ S →
      LiftRel lab FI Fl Pc.D
        (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) (ℓ + 1) j ω by
    filter_upwards [ae_all_iff.2 h] with ω h1 h2 j using h1 j h2
  intro j
  have hBm : MeasurableSet {ω | lab ω ∈ S →
      LiftRel lab FI Fl Pc.D
        (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) (ℓ + 1) j ω} := by
    have h1 := (hL.meas hSm).compl.union
      (measurableSet_liftRel Pc (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq hL.meas FI Fl hFl
        (ℓ + 1) j)
    refine (congrArg MeasurableSet ?_).mp h1
    ext ω
    simp only [mem_union, mem_compl_iff, mem_preimage, mem_ofPred_eq]
    tauto
  suffices hz : ∀ᵐ z ∂ν, ∀ᵐ ω ∂(lab z), lab ω ∈ S →
      LiftRel lab FI Fl Pc.D
        (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) (ℓ + 1) j ω by
    have h1 : ν.bind lab {ω | lab ω ∈ S →
        LiftRel lab FI Fl Pc.D
        (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) (ℓ + 1) j ω}ᶜ = 0 := by
      rw [Measure.bind_apply hBm.compl hL.meas.aemeasurable]
      exact (lintegral_congr_ae (hz.mono fun z h => ae_iff.1 h)).trans lintegral_zero
    rw [← hL.bind] at h1
    exact ae_iff.2 h1
  filter_upwards [hall, hst, hvis, hvis', hgν', hL.atom] with z hf hst hvz hvx hgx hat
  by_cases hzS : lab z ∈ S
  swap
  · filter_upwards [hat] with x hx hxS
    exact absurd (hx ▸ hxS) hzS
  have h0e : lab (SL2.aSL (-((0 : ℕ) : ℝ)) • z) = lab z := by simp [SL2.aSL_zero]
  obtain ⟨p0, d0, o0, r0, c0⟩ := hf 0 (lab z) h0e.symm
  obtain ⟨pj, dj, oj, rj, cj⟩ := hf j _ rfl
  have hst0 := hst hzS 0
  rw [h0e] at hst0
  have hstj := hst hzS j
  set η := lab z with hη
  set η' := lab (SL2.aSL (-(j : ℝ)) • z) with hη'
  have heη : η' = η.map fun y => SL2.aSL (-(j : ℝ)) • y := hvz j
  have hs : Module.finrank ℝ (I.relStab η) = s := hst0.1.1.2
  have hs' : Module.finrank ℝ (I.relStab η') = s := hstj.1.1.2
  have hSS : I.relStab η' = I.relStab η := by rw [heη, FlagFlow.relStab_map_aSL I _ η]
  have hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p) :=
    I.ae_lift_of_ae η (r0.mono fun x hx p hp => hp ▸ hx.1)
  have hbase' : ∀ᵐ p ∂(I.G.lift η'), I.BaseGood FI Fl (I.G.pr p) :=
    I.ae_lift_of_ae η' (rj.mono fun x hx p hp => hp ▸ hx.1)
  have hcl' : ∀ᵐ p ∂(I.G.lift η'), I.G.comp p ∈ I.G.completeC := I.ae_lift_of_ae η' cj
  have hrel := ae_relQ_ne_zero Pc I7 GD Bq η
    ((ae_full_posQ FI Fl Kc Γm Γp hℓ hs (d0 hs) hbase).mono fun _ h _ => h) hst0.2
  have hrel' := ae_relQ_ne_zero Pc I7 GD Bq η'
    ((ae_full_posQ FI Fl Kc Γm Γp hℓ hs' (dj hs') hbase').mono fun _ h _ => h) hstj.2
  have hrelk := ae_all_iff.2 fun γ : I.G.Γ => I.ae_deck_of_ae η' γ⁻¹ ((hcl'.and hrel').and
    ((ae_centreFacts FI Fl Kc Γm Γp hℓ rj hs' (dj hs')).and (oj hs').2))
  have hrelk' : ∀ᵐ p ∂(I.G.lift η), ∀ γ : I.G.Γ,
      Sat11Mix.relQ (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η')
        ((Pc.D η').qc (γ⁻¹ • SL2.aSL (-(j : ℝ)) • p)) ≠ 0 ∧
      CentreFacts η' (Pc.D η') (γ⁻¹ • SL2.aSL (-(j : ℝ)) • p) ∧
      ∀ u, (Pc.D η').e (γ⁻¹ • SL2.aSL (-(j : ℝ)) • p) ⬝ᵥ
        (Mw (Pc.D η') (γ⁻¹ • SL2.aSL (-(j : ℝ)) • p) *ᵥ u) = 0 := by
    rw [heη, ae_lift_map_aSL_iff, ← heη] at hrelk
    exact hrelk.mono fun p hp γ => ⟨(hp γ).1.2 (hp γ).1.1, (hp γ).2.1, (hp γ).2.2⟩
  have hP := ae_vecTransport I7 GD FI Fl Kc Γm Γp hdeck hRd hgap (-(j : ℝ)) Pc Bq η η' heη r0 rj c0
    cj hℓ hs (d0 hs) (dj hs') hst0.1.2 hst0.2 hstj.2
  have hsup : ∀ᵐ x ∂η, x ∈ μ.support := hgx.mono fun x hx => hx.2
  have hcl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC := I.ae_lift_of_ae η c0
  have hlift : ∀ᵐ p ∂(I.G.lift η), CentreFacts η (Pc.D η) p ∧
      (Pc.D η).e p ∈ LinearMap.range (I.WposF FI Fl η s (ℓ + 1) p).mulVecLin := by
    filter_upwards [ae_centreFacts FI Fl Kc Γm Γp hℓ r0 hs (d0 hs), (d0 hs).2] with p h1 h2
    exact ⟨h1, h2.1.2.2.2.1⟩
  have hpt := ae_sec_of_ae_lift η hsup c0 ((hP.and hrelk').and ((hrel.and hcl).and hlift))
  filter_upwards [hpt, hgx, hsup, hat, hvx] with x ⟨⟨h1, h2⟩, ⟨h3, h3c⟩, h4, h5⟩ hxg hxs hxl hxv _
  have hgj : SL2.aSL (-(j : ℝ)) • x ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 hxg
  -- the earlier marked point is `γ_j a_{-j} s(x)`
  have hq : ((γret I.G j x)⁻¹)⁻¹ • SL2.aSL (-(j : ℝ)) • I.G.sec x = secAtJ I.G j x := by
    rw [inv_inv]; exact γret_smul I.G hxg j
  have h1' := h1 (γret I.G j x)⁻¹
  have h2' := h2 (γret I.G j x)⁻¹
  rw [hq] at h1' h2'
  obtain ⟨h2a, h2b, h2c⟩ := h2'
  have hl0 : lab (I.G.pr (I.G.sec x)) = η := by rw [I.G.pr_sec x hxs, hxl]
  have hlj : lab (I.G.pr (secAtJ I.G j x)) = η' := by
    rw [secAtJ, I.G.pr_sec _ hgj.2, hxv j, hxl, heη]
  have hu := VecTransport.unit_dir h1' (fun v hv => I.G.ρ_K _ v hv) hs hSS (d0 hs).1 (dj hs').1
    (o0 hs).1 (oj hs').1 h4 (h3 h3c) h2a
  have hpl := h1'.plane
  have e0 : planeAt lab Pc.D (I.G.sec x) = Mw (Pc.D η) (I.G.sec x) := by simp only [planeAt, hl0]
  have ej : planeAt lab Pc.D (secAtJ I.G j x) = Mw (Pc.D η') (secAtJ I.G j x) := by
    simp only [planeAt, hlj]
  have hv0 : hatV lab Pc.D (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) (I.G.sec x) =
      hatU (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η) (I.G.sec x) := by
    rw [hatV, hl0]
  have hvj : hatV lab Pc.D (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq)
      (secAtJ I.G j x) = hatU (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η')
        (secAtJ I.G j x) := by
    rw [hatV, hlj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e0, ej]; exact hpl
  · rw [e0, hv0, hvj]; exact hu
  · rw [e0]; exact (gramDet_pos_iff _).2 (Mw_injective _ h4.full)
  · rw [ej]; exact (gramDet_pos_iff _).2 (Mw_injective _ h2b.full)
  · intro i
    rw [ej, hvj, hatU, smul_dotProduct]
    have := h2c (Pi.single i 1)
    rw [Matrix.mulVec_single_one] at this
    rw [this, smul_zero]
  · rw [e0, hv0]; exact hatU_mem_lift FI Fl hs _ h4 h5
  · rw [hlj]; exact h2a

end Stage

/-! ## 5. The slopes are small at every late visit -/

/-- sets that almost every point leaves for good have small mass at every late time -/
lemma exists_late_of_ae {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsFiniteMeasure ρ]
    {B : ℕ → Set Ω} (hB : ∀ j, MeasurableSet (B j)) (h : ∀ᵐ ω ∂ρ, ∀ᶠ j in atTop, ω ∉ B j)
    {η : ℝ≥0∞} (hη : η ≠ 0) : ∃ j₁ : ℕ, ∀ j, j₁ ≤ j → ρ (B j) ≤ η := by
  set T : ℕ → Set Ω := fun j => ⋃ i ∈ Ici j, B i with hT
  have hTm : ∀ j, MeasurableSet (T j) := fun j =>
    MeasurableSet.biUnion (to_countable _) fun i _ => hB i
  have hanti : Antitone T := fun i j hij => biUnion_subset_biUnion_left (Ici_subset_Ici.2 hij)
  have h0 : ρ (⋂ j, T j) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h)
    intro hev
    obtain ⟨j, hj⟩ := eventually_atTop.1 hev
    obtain ⟨i, hi, hB'⟩ := mem_iUnion₂.1 (mem_iInter.1 hω j)
    exact hj i hi hB'
  have h1 := tendsto_measure_iInter_atTop (μ := ρ) (fun j => (hTm j).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [h0] at h1
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (h1.eventually (ge_mem_nhds (pos_iff_ne_zero.2 hη)))
  exact ⟨j₁, fun j hj => (measure_mono (subset_biUnion_of_mem (u := B) (mem_Ici.2 le_rfl))).trans
    (hj₁ j hj)⟩

/-- the slope bound of `EnlRet.hslope` from the length of `v̂` -/
lemma eucl_e_le_of_hatU {D : I.CoordData dw dq} {dq' : ℕ} (Dq : CDQ.CoordDataQ D dq') {p : I.G.Mt}
    (h0 : Sat11Mix.relQ Dq (D.qc p) ≠ 0) {δ : ℝ} (h : eucl (hatU Dq p) ≤ δ) :
    eucl (D.e p) ≤ δ * eucl (Sat11Mix.relQ Dq (D.qc p)) := by
  have h1 := Sat11Mix.eucl_unitS_smul h0
  have h2 := Sat11Mix.unitS_pos (Sat11Mix.relQ Dq (D.qc p))
  rw [Sat11Mix.eucl_smul, abs_of_pos h2] at h1
  rw [hatU, Sat11Mix.eucl_smul, abs_of_pos h2] at h
  refine le_of_mul_le_mul_left ?_ h2
  calc _ ≤ δ := h
    _ = δ * 1 := (mul_one _).symm
    _ = _ := by rw [← h1]; ring

section Late

variable {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}

lemma measurable_eucl' {n : ℕ} : Measurable (eucl : (Fin n → ℝ) → ℝ) := by
  unfold eucl
  exact (Real.continuous_sqrt.comp (continuous_id.dotProduct continuous_id)).measurable

/-- the slope bound of `Sat11Mix.EnlRet.hslope` at the visit `j` of the source `ω` -/
def SlopeLe (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (Dl : Lbl I → I.CoordData dw dq)
    {dq' : ℕ} (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (δ : ℝ) (j : ℕ) (ω : unitAreaLocus A) : Prop :=
  eucl ((Dl (lab (I.G.pr (secAtJ I.G j ω)))).e (secAtJ I.G j ω)) ≤
    δ * eucl (Sat11Mix.relQ (Dq (lab (I.G.pr (secAtJ I.G j ω))))
      ((Dl (lab (I.G.pr (secAtJ I.G j ω)))).qc (secAtJ I.G j ω)))

/-- **the slope tends to zero along the hits over a compact set**, at every source with the
relations of `LiftRel` and the backward contraction of the canonical lift -/
theorem LiftRel.eventually_slopeLe {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ}
    {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {k : ℕ} {ω : unitAreaLocus A}
    (h : ∀ j, LiftRel lab FI Fl Dl Dq k j ω) {Lc : Set I.G.Mt}
    (hd : ∀ u : Fin k → ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop, secAtJ I.G j ω ∈ Lc →
      eucl (I.G.ρ (γret I.G j ω) (I.ptLift FI Fl k (I.G.sec ω) *ᵥ u)) ≤ δ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, secAtJ I.G j ω ∈ Lc → SlopeLe lab Dl Dq δ j ω := by
  obtain ⟨u, hu⟩ := LiftRel.eucl_hatV_le h
  filter_upwards [hd u δ hδ] with j hj hL
  exact eucl_e_le_of_hatU _ (h j).nz ((hu j).trans (hj hL))

variable (Pc : CaseParam.PCoord I (Lbl I) dw dq)
  (lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ)
  (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
  (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ)

theorem measurableSet_slopeLe (hlab : Measurable lab) (δ : ℝ) (j : ℕ) :
    MeasurableSet {ω | SlopeLe lab Pc.D (DmL Pc.D lq hlq Bq) δ j ω} := by
  have hsj := measurable_secAtJ I.G j
  exact measurableSet_le
    (measurable_eucl'.comp ((measurable_eAt Pc hlab).comp hsj))
    ((measurable_eucl'.comp
      ((measurable_relAt Pc lq hlq Bq hlab).comp hsj)).const_mul δ)

/-- **the slopes at every late visit**: off mass at most `η`, every hit over the compact set `Lc` at
a visit `j ≥ j₁` has slope at most `δ` -/
theorem exists_late_slope (hlab : Measurable lab) (ν : Measure (unitAreaLocus A))
    [IsProbabilityMeasure ν] {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S) {k : ℕ}
    (hLR : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, LiftRel lab FI Fl Pc.D (DmL Pc.D lq hlq Bq) k j ω)
    {Lc : Set I.G.Mt} (hLc : MeasurableSet Lc)
    (hd : ∀ᵐ ω ∂ν, ∀ u : Fin k → ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop, secAtJ I.G j ω ∈ Lc →
      eucl (I.G.ρ (γret I.G j ω) (I.ptLift FI Fl k (I.G.sec ω) *ᵥ u)) ≤ δ)
    [Fact (ν (lab ⁻¹' S) ≠ 0)] {δ : ℝ} (hδ : 0 < δ) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ j₁ : ℕ, ∀ j, j₁ ≤ j → stageMeas ν lab S {ω | secAtJ I.G j ω ∈ Lc ∧
      ¬ SlopeLe lab Pc.D (DmL Pc.D lq hlq Bq) δ j ω} ≤ η := by
  refine exists_late_of_ae _ (fun j => (measurable_secAtJ I.G j hLc).inter
    (measurableSet_slopeLe Pc lq hlq Bq hlab δ j).compl) ?_ hη
  have h1 : ∀ᵐ ω ∂(ν.restrict (lab ⁻¹' S)), ∀ᶠ j : ℕ in atTop,
      ω ∉ {ω | secAtJ I.G j ω ∈ Lc} ∩ {ω | SlopeLe lab Pc.D (DmL Pc.D lq hlq Bq) δ j ω}ᶜ := by
    rw [ae_restrict_iff' (hlab hSm)]
    filter_upwards [hLR, hd] with ω h1 h2 hS
    filter_upwards [LiftRel.eventually_slopeLe (h1 hS) h2 hδ] with j hj hn
    exact hn.2 (hj hn.1)
  exact Measure.ae_smul_measure h1 _

end Late

end Sat13Com
end RationalBilliards
