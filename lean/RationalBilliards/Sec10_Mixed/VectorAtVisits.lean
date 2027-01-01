/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.EnlargedDisintegration
import RationalBilliards.Sec10_Mixed.EnlargedSectionVolume
import RationalBilliards.Sec10_Mixed.VectorTransport

/-!
# The mixed vector of the terminal label and its transport, source by source

Paper, tex 4140–4155, 4408–4416.

* `mixAt`, `planeAt`: the vector `v̂ + z₀` and the frame of `W` at a point of the cover, read at its
  own label;
* `TermVec j ω`: **the transport from the visit `j` to the time zero carries `v̂ + z₀` at the
  earlier point of `ω` to `±(v̂ + z₀)` at the terminal point `ω`, modulo `W` of the terminal
  point**, and `W` into `W`;
* `ae_termVec`: this holds at almost every source of the stage and every visit;
The consequence for the truncation at the terminal label is in `Sec10_Mixed/Transversality.lean`.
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

/-! ## 1. Membership in the range of a measurable matrix is measurable -/

section Range

variable {d n : ℕ}

/-- `v ∈ M ℝⁿ` is a Borel condition on `(v, M)`: a countable union of closed sets -/
theorem measurableSet_mem_range :
    MeasurableSet {x : (Fin d → ℝ) × Matrix (Fin d) (Fin n) ℝ |
      x.1 ∈ LinearMap.range x.2.mulVecLin} := by
  have e : {x : (Fin d → ℝ) × Matrix (Fin d) (Fin n) ℝ | x.1 ∈ LinearMap.range x.2.mulVecLin} =
      ⋃ k : ℕ, Prod.snd '' {y : Metric.closedBall (0 : Fin n → ℝ) k ×
        ((Fin d → ℝ) × Matrix (Fin d) (Fin n) ℝ) | y.2.2 *ᵥ (y.1 : Fin n → ℝ) = y.2.1} := by
    ext ⟨v, M⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, Prod.exists, LinearMap.mem_range]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨k, hk⟩ := exists_nat_ge ‖u‖
      exact ⟨k, ⟨u, by simpa using hk⟩, v, M, hu, rfl⟩
    · rintro ⟨k, u, v', M', h, h'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      exact ⟨u, h⟩
  rw [e]
  refine MeasurableSet.iUnion fun k => IsClosed.measurableSet ?_
  have : CompactSpace (Metric.closedBall (0 : Fin n → ℝ) k) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine isClosedMap_snd_of_compactSpace _ (isClosed_eq ?_ (by fun_prop))
  exact (continuous_snd.comp continuous_snd).matrix_mulVec (continuous_subtypeVal.comp
    continuous_fst)

end Range

/-! ## 2. The section of a label -/

/-- **A property of almost every point of the counting lift holds at the marked point `s(x)` of
almost every point `x`** (tex 2189–2192: "Measures are lifted by counting sheets") -/
theorem ae_sec_of_ae_lift (η : Measure (unitAreaLocus A))
    (hsup : ∀ᵐ x ∂η, x ∈ μ.support)
    (hc : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) {P : I.G.Mt → Prop}
    (h : ∀ᵐ p ∂(I.G.lift η), P p) : ∀ᵐ x ∂η, P (I.G.sec x) := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  set H : Set (unitAreaLocus A) := μ.support ∩ I.G.sec ⁻¹' (I.G.comp ⁻¹' I.G.completeC) with hH
  have hHm : MeasurableSet H := (Measure.isClosed_support (μ := μ)).measurableSet.inter
    (I.G.sec_meas (I.G.measurable_comp I.G.measurableSet_completeC))
  have h1 : (η.restrict H) (I.G.sec ⁻¹' N) = 0 := by
    refine le_antisymm ((map_section_le I.G η I.G.sec_meas hHm (fun x hx => I.G.pr_sec x hx.1)
      (fun x hx => hx.2) hNm).trans ?_) zero_le
    exact (Measure.restrict_apply_le _ _).trans hN0.le
  have h2 : ∀ᵐ x ∂(η.restrict H), I.G.sec x ∉ N := measure_eq_zero_iff_ae_notMem.1 h1
  rw [ae_restrict_iff' hHm] at h2
  filter_upwards [h2, hsup, hc] with x h3 h4 h5
  by_contra hn
  exact h3 ⟨h4, h5 _ (I.G.pr_sec x h4)⟩ (hNsub hn)

/-! ## 3. The vector and the plane of a point -/

section At

variable (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (Pc : CaseParam.PCoord I (Lbl I) dw dq)
  (lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ)
  (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
  (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ)

/-- **the mixed vector and `z₀` are transported with one sign** (tex 4452): `T(v̂ + z₀)` is
`r (v̂ + z₀)` modulo `W` and `z₀' = r z₀` with the same `r = ±1` -/
theorem VecTransport.unit_both {s ℓ dq' dq'' : ℕ} {η η' : Measure (unitAreaLocus A)}
    {D D' : I.CoordData (s + ℓ) (I.G.V.r - s)} {Dq : CDQ.CoordDataQ D dq'}
    {Dq' : CDQ.CoordDataQ D' dq''} {T : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)}
    {p q : I.G.Mt} (H : VecTransport Dq Dq' T p q) (hTK : ∀ v ∈ I.G.V.K, T v = v)
    (hs : Module.finrank ℝ (I.relStab η) = s) (hSS : I.relStab η' = I.relStab η)
    (hQ : QFrame I η D.ιQ) (hQ' : QFrame I η' D'.ιQ) (hO : OrthQ I η D) (hO' : OrthQ I η' D')
    (hF : CentreFacts η D p) (h0 : Sat11Mix.relQ Dq (D.qc p) ≠ 0)
    (h0' : Sat11Mix.relQ Dq' (D'.qc q) ≠ 0) :
    ∃ r : ℝ, |r| = 1 ∧ T (Sat11Mix.mixU Dq' q) - r • Sat11Mix.mixU Dq p ∈
      LinearMap.range (Mw D p).mulVecLin ∧
      Sat11Mix.unitS (Sat11Mix.relQ Dq' (D'.qc q)) • Sat11Mix.relQ Dq' (D'.qc q) =
        r • Sat11Mix.unitS (Sat11Mix.relQ Dq (D.qc p)) • Sat11Mix.relQ Dq (D.qc p) := by
  obtain ⟨r₁, hr₁, h1⟩ := H.unit hTK hs hSS hQ hQ' hO hO' hF h0 h0'
  obtain ⟨r₂, hr₂, h2⟩ := H.unit_rel hTK hs hSS hQ hQ' hO hO' hF h0 h0'
  obtain ⟨b, hb⟩ := H.dir
  suffices h : r₂ = r₁ by subst h; exact ⟨r₂, hr₂, h1, h2⟩
  set u := Sat11Mix.unitS (Sat11Mix.relQ Dq (D.qc p)) with hu
  set u' := Sat11Mix.unitS (Sat11Mix.relQ Dq' (D'.qc q)) with hu'
  have hz' : u' • Sat11Mix.relQ Dq' (D'.qc q) ∈ I.G.V.K := I.G.V.K.smul_mem _ (hQ'.1 _)
  have h3 : (u' * b - r₁ * u) • D.e p + (r₂ - r₁) • (u • Sat11Mix.relQ Dq (D.qc p)) ∈
      LinearMap.range (Mw D p).mulVecLin := by
    have e : (u' * b - r₁ * u) • D.e p + (r₂ - r₁) • (u • Sat11Mix.relQ Dq (D.qc p)) =
        (T (Sat11Mix.mixU Dq' q) - r₁ • Sat11Mix.mixU Dq p) - u' • (T (D'.e q) - b • D.e p) := by
      rw [Sat11Mix.mixU_eq, Sat11Mix.mixU_eq, map_add, map_smul, hTK _ hz', h2]
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hu, ← hu']
      ring
    rw [e]
    exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ hb)
  obtain ⟨w, hw⟩ := h3
  have hw' : Mw D p *ᵥ w = (u' * b - r₁ * u) • D.e p +
      (r₂ - r₁) • (u • Sat11Mix.relQ Dq (D.qc p)) := hw
  have hr : (r₂ - r₁) • (u • Sat11Mix.relQ Dq (D.qc p)) =
      D.ιQ *ᵥ ((r₂ - r₁) • (u • Dq.lq (D.qc p))) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul]; rfl
  have h4 : D.Z p *ᵥ cz (u' * b - r₁ * u) ((r₂ - r₁) • (u • Dq.lq (D.qc p))) 0 =
      D.Z p *ᵥ cz 0 0 w := by
    rw [Z_cz, Z_cz, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_smul, hw', hr]; abel
  have h5 := congrArg (D.Lm p *ᵥ ·) h4
  simp only [D.Lm_Z_mulVec hF.full] at h5
  have h6 := (cz_injective h5).2.1
  rw [h6, Matrix.mulVec_zero] at hr
  rcases smul_eq_zero.1 hr with h | h
  · linarith
  · exact absurd ((smul_eq_zero.1 h).resolve_left (Sat11Mix.unitS_pos _).ne') h0

/-- the vector `v̂ + z₀` at a point of the cover, read at the label of the point (tex 4110–4115) -/
noncomputable def mixAt (Dl : Lbl I → I.CoordData dw dq) {dq' : ℕ}
    (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (q : I.G.Mt) : Fin I.G.V.dV → ℝ :=
  Sat11Mix.mixU (Dq (lab (I.G.pr q))) q

lemma mixAt_of_lab {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ}
    (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') {q : I.G.Mt} {η : Lbl I} (h : lab (I.G.pr q) = η) :
    mixAt lab Dl Dq q = Sat11Mix.mixU (Dq η) q := by subst h; rfl

/-- **the unit vector `z₀` at a point of the cover**, read at the label of the point (tex
4110–4111): the `Q`-part of the mixed line divided by its length -/
noncomputable def zAt (Dl : Lbl I → I.CoordData dw dq) {dq' : ℕ}
    (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (q : I.G.Mt) : Fin I.G.V.dV → ℝ :=
  Sat11Mix.unitS (Sat11Mix.relQ (Dq (lab (I.G.pr q))) ((Dl (lab (I.G.pr q))).qc q)) •
    Sat11Mix.relQ (Dq (lab (I.G.pr q))) ((Dl (lab (I.G.pr q))).qc q)

lemma zAt_of_lab {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ}
    (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') {q : I.G.Mt} {η : Lbl I} (h : lab (I.G.pr q) = η) :
    zAt lab Dl Dq q = Sat11Mix.unitS (Sat11Mix.relQ (Dq η) ((Dl η).qc q)) •
      Sat11Mix.relQ (Dq η) ((Dl η).qc q) := by subst h; rfl

/-- the frame `(y, A)` of `W = span(y, Ê_ℓ, S)` at a point, read at the label of the point -/
noncomputable def planeAt (Dl : Lbl I → I.CoordData dw dq) (q : I.G.Mt) :
    Matrix (Fin I.G.V.dV) (Fin (dw + 1)) ℝ :=
  Mw (Dl (lab (I.G.pr q))) q

variable {lab}

theorem measurable_mixAt (hlab : Measurable lab) :
    Measurable (mixAt lab Pc.D (DmL Pc.D lq hlq Bq)) := by
  have hη : Measurable fun q : I.G.Mt => lab (I.G.pr q) := hlab.comp I.G.pr_cont.measurable
  have hq : Measurable fun q : I.G.Mt => (lab (I.G.pr q), q) := hη.prodMk measurable_id
  have h2 : Measurable fun q : I.G.Mt => (Pc.D (lab (I.G.pr q))).ιQ *ᵥ
      lq (lab (I.G.pr q)) ((Pc.D (lab (I.G.pr q))).qc q) :=
    CoordData.measurable_mulVec_gen (Pc.measurable_ιQ.comp hη)
      (hlq.comp (hη.prodMk (Pc.measurable_qcP.comp hq)))
  exact (Sat11Mix.measurable_unitS.comp h2).smul ((Pc.measurable_e.comp hq).add h2)

theorem measurable_zAt (hlab : Measurable lab) :
    Measurable (zAt lab Pc.D (DmL Pc.D lq hlq Bq)) := by
  have hη : Measurable fun q : I.G.Mt => lab (I.G.pr q) := hlab.comp I.G.pr_cont.measurable
  have hq : Measurable fun q : I.G.Mt => (lab (I.G.pr q), q) := hη.prodMk measurable_id
  have h2 : Measurable fun q : I.G.Mt => (Pc.D (lab (I.G.pr q))).ιQ *ᵥ
      lq (lab (I.G.pr q)) ((Pc.D (lab (I.G.pr q))).qc q) :=
    CoordData.measurable_mulVec_gen (Pc.measurable_ιQ.comp hη)
      (hlq.comp (hη.prodMk (Pc.measurable_qcP.comp hq)))
  exact (Sat11Mix.measurable_unitS.comp h2).smul h2

theorem measurable_planeAt (hlab : Measurable lab) : Measurable (planeAt (I := I) lab Pc.D) := by
  have hη : Measurable fun q : I.G.Mt => lab (I.G.pr q) := hlab.comp I.G.pr_cont.measurable
  have hq : Measurable fun q : I.G.Mt => (lab (I.G.pr q), q) := hη.prodMk measurable_id
  refine Measurable.of_eval_matrix _ fun i k => ?_
  refine Fin.cases ?_ (fun k => ?_) k
  · exact (measurable_pi_apply i).comp (measurable_snd.comp I.G.dev_cont.measurable)
  · exact (Pc.measurable_A.comp hq).eval_matrix

variable (lab)

/-- **The mixed vector at the source `ω` from the visit `j` to the time zero** (tex 4408–4412: "the
last vector maps to the terminal mixed vector modulo `T Ê_ℓ`"): the transport `T = ρ(γ_j)⁻¹` of `ω`
carries the plane `W` of the earlier point into `W` of the terminal point, and `v̂ + z₀` to
`±(v̂ + z₀)` modulo it.  A theorem at almost every source (`ae_termVec`), not an input. -/
structure TermVec (Dl : Lbl I → I.CoordData dw dq) {dq' : ℕ}
    (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (j : ℕ) (ω : unitAreaLocus A) : Prop where
  plane : ∀ u, I.G.ρ (γret I.G j ω)⁻¹ (planeAt lab Dl (secAtJ I.G j ω) *ᵥ u) ∈
    LinearMap.range (planeAt lab Dl (I.G.sec ω)).mulVecLin
  /-- the mixed vector goes to `±` that of the terminal point modulo `W`, and with the same sign
  the unit vector `z₀` of the earlier point is `±` that of the terminal point ("`A` fixes `z₀` and
  carries the actual mixed vector to its next representative", tex 4452) -/
  both : ∃ r : ℝ, |r| = 1 ∧ I.G.ρ (γret I.G j ω)⁻¹ (mixAt lab Dl Dq (secAtJ I.G j ω)) -
    r • mixAt lab Dl Dq (I.G.sec ω) ∈
      LinearMap.range (planeAt lab Dl (I.G.sec ω)).mulVecLin ∧
    zAt lab Dl Dq (secAtJ I.G j ω) = r • zAt lab Dl Dq (I.G.sec ω)

variable {lab} in
theorem TermVec.vec {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ}
    {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {j : ℕ} {ω : unitAreaLocus A}
    (h : TermVec lab Dl Dq j ω) :
    ∃ r : ℝ, |r| = 1 ∧ I.G.ρ (γret I.G j ω)⁻¹ (mixAt lab Dl Dq (secAtJ I.G j ω)) -
      r • mixAt lab Dl Dq (I.G.sec ω) ∈ LinearMap.range (planeAt lab Dl (I.G.sec ω)).mulVecLin :=
  let ⟨r, h1, h2, _⟩ := h.both; ⟨r, h1, h2⟩

variable {lab} in
/-- "`A` fixes `z₀`" (tex 4452): the unit vector `z₀` of the earlier point is `±` that of the
terminal point -/
theorem TermVec.rel {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ}
    {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {j : ℕ} {ω : unitAreaLocus A}
    (h : TermVec lab Dl Dq j ω) :
    ∃ r : ℝ, |r| = 1 ∧ zAt lab Dl Dq (secAtJ I.G j ω) = r • zAt lab Dl Dq (I.G.sec ω) :=
  let ⟨r, h1, _, h2⟩ := h.both; ⟨r, h1, h2⟩

variable {lab}

theorem measurableSet_termVec (hlab : Measurable lab) (j : ℕ) :
    MeasurableSet {ω | TermVec lab Pc.D (DmL Pc.D lq hlq Bq) j ω} := by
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
  have hU := measurable_mixAt Pc lq hlq Bq hlab
  have hW : Measurable fun ω => planeAt lab Pc.D (I.G.sec ω) := hP.comp I.G.sec_meas
  have hz := measurable_zAt (I := I) Pc lq hlq Bq hlab
  have e : {ω | TermVec lab Pc.D (DmL Pc.D lq hlq Bq) j ω} =
      (⋂ k : Fin (dw + 1), {ω | I.G.ρ (γret I.G j ω)⁻¹
        ((planeAt lab Pc.D (secAtJ I.G j ω)).col k) ∈
          LinearMap.range (planeAt lab Pc.D (I.G.sec ω)).mulVecLin}) ∩
      (⋃ r ∈ ({1, -1} : Finset ℝ), {ω | I.G.ρ (γret I.G j ω)⁻¹
        (mixAt lab Pc.D (DmL Pc.D lq hlq Bq) (secAtJ I.G j ω)) -
          r • mixAt lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω) ∈
          LinearMap.range (planeAt lab Pc.D (I.G.sec ω)).mulVecLin} ∩
        {ω | zAt lab Pc.D (DmL Pc.D lq hlq Bq) (secAtJ I.G j ω) =
        r • zAt lab Pc.D (DmL Pc.D lq hlq Bq) (I.G.sec ω)}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨h1, r, hr, h2, h3⟩
      refine ⟨fun k => ?_, r, ?_, h2, h3⟩
      · have := h1 (Pi.single k 1)
        rwa [Matrix.mulVec_single_one] at this
      · rcases (abs_eq one_pos.le).1 hr with h | h <;> simp [h]
    · rintro ⟨h1, r, hr, h2, h3⟩
      refine ⟨fun u => ?_, r, ?_, h2, h3⟩
      · have e2 : planeAt lab Pc.D (secAtJ I.G j ω) *ᵥ u =
            ∑ k, u k • (planeAt lab Pc.D (secAtJ I.G j ω)).col k := by
          ext i
          simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
        rw [e2, map_sum]
        exact Submodule.sum_mem _ fun k _ => by
          rw [map_smul]; exact Submodule.smul_mem _ _ (h1 k)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with h | h <;> simp [h]
  rw [e]
  refine (MeasurableSet.iInter fun k => ?_).inter
    (Finset.measurableSet_biUnion _ fun r _ => MeasurableSet.inter ?_
      (measurableSet_eq_fun (hz.comp hsj) ((hz.comp I.G.sec_meas).const_smul r)))
  · refine measurableSet_mem_range.preimage ((hγ _ ?_).prodMk hW)
    exact measurable_pi_iff.2 fun i => (hP.comp hsj).eval_matrix
  · exact measurableSet_mem_range.preimage
      (((hγ _ (hU.comp hsj)).sub ((hU.comp I.G.sec_meas).const_smul r)).prodMk hW)

end At

/-! ## 4. The transport holds at almost every source and every visit -/

section Stage

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) {s ℓ : ℕ}

/-- **The mixed vector is transported to that of the terminal point** (tex 2609–2610, 4111–4117,
4408–4412): for almost every source `ω` whose label is in the stage set `S`, and at every visit
`j`. Hypotheses: `I7, GD, hdeck, hRd` (G); `hgap` (Theorem 5.1); `hlab, hL, hlabE` (D: labellings);
`hPc` (D: coordinate data at the labels of every visit; they exist); `hO` (D: `Q = K ⊖ S`, tex
4103, for these data); `hS', hst` (D: the stage set, at the labels of every visit,
`Sat10Mix.secVolE_stage`); `hRν, hcν, hgν` (the almost sure statements of Section 7 at the labels
of the earlier laws). -/
theorem ae_termVec (hdeck : I.G.DeckPermutesComponents)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hℓ : ℓ < (I.G.V.N - 2) / 2) (ν : Measure (unitAreaLocus A))
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : IsLabelling ν lab)
    (hL : StratumDisc2.LabelData ν lab)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (Pc : CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (hPc : Top38D.PosStageData FI Fl Kc Γm Γp (mixEarlier ν) lab s ℓ Pc.D)
    (hO : ∀ᵐ η ∂((mixEarlier ν).map lab), Module.finrank ℝ (I.relStab η) = s → OrthQ I η (Pc.D η))
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hst : ∀ᵐ z ∂ν, lab z ∈ S → ∀ j : ℕ, MixStage FI Fl Kc Γm Γp (lab (SL2.aSL (-(j : ℝ)) • z))
      (Pc.D (lab (SL2.aSL (-(j : ℝ)) • z))))
    (hRν : ∀ᵐ z ∂(mixEarlier ν), ∀ᵐ x ∂(lab z), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcν : ∀ᵐ z ∂(mixEarlier ν), ∀ᵐ x ∂(lab z), ∀ p : I.G.Mt, I.G.pr p = x →
      I.G.comp p ∈ I.G.completeC)
    (hgν : ∀ᵐ x ∂ν, x ∈ I.G.good) :
    ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j : ℕ,
      TermVec lab Pc.D
        (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) j ω := by
  -- the facts at the label of the earlier point of every visit
  have hall : ∀ j : ℕ, ∀ᵐ z ∂ν, ∀ η, η = lab (SL2.aSL (-(j : ℝ)) • z) →
      IsProbabilityMeasure η ∧
      (Module.finrank ℝ (I.relStab η) = s → PosDataQ FI Fl Kc Γm Γp s ℓ η (Pc.D η)) ∧
      (Module.finrank ℝ (I.relStab η) = s → OrthQ I η (Pc.D η)) ∧
      (∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) ∧
      (∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) := by
    intro j
    have hm : AEMeasurable (fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y) ν :=
      (continuous_const_smul _).measurable.aemeasurable
    have hD := ae_of_ae_map hlab.1.aemeasurable hPc
    have hO' := ae_of_ae_map hlab.1.aemeasurable hO
    filter_upwards [ae_of_ae_map hm (hlabE j).2, ae_of_ae_map hm (ae_mixEarlier_iff.1 hD j),
      ae_of_ae_map hm (ae_mixEarlier_iff.1 hO' j), ae_of_ae_map hm (ae_mixEarlier_iff.1 hRν j),
      ae_of_ae_map hm (ae_mixEarlier_iff.1 hcν j)] with z h1 h2 h3 h4 h5
    rintro η rfl
    exact ⟨h1.1, h2, h3, h4, h5⟩
  have hvis := ae_label_at_visit ν hlab hlabE
  have hvis' := ae_ae_of_bind ν lab hL.meas hL.bind hvis
  have hgν' := ae_ae_of_bind ν lab hL.meas hL.bind hgν
  rw [← ae_all_iff] at hall
  -- one visit
  suffices h : ∀ j : ℕ, ∀ᵐ ω ∂ν, lab ω ∈ S →
      TermVec lab Pc.D
        (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) j ω by
    filter_upwards [ae_all_iff.2 h] with ω h1 h2 j using h1 j h2
  intro j
  have hBm : MeasurableSet {ω | lab ω ∈ S →
      TermVec lab Pc.D
        (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) j ω} := by
    have h1 := (hL.meas hSm).compl.union
      (measurableSet_termVec Pc (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq hL.meas j)
    refine (congrArg MeasurableSet ?_).mp h1
    ext ω
    simp only [mem_union, mem_compl_iff, mem_preimage, mem_ofPred_eq]
    tauto
  suffices hz : ∀ᵐ z ∂ν, ∀ᵐ ω ∂(lab z), lab ω ∈ S →
      TermVec lab Pc.D
        (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) j ω by
    have h1 : ν.bind lab {ω | lab ω ∈ S →
        TermVec lab Pc.D
        (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) j ω}ᶜ = 0 := by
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
  have hrelk := ae_all_iff.2 fun γ : I.G.Γ => I.ae_deck_of_ae η' γ⁻¹ (hcl'.and hrel')
  have hrelk' : ∀ᵐ p ∂(I.G.lift η), ∀ γ : I.G.Γ,
      Sat11Mix.relQ (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η')
        ((Pc.D η').qc (γ⁻¹ • SL2.aSL (-(j : ℝ)) • p)) ≠ 0 := by
    rw [heη, ae_lift_map_aSL_iff, ← heη] at hrelk
    exact hrelk.mono fun p hp γ => (hp γ).2 (hp γ).1
  have hP := ae_vecTransport I7 GD FI Fl Kc Γm Γp hdeck hRd hgap (-(j : ℝ)) Pc Bq η η' heη r0 rj c0
    cj hℓ hs (d0 hs) (dj hs') hst0.1.2 hst0.2 hstj.2
  have hsup : ∀ᵐ x ∂η, x ∈ μ.support := hgx.mono fun x hx => hx.2
  have hcl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC := I.ae_lift_of_ae η c0
  have hpt := ae_sec_of_ae_lift η hsup c0 ((hP.and hrelk').and ((hrel.and hcl).and
    (ae_centreFacts FI Fl Kc Γm Γp hℓ r0 hs (d0 hs))))
  filter_upwards [hpt, hgx, hsup, hat, hvx] with x ⟨⟨h1, h2⟩, ⟨h3, h3c⟩, h4⟩ hxg hxs hxl hxv _
  have hgj : SL2.aSL (-(j : ℝ)) • x ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 hxg
  -- the earlier marked point is `γ_j a_{-j} s(x)`
  have hq : ((γret I.G j x)⁻¹)⁻¹ • SL2.aSL (-(j : ℝ)) • I.G.sec x = secAtJ I.G j x := by
    have e1 := I.G.deckElt_spec (SL2.aSL (j : ℝ)) hgj
    have e2 : SL2.aSL (j : ℝ) • SL2.aSL (-(j : ℝ)) • x = x := by
      rw [smul_aSL_aSL, add_neg_cancel, SL2.aSL_zero, one_smul]
    rw [e2] at e1
    have e3 : γret I.G j x • I.G.sec x = SL2.aSL (j : ℝ) • secAtJ I.G j x := e1
    rw [inv_inv, I.G.deck_comm, e3, ← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero,
      one_smul]
  have h1' := h1 (γret I.G j x)⁻¹
  have h2' := h2 (γret I.G j x)⁻¹
  rw [hq] at h1' h2'
  have hl0 : lab (I.G.pr (I.G.sec x)) = η := by rw [I.G.pr_sec x hxs, hxl]
  have hlj : lab (I.G.pr (secAtJ I.G j x)) = η' := by
    rw [secAtJ, I.G.pr_sec _ hgj.2, hxv j, hxl, heη]
  have hu := h1'.unit_both (fun v hv => I.G.ρ_K _ v hv) hs hSS (d0 hs).1 (dj hs').1 (o0 hs) (oj hs')
    h4 (h3 h3c) h2'
  have hpl := h1'.plane
  refine ⟨?_, ?_⟩
  · intro u
    simp only [planeAt, hl0, hlj]
    exact hpl u
  · obtain ⟨r, hr, hv, hzz⟩ := hu
    refine ⟨r, hr, ?_, ?_⟩
    · rw [mixAt_of_lab lab _ hl0, mixAt_of_lab lab _ hlj]
      simp only [planeAt, hl0]
      exact hv
    · rw [zAt_of_lab lab _ hl0, zAt_of_lab lab _ hlj]
      exact hzz

end Stage

end Sat12Mix
end RationalBilliards
