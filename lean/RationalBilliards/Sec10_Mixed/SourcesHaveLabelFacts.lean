/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PairSetting

/-!
# Almost every source of the mixed stage has the facts of the labels

At every point of the conull set of Lemma 5.7 the stage plane read in the component is
`S(η) + ℝy + Ê_ℓ` (`gWpos_eq_comap_of_good`, tex 2466–2482); `S` and `z₀` at a source are those of
its label (`ae_zz_source`); almost every source has these properties at every visit
(`ae_srcGoodF`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix

namespace RationalBilliards
namespace Sat14Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Centered Units2 CaseQFree CaseMeas
  CoordData Sat10Mix GeomCoords MixedCoset StageCodingV3 Sat10Inc StratumCharts Sat8Rel Sat12Mix
  StratumDisc2 MeasFrames

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) {s ℓ : ℕ}

/-- **The stage plane at a point of the conull set** (tex 2466–2482 with Lemma 5.7): for every label
`η`, `W_ℓ(η)` read in the component of `q` is `ι⁻¹(S(η) ⊔ (ℝ y + Ê_ℓ)(q))` -/
theorem gWpos_eq_comap_of_good (hRdc : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) (η : Measure (unitAreaLocus A)) {q : I.G.Mt}
    (hc : I.G.comp q ∈ I.G.completeC)
    (hq : I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) (I.G.pr q)) :
    I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η (I.G.comp q) =
      (I.relStab η ⊔ LinearMap.range (I.relPl FI Fl ℓ q).mulVecLin).comap
        (I.G.secι (I.G.comp q)) := by
  have hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p' := fun p p' h h' hpp =>
    hRdc 0 p p' h h' (by rw [neg_zero, SL2.aSL_zero, one_smul]; exact hpp.symm)
  set R := I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) with hRd
  obtain ⟨w, hw⟩ := I.G.surj_Φ _ hc q rfl
  have hg : R ((I.genI R).basePt (I.G.comp q)) := by
    rw [genI_basePt]
    exact I.G.rdPt_spec ⟨w, by rw [hw]; exact hq⟩
  have h1 : I.Good57 FI Fl Kc Γm Γp (I.rdC R (I.G.comp q)) := hg.2 _ (by rw [genI_basePt]; rfl)
  rw [← I.range_relPl_eq_of_good hR hgap hℓ h1 (hq.2 q rfl) (I.G.comp_Φ _ hc _),
    ← I.map_gWpos_eq FI Fl _ hc hg.1 η hℓ,
    Submodule.comap_map_eq_of_injective (I.G.sec_spec hc).1]

/-- **the canonical flag is isotropic** below the middle dimension (tex 1698–1731), at a good base
point -/
theorem canon_iso {x : unitAreaLocus A} (hx : I.BaseGood FI Fl x) {k : ℕ}
    (hk : k ≤ (I.G.V.N - 2) / 2) (u v : Fin k → ℝ) :
    (I.canonFrames FI Fl k x *ᵥ u) ⬝ᵥ (I.G.V.Jb *ᵥ (I.canonFrames FI Fl k x *ᵥ v)) = 0 := by
  obtain ⟨-, hnest, hperp⟩ := hx
  have hn : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have top : ∀ u v, (I.canonFrames FI Fl ((I.G.V.N - 2) / 2) x *ᵥ u) ⬝ᵥ
      (I.G.V.Jb *ᵥ (I.canonFrames FI Fl ((I.G.V.N - 2) / 2) x *ᵥ v)) = 0 := by
    obtain ⟨j, hj⟩ := I.even_dimB
    have e : I.G.V.N - 2 - (I.G.V.N - 2) / 2 = (I.G.V.N - 2) / 2 := by omega
    have h1 := Cover.FlatBundle.perpB_orth FI ((I.G.V.N - 2) / 2) hn
      (Fl ((I.G.V.N - 2) / 2) hn (Cover.FlatBundle.τB FI x))
    rw [hperp] at h1
    have hQ : (Cover.FlatBundle.frS FI _ (Fl _ hn (Cover.FlatBundle.τB FI x)).1).transpose *
        I.G.V.Jb * Cover.FlatBundle.frS FI _ (Fl _ hn (Cover.FlatBundle.τB FI x)).1 = 0 := by
      have key : ∀ {k₁ : ℕ} (_ : k₁ = (I.G.V.N - 2) / 2) (h₁ : k₁ ≤ I.G.V.N - 2),
          (Cover.FlatBundle.frS FI k₁ (Fl k₁ h₁ (Cover.FlatBundle.τB FI x)).1).transpose *
            I.G.V.Jb * Cover.FlatBundle.frS FI _ (Fl _ hn (Cover.FlatBundle.τB FI x)).1 = 0 →
          (Cover.FlatBundle.frS FI _ (Fl _ hn (Cover.FlatBundle.τB FI x)).1).transpose *
            I.G.V.Jb * Cover.FlatBundle.frS FI _ (Fl _ hn (Cover.FlatBundle.τB FI x)).1 = 0 := by
        rintro k₁ rfl h₁ h; exact h
      exact key e (Nat.sub_le _ _) h1
    have hP : I.canonFrames FI Fl ((I.G.V.N - 2) / 2) x =
        (Cover.FlatBundle.orthB FI x).transpose *
          Cover.FlatBundle.frS FI ((I.G.V.N - 2) / 2)
            (Fl ((I.G.V.N - 2) / 2) hn (Cover.FlatBundle.τB FI x)).1 := by
      simp only [canonFrames, hn, ↓reduceDIte]
      rfl
    have h2 : (I.canonFrames FI Fl ((I.G.V.N - 2) / 2) x).transpose * I.G.V.Jb *
        I.canonFrames FI Fl ((I.G.V.N - 2) / 2) x = 0 := by
      rw [hP, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc (Cover.FlatBundle.frS FI _ (Fl _ hn (Cover.FlatBundle.τB FI x)).1).transpose *
            Cover.FlatBundle.orthB FI x * I.G.V.Jb * ((Cover.FlatBundle.orthB FI x).transpose *
              Cover.FlatBundle.frS FI _ (Fl _ hn (Cover.FlatBundle.τB FI x)).1)
          = (Cover.FlatBundle.frS FI _ (Fl _ hn (Cover.FlatBundle.τB FI x)).1).transpose *
              (Cover.FlatBundle.orthB FI x * I.G.V.Jb * (Cover.FlatBundle.orthB FI x).transpose) *
              Cover.FlatBundle.frS FI _ (Fl _ hn (Cover.FlatBundle.τB FI x)).1 := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [I.orthB_Jb FI x, hQ]
    intro u v
    have h3 : (I.canonFrames FI Fl ((I.G.V.N - 2) / 2) x *ᵥ u) ⬝ᵥ
        (I.G.V.Jb *ᵥ (I.canonFrames FI Fl ((I.G.V.N - 2) / 2) x *ᵥ v)) =
        u ⬝ᵥ (((I.canonFrames FI Fl ((I.G.V.N - 2) / 2) x).transpose * I.G.V.Jb *
          I.canonFrames FI Fl ((I.G.V.N - 2) / 2) x) *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u,
        Matrix.vecMul_transpose]
    rw [h3, h2]; simp
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hk
  induction i generalizing k with
  | zero =>
    have : (I.G.V.N - 2) / 2 = k := by omega
    subst this; exact top u v
  | succ i ih =>
    obtain ⟨c, hc, -⟩ := hnest.2 k (by omega)
    rw [hc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact ih (k := k + 1) (by omega) _ _ (by omega)

/-- **`S(η) + ℝ y + Ê_k` is isotropic** (tex 1698–1731, 4096) -/
theorem iso_plane {q : I.G.Mt} (hq : I.BaseGood FI Fl (I.G.pr q)) {k : ℕ}
    (hk : k ≤ (I.G.V.N - 2) / 2) (η : Measure (unitAreaLocus A)) :
    ∀ v ∈ I.relStab η ⊔ LinearMap.range (I.relPl FI Fl k q).mulVecLin,
      ∀ w ∈ I.relStab η ⊔ LinearMap.range (I.relPl FI Fl k q).mulVecLin, I.G.V.Ωf v w = 0 := by
  have h0 : ∀ u v, I.G.V.Ωf (I.ptLift FI Fl k q *ᵥ u) (I.ptLift FI Fl k q *ᵥ v) = 0 := by
    intro u v
    rw [ptLift_mulVec, ptLift_mulVec, I.G.ρ_symp, VModel.Ωf_apply, harmVec, harmVec,
      VModel.absP_vec, VModel.absP_vec]
    have h1 := canon_iso FI Fl hq hk u v
    rw [← I.G.bframe_symp (I.G.sec (I.G.pr q))] at h1
    rw [← h1]
    simp only [← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec _ (I.G.bframe _).transpose, Matrix.vecMul_transpose]
  have hy : ∀ v, I.G.V.Ωf (I.G.dev q).2 (I.ptLift FI Fl k q *ᵥ v) = 0 := fun v => by
    have h1 := I.dev_snd_mem_omegaPerp FI Fl k hq.1
    have h2 := h1 (I.ptLift FI Fl k q *ᵥ v) ⟨Fin.snoc v 0, by
      change I.relPl FI Fl k q *ᵥ _ = _
      rw [relPl, CD2.snocCol_mulVec]; simp⟩
    exact h2
  have h1 : ∀ c c', I.G.V.Ωf (I.relPl FI Fl k q *ᵥ c) (I.relPl FI Fl k q *ᵥ c') = 0 := by
    intro c c'
    rw [relPl, CD2.snocCol_mulVec, CD2.snocCol_mulVec]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, h0, hy,
      I.G.V.Ωf_self, smul_zero, add_zero, zero_add]
    rw [I.Ωf_anti, hy, neg_zero, smul_zero]
  have hK : ∀ {k' : Fin I.G.V.dV → ℝ}, k' ∈ I.relStab η → ∀ w, I.G.V.Ωf k' w = 0 := fun hk' w =>
    MixGeo.form_K (I.relStab_le_K η hk') w
  intro v hv w hw
  obtain ⟨s, hs, _, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨s', hs', _, ⟨c', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
  rw [map_add I.G.V.Ωf, LinearMap.add_apply, hK hs, zero_add, map_add, I.Ωf_anti _ s', hK hs',
    neg_zero, zero_add]
  exact h1 c c'

/-- the label cut to labels of total mass at most one -/
noncomputable def cutL (η : Lbl I) : Lbl I :=
  haveI := Classical.dec (η univ ≤ 1); if η univ ≤ 1 then η else 0

lemma cutL_le (η : Lbl I) : cutL η univ ≤ 1 := by
  unfold cutL; split_ifs with h
  · exact h
  · simp

lemma cutL_eq {η : Lbl I} (h : η univ ≤ 1) : cutL η = η := by simp [cutL, h]

lemma measurable_cutL : Measurable (cutL (I := I)) := by
  classical
  have h1 : MeasurableSet {η : Lbl I | η univ ≤ 1} :=
    (Measure.measurable_coe MeasurableSet.univ) measurableSet_Iic
  have h2 : Measurable fun η : Lbl I => if η univ ≤ 1 then id η else 0 :=
    Measurable.ite h1 measurable_id (measurable_const (a := (0 : Lbl I)))
  refine (congrArg Measurable ?_).mp h2
  funext η
  simp only [cutL, id]
  split_ifs <;> simp_all

/-- the facts of one earlier point `q` in a form that is measurable in `(q, M, M₁)`, `M, M₁` frames
of
the stage planes `W_ℓ, W_{ℓ+1}` at the label of the point -/
structure VisM (lab : unitAreaLocus A → Measure (unitAreaLocus A)) {dw dq dq' n : ℕ}
    (Dl : Lbl I → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')
    (M : Matrix (Fin I.G.V.dV) (Fin n) ℝ) (M₁ : Matrix (Fin I.G.V.dV) (Fin (n + 1)) ℝ)
    (q : I.G.Mt) : Prop where
  full : (Dl (lab (I.G.pr q))).Full q
  perp : ∀ k, I.G.V.Ωf (((Dl (lab (I.G.pr q))).Z q).col k) (I.G.dev q).2 = 0
  col : ∀ k, (planeAt lab Dl q).col k ∈ LinearMap.range M.mulVecLin
  dir : (Dl (lab (I.G.pr q))).e q ∈ LinearMap.range M₁.mulVecLin
  rel : zAt lab Dl Dq q ≠ 0
  comp : I.G.comp q ∈ I.G.completeC

lemma continuous_full {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous fun M : Matrix (Fin d) ι ℝ => (M.transpose * M).det := by fun_prop

set_option maxHeartbeats 1600000 in
/-- `VisM` along measurable maps is a measurable event -/
theorem measurableSet_visM {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : Measurable lab) {dw dq n : ℕ} (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    (lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ)
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ)
    {q : unitAreaLocus A → I.G.Mt} (hqm : Measurable q)
    {M : unitAreaLocus A → Matrix (Fin I.G.V.dV) (Fin n) ℝ} (hM : Measurable M)
    {M₁ : unitAreaLocus A → Matrix (Fin I.G.V.dV) (Fin (n + 1)) ℝ} (hM₁ : Measurable M₁) :
    MeasurableSet {ω | VisM lab Pc.D (DmL Pc.D lq hlq Bq)
      (M ω) (M₁ ω) (q ω)} := by
  have hpq : Measurable fun ω => (lab (I.G.pr (q ω)), q ω) :=
    (hlab.comp (I.G.pr_cont.measurable.comp hqm)).prodMk hqm
  have hZ : Measurable fun ω => (Pc.D (lab (I.G.pr (q ω)))).Z (q ω) := Pc.measurable_Z.comp hpq
  have hPl : Measurable fun ω => planeAt lab Pc.D (q ω) := (measurable_planeAt Pc hlab).comp hqm
  have m1 : MeasurableSet {ω | (Pc.D (lab (I.G.pr (q ω)))).Full (q ω)} :=
    (measurableSet_eq_fun (continuous_full.measurable.comp hZ) measurable_const).compl
  have m2 : ∀ k, MeasurableSet {ω | I.G.V.Ωf (((Pc.D (lab (I.G.pr (q ω)))).Z (q ω)).col k)
      (I.G.dev (q ω)).2 = 0} := fun k => by
    have h1 : Measurable fun ω => ((Pc.D (lab (I.G.pr (q ω)))).Z (q ω)).col k :=
      measurable_pi_iff.2 fun i => hZ.eval_matrix
    have h2 : Measurable fun ω => (I.G.dev (q ω)).2 :=
      measurable_snd.comp (I.G.dev_cont.measurable.comp hqm)
    exact measurableSet_eq_fun ((Sat7.continuous_Ωf I.G.V).measurable.comp (h1.prodMk h2))
      measurable_const
  have m3 : ∀ k, MeasurableSet {ω | (planeAt lab Pc.D (q ω)).col k ∈
      LinearMap.range (M ω).mulVecLin} := fun k => by
    have h1 : Measurable fun ω => (planeAt lab Pc.D (q ω)).col k :=
      measurable_pi_iff.2 fun i => hPl.eval_matrix
    exact measurableSet_mem_range.preimage (h1.prodMk hM)
  have m6 : MeasurableSet {ω | (Pc.D (lab (I.G.pr (q ω)))).e (q ω) ∈
      LinearMap.range (M₁ ω).mulVecLin} :=
    measurableSet_mem_range.preimage ((Pc.measurable_e.comp hpq).prodMk hM₁)
  have m4 : MeasurableSet {ω | zAt lab Pc.D (DmL Pc.D lq hlq Bq) (q ω) ≠ 0} :=
    (measurableSet_eq_fun ((measurable_zAt Pc lq hlq Bq hlab).comp hqm) measurable_const).compl
  have m5 : MeasurableSet {ω | I.G.comp (q ω) ∈ I.G.completeC} :=
    hqm (I.G.measurable_comp I.G.measurableSet_completeC)
  refine (congrArg MeasurableSet ?_).mp (m1.inter ((MeasurableSet.iInter m2).inter
    ((MeasurableSet.iInter m3).inter (m6.inter (m4.inter m5)))))
  ext ω
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
    fun h => ⟨h.full, h.perp, h.col, h.dir, h.rel, h.comp⟩⟩

lemma ae_of_map_eq {α : Type*} [MeasurableSpace α] {η η' : Measure α} {f : α → α}
    (hf : AEMeasurable f η) (h : η' = η.map f) {P : α → Prop} (hP : ∀ᵐ x ∂η', P x) :
    ∀ᵐ x ∂η, P (f x) := by
  rw [h] at hP; exact ae_of_ae_map hf hP

/-- **the facts at almost every point of one label `η'`** of the stage (tex 2457–2482), for any
frame of the plane `S(η') ⊔ (ℝ y + Ê_ℓ)` -/
theorem ae_visM {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hℓ : ℓ < (I.G.V.N - 2) / 2) {η' : Measure (unitAreaLocus A)} [IsProbabilityMeasure η']
    (Pc : CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (dj : PosDataQ FI Fl Kc Γm Γp s ℓ η' (Pc.D η'))
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    (hstj : MixStage FI Fl Kc Γm Γp η' (Pc.D η'))
    (rj : ∀ᵐ x ∂η', I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (cj : ∀ᵐ x ∂η', ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hsup : ∀ᵐ x ∂η', x ∈ μ.support) :
    ∀ᵐ x ∂η', lab (I.G.pr (I.G.sec x)) = η' → ∀ {n : ℕ} (M : Matrix (Fin I.G.V.dV) (Fin n) ℝ)
      (M₁ : Matrix (Fin I.G.V.dV) (Fin (n + 1)) ℝ),
      LinearMap.range M.mulVecLin = I.relStab η' ⊔
        LinearMap.range (I.relPl FI Fl ℓ (I.G.sec x)).mulVecLin →
      LinearMap.range M₁.mulVecLin = I.relStab η' ⊔
        LinearMap.range (I.relPl FI Fl (ℓ + 1) (I.G.sec x)).mulVecLin →
      VisM lab Pc.D (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) M M₁
        (I.G.sec x) := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hs' : Module.finrank ℝ (I.relStab η') = s := hstj.1.1.2
  have hbase' : ∀ᵐ p ∂(I.G.lift η'), I.BaseGood FI Fl (I.G.pr p) :=
    I.ae_lift_of_ae η' (rj.mono fun x hx p hp => hp ▸ hx.1)
  have hcl' : ∀ᵐ p ∂(I.G.lift η'), I.G.comp p ∈ I.G.completeC := I.ae_lift_of_ae η' cj
  have hrel' := ae_relQ_ne_zero Pc I7 GD Bq η'
    ((ae_full_posQ FI Fl Kc Γm Γp hℓ hs' dj hbase').mono fun _ h _ => h) hstj.2
  have hpt := ae_sec_of_ae_lift η' hsup cj
    ((CanonPlanes.ae_frame_posQ FI Fl Kc Γm Γp hℓ hs' dj hbase').and
      (dj.2.and (hrel'.and hcl')))
  filter_upwards [hpt] with x ⟨h1, h2, h3, h4⟩ hlj n M M₁ hM hM₁
  have hz : zAt lab Pc.D (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) (I.G.sec x) ≠
      0 := by
    rw [zAt_of_lab lab _ hlj]
    exact fun h0 => h3 h4 ((smul_eq_zero.1 h0).resolve_left (Sat11Mix.unitS_pos _).ne')
  refine ⟨by rw [hlj]; exact h1.1, fun k => ?_, fun k => ?_, by
    rw [hlj, hM₁, ← I.range_WposF FI Fl hs']; exact h2.1.2.2.2.1, hz, h4⟩
  · rw [hlj]
    have := h1.2.1 (Pi.single k 1)
    rwa [Matrix.mulVec_single_one] at this
  · rw [hM]
    simp only [planeAt, hlj]
    have h6 : Mw (Pc.D η') (I.G.sec x) *ᵥ Pi.single k 1 ∈ I.relStab η' ⊔
        LinearMap.range (I.relPl FI Fl ℓ (I.G.sec x)).mulVecLin := by
      rw [Mw_mulVec]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_
      · rw [StratumInputs.relPl, CD2.range_snocCol]
        exact Submodule.mem_sup_right (Submodule.mem_sup_right
          (Submodule.mem_span_singleton_self _))
      · rw [← I.range_WposF FI Fl hs']; exact h2.1.1 _
    rwa [Matrix.mulVec_single_one] at h6

set_option maxHeartbeats 1600000 in
/-- **`S` and `z₀` are those of the label of the source**, at almost every source: the statement at
the source itself (tex 4432–4433).  Hypotheses: the facts of the labels of `ν` -/
theorem ae_zz_source (hdeck : I.G.DeckPermutesComponents)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hℓ : ℓ < (I.G.V.N - 2) / 2) (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hL : StratumDisc2.LabelData ν lab)
    (Pc : CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hf : ∀ᵐ z ∂ν, lab z ∈ S → IsProbabilityMeasure (lab z) ∧
      ErgodicSMul horocycleSubgroup (unitAreaLocus A) (lab z) ∧
      (Module.finrank ℝ (I.relStab (lab z)) = s →
        PosDataQ FI Fl Kc Γm Γp s ℓ (lab z) (Pc.D (lab z)) ∧ OrthQ I (lab z) (Pc.D (lab z))) ∧
      (∀ᵐ x ∂(lab z), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) ∧
      (∀ᵐ x ∂(lab z), ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) ∧
      MixStage FI Fl Kc Γm Γp (lab z) (Pc.D (lab z)))
    (hgν : ∀ᵐ x ∂ν, x ∈ I.G.good) :
    ∀ᵐ ω ∂ν, lab ω ∈ S →
      zzL (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq (lab ω)) (I.G.sec ω) =
        zzC Pc.D (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) (lab ω) := by
  set Dq := DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq with hDq
  have hgν' := ae_ae_of_bind ν lab hL.meas hL.bind hgν
  have hzm : Measurable fun x : Lbl I × I.G.Mt => zzL (Dq x.1) x.2 :=
    measurable_zzL Pc (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq
  -- the measurable form of the mean, for the labels cut to mass at most one
  set C' : unitAreaLocus A → Fin I.G.V.dV → Fin I.G.V.dV → ℝ := fun ω i k =>
    ∫ x, zzL (Dq (lab ω)) (I.G.sec x) i k ∂(cutL (I := I) (lab ω)) with hC'
  have hCm : Measurable C' := by
    set kn : ProbabilityTheory.Kernel (unitAreaLocus A) (unitAreaLocus A) :=
      ⟨fun ω => cutL (I := I) (lab ω), measurable_cutL.comp hL.meas⟩ with hkn
    have : ProbabilityTheory.IsFiniteKernel kn := ⟨⟨1, ENNReal.one_lt_top, fun ω => cutL_le _⟩⟩
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => ?_
    have h1 : Measurable fun x : unitAreaLocus A × unitAreaLocus A =>
        zzL (Dq (lab x.1)) (I.G.sec x.2) i k :=
      (measurable_pi_apply k).comp ((measurable_pi_apply i).comp (hzm.comp
        ((hL.meas.comp measurable_fst).prodMk (I.G.sec_meas.comp measurable_snd))))
    exact (h1.stronglyMeasurable.integral_kernel_prod_right' (κ := kn)).measurable
  have hCe : ∀ ω, lab ω univ ≤ 1 → C' ω = zzC Pc.D Dq (lab ω) := fun ω h => by
    have e := cutL_eq (I := I) h
    funext i k
    show ∫ x, zzL (Dq (lab ω)) (I.G.sec x) i k ∂(cutL (I := I) (lab ω)) = _
    rw [e]
    rfl
  clear_value C'
  have hBm : MeasurableSet {ω | lab ω ∈ S → zzL (Dq (lab ω)) (I.G.sec ω) = C' ω} := by
    have h1 := (hL.meas hSm).compl.union (measurableSet_eq_fun
      (hzm.comp (hL.meas.prodMk I.G.sec_meas)) hCm)
    refine (congrArg MeasurableSet ?_).mp h1
    ext ω
    simp only [mem_union, mem_compl_iff, mem_preimage, mem_ofPred_eq, Function.comp_apply]
    tauto
  have key : ∀ᵐ ω ∂ν, lab ω ∈ S → zzL (Dq (lab ω)) (I.G.sec ω) = C' ω := by
    suffices hz : ∀ᵐ z ∂ν, ∀ᵐ ω ∂(lab z), lab ω ∈ S → zzL (Dq (lab ω)) (I.G.sec ω) = C' ω by
      have h1 : ν.bind lab {ω | lab ω ∈ S → zzL (Dq (lab ω)) (I.G.sec ω) = C' ω}ᶜ = 0 := by
        rw [Measure.bind_apply hBm.compl hL.meas.aemeasurable]
        exact (lintegral_congr_ae (hz.mono fun z h => ae_iff.1 h)).trans lintegral_zero
      rw [← hL.bind] at h1
      exact ae_iff.2 h1
    filter_upwards [hf, hgν', hL.atom] with z hf' hgx hat
    by_cases hzS : lab z ∈ S
    swap
    · filter_upwards [hat] with x hx hxS
      exact absurd (hx ▸ hxS) hzS
    obtain ⟨p0, e0, d0, r0, c0, hst⟩ := hf' hzS
    have hs := hst.1.1.2
    have h1 := ae_zz_label I7 GD FI Fl Kc Γm Γp hdeck hRd hgap Pc Bq (lab z) r0 c0 hgx hℓ
      hs (d0 hs).1
      (d0 hs).2 hst
    filter_upwards [h1, hat] with x hx hxl _
    rw [hCe x (by rw [hxl]; exact p0.measure_univ.le), hxl]
    exact hx
  filter_upwards [key, hf] with ω h1 h2 hS
  exact (h1 hS).trans (hCe ω (h2 hS).1.measure_univ.le)

/-- **Almost every source of the mixed stage is good at every visit** (tex 2457–2482, 4096–4119,
4408–4412), and there `W` and `e` lie in `S + span(y, Ê_{ℓ+1})` (tex 2466–2475).  Hypotheses: as in
`Sat12Mix.ae_termVec`; `hFl` (D: the flag is measurable); `hRe` (the almost sure statements of
Section 7 at the earlier laws) -/
theorem ae_srcGoodF (hdeck : I.G.DeckPermutesComponents)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hℓ : ℓ < (I.G.V.N - 2) / 2) (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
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
    (hgν : ∀ᵐ x ∂ν, x ∈ I.G.good) (hFl : ∀ k hk, Measurable (Fl k hk))
    (hRe : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) :
    ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j : ℕ,
      ω ∈ SrcGood Pc.D (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) (¬ ℓ ≠ 0)
        (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ) lab j ∧
      LinearMap.range (Mw (Pc.D (lab (I.G.pr (secAtJ I.G j ω)))) (secAtJ I.G j ω)).mulVecLin ⊔
          Submodule.span ℝ {(Pc.D (lab (I.G.pr (secAtJ I.G j ω)))).e (secAtJ I.G j ω)} ≤
        I.relStab (lab (I.G.pr (secAtJ I.G j ω))) ⊔
          LinearMap.range (I.relPl FI Fl (ℓ + 1) (secAtJ I.G j ω)).mulVecLin := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  set Dq := DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq with hDq
  -- the facts at the label of the earlier point of every visit
  have hall : ∀ᵐ z ∂ν, ∀ j : ℕ, ∀ η, η = lab (SL2.aSL (-(j : ℝ)) • z) →
      IsProbabilityMeasure η ∧
      (Module.finrank ℝ (I.relStab η) = s → PosDataQ FI Fl Kc Γm Γp s ℓ η (Pc.D η)) ∧
      (Module.finrank ℝ (I.relStab η) = s → OrthQ I η (Pc.D η)) ∧
      (∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) ∧
      (∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) := by
    refine ae_all_iff.2 fun j => ?_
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
  -- the measurable frame of the stage plane at the label of the visit
  have hf : ∀ j : ℕ, Measurable fun ω : unitAreaLocus A =>
      cutL (I := I) (lab (SL2.aSL (-(j : ℝ)) • ω)) := fun j =>
    measurable_cutL.comp (hlab.1.comp (continuous_const_smul _).measurable)
  set WM : (ℓ' : ℕ) → ℕ → unitAreaLocus A → Matrix (Fin I.G.V.dV) (Fin (s + ℓ' + 1)) ℝ :=
    fun ℓ' j ω => I.WposFM I7 (hf j) (fun z => cutL_le _) ν FI Fl s ℓ' (ω, secAtJ I.G j ω) with hWM
  have hWMm : ∀ ℓ' j, Measurable (WM ℓ' j) := fun ℓ' j =>
    (I.measurable_WposFM I7 (hf j) (fun z => cutL_le _) ν FI Fl hFl s ℓ').comp
      (measurable_id.prodMk (measurable_secAtJ I.G j))
  have hWMe : ∀ᵐ ω ∂ν, ∀ j : ℕ, Module.finrank ℝ (I.relStab (lab (SL2.aSL (-(j : ℝ)) • ω))) = s →
      ∀ ℓ', LinearMap.range (WM ℓ' j ω).mulVecLin = I.relStab (lab (SL2.aSL (-(j : ℝ)) • ω)) ⊔
        LinearMap.range (I.relPl FI Fl ℓ' (secAtJ I.G j ω)).mulVecLin := by
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [I.ae_WposFM I7 (hf j) (fun z => cutL_le _) ν FI Fl, hall] with ω h1 h2 hs ℓ'
    have hp := (h2 j _ rfl).1
    have e : cutL (I := I) (lab (SL2.aSL (-(j : ℝ)) • ω)) = lab (SL2.aSL (-(j : ℝ)) • ω) :=
      cutL_eq hp.measure_univ.le
    have h3 := (h1 s (by rw [e]; exact hs) ℓ' (secAtJ I.G j ω)).1
    rw [e] at h3
    exact h3.trans (I.range_WposF FI Fl hs ℓ' _)
  have hWMe' := ae_ae_of_bind ν lab hL.meas hL.bind hWMe
  -- the measurable form of the facts at one visit
  have key : ∀ j : ℕ, ∀ᵐ ω ∂ν, lab ω ∈ S → VisM lab Pc.D Dq (WM ℓ j ω) (WM (ℓ + 1) j ω)
    (secAtJ I.G j ω) := by
    intro j
    have hBm : MeasurableSet {ω | lab ω ∈ S → VisM lab Pc.D Dq (WM ℓ j ω) (WM (ℓ + 1) j ω)
      (secAtJ I.G j ω)} := by
      have h1 := (hL.meas hSm).compl.union
        (measurableSet_visM hlab.1 Pc (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq
          (measurable_secAtJ I.G j) (hWMm ℓ j) (hWMm (ℓ + 1) j))
      refine (congrArg MeasurableSet ?_).mp h1
      ext ω
      simp only [mem_union, mem_compl_iff, mem_preimage, mem_ofPred_eq]
      tauto
    suffices hz : ∀ᵐ z ∂ν, ∀ᵐ ω ∂(lab z), lab ω ∈ S →
        VisM lab Pc.D Dq (WM ℓ j ω) (WM (ℓ + 1) j ω) (secAtJ I.G j ω) by
      have h1 : ν.bind lab {ω | lab ω ∈ S → VisM lab Pc.D Dq (WM ℓ j ω) (WM (ℓ + 1) j ω)
        (secAtJ I.G j ω)}ᶜ = 0 := by
        rw [Measure.bind_apply hBm.compl hL.meas.aemeasurable]
        exact (lintegral_congr_ae (hz.mono fun z h => ae_iff.1 h)).trans lintegral_zero
      rw [← hL.bind] at h1
      exact ae_iff.2 h1
    filter_upwards [hall, hst, hvis, hvis', hgν', hL.atom, hWMe'] with z hf' hst' hvz hvx hgx hat
      hWx
    by_cases hzS : lab z ∈ S
    swap
    · filter_upwards [hat] with x hx hxS
      exact absurd (hx ▸ hxS) hzS
    obtain ⟨pj, dj, oj, rj, cj⟩ := hf' j _ rfl
    have hstj := hst' hzS j
    have heη := hvz j
    have hs' := hstj.1.1.2
    have hma : AEMeasurable (fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y) (lab z) :=
      (continuous_const_smul _).measurable.aemeasurable
    have hgx' : ∀ᵐ x ∂(lab z), SL2.aSL (-(j : ℝ)) • x ∈ I.G.good :=
      hgx.mono fun x hx => (I.G.smul_mem_good_iff _ _).2 hx
    have hsup' : ∀ᵐ x ∂(lab (SL2.aSL (-(j : ℝ)) • z)), x ∈ μ.support := by
      rw [heη]
      exact (ae_map_iff hma (Measure.isClosed_support (μ := μ)).measurableSet).2
        (hgx'.mono fun x hx => hx.2)
    have hpt := ae_visM I7 GD FI Fl Kc Γm Γp (lab := lab) hℓ Pc (dj hs') Bq hstj rj cj hsup'
    filter_upwards [ae_of_map_eq hma heη hpt, hgx', hat, hvx, hWx] with x hx hxg hxl hxv hxW _
    have hxe : lab (SL2.aSL (-(j : ℝ)) • x) = lab (SL2.aSL (-(j : ℝ)) • z) := by
      rw [hxv j, hxl, heη]
    have h5 := hxW j (by rw [hxe]; exact hs')
    rw [hxe] at h5
    exact hx (by rw [I.G.pr_sec _ hxg.2]; exact hxe) _ _ (h5 ℓ) (h5 (ℓ + 1))
  have hTv := ae_termVec I7 GD FI Fl Kc Γm Γp hdeck hRd hgap hℓ ν hlab hL hlabE Pc hPc hO Bq hSm
    hst hRν hcν hgν
  have hZ := ae_zz_source I7 GD FI Fl Kc Γm Γp hdeck hRd hgap hℓ ν hL Pc Bq hSm (by
    have e0 : ∀ z : unitAreaLocus A, SL2.aSL (-((0 : ℕ) : ℝ)) • z = z := fun z => by
      simp [SL2.aSL_zero]
    filter_upwards [hall, hst, hlab.2] with z h1 h2 h3 hzS
    obtain ⟨p0, d0, o0, r0, c0⟩ := h1 0 (lab z) (by rw [e0])
    have h4 := h2 hzS 0
    rw [e0] at h4
    exact ⟨p0, h3.2.1, fun hs => ⟨d0 hs, o0 hs⟩, r0, c0, h4⟩) hgν
  have hRe' : ∀ᵐ ω ∂ν, ∀ j : ℕ, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl)
      (SL2.aSL (-(j : ℝ)) • ω) := ae_all_iff.2 fun j =>
    ae_of_ae_map (continuous_const_smul _).measurable.aemeasurable (hRe j)
  filter_upwards [ae_all_iff.2 key, hTv, hRe', hall, hst, hWMe, hgν, hZ, hvis]
    with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 hωS j
  obtain ⟨hF, hy, hcol, hdir, hz, hc⟩ := h1 j hωS
  have hgj : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 h7
  have hpr : I.G.pr (secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω := I.G.pr_sec _ hgj.2
  obtain ⟨p1, d1, o1, -, -⟩ := h4 j _ rfl
  have hst' := h5 hωS j
  have hs : Module.finrank ℝ (I.relStab (lab (SL2.aSL (-(j : ℝ)) • ω))) = s := hst'.1.1.2
  have hg57 := h3 j
  have h6j := h6 j hs ℓ
  have h6k := h6 j hs (ℓ + 1)
  have hW := gWpos_eq_comap_of_good FI Fl Kc Γm Γp hRd hgap hℓ.le
    (lab (SL2.aSL (-(j : ℝ)) • ω)) hc (by rw [hpr]; exact hg57)
  have hZF : ZFix lab Pc.D Dq j ω := by
    refine ⟨by rw [hpr, h9 j, FlagFlow.relStab_map_aSL I _ (lab ω)], fun i k => ?_⟩
    rw [← h8 hωS]
    refine (sq_sign (h2 hωS j).rel i k).trans ?_
    rw [zAt_of_lab lab Dq (congrArg lab (I.G.pr_sec _ h7.2))]
    rfl
  suffices hmain : PtGeo Pc.D Dq (¬ ℓ ≠ 0) (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ) lab
      (secAtJ I.G j ω) ∧
      LinearMap.range (Mw (Pc.D (lab (I.G.pr (secAtJ I.G j ω)))) (secAtJ I.G j ω)).mulVecLin ⊔
          Submodule.span ℝ {(Pc.D (lab (I.G.pr (secAtJ I.G j ω)))).e (secAtJ I.G j ω)} ≤
        I.relStab (lab (I.G.pr (secAtJ I.G j ω))) ⊔
          LinearMap.range (I.relPl FI Fl (ℓ + 1) (secAtJ I.G j ω)).mulVecLin from
    ⟨⟨⟨h7.2, hc⟩, h7, by rw [hpr]; exact p1.measure_univ, hmain.1, h2 hωS j, hZF⟩, hmain.2⟩
  unfold PtGeo
  rw [hpr] at hF hy hdir ⊢
  simp only [planeAt, hpr] at hcol
  rw [zAt_of_lab lab Dq (congrArg lab hpr)] at hz
  set q := secAtJ I.G j ω with hq
  set η := lab (SL2.aSL (-(j : ℝ)) • ω) with hη
  -- `range (Mw) = S ⊔ (ℝ y + Ê_ℓ)`
  have hMle : LinearMap.range (Mw (Pc.D η) q).mulVecLin ≤ LinearMap.range (WM ℓ j ω).mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hcol k)
  have hMeq : LinearMap.range (Mw (Pc.D η) q).mulVecLin = I.relStab η ⊔
      LinearMap.range (I.relPl FI Fl ℓ q).mulVecLin := by
    rw [← h6j]
    refine Submodule.eq_of_le_of_finrank_le hMle ?_
    rw [LinearMap.finrank_range_of_inj (f := (Mw (Pc.D η) q).mulVecLin) (Mw_injective _ hF)]
    exact (LinearMap.finrank_range_le _).trans (by simp)
  have hb : I.BaseGood FI Fl (I.G.pr q) := by rw [hq, hpr]; exact hg57.1
  have hle : LinearMap.range (Mw (Pc.D η) q).mulVecLin ⊔ Submodule.span ℝ {(Pc.D η).e q} ≤
      I.relStab η ⊔ LinearMap.range (I.relPl FI Fl (ℓ + 1) q).mulVecLin := by
    refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 (h6k ▸ hdir))
    rw [hMeq]
    exact sup_le_sup_left (I.range_relPl_le FI Fl hb.2.1 hℓ) _
  refine ⟨⟨hc, ⟨hF, fun c => ?_, ?_⟩, ?_, ?_, (d1 hs).1.1, fun v hv => exists_decomp_K hs
    (d1 hs).1 hv,
    o1 hs, ?_, ?_⟩, hle⟩
  · have e : (Pc.D η).Z q *ᵥ c = ∑ k, c k • ((Pc.D η).Z q).col k := by
      ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [e, map_sum]
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hy, smul_zero,
      Finset.sum_const_zero]
  · rw [hW, hMeq]
  · rw [hMeq]; exact le_sup_left
  · intro h0
    exact hz (by rw [h0, smul_zero])
  · exact fun v hv w hw => iso_plane FI Fl hb hℓ η v (hle hv) w (hle hw)
  · intro h0
    have h0' : ℓ = 0 := not_not.1 h0
    rw [hMeq]
    refine sup_le_sup_left ?_ _
    subst h0'
    rw [StratumInputs.relPl, CD2.range_snocCol]
    refine sup_le ?_ le_rfl
    rintro _ ⟨u, rfl⟩
    have : u = 0 := Subsingleton.elim _ _
    subst this
    rw [map_zero]; exact Submodule.zero_mem _

/-- an almost sure statement on a stage set holds on a measurable set of sources of full measure -/
theorem exists_goodSet {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S) {P : unitAreaLocus A → Prop}
    (h : ∀ᵐ ω ∂ν, lab ω ∈ S → P ω) : ∃ Gd : Set (unitAreaLocus A), MeasurableSet Gd ∧
      (∀ᵐ ω ∂ν, lab ω ∈ S → ω ∈ Gd) ∧ ∀ ω ∈ Gd, P ω := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨Nᶜ ∩ lab ⁻¹' S, hNm.compl.inter (hlab hSm), ?_, fun ω hω => ?_⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω h1 h2 using ⟨h1, h2⟩
  · by_contra hn
    exact hω.1 (hN fun hh => hn (hh hω.2))

end Sat14Mix
end RationalBilliards
