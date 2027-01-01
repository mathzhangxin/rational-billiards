/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.VectorAtVisits

/-!
# The unit vector `z₀` is fixed on an ergodic label

Paper, tex 4432–4433: "Both `S` and `z₀` are fixed at the original ergodic label."

* `ae_const_of_inv`: a measurable map that is almost surely invariant under the horocycle group is
  almost surely constant for a `U`-ergodic law;
* `zzL`: the projector `z₀ z₀ᵀ` at a centre, for the data of one label (`z₀` itself is only defined
  up to sign);
* `zz_uSL`, `ae_zz_deck`: it is unchanged by `u_s` (the larger coset is, as `y ∈ W`) and by the deck
  maps (they fix `K`; `Sat12Mix.VecTransport.unit_rel` at time `0`);
* `ae_zz_const`: hence it is almost surely constant on the label.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix

namespace RationalBilliards
namespace Sat14Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Centered Units2 CaseQFree CaseMeas
  CoordData Sat10Mix GeomCoords MixedCoset StageCodingV3 Sat10Inc StratumCharts Sat8Rel Sat12Mix
  StratumDisc2 MeasFrames

/-- a measurable map that is invariant under the horocycle group, almost surely for each element, is
constant almost surely for a `U`-ergodic law -/
theorem ae_const_of_inv {Y β : Type*} [MeasurableSpace Y] [MulAction SL(2, ℝ) Y]
    [MeasurableConstSMul SL(2, ℝ) Y] [MeasurableSpace β] [MeasurableSpace.CountablySeparated β]
    [Nonempty β] {η : Measure Y} [ErgodicSMul horocycleSubgroup Y η] {f : Y → β}
    (hf : Measurable f) (h : ∀ s : ℝ, ∀ᵐ x ∂η, f (SL2.uSL s • x) = f x) :
    ∃ c, ∀ᵐ x ∂η, f x = c := by
  have hall : ∀ g ∈ horocycleSubgroup, ∀ᵐ x ∂η, f (g • x) = f x := by
    intro g hg
    unfold horocycleSubgroup at hg
    have hq : ∀ y ∈ horocycleSubgroup, ∀ {P : Y → Prop}, (∀ᵐ x ∂η, P x) → ∀ᵐ x ∂η, P (y • x) :=
      fun y hy P hP =>
        (measurePreserving_smul (⟨y, hy⟩ : horocycleSubgroup) η).quasiMeasurePreserving.ae hP
    induction hg using Subgroup.closure_induction with
    | mem x hx => obtain ⟨s, rfl⟩ := hx; exact h s
    | one => exact Eventually.of_forall fun x => by rw [one_smul]
    | mul x y hx hy hx' hy' =>
      filter_upwards [hq y hy hx', hy'] with z h1 h2
      rw [mul_smul, h1, h2]
    | inv x hx hx' =>
      filter_upwards [hq x⁻¹ (inv_mem hx) hx'] with z h1
      rw [← h1, smul_inv_smul]
  obtain ⟨c, hc⟩ := exists_eventuallyEq_const_of_forall_separating (l := ae η) (f := f)
    MeasurableSet fun U hU => by
      have h1 := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := horocycleSubgroup) (μ := η)
        (hf hU) fun g => by
          filter_upwards [hall g g.2] with x hx
          exact iff_of_eq (congrArg (· ∈ U) hx)
      rcases eventuallyEmptyOrUniv_iff'.1 h1 with h | h
      · refine Or.inr ?_
        exact measure_eq_zero_iff_ae_notMem.1 (ae_eq_empty.1 h)
      · refine Or.inl ?_
        exact (eventuallyEqSet_univ.1 h)
  exact ⟨c, hc⟩

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

/-- the projector `z₀ z₀ᵀ` on the line of the unit vector `z₀` at a centre, for the data `D, Dq` of
one label -/
noncomputable def zzL {dw dq dq' : ℕ} {D : I.CoordData dw dq} (Dq : CDQ.CoordDataQ D dq')
    (p : I.G.Mt) : Fin I.G.V.dV → Fin I.G.V.dV → ℝ := fun i k =>
  (Sat11Mix.unitS (Sat11Mix.relQ Dq (D.qc p)) • Sat11Mix.relQ Dq (D.qc p)) i *
    (Sat11Mix.unitS (Sat11Mix.relQ Dq (D.qc p)) • Sat11Mix.relQ Dq (D.qc p)) k

/-- a vector and its product with a sign have the same projector -/
lemma sq_sign {d : ℕ} {v w : Fin d → ℝ} (h : ∃ r : ℝ, |r| = 1 ∧ v = r • w) (i k : Fin d) :
    v i * v k = w i * w k := by
  obtain ⟨r, hr, rfl⟩ := h
  have h1 : r * r = 1 := by rw [← abs_mul_abs_self, hr, one_mul]
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination (w i * w k) * h1

lemma zz_uSL {dw dq dq' : ℕ} {D : I.CoordData dw dq} (Dq : CDQ.CoordDataQ D dq') {p : I.G.Mt}
    (hp : D.Full p) (s : ℝ) : zzL Dq (SL2.uSL s • p) = zzL Dq p := by
  unfold zzL; rw [D.qc_uSL hp s]

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) {s ℓ : ℕ}

/-- **the deck maps keep `z₀ z₀ᵀ`** at almost every centre: they fix the relative directions -/
theorem ae_zz_deck (hdeck : I.G.DeckPermutesComponents)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (Pc : CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRη : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcη : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hℓ : ℓ < (I.G.V.N - 2) / 2) (hs : Module.finrank ℝ (I.relStab η) = s)
    (hD : PosDataQ FI Fl Kc Γm Γp s ℓ η (Pc.D η)) (hO : OrthQ I η (Pc.D η))
    (hst : MixStage FI Fl Kc Γm Γp η (Pc.D η)) :
    ∀ᵐ p ∂(I.G.lift η), (Pc.D η).Full p ∧ ∀ γ : I.G.Γ,
      zzL (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η) (γ⁻¹ • p) =
        zzL (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η) p := by
  have he : η = η.map fun y : unitAreaLocus A => SL2.aSL 0 • y := by
    simp only [SL2.aSL_zero, one_smul, Measure.map_id']
  have hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p) :=
    I.ae_lift_of_ae η (hRη.mono fun x hx p hp => hp ▸ hx.1)
  have hcl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC := I.ae_lift_of_ae η hcη
  have hrel := ae_relQ_ne_zero Pc I7 GD Bq η
    ((ae_full_posQ FI Fl Kc Γm Γp hℓ hs hD hbase).mono fun _ h _ => h) hst.2
  have hrelk := ae_all_iff.2 fun γ : I.G.Γ => I.ae_deck_of_ae η γ⁻¹ (hcl.and hrel)
  have hP := ae_vecTransport I7 GD FI Fl Kc Γm Γp hdeck hRd hgap 0 Pc Bq η η he hRη hRη hcη hcη hℓ
    hs hD hD hst.1.2 hst.2 hst.2
  filter_upwards [hP, hrel, hcl, hrelk, ae_centreFacts FI Fl Kc Γm Γp hℓ hRη hs hD]
    with p h1 h2 h3 h4 h5
  refine ⟨h5.full, fun γ => ?_⟩
  have h6 := h1 γ
  rw [SL2.aSL_zero, one_smul] at h6
  have h7 := h6.unit_rel (fun v hv => I.G.ρ_K _ v hv) hs rfl hD.1 hD.1 hO hO h5 (h2 h3)
    ((h4 γ).2 (h4 γ).1)
  funext i k
  exact sq_sign h7 i k

/-- **"`z₀` is fixed at the original ergodic label"** (tex 4432–4433): for a `U`-ergodic label of
the
mixed stage the projector `z₀ z₀ᵀ`, read at the measurable lift, is almost surely constant -/
theorem ae_zz_const (hdeck : I.G.DeckPermutesComponents)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (Pc : CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η]
    (hRη : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcη : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hg : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hℓ : ℓ < (I.G.V.N - 2) / 2) (hs : Module.finrank ℝ (I.relStab η) = s)
    (hD : PosDataQ FI Fl Kc Γm Γp s ℓ η (Pc.D η)) (hO : OrthQ I η (Pc.D η))
    (hst : MixStage FI Fl Kc Γm Γp η (Pc.D η))
    (hm : Measurable fun x => zzL (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η)
      (I.G.sec x)) :
    ∃ c, ∀ᵐ x ∂η, zzL (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η)
      (I.G.sec x) = c := by
  have hpt := ae_sec_of_ae_lift η (hg.mono fun x hx => hx.2) hcη
    (ae_zz_deck I7 GD FI Fl Kc Γm Γp hdeck hRd hgap Pc Bq η hRη hcη hℓ hs hD hO hst)
  refine ae_const_of_inv hm fun t => ?_
  have h1 := (measurePreserving_smul (⟨SL2.uSL t, uSL_mem_horocycleSubgroup t⟩ :
    horocycleSubgroup) η).quasiMeasurePreserving.ae hpt
  filter_upwards [hpt, h1, hg] with x hx hx1 hxg
  have h2 := (hx1.2 (I.G.deckElt (SL2.uSL t) x)⁻¹).symm
  rw [inv_inv] at h2
  have h3 := I.G.deckElt_spec (SL2.uSL t) hxg
  refine h2.trans ?_
  change zzL _ (I.G.deckElt (SL2.uSL t) x • I.G.sec (SL2.uSL t • x)) = _
  rw [h3]
  exact zz_uSL _ hx.1 t

/-- the projector `z₀ z₀ᵀ` of a label: the mean of `zzL` over the label (it is the almost sure
value,
`ae_zz_const`) -/
noncomputable def zzC {dw dq dq' : ℕ} (Dl : Lbl I → I.CoordData dw dq)
    (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (η : Lbl I) : Fin I.G.V.dV → Fin I.G.V.dV → ℝ :=
  fun i k => ∫ x, zzL (Dq η) (I.G.sec x) i k ∂η

/-- **"Both `S` and `z₀` are fixed at the original ergodic label"** (tex 4432–4433), at the visit
`j`
of the source `ω`: the label of the earlier point has the stabilizer `S` of the label of `ω`, and
its unit vector `z₀` spans the line of that label.  A theorem at almost every source, not an
input. -/
structure ZFix (lab : unitAreaLocus A → Measure (unitAreaLocus A)) {dw dq dq' : ℕ}
    (Dl : Lbl I → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (j : ℕ)
    (ω : unitAreaLocus A) : Prop where
  stab : I.relStab (lab (I.G.pr (secAtJ I.G j ω))) = I.relStab (lab ω)
  zz : ∀ i k, zAt lab Dl Dq (secAtJ I.G j ω) i * zAt lab Dl Dq (secAtJ I.G j ω) k =
    zzC Dl Dq (lab ω) i k

lemma ae_zzC {dw dq dq' : ℕ} (Dl : Lbl I → I.CoordData dw dq)
    (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') {η : Lbl I} [IsProbabilityMeasure η]
    (h : ∃ c, ∀ᵐ x ∂η, zzL (Dq η) (I.G.sec x) = c) :
    ∀ᵐ x ∂η, zzL (Dq η) (I.G.sec x) = zzC Dl Dq η := by
  obtain ⟨c, hc⟩ := h
  have h1 : zzC Dl Dq η = c := by
    funext i k
    have h2 : ∀ᵐ x ∂η, zzL (Dq η) (I.G.sec x) i k = c i k := hc.mono fun x hx => by rw [hx]
    unfold zzC
    rw [integral_congr_ae h2]
    simp
  rw [h1]; exact hc

section Meas

variable {dw dq : ℕ} (Pc : CaseParam.PCoord I (Lbl I) dw dq)
  (lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ)
  (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
  (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ)

/-- `z₀ z₀ᵀ` is measurable jointly in the label and the centre -/
theorem measurable_zzL :
    Measurable fun x : Lbl I × I.G.Mt => zzL (DmL Pc.D lq hlq Bq x.1) x.2 := by
  have h2 : Measurable fun x : Lbl I × I.G.Mt => (Pc.D x.1).ιQ *ᵥ lq x.1 ((Pc.D x.1).qc x.2) :=
    CoordData.measurable_mulVec_gen (Pc.measurable_ιQ.comp measurable_fst)
      (hlq.comp (measurable_fst.prodMk (Pc.measurable_qcP.comp measurable_id)))
  have h3 : Measurable fun x : Lbl I × I.G.Mt =>
      Sat11Mix.unitS ((Pc.D x.1).ιQ *ᵥ lq x.1 ((Pc.D x.1).qc x.2)) •
        ((Pc.D x.1).ιQ *ᵥ lq x.1 ((Pc.D x.1).qc x.2)) :=
    (Sat11Mix.measurable_unitS.comp h2).smul h2
  exact measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k =>
    ((measurable_pi_apply i).comp h3).mul ((measurable_pi_apply k).comp h3)

end Meas

/-- **"`z₀` is fixed at the original ergodic label"**, with the value `zzC` of the label -/
theorem ae_zz_label (hdeck : I.G.DeckPermutesComponents)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (Pc : CaseParam.PCoord I (Lbl I) (s + ℓ) (I.G.V.r - s))
    (Bq : Lbl I → Matrix (Fin (I.G.V.r - s)) (Fin (I.G.V.r - s - 1)) ℝ)
    (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η]
    (hRη : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcη : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hg : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hℓ : ℓ < (I.G.V.N - 2) / 2) (hs : Module.finrank ℝ (I.relStab η) = s)
    (hD : PosDataQ FI Fl Kc Γm Γp s ℓ η (Pc.D η)) (hO : OrthQ I η (Pc.D η))
    (hst : MixStage FI Fl Kc Γm Γp η (Pc.D η)) :
    ∀ᵐ x ∂η, zzL (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq η) (I.G.sec x) =
      zzC Pc.D (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq) η := by
  have hm : Measurable fun x : unitAreaLocus A => (η, I.G.sec x) :=
    measurable_const.prodMk I.G.sec_meas
  have h1 := (measurable_zzL Pc (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq).comp hm
  exact ae_zzC Pc.D (DmL Pc.D (lineJ Pc I7 GD) (measurable_lineJ Pc I7 GD) Bq)
    (ae_zz_const I7 GD FI Fl Kc Γm Γp hdeck hRd hgap Pc Bq η hRη hcη hg hℓ hs hD hO hst h1)

end Sat14Mix
end RationalBilliards
