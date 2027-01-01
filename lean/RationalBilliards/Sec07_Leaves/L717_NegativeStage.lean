/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.L717_PositiveStage

/-!
# Lemma 7.17 for the canonical data of a negative stage

At a negative stage `k` the paper takes `W = (ℝy + Ê_k)^⊥`, `W⁺ = (ℝy + Ê_{k-1})^⊥` and `Q = 0`
(tex 2494–2499): the canonical projection onto `W⁺` (`PnegC`), and the conditions of Lemma 7.17 for
these data at almost every label (`ae_stageIn3_DnegC`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix CompactlySupported

set_option linter.unusedSectionVars false

namespace RationalBilliards
namespace Thm18
namespace Sat6L717

open Dynamics Moduli StratumInputs StratumInputs.CoordData CanonStage CanonData GeomCoords
open FlatGr CanonFr CanonStageData CaseQFree CD2 CanonPlanes
open Sheets717ModW Thm18.Sheets717Scalar Sheets717Orth
open LabelMeas hiding GPar
open SectionToBox
open Glue18 Meas77 RaysV3 Stage717 GeomIn717 Thm18.Sheets717Atlas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

section Negative

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (hFl : ∀ k hk, Measurable (Fl k hk)) (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-- the two planes of a negative stage over the good locus -/
lemma wneg_spec {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2) {q : I.G.Mt}
    (hq : I.G.pr q ∈ I.G.good) :
    (LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k q).mulVecLin =
        I.omegaPerp (LinearMap.range (I.relPl FI Fl k q).mulVecLin) ∧
      0 < gramDet (I.WnegF FI Fl (I.dwn k + 1) k q)) ∧
    LinearMap.range (I.WnegF FI Fl (I.dwn k + 2) (k - 1) q).mulVecLin =
        I.omegaPerp (LinearMap.range (I.relPl FI Fl (k - 1) q).mulVecLin) ∧
      0 < gramDet (I.WnegF FI Fl (I.dwn k + 2) (k - 1) q) := by
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have hd := I.le_dV_of_neg hkn q
  have hm1 : I.dwn k + 1 + (k + 1) = I.G.V.dV := by unfold dwn; omega
  have hm2 : I.dwn k + 2 + (k - 1 + 1) = I.G.V.dV := by unfold dwn; omega
  exact ⟨I.WnegF_spec FI Fl (by omega) hm1 hq, I.WnegF_spec FI Fl (by omega) hm2 hq⟩

/-- **the canonical component projection onto `W⁺ = (ℝy + Ê_{k-1})^{⊥_Ω}`** (label-free) -/
noncomputable def PnegC (ν : Measure (unitAreaLocus A)) (k : ℕ) :
    I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  cnProjν I I7 GD ν (ptWneg FI Fl (I.dwn k + 2) (k - 1))

include hFl in
lemma measurable_PnegC (ν : Measure (unitAreaLocus A)) (k : ℕ) :
    Measurable (PnegC I7 GD FI Fl ν k) :=
  measurable_cnProjν I7 GD ν (measurable_ptWneg FI Fl hFl _ _)

include hFl in
/-- the component projection reads the plane `W⁺` at almost every centre of almost every label
(as `CanonPlanes.ae_PplusC_eq`) -/
theorem ae_PnegC_eq (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    (hbind : ν = ν.bind lab) (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcomplν : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2) :
    ∀ᵐ z ∂ν, ∀ᵐ q ∂(I.G.lift (lab z)), PnegC I7 GD FI Fl ν k (cn I q) =
      ptWneg FI Fl (I.dwn k + 2) (k - 1) q := by
  obtain ⟨G, hGm, hG0, hG⟩ := exists_goodSet FI Fl Kc Γm Γp ν hRν hcomplν
  have hW := fun q (hq : q ∈ G) => (wneg_spec FI Fl hk1 hkn (hG q hq).1.1.1).2
  have hmix : ∀ E, MeasurableSet E → ν E = ∫⁻ z, lab z E ∂ν := fun E hE => by
    conv_lhs => rw [hbind]
    exact Measure.bind_apply hE hlab.aemeasurable
  refine ae_cnProjν_eq I7 GD hlab hmix (measurable_ptWneg FI Fl hFl _ _)
    hGm hG0 (fun q hq q' hq' hc => ?_) (fun q hq => isOrthProj_projI (hW q hq).2.ne')
  refine projI_eq_of_range_eq (hW q hq).2.ne' (hW q' hq').2.ne' ?_
  rw [(hW q hq).1, (hW q' hq').1,
    range_relPl_eq_of_cn hRd hgap (i := k - 1) (by omega) (hG q hq).1 (hG q' hq').1 hc]

/-- **the frame of a negative stage** (as `CanonPlanes.ae_frame_posQ`): it is direct, `W⁺` is
`Ω`-orthogonal to `y`, and the frame spans `W⁺ = (ℝy + Ê_{k-1})^{⊥_Ω}` (tex 2494-2499) -/
theorem ae_frame_neg {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2)
    {η : Measure (unitAreaLocus A)} {D : I.CoordData (I.dwn k) 0}
    (hD : I.NegData FI Kc Γm Γp Fl k η D)
    (hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p)) :
    ∀ᵐ p ∂(I.G.lift η), D.Full p ∧ (∀ c, I.G.V.Ωf (D.Z p *ᵥ c) (I.G.dev p).2 = 0) ∧
      LinearMap.range (D.Z p).mulVecLin =
        LinearMap.range (I.WnegF FI Fl (I.dwn k + 2) (k - 1) p).mulVecLin := by
  filter_upwards [I.ae_full_neg FI Fl Kc Γm Γp hk1 hkn hD hbase, hD, hbase] with p hfull hp hpb
  obtain ⟨⟨hA1, hA2, hA3, he1, he2⟩, -⟩ := hp
  obtain ⟨⟨hW, -⟩, hWp, -⟩ := wneg_spec FI Fl hk1 hkn hpb.1
  have hn : LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k p).mulVecLin ≤
      LinearMap.range (I.WnegF FI Fl (I.dwn k + 2) (k - 1) p).mulVecLin := by
    rw [hW, hWp]
    refine I.omegaPerp_anti ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simpa using I.range_relPl_le FI Fl hpb.2.1 (j := j) (by omega)
  have hy : (I.G.dev p).2 ∈ LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k p).mulVecLin := by
    rw [hW]
    exact I.dev_snd_mem_omegaPerp FI Fl k hpb.1
  have hle : LinearMap.range (D.Z p).mulVecLin ≤
      LinearMap.range (I.WnegF FI Fl (I.dwn k + 2) (k - 1) p).mulVecLin := by
    rintro _ ⟨c, rfl⟩
    change D.Z p *ᵥ c ∈ _
    rw [D.Z_mulVec]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (hn hy)
    · exact hn (hA1 _)
    · exact Submodule.smul_mem _ _ he1
    · have h0 : D.ιQ *ᵥ (fun j => c (Sum.inr (Sum.inr j))) = 0 := by
        rw [Subsingleton.elim (fun j => c (Sum.inr (Sum.inr j))) 0, Matrix.mulVec_zero]
      rw [h0]
      exact Submodule.zero_mem _
  have hinj : Function.Injective (D.Z p).mulVecLin := by
    refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    refine Matrix.eq_zero_of_mulVec_eq_zero hfull ?_
    have hc' : D.Z p *ᵥ c = 0 := hc
    rw [← Matrix.mulVec_mulVec, hc', Matrix.mulVec_zero]
  have heq : LinearMap.range (D.Z p).mulVecLin =
      LinearMap.range (I.WnegF FI Fl (I.dwn k + 2) (k - 1) p).mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [LinearMap.finrank_range_of_inj hinj]
    refine (LinearMap.finrank_range_le _).trans ?_
    rw [Module.finrank_fin_fun, Module.finrank_pi, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_sum]
    simp only [Fintype.card_unit, Fintype.card_fin]
    omega
  refine ⟨hfull, fun c => ?_, heq⟩
  have h1 : D.Z p *ᵥ c ∈ I.omegaPerp (LinearMap.range (I.relPl FI Fl (k - 1) p).mulVecLin) := by
    rw [← hWp]
    exact hle ⟨c, rfl⟩
  refine h1 _ ?_
  rw [relPl, range_snocCol]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

include hFl in
/-- **`StageFrames` for the canonical negative data** (as `CanonPlanes.stageFrames_DposC`).
Hypotheses: `hRd` (G); `hgap`, `hRν`, `hcomplν`; labels and `1 ≤ k ≤ n` (D). -/
theorem stageFrames_DnegC (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    (hbind : ν = ν.bind lab) (hfinL : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z))
    (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcomplν : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2) {S : Set (Measure (unitAreaLocus A))}
    (hatom : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ x ∂(lab z), lab x = lab z)
    (hD : ∀ᵐ z ∂ν, I.NegData FI Kc Γm Γp Fl k (lab z)
      ((Top38D.DnegC I7 GD FI Fl hFl k).D (lab z))) :
    StageFrames ν lab S (Top38D.DnegC I7 GD FI Fl hFl k).D
      (pfOfCn fun b => 1 - PnegC I7 GD FI Fl ν k b) := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hRl := ae_ae_of_bind ν lab hlab hbind hRν
  have hcl := ae_ae_of_bind ν lab hlab hbind hcomplν
  refine stageFrames_of_center
    (measurable_pfOfCn (measurable_const.sub (measurable_PnegC I7 GD FI Fl hFl ν k)))
    (fun _ _ h => pfOfCn_const _ h) (pfOfCn_Z0 _)
    (fun η q => (DnegC_Z0 FI Fl I7 GD hFl k η q).1) (fun η q => (DnegC_Z0 FI Fl I7 GD hFl k η q).2)
    hatom (hfinL.mono fun _ h _ => h) ?_ ?_
  · filter_upwards [hRl, hcl, hD] with z h1 h2 hDz _
    have hbase : ∀ᵐ p ∂(I.G.lift (lab z)), I.BaseGood FI Fl (I.G.pr p) :=
      I.ae_lift_of_ae (lab z) (h1.mono fun x hx p hp => hp ▸ hx.1)
    have hcp : ∀ᵐ p ∂(I.G.lift (lab z)), I.G.comp p ∈ I.G.completeC :=
      I.ae_lift_of_ae (lab z) (h2.mono fun x hx p hp => hx p hp)
    filter_upwards [ae_frame_neg FI Fl Kc Γm Γp hk1 hkn hDz hbase, hcp] with p hp hc
    exact ⟨hc, hp.1, hp.2.1⟩
  · filter_upwards [hRl, hD, ae_PnegC_eq I7 GD FI Fl hFl Kc Γm Γp hRd hgap hlab hbind hRν hcomplν
      hk1 hkn] with z h1 hDz hP _
    have hbase : ∀ᵐ p ∂(I.G.lift (lab z)), I.BaseGood FI Fl (I.G.pr p) :=
      I.ae_lift_of_ae (lab z) (h1.mono fun x hx p hp => hp ▸ hx.1)
    filter_upwards [ae_frame_neg FI Fl Kc Γm Γp hk1 hkn hDz hbase, hP, hbase] with p hp hPp hb
    exact pfOfCn_eq_Mm _ hPp (wneg_spec FI Fl hk1 hkn hb.1).2.2 hp.1 hp.2.2

/-- `hPidem` for the canonical negative family -/
theorem pidem_neg (ν : Measure (unitAreaLocus A)) (k : ℕ) (q : I.G.Mt) :
    pfOfCn (fun b => 1 - PnegC I7 GD FI Fl ν k b) q *
      pfOfCn (fun b => 1 - PnegC I7 GD FI Fl ν k b) q =
      pfOfCn (fun b => 1 - PnegC I7 GD FI Fl ν k b) q :=
  (isOrthProj_cnProjν I7 GD ν _ (cn I q)).compl.idem

include hFl in
/-- **`hPeq` for the canonical negative family**: the deck matrices preserve `Ω` and carry
`ℝy + Ê_{k-1}` at `p` to the same plane at `γ p`, hence carry `W⁺`. -/
theorem ae_peq_neg (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    (hbind : ν = ν.bind lab) (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcomplν : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2) :
    ∀ᵐ z ∂ν, ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift (lab z)), ∀ v,
      pfOfCn (fun b => 1 - PnegC I7 GD FI Fl ν k b) (Z0 I p) *ᵥ v = 0 →
      pfOfCn (fun b => 1 - PnegC I7 GD FI Fl ν k b) (Z0 I (γ • p)) *ᵥ I.G.ρ γ v = 0 := by
  filter_upwards [ae_PnegC_eq I7 GD FI Fl hFl Kc Γm Γp hRd hgap hlab hbind hRν hcomplν hk1 hkn,
    ae_ae_of_bind ν lab hlab hbind hRν] with z hz hzR γ
  have hgood : ∀ᵐ p ∂(I.G.lift (lab z)), I.G.pr p ∈ I.G.good :=
    I.ae_lift_of_ae (lab z) (hzR.mono fun x hx p hp => hp ▸ hx.1.1)
  filter_upwards [hz, I.ae_deck_of_ae (lab z) γ hz, hgood] with p hP hP' hg v hv
  have hg' : I.G.pr (γ • p) ∈ I.G.good := by rw [I.G.pr_deck]; exact hg
  simp only [pfOfCn, cn_Z0] at hv ⊢
  rw [hP, ptWneg] at hv
  rw [hP', ptWneg]
  have h1 := Top36.mem_range_of_compl_projOf hv
  refine Top36.compl_projOf_of_mem (wneg_spec FI Fl hk1 hkn hg').2.2 ?_
  rw [(wneg_spec FI Fl hk1 hkn hg).2.1] at h1
  rw [(wneg_spec FI Fl hk1 hkn hg').2.1,
    ← Top34.map_range_of_deck γ _ _ (Top34.relPl_deck FI Fl (k - 1) γ hg), ← Top34.map_omegaPerp]
  exact ⟨v, h1, rfl⟩

/-- **`horth` for the canonical negative data** (as `ae_horth_DposC`; proof of
`Top38D.negStageData_DnegC` with `ae_horth_pcoordOf` at the end) -/
theorem ae_horth_DnegC (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {η : Measure (unitAreaLocus A)} [IsFiniteMeasure η]
    (hz : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hc : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2)
    (hF : ∀ᵐ p ∂(I.G.lift η), NFrame ((Top38D.DnegC I7 GD FI Fl hFl k).D η) p) :
    ∀ᵐ p ∂(I.G.lift η), ∀ w ∈ WOf ((Top38D.DnegC I7 GD FI Fl hFl k).D η) p,
      vcOf ((Top38D.DnegC I7 GD FI Fl hFl k).D η) p ⬝ᵥ w = 0 := by
  have : IsFiniteMeasure (id η) := ‹IsFiniteMeasure η›
  obtain ⟨G, hGm, hG0, hG⟩ := exists_goodSet FI Fl Kc Γm Γp η hz hc
  have hGae : ∀ᵐ q ∂(I.G.lift η), q ∈ G := ae_iff.2 hG0
  have hW := fun q (hq : q ∈ G) => wneg_spec FI Fl hk1 hkn (hG q hq).1.1.1
  refine ae_horth_pcoordOf (L := id) I7 GD measurable_id
    ((measurable_ptWneg FI Fl hFl _ _).comp measurable_snd)
    ((measurable_ptWneg FI Fl hFl _ _).comp measurable_snd) measurable_const η hGm hG0
    ?_ ?_ ?_ ?_ (Wf := I.WnegF FI Fl (I.dwn k + 1) k) (Wpf := I.WnegF FI Fl (I.dwn k + 2) (k - 1))
    ?_ hF
  · intro q hq q' hq' hcn
    refine projI_eq_of_range_eq (hW q hq).1.2.ne' (hW q' hq').1.2.ne' ?_
    rw [(hW q hq).1.1, (hW q' hq').1.1,
      range_relPl_eq_of_cn hRd hgap (i := k) hkn (hG q hq).1 (hG q' hq').1 hcn]
  · intro q hq q' hq' hcn
    refine projI_eq_of_range_eq (hW q hq).2.2.ne' (hW q' hq').2.2.ne' ?_
    rw [(hW q hq).2.1, (hW q' hq').2.1,
      range_relPl_eq_of_cn hRd hgap (i := k - 1) (by omega) (hG q hq).1 (hG q' hq').1 hcn]
  · intro q hq
    exact isOrthProj_projI (hW q hq).1.2.ne'
  · intro q hq
    exact isOrthProj_projI (hW q hq).2.2.ne'
  · filter_upwards [hGae] with p hp
    refine ⟨(hG p hp).2.2, rfl, rfl, (hW p hp).1.2, (hW p hp).2.2, ?_, ?_⟩
    · rw [(hW p hp).1.1]
      exact I.dev_snd_mem_omegaPerp FI Fl k (hG p hp).1.1.1
    · rw [(hW p hp).1.1, (hW p hp).2.1]
      refine I.omegaPerp_anti ?_
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simpa using I.range_relPl_le FI Fl (hG p hp).1.1.2.1 (j := j) (by omega)

/-- the frame of `Q = 0` -/
noncomputable def qframeZero (η : Measure (unitAreaLocus A)) : QFrame717 I η 0 where
  ιQ := 0
  hιQ := Function.injective_of_subsingleton _
  hιQK := fun _ => Submodule.zero_mem _
  hQS := by rw [LinearMap.range_zero, bot_inf_eq]

include hFl in
/-- **An instance of `In717StageIn3`: the canonical data of a negative stage `k`, `1 ≤ k ≤ n`**
(tex 2494-2499), at almost every label, for the canonical projection `1 - P_{W⁺}`, given the sheet
atlas `𝒜` (G). Other hypotheses: those of `ae_stageIn3_DposC` (`hRd` (G); `hgap`, `hRν`, `hcomplν`;
labels (D)). No hypothesis on the support of `μ`. -/
theorem ae_stageIn3_DnegC (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    (hbind : ν = ν.bind lab) (hP : ∀ᵐ z ∂ν, IsProbabilityMeasure (lab z))
    (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcomplν : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2) {S : Set (Measure (unitAreaLocus A))}
    (hatom : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ x ∂(lab z), lab x = lab z)
    (𝒜 : SheetAtlas I.G) (φ : (Fin (I.dwn k + 1) → ℝ) → ℝ≥0∞) :
    ∀ᵐ z ∂ν, lab z ∈ S →
      Nonempty (In717StageIn3 (pfOfCn fun b => 1 - PnegC I7 GD FI Fl ν k b)
        (Top38D.DnegC I7 GD FI Fl hFl k).D lab (lab z) φ) := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hRl := ae_ae_of_bind ν lab hlab hbind hRν
  have hcl := ae_ae_of_bind ν lab hlab hbind hcomplν
  have hfin : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z) := hP.mono fun _ _ => inferInstance
  have hgoodL : ∀ᵐ η ∂(ν.map lab), IsFiniteMeasure η ∧ ∀ᵐ x ∂η,
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x ∧
        ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC :=
    Top38D.ae_map_goodLabels hlab hbind hfin (hRν.and hcomplν)
  have hD : ∀ᵐ z ∂ν, I.NegData FI Kc Γm Γp Fl k (lab z)
      ((Top38D.DnegC I7 GD FI Fl hFl k).D (lab z)) :=
    ae_of_ae_map hlab.aemeasurable
      (Top38D.negStageData_DnegC I7 GD FI Fl hFl Kc Γm Γp hRd hgap hgoodL hk1 hkn)
  have H := stageFrames_DnegC I7 GD FI Fl hFl Kc Γm Γp hRd hgap hlab hbind hfin hRν hcomplν hk1 hkn
    hatom hD
  filter_upwards [H.hF, H.hP, hRl, hcl, hD, hfin,
    ae_peq_neg I7 GD FI Fl hFl Kc Γm Γp hRd hgap hlab hbind hRν hcomplν hk1 hkn]
    with z h1 h2 h3 hc3 h4 h5 h6 hzS
  have := h5
  have hbase : ∀ᵐ p ∂(I.G.lift (lab z)), I.BaseGood FI Fl (I.G.pr p) :=
    I.ae_lift_of_ae (lab z) (h3.mono fun x hx p hp => hp ▸ hx.1)
  obtain ⟨hW, he⟩ := hW_he_neg FI Fl Kc Γm Γp hk1 hkn h4 hbase
    (fun q => (DnegC_Z0 FI Fl I7 GD hFl k (lab z) q).1)
    (fun q => (DnegC_Z0 FI Fl I7 GD hFl k (lab z) q).2) (h1 hzS)
  have hι : ∀ v : Fin 0 → ℝ, ((Top38D.DnegC I7 GD FI Fl hFl k).D (lab z)).ιQ *ᵥ v = 0 := fun v => by
    rw [Subsingleton.elim v 0, Matrix.mulVec_zero]
  exact ⟨{ hG := by
             filter_upwards [h1 hzS, h2 hzS] with p a b
             exact ⟨a, b.1.trans b.2.symm⟩
           hQK := fun v => by rw [hι]; exact Submodule.zero_mem _
           hW := hW
           he := he
           hPidem := Eventually.of_forall fun p => pidem_neg I7 GD FI Fl ν k (Z0 I p)
           hPeq := h6
           QF := qframeZero (lab z)
           hQF := LinearMap.ext fun v => (hι v).symm
           𝒜 := 𝒜
           horth := ae_horth_DnegC I7 GD FI Fl hFl Kc Γm Γp hRd hgap h3 hc3 hk1 hkn (h1 hzS) }⟩

end Negative

end Sat6L717
end Thm18
end RationalBilliards
