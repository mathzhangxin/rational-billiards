/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.EnlargedIncidenceFit
import RationalBilliards.Sec10_Mixed.MixedVectorUnit

/-!
# The enlarged plaques of the mixed case

The hypotheses `EnlFacts` of `Sat10IncEnl` are derived here from what the mixed case has at the
labels of every visit: the paper's coordinate data (`CaseQFree.PosDataQ`) and section volume along
`W_ℓ + ℝ(v̂ + z₀)` on almost every larger coset (`CosetSec.SecAtQ`, Lemmas 7.14 and 7.16).

* `FrameAt`: at a point, the frame `(y, A, e, ι_Q)` is direct, orthogonal to `y`, and `W` is the
  plane of `(y, A)` in section coordinates; `ae_frameAt_posQ` proves it from `PosDataQ`;
* `FrameAt.finrank`, `FrameAt.emix_notMem`: **`dim W = dim` of the frame, and `v̂ + z₀ ∉ W`** (tex
  4111–4117);
* `enlMix`: the enlarged plaques with direction `v̂ + z₀` at the larger coset of the point;
  `enlFacts_mix`, `ae_enlFacts_mix`: `EnlFacts` at one label and at the labels of every visit;
* `enlIncP_vecL`: the incidence inputs of the enlarged planes with this vector.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat10Inc

open GeomCharts GeomAtlas Dynamics Moduli Thm18 StratumCharts StratumDisc2
open PlaqueLabel PatchCharts StageIncV3 GeomCoords Thm18.MixedCoset StratumInputs Labels
open Thm18.CaseQFree StageChartsV2 Thm18.CD2 Sat11Mix

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {dw dq dq' : ℕ}

/-! ## The frame at a point -/

/-- (D) **the frame `(y, A, e, ι_Q)` at a point and the plane `W` in section coordinates** (tex
2470–2476, 4111–4117) -/
def FrameAt (Dl : I.CoordData dw dq) (W : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (q : I.G.Mt) : Prop :=
  Dl.Full q ∧ (∀ c, I.G.V.Ωf (Dl.Z q *ᵥ c) (I.G.dev q).2 = 0) ∧
    W (I.G.comp q) = (LinearMap.range (Mw Dl q).mulVecLin).comap (I.G.secι (I.G.comp q))

namespace FrameAt

variable {Dl : I.CoordData dw dq} {W : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {q : I.G.Mt}

lemma range_le (h : FrameAt Dl W q) (hq : I.G.comp q ∈ I.G.completeC) :
    LinearMap.range (Mw Dl q).mulVecLin ≤ LinearMap.range (I.G.secι (I.G.comp q)) := by
  obtain ⟨hι, hxy, hιy, -⟩ := I.G.sec_spec hq
  rintro _ ⟨c, rfl⟩
  rw [I.G.range_ι_eq hι hxy hιy]
  show I.G.V.Ωf (Mw Dl q *ᵥ c) (I.G.secY (I.G.comp q)) = 0
  rw [Mw_mulVec_eq_Z, I.G.secY_comp hq]
  exact h.2.1 _

/-- the plane has the dimension of the frame `(y, A)` -/
theorem finrank (h : FrameAt Dl W q) (hq : I.G.comp q ∈ I.G.completeC) :
    Module.finrank ℝ (W (I.G.comp q)) = dw + 1 := by
  have hι := (I.G.sec_spec hq).1
  have h1 : (W (I.G.comp q)).map (I.G.secι (I.G.comp q)) = LinearMap.range (Mw Dl q).mulVecLin := by
    rw [h.2.2, Submodule.map_comap_eq, inf_eq_right.2 (h.range_le hq)]
  rw [(Submodule.equivMapOfInjective _ hι _).finrank_eq, h1,
    LinearMap.finrank_range_of_inj (f := (Mw Dl q).mulVecLin) (Mw_injective Dl h.1)]
  simp

/-- **the new direction `v̂ + z₀` is not in the stage plane** (tex 4111–4117: the vector of the last
quotient): its scalar coordinate is `1` -/
theorem emix_notMem (h : FrameAt Dl W q) (hq : I.G.comp q ∈ I.G.completeC)
    (D : CDQ.CoordDataQ Dl dq') : emixOf D (Dl.qc q) ∉ W (I.G.comp q) := by
  intro hm
  rw [h.2.2, Submodule.mem_comap, secι_emixOf D hq h.2.1, mixQ_eq_Z] at hm
  obtain ⟨c, hc⟩ := hm
  have h1 : Dl.Z q *ᵥ cz 0 0 c = Dl.Z q *ᵥ cmvQ dw (D.lq (Dl.qc q)) := by
    rw [← Mw_mulVec_eq_Z]; exact hc
  have h2 := congrArg (Dl.Lm q *ᵥ ·) h1
  simp only [Dl.Lm_Z_mulVec h.1] at h2
  have h3 := congrFun h2 (Sum.inr (Sum.inl ()))
  simp [cz, cmvQ] at h3

/-- the same in the unit of the paper -/
theorem emixU_notMem (h : FrameAt Dl W q) (hq : I.G.comp q ∈ I.G.completeC)
    (D : CDQ.CoordDataQ Dl dq') : emixU D (Dl.qc q) ∉ W (I.G.comp q) := fun hm =>
  h.emix_notMem hq D (by
    have h1 := (W (I.G.comp q)).smul_mem (unitS (relQ D (Dl.qc q)))⁻¹ hm
    rwa [emixU, smul_smul, inv_mul_cancel₀ (unitS_pos _).ne', one_smul] at h1)

/-- **displacements in the enlarged plane keep the larger coset** (tex 4117–4119) -/
theorem qc_add (h : FrameAt Dl W q) (hq : I.G.comp q ∈ I.G.completeC) (D : CDQ.CoordDataQ Dl dq')
    {v : Fin (I.G.V.dV - 1) → ℝ}
    (hv : v ∈ W (I.G.comp q) ⊔ Submodule.span ℝ {emixOf D (Dl.qc q)})
    (s : Fin (I.G.V.dV - 1) → ℝ) :
    Dl.qc (I.G.Φ (I.G.comp q) (s + v)) = Dl.qc (I.G.Φ (I.G.comp q) s) := by
  have hM : Dl.Mm (I.G.Φ (I.G.comp q) 0) = Dl.Mm q :=
    Dl.Mm_eq_of_comp (I.G.comp_Φ _ hq 0)
  have hv' : Dl.Mm (I.G.Φ (I.G.comp q) 0) *ᵥ I.G.secι (I.G.comp q) v = 0 := by
    obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [h.2.2, Submodule.mem_comap] at hw
    obtain ⟨c, hc⟩ := hw
    have h1 : I.G.secι (I.G.comp q) w = Dl.Z q *ᵥ cz 0 0 c := by
      rw [← Mw_mulVec_eq_Z]; exact hc.symm
    rw [hM, map_add, map_smul, secι_emixOf D hq h.2.1, mixQ_eq_Z, h1, Matrix.mulVec_add,
      Matrix.mulVec_smul, Dl.Mm_Z_mulVec h.1, Dl.Mm_Z_mulVec h.1, smul_zero, add_zero]
  rw [CosetSec.qc_Φ Dl hq, CosetSec.qc_Φ Dl hq, CosetSec.qpS_add Dl hq hv']

end FrameAt

/-- **`FrameAt` for the paper's data of a positive stage** (tex 2457–2482; `W_ℓ = span(y, S, Ê_ℓ)`)
-/
theorem ae_frameAt_posQ (I7 : Sec7Inputs I.G) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) (hRdc : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1)) {s ℓ : ℕ}
    (hℓ : ℓ < (I.G.V.N - 2) / 2) {η : Measure (unitAreaLocus A)} [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hs : Module.finrank ℝ (I.relStab η) = s) {Dl : I.CoordData (s + ℓ) (I.G.V.r - s)}
    (hD : PosDataQ FI Fl Kc Γm Γp s ℓ η Dl) :
    ∀ᵐ q ∂(I.G.lift η), I.G.comp q ∈ I.G.completeC →
      FrameAt Dl (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) q := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p) :=
    StratumCharts.ae_lift_of_ae I.G η (hRd.mono fun x hx => hx.1)
  have hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p' := fun p p' h h' hpp =>
    hRdc 0 p p' h h' (by rw [neg_zero, SL2.aSL_zero, one_smul]; exact hpp.symm)
  filter_upwards [CanonPlanes.ae_frame_posQ FI Fl Kc Γm Γp hℓ hs hD hbase,
    CanonPlanes.ae_gWpos_eq_comap FI Fl Kc Γm Γp I7 hR hgap η hRd hℓ.le, hD.2] with
    q h1 h2 h3 hq
  refine ⟨h1.1, h1.2.1, ?_⟩
  rw [h2 hq, ← I.range_WposF FI Fl hs]
  congr 1
  symm
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨c, rfl⟩
    show Mw Dl q *ᵥ c ∈ _
    rw [Mw_mulVec]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (h3.1.1 _)
    rw [I.range_WposF FI Fl hs, StratumInputs.relPl, range_snocCol]
    exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · rw [LinearMap.finrank_range_of_inj (f := (Mw Dl q).mulVecLin) (Mw_injective Dl h1.1)]
    exact (LinearMap.finrank_range_le _).trans (by simp)

/-- the enlarged planes do not depend on the unit of the vector -/
lemma Wsup_emixU (W : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) {Dl : I.CoordData dw dq}
    (Dq : CDQ.CoordDataQ Dl dq') : CosetSec.Wsup W (emixU Dq) = CosetSec.Wsup W (emixOf Dq) := by
  funext c
  simp only [CosetSec.Wsup, span_emixU]

/-- section volume on the larger cosets depends on the planes at almost every point only -/
theorem secAtQ_congr (I7 : Sec7Inputs I.G) {η : Measure (unitAreaLocus A)} [IsFiniteMeasure η]
    {W W' : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {Dl : I.CoordData dw dq}
    {ε : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ}
    (h : ∀ᵐ q ∂(I.G.lift η), I.G.comp q ∈ I.G.completeC → W' (I.G.comp q) = W (I.G.comp q))
    (hs : CosetSec.SecAtQ Dl (CosetSec.Wsup W ε) η) :
    CosetSec.SecAtQ Dl (CosetSec.Wsup W' ε) η := by
  have := I7.measurableEq
  intro β κ' hβ hdis
  filter_upwards [hs β κ' hβ hdis, CosetSec.ae_base_of_ae_pts hdis
    (P := fun b => b ∈ I.G.completeC → W' b = W b) h] with b h1 h2 hb
  obtain ⟨νa, θa, hd, hf⟩ := h1 hb
  by_cases h0 : κ' b = 0
  · have hz : I.G.secLeaf κ' b = 0 := by rw [Cover.secLeaf, h0]; exact Measure.comap_zero _
    refine ⟨νa, θa, hd, ?_⟩
    have h3 : ∀ᵐ a ∂νa, θa a univ = 0 := by
      have h4 := hd.measure_eq univ MeasurableSet.univ
      rw [hz, FunLike.coe_zero, Pi.zero_apply] at h4
      exact (lintegral_eq_zero_iff (hd.measurable_leaf _ MeasurableSet.univ)).1 h4.symm
    filter_upwards [h3] with a ha
    rw [Measure.measure_univ_eq_zero.1 ha]
    exact flatAlong_of_map_add_eq _ _ fun v _ => Measure.map_zero _
  · refine ⟨νa, θa, hd, hf.mono fun a ha => ?_⟩
    have e : CosetSec.Wsup W' ε (b, a) = CosetSec.Wsup W ε (b, a) := by
      simp only [CosetSec.Wsup, h2 h0 hb]
    rw [e]; exact ha

/-! ## The enlarged plaques of the mixed case -/

section Mix

variable {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **the direction `v̂ + z₀` at a point**: at the ergodic label of the point, on its larger coset
(tex 4111–4117) -/
noncomputable def eMix (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Dl : Measure (unitAreaLocus A) → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')
    (q : I.G.Mt) : Fin (I.G.V.dV - 1) → ℝ :=
  emixU (Dq (lab (I.G.pr q))) ((Dl (lab (I.G.pr q))).qc q)

/-- **the direction is a measurable choice** (D; tex 4111–4112) when the coordinate data are
jointly measurable in the label and the point (`CaseParam.PCoord`) and so is the line (tex
2592–2595: it is a function of the label and the larger coset) -/
theorem measurable_eMix (GD : GeomData I) (hlab : Measurable lab)
    (Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) dw dq)
    (Dq : ∀ η, CDQ.CoordDataQ (Pc.D η) dq')
    (hlq : Measurable fun x : Measure (unitAreaLocus A) × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) =>
      (Dq x.1).lq x.2) : Measurable (eMix lab Pc.D Dq) := by
  have hη : Measurable fun q : I.G.Mt => lab (I.G.pr q) := hlab.comp I.G.pr_cont.measurable
  have hq : Measurable fun q : I.G.Mt => (lab (I.G.pr q), q) := hη.prodMk measurable_id
  have h1 : Measurable fun q : I.G.Mt => (Pc.D (lab (I.G.pr q))).e (I.G.Φ (I.G.comp q) 0) :=
    Pc.measurable_e.comp (hη.prodMk (GD.jointΦ.comp (I.G.measurable_comp.prodMk measurable_const)))
  have h2 : Measurable fun q : I.G.Mt => (Pc.D (lab (I.G.pr q))).ιQ *ᵥ
      (Dq (lab (I.G.pr q))).lq ((Pc.D (lab (I.G.pr q))).qc q) :=
    CoordData.measurable_mulVec_gen (Pc.measurable_ιQ.comp hη)
      (hlq.comp (hη.prodMk (Pc.measurable_qcP.comp hq)))
  exact (measurable_unitS.comp h2).smul
    (CoordData.measurable_mulVec_gen ((measurable_secInv GD).comp I.G.measurable_comp) (h1.add h2))

/-- the enlarged plaques of the mixed case; `hme` (D, `measurable_eMix`): the direction is a
measurable choice ("with an orientation fixed measurably by `η`", tex 4111–4112) -/
noncomputable def enlMix (D : AtlasData I.G lab Wst p)
    (Dl : Measure (unitAreaLocus A) → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')
    (hme : Measurable (eMix lab Dl Dq)) {L : ℝ} (hL : 0 < L) : EnlIn D :=
  { e := eMix lab Dl Dq, he := hme, L := L, hL := hL }

variable {D : AtlasData I.G lab Wst p} {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {hme : Measurable (eMix lab Dl Dq)} {L : ℝ} {hL : 0 < L}

/-- **`EnlFacts` at one label** (tex 4102–4124) -/
theorem enlFacts_mix {η : Measure (unitAreaLocus A)} (hη : IsProbabilityMeasure η)
    (hself : ∀ᵐ x ∂η, lab x = η) (hp : p = dw + 1)
    (hfr : ∀ᵐ q ∂(I.G.lift η), I.G.comp q ∈ I.G.completeC → FrameAt (Dl η) (Wst η) q)
    (hvol : CosetSec.SecAtQ (Dl η) (CosetSec.Wsup (Wst η) (emixOf (Dq η))) η) :
    EnlFacts (enlMix D Dl Dq hme hL) η := by
  refine ⟨hη, hself, dw, dq, Dl η, emixU (Dq η), by rwa [Wsup_emixU], ?_⟩
  filter_upwards [hfr, StratumCharts.ae_lift_of_ae I.G η hself] with q h1 h2 hq
  have e1 : (enlMix D Dl Dq hme hL).e q = emixU (Dq η) ((Dl η).qc q) := by
    show emixU (Dq (lab (I.G.pr q))) ((Dl (lab (I.G.pr q))).qc q) = _
    rw [h2]
  exact ⟨e1, by rw [e1]; exact (h1 hq).emixU_notMem hq (Dq η), by rw [(h1 hq).finrank hq, hp]⟩

/-- **`EnlFacts` at the labels of every visit** (tex 4102–4124, 4279, 4408–4416). Hypotheses:
`hRd` (G); `hU, h₀, hE` (D: `ν` horocycle invariant, `lab` labels every earlier law); `hRν`; `hgap`
(Theorem 5.1); `hpos` (D: coordinate data at the labels of every earlier law, tex 2457–2482; they
exist, `Sec07_Leaves/StageDataMeasurable.lean`); `hW` (D: the planes of the atlas are the stage
planes, tex 2470);
`hvol` (section volume along the enlarged planes at the labels of every visit, Lemmas 7.14, 7.16)
-/
theorem ae_enlFacts_mix (I7 : Sec7Inputs I.G) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1)) {s ℓ : ℕ}
    (hℓ : ℓ < (I.G.V.N - 2) / 2) {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (h₀ : IsLabelling ν lab)
    (hE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    {Dl : Measure (unitAreaLocus A) → I.CoordData (s + ℓ) (I.G.V.r - s)}
    {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {hme : Measurable (eMix lab Dl Dq)} {L : ℝ} {hL : 0 < L}
    (hp : p = s + ℓ + 1) {S : Set (Measure (unitAreaLocus A))}
    (hSs : ∀ᵐ ζ ∂ν, lab ζ ∈ S → Module.finrank ℝ (I.relStab (lab ζ)) = s)
    (hpos : ∀ j : ℕ, ∀ᵐ z ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      Module.finrank ℝ (I.relStab (lab z)) = s → PosDataQ FI Fl Kc Γm Γp s ℓ (lab z) (Dl (lab z)))
    (hW : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, ∀ᵐ q ∂(I.G.lift (bwd j (lab ζ))),
      I.G.comp q ∈ I.G.completeC → Wst (bwd j (lab ζ)) (I.G.comp q) =
        I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (bwd j (lab ζ)) (I.G.comp q))
    (hvol : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ,
      CosetSec.SecAtQ (Dl (lab (SL2.aSL (-(j : ℝ)) • ζ)))
        (CosetSec.Wsup (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (lab (SL2.aSL (-(j : ℝ)) • ζ)))
          (emixOf (Dq (lab (SL2.aSL (-(j : ℝ)) • ζ))))) (lab (SL2.aSL (-(j : ℝ)) • ζ))) :
    ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, EnlFacts (enlMix D Dl Dq hme hL) (bwd j (lab ζ)) := by
  have hpos' : ∀ᵐ ζ ∂ν, ∀ j : ℕ,
      Module.finrank ℝ (I.relStab (lab (SL2.aSL (-(j : ℝ)) • ζ))) = s →
        PosDataQ FI Fl Kc Γm Γp s ℓ (lab (SL2.aSL (-(j : ℝ)) • ζ))
          (Dl (lab (SL2.aSL (-(j : ℝ)) • ζ))) :=
    ae_all_iff.2 fun j => ae_of_ae_map (measurable_aSL j).aemeasurable (hpos j)
  filter_upwards [hpos', label_at_visit h₀ hE, ae_self_visit hU h₀ hE, ae_visit_of_ae hU h₀ hE hRν,
    hSs, hW, hvol] with ζ h1 h2 h3 h4 h5 h6 h7 hζ j
  have h8 := h7 hζ j
  have h9 := h1 j
  rw [h2 j] at h8 h9
  have hs : Module.finrank ℝ (I.relStab (bwd j (lab ζ))) = s := by
    rw [bwd, FlagFlow.relStab_map_aSL]; exact h5 hζ
  have := (h3 j).1
  refine enlFacts_mix (h3 j).1 (h3 j).2 hp ?_ (secAtQ_congr I7 (h6 hζ j) h8)
  filter_upwards [ae_frameAt_posQ I7 FI Fl Kc Γm Γp hRd hgap hℓ (h4 j) hs (h9 hs), h6 hζ j] with
    q hq1 hq2 hq
  exact ⟨(hq1 hq).1, (hq1 hq).2.1, by rw [hq2 hq]; exact (hq1 hq).2.2⟩

/-! ### The vector of the enlarged plane from the stored label -/

/-- **the vector `v̂ + z₀` of a plaque label, read from the ergodic label stored in it** (tex
4112–4115; "its label `η`", Definition 8.1), on the larger coset of the base point of the plaque -/
noncomputable def vecL (D : AtlasData I.G lab Wst p)
    (Dl : Measure (unitAreaLocus A) → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')
    (a : ℕ × Code I.G) : Fin I.G.V.dV → ℝ :=
  mixU (Dq (D.lbl a.2)) (I.G.Φ (D.cmpOf a.2) a.2.2.1)

/-- it is the vector `Sat11Mix.vecU` of the tests, read at the label stored in the plaque label -/
theorem vecU_atl (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (D : AtlasData I.G lab Wst p)
    (Dl : Measure (unitAreaLocus A) → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') :
    vecU I (atl D Wf) D.lbl Dl Dq = vecL D Dl Dq := by
  funext a
  have h : (atl D Wf).plaqueEv (a.2, 0) = I.G.Φ (D.cmpOf a.2) a.2.2.1 := by
    show I.G.Φ (D.cmpOf a.2) (a.2.2.1 + D.Lsec a.2 0) = _
    rw [map_zero, add_zero]
  exact congrArg (mixU (Dq (D.lbl a.2))) h

/-- one plaque label: same component and ergodic label as the point, base point in the enlarged
section of the point -/
lemma vecL_eq {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC)
    (hfr : FrameAt (Dl (lab (I.G.pr q))) (Wst (lab (I.G.pr q))) q) (a : ℕ × Code I.G)
    (hl : D.lbl a.2 = lab (I.G.pr q)) (hc : D.cmpOf a.2 = I.G.comp q)
    {v : Fin (I.G.V.dV - 1) → ℝ} (hv : v ∈ Wst (lab (I.G.pr q)) (I.G.comp q) ⊔
      Submodule.span ℝ {eMix lab Dl Dq q}) (hw : a.2.2.1 + v = D.wq q) :
    vecL D Dl Dq a = I.G.secι (I.G.comp q) (eMix lab Dl Dq q) := by
  rw [eMix, span_emixU] at hv
  have h1 := hfr.qc_add hq (Dq (lab (I.G.pr q))) hv a.2.2.1
  rw [hw, EnlIn.Φ_wq D hq] at h1
  rw [vecL, eMix, secι_emixU _ hq hfr.2.1, hl, hc]
  show unitS (relQ (Dq _) _) • ((Dl _).e _ + (Dl _).ιQ *ᵥ (Dq _).lq _) =
    unitS (relQ (Dq _) _) • ((Dl _).e _ + (Dl _).ιQ *ᵥ (Dq _).lq _)
  rw [← h1, (Dl _).const_e _ q (I.G.comp_Φ _ hq _)]

/-- a combination of the stage frame is in the stage plane -/
lemma sh_mem (D : AtlasData I.G lab Wst p) {q : I.G.Mt}
    (hdim : Module.finrank ℝ (Wst (lab (I.G.pr q)) (I.G.comp q)) = p) (t : Fin p → ℝ) :
    sh (D.frq q) D.L t ∈ Wst (lab (I.G.pr q)) (I.G.comp q) := by
  rw [← D.F.span _ _ hdim]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

/-- **the tie `hvec'` with the stored label**: at every point with the frame -/
theorem vecL_codeOf {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC) (hp : p = dw + 1)
    (hfr : FrameAt (Dl (lab (I.G.pr q))) (Wst (lab (I.G.pr q))) q) (j : ℕ) :
    vecL D Dl Dq (j, D.codeOf q) = I.G.secι (I.G.comp q) (eMix lab Dl Dq q) :=
  vecL_eq hq hfr _ (D.lbl_codeOf hq) (D.cmpOf_codeOf q)
    (Submodule.mem_sup_left (sh_mem D ((hfr.finrank hq).trans hp.symm) (D.zq q))) D.w0q_add

/-- **the tie `hvec` with the stored label**, for the plaque of the stage plane in the enlarged
plaque of the point (`EnlIn.alC`) -/
theorem vecL_alC (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) {q : I.G.Mt}
    (hq : I.G.comp q ∈ I.G.completeC) (hP : lab (I.G.pr q) univ = 1) (hp : p = dw + 1)
    (hfr : FrameAt (Dl (lab (I.G.pr q))) (Wst (lab (I.G.pr q))) q) (j : ℕ) :
    vecL D Dl Dq (j, EnlIn.alC (D := D) ((enlMix D Dl Dq hme hL).rd q).1) =
      I.G.secι (I.G.comp q) (eMix lab Dl Dq q) := by
  classical
  have : IsProbabilityMeasure (lab (I.G.pr q)) := ⟨hP⟩
  have h1 : D.lbl (EnlIn.alC (D := D) ((enlMix D Dl Dq hme hL).rd q).1) = lab (I.G.pr q) := by
    simp only [AtlasData.lbl, EnlIn.alC, ↓reduceIte]
    exact D.LC.dec_code _ this
  have h2 := (enlMix D Dl Dq hme hL).wq_eq_chart Wf hP
  rw [EnlIn.Lsec_alC _ Wf hP] at h2
  refine vecL_eq hq hfr _ (v := sh (D.frq q) D.L (fun k => (enlMix D Dl Dq hme hL).zcC
      ((enlMix D Dl Dq hme hL).rd q) k.castSucc) + (enlMix D Dl Dq hme hL).zcC
        ((enlMix D Dl Dq hme hL).rd q) (Fin.last p) • eMix lab Dl Dq q) h1
    ((enlMix D Dl Dq hme hL).cmp_alC Wf q)
    (Submodule.add_mem_sup (sh_mem D ((hfr.finrank hq).trans hp.symm) _)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))) ?_
  · exact (add_assoc _ _ _).symm.trans h2

end Mix

section Fit

open Metric
open StageChartsV2 StageForecastV3
open StageMixedV7 StageGraphObjs LabelMeas
open MixedForecast MixedCase StratumMixed MixedAssembly StageMixedV6
open Dynamics Moduli StratumCharts StageCodingV3 StageIncV3 StageLossV4
open StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageGoodBlocks StageDiscV7
open CDQ DiscreteBuilder
open DiscreteLoss PatchCharts DiscreteBuilder21 MixRel21 Sat7Mix Sat9Mix
open GeomCharts GeomAtlas MixRel22

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {D : AtlasData I.G lab Wst p}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- **The incidence inputs of the enlarged planes with the vector read from the stored label** (tex
3651–3673, 4111–4132, 4408–4416): the ties `hvec, hvec'` and the transversality `hres` of
`enlIncP_vec` are proved from the frame of the coordinate data at the retained points (`hfr`, D: it
holds at almost every point, `ae_frameAt_posQ`) -/
theorem enlIncP_vecL
    {Bst : ℝ} {Rc : ChartRestV2 (atl D Wf) (stageMeas ν lab S) (StageMixedV6.W0 A) Bst}
    {𝒞 : Type} [Countable 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
    {cell : ℕ → ℕ → ℤ → (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) → 𝒞}
    {hcell : ∀ N j m, Measurable (cell N j m)}
    {binOf : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒞 → Rc.𝒲}
    {hbin : ∀ N j (ζ : unitAreaLocus A),
      ∀ ω ∈ {w | lab w = lab ζ} ∩ (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs j,
        binOf N j ζ (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) cell N j ω) =
          (stageCR (atl D Wf) ν hνM hνC lab S Rc).ψ N j
            ((stageCR (atl D Wf) ν hνM hνC lab S Rc).mj N j ω)
            ((stageCR (atl D Wf) ν hνM hνC lab S Rc).ι j ω).1}
    {K : MixedConstants} {hd : K.dc.d = I.G.V.dV} {Es : Set (unitAreaLocus A)}
    {hE : MeasurableSet Es} {d₀ : ℕ} {O : MixTestObj (stageCR (atl D Wf) ν hνM hνC lab S Rc) d₀}
    {Tp : MixPar} {hOK : ∀ j, MeasurableSet {w | O.OK Tp j w}}
    {Gb : ℕ → Set (unitAreaLocus A)} {hGbm : ∀ j, MeasurableSet (Gb j)} {jl : ℕ}
    {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hKc : MeasurableSet Kc}
    {Gs : Set (unitAreaLocus A)} {hGs : MeasurableSet Gs}
    {Bad : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {hBad : MeasurableSet Bad}
    {pm : ℕ} {M : PatchMsg (Pt := ℕ × (atl D Wf).𝒜) (StageMixedV6.W0 A) Bst
      (stageCR (atl D Wf) ν hνM hνC lab S Rc).Hs
      (msgS (stageCR (atl D Wf) ν hνM hνC lab S Rc) cell) lab pm
      ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
    {OKp : Fin M.Kp → ℕ → (ℤ × M.𝒜p) × (ℕ × (atl D Wf).𝒜) → Prop}
    {hOKp : ∀ i j, MeasurableSet {l | OKp i j l}}
    {dw dq dq' : ℕ} {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
    {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {hme : Measurable (eMix lab Dl Dq)} {Lc : ℝ}
    {hLc : 0 < Lc} (hp : p = dw + 1)
    {C : Set (unitAreaLocus A)} {c₀ : ℝ≥0∞} (hc₀ : OuterConstE (enlMix D Dl Dq hme hLc) C c₀)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, EnlFacts (enlMix D Dl Dq hme hLc) (bwd j (lab ζ)))
    {N : ℕ} {Irt γ lam ε C₁ E₀ : ℝ} (hεγ : ε ≤ γ)
    (hrate : Irt ≤ ((p + 1 + 1 : ℕ) : ℝ) + lam)
    (hcpt : ∀ j (ω : unitAreaLocus A),
      ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j → SL2.aSL (-(j : ℝ)) • ω ∈ C)
    (hP : ∀ j (ω : unitAreaLocus A),
      ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j →
          lab (I.G.pr (secAtJ I.G j ω)) univ = 1)
    (hfr : ∀ j (ω : unitAreaLocus A),
      ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j →
        FrameAt (Dl (lab (I.G.pr (secAtJ I.G j ω)))) (Wst (lab (I.G.pr (secAtJ I.G j ω))))
          (secAtJ I.G j ω))
    (hE₀0 : 0 < E₀) (hE₀ : ∀ j (ω : unitAreaLocus A),
      ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j →
          (rinv (D.frq (secAtJ I.G j ω)) ((enlMix D Dl Dq hme hLc).e (secAtJ I.G j ω)))⁻¹ ≤ E₀)
    (R : ℝ) (hterm : ∀ j (ω : unitAreaLocus A),
      ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j →
        ‖(Real.exp (-(j : ℝ)))⁻¹ • (flatAct I
          ((mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).retMat j ω) ∘ₗ
          vecCone (atl D Wf) (vecL D Dl Dq) ((enlMix D Dl Dq hme hLc).al Wf j ω)) (cone1
            ((enlMix D Dl Dq hme hLc).zc j ω))‖ ≤ R)
    {Cc : ℝ} (hCc : 0 < Cc) (hcmp : ∀ j (ω : unitAreaLocus A),
      ω ∈ (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).Ret N j →
        secJac (flatAct I ((mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).retMat j ω) ∘ₗ
          coneV I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2) ≤
        Cc * secJac (flatAct I
          ((mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp).retMat j ω) ∘ₗ
          vecCone (atl D Wf) (vecL D Dl Dq) ((enlMix D Dl Dq hme hLc).al Wf j ω)))
    (hCinc : c₀ * ENNReal.ofReal (((enlMix D Dl Dq hme hLc).L / D.L) ^ p *
      ((enlMix D Dl Dq hme hLc).L * E₀⁻¹))⁻¹ *
      ((p + 1 + 1 : ℕ) : ℝ≥0∞) * volume (closedBall (0 : Ep (p + 1)) R) *
        ENNReal.ofReal (Cc * C₁) ≤ ENNReal.ofReal K.dc.Cinc) :
    Nonempty (EnlIncP (mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp) N Irt γ lam
      (fun j (ω : unitAreaLocus A) => (rows I.G j ω).1)
      (vecCone (atl D Wf) (vecL D Dl Dq))
      (fun j (ω : unitAreaLocus A) => (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)
      (fun j (ω : unitAreaLocus A) =>
        coneV I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2)
      (flatAct I) ε C₁) := by
  set Sk := mixSkel21 I (atl D Wf) ν hνM hνC lab hL S hS Rc cell hcell binOf hbin
        hd hE O Tp hOK hGbm jl hKc hGs hBad M OKp hOKp with hSk
  have hgood : ∀ j (ω : unitAreaLocus A), ω ∈ Sk.Ret N j →
      I.G.comp (secAtJ I.G j ω) ∈ I.G.completeC := fun j ω hω =>
    (((atl D Wf).earlyPt_mem_iff j ω).1 ((PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).1 hω.1)).2
  have hdim : ∀ j (ω : unitAreaLocus A), ω ∈ Sk.Ret N j → Module.finrank ℝ
      (Wst (lab (I.G.pr (secAtJ I.G j ω))) (I.G.comp (secAtJ I.G j ω))) = p := fun j ω hω =>
    ((hfr j ω hω).finrank (hgood j ω hω)).trans hp.symm
  refine enlIncP_vec (vec := vecL D Dl Dq) (enlMix D Dl Dq hme hLc) hc₀ hfacts hεγ hrate hcpt hP
    (fun j ω hω => ?_) hE₀0 hE₀ (fun j ω hω => ?_) (fun j ω hω => ?_) R hterm hCc hcmp hCinc
  · refine resid_ne_zero ?_
    have h1 := D.F.span _ _ (hdim j ω hω)
    show _ ∉ Submodule.span ℝ (range (D.F.fr _ _))
    rw [h1]
    exact (hfr j ω hω).emixU_notMem (hgood j ω hω) _
  · exact vecL_alC Wf (hgood j ω hω) (hP j ω hω) hp (hfr j ω hω) j
  · have h1 : (atl D Wf).earlyPt j ω = D.rd (secAtJ I.G j ω) := by
      have hg := ((atl D Wf).earlyPt_mem_iff j ω).1
        ((PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).1 hω.1)
      classical
      simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]; rfl
    have h2 : (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = (j, D.codeOf (secAtJ I.G j ω)) := by
      show (j, ((atl D Wf).earlyPt j ω).1) = _
      rw [h1, D.rd_of_complete (q := secAtJ I.G j ω) (hgood j ω hω)]
      rfl
    have h3 := vecL_codeOf (D := D) (Dq := Dq) (hgood j ω hω) hp (hfr j ω hω) j
    generalize (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = a at h2 ⊢
    subst h2
    exact h3

end Fit

end Sat10Inc
end RationalBilliards
