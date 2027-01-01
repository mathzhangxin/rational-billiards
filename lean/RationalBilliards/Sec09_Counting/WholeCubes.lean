/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.PatchesCoverHits
import RationalBilliards.Sec08_Matching.PatchCharts
import RationalBilliards.Sec09_Counting.FinitelyManyPatches
import RationalBilliards.Sec10_Mixed.EnlargedCubesInBoxes
import RationalBilliards.Sec08_Matching.BoxesInDomain

/-!
# Whole cubes of marked lifts

`CubeRead`: a reading of the marked cover by labels and cube coordinates (tex 2524), with the case
of the plaques of a stage plane and of the enlarged planes. Over a compact set of points where the
Borel section is continuous, a small cube around an earlier point consists of marked lifts of its
points (tex 2937–2955, 3227, 4279); such a set contains the earlier points up to a small loss
(`exists_regular_ret`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Sat10Inc

open GeomCharts GeomAtlas GeomPatches Dynamics Moduli Thm18 StratumCharts StratumDisc2
open PlaqueLabel PatchCharts StageCodingV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **A reading of the marked cover by labels and cube coordinates** (D; tex 2518–2524, 2937–2945):
`r` the reading, `ev` the point of a label with a coordinate, `cmp` the component of a label, `x₀`,
`wd` the first row of the origin of the cube and its directions -/
structure CubeRead (G : Cover (g := g) (κ := κ) μ) (𝒱 : Type) [MeasurableSpace 𝒱] (p : ℕ) where
  r : G.Mt → 𝒱 × (Fin p → ℝ)
  hr : Measurable r
  ev : 𝒱 × (Fin p → ℝ) → G.Mt
  hev : Measurable ev
  hIb : ∀ q, G.comp q ∈ G.completeC → (r q).2 ∈ Ib p
  ev_r : ∀ q, G.comp q ∈ G.completeC → ev (r q) = q
  cmp : 𝒱 → G.Cmp
  hcmpm : Measurable cmp
  hcmp : ∀ q, G.comp q ∈ G.completeC → cmp (r q).1 = G.comp q
  x₀ : 𝒱 → Fin G.V.dV → ℝ
  wd : 𝒱 → Fin p → Fin G.V.dV → ℝ
  row : ∀ v, cmp v ∈ G.completeC → ∀ z, (G.dev (ev (v, z))).1 = x₀ v + ∑ k, z k • wd v k
  out : 𝒱 × (Fin p → ℝ)
  hout : cmp out.1 ∉ G.completeC

lemma map_sec_eq (G : Cover (g := g) (κ := κ) μ) {H : Set (unitAreaLocus A)} (hH : MeasurableSet H)
    (hHs : H ⊆ μ.support) (hHc : ∀ x ∈ H, G.comp (G.sec x) ∈ G.completeC)
    (η : Measure (unitAreaLocus A)) :
    (η.restrict H).map G.sec = (liftC G η).restrict (G.sec '' H) := by
  have hC : MeasurableSet (G.comp ⁻¹' G.completeC) := G.measurable_comp G.measurableSet_completeC
  have himg : G.sec '' H = fdom G ∩ G.pr ⁻¹' H := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 := G.pr_sec x (hHs hx)
      exact ⟨show G.sec (G.pr (G.sec x)) = G.sec x by rw [h1], show G.pr (G.sec x) ∈ H by rwa [h1]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨_, h2, h1⟩
  have hI : MeasurableSet (G.sec '' H) := by
    rw [himg]; exact measurableSet_fdom.inter (G.pr_cont.measurable hH)
  ext F hF
  rw [Measure.map_apply G.sec_meas hF, Measure.restrict_apply (G.sec_meas hF),
    Measure.restrict_apply hF, liftC, Measure.restrict_apply (hF.inter hI),
    G.lift_apply η _ ((hF.inter hI).inter hC), ← lintegral_indicator_one ((G.sec_meas hF).inter hH)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ G.sec ⁻¹' F ∩ H
  · rw [indicator_of_mem hx, Pi.one_apply]
    have he : G.pr ⁻¹' {x} ∩ (F ∩ G.sec '' H ∩ G.comp ⁻¹' G.completeC) = {G.sec x} := by
      ext q
      constructor
      · rintro ⟨hq, ⟨-, y, hy, rfl⟩, -⟩
        have : y = x := (G.pr_sec y (hHs hy)).symm.trans hq
        rw [this]; exact mem_singleton _
      · rintro rfl
        exact ⟨G.pr_sec x (hHs hx.2), ⟨hx.1, mem_image_of_mem _ hx.2⟩, hHc x hx.2⟩
    rw [he, encard_singleton]; rfl
  · rw [indicator_of_notMem hx]
    have he : G.pr ⁻¹' {x} ∩ (F ∩ G.sec '' H ∩ G.comp ⁻¹' G.completeC) = ∅ := by
      ext q
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨hq, ⟨hqF, y, hy, rfl⟩, -⟩
      have : y = x := (G.pr_sec y (hHs hy)).symm.trans hq
      subst this
      exact hx ⟨hqF, hy⟩
    rw [he, encard_empty]; rfl

namespace CubeRead

variable {G : Cover (g := g) (κ := κ) μ} {𝒱 : Type} [MeasurableSpace 𝒱] {p : ℕ}
  (R : CubeRead G 𝒱 p)

/-- **the labels of complete components whose cube consists of marked lifts**, up to a null set (tex
2524, 2943–2945, 3227) -/
def full : Set 𝒱 :=
  {v | R.cmp v ∈ G.completeC ∧ volume {z | z ∈ Ib p ∧ R.ev (v, z) ∉ fdom G} = 0}

lemma measurableSet_full : MeasurableSet R.full := by
  have hm : MeasurableSet {y : 𝒱 × (Fin p → ℝ) | y.2 ∈ Ib p ∧ R.ev (y.1, y.2) ∉ fdom G} :=
    (measurable_snd measurableSet_Ib).inter (R.hev measurableSet_fdom.compl)
  have h1 : Measurable fun v => volume {z | z ∈ Ib p ∧ R.ev (v, z) ∉ fdom G} :=
    measurable_measure_prodMk_left hm
  exact (R.hcmpm G.measurableSet_completeC).inter (h1 (measurableSet_singleton 0))

/-- the points whose marked lift is on a complete component and has its label in `Ap` -/
def hitS (Ap : Set 𝒱) : Set (unitAreaLocus A) :=
  {x | x ∈ μ.support ∧ G.comp (G.sec x) ∈ G.completeC ∧ (R.r (G.sec x)).1 ∈ Ap}

lemma measurableSet_hitS {Ap : Set 𝒱} (hAp : MeasurableSet Ap) : MeasurableSet (R.hitS Ap) :=
  Measure.isClosed_support.measurableSet.inter
    ((G.sec_meas (G.measurable_comp G.measurableSet_completeC)).inter
      ((measurable_fst.comp (R.hr.comp G.sec_meas)) hAp))

open Classical in
/-- **the reading of the earlier point** `sec(a_{-j} ω)` at a hit (tex 2939–2945) -/
noncomputable def rdS (Ap : Set 𝒱) (j : ℕ) (ω : unitAreaLocus A) : 𝒱 × (Fin p → ℝ) :=
  if SL2.aSL (-(j : ℝ)) • ω ∈ R.hitS Ap then R.r (G.sec (SL2.aSL (-(j : ℝ)) • ω)) else R.out

/-- the hit region (tex 2944) -/
def hcS (_R : CubeRead G 𝒱 p) (Ap : Set 𝒱) (_j : ℕ) : Set (𝒱 × (Fin p → ℝ)) := Ap ×ˢ Ib p

lemma measurable_rdS {Ap : Set 𝒱} (hAp : MeasurableSet Ap) (j : ℕ) : Measurable (R.rdS Ap j) := by
  classical
  exact Measurable.ite (measurable_aSL j (R.measurableSet_hitS hAp))
    ((R.hr.comp G.sec_meas).comp (measurable_aSL j)) measurable_const

lemma rdS_of_hit {Ap : Set 𝒱} {j : ℕ} {ω : unitAreaLocus A}
    (h : SL2.aSL (-(j : ℝ)) • ω ∈ R.hitS Ap) :
    R.rdS Ap j ω = R.r (G.sec (SL2.aSL (-(j : ℝ)) • ω)) := by
  classical
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

/-- a source hits the patch exactly when its earlier point is a hit -/
theorem patchHs_rdS {Ap : Set 𝒱} (hAp : Ap ⊆ R.full) (j : ℕ) :
    patchHs (R.rdS Ap) (R.hcS Ap) j = {ω | SL2.aSL (-(j : ℝ)) • ω ∈ R.hitS Ap} := by
  classical
  ext ω
  show R.rdS Ap j ω ∈ R.hcS Ap j ↔ _
  constructor
  · intro h
    by_contra hn
    have h1 : R.rdS Ap j ω = R.out := ite_eq_right_of_eq_false _ _ (eq_false hn)
    rw [h1] at h
    exact R.hout (hAp h.1).1
  · intro h
    rw [R.rdS_of_hit h]
    exact ⟨h.2.2, R.hIb _ h.2.1⟩

/-- **the first row of the marked earlier point is affine in the cube coordinate** (field `hrowC`;
tex 2939–2945, 4131–4132), for the actual rows of the builders -/
theorem rows_eq {Ap : Set 𝒱} (hAp : Ap ⊆ R.full) (j : ℕ) {ω : unitAreaLocus A}
    (h : ω ∈ patchHs (R.rdS Ap) (R.hcS Ap) j) :
    (rows G j ω).1 = R.x₀ (R.rdS Ap j ω).1 + ∑ k, (R.rdS Ap j ω).2 k • R.wd (R.rdS Ap j ω).1 k := by
  rw [R.patchHs_rdS hAp] at h
  rw [R.rdS_of_hit h, ← R.row _ (hAp h.2.2).1, Prod.mk.eta, R.ev_r _ h.2.1]
  rfl

/-- on the counting lift of a label with Lemma 7.4, almost every point of a full cube is a marked
lift -/
theorem ae_mem_fdom {Ap : Set 𝒱} (hAm : MeasurableSet Ap) (hAp : Ap ⊆ R.full)
    {η : Measure (unitAreaLocus A)} (h : RectS (liftC G η) R.r) :
    ∀ᵐ q ∂(liftC G η), (R.r q).1 ∈ Ap → q ∈ fdom G := by
  set B : Set (𝒱 × (Fin p → ℝ)) := (Ap ×ˢ univ) ∩ (R.ev ⁻¹' (fdom G)ᶜ) with hB
  have hBm : MeasurableSet B := (hAm.prod MeasurableSet.univ).inter (R.hev measurableSet_fdom.compl)
  have h0 : liftC G η (R.r ⁻¹' B) = 0 := by
    rw [h B hBm]
    refine (lintegral_congr fun q => ?_).trans lintegral_zero
    rw [secVol, Measure.restrict_apply (measurable_prodMk_left hBm)]
    by_cases hv : (R.r q).1 ∈ Ap
    · exact measure_mono_null (t := {z | z ∈ Ib p ∧ R.ev ((R.r q).1, z) ∉ fdom G})
        (fun z hz => ⟨hz.2, hz.1.2⟩) (hAp hv).2
    · have : Prod.mk (R.r q).1 ⁻¹' B = ∅ := eq_empty_of_forall_notMem fun z hz => hv hz.1.1
      rw [this, empty_inter, measure_empty]
  have hc : ∀ᵐ q ∂(liftC G η), G.comp q ∈ G.completeC :=
    ae_restrict_mem (G.measurable_comp G.measurableSet_completeC)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, hc] with q h1 h2 hv
  by_contra hn
  refine h1 ⟨⟨hv, mem_univ _⟩, ?_⟩
  show R.ev (R.r q) ∈ (fdom G)ᶜ
  rw [R.ev_r q h2]; exact hn

/-- one label: the reading of the hits satisfies Lemma 7.4 -/
theorem rectS_hit {Ap : Set 𝒱} (hAm : MeasurableSet Ap) (hAp : Ap ⊆ R.full)
    {η : Measure (unitAreaLocus A)} (h : RectS (liftC G η) R.r) :
    RectS (η.restrict (R.hitS Ap)) fun x => R.r (G.sec x) := by
  refine RectS.of_map G.sec_meas R.hr ?_
  rw [map_sec_eq G (R.measurableSet_hitS hAm) (fun x hx => hx.1) (fun x hx => hx.2.1)]
  have h1 := h.restrict R.hr hAm
  have hc : ∀ᵐ q ∂(liftC G η), G.comp q ∈ G.completeC :=
    ae_restrict_mem (G.measurable_comp G.measurableSet_completeC)
  have h2 : (G.sec '' R.hitS Ap : Set G.Mt) =ᵐ[liftC G η] R.r ⁻¹' (Ap ×ˢ univ) := by
    filter_upwards [R.ae_mem_fdom hAm hAp h, hc] with q hq hqc
    refine ⟨?_, fun hv => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx.2.2, mem_univ _⟩
    · have h3 : G.sec (G.pr q) = q := hq hv.1
      exact ⟨G.pr q, ⟨G.pr_mem q, by rw [h3]; exact hqc, by rw [h3]; exact hv.1⟩, h3⟩
  rw [Measure.restrict_congr_set h2]
  exact h1

/-- **The field `hflatU` at every visit, for the marked section itself** (tex 2936–2955, 4279):
given the label at a hit the cube coordinate is uniform.  `hrect`: Lemma 7.4 at the labels of every
visit (`LabFacts.rectS`, `EnlFacts.rectS`) -/
theorem flat_sec {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {Ap : Set 𝒱}
    (hAm : MeasurableSet Ap) (hAp : Ap ⊆ R.full) {ν : Measure (unitAreaLocus A)}
    [IsFiniteMeasure ν] (hL : LabelData ν lab) {S : Set (Measure (unitAreaLocus A))}
    (hSm : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (hrect : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, RectS (liftC G (bwd j (lab ζ))) R.r) (j : ℕ) :
    FlatLaw ((stageMeas ν lab S).restrict (patchHs (R.rdS Ap) (R.hcS Ap) j))
      (fun ω => (R.rdS Ap j ω).1) (fun ω => (R.rdS Ap j ω).2) := by
  have hH := R.measurableSet_hitS hAm
  have hT := measurable_aSL (g := g) (κ := κ) (A := A) j
  have hrs : Measurable fun x => R.r (G.sec x) := R.hr.comp G.sec_meas
  have hflat : RectS ((stageMeas ν lab S).restrict (patchHs (R.rdS Ap) (R.hcS Ap) j))
      (R.rdS Ap j) := by
    rw [R.patchHs_rdS hAp]
    have hHT : MeasurableSet {ω : unitAreaLocus A | SL2.aSL (-(j : ℝ)) • ω ∈ R.hitS Ap} := hT hH
    have h1 : RectS ((stageMeas ν lab S).restrict
        {ω : unitAreaLocus A | SL2.aSL (-(j : ℝ)) • ω ∈ R.hitS Ap})
        fun ω => R.r (G.sec (SL2.aSL (-(j : ℝ)) • ω)) := by
      intro E hE
      have hm : Measurable fun ω : unitAreaLocus A =>
          secVol E (R.r (G.sec (SL2.aSL (-(j : ℝ)) • ω))).1 :=
        (measurable_secVol hE).comp (measurable_fst.comp (hrs.comp hT))
      have hE' : MeasurableSet
          ((fun ω : unitAreaLocus A => R.r (G.sec (SL2.aSL (-(j : ℝ)) • ω))) ⁻¹' E) :=
        (hrs.comp hT) hE
      have hF := aemeasurable_labC ν hL.meas hL.atom (S := S)
      rw [Measure.restrict_apply hE', stageMeas_eq_bind ν hL.meas hL.bind hL.atom hSm,
        Measure.bind_apply (hE'.inter hHT) hF, ← lintegral_indicator hHT,
        Measure.lintegral_bind hF (hm.indicator hHT).aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_facts_stage hL hSm
        (Q := fun η => ∀ j : ℕ, RectS (liftC G (bwd j η)) R.r) hrect] with ζ h
      rw [lintegral_indicator hHT, ← Measure.restrict_apply hE']
      have h2 := R.rectS_hit hAm hAp (h.2 j)
      have h3 : (bwd j (labC lab ζ)).restrict (R.hitS Ap) =
          ((labC lab ζ).restrict {ω | SL2.aSL (-(j : ℝ)) • ω ∈ R.hitS Ap}).map
            fun y => SL2.aSL (-(j : ℝ)) • y := Measure.restrict_map hT hH
      rw [h3] at h2
      exact RectS.of_map hT hrs h2 E hE
    refine h1.congr ?_
    exact ae_restrict_of_forall_mem hHT fun ω hω => R.rdS_of_hit hω
  exact hflat.flatLaw (R.measurable_rdS hAm j)

/-! ### The fields `X₀p, Wrp, hrowC` -/

/-- **the origin of the cube of a label**, as a Borel function of the label (tex 3470–3471) -/
noncomputable def org (v : 𝒱) : Fin G.V.dV → ℝ := (G.dev (R.ev (v, 0))).1

/-- **the directions of the cube of a label**, as Borel functions of the label -/
noncomputable def dirc (v : 𝒱) (k : Fin p) : Fin G.V.dV → ℝ :=
  (G.dev (R.ev (v, Pi.single k 1))).1 - R.org v

lemma measurable_org : Measurable R.org :=
  measurable_fst.comp (G.dev_cont.measurable.comp (R.hev.comp (measurable_id.prodMk
    measurable_const)))

lemma measurable_dirc (k : Fin p) : Measurable fun v => R.dirc v k :=
  (measurable_fst.comp (G.dev_cont.measurable.comp (R.hev.comp (measurable_id.prodMk
    measurable_const)))).sub R.measurable_org

lemma org_eq {v : 𝒱} (hv : R.cmp v ∈ G.completeC) : R.org v = R.x₀ v := by
  rw [org, R.row v hv]; simp

lemma dirc_eq {v : 𝒱} (hv : R.cmp v ∈ G.completeC) (k : Fin p) : R.dirc v k = R.wd v k := by
  rw [dirc, R.org_eq hv, R.row v hv]
  simp [Pi.single_apply]

/-- **the fields `X₀p, hX₀p, Wrp, hWrp, hrowC` of the patch layer** (tex 2939–2945, 3470–3471), in
the coordinates `Fin K.d` of the builders, for the rows of the marked section -/
theorem hrowC_fit {K : DiscreteAssembly.DiscreteConstants} (hd : K.d = G.V.dV) {Ap : Set 𝒱}
    (hAp : Ap ⊆ R.full) (j : ℕ) {ω : unitAreaLocus A}
    (h : ω ∈ patchHs (R.rdS Ap) (R.hcS Ap) j) :
    MixedForecast.cubeRow (WithLp.toLp 2 (rowCast G hd (R.org (R.rdS Ap j ω).1)))
      (fun k => WithLp.toLp 2 (rowCast G hd (R.dirc (R.rdS Ap j ω).1 k))) (R.rdS Ap j ω).2 =
        (WithLp.toLp 2 (rowCast G hd (rows G j ω).1) : EuclideanSpace ℝ (Fin K.d)) := by
  have hc : R.cmp (R.rdS Ap j ω).1 ∈ G.completeC := (hAp h.1).1
  rw [R.rows_eq hAp j h, R.org_eq hc]
  ext i
  simp [MixedForecast.cubeRow, rowCast, R.dirc_eq hc]

end CubeRead

/-! ## The two readings -/

section Two

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **the plaques of a stage plane** (tex 2518–2524, 2937–2945) -/
noncomputable def cubeReadD (D : AtlasData I.G lab Wst p) : CubeRead I.G (Code I.G) p where
  r := D.rd
  hr := D.measurable_rd
  ev := fun y => I.G.Φ (D.cmpOf y.1) (y.1.2.1 + D.Lsec y.1 y.2)
  hev := D.measurable_ev
  hIb := fun q hq k _ => by rw [D.rd_of_complete hq]; exact D.zq_mem q k
  ev_r := fun q hq => by rw [D.rd_of_complete hq]; exact D.ev_codeOf hq
  cmp := D.cmpOf
  hcmpm := D.measurable_cmpOf
  hcmp := fun q hq => by rw [D.rd_of_complete hq]; exact D.cmpOf_codeOf q
  x₀ := fun a => I.G.secX (D.cmpOf a) + I.G.secι (D.cmpOf a) a.2.1
  wd := fun a k => D.L • I.G.secι (D.cmpOf a) (D.frm a k)
  row := fun a ha z => by
    rw [(I.G.sec_spec ha).2.2.2, D.Lsec_apply]
    simp only [map_add, map_smul, map_sum, Finset.smul_sum, add_assoc]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun k _ => ?_))
    rw [smul_comm]
  out := D.out
  hout := by rw [D.cmpOf_out]; exact D.hb₀

/-- **the enlarged plaques** (tex 4117–4132, 4279) -/
noncomputable def cubeReadE {D : AtlasData I.G lab Wst p} (E : EnlIn D) :
    CubeRead I.G (ELab I p) (p + 1) where
  r := E.rd
  hr := E.measurable_rd
  ev := E.ev
  hev := E.measurable_ev
  hIb := fun _ _ => zf_mem _
  ev_r := fun _ hq => E.ev_rd hq
  cmp := EnlIn.cmpL (D := D)
  hcmpm := (measurable_cmpDec I.G D.hstd D.b₀).comp measurable_fst
  hcmp := fun _ _ => cmpDec_cmpCode I.G D.hstd D.b₀ _
  x₀ := E.X₀
  wd := E.Wr
  row := fun _ hv z => E.row_ev hv z
  out := EnlIn.outE D
  hout := by
    show cmpDec I.G D.hstd D.b₀ (cmpCode I.G D.hstd D.b₀) ∉ _
    rw [cmpDec_cmpCode]; exact D.hb₀

/-! ## Coverage -/

lemma abs_sub_le_one' {n : ℕ} {z z₀ : Fin n → ℝ} (hz : z ∈ Ib n) (hz₀ : z₀ ∈ Ib n) (k : Fin n) :
    |(z - z₀) k| ≤ 1 := by
  have h3 := hz k (mem_univ _)
  have h4 := hz₀ k (mem_univ _)
  rw [Pi.sub_apply, abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- the enlarged plaques with side `L` -/
def EnlIn.side {D : AtlasData I.G lab Wst p} (E : EnlIn D) (L : ℝ) (hL : 0 < L) : EnlIn D :=
  { E with L := L, hL := hL }

end Two

/-! ## The averaged loss -/

section Avg

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **a compact subset of the regular set contains the earlier points up to small averaged loss**
(tex 2926–2933, 2943–2955).  `hnear`: the earlier laws charge a small open neighbourhood of the
complement of the regular set little on average (`Sat9Sec.exists_thickening_avg_le`: their averages
tend to `μ`, and `μ Uᶜ = 0`); `F` as in `exists_compact_ret` -/
theorem exists_regular_ret {ν : Measure (unitAreaLocus A)} {S : Set (Measure (unitAreaLocus A))}
    (hS0 : ν (lab ⁻¹' S) ≠ 0) (F : unitAreaLocus A → ℝ≥0∞) (hFm : Measurable F)
    (hFc : ∀ ℓ : ℝ≥0∞, ℓ ≠ ⊤ → IsCompact {x | F x ≤ ℓ})
    (hmom : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ, ∫⁻ y, F y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hsupp : ∀ j : ℕ, ∀ᵐ ω ∂ν, SL2.aSL (-(j : ℝ)) • ω ∈ μ.support) {U : Set (unitAreaLocus A)}
    (hnear : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ V : Set (unitAreaLocus A), IsOpen V ∧ Uᶜ ⊆ V ∧
      ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, ν {ω | SL2.aSL (-(j : ℝ)) • ω ∈ V} ≤ N * ε)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C : Set (unitAreaLocus A), IsCompact C ∧ C ⊆ U ∩ μ.support ∧ ∀ᶠ N : ℕ in atTop,
      ∑ j ∈ Finset.Icc 1 N, stageMeas ν lab S {ω | SL2.aSL (-(j : ℝ)) • ω ∉ C} ≤ N * ε := by
  have hε2 : ε / 2 ≠ 0 := by simp [hε]
  obtain ⟨C₁, hC₁, h1⟩ := exists_compact_ret hS0 F hFm hFc hmom hε2
  set c := (ν (lab ⁻¹' S))⁻¹ with hc
  have hc1 : c ≠ ⊤ := ENNReal.inv_ne_top.2 hS0
  obtain ⟨V, hVo, hUV, hV⟩ := hnear (ε / 2 / (c + 1))
    (ENNReal.div_ne_zero.2 ⟨hε2, ENNReal.add_ne_top.2 ⟨hc1, ENNReal.one_ne_top⟩⟩)
  refine ⟨C₁ ∩ (Vᶜ ∩ μ.support), hC₁.inter_right (hVo.isClosed_compl.inter
    Measure.isClosed_support), fun x hx => ⟨by_contra fun h => hx.2.1 (hUV h), hx.2.2⟩, ?_⟩
  filter_upwards [hV] with N hN
  have h2 : ∀ j : ℕ, stageMeas ν lab S {ω | SL2.aSL (-(j : ℝ)) • ω ∉ C₁ ∩ (Vᶜ ∩ μ.support)} ≤
      ε / 2 + c * ν {ω | SL2.aSL (-(j : ℝ)) • ω ∈ V} := by
    intro j
    have h3 : stageMeas ν lab S {ω | SL2.aSL (-(j : ℝ)) • ω ∉ C₁ ∩ (Vᶜ ∩ μ.support)} ≤
        stageMeas ν lab S ({ω | SL2.aSL (-(j : ℝ)) • ω ∉ C₁} ∪
          {ω | SL2.aSL (-(j : ℝ)) • ω ∈ V}) := by
      refine measure_mono_ae ?_
      filter_upwards [ae_stageMeas_of_ae ν (hsupp j)] with ω h4 h5
      by_cases h6 : SL2.aSL (-(j : ℝ)) • ω ∈ C₁
      · right
        by_contra h7
        exact h5 ⟨h6, h7, h4⟩
      · exact Or.inl h6
    exact h3.trans ((measure_union_le _ _).trans (add_le_add (h1 j) (stageMeas_le _)))
  calc _ ≤ ∑ j ∈ Finset.Icc 1 N, (ε / 2 + c * ν {ω | SL2.aSL (-(j : ℝ)) • ω ∈ V}) :=
        Finset.sum_le_sum fun j _ => h2 j
    _ = N * (ε / 2) + c * ∑ j ∈ Finset.Icc 1 N, ν {ω | SL2.aSL (-(j : ℝ)) • ω ∈ V} := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    _ ≤ N * (ε / 2) + (c + 1) * (N * (ε / 2 / (c + 1))) := by
        gcongr
        exact le_self_add
    _ = N * (ε / 2) + N * (ε / 2) := by
        congr 1
        rw [mul_left_comm, ENNReal.mul_div_cancel (by simp)
          (ENNReal.add_ne_top.2 ⟨hc1, ENNReal.one_ne_top⟩)]
    _ = N * ε := by rw [← mul_add, ENNReal.add_halves]

/-- **the hypothesis `hnear`** when the averages of the earlier laws tend weakly to `μ` (tex
2926–2933): `Sat9Sec.exists_thickening_avg_le` -/
theorem hnear_of_avg [IsProbabilityMeasure μ] (ν : Measure (unitAreaLocus A))
    [IsProbabilityMeasure ν]
    (havg : ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∑ j ∈ Finset.Icc 1 N, ∫ z, f z ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y)) atTop
        (𝓝 (∫ z, f z ∂μ))) {U : Set (unitAreaLocus A)} (hU : IsOpen U) (hμ : μ Uᶜ = 0)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ V : Set (unitAreaLocus A), IsOpen V ∧ Uᶜ ⊆ V ∧ ∀ᶠ N : ℕ in atTop,
      ∑ j ∈ Finset.Icc 1 N, ν {ω | SL2.aSL (-(j : ℝ)) • ω ∈ V} ≤ N * ε := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  let _ := TopologicalSpace.metrizableSpaceMetric (unitAreaLocus A)
  have hp : ∀ j : ℕ, IsProbabilityMeasure
      (ν.map fun y : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • y) :=
    fun j => (Measure.isProbabilityMeasure_map_iff (measurable_aSL j).aemeasurable).2 inferInstance
  obtain ⟨δ, hδ, h⟩ := Sat9Sec.exists_thickening_avg_le ⟨μ, inferInstance⟩
    (fun j => ⟨ν.map fun y => SL2.aSL (-(j : ℝ)) • y, hp j⟩) havg hU hμ (pos_iff_ne_zero.2 hε)
  refine ⟨Metric.thickening δ Uᶜ, Metric.isOpen_thickening, Metric.self_subset_thickening hδ _, ?_⟩
  filter_upwards [h] with N hN
  refine (Finset.sum_le_sum fun j _ => ?_).trans hN
  show _ ≤ (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) _
  rw [Measure.map_apply (measurable_aSL j) Metric.isClosed_cthickening.measurableSet]
  exact measure_mono fun ω hω => Metric.thickening_subset_cthickening _ _ hω

end Avg

end Sat10Inc
end RationalBilliards
