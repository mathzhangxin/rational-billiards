/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.EarlierLabelsNull
import RationalBilliards.Sec09_Counting.PlaqueCubesOverCompacts

/-!
# The disintegration of the earlier laws along the plaques (Lemma 9.2, first half)

"Disintegrating the restriction of `ρ_j` to the outer sections gives
`d𝔪_j(a, x) = L_j(da) ℓ_a(dx)`" … "Its normalizing volume lies between two positive patch
constants" (tex 2890–2896): `exists_outerLaw`, for the law of `a_{-j} ω` given the ergodic label,
with constants that depend only on a compact set of the base (`exists_const`, tex 2943–2955).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat10Inc

open GeomCharts GeomAtlas Dynamics Moduli Thm18 StratumCharts StratumDisc2 StageChartsV2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- the marked earlier point of a source -/
noncomputable def secAtJ (G : Cover (g := g) (κ := κ) μ) (j : ℕ) (ω : unitAreaLocus A) : G.Mt :=
  G.sec (SL2.aSL (-(j : ℝ)) • ω)

lemma measurable_secAtJ (G : Cover (g := g) (κ := κ) μ) (j : ℕ) : Measurable (secAtJ G j) :=
  G.sec_meas.comp (measurable_aSL (g := g) (κ := κ) (A := A) j)

/-- **the marked earlier points are dominated by the counting lift of the label of the visit** -/
theorem secAtJ_dom (G : Cover (g := g) (κ := κ) μ) (η : Measure (unitAreaLocus A)) (j : ℕ)
    {Rt : Set (unitAreaLocus A)} (hgood : Rt ⊆ goodAt G j) {F : Set G.Mt} (hF : MeasurableSet F) :
    (η.restrict Rt) (secAtJ G j ⁻¹' F) ≤ liftC G (bwd j η) F := by
  set H : Set (unitAreaLocus A) := μ.support ∩ G.sec ⁻¹' (G.comp ⁻¹' G.completeC) with hH
  have hHm : MeasurableSet H := (Measure.isClosed_support (μ := μ)).measurableSet.inter
    (G.sec_meas (G.measurable_comp G.measurableSet_completeC))
  refine le_trans ?_ (map_section_le G (bwd j η) G.sec_meas hHm (fun x hx => G.pr_sec x hx.1)
    (fun x hx => hx.2) hF)
  have hT := measurable_aSL (g := g) (κ := κ) (A := A) j
  rw [Measure.restrict_apply (measurable_secAtJ G j hF), Measure.restrict_apply (G.sec_meas hF),
    bwd, Measure.map_apply hT ((G.sec_meas hF).inter hHm)]
  refine measure_mono fun ω hω => ⟨hω.1, ?_, (hgood hω.2).2⟩
  exact (G.smul_mem_support_iff _ _).2 (hgood hω.2).1

/-- **The density of the earlier points at one visit** (tex 2890–2896, 3658–3673), for any reading
-/
theorem density_visit {𝒱 : Type*} [MeasurableSpace 𝒱] {p : ℕ} (G : Cover (g := g) (κ := κ) μ)
    {r : G.Mt → 𝒱 × (Fin p → ℝ)} (hr : Measurable r) {ev : 𝒱 × (Fin p → ℝ) → G.Mt}
    (hev : Measurable ev) (hre : ∀ q, G.comp q ∈ G.completeC → ev (r q) = q)
    (η : Measure (unitAreaLocus A)) (j : ℕ) (h : RectS (liftC G (bwd j η)) r)
    {B : Set G.Mt} (hB : MeasurableSet B) {N : ℕ} (hN : G.lift (bwd j η) B ≤ N)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞) {Rt : Set (unitAreaLocus A)} (hRt : MeasurableSet Rt)
    (hgood : Rt ⊆ goodAt G j) (hbig : ∀ ω ∈ Rt, (r (secAtJ G j ω)).1 ∈ bigLab ev B c) :
    ∃ L : Measure 𝒱, L univ ≤ 1 ∧
      (η.restrict Rt).map (fun ω => r (secAtJ G j ω)) ≤ ((N + 1 : ℕ) / c) • L.prod volume := by
  refine h.density hr hev ?_ hB hc0 hct (by simp) (by simp) ?_
    (measurable_secAtJ G j).aemeasurable (fun F hF => secAtJ_dom G η j hgood hF)
    (ae_restrict_of_forall_mem hRt hbig)
  · exact ae_restrict_of_forall_mem (G.measurable_comp G.measurableSet_completeC) hre
  · refine (Measure.restrict_apply_le _ _).trans (hN.trans ?_)
    exact_mod_cast Nat.le_succ N

/-- the portion of a cube, written as in the hypotheses below -/
lemma secVol_eq {𝒜 Y : Type*} [MeasurableSpace 𝒜] [MeasurableSpace Y] {p : ℕ}
    {ev : 𝒜 × (Fin p → ℝ) → Y} (hev : Measurable ev) {B : Set Y} (hB : MeasurableSet B) (a : 𝒜) :
    secVol (ev ⁻¹' B) a = volume (Ib p ∩ {z | ev (a, z) ∈ B}) := by
  unfold secVol
  rw [Measure.restrict_apply (measurable_prodMk_left (hev hB)), inter_comm]
  rfl

/-- a density bound with the time of the visit added to the label -/
lemma timed_le {Ω 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜] {p : ℕ} {m : Measure Ω}
    {f : Ω → 𝒜 × (Fin p → ℝ)} (hf : Measurable f) {L : Measure 𝒜} (hL : L univ ≤ 1) {c : ℝ≥0∞}
    (hle : m.map f ≤ c • L.prod volume) (j : ℕ) :
    (L.map fun a => (j, a)) univ ≤ 1 ∧
      m.map (fun ω => ((j, (f ω).1), (f ω).2)) ≤ c • (L.map fun a => (j, a)).prod volume := by
  have ht : Measurable fun a : 𝒜 => ((j, a) : ℕ × 𝒜) := measurable_prodMk_left
  have htm : Measurable fun y : 𝒜 × (Fin p → ℝ) =>
      (((j, y.1), y.2) : (ℕ × 𝒜) × (Fin p → ℝ)) := (ht.comp measurable_fst).prodMk measurable_snd
  have hLf : IsFiniteMeasure L := ⟨hL.trans_lt ENNReal.one_lt_top⟩
  refine ⟨by rw [Measure.map_apply ht MeasurableSet.univ, preimage_univ]; exact hL, ?_⟩
  have e1 : m.map (fun ω => ((j, (f ω).1), (f ω).2)) = (m.map f).map
      fun y => (((j, y.1), y.2) : (ℕ × 𝒜) × (Fin p → ℝ)) := (Measure.map_map htm hf).symm
  have e2 : (L.prod volume).map (fun y : 𝒜 × (Fin p → ℝ) => ((j, y.1), y.2)) =
      (L.map fun a => (j, a)).prod volume := by
    have h3 := Measure.map_prod_map L (volume : Measure (Fin p → ℝ)) ht measurable_id
    rw [Measure.map_id] at h3
    exact h3.symm
  rw [e1, ← e2, ← Measure.map_smul _ htm.aemeasurable]
  exact Measure.map_mono hle htm

section Atlas

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- the plaque atlas of the data `D` (the atlas `P` of the builders is `LA.toPlaqueAtlas`, `LA =
D.toLabelAtlasL`) -/
noncomputable abbrev atl (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) : PlaqueAtlas I.G Wf p :=
  D.toLabelAtlasL.toPlaqueAtlas Wf

/-- **The timed plaque data at one visit** -/
theorem exists_outerLaw_one (I7 : Sec7Inputs I.G) (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {η : Measure (unitAreaLocus A)} (j : ℕ) (hη : LabFacts I lab Wst p (bwd j η))
    {B : Set I.G.Mt} (hB : MeasurableSet B) {N : ℕ}
    (hN : ∀ η : Measure (unitAreaLocus A), I.G.lift η B ≤ N * η univ)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞) {Rt : Set (unitAreaLocus A)} (hRt : MeasurableSet Rt)
    (hhit : ∀ ω ∈ Rt, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
      PlaqueAtlasT.hitReg (atl D Wf) j)
    (hbig : ∀ ω ∈ Rt, c ≤ volume (Ib p ∩ {z | (atl D Wf).plaqueEv
      ((PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2, z) ∈ B})) :
    ∃ L : Measure (ℕ × (atl D Wf).𝒜), L univ ≤ 1 ∧
      (η.restrict Rt).map (PlaqueAtlasT.earlyPt (atl D Wf) j) ≤
        ((N + 1 : ℕ) / c) • L.prod volume := by
  set P := atl D Wf with hP
  have hgood : Rt ⊆ goodAt I.G j := fun ω hω =>
    (P.earlyPt_mem_iff j ω).1 ((PlaqueAtlasT.earlyPt_mem_iff P j ω).1 (hhit ω hω))
  have he : ∀ ω ∈ Rt, P.earlyPt j ω = D.rd (secAtJ I.G j ω) := fun ω hω => by
    classical
    simp only [PlaqueAtlas.earlyPt, hgood hω, ↓reduceIte]; rfl
  have hev : Measurable P.plaqueEv := P.measurable_plaqueEv
  have hη1 := hη.1
  obtain ⟨L, hL, hle⟩ := density_visit I.G D.measurable_rd (ev := P.plaqueEv) hev
    (fun q hq => (P.hrd_ev q hq).2) η j (hη.rectS I7 D) hB
    (by simpa using hN (bwd j η)) hc0 hct hRt hgood (fun ω hω => by
      have h1 := hbig ω hω
      have h2 : (PlaqueAtlasT.earlyPt P j ω).1.2 = (D.rd (secAtJ I.G j ω)).1 := by
        show (P.earlyPt j ω).1 = _
        rw [he ω hω]
      rw [h2] at h1
      exact h1.trans (le_of_eq (secVol_eq (𝒜 := P.𝒜) hev hB _).symm))
  have hrσ : Measurable fun ω => (D.rd (secAtJ I.G j ω) : P.𝒜 × (Fin p → ℝ)) :=
    D.measurable_rd.comp (measurable_secAtJ I.G j)
  obtain ⟨h3, h4⟩ := timed_le (𝒜 := P.𝒜) hrσ hL hle j
  refine ⟨_, h3, le_trans (le_of_eq ?_) h4⟩
  refine Measure.map_congr (ae_restrict_of_forall_mem hRt fun ω hω => ?_)
  show ((j, (P.earlyPt j ω).1), (P.earlyPt j ω).2) = _
  rw [he ω hω]

/-- **The disintegration of the earlier laws given the ergodic label, at every visit**: the fields
`L, hL, hlaw` of `Sat7DiscInc.IncLawJ`, for the retained sets `Rt j` of a stage.  `F` are the
conditional laws of the sources of the skeleton (`labC lab`, or `labCG lab G₀`: the labels, cut
down off a null set). `hfacts`: the facts at the labels of every visit; `hhit` (D): retained
sources are hits; `hbig` (G, from `exists_const`): a fixed portion of the cube of every retained
plaque lies in one set `B` of the marked cover of bounded multiplicity -/
theorem exists_outerLaw (I7 : Sec7Inputs I.G) (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {ν : Measure (unitAreaLocus A)} (hLm : Measurable lab)
    {S : Set (Measure (unitAreaLocus A))} (hSm : MeasurableSet S)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ)))
    {F : unitAreaLocus A → Measure (unitAreaLocus A)} (hF : ∀ ζ, F ζ ≤ lab ζ)
    {B : Set I.G.Mt} (hB : MeasurableSet B) {N : ℕ}
    (hN : ∀ η : Measure (unitAreaLocus A), I.G.lift η B ≤ N * η univ)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞) {Rt : ℕ → Set (unitAreaLocus A)}
    (hRt : ∀ j, MeasurableSet (Rt j))
    (hhit : ∀ j, ∀ ω ∈ Rt j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
      PlaqueAtlasT.hitReg (atl D Wf) j)
    (hbig : ∀ j, ∀ ω ∈ Rt j, c ≤ volume (Ib p ∩ {z | (atl D Wf).plaqueEv
      ((PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2, z) ∈ B})) :
    ∃ L : ℕ → unitAreaLocus A → Measure (ℕ × (atl D Wf).𝒜),
      (∀ j ζ, L j ζ univ ≤ 1) ∧ ∀ j, ∀ᵐ ζ ∂(stageMeas ν lab S),
        ((F ζ).restrict (Rt j)).map
            (PlaqueAtlasT.earlyPt (atl D Wf) j) ≤
          ((N + 1 : ℕ) / c) • (L j ζ).prod volume := by
  classical
  have h : ∀ j ζ, ∃ L : Measure (ℕ × (atl D Wf).𝒜), L univ ≤ 1 ∧
      (LabFacts I lab Wst p (bwd j (lab ζ)) → ((F ζ).restrict (Rt j)).map
          (PlaqueAtlasT.earlyPt (atl D Wf) j) ≤
        ((N + 1 : ℕ) / c) • L.prod volume) := by
    intro j ζ
    by_cases hf : LabFacts I lab Wst p (bwd j (lab ζ))
    · obtain ⟨L, h1, h2⟩ := exists_outerLaw_one I7 D Wf j hf hB hN hc0 hct (hRt j) (hhit j) (hbig j)
      exact ⟨L, h1, fun _ => (Measure.map_mono (Measure.restrict_mono le_rfl (hF ζ))
        (PlaqueAtlasT.measurable_earlyPt _ j)).trans h2⟩
    · exact ⟨0, by simp, fun h => absurd h hf⟩
  choose L h1 h2 using h
  refine ⟨L, h1, fun j => ?_⟩
  filter_upwards [ae_stageMeas_of_ae ν hfacts, ae_stageMeas_lab_mem ν hLm hSm] with ζ h3 h4
  exact h2 j ζ (h3 h4 j)

/-- **The patch constants from a compact set of the base** (tex 2943–2955, 3359–3363): `GD.sec_bdd`
(G: the marked section is bounded over compact sets), `SecIotaBdd` (G) -/
theorem exists_const (I7 : Sec7Inputs I.G) (GD : GeomData I) (hι : SecIotaBdd I.G)
    (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {C : Set (unitAreaLocus A)} (hC : IsCompact C) :
    ∃ (B : Set I.G.Mt) (N : ℕ) (c : ℝ≥0∞), MeasurableSet B ∧ c ≠ 0 ∧ c ≠ ∞ ∧
      (∀ η : Measure (unitAreaLocus A), I.G.lift η B ≤ N * η univ) ∧
      ∀ j ω, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈
          PlaqueAtlasT.hitReg (atl D Wf) j →
        SL2.aSL (-(j : ℝ)) • ω ∈ C →
        c ≤ volume (Ib p ∩ {z | (atl D Wf).plaqueEv
          ((PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2, z) ∈ B}) := by
  classical
  obtain ⟨K, hK, hCK⟩ := GD.sec_bdd C hC
  obtain ⟨B, N, c, hB, hc0, hct, hN, hport⟩ := exists_portion I.G I7.continuous_Φ hι hK p D.hL
  refine ⟨B, N, c, hB, hc0, hct, hN, fun j ω hhit hω => ?_⟩
  set P := atl D Wf with hP
  have hgood : ω ∈ goodAt I.G j :=
    (P.earlyPt_mem_iff j ω).1 ((PlaqueAtlasT.earlyPt_mem_iff P j ω).1 hhit)
  set q := secAtJ I.G j ω with hq
  have hqC : I.G.comp q ∈ I.G.completeC := hgood.2
  have he : P.earlyPt j ω = D.rd q := by
    simp only [PlaqueAtlas.earlyPt, hgood, ↓reduceIte]; rfl
  have hqK : q ∈ K := hCK _ hω ((I.G.smul_mem_support_iff _ _).2 hgood.1)
  have hev : ∀ z, P.plaqueEv ((PlaqueAtlasT.earlyPt P j ω).1.2, z) =
      I.G.Φ (I.G.comp q) (D.w0q q + sh (D.frq q) D.L z) := by
    intro z
    have h1 : (PlaqueAtlasT.earlyPt P j ω).1.2 = D.codeOf q := by
      show (P.earlyPt j ω).1 = _
      rw [he, D.rd_of_complete hqC]
    rw [h1]
    show I.G.Φ (D.cmpOf (D.codeOf q)) ((D.codeOf q).2.1 + D.Lsec (D.codeOf q) z) = _
    rw [D.cmpOf_codeOf, D.Lsec_apply, D.frm_codeOf hqC]
    rfl
  simp only [hev]
  refine hport _ hqC _ (D.F.orth _ _) _ (D.zq q) (fun k _ => D.zq_mem q k) ?_
  have h2 : D.w0q q + sh (D.frq q) D.L (D.zq q) = D.wq q := D.w0q_add
  show I.G.Φ _ (D.w0q q + sh (D.frq q) D.L (D.zq q)) ∈ K
  rw [h2]
  have h4 := D.ev_codeOf hqC
  rw [D.cmpOf_codeOf, D.Lsec_apply, D.frm_codeOf hqC] at h4
  have h5 : (D.codeOf q).2.1 + D.L • ∑ k, D.zq q k • D.frq q k = D.wq q := D.w0q_add
  rw [h5] at h4
  rw [h4]; exact hqK

end Atlas

end Sat10Inc
end RationalBilliards
