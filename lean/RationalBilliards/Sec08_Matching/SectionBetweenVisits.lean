/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.ReplacementHistory
import RationalBilliards.Sec08_Matching.FirstRowFacts

/-!
# The section between two visits, for given numbers of Lemma `yperp`

Paper, tex 1855-1864, 3006-3029.  The step `Sat10Res.SecContr.hsec` (tex 3018-3029) alone, for
every number `δ ≤ 1` and off the sources whose transport between the two visits has norm above
`e^{(1-δ)l}`: the older point moves by at most `C e^{-δl}` along its own plaque; when its coordinate
stays in the cube, the replacement hits there with the same label and the same matrix.

* `exists_hsec`: on the patches of cubes over a compact set of marked points;
* `cubesIn_of_box`: whole cubes whose closed cube lies over a compact set of the base.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat14Com

open Sat10Inc Sat11Com
open GeomCharts GeomAtlas GeomPatches Dynamics Moduli Thm18 StratumCharts StageChartsV2
open StratumDisc StratumDisc2 PatchCharts StageCodingV3 StageTestsV4 MixedCase
open Sat8Depth Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ}

section Step

variable {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

set_option maxHeartbeats 800000 in
/-- **the section between the two current points, at the older visit** (tex 3018-3029) -/
theorem exists_hsec (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (hdeck : I.G.DeckPermutesComponents) (hιs : Sat11Mix.SecIso I.G)
    (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (hgen : ∀ᵐ ω ∂(stageMeas ν lab S), Gen D Wf ω) {F : Set (Code I.G)}
    (hF : FlatOn (atl D Wf) (stageMeas ν lab S) F) {Kb : Set I.G.Mt} (hKb : IsCompact Kb)
    {Ap : Set (Code I.G)} (hAp : MeasurableSet Ap) (hAF : Ap ⊆ F) (hAK : Ap ⊆ cubesIn D Kb)
    {Gd : ℕ → Set (unitAreaLocus A)} (hGd : ∀ j, MeasurableSet (Gd j))
    (hGd1 : ∀ j, ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gd j) {d : ℕ} (hdp : d = p) {δ : ℝ}
    (hδ1 : δ ≤ 1) (Tm : ℕ → ℕ → unitAreaLocus A → Matrix (Fin I.G.V.N) (Fin I.G.V.N) ℝ)
    (hTm : ∀ j l ω, ω ∈ Gd j → ω ∈ Gd (j + l) →
      PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
      PlaqueAtlasT.earlyPt (atl D Wf) (j + l) ω ∈ PlaqueAtlasT.hitReg (atl D Wf) (j + l) →
      Tm (j + l) j ω = Sat8Depth.flatTr I.G (j + l) j ω) :
    ∃ Cs : ℝ≥0, ∀ j l : ℕ, 1 ≤ l → ∀ᵐ y ∂(resampleMeasure (stageMeas ν lab S)
        (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j) (hitP (atl D Wf) Ap Gd j)),
      y.1 ∉ {ω : unitAreaLocus A | Real.exp ((1 - δ) * l) < Real.sqrt (extNormSq 1
        (I.G.relCocycle.M (SL2.aSL (-(l : ℝ))) (SL2.aSL (-(j : ℝ)) • ω)))} →
      y.1 ∈ patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitP (atl D Wf) Ap Gd) (j + l) →
      ∃ z' : Fin d → ℝ,
        (∀ k, |z' k - castZ hdp (PlaqueAtlasT.earlyPt (atl D Wf) (j + l) y.1).2 k| ≤
          Cs * Real.exp (-(δ * l))) ∧
        (z' ∈ Icc (0 : Fin d → ℝ) 1 →
          PlaqueAtlasT.toZero (atl D Wf) j ((PlaqueAtlasT.earlyPt (atl D Wf) j y.1).1, y.2) ∈
            patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitP (atl D Wf) Ap Gd) (j + l) ∧
          (PlaqueAtlasT.earlyPt (atl D Wf) (j + l) (PlaqueAtlasT.toZero (atl D Wf) j
            ((PlaqueAtlasT.earlyPt (atl D Wf) j y.1).1, y.2))).1 =
              (PlaqueAtlasT.earlyPt (atl D Wf) (j + l) y.1).1 ∧
          castZ hdp (PlaqueAtlasT.earlyPt (atl D Wf) (j + l) (PlaqueAtlasT.toZero (atl D Wf) j
            ((PlaqueAtlasT.earlyPt (atl D Wf) j y.1).1, y.2))).2 = z' ∧
          Tm (j + l) j (PlaqueAtlasT.toZero (atl D Wf) j
            ((PlaqueAtlasT.earlyPt (atl D Wf) j y.1).1, y.2)) = Tm (j + l) j y.1) := by
  subst hdp
  obtain ⟨B, hB0, hup, hlo, hx⟩ := exists_yB I.G hKb
  have hAfull : Ap ⊆ (cubeReadD D).full := fun a ha => (hAK ha).1
  set P := atl D Wf with hP
  have hι := PlaqueAtlasT.measurable_earlyPt P
  have hHc := fun j => measurableSet_hitP (P := P) hAp hGd j
  refine ⟨⟨Real.sqrt (B ^ 2 * (6 * B + 4) * d), Real.sqrt_nonneg _⟩, fun j l _ => ?_⟩
  -- the almost sure facts at the source and at the replacement
  have hsw := measurePreserving_swapP (P := P) (ρ := stageMeas ν lab S) hAp hGd j
  have hfst : ∀ {Q : unitAreaLocus A → Prop}, (∀ᵐ ω ∂(stageMeas ν lab S), Q ω) →
      ∀ᵐ y ∂(resampleMeasure (stageMeas ν lab S) (hι j) (hitP P Ap Gd j)), Q y.1 := by
    intro Q hQ
    exact le_antisymm ((Sat10Res.measure_fst_le (stageMeas ν lab S) (hι j)
      (Hc := hitP P Ap Gd j) {ω | ¬ Q ω}).trans (ae_iff.1 hQ).le) bot_le
  have hhit1 : ∀ᵐ y ∂(resampleMeasure (stageMeas ν lab S) (hι j) (hitP P Ap Gd j)),
      y.1 ∈ PlaqueAtlasT.earlyPt P j ⁻¹' hitP P Ap Gd j :=
    Measure.ae_compProd_of_ae_ae (measurable_fst (hι j (hHc j)))
      ((ae_restrict_mem (hι j (hHc j))).mono fun ω hω => Eventually.of_forall fun _ => hω)
  have hcpt := ae_hit_cpt D Wf hF hAp hAF hKb.measurableSet hAK (Gd := Gd)
  have hGdA := ae_all_iff.2 hGd1
  filter_upwards [hfst hgen, hfst hcpt, hfst hGdA, hsw.quasiMeasurePreserving.ae (hfst hgen),
    hsw.quasiMeasurePreserving.ae (hfst hGdA), hhit1,
    ae_resample_mem (stageMeas ν lab S) (hι j) (hHc j),
    ae_oldZ_cube D Wf hdeck hF hAp hAF hAfull hGd hGd1 hgen j l]
    with y g1 g2 g3 g4 g5 g6 g7 g8 hEy hH
  set ω := y.1
  set ω' := PlaqueAtlasT.toZero P j ((PlaqueAtlasT.earlyPt P j ω).1, y.2) with hω'
  have hr : PlaqueAtlasT.earlyPt P j ω' = ((PlaqueAtlasT.earlyPt P j ω).1, y.2) := g7.2.2.1
  replace g4 : Gen D Wf ω' := g4
  replace g5 : ∀ j, ω' ∈ Gd j := g5
  have hr0 := (earlyPt_eq (D := D) (Wf := Wf) (g4.at_ j)).symm.trans hr
  have hr2 : D.zq (secAtJ I.G j ω') = y.2 := congrArg (fun x => x.2) hr0
  have hcode : D.codeOf (secAtJ I.G j ω') = D.codeOf (secAtJ I.G j ω) :=
    (congrArg (fun x : (ℕ × Code I.G) × (Fin d → ℝ) => x.1.2) hr0).trans
      (congrArg (fun x : (ℕ × Code I.G) × (Fin d → ℝ) => x.1.2)
        (earlyPt_eq (Wf := Wf) (g1.at_ j)))
  obtain ⟨h1, h2⟩ := same_plaque (D := D) (cq (g1.at_ j)) (cq (g4.at_ j)) hcode
  have e1 := oldZ_affine (D := D) (l := l) hdeck g1.good (g1.at_ j) (g1.at_ (j + l)) _ h1 h2
  have hY : Real.sqrt (extNormSq 1 (I.G.relCocycle.M (SL2.aSL (-(l : ℝ)))
      (SL2.aSL (-(j : ℝ)) • ω))) ≤ Real.exp ((1 - δ) * l) := by
    exact not_lt.1 hEy
  have hz1 : ∀ k, |(D.zq (secAtJ I.G j ω') - D.zq (secAtJ I.G j ω)) k| ≤ 1 := fun k => by
    have a1 := D.zq_mem (secAtJ I.G j ω') k
    have a2 := D.zq_mem (secAtJ I.G j ω) k
    rw [Pi.sub_apply, abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have hbd := abs_oldT_le (D := D) (Wf := Wf) hdeck hιs hrow hB0 hup hlo hx g1.good (g1.at_ j)
    (g1.at_ (j + l)) g1.moves (g2 j g6) (g2 (j + l) hH) hδ1 hY hz1
  have hzo : (PlaqueAtlasT.earlyPt P (j + l) ω).2 = D.zq (secAtJ I.G (j + l) ω) :=
    congrArg (fun x : (ℕ × Code I.G) × (Fin d → ℝ) => x.2)
      (earlyPt_eq (D := D) (Wf := Wf) (g1.at_ (j + l)))
  refine ⟨oldZ D j l ω (secAtJ I.G j ω'), fun k => ?_, fun hz' => ?_⟩
  · show |_ - (PlaqueAtlasT.earlyPt P (j + l) ω).2 k| ≤ _
    rw [hzo, e1, Pi.add_apply, add_sub_cancel_left]
    exact hbd k
  · obtain ⟨b1, b2⟩ := g8 hH hz'
    obtain ⟨t1, t2⟩ := transport_older (D := D) (Wf := Wf) hdeck g1 g4 hcode b1 b2
    have hH2 := (mem_patchHs_hitP (j + l) ω).1 hH
    have hreg : PlaqueAtlasT.earlyPt P (j + l) ω' ∈ PlaqueAtlasT.hitReg P (j + l) :=
      (PlaqueAtlasT.earlyPt_mem_iff P (j + l) ω').2 (((atl D Wf).earlyPt_mem_iff (j + l) ω').2
        (g4.at_ (j + l)))
    have hreg0 : PlaqueAtlasT.earlyPt P j ω' ∈ PlaqueAtlasT.hitReg P j :=
      (PlaqueAtlasT.earlyPt_mem_iff P j ω').2 (((atl D Wf).earlyPt_mem_iff j ω').2 (g4.at_ j))
    have t1' : (PlaqueAtlasT.earlyPt P (j + l) ω').1 = (PlaqueAtlasT.earlyPt P (j + l) ω).1 :=
      congrArg (fun x => x.1) t1
    refine ⟨(mem_patchHs_hitP (j + l) ω').2 ⟨⟨hreg, ?_⟩, g5 (j + l)⟩, t1', ?_, ?_⟩
    · rw [t1']; exact hH2.1.2
    · exact congrArg (fun x => x.2) t1
    · rw [hTm j l ω' (g5 j) (g5 (j + l)) hreg0 hreg, t2]
      exact (hTm j l ω (g3 j) (g3 (j + l)) g6.1 hH2.1.1).symm

/-- **whole cubes over a compact set of the base** (tex 2946-2955): their marked points lie in one
compact set of marked lifts -/
theorem cubesIn_of_box (GD : GeomData I) (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) {Ap : Set (Code I.G)}
    (hfull : Ap ⊆ (cubeReadD D).full) {Cb : Set (unitAreaLocus A)} (hCb : IsCompact Cb)
    (hbox : ∀ y : (atl D Wf).𝒜 × (Fin p → ℝ), y.1 ∈ Ap → y.2 ∈ Icc (0 : Fin p → ℝ) 1 →
      I.G.pr ((atl D Wf).plaqueEv y) ∈ Cb) :
    ∃ Kb : Set I.G.Mt, IsCompact Kb ∧ Ap ⊆ cubesIn D Kb := by
  obtain ⟨L, hL, hLs⟩ := GD.sec_bdd Cb hCb
  refine ⟨L, hL, fun a ha => ⟨hfull ha, measure_mono_null (fun z hz => ?_) (hfull ha).2⟩⟩
  refine ⟨hz.1, fun hf => hz.2 ?_⟩
  have h1 : I.G.pr ((cubeReadD D).ev (a, z)) ∈ Cb :=
    hbox (a, z) ha ⟨fun k => (hz.1 k trivial).1, fun k => (hz.1 k trivial).2.le⟩
  have h2 : I.G.sec (I.G.pr ((cubeReadD D).ev (a, z))) = (cubeReadD D).ev (a, z) := hf
  rw [← h2]
  exact hLs _ h1 (I.G.pr_mem _)

/-- **the section between two visits contracts on every patch** of whole cubes of the atlas `D`
over a compact set of the base, for all conull sets of sources with a genuine flag (tex 3018-3029);
E -/
def HsecAll (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (ν : Measure (unitAreaLocus A))
    [IsFiniteMeasure ν] (S : Set (Measure (unitAreaLocus A))) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {nN : ℕ} (Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × Code I.G) nN) (δ : ℝ) : Prop :=
  ∀ (Ap : Set (Code I.G)), MeasurableSet Ap → Ap ⊆ (cubeReadD D).full →
    ∀ {Cb : Set (unitAreaLocus A)}, IsCompact Cb →
    (∀ y : (atl D Wf).𝒜 × (Fin p → ℝ), y.1 ∈ Ap → y.2 ∈ Icc (0 : Fin p → ℝ) 1 →
      I.G.pr ((atl D Wf).plaqueEv y) ∈ Cb) →
    ∀ {Gd : ℕ → Set (unitAreaLocus A)}, (∀ j, MeasurableSet (Gd j)) →
    (∀ j, ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gd j) → (∀ j, Gd j ⊆ Ln.H j) →
    ∀ {d : ℕ} (hdp : d = p), ∃ Cs : ℝ≥0,
      ∀ j l : ℕ, 1 ≤ l → ∀ᵐ y ∂(resampleMeasure (stageMeas ν lab S)
        (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j) (hitD D Wf Ap Gd j)),
      y.1 ∉ {ω : unitAreaLocus A | Real.exp ((1 - δ) * l) < Real.sqrt (extNormSq 1
        (I.G.relCocycle.M (SL2.aSL (-(l : ℝ))) (SL2.aSL (-(j : ℝ)) • ω)))} →
      y.1 ∈ patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitD D Wf Ap Gd) (j + l) →
      ∃ z' : Fin d → ℝ,
        (∀ k, |z' k - castZ hdp (PlaqueAtlasT.earlyPt (atl D Wf) (j + l) y.1).2 k| ≤
          Cs * Real.exp (-(δ * l))) ∧
        (z' ∈ Icc (0 : Fin d → ℝ) 1 →
          PlaqueAtlasT.toZero (atl D Wf) j ((PlaqueAtlasT.earlyPt (atl D Wf) j y.1).1, y.2) ∈
            patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitD D Wf Ap Gd) (j + l) ∧
          (PlaqueAtlasT.earlyPt (atl D Wf) (j + l) (PlaqueAtlasT.toZero (atl D Wf) j
            ((PlaqueAtlasT.earlyPt (atl D Wf) j y.1).1, y.2))).1 =
              (PlaqueAtlasT.earlyPt (atl D Wf) (j + l) y.1).1 ∧
          castZ hdp (PlaqueAtlasT.earlyPt (atl D Wf) (j + l) (PlaqueAtlasT.toZero (atl D Wf) j
            ((PlaqueAtlasT.earlyPt (atl D Wf) j y.1).1, y.2))).2 = z' ∧
          Ln.Tm (j + l) j (PlaqueAtlasT.toZero (atl D Wf) j
            ((PlaqueAtlasT.earlyPt (atl D Wf) j y.1).1, y.2)) = Ln.Tm (j + l) j y.1)

/-- `HsecAll` from the genuine sources and the flat law of the cube coordinate -/
theorem hsecAll_of (GD : GeomData I) (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (hdeck : I.G.DeckPermutesComponents) (hιs : Sat11Mix.SecIso I.G)
    (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]
    (hgen : ∀ᵐ ω ∂(stageMeas ν lab S), Gen D Wf ω)
    (hF : FlatOn (atl D Wf) (stageMeas ν lab S) (cubeReadD D).full)
    {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × Code I.G) I.G.V.N} {δ : ℝ} (hδ1 : δ ≤ 1)
    (hTm : ∀ j l, ∀ x ∈ Ln.H j, x ∈ Ln.H (j + l) →
      Ln.Tm (j + l) j x = Sat8Depth.flatTr I.G (j + l) j x) : HsecAll D Wf ν S Ln δ := by
  intro Ap hAp hfull Cb hCb hbox Gd hGd hGd1 hsub d hdp
  obtain ⟨Kb, hKb, hAK⟩ := cubesIn_of_box GD D Wf hfull hCb hbox
  have h := exists_hsec hrow hdeck hιs D Wf hgen hF hKb hAp hfull hAK hGd hGd1 hdp hδ1 Ln.Tm
    fun j l ω h1 h2 _ _ => hTm j l ω (hsub _ h1) (hsub _ h2)
  rwa [hitP_eq_hitD D Wf hfull] at h

end Step

end Sat14Com
end RationalBilliards
