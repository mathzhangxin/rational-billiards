/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.TerminalEnds
import RationalBilliards.Sec08_Matching.TerminalEndsCompact
import RationalBilliards.Sec08_Matching.MatchedPairBounds
import RationalBilliards.Sec08_Matching.FlagPlanesClose
import RationalBilliards.Sec08_Matching.PartnerRetainedSource
import RationalBilliards.Sec08_Matching.StageSets

/-!
# The patches of a discrete stage with their depth comparison

From the facts at the retained hits: the patches (`mkQ`, tex 2943–2957) and Lemma 8.4 on each of
them (`mkDepth`): the partner ends in a compact set, the matrix at the partner is that of the
source (tex 3147–3150), and the planes `F`, `G` of the partner are those of its label.
-/

open MeasureTheory Set Filter Topology Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat16Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 Sat10Len Sat13Disc Sat15Disc DiscreteAssembly StageDiscV7
open StageIncV3 Disc38AbsTest Sat12Disc Sat15Com Sat11Depth Sat10Inc Sat7DiscMsg StratumDisc2
open Thm18.Cover Thm18.Cover.FlatBundle Sat9Sec ChartRestStage Sat12Rel Sat9Box StratumDisc
  StratumSkel PatchCharts DiscreteBuilder24 Sat8Depth

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

section HitVis

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {C : CodeIn (atl D Wf)} {nN : ℕ}
  {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × (atl D Wf).𝒜) nN}
  {Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}} {n : ℕ} {pt : Code I.G → ℕ}
  {hpt : Measurable pt} {Kp : ℕ} {Ap : Fin Kp → Set (Code I.G)}

/-- **a hit of a patch**: the source, its global label, its marked lift (tex 2943–2945,
3687–3689) -/
theorem hit_vis (hHg : ∀ j, Ln.H j ⊆ I.G.good) (hfull : ∀ i, Ap i ⊆ (cubeReadD (sub D n)).full)
    {i : Fin Kp} {j : ℕ} {a : Lb D Wf n} {x : Fin p → ℝ}
    (h : (a, x) ∈ hitQ D Wf ν S C (HLn Gs Ln) n hpt Ap i j) {ω : unitAreaLocus A}
    (hω : ω = PlaqueAtlasT.toZero (atl (sub D n) Wf) j (a, x)) :
    a.2 ∈ Ap i ∧ (atl (sub D n) Wf).cmp a.2 ∈ I.G.completeC ∧ ω ∈ Ln.H j ∧ ω ∈ Ln.H 0 ∧
      ω ∈ Gs.1 ∧ ω ∈ goodAt I.G j ∧ ω ∈ I.G.good ∧
      I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x)) ∈ I.G.good ∧
      I.G.sec (I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x))) =
        (atl (sub D n) Wf).plaqueEv (a.2, x) ∧
      secAtJ I.G j ω = (atl (sub D n) Wf).plaqueEv (a.2, x) ∧
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = glT D Wf n a ∧
      ω = SL2.aSL (j : ℝ) • I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x)) ∧
      PlaqueAtlasT.earlyPt (atl (sub D n) Wf) j ω = (a, x) ∧
      PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j := by
  have hc : (atl (sub D n) Wf).cmp a.2 ∈ I.G.completeC := (hfull i h.2.1).1
  have hHL : ω ∈ HLn Gs Ln j := by rw [hω]; exact h.2.2.2.2.2.1.2
  have hg : ω ∈ I.G.good := hHg j hHL.1.1
  obtain ⟨f1, f2, f3, f4⟩ := hit_facts (ω := ω) h hc hω hg
  have hga : ω ∈ goodAt I.G j := by
    refine ⟨hg.2, ?_⟩
    have e : I.G.sec (SL2.aSL (-(j : ℝ)) • ω) = (atl (sub D n) Wf).plaqueEv (a.2, x) := f3
    rw [e, (atl (sub D n) Wf).comp_plaqueEv (y := (a.2, x)) hc]; exact hc
  refine ⟨h.2.1, hc, hHL.1.1, hHL.1.2, hHL.2, hga, hg, f1, f2, f3, f4, hω, ?_, ?_⟩
  · rw [hω]; exact earlyPt_toZero (sub D n) Wf (hfull i) j h
  · exact (PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).2 (((atl D Wf).earlyPt_mem_iff j ω).2 hga)

end HitVis

section Build

variable (FI : FlatInputs I.G) (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k)
  {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
  (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
  (S : Set (Measure (unitAreaLocus A))) [Fact (ν (lab ⁻¹' S) ≠ 0)]

/-- **the numbers and sets of the patches** (C; tex 2943–2957, 3055–3150), everything chosen before
the constants `K` and the widths, with what they satisfy -/
structure PatchNum (Rl : Prop) (Pln : Submodule ℝ (Fin I.G.V.dV → ℝ) → I.G.Mt → Prop)
    (Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))) (L Vt : Set I.G.Mt) (Cq CW δy : ℝ) where
  Kb : Set I.G.Mt
  hKb : IsCompact Kb
  hKbf : Kb ⊆ interior (fdom I.G)
  n : ℕ
  Kp : ℕ
  Ap : Fin Kp → Set (Code I.G)
  hAp : ∀ i, MeasurableSet (Ap i)
  hfull : ∀ i, Ap i ⊆ (cubeReadD (sub D n)).full
  hcov : ∀ j, ∀ ω ∈ goodAt I.G j, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kr →
    (rdQ D Wf n j ω).1.2 ∈ ⋃ i, Ap i
  hbox : ∀ i, ∀ y : (atl (sub D n) Wf).𝒜 × (Fin p → ℝ), y.1 ∈ Ap i → y.2 ∈ Icc (0 : Fin p → ℝ) 1 →
    I.G.pr ((atl (sub D n) Wf).plaqueEv y) ∈ I.G.pr '' Kb
  κ₂ : ℝ
  hκ₂ : 0 ≤ κ₂
  Bad : ℕ → Set (unitAreaLocus A)
  Cp : ℝ
  hCp : 0 ≤ Cp
  Cσ : ℝ
  hCσ : 0 ≤ Cσ
  r₁ : ℝ
  θ₁ : ℝ
  hSu : PartSupply I FI Fl hr1 Rl Pln Kb L Cq κ₂ Bad Cp Cσ δy r₁ θ₁
  ρs : ℝ
  δm : ℝ
  c₁ : ℝ
  C₂ : ℝ
  r₂ : ℝ
  θ₂ : ℝ
  CT : ℝ≥0
  hLem : Lem85 I.G Kb L Vt ρs δm c₁ C₂ r₂ θ₂ CT
  rp : ℝ
  hrp : rp ≤ r₂
  hPB : ∀ i, ∀ a ∈ Ap i, ∀ a' ∈ Ap i, PairBd (atl (sub D n) Wf) Kb ρs rp δm c₁ C₂ a a'
  hCW : 0 ≤ CW

variable {FI Fl hr1 D Wf}
variable {Rl : Prop} {Pln : Submodule ℝ (Fin I.G.V.dV → ℝ) → I.G.Mt → Prop}
  {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} {L Vt : Set I.G.Mt} {Cq CW δyr : ℝ}
  (Z : PatchNum FI Fl hr1 D Wf Rl Pln Kr L Vt Cq CW δyr)
  {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {pG : (atl D Wf).𝒜 → ℕ} {ρ Rb : ℝ}
  {𝒢 : Set (ℕ × (atl D Wf).𝒜)} {lbl : ℕ × (atl D Wf).𝒜 → Measure (unitAreaLocus A)}
  {pix : ℕ × (atl D Wf).𝒜 → ℕ}
  {q : Bool} {LC : GeomAtlas.LabelCode (unitAreaLocus A)} {hlbl : Measurable lbl}
  {hpix : Measurable pix} {c cr δ : ℝ} {hc : 0 < c} {hcr : 0 < cr} {hδ : 0 < δ}
  {nN : ℕ} {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × (atl D Wf).𝒜) nN}
  {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {Rs : ℕ → Set (unitAreaLocus A)} {j₀ : ℕ}
  {Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}}

/-- **what the retained sources satisfy at the hits of the patches** (D; from the choice of `Rm`) -/
def HitsOK (Rb : ℝ) (𝒢 : Set (ℕ × (atl D Wf).𝒜)) (lbl : ℕ × (atl D Wf).𝒜 → Measure
    (unitAreaLocus A)) (C : CodeIn (atl D Wf)) (Gs : {s : Set (unitAreaLocus A) // MeasurableSet s})
    (Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × (atl D Wf).𝒜) nN)
    (W : ℕ → unitAreaLocus A → ℝ) (Rs : ℕ → Set (unitAreaLocus A)) (j₀ : ℕ) : Prop :=
  ∀ i j, j₀ ≤ j → ∀ a x, (a, x) ∈ hitQ D Wf ν S C (HLn Gs Ln) Z.n measurable_const (pt := fun
      _ => 0)
      Z.Ap i j → PlaqueAtlasT.toZero (atl (sub D Z.n) Wf) j (a, x) ∈ Rs j →
    HitOK I FI Fl hr1 D Wf Z.n Rl Pln Z.Kb L Cq Z.κ₂ Rb CW Z.Bad W 𝒢 lbl j a x ∧
      x ∈ Sat15Rel.marSet p Z.δm

/-- **the smallness of the widths and of the patch index** (C; tex 3180, 3207–3211, 4066–4070) -/
structure WidOK (Z : PatchNum FI Fl hr1 D Wf Rl Pln Kr L Vt Cq CW δyr) (c cr : ℝ) (j₀ : ℕ) :
    Prop where
  cb : ∃ cb, c ≤ cb ∧ cr ≤ cb ∧ Z.Cp * (cWid I.G.V Z.κ₂ CW * cb) ≤ Z.θ₂ ∧
    ∀ j, j₀ ≤ j → Z.Cσ * Real.exp (-(δyr * j)) * (Z.Cp * (cWid I.G.V Z.κ₂ CW * cb)) ≤ Z.θ₁ ∧
      Z.Cσ * Real.exp (-(δyr * j)) * (Z.Cp * (cWid I.G.V Z.κ₂ CW * cb)) ≤ Z.θ₂

/-- **Lemma 8.5 at every pair of labels of one bin of a patch** (tex 3055–3150, 3224–3246) -/
theorem pair_facts (hP : PixOK I.G (atl D Wf) hd pG 𝒢 Rb ρ pix)
    (hG : ∀ a ∈ 𝒢, LabOK I.G (atl D Wf) lbl I.relStab a) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ Z.r₁)
    (hs : PatchSmall K I.G.V Z.κ₂ ρ) (hW : ∀ i, Measurable (W i)) (hRs : ∀ j, MeasurableSet (Rs j))
    (hH : HitsOK ν S Z Rb 𝒢 lbl (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) Gs Ln W Rs j₀)
    (hw : WidOK Z c cr j₀) (i : Fin Z.Kp) (N j : ℕ) (hj : j₀ ≤ j) (mz : ℤ)
    {a a' : Lb D Wf Z.n} (ha : a.2 ∈ Z.Ap i) (ha' : a'.2 ∈ Z.Ap i)
    (hbin : binQ D Wf (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) Z.n (fun _ => 0) j mz
        a' =
      binQ D Wf (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) Z.n (fun _ => 0) j mz a) :
    ExpandsOn (domQ D Wf ν S (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) (HLn Gs Ln) Z.n
        (pt := fun _ => 0) measurable_const Z.Ap W Bst Rs i N j mz a)
        (fun x => PhiC D Wf Z.n (PhiG D Wf Z.Kp) i N j ((a, x), a')) 1 Z.CT ∧
      ∀ x ∈ domQ D Wf ν S (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) (HLn Gs Ln) Z.n
        (pt := fun _ => 0) measurable_const Z.Ap W Bst Rs i N j mz a,
        dist x (PhiC D Wf Z.n (PhiG D Wf Z.Kp) i N j ((a, x), a')) ≤ Z.δm ∧
        Sat13Rel.trMat I.G j ((atl (sub D Z.n) Wf).plaqueEv (a'.2,
          PhiC D Wf Z.n (PhiG D Wf Z.Kp) i N j ((a, x), a'))) =
            Sat13Rel.trMat I.G j ((atl (sub D Z.n) Wf).plaqueEv (a.2, x)) ∧
        I.G.sec (SL2.aSL (j : ℝ) • I.G.pr ((atl (sub D Z.n) Wf).plaqueEv (a'.2,
          PhiC D Wf Z.n (PhiG D Wf Z.Kp) i N j ((a, x), a')))) ∈ Vt := by
  obtain ⟨cb, h1, h2, h3, h4⟩ := hw.cb
  have hb := ψS_of_binQ D Wf (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) Z.n
    (pt := fun _ => 0) N j (m₁ := mz) (m₂ := mz) (by simp) hbin
  obtain ⟨e1, e2, e3⟩ := close_of_ψS hb
  refine pair85 (W := W) Z.hCp Z.hCσ Z.hSu Z.hLem hP hG Z.hκ₂ hρ hρ₁ hs Z.hCW Z.hrp
    (Z.hPB i _ ha _ ha') e1 e2 e3
    (measurableSet_domQ D Wf ν S _ Z.n measurable_const Bst (measurableSet_HLn Gs Ln) Z.hAp hW hRs
      i N j mz a) (fun x hx => ?_) h1 h2 (h4 j hj).1 h3 (h4 j hj).2
  refine ⟨(hH i j hj a x hx.1 hx.2.1).1, ?_⟩
  set ω := PlaqueAtlasT.toZero (atl (sub D Z.n) Wf) j (a, x) with hω
  have h5 := exp_mjOf_le (W := W) Bst (patchHs (fun j => rdQ D Wf Z.n j) (hitQ D Wf ν S
    (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) (HLn Gs Ln) Z.n (pt := fun _ => 0)
      measurable_const Z.Ap i)) N j ω (Real.exp_pos ((j : ℝ) - W j ω))
    (by rw [Real.log_exp]; ring)
  have h6 : mjOf W Bst (patchHs (fun j => rdQ D Wf Z.n j) (hitQ D Wf ν S
    (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) (HLn Gs Ln) Z.n (pt := fun _ => 0)
      measurable_const Z.Ap i)) N j ω = mz := hx.2.2
  rw [h6, ← Real.exp_add (-(j : ℝ))] at h5
  have e : -(j : ℝ) + ((j : ℝ) - W j ω) = -W j ω := by ring
  rw [e] at h5
  exact h5

variable {δy cy : {c : ℝ // 0 < c}}

/-- **the patches of the discrete stage** (`Sat14Disc.DiscPatchIn`; tex 2943–2957, 3101–3246),
constructed: the partner is `PhiG`, Lemma 8.5 is proved -/
noncomputable def mkQ (hP : PixOK I.G (atl D Wf) hd pG 𝒢 Rb ρ pix)
    (hG : ∀ a ∈ 𝒢, LabOK I.G (atl D Wf) lbl I.relStab a) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ Z.r₁)
    (hs : PatchSmall K I.G.V Z.κ₂ ρ) (hW : ∀ i, Measurable (W i)) (hRs : ∀ j, MeasurableSet (Rs j))
    (hH : HitsOK ν S Z Rb 𝒢 lbl (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) Gs Ln W Rs j₀)
    (hw : WidOK Z c cr j₀) (hBs : max (2 / cy.1) (3 / δy.1) < Bst) :
    DiscPatchIn D Wf ν S (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) Ln W Bst Rs j₀ Kr
      δy cy Gs where
  n := Z.n
  Kp := Z.Kp
  Ap := Z.Ap
  hAp := Z.hAp
  hfull := Z.hfull
  pt := fun _ => 0
  hpt := measurable_const
  Npt := 1
  hNpt := fun _ => zero_lt_one
  Φg := PhiG D Wf Z.Kp
  hΦg := fun i N j => measurable_PhiG D Wf i N j
  CT := Z.CT
  hexp := fun i N j mz hj => by
    have hc' := ae_mem_lawQ D Wf ν S (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) Z.n
      (measurableSet_HLn Gs Ln) (Z.hAp i) j
    filter_upwards [Rel24.PatchIn.ae_fst_compProd hc', Rel24.PatchIn.ae_snd_match
      (measurable_binQ D Wf (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) Z.n
        (pt := fun _ => 0) measurable_const j mz) hc',
      ae_matchKernel_fiber _ (measurable_binQ D Wf (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr
        hδ) Z.n (pt := fun _ => 0) measurable_const j mz)] with y h1 h2 h3
    obtain ⟨k1, k2⟩ := pair_facts (Bst := Bst) ν S Z hP hG hρ hρ₁ hs hW hRs hH hw i N j hj mz h1
        h2 h3
    refine ⟨k1, fun x hx1 hx2 hx3 => ?_⟩
    have h5 := (k2 x ⟨hx1, hx2, hx3⟩).1
    have h6 := (hH i j hj _ x hx1 hx2).2
    exact ⟨fun k => by
      have h7 := abs_le.1 ((dist_le_pi_dist x _ k).trans h5)
      have := (h6 k).1
      simp only [Pi.zero_apply]; linarith [h7.2], fun k => by
      have h7 := abs_le.1 ((dist_le_pi_dist x _ k).trans h5)
      have := (h6 k).2
      simp only [Pi.one_apply]; linarith [h7.1]⟩
  hcov := Z.hcov
  Cb := I.G.pr '' Z.Kb
  hCb := Z.hKb.image I.G.pr_cont
  hbox := Z.hbox
  hBs := hBs

/-- labels of one bin have one patch index -/
lemma pix_of_binQ {n : ℕ} {pt : Code I.G → ℕ} {j : ℕ} {mz : ℤ} {a a' : Lb D Wf n}
    (h : binQ D Wf (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) n pt j mz a' =
      binQ D Wf (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) n pt j mz a) :
    pix (glT D Wf n a) = pix (glT D Wf n a') :=
  (close_of_ψS (ψS_of_binQ D Wf (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) n
    (pt := pt) 0 j (m₁ := mz) (m₂ := mz) (by simp) h)).1

/-! ## The depth comparison -/

section Depth

variable {hFl : I.IsCanonFlag FI ν Fl}
  (DL : FlagLabelIn I FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (atl D Wf) Kr)

/-- the Lipschitz constant of the planes `F` in the coordinates of the message code -/
noncomputable def cFL (V : VModel) : ℝ := cAP V * cIn V * ((V.dV : ℝ) * V.dV)

lemma cFL_nonneg (V : VModel) : 0 ≤ cFL V := by
  have := cAP_nonneg V; have := cIn_nonneg V; unfold cFL; positivity

lemma cFL_eq (V : VModel) (hd : K.d = V.dV) (s : ℝ) :
    cAP V * cIn V * (Ldd K * s) = cFL V * s := by
  unfold cFL Ldd; rw [hd]; ring

/-- the planes `F` of two hits with close coordinates of `P` -/
theorem nearF_hit {j : ℕ} {ω ω' : unitAreaLocus A} (h : ω ∈ DL.H j) (h' : ω' ∈ DL.H j)
    {b b' : ℕ × (atl D Wf).𝒜} (hb : (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = b)
    (hb' : (PlaqueAtlasT.earlyPt (atl D Wf) j ω').1 = b') (hc : (atl D Wf).cmp b.2 ∈ I.G.completeC)
    (hc' : (atl D Wf).cmp b'.2 ∈ I.G.completeC) (hd : K.d = I.G.V.dV) {s : ℝ} (hs : 0 ≤ s)
    (H : ∀ i, |prA I.G (atl D Wf) hd b i - prA I.G (atl D Wf) hd b' i| ≤ s) :
    NearV (DL.Gp b ⊔ Submodule.span ℝ {DL.ln b}) (DL.Gp b' ⊔ Submodule.span ℝ {DL.ln b'})
      (cFL I.G.V * s) := by
  subst hb hb'
  rw [← cFL_eq (K := K) I.G.V hd]
  exact nearF_of_prA I.G (atl D Wf) hd hc hc' hs H (DL.hPF j ω h) (DL.hPF j ω' h')

lemma norm_EN {n : ℕ} (v : Fin n → ℝ) : ‖(WithLp.toLp 2 v : EN n)‖ = eucl v := (eucl_eq_norm v).symm

set_option maxHeartbeats 1600000 in
/-- **data for the depth comparison on a patch, constructed** (`Sat11Depth.PatchDepthLow`; tex
1940–1968, 3101–3211).  `htF`: the terminal norm that the prover has named, in the flat frame of
the marked lift; `hVt`: the ends in `Vt` lie in `Ct`; the numbers `LF, δ₁, δy₁, γ, C₁` satisfy the
smallness conditions of tex 3180, 3207–3211 -/
noncomputable def mkDepth (hP : PixOK I.G (atl D Wf) hd pG 𝒢 Rb ρ pix)
    (hG : ∀ a ∈ 𝒢, LabOK I.G (atl D Wf) lbl I.relStab a) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ Z.r₁)
    (hs : PatchSmall K I.G.V Z.κ₂ ρ) (hW : ∀ i, Measurable (W i)) (hRs : ∀ j, MeasurableSet (Rs j))
    (hH : HitsOK ν S Z Rb 𝒢 lbl (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) Gs
      (DL.depth hFl).L W Rs j₀)
    (hw : WidOK Z c cr j₀) (hBs : max (2 / cy.1) (3 / δy.1) < Bst)
    (hln : ∀ a a', pix a = pix a' → (∀ k, |DL.ln a k| ≤ 1) → ∀ k, |DL.ln a k - DL.ln a' k| ≤ ρ)
    (I7 : Sec7Inputs I.G) (hL : LabelData ν lab) (hSm : MeasurableSet S)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ)))
    (hG1 : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ lblG0 ν (atl D Wf)
      (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ) lab)
    (hH1 : ∀ᵐ ω ∂(stageMeas ν lab S), ∀ j, ω ∈ HLn Gs (DL.depth hFl).L j)
    (i : Fin Z.Kp) (qd : ℕ → unitAreaLocus A → ℝ) {Cq' γH : ℝ} {Cf Ce : ℝ≥0}
    {Ct : Set (unitAreaLocus A)} (hVt : ∀ x ∈ μ.support, I.G.sec x ∈ Vt → x ∈ Ct)
    (htF : ∀ ω ∈ DL.H 0, ω ∈ Ct → Real.exp (DL.tF ω) = Metric.infDist (WithLp.toLp 2
        ((1 : Matrix (Fin I.G.V.N) (Fin I.G.V.N) ℝ) *ᵥ
          flatRep I FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) 0 ω) : EN I.G.V.N)
      (((SE (DL.Gp (PlaqueAtlasT.earlyPt (atl D Wf) 0 ω).1)).map
        (TE (1 : Matrix (Fin I.G.V.N) (Fin I.G.V.N) ℝ) : EN I.G.V.N →ₗ[ℝ] EN I.G.V.N) ⊔
          LE ((1 : Matrix (Fin I.G.V.N) (Fin I.G.V.N) ℝ) *ᵥ I.G.V.absP (rows I.G 0 ω).2) :
            Submodule ℝ (EN I.G.V.N)) : Set (EN I.G.V.N)))
    (LF δ₁ δy₁ γ C₁ : ℝ≥0) (hLF : cFL I.G.V ≤ LF)
    (hδ₁ : 2 * (cFL I.G.V * ρ) + (I.G.V.N + 1) * ρ ≤ δ₁)
    (hδy₁ : cAP I.G.V * ((I.G.V.dV + 1) * ρ) ≤ δy₁) (hγ : Cf * (Ce * (1 : ℝ≥0)) * γH ≤ γ)
    (hC₁ : 1 * Ce ≤ C₁ ∧ 1 * 1 * Ce ≤ C₁)
    (hsm : 6 * (Cf * Cq') * (2 * δ₁ + C₁ * (C₁ * δy₁) + LF * c * Real.exp 2 * (C₁ * (Cf * Cq'))) +
      2 * (C₁ * (LF * c * Real.exp 2) * (Cf * Cq')) +
      8 * (C₁ + 1) * ((C₁ + C₁ * (LF * c * Real.exp 2)) * (1 + Cf * Cq')) *
        (2 * (γ * ((C₁ + C₁ * (LF * c * Real.exp 2)) * (5 + 4 * (Cf * Cq')))) +
        (2 * δ₁ + C₁ * (C₁ * δy₁) + LF * c * Real.exp 2 * (C₁ * (Cf * Cq')))) ≤ 1 / 2) :
    PatchDepthLow ((mkQ ν S Z hP hG hρ hρ₁ hs hW hRs hH hw hBs).branch I7 hL hSm hfacts hG1 hH1 i
        qd Cq') (DL.depth hFl).L DL.tF (fun j ω => I.G.V.absP (rows I.G j ω).2)
      (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ).pc c γH Cf Ce Ct := by
  have hHg : ∀ j, (DL.depth hFl).L.H j ⊆ I.G.good := DL.hHg
  set B := (mkQ ν S Z hP hG hρ hρ₁ hs hW hRs hH hw hBs).branch I7 hL hSm hfacts hG1 hH1 i
    qd Cq' with hB
  -- the facts at a pair
  have key : ∀ N j p', Pair B N j p' →
      (p'.1.1, p'.1.2) ∈ hitQ D Wf ν S (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ)
        (HLn Gs (DL.depth hFl).L) Z.n (pt := fun _ => 0) measurable_const Z.Ap i j ∧
      (p'.2, B.Φc N j p') ∈ hitQ D Wf ν S (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ)
        (HLn Gs (DL.depth hFl).L) Z.n (pt := fun _ => 0) measurable_const Z.Ap i j ∧
      pix (glT D Wf Z.n p'.1.1) = pix (glT D Wf Z.n p'.2) ∧
      SrcOK I.G (atl D Wf) 𝒢 lbl I.relStab Rb Z.κ₂ (glT D Wf Z.n p'.1.1) ∧
      Sat13Rel.trMat I.G j ((atl (sub D Z.n) Wf).plaqueEv (p'.2.2, B.Φc N j p')) =
        Sat13Rel.trMat I.G j ((atl (sub D Z.n) Wf).plaqueEv (p'.1.1.2, p'.1.2)) ∧
      I.G.sec (SL2.aSL (j : ℝ) • I.G.pr ((atl (sub D Z.n) Wf).plaqueEv
        (p'.2.2, B.Φc N j p'))) ∈ Vt := by
    rintro N j ⟨⟨a, x⟩, a'⟩ hp
    have h1 := hp.hit
    have h2 : (a', B.Φc N j ((a, x), a')) ∈ hitQ D Wf ν S
        (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ)
        (HLn Gs (DL.depth hFl).L) Z.n (pt := fun _ => 0) measurable_const Z.Ap i j :=
      not_not.1 hp.exc
    have hb := hp.bin
    have h3 := pair_facts (Bst := Bst) ν S Z hP hG hρ hρ₁ hs hW hRs hH hw i N j hp.hj _ h1.2.1
      h2.2.1 hb
    obtain ⟨-, h4, h5⟩ := h3.2 x ⟨h1, hp.ret, rfl⟩
    obtain ⟨hO, -⟩ := hH i j hp.hj a x h1 hp.ret
    exact ⟨h1, h2, pix_of_binQ hb, hO.src, h4, h5⟩
  refine
    { Ch := fun _ => 1
      Cc := 1
      hCh := fun ω _ _ u => ?_
      htF := htF
      γ := γ
      LF := LF
      δ := δ₁
      δy := δy₁
      hKp := fun N j p' hp => ?_
      hT := fun N j p' _ hp => ?_
      hγc := hγ
      hFL := fun N j p' _ hp s hs0 h => ?_
      hG := fun N j p' _ hp => ?_
      hyn := fun N j p' _ hp => ?_
      C₁ := C₁
      hC₁ := by simpa using hC₁
      hsm := hsm }
  · have e : TE (1 : Matrix (Fin I.G.V.N) (Fin I.G.V.N) ℝ) u = u := by
      show TE _ (WithLp.toLp 2 u.ofLp) = _
      rw [TE_toLp, one_mulVec]
    rw [e]; simp
  · obtain ⟨-, h2, -, -, -, h5⟩ := key N j p' hp
    obtain ⟨-, -, -, -, -, -, hg, -⟩ := hit_vis hHg Z.hfull h2 rfl
    exact hVt _ hg.2 h5
  · obtain ⟨h1, h2, -, -, h4, -⟩ := key N j p' hp
    obtain ⟨-, -, -, -, -, -, hg, -, -, hv, -⟩ := hit_vis hHg Z.hfull h1 rfl
    obtain ⟨-, -, -, -, -, -, hg', -, -, hv', -⟩ := hit_vis hHg Z.hfull h2 rfl
    have e : I.G.sec (SL2.aSL (-(j : ℝ)) • PlaqueAtlasT.toZero (atl (sub D Z.n) Wf) j
      (p'.2, B.Φc N j p')) = _ := hv'
    have e2 : I.G.sec (SL2.aSL (-(j : ℝ)) • PlaqueAtlasT.toZero (atl (sub D Z.n) Wf) j
      (p'.1.1, p'.1.2)) = _ := hv
    exact congrArg (fun M => (1 : Matrix (Fin I.G.V.N) (Fin I.G.V.N) ℝ) * M)
      ((flatTr_eq I.G j hg').trans ((congrArg (fun γ => I.G.ρabs γ⁻¹)
        ((congrArg _ e).trans (h4.trans (congrArg _ e2).symm))).trans (flatTr_eq I.G j hg).symm))
  · obtain ⟨h1, h2, -⟩ := key N j p' hp
    obtain ⟨-, hc1, hH1', -, -, -, -, -, -, -, hl, -⟩ := hit_vis hHg Z.hfull h1 rfl
    obtain ⟨-, hc2, hH2', -, -, -, -, -, -, -, hl', -⟩ := hit_vis hHg Z.hfull h2 rfl
    rw [GE_sup, GE_sup]
    refine NearV.toSE ?_
    refine (nearF_hit DL hH1' hH2' rfl rfl (by rw [hl]; exact hc1) (by rw [hl']; exact hc2) hd hs0
      fun k => ?_).mono (mul_le_mul_of_nonneg_right hLF hs0)
    have h3 := h (Fin.castAdd _ k)
    rw [abs_sub_comm]
    rwa [std_pc_left, std_pc_left] at h3
  · obtain ⟨h1, h2, h3, h4, -⟩ := key N j p' hp
    obtain ⟨-, hc1, hH1', -, -, -, -, -, -, -, hl, -⟩ := hit_vis hHg Z.hfull h1 rfl
    obtain ⟨-, hc2, hH2', -, -, -, -, -, -, -, hl', -⟩ := hit_vis hHg Z.hfull h2 rfl
    obtain ⟨-, -, k3, -⟩ := hP.hcl _ _ h3 h4.mem h4.row
    refine NearV.toSE ((near_G (DL.hlnG j _ hH1') (DL.hlnG j _ hH2') (DL.hln1 j _ hH2')
      (ε := cFL I.G.V * ρ) (s := (I.G.V.N + 1) * ρ) ?_ ?_).mono hδ₁)
    · refine (eucl_le_sup _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine (pi_norm_le_iff_of_nonneg hρ).2 fun k => ?_
      rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm]
      have h5 := hln _ _ h3 (fun k => by
        have h6 := DL.hln1 j _ hH1'
        have h7 := abs_apply_le_eucl (DL.ln (PlaqueAtlasT.earlyPt (atl D Wf) j
          (PlaqueAtlasT.toZero (atl (sub D Z.n) Wf) j (p'.1.1, p'.1.2))).1) k
        have h8 : eucl (DL.ln (PlaqueAtlasT.earlyPt (atl D Wf) j
          (PlaqueAtlasT.toZero (atl (sub D Z.n) Wf) j (p'.1.1, p'.1.2))).1) = 1 := by
          have h9 := eucl_sq (DL.ln (PlaqueAtlasT.earlyPt (atl D Wf) j
            (PlaqueAtlasT.toZero (atl (sub D Z.n) Wf) j (p'.1.1, p'.1.2))).1)
          rw [h6] at h9
          exact (pow_eq_one_iff_of_nonneg (eucl_nonneg _) two_ne_zero).1 h9
        rw [h8, hl] at h7
        exact h7) k
      rw [← hl, ← hl'] at h5
      exact h5
    · refine nearF_hit DL hH1' hH2' rfl rfl (by rw [hl]; exact hc1) (by rw [hl']; exact hc2) hd hρ
        fun k => ?_
      rw [hl, hl']; exact k3 k
  · obtain ⟨h1, h2, h3, h4, -⟩ := key N j p' hp
    obtain ⟨-, hc1, -, -, -, hga, -, -, -, -, hl, -, -, hh⟩ := hit_vis hHg Z.hfull h1 rfl
    obtain ⟨-, hc2, -, -, -, hga', -, -, -, -, hl', -, -, hh'⟩ := hit_vis hHg Z.hfull h2 rfl
    obtain ⟨-, -, -, k4⟩ := hP.hcl _ _ h3 h4.mem h4.row
    have e1 := (stratum_rows I.G (atl D Wf) hga hh.2).2
    have e2 := (stratum_rows I.G (atl D Wf) hga' hh'.2).2
    rw [hl] at e1; rw [hl'] at e2
    show ‖(WithLp.toLp 2 (I.G.V.absP (rows I.G j (PlaqueAtlasT.toZero (atl (sub D Z.n) Wf) j
      (p'.1.1, p'.1.2))).2 - I.G.V.absP (rows I.G j (PlaqueAtlasT.toZero (atl (sub D Z.n) Wf) j
        (p'.2, B.Φc N j p'))).2) : EN I.G.V.N)‖ ≤ δy₁
    rw [← e1, ← e2, ← map_sub, norm_EN]
    refine (eucl_absP_le _ _).trans (le_trans ?_ hδy₁)
    refine mul_le_mul_of_nonneg_left ((eucl_le_sup _).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))) (cAP_nonneg _)
    refine (pi_norm_le_iff_of_nonneg hρ).2 fun k => ?_
    rw [Real.norm_eq_abs, Pi.sub_apply]; exact k4 k

end Depth

end Build

end Sat16Com
end RationalBilliards
