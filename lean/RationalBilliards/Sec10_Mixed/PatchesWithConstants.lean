/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.ExpansionEnlargedLabels

/-!
# The patches of a mixed stage with all their constants

Paper, tex 2943–2957, 3204–3260 (Lemma 8.5), 4137–4150, 4170–4201, 4247–4288.

* `AngAt`: the terminal angle of `T D̃` and `Q` for a plane; `termAng_of_plane`;
* `SrcHit`: what is used of a retained source, at the label of its earlier point;
* `mixHit_of_src`: the facts `MixHit` at the reading of the source by the enlarged cubes;
* `cover_of_regCpt`: its compact set and the loss `hCc` from `Sat13Rel.exists_regCpt`.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat16Com

open StageChartsV2 LabelMeas MixedCase Dynamics Moduli StratumCharts StageCodingV3 StratumDisc
  StratumDisc2 Thm18 Thm18.StratumInputs PatchCharts Sat9Mix Sat10Mix Sat11Mix Sat14Mix Sat10Inc
  GeomAtlas GeomCoords CoordData GeomCharts Sat10Inc.EnlIn Sat15Com Sat15Mix StageIncV3
  DiscreteAssembly MixedAssembly Sat11Com Sat15Disc Sat10Len CaseQFree Sat12Rel
  StageTestsV4 Sat13Disc Sat14Disc Sat14Com Sat9Box ChartRestStage
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {p : ℕ}

/-- **the angle of `T E` and `E ∩ K`-orthogonal relative vectors at the terminal point** (tex
4193–4200), for a plane `E` and a marked point `q` with terminal point `a_j pr q` -/
def AngAt (G : Cover (g := g) (κ := κ) μ) (E : Submodule ℝ (Fin G.V.dV → ℝ)) (q : G.Mt) (j : ℕ)
    (c₀ : ℝ) : Prop :=
  ∀ u, G.ρ (Sat13Rel.trMat G j q) u ∈ E →
    G.V.Ωf u (G.dev (G.sec (SL2.aSL (j : ℝ) • G.pr q))).2 = 0 →
      ∀ w, G.V.absP w = 0 → (∀ s ∈ E, G.V.absP s = 0 → relP G.V s ⬝ᵥ relP G.V w = 0) →
        eucl w ≤ c₀ * eucl (u + w)

lemma termAng_of_plane (G : Cover (g := g) (κ := κ) μ)
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {q : ℕ} {P : PlaqueAtlas G Wf q}
    {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) {x : Fin q → ℝ} {j : ℕ} {c₀ : ℝ}
    (h : AngAt G (planeX P a.2) (P.plaqueEv (a.2, x)) j c₀) : TermAng G P a x j c₀ :=
  fun u hu hy w hw => h u hu hy w hw.1 fun s hs hs0 => by
    rw [planeX_eq_labFrame P ha] at hs
    obtain ⟨c, rfl⟩ := hs
    exact hw.2 c hs0

variable {I : StratumInputs 𝔐 μ}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}

section Src

variable (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  (GD : GeomData I) (Pc : CaseParam.PCoord I (Lbl I) dw dq)
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
  (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ) {Lq : ℝ} (hLq : 0 < Lq)
  (FI : FlatInputs I.G) (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k)
  {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2) (ℓ : ℕ)

/-- `D̃` at the earlier point of a source -/
noncomputable abbrev dtS (j : ℕ) (ω : unitAreaLocus A) : Submodule ℝ (Fin I.G.V.dV → ℝ) :=
  dtL D Wf Pc.D (DmL Pc.D lq hlq Bq) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1

/-- `|v̂|` at the earlier point of a source (tex 4137) -/
noncomputable abbrev alSr (lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ) (j : ℕ)
    (ω : unitAreaLocus A) : ℝ :=
  ofC D Wf Pc.D (αS Pc lq j) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1

/-- **what is used of a retained source `ω` at the visit `j`** (tex 4137–4150, 4193–4201):
`mem, term` (C) the marked points in compact sets, `bad` (proved: the exceptional set of the
matched pairs), `qn` (Corollary 5.9), `flag` `Ê_ℓ ⊂ D̃`, `split` (tex 4155–4158) the sum `D̃ ⊕ Q'`
is direct with one bound, `ang` (tex 4193–4200), `al1` `|α| ≤ 1` (tex 4149–4150), `alb` (tex
4145–4148) `|α| ≪ b_j`, `marg` (C) the margin of the cube coordinate (tex 2943–2957). That `y ∈ D̃`
and `α ≠ 0` is proved -/
structure SrcHit (C₀ L : Set I.G.Mt) (Cq c₀ Cα Cs δm : ℝ) (Bad : ℕ → Set (unitAreaLocus A))
    (j : ℕ) (ω : unitAreaLocus A) : Prop where
  mem : secAtJ I.G j ω ∈ C₀
  bad : ω ∉ Bad j
  term : I.G.sec ω ∈ L
  qn : I.qnPin FI Fl hr1 j ω ≤ Cq
  flag : ∀ u, I.ptLift FI Fl ℓ (secAtJ I.G j ω) *ᵥ u ∈ dtS D Wf Pc hlq Bq j ω
  split : ∀ e ∈ dtS D Wf Pc hlq Bq j ω,
    ∀ w ∈ QpL D Wf Pc hlq Bq (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1, eucl w ≤ Cs * eucl (e + w)
  ang : AngAt I.G (dtS D Wf Pc hlq Bq j ω) (secAtJ I.G j ω) j c₀
  al1 : |alSr D Wf Pc lq j ω| ≤ 1
  alb : |alSr D Wf Pc lq j ω| ≤ Cα * bT I FI Fl hr1 j ω
  marg : ∀ k, δm ≤ ((RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j ω)).2 k ∧
    ((RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j ω)).2 k ≤ 1 - δm

variable {D Wf GD Pc hlq Bq hLq FI Fl hr1 ℓ} {hp1 : p + 1 ≤ I.G.V.dV - 1}

/-- the direction `e` of an independent frame is not zero -/
lemma e_ne_zero_of_full {D₁ : I.CoordData dw dq} {q : I.G.Mt} (h : D₁.Full q) : D₁.e q ≠ 0 := by
  classical
  intro h0
  have h1 : D₁.Z q *ᵥ Pi.single (Sum.inr (Sum.inl ())) 1 = 0 := by
    funext i
    rw [mulVec_single_one]
    show D₁.e q i = 0
    rw [h0]; rfl
  have h2 := D₁.Lm_Z_mulVec h (Pi.single (Sum.inr (Sum.inl ())) 1)
  rw [h1, mulVec_zero] at h2
  have h3 := congrFun h2 (Sum.inr (Sum.inl ()))
  simp at h3

/-- `y ∈ D̃` (tex 4117) -/
lemma row_mem_dtS {top : Prop} {j : ℕ} {ω : unitAreaLocus A}
    (hG : ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) top Wst lab j) (hp : p = dw + 1) :
    (I.G.dev (secAtJ I.G j ω)).2 ∈ dtS D Wf Pc hlq Bq j ω := by
  obtain ⟨h4, h5⟩ := labGeo_early (D := D) (Wf := Wf) hG hp
  refine (h4.mem_dtL hp h5).2 ⟨0, Pi.single 0 1, 0, ?_⟩
  rw [zero_smul, zero_smul, zero_add, add_zero, Mw_mulVec]
  have e1 : (fun k : Fin dw => (Pi.single 0 1 : Fin (dw + 1) → ℝ) k.succ) = 0 := by
    funext k; simp [Fin.succ_ne_zero]
  rw [e1, mulVec_zero, add_zero, Pi.single_eq_same, one_smul]
  refine I.G.comp_fiber _ _ ?_
  rw [comp_lbase h5, early_eq hG.1]
  exact (D.cmpOf_codeOf _).symm

/-- `α ≠ 0` at every good source: `e ∉ W + K` (tex 4110–4111) -/
lemma alSr_ne_zero {top : Prop} {j : ℕ} {ω : unitAreaLocus A}
    (hG : ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) top Wst lab j) (hp : p = dw + 1) :
    alSr D Wf Pc lq j ω ≠ 0 := by
  obtain ⟨h4, h5⟩ := labGeo_early (D := D) (Wf := Wf) hG hp
  set a := (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 with ha
  have hcb : I.G.comp (lbase D Wf a) = D.cmpOf a.2 := comp_lbase h5
  have h1 : (Pc.D (D.lbl a.2)).e (lbase D Wf a) ≠ 0 := e_ne_zero_of_full h4.fr.1
  have h2 : (Pc.D (D.lbl a.2)).e (I.G.Φ (I.G.comp (lbase D Wf a)) 0) =
      (Pc.D (D.lbl a.2)).e (lbase D Wf a) :=
    (Pc.D (D.lbl a.2)).const_e _ _ (I.G.comp_Φ _ (by rw [hcb]; exact h5) _)
  refine eucl_ne_zero ?_
  show unitS _ • (Pc.D (D.lbl a.2)).e (I.G.Φ (I.G.comp (lbase D Wf a)) 0) ≠ 0
  rw [h2]
  exact smul_ne_zero (unitS_pos _).ne' h1

/-- labels with one larger coset have one `Q'` -/
lemma QpL_congr {a a' : ℕ × (atl D Wf).𝒜} (h : secC D Wf Pc.D a = secC D Wf Pc.D a') :
    QpL D Wf Pc hlq Bq a = QpL D Wf Pc hlq Bq a' := by
  have h1 : D.lbl a.2 = D.lbl a'.2 := congrArg Prod.fst h
  have h2 : (secC D Wf Pc.D a).2 = (secC D Wf Pc.D a').2 := congrArg Prod.snd h
  unfold QpL
  rw [h2]
  generalize (secC D Wf Pc.D a').2 = c
  have key : ∀ η η' : Lbl I, η = η' → LinearMap.range (QpM (DmL Pc.D lq hlq Bq η) c).mulVecLin =
      LinearMap.range (QpM (DmL Pc.D lq hlq Bq η') c).mulVecLin := by
    rintro η _ rfl; rfl
  exact key _ _ h1

/-- **the facts at the reading of a retained source** (tex 4117–4132, 4279) -/
theorem mixHit_of_src {C₀ Kb L : Set I.G.Mt} (hCK : C₀ ⊆ Kb) {Cq c₀ Cα Cs δm : ℝ}
    {Bad : ℕ → Set (unitAreaLocus A)} {top : Prop} {j : ℕ} {ω : unitAreaLocus A} (hp : p = dw + 1)
    (hG : ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) top Wst lab j)
    (H : SrcHit D Wf GD Pc hlq Bq hLq FI Fl hr1 ℓ C₀ L Cq c₀ Cα Cs δm Bad j ω) :
    MixHit D Wf GD Pc hlq Bq hp1 FI Fl hr1 ℓ Kb L Cq c₀ Cα Cs Bad hLq j
      ((RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j ω)).1
      ((RdE D GD D.hlab Pc hlq Bq hLq).r (secAtJ I.G j ω)).2 := by
  set R := RdE D GD D.hlab Pc hlq Bq hLq with hR
  set v := (R.r (secAtJ I.G j ω)).1 with hv
  set x := (R.r (secAtJ I.G j ω)).2 with hx
  have hev : R.ev (v, x) = secAtJ I.G j ω := R.ev_r _ hG.1.2
  have hgy : SL2.aSL (-(j : ℝ)) • ω ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 hG.2.1
  have hpr : I.G.pr (secAtJ I.G j ω) = SL2.aSL (-(j : ℝ)) • ω := I.G.pr_sec _ hgy.2
  have hback : SL2.aSL (j : ℝ) • I.G.pr (secAtJ I.G j ω) = ω := by rw [hpr, aSL_cancel]
  have hgs := gsL_src (D := D) (Wf := Wf) (GD := GD) (hlab := D.hlab) (hLq := hLq) (K :=
    Sat13Rel.K85 I.G)
    (hd := rfl) hG hp
  have hgE : v ∈ GsE D Wf Pc hlq Bq := hgs.1
  have hS := sameEnl_src (D := D) (Wf := Wf) (hme := measurable_eMix GD D.hlab Pc
    (DmL Pc.D lq hlq Bq) hlq) (hL := hLq) hG hp
  obtain ⟨h4, h5⟩ := labGeo_early (D := D) (Wf := Wf) hG hp
  have hpl : dtE D Wf Pc hlq Bq j v = dtS D Wf Pc hlq Bq j ω := hS.plane
  have hal : alE D Wf Pc lq j v = alSr D Wf Pc lq j ω :=
    congrArg (αS Pc lq j) (hS.secC_eq h4 hp h5)
  have hLG := labGeo_cube (D := D) (GD := GD) (hlab := D.hlab) (hLq := hLq) (Wf := Wf) hG hp
  have hQ' : QpL D Wf Pc hlq Bq (j, alC (D := D) v) =
      QpL D Wf Pc hlq Bq (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 :=
    QpL_congr (hS.secC_eq h4 hp h5)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := R.hIb _ hG.1.2
    exact ⟨fun k => (h1 k (mem_univ k)).1, fun k => (h1 k (mem_univ k)).2.le⟩
  · rw [hev]; exact hCK H.mem
  · rw [hev, hpr]; exact hgy
  · rw [hev, hpr]; rfl
  · rw [hev, hback]; exact H.bad
  · rw [hev, hback]; exact H.term
  · rw [hev, hback]; exact H.qn
  · rw [hev, hpl]; exact row_mem_dtS hG hp
  · rw [hev, hpl]; exact H.flag
  · refine termAng_of_plane I.G (cmpl_atlB.2 (GsB_of_GsE hgE)) ?_
    have e1 : (atlB D Wf GD Pc hlq Bq hp1).plaqueEv (trL (I := I) (alC (D := D) v),
        toS D GD Pc hlq Bq hLq v x) = secAtJ I.G j ω := by
      rw [ev_glob_mix hgE, ev_atlE (hlab := D.hlab) hgE]; exact hev
    have e2 : planeX (atlB D Wf GD Pc hlq Bq hp1) (trL (I := I) (alC (D := D) v)) =
        dtS D Wf Pc hlq Bq j ω := (planeX_atlB (GsB_of_GsE hgE) hgs.2.1).trans hpl
    show AngAt I.G (planeX (atlB D Wf GD Pc hlq Bq hp1) (trL (I := I) (alC (D := D) v)))
      ((atlB D Wf GD Pc hlq Bq hp1).plaqueEv (trL (I := I) (alC (D := D) v),
        toS D GD Pc hlq Bq hLq v x)) j c₀
    rw [e1, e2]; exact H.ang
  · rintro _ ⟨t, rfl⟩
    show QpM _ _ *ᵥ t ∈ _
    rw [QpM, ← mulVec_mulVec]
    exact hLG.qK _
  · rw [hpl, hQ']; exact H.split
  · rw [hal]; exact alSr_ne_zero hG hp
  · rw [hal]; exact H.al1
  · rw [hal, hev, hback]; exact H.alb

end Src

section Top

/-- **the compact set and the averaged loss of the patches** (field `hCc`; tex 2926–2933,
2954–2955), from the compact set of regular points of `Sat13Rel.exists_regCpt` -/
theorem cover_of_regCpt {ν : Measure (unitAreaLocus A)} {S : Set (Measure (unitAreaLocus A))}
    {ε : ℝ≥0∞} {C : Set (unitAreaLocus A)} (h : Sat13Rel.RegCpt I.G ν lab S ε C) :
    IsCompact (I.G.sec '' C) ∧ I.G.sec '' C ⊆ interior (fdom I.G) ∧
      ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
        stageMeas ν lab S {ω | SL2.aSL (-(j : ℝ)) • ω ∉ C} ≤ N * ε := by
  obtain ⟨U, hU, hc, hCU⟩ := h.reg
  refine ⟨h.cpt.image_of_continuousOn (hc.mono hCU), ?_, h.loss⟩
  rintro _ ⟨x, hx, rfl⟩
  exact mem_interior_iff_mem_nhds.2 (Sat9Sec.fdom_mem_nhds hU hc (hCU hx).1 (hCU hx).2)

end Top

end Sat16Com
end RationalBilliards
