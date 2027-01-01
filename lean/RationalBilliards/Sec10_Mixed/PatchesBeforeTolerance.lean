/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PatchesOrderOfChoices

/-!
# The patches of a mixed stage are chosen before the widths and the tolerance

`exists_mixPatchA`: the construction of `exists_mixPatchO`, with the sets of cubes of the patches
named before the widths of the meshes, the side of the row bins and the retained sets: "The order is
to fix the compact bounds, take `u` large, and then make the comparison errors and `|α|` small"
(tex 4401–4403).

No `sorry`, no axiom of its own.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat17Mix

open StageChartsV2 LabelMeas MixedCase Dynamics Moduli StratumCharts StageCodingV3 StratumDisc
  StratumDisc2 Thm18 Thm18.StratumInputs PatchCharts Sat9Mix Sat10Mix Sat11Mix Sat14Mix Sat10Inc
  GeomAtlas GeomCoords CoordData GeomCharts Sat10Inc.EnlIn Sat15Com Sat15Mix StageIncV3
  DiscreteAssembly MixedAssembly Sat11Com Sat15Disc Sat10Len CaseQFree Sat12Rel
  StageTestsV4 Sat13Disc Sat14Disc Sat14Com Sat9Box ChartRestStage StageMixedV7 StratumSkel
  Sat16Com
open Thm18.Cover Thm18.Cover.FlatBundle
open StageGraphObjs (mixFt)

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {p : ℕ}
  {I : StratumInputs 𝔐 μ}

set_option maxHeartbeats 1000000 in
/-- **The patches of a mixed stage, the sets of cubes first** (constructed; tex 2943–2957,
3204–3260, 4247–4288): `exists_mixPatchO` (its text) with the finitely many sets `Ap` of labels of
the cubes of the patches named before the bound `c⋆` of the meshes, the side `ρb` of the row bins
and the retained sets -/
theorem exists_mixPatchA [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    {δ cy : {c : ℝ // 0 < c}} {Cy : ℝ≥0} (hY : YTail I ν δ cy Cy) (hδ1 : δ.1 ≤ 1)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {Kc : ℕ → Set (unitAreaLocus A)}
    {Γm Γp : ℕ → ℝ} (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl)
    {ℓ r : ℕ} (hℓ : 2 * (ℓ + 1) ≤ I.G.V.N - 2) (hr : r + (ℓ + 1) = I.G.V.N - 2)
    (hr1 : r + 1 ≤ I.G.V.N - 2)
    (I7 : Sec7Inputs I.G) (hι : SecIotaBdd I.G) (hιs : Sat11Mix.SecIso I.G)
    (hlb : SysLB 𝔐 μ) (hsh : ShearBound 𝔐 I.G)
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (GD : GeomData I) (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ) (hp : p = dw + 1)
    (hp1 : p + 1 ≤ I.G.V.dV - 1) {C₀ : Set I.G.Mt} (hC₀ : IsCompact C₀)
    (hC₀f : C₀ ⊆ interior (fdom I.G)) :
    ∃ (Lq : ℝ) (hLq : 0 < Lq), ∃ δ₀ > 0, ∀ δm > 0, δm ≤ δ₀ →
    ∀ {L : Set I.G.Mt}, IsCompact L → L ⊆ interior (fdom I.G) →
    ∀ {Cq c₀ Cα Cs : ℝ}, 0 ≤ Cq → 0 ≤ c₀ → 0 ≤ Cα → 0 ≤ Cs → ∀ {ε : ℝ≥0∞}, ε ≠ 0 →
    ∃ (Bad : ℕ → Set (unitAreaLocus A)) (j₁ : ℕ), (∀ j, j₁ ≤ j → ν (Bad j) ≤ ε) ∧
    ∃ (Kp : ℕ) (CT : ℝ≥0) (Ap : Fin Kp → Set (ELab I p)), ∃ cs > 0, ∀ {K : DiscreteConstants} (hd :
        K.d = I.G.V.dV) (UseFr : Prop)
        (ρb : ℝ) {cz ct : ℝ},
      0 < cz → 0 < ct → cz + ct ≤ cs →
    ∀ {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]
      {Gd : Set (unitAreaLocus A)} {top : Prop}
      (H : StageSrc D GD D.hlab Pc lq hlq Bq top ν S Gd),
    ∀ {Rs : ℕ → Set (unitAreaLocus A)}, (∀ j, MeasurableSet (Rs j)) → ∀ {j₀ : ℕ},
      (∀ j, j₀ ≤ j → ∀ ω ∈ Rs j, ω ∈ GdV D Gd → SL2.aSL (-(j : ℝ)) • ω ∈
          (RdE D GD D.hlab Pc hlq Bq hLq).hitS (RdE D GD D.hlab Pc hlq Bq hLq).full →
        SrcHit D Wf GD Pc hlq Bq hLq FI Fl hr1 ℓ univ L Cq c₀ Cα Cs δm Bad j ω) →
    ∀ {px₀ : (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ) → ℕ}, Measurable px₀ → ∀ {N₀ : ℕ},
      (∀ y, px₀ y < N₀) →
    ∀ {Cc : Set (unitAreaLocus A)}, I.G.sec '' Cc ⊆ C₀ → ∀ {εunc : ℝ≥0∞},
      (∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N,
        stageMeas ν lab S {ω | SL2.aSL (-(j : ℝ)) • ω ∉ Cc} ≤ N * εunc) →
    ∃ Q : MixPatchIn D Wf GD D.hlab Pc hlq Bq hd UseFr ρb cz ct ν S Gd Rs j₀,
      (∃ hK : Q.Kp = Kp, ∀ i, Q.Ap i = Ap (Fin.cast hK i)) ∧ Q.Lq = Lq ∧ Q.px₀ = px₀ ∧ Q.N₀ = N₀ ∧
          Q.Cc = Cc ∧ Q.εunc = εunc ∧
        PatchMade hp1 FI Fl hr1 ℓ Q ∧ Q.Kp = Kp ∧ Q.CT = CT ∧
        ∀ {hνM : ν (μ.support)ᶜ = 0}
          {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC} {Bst : ℝ}
          (Rc : ChartRestV2 (atl D Wf) (stageMeas ν lab S) (StageMixedV6.W0 A) Bst),
          LabelData ν lab → MeasurableSet S → ∀ (i : Fin Q.Kp) (N j : ℕ), j₀ ≤ j →
          ∀ᵐ x ∂(((stageMeas ν lab S).restrict (patchHs
            ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).ιp i)
            ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).Hcp i) j)) ⊗ₘ
            ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).κp i N j).comap
              ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).v i N j)
              ((Q.M (hνM := hνM) (hνC := hνC) H hp Rc).measurable_v
                (fun _ => measurable_const) i N j)), x.1 ∈ Rs j → x ∈ prSet Q i N j := by
  obtain ⟨Kb, hKb, hKbf, L₀, hL₀, hside⟩ := exists_side_cube_E I7 hι hC₀ hC₀f
    (enlMix D Pc.D (DmL Pc.D lq hlq Bq) (measurable_eMix GD D.hlab Pc (DmL Pc.D lq hlq Bq) hlq)
      one_pos)
  obtain ⟨ρs, hρs, δ₀, hδ₀, c₁, hc₁, C₂, hC₂, hpat⟩ :=
    exists_patch85_E I7 hι hιs D Wf GD Pc hlq Bq hp1 hL₀ (hKb.union hC₀)
  refine ⟨L₀, hL₀, δ₀, hδ₀, ?_⟩
  intro δm hδm hδle L hL hLf Cq c₀ Cα Cs hCq hc₀ hCα hCs ε hε
  obtain ⟨r₂, hr₂, θ₂, hθ₂, CT, hLem, hLft, -⟩ := Sat17Com.exists_lem85S hlb hsh (hKb.union hC₀) hL
      hLf isOpen_univ
    (subset_univ L) hρs hδm hc₁ hC₂.le
  obtain ⟨C₈, Cσ, j₁, Bad, hC₈, hCσ, hBad, r₁, hr₁, θ₁, hθ₁, hSu, hSU⟩ :=
    Sat17Com.exists_supplyNU hg hκ x₀ hμ
    herg hsupp hdich
    huniq hlen I FI O hrow ν hU hsys hheight hgood hY hδ1 hRd hgap hFl hℓ hr hr1
    (hKb.union hC₀) hL hCq hc₀ hε
  refine ⟨Bad, j₁, hBad, ?_⟩
  obtain ⟨r₃, hr₃, hpos⟩ := exists_pos_pair I.G (hKb.union hC₀)
  obtain ⟨Kp, B, hB, hBu, hPB⟩ := hpat δm hδle (min (min r₁ r₂) r₃) (lt_min (lt_min hr₁ hr₂) hr₃)
  have hrp1 : min (min r₁ r₂) r₃ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hrp2 : min (min r₁ r₂) r₃ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hKf : Kb ∪ C₀ ⊆ fdom I.G := union_subset (hKbf.trans interior_subset)
    (hC₀f.trans interior_subset)
  have hM := cMix_nonneg I.G.V hCs hC₈ hCα
  have hθ0 : 0 ≤ 1 + cRl I.G.V Cs := by have := cRl_nonneg I.G.V hCs; linarith
  have hdV0 : (0 : ℝ) ≤ I.G.V.dV := Nat.cast_nonneg _
  have hθm : 0 < min θ₁ θ₂ := lt_min hθ₁ hθ₂
  set a₁ := (1 + cRl I.G.V Cs) * I.G.V.dV with ha₁
  set a₂ := cMix I.G.V Cs C₈ Cα with ha₂
  have ha10 : 0 ≤ a₁ := mul_nonneg hθ0 hdV0
  have hs1 : 0 < 1 / (2 * (a₁ + 1)) := by positivity
  have hs2 : 0 < min θ₁ θ₂ / ((Cσ + 1) * (a₂ + 1)) := by positivity
  let R := RdE D GD D.hlab Pc hlq Bq hL₀
  let Ap : Fin Kp → Set (ELab I p) := fun i => B i ∩ cubK R Kb
  refine ⟨Kp, CT, Ap, min (1 / (2 * (a₁ + 1))) (min θ₁ θ₂ / ((Cσ + 1) * (a₂ + 1))), lt_min hs1 hs2,
      ?_⟩
  intro K hd UseFr ρb cz ct hcz hct hcs S _ Gd top H Rs hRs j₀ hsrc px₀ hpx₀ N₀ hN₀ Cc hCc εunc hun
  have hcc : 0 < cz + ct := add_pos hcz hct
  have k₀ : (1 + cRl I.G.V Cs) * (I.G.V.dV * (cz + ct)) ≤ 1 / 2 := by
    have h1 := hcs.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    calc _ = a₁ * (cz + ct) := by rw [ha₁]; ring
      _ ≤ 1 / 2 := by nlinarith
  have kk : (Cσ + 1) * (a₂ * (cz + ct)) ≤ min θ₁ θ₂ := by
    have h1 := hcs.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    refine le_trans ?_ h1
    have h2 : 0 ≤ (Cσ + 1) * (cz + ct) := by positivity
    nlinarith
  have ka : 0 ≤ a₂ * (cz + ct) := mul_nonneg hM hcc.le
  have k₂ : a₂ * (cz + ct) ≤ θ₂ := by
    refine le_trans ?_ (kk.trans (min_le_right _ _))
    nlinarith
  have k₁ : ∀ j : ℕ, j₀ ≤ j → Cσ * Real.exp (-(δ.1 * j)) * (a₂ * (cz + ct)) ≤ min θ₁ θ₂ := by
    intro j _
    have h1 : Real.exp (-(δ.1 * j)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ δ.1 * j := mul_nonneg δ.2.le (Nat.cast_nonneg j)
      linarith)
    calc _ ≤ Cσ * 1 * (a₂ * (cz + ct)) := by gcongr
      _ ≤ (Cσ + 1) * (a₂ * (cz + ct)) := by nlinarith
      _ ≤ _ := kk
  have hAp : ∀ i, MeasurableSet (Ap i) := fun i =>
    (hB i).inter (measurableSet_cubK R hKb.measurableSet)
  have hfull : ∀ i, Ap i ⊆ R.full := fun i v hv => hv.2.1
  have hmono : cubK R Kb ⊆ cubK R (Kb ∪ C₀) := fun v hv => ⟨hv.1, by
    have hsub : {z | z ∈ Ib (p + 1) ∧ R.ev (v, z) ∉ Kb ∪ C₀} ⊆
        {z | z ∈ Ib (p + 1) ∧ R.ev (v, z) ∉ Kb} := fun z hz => ⟨hz.1, fun h => hz.2 (Or.inl h)⟩
    exact measure_mono_null hsub hv.2⟩
  have hPB' : ∀ i, ∀ v ∈ Ap i ∩ GsE D Wf Pc hlq Bq, ∀ v' ∈ Ap i ∩ GsE D Wf Pc hlq Bq,
      PairBd (atlE D Wf GD Pc hlq Bq hp1 hL₀) (Kb ∪ C₀) ρs (min (min r₁ r₂) r₃) δm c₁ C₂
        (trL (I := I) v) (trL (I := I) v') := fun i v hv v' hv' => hPB i v ⟨⟨hv.1.1, hmono hv.1.2⟩,
            hv.2⟩ v'
      ⟨⟨hv'.1.1, hmono hv'.1.2⟩, hv'.2⟩
  have hHit : ∀ i j, j₀ ≤ j → ∀ v x, (((j, v), x) : (ℕ × ELab I p) × (Fin (p + 1) → ℝ)) ∈
        hitP (RdE D GD D.hlab Pc hlq Bq hL₀) ν (lab := lab) S
          (measurable_binE D Wf GD Pc hlq Bq hd UseFr ρb cz ct) Ap (GdV D Gd) i j →
      zrP (RdE D GD D.hlab Pc hlq Bq hL₀) j ((j, v), x) ∈ Rs j →
        MixHit D Wf GD Pc hlq Bq hp1 FI Fl hr1 ℓ (Kb ∪ C₀) L Cq c₀ Cα Cs Bad hL₀ j v x ∧
        ∀ k, δm ≤ x k ∧ x k ≤ 1 - δm := fun i j hj v x hy hR => by
    have hy1 := hitP_sub _ ν S _ Ap _ i j hy
    have h1 := (read_outP (hfull i) hy1).2
    have hG := hy1.2.2.1
    have hvA : v ∈ Ap i := hy1.1
    have hgE : v ∈ GsE D Wf Pc hlq Bq := by
      have h5 := (gsL_src (D := D) (Wf := Wf) (GD := GD) (hlab := D.hlab) (hLq := hL₀) (K :=
        Sat13Rel.K85 I.G) (hd := rfl) (H.hGd2 _ hG.1 j) hp).1
      rw [h1] at h5
      exact h5
    have hx01 : x ∈ Icc (0 : Fin (p + 1) → ℝ) 1 := by
      have h5 := R.hIb (secAtJ I.G j (zrP R j ((j, v), x))) (H.hGd2 _ hG.1 j).1.2
      rw [h1] at h5
      exact ⟨fun k => (h5 k (mem_univ k)).1, fun k => (h5 k (mem_univ k)).2.le⟩
    -- the source is a point of the closed cube, which lies in the compact set of the patches
    have hmem : secAtJ I.G j (zrP R j ((j, v), x)) ∈ Kb ∪ C₀ := by
      have h5 := (hPB' i v ⟨hvA, hgE⟩ v ⟨hvA, hgE⟩).mem x hx01
      rw [ev_atlE (hlab := D.hlab) hgE] at h5
      have h6 := R.ev_r (secAtJ I.G j (zrP R j ((j, v), x))) (H.hGd2 _ hG.1 j).1.2
      rw [h1] at h6
      rw [← h6]; exact h5
    have hhit : SL2.aSL (-(j : ℝ)) • zrP R j ((j, v), x) ∈ R.hitS R.full := by
      refine ⟨(I.G.smul_mem_support_iff _ _).2 (H.hGd2 _ hG.1 j).1.1, (H.hGd2 _ hG.1 j).1.2, ?_⟩
      show (R.r (secAtJ I.G j (zrP R j ((j, v), x)))).1 ∈ _
      rw [h1]; exact hfull i hvA
    have h2 := hsrc j hj _ hR hG hhit
    have h3 := mixHit_of_src (hp1 := hp1) (hCK := subset_rfl) hp (H.hGd2 _ hG.1 j)
      ({ h2 with mem := hmem } : SrcHit D Wf GD Pc hlq Bq hL₀ FI Fl hr1 ℓ (Kb ∪ C₀) L Cq c₀ Cα Cs δm
        Bad j _)
    have h4 := h2.marg
    rw [h1] at h3 h4
    exact ⟨h3, h4⟩
  refine ⟨{
    Lq := L₀
    hLq := hL₀
    Kp := Kp
    Ap := Ap
    hAp := hAp
    hfull := hfull
    px₀ := px₀
    hpx₀ := hpx₀
    N₀ := N₀
    hN₀ := hN₀
    Φg := fun _ _ j => PhiM D Wf GD Pc hlq Bq hp1 hL₀ j
    hΦg := fun _ _ j => measurable_PhiM D Wf GD Pc hlq Bq hp1 hL₀ j
    CT := CT
    hexp := fun i _ j hj m => hexp_mix hcz hct H hp hAp hfull hRs hC₈ hCσ hCα hCs hSu hLem
      hrp2 hrp1 hPB' hHit k₀ k₂ k₁ i j hj m
    Cc := Cc
    hcov := fun x hx hq => by
      have h1 := hside L₀ hL₀ le_rfl (I.G.sec x) (hCc (mem_image_of_mem _ hx)) hq
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hBu ▸ mem_univ ((R.r (I.G.sec x)).1) :
        (R.r (I.G.sec x)).1 ∈ ⋃ i, B i)
      exact mem_iUnion.2 ⟨i, hi, h1⟩
    εunc := εunc
    hCc := hun }, ⟨rfl, fun _ => rfl⟩, rfl, rfl, rfl, rfl, rfl, ⟨fun _ _ _ => rfl, Kb ∪ C₀, L, Cq,
        c₀, Cα, Cs, ρs, δm,
        c₁,
      C₂, C₈, Cσ, δ.1, r₁, θ₁, Bad, hKb.union hC₀, hKf, hL, hρs, hδm, hc₁, hC₈, hCσ, hCα, hCs, δ.2,
      hSu, fun i v hv v' hv' => pairBd_mono hrp1 (hPB' i v hv v' hv'), hHit, k₀, fun j hj =>
        (k₁ j hj).trans (min_le_left _ _)⟩, rfl, rfl, fun Rc hLD hSm i N j hj => ?_⟩
  have hf := fun i => flat_outP (RdE D GD D.hlab Pc hlq Bq hL₀) ν S hLD hSm (hAp i) (hfull i)
    (by
      filter_upwards [H.hEF L₀ hL₀] with ζ h hζ j
      exact (h hζ j).rectS I7) (H.ae_GdV hSm) j
  refine ae_pairs _ H Rc hp hRs i N j (measurableSet_prSet _ i N j) ?_ (hf i)
  filter_upwards [prLab_mix hcz hct H hp hAp hfull hRs hC₈ hCσ hCα hCs hSu hSU hLem hLft hrp2 hrp1
      hKf
    (fun q hq y' hy => hpos q hq y' (hy.trans_le (min_le_right _ _))) hPB' hHit k₀ k₂ k₁ i j hj 0
      (ae_sat _ (hAp i) (measurableSet_GdV D D.hlab H.hGdm) (hf i))] with q h
  filter_upwards [h] with x h hx hR
  exact h hx _ rfl hR _ rfl _ rfl

end Sat17Mix
end RationalBilliards
