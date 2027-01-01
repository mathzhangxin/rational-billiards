/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.TransportRuleDeck
import RationalBilliards.Sec07_Leaves.MixedLineFrames
import RationalBilliards.Sec07_Leaves.TransportRule
import RationalBilliards.Sec08_Matching.LimitGeometry

/-!
# The scales of the terminal rays: the law of the rays at the marked lifts

Paper, tex 2543–2558 (Lemma 7.9), 3366–3396.

* `DeckAt`: what the transport of the enlarged centred ray by the deck group uses at one centre;
* `deck_ray`: `Θ(δ q) = 𝒟_a Θ(q)`, `a` the factor of the scalar direction (Lemma 7.9 at time `0`);
* `coset_ray`: centres of one `W`-coset with one label have the same ray ("Centered time is
  unchanged and free volume contributes just a constant", tex 3393).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat17Disc

open Dynamics Moduli Thm18 Thm18.StratumInputs Meas77 StageForecastV3 StageChartsV2 WitnessLimits
open Thm18.GeomCoords Thm18.Stage717 Thm18.MixedLine SheetInputs Sat10Geom Sat8Limit

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
  {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞}
  {lc : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt}

/-- **what the transport by the deck group uses at the centre `q`** (tex 2543–2558, 2675–2678,
2703–2705): all its translates are genuine centres, the leaves are transported, and the frames of
`W`, `e`, `Q` are compatible.  It holds at every lift of almost every point (`ae_deckAt`) -/
structure DeckAt (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (Dl : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (lc : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt)
    (q : I.G.Mt) : Prop where
  ok : ∀ δ : I.G.Γ, CenterOK Pf Dl lab φ lc (δ • q)
  leaf : ∀ δ : I.G.Γ, ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧ lc (lab (I.G.pr q)) (qcP Pf (δ • q)) =
    r • (lc (lab (I.G.pr q)) (qcP Pf q)).map fun x => δ • x
  hQK : ∀ v, (Dl (lab (I.G.pr q))).ιQ *ᵥ v ∈ I.G.V.K
  hW : ∀ δ : I.G.Γ, ∀ u, ∃ u', I.G.ρ δ (Mw (Dl (lab (I.G.pr q))) (Z0 I q) *ᵥ u) =
    Mw (Dl (lab (I.G.pr q))) (Z0 I (δ • q)) *ᵥ u'
  he : ∀ δ : I.G.Γ, ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
    I.G.ρ δ ((Dl (lab (I.G.pr q))).e (Z0 I q)) =
      a • (Dl (lab (I.G.pr q))).e (Z0 I (δ • q)) + Mw (Dl (lab (I.G.pr q))) (Z0 I (δ • q)) *ᵥ ue

/-- the enlarged centred measure at `q` -/
noncomputable abbrev Th (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (Dl : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (lc : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Measure I.G.Mt)
    (q : I.G.Mt) : Measure (ℝ × ℝ × (Fin dq → ℝ)) :=
  theta77 φ (PsiCL Dl lab q) (lc (lab (I.G.pr q)) (qcP Pf q))

set_option maxHeartbeats 1600000 in
/-- **Lemma 7.9 at time `0`** (tex 2543–2558): a deck element multiplies the scalar coordinate of
the enlarged centred ray by the factor `a` of the scalar direction and fixes `h` and `z` -/
theorem DeckAt.deck_ray (I7 : Sec7Inputs I.G) (hdeck : I.G.DeckPermutesComponents)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1) {q : I.G.Mt} (h : DeckAt Pf Dl lab φ lc q)
    (δ : I.G.Γ) : ∃ (a : ℝ) (ha : a ≠ 0) (ue : Fin (dw + 1) → ℝ),
      I.G.ρ δ ((Dl (lab (I.G.pr q))).e (Z0 I q)) =
        a • (Dl (lab (I.G.pr q))).e (Z0 I (δ • q)) +
          Mw (Dl (lab (I.G.pr q))) (Z0 I (δ • q)) *ᵥ ue ∧
      ray (Th Pf Dl lab φ lc (δ • q)) =
        (dG a ha : GPar (Fin dq → ℝ)) • ray (Th Pf Dl lab φ lc q) := by
  obtain ⟨a, ha, ue, he⟩ := h.he δ
  have o1 : CenterOK Pf Dl lab φ lc q := by simpa using h.ok 1
  have o2 := h.ok δ
  have hE1 := Sat14Com.emb_of_goodF I7 o1.frame
  have hE2 := Sat14Com.emb_of_goodF I7 o2.frame
  have hl : lab (I.G.pr (δ • q)) = lab (I.G.pr q) := by rw [I.G.pr_deck]
  set D := Dl (lab (I.G.pr q)) with hD
  have n1 : NFrame D q := o1.frame.1
  have n2 : NFrame D (δ • q) := by have := o2.frame.1; rwa [hl] at this
  refine ⟨a, ha, ue, he, ?_⟩
  obtain ⟨F0, hF0⟩ := exists_frameCompat_stage D δ h.hQK (h.hW δ) a ue he
  let F := F0.congrComp n1.comp_Zs.symm n2.comp_Zs.symm
  have hFa : F.a = a := by rw [← hF0]; rfl
  obtain ⟨r, hr0, hr, hlf⟩ := h.leaf δ
  obtain ⟨c₀, hc₀, h77⟩ := o1.f77
  have hdet : LinearMap.det F.N ≠ 0 :=
    F.det_N_ne_zero (Mw_injective D n1.full_Zs) (I.G.ρ δ).injective
  have key := MixedTransport.theta77_transport (φ := φ) hφ hφ1 (Ψe := PsiCL Dl lab q)
    (ΨY := PsiCL Dl lab (δ • q)) hE1 hE2 (g := fun x => δ • x) (I.G.deck_cont δ).measurable
    (L := dScale a 1) (continuous_dScale _ _).measurable
    (fun K hK => MixedTransport.isCompact_preimage_dScale ha one_ne_zero hK) (N := F.N)
    F.N.continuous_of_finiteDimensional.measurable (S := fun x => x.2.1 • F.ue)
    ((measurable_fst.comp measurable_snd).smul_const _)
    (k := ENNReal.ofReal |(LinearMap.det F.N)⁻¹|) ENNReal.ofReal_ne_top
    (Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet) (Th Pf Dl lab φ lc q) hc₀ hr h77 hlf
    (fun x u => by
      have h1 := deck_PsiC2 hdeck n1 n2 F x u
      rw [hFa] at h1
      show PsiC (Dl (lab (I.G.pr (δ • q)))) (δ • q) _ = δ • PsiC D q (x, u)
      rw [hl]; exact h1)
  have hg : gAct (dG a ha : GPar (Fin dq → ℝ)).1 = dScale a 1 :=
    funext fun x => by rw [← GPar.smul_def, dG_smul]
  rw [smul_ray, hg]
  refine Quotient.sound ⟨r * ENNReal.ofReal |(LinearMap.det F.N)⁻¹|,
    mul_ne_zero hr0 (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero hdet))).ne',
    ENNReal.mul_ne_top hr ENNReal.ofReal_ne_top, ?_⟩
  rw [← key]
  simp only [Th, hl]

set_option maxHeartbeats 1600000 in
/-- **centres of one `W`-coset have one ray** (tex 3376–3393: "the marked component, `y`, the
containing enlarged coset and the old coset are fixed. So are the centered coordinates modulo free
volume") -/
theorem coset_ray (I7 : Sec7Inputs I.G)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1) {q₁ q₂ : I.G.Mt}
    (o1 : CenterOK Pf Dl lab φ lc q₁) (o2 : CenterOK Pf Dl lab φ lc q₂)
    (hl : lab (I.G.pr q₂) = lab (I.G.pr q₁)) (hc : I.G.comp q₂ = I.G.comp q₁)
    {u : Fin (dw + 1) → ℝ} (hd : (I.G.dev q₂).1 - (I.G.dev q₁).1 =
      Mw (Dl (lab (I.G.pr q₁))) (Z0 I q₁) *ᵥ u) :
    ray (Th Pf Dl lab φ lc q₂) = ray (Th Pf Dl lab φ lc q₁) := by
  set D := Dl (lab (I.G.pr q₁)) with hD
  have hE1 := Sat14Com.emb_of_goodF I7 o1.frame
  have hE2 := Sat14Com.emb_of_goodF I7 o2.frame
  have n1 : NFrame D q₁ := o1.frame.1
  have hy : (I.G.dev q₂).2 = (I.G.dev q₁).2 := I.G.comp_fiber _ _ hc
  have hn : nrm I q₂ = nrm I q₁ := by simp only [nrm, hy]
  have hcZ : I.G.comp (Z0 I q₂) = I.G.comp (Z0 I q₁) := by
    simp only [Z0, hn]; exact comp_smul_eq hc _
  have hx : (I.G.dev (Z0 I q₂)).1 = (I.G.dev (Z0 I q₁)).1 +
      D.Z (Z0 I q₁) *ᵥ cz 0 0 (Real.exp (nrm I q₁) • u) := by
    have h1 : (I.G.dev q₂).1 = (I.G.dev q₁).1 + Mw D (Z0 I q₁) *ᵥ u := by rw [← hd]; abel
    rw [dev_Z0, dev_Z0, Z_cz, hn, h1]
    simp [mulVec_smul, smul_add]
  have hf := n1.2.1
  have hco : cOf D q₂ = cOf D q₁ + cz 0 0 (Real.exp (nrm I q₁) • u) := by
    have hL : D.Lm (Z0 I q₂) = D.Lm (Z0 I q₁) := by
      simp only [StratumInputs.CoordData.Lm, D.Z_eq_of_comp hcZ]
    rw [cOf, hL, hx, mulVec_add, D.Lm_Z_mulVec hf]; rfl
  have hc1 : (coordsN D q₂).1 = (coordsN D q₁).1 := by
    simp only [coordsN, hco, hn]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp [cz]
    · funext k; simp [cz]
  have hqc : qcP Pf q₂ = qcP Pf q₁ := by
    refine Prod.ext hcZ ?_
    show Pf (Z0 I q₂) *ᵥ (I.G.dev (Z0 I q₂)).1 = Pf (Z0 I q₁) *ᵥ (I.G.dev (Z0 I q₁)).1
    rw [hPc _ _ hcZ, o1.frame.2, hx, mulVec_add]
    rw [D.Mm_Z_mulVec hf, add_zero]
  have hPs : PsiN D q₂ = PsiN D q₁ := SlicePL.PsiN_eq_of_qcP hPc o1.frame hqc
  obtain ⟨c₀, hc₀, h77⟩ := o1.f77
  have hexp := (Real.exp_pos (-(coordsN D q₁).1.1)).ne'
  have key := MixedTransport.theta77_transport (φ := φ) hφ hφ1 (Ψe := PsiCL Dl lab q₁)
    (ΨY := PsiCL Dl lab q₂) hE1 hE2 (lY := lc (lab (I.G.pr q₂)) (qcP Pf q₂)) (g := id)
    measurable_id (L := id) measurable_id
    (fun K hK => hK) (N := id) measurable_id
    (S := fun _ => (Real.exp (-(coordsN D q₁).1.1))⁻¹ • ((coordsN D q₁).2 - (coordsN D q₂).2))
    measurable_const (k := 1) ENNReal.one_ne_top (by rw [Measure.map_id, one_smul])
    (Th Pf Dl lab φ lc q₁) hc₀ (c₁ := 1) ENNReal.one_ne_top h77
    (by rw [Measure.map_id, one_smul, hl, hqc])
    (fun x v => by
      show PsiC (Dl (lab (I.G.pr q₂))) q₂ _ = PsiC D q₁ (x, v)
      rw [hl]
      simp only [PsiC, ← hD, hPs, hc1, id, smul_add, smul_smul, mul_inv_cancel₀ hexp, one_smul]
      congr 2
      abel)
  unfold Th
  rw [key, Measure.map_id, one_mul, one_smul]

end Sat17Disc
end RationalBilliards
