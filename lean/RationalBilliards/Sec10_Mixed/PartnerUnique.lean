/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.AbsoluteComplement

/-!
# The solution of the partner equation of the mixed case is unique

"This is a fixed linear equation before the radial division" (tex 4247–4256): `1 - T⁻¹ P_Y T h₀` is
invertible, so the first row of the partner is the vector of the unique solution (`CorrSol`,
`exists_supplyNU`, tex 4192–4256).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat17Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 Sat10Len Sat13Disc Sat10Rel Sat14Com Sat15Com Sat15Disc
open RelPrefix58 StageIncV3 Sat16Com
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **the operator `T⁻¹ P_Y T h₀`** (D; tex 4247-4252) at the point `x` of the plaque of `a` -/
noncomputable def KmH {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p) (j : ℕ)
    (h : Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ) (a : ℕ × P.𝒜) (x : Fin p → ℝ) :
    Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ :=
  flatHom G (gB G j (P.plaqueEv (a.2, x))) *
    (PYB G.V (flatHom G (gB G j (P.plaqueEv (a.2, x)))⁻¹) (labFrame G P a) (labRow G P a) *
      (flatHom G (gB G j (P.plaqueEv (a.2, x)))⁻¹ * h))

/-- **the vector `x + v₀`** (D; tex 4247-4252) -/
noncomputable def vXH {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p) (j : ℕ)
    (h : Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ) (a : ℕ × P.𝒜) (x : Fin p → ℝ) : Fin G.V.dV → ℝ :=
  (1 - KmH P j h a x)⁻¹ *ᵥ rowX P a.2 x

/-- **the partner is the normalized unique solution** (C; tex 4247-4256) -/
structure CorrSol {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p) (j : ℕ)
    (h : Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ) (a a' : ℕ × P.𝒜) (x : Fin p → ℝ) : Prop where
  unit : (1 - KmH P j h a x).det ≠ 0
  row : rowX P a'.2 (PhiH P j h a a' x) =
    (G.V.Ωf (vXH P j h a x) (labRow G P a'))⁻¹ • vXH P j h a x

set_option maxHeartbeats 800000 in
/-- the corrected partner, with `CorrSol` at every source (tex 3126-3141, 4247-4258) -/
theorem exists_partner_HU (G : Cover (g := g) (κ := κ) μ) {K : Set G.Mt} (hK : IsCompact K) :
    ∃ r₀ > 0, ∃ θ > 0, ∀ {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
      (P : PlaqueAtlas G Wf p) (a a' : ℕ × P.𝒜), P.cmp a.2 ∈ G.completeC →
      P.cmp a'.2 ∈ G.completeC → ‖labRow G P a' - labRow G P a‖ ≤ r₀ →
      ∀ (N Q : Submodule ℝ (Fin G.V.dV → ℝ)) (hM : Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ), Q ≤ N →
      Q ≤ relQ G.V (labFrame G P a) → GraphOp P a.2 a'.2 N hM.mulVecLin →
      ∀ (j : ℕ) (Dom : Set (Fin p → ℝ)) (κ₀ σ : ℝ), 0 ≤ κ₀ → 0 ≤ σ → σ * κ₀ ≤ θ →
        (∀ x ∈ Dom, P.plaqueEv (a.2, x) ∈ K ∧ G.pr (P.plaqueEv (a.2, x)) ∈ G.good ∧
          G.sec (G.pr (P.plaqueEv (a.2, x))) = P.plaqueEv (a.2, x) ∧
          CorrBd P a.2 (Sat13Rel.trMat G j (P.plaqueEv (a.2, x))) j
            (PYB G.V (flatHom G (Sat13Rel.trMat G j (P.plaqueEv (a.2, x)))⁻¹) (labFrame G P a)
              (labRow G P a)).mulVecLin
            hM.mulVecLin κ₀ σ) →
        Partner P j a.2 a'.2 Dom (PhiH P j hM a a') κ₀ σ ∧ ∀ x ∈ Dom, CorrSol P j hM a a' x := by
  obtain ⟨B, hB, hΩ⟩ := exists_Ω_bound G.V
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn G.dev_cont.continuousOn
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  set M := max 1 M₀ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  refine ⟨1 / (4 * (B * M)), by positivity, 1 / 2, by norm_num, ?_⟩
  intro Wf p P a a' ha ha' hr N Q hM hQN hQ hh j Dom κ₀ σ hκ hσ hs1 hx
  suffices main : ∀ x ∈ Dom, (CorrOps P a.2 a'.2 N Q (Sat13Rel.trMat G j (P.plaqueEv (a.2, x)))
      (PYB G.V (flatHom G (Sat13Rel.trMat G j (P.plaqueEv (a.2, x)))⁻¹) (labFrame G P a)
        (labRow G P a)).mulVecLin hM.mulVecLin ∧
      CorrBd P a.2 (Sat13Rel.trMat G j (P.plaqueEv (a.2, x))) j
        (PYB G.V (flatHom G (Sat13Rel.trMat G j (P.plaqueEv (a.2, x)))⁻¹) (labFrame G P a)
          (labRow G P a)).mulVecLin hM.mulVecLin κ₀ σ ∧
      ∃ w, IsCorr (Sat13Rel.trMat G j (P.plaqueEv (a.2, x)))
        (PYB G.V (flatHom G (Sat13Rel.trMat G j (P.plaqueEv (a.2, x)))⁻¹) (labFrame G P a)
          (labRow G P a)).mulVecLin hM.mulVecLin (rowX P a.2 x) w ∧
        rowX P a'.2 (PhiH P j hM a a' x) = (G.V.Ωf (rowX P a.2 x + w)
          (G.dev (P.plaqueEv (a'.2, PhiH P j hM a a' x))).2)⁻¹ • (rowX P a.2 x + w)) ∧
      CorrSol P j hM a a' x from
    ⟨⟨N, Q, fun γ => (PYB G.V (flatHom G γ⁻¹) (labFrame G P a) (labRow G P a)).mulVecLin,
      hM.mulVecLin, fun x hxD => (main x hxD).1⟩, fun x hxD => (main x hxD).2⟩
  intro x hxD
  obtain ⟨hxK, hpg, hps, H2⟩ := hx x hxD
  have H1 := corrOps_H ha hQN hQ hh (Sat13Rel.trMat G j (P.plaqueEv (a.2, x)))
  obtain ⟨w, hw, hΦ⟩ := exists_partner ha ha' H1 H2 hσ hs1 x
  have HO := H1.toOp H2 ha x
  have hX : ‖rowX P a.2 x‖ ≤ M :=
    (norm_fst_le _).trans ((hM₀ _ hxK).trans (le_max_right 1 _))
  obtain ⟨c1, c2, -⟩ := corr_facts HO hσ hκ hs1 hX hw
  have hyr : labRow G P a = (G.dev (P.plaqueEv (a.2, x))).2 := snd_const ha 0 x
  obtain ⟨z, h3⟩ := hΦ (by
    set y' := (G.dev (P.plaqueEv (a'.2, 0))).2 with hy'
    have e1 : ‖y' - labRow G P a‖ ≤ 1 / (4 * (B * M)) := hr
    have e2 : G.V.Ωf (rowX P a.2 x) (labRow G P a) = 1 := by rw [hyr]; exact G.dev_area _
    have e3 : G.V.Ωf (rowX P a.2 x + w) y' = 1 + G.V.Ωf (rowX P a.2 x + w) (y' - labRow G P a) := by
      rw [map_sub, map_add, LinearMap.add_apply, LinearMap.add_apply, e2, hyr, c1]; ring
    have e4 : ‖rowX P a.2 x + w‖ ≤ 2 * M := by
      have := norm_add_le (rowX P a.2 x) w
      have : σ * κ₀ * (2 * M) ≤ 1 / 2 * (2 * M) := by gcongr
      linarith
    have e5 : |G.V.Ωf (rowX P a.2 x + w) (y' - labRow G P a)| ≤ B * (2 * M) * (1 / (4 * (B * M))) :=
      (hΩ _ _).trans (by
        have := norm_nonneg (y' - labRow G P a)
        gcongr)
    have e6 : B * (2 * M) * (1 / (4 * (B * M))) = 1 / 2 := by field_simp; norm_num
    rw [e6] at e5
    have e7 := (abs_le.1 e5).1
    rw [e3]
    linarith)
  suffices h : PhiH P j hM a a' x = z ∧ (1 - KmH P j hM a x).det ≠ 0 ∧
      vXH P j hM a x = rowX P a.2 x + w by
    obtain ⟨h1, h2, h2'⟩ := h
    have h9 : labRow G P a' = (G.dev (P.plaqueEv (a'.2, z))).2 := snd_const ha' 0 z
    refine ⟨⟨H1, H2, w, hw, by rw [h1]; exact h3⟩, h2, ?_⟩
    rw [h1, h2', h9]; exact h3
  -- the first solution
  set γ := Sat13Rel.trMat G j (P.plaqueEv (a.2, x)) with hγ
  set Km := flatHom G γ * (PYB G.V (flatHom G γ⁻¹) (labFrame G P a) (labRow G P a) *
    (flatHom G γ⁻¹ * hM)) with hKm
  have hKa : ∀ c, Km *ᵥ c = G.ρ γ ((PYB G.V (flatHom G γ⁻¹) (labFrame G P a)
      (labRow G P a)).mulVecLin (G.ρ γ⁻¹ (hM.mulVecLin c))) := fun c => by
    rw [hKm, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, flatHom_mulVec, flatHom_mulVec]; rfl
  have hu : IsUnit (1 - Km).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun c hc => ?_
    have h4 : c - Km *ᵥ c = 0 := by
      have : (1 - Km) *ᵥ c = 0 := hc
      rwa [sub_mulVec, one_mulVec] at this
    have h5 := HO.norm_le hσ c
    rw [← hKa, ← sub_eq_zero.1 h4] at h5
    have h6 : σ * κ₀ * ‖c‖ ≤ 1 / 2 * ‖c‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
    exact norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _))
  have hv : vH G.V (flatHom G γ⁻¹) (flatHom G γ) (labFrame G P a) hM (rowX P a.2 x)
      (labRow G P a) = rowX P a.2 x + w := by
    have h4 : (1 - Km) *ᵥ (rowX P a.2 x + w) = rowX P a.2 x := by
      have h5 : w = Km *ᵥ (rowX P a.2 x + w) := by rw [hKa]; exact hw
      rw [sub_mulVec, one_mulVec, ← h5, add_sub_cancel_right]
    show (1 - Km)⁻¹ *ᵥ _ = _
    conv_lhs => rw [← h4]
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, one_mulVec]
  have ht : IsUnit ((tailM G.V (labFrame G P a')).transpose * tailM G.V (labFrame G P a')).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun c hc => ?_
    have h4 : ((tailM G.V (labFrame G P a')).transpose * tailM G.V (labFrame G P a')) *ᵥ c = 0 := hc
    have h5 : c ⬝ᵥ ((tailM G.V (labFrame G P a')).transpose *ᵥ
        (tailM G.V (labFrame G P a') *ᵥ c)) = 0 := by rw [mulVec_mulVec, h4, dotProduct_zero]
    rw [dotProduct_mulVec, vecMul_transpose] at h5
    exact tail_inj ha' (dotProduct_self_eq_zero.1 h5)
  have h7 : (G.V.Ωf (rowX P a.2 x + w) (labRow G P a'))⁻¹ • (rowX P a.2 x + w) -
      (labFrame G P a').col 0 = tailM G.V (labFrame G P a') *ᵥ z := by
    have h8 := rowX_frame (P := P) (a := a') z ha'
    rw [h3, snd_const ha' z 0] at h8
    have h9 : labRow G P a' = (G.dev (P.plaqueEv (a'.2, 0))).2 := rfl
    rw [h9, h8, add_sub_cancel_left]
  refine ⟨?_, ?_, ?_⟩
  · rw [PhiH, gB_eq hpg hps, ← hγ, hv, cubeB, h7, mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ht, one_mulVec]
  · rw [KmH, gB_eq hpg hps, ← hγ]; exact hu.ne_zero
  · rw [vXH, KmH, gB_eq hpg hps, ← hγ]; exact hv

/-- `Sat16Com.SupplyN` with the conclusion `CorrSol` (tex 4247-4258) -/
def SupplyU (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
    (ℓ : ℕ) (K L : Set I.G.Mt) (Cq c₀ : ℝ) (Bad : ℕ → Set (unitAreaLocus A))
    (C₈ Cσ δ r₀ θ : ℝ) : Prop :=
  ∀ {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {q : ℕ} (P : PlaqueAtlas I.G Wf q)
    (a a' : ℕ × P.𝒜), P.cmp a.2 ∈ I.G.completeC → P.cmp a'.2 ∈ I.G.completeC →
    ‖labRow I.G P a' - labRow I.G P a‖ ≤ r₀ →
    ∀ (N Q : Submodule ℝ (Fin I.G.V.dV → ℝ)) (hM : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ),
    Q ≤ N → Q ≤ relQ I.G.V (labFrame I.G P a) → GraphOp P a.2 a'.2 N hM.mulVecLin →
    ∀ (j : ℕ) (Dom : Set (Fin q → ℝ)) (c₁ c₂ : ℝ), 0 ≤ c₁ → 0 ≤ c₂ →
    Cσ * Real.exp (-(δ * j)) * (C₈ * c₁ + c₂) ≤ θ →
    (∀ x ∈ Dom, P.plaqueEv (a.2, x) ∈ K ∧ I.G.pr (P.plaqueEv (a.2, x)) ∈ I.G.good ∧
      I.G.sec (I.G.pr (P.plaqueEv (a.2, x))) = P.plaqueEv (a.2, x) ∧
      SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x)) ∉ Bad j ∧
      I.G.sec (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x))) ∈ L ∧
      I.qnPin FI Fl hr1 j (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x))) ≤ Cq ∧
      (I.G.dev (P.plaqueEv (a.2, x))).2 ∈ planeX P a.2 ∧
      (∀ u, I.ptLift FI Fl ℓ (P.plaqueEv (a.2, x)) *ᵥ u ∈ planeX P a.2) ∧
      TermAng I.G P a x j c₀ ∧
      SizeH I FI Fl hr1 j (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x))) Q hM.mulVecLin c₁ c₂) →
    ∀ x ∈ Dom, CorrSol P j hM a a' x

set_option maxHeartbeats 800000 in
/-- **the partner equation of the mixed case has one solution** (tex 4192–4262), with no hypothesis
on the slope of `D̃`.  Order of the constants: `K, L` (earlier and terminal marked points), `C_q`
(the cutoff of `‖q_j‖`), `c₀` (the terminal angle), `ε`; then `C₈, C_σ, j₀, Bad, r₀, θ` -/
theorem exists_supplyNU [𝔐.CoverFacts] (hg : 2 ≤ g)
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
    {K L : Set I.G.Mt} (hK : IsCompact K) (hL : IsCompact L)
    {Cq : ℝ} (hCq : 0 ≤ Cq) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (C₈ Cσ : ℝ) (j₀ : ℕ) (Bad : ℕ → Set (unitAreaLocus A)), 0 ≤ C₈ ∧ 0 ≤ Cσ ∧
      (∀ j, j₀ ≤ j → ν (Bad j) ≤ ε) ∧ ∃ r₀ > 0, ∃ θ > 0,
      SupplyN I FI Fl hr1 ℓ K L Cq c₀ Bad C₈ Cσ δ.1 r₀ θ ∧
      SupplyU I FI Fl hr1 ℓ K L Cq c₀ Bad C₈ Cσ δ.1 r₀ θ := by
  obtain ⟨CP, hCP, hPY⟩ := exists_PYB_le I.G hL hc₀
  obtain ⟨C₈, Cσ, j₀, B₁, hC₈, hCσ, hB₁, hbd⟩ := exists_corrBd_pos hg hκ x₀ hμ herg hsupp hdich
    huniq hlen I FI O hrow ν hU hsys hheight hgood hY hδ1 hRd hgap hFl hℓ hr hr1 hK hL hCP hCq hε
  obtain ⟨r₀, hr₀, θ, hθ, hmap⟩ := exists_partner_HU I.G hK
  refine ⟨C₈, Cσ, j₀, B₁, hC₈, hCσ, hB₁, r₀, hr₀, θ, hθ, ?_, ?_⟩
  · intro Wf q P a a' ha ha' hrow' N Q hM hQN hQ hh j Dom c₁ c₂ hc₁ hc₂ hsm hx
    refine (hmap P a a' ha ha' hrow' N Q hM hQN hQ hh j Dom _ _ (by positivity) (by positivity)
      hsm fun x hxD => ?_).1
    obtain ⟨hpK, hpg, hps, hYB, hYL, hq, hy, hE, hang, hsz⟩ := hx x hxD
    exact ⟨hpK, hpg, hps, hbd P a.2 a'.2 x j _ ha hYB hpK hpg hps rfl hYL hq hy hE _ _ _ _
      (corrOps_H ha hQN hQ hh _) (hQ.trans (relQ_le_K _)) (hPY P a x j ha hpg hYL hang) _ _ hsz⟩
  · intro Wf q P a a' ha ha' hrow' N Q hM hQN hQ hh j Dom c₁ c₂ hc₁ hc₂ hsm hx
    refine (hmap P a a' ha ha' hrow' N Q hM hQN hQ hh j Dom _ _ (by positivity) (by positivity)
      hsm fun x hxD => ?_).2
    obtain ⟨hpK, hpg, hps, hYB, hYL, hq, hy, hE, hang, hsz⟩ := hx x hxD
    exact ⟨hpK, hpg, hps, hbd P a.2 a'.2 x j _ ha hYB hpK hpg hps rfl hYL hq hy hE _ _ _ _
      (corrOps_H ha hQN hQ hh _) (hQ.trans (relQ_le_K _)) (hPY P a x j ha hpg hYL hang) _ _ hsz⟩

end Sat17Com
end RationalBilliards
