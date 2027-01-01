/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.TerminalEndsNearPositive
import RationalBilliards.Sec08_Matching.LimitOfTwoCentres

/-!
# The limiting position of a pair, positive stages

Paper, tex 3382–3438.

* `flatRep_pair`: the terminal representative of `F_Y/G_Y` read at the visit `j` pairs with a vector
  `u` at the earlier point as `T u` pairs with `f_Y`, up to the length of `w_Y`;
* `scalar_eq`: the scalar coordinate `γ₁ ξ₂` of (8.scales) is `e^j Ω(T H x, f_Y) / Ω(e, f_Y)`;
* `cz_Z0`: the frame at the normalized centre;
* `exists_pos_close`: codes and coordinates of the two marked terminal ends of a pair at a late
  visit are within `e` of the limiting position (tex 3404–3438), off terminal sets of mass at most
  `ε`, uniformly for terminal lifts in a compact set of centres with continuous codes and frames.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat17Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 Sat10Len Sat13Disc Sat10Rel Sat14Com Sat15Com Sat10Geom Sat13Rel
open Thm18.Cover Thm18.Cover.FlatBundle Thm18.GeomCoords Thm18.CanonStage Thm18.CanonPlanes
open SheetInputs Sat16Disc Sat8Depth

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Rep

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2}

/-- the absolute part of the unit representative `f_Y` -/
lemma absP_fN (Y : unitAreaLocus A) (hW : eucl (I.wCan FI (Fl r (Nat.le_of_succ_le hr1))
      (Fl (r + 1) hr1) (τB FI Y)) ≠ 0) :
    I.G.ρabs (dkB FI (I.G.sec Y))⁻¹ *ᵥ (I.G.bframe (secB FI (τB FI Y)) *ᵥ
      I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI Y)) =
    eucl (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI Y)) •
      I.G.V.absP (fN I FI Fl hr1 Y) := by
  set W := I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI Y) with hWd
  have h1 : I.G.V.absP (fN I FI Fl hr1 Y) = I.G.bframe (I.G.sec Y) *ᵥ wN I FI Fl hr1 Y := by
    rw [fN, frS_append, VModel.absP_vec]
  have h2 : wN I FI Fl hr1 Y = (eucl W)⁻¹ • ((orthB FI Y).transpose *ᵥ W) := rfl
  have h3 : I.G.bframe (secB FI (τB FI Y)) *ᵥ W =
      I.G.ρabs (dkB FI (I.G.sec Y)) *ᵥ
        (I.G.bframe (I.G.sec Y) *ᵥ ((orthB FI Y).transpose *ᵥ W)) := by
    have h4 := bframe_mul_orthB FI Y
    have h5 : W = orthB FI Y *ᵥ ((orthB FI Y).transpose *ᵥ W) := by
      rw [mulVec_mulVec, orthB_mul_transpose, one_mulVec]
    conv_lhs => rw [h5]
    rw [mulVec_mulVec, h4, ← mulVec_mulVec]
  rw [h1, h2, mulVec_smul, smul_smul, mul_inv_cancel₀ hW, one_smul, h3, mulVec_mulVec,
    ← I.G.ρabs_mul, inv_mul_cancel, I.G.ρabs_one, one_mulVec]

/-- the deck matrix of `a_{-j}` at the terminal point is the inverse of the matrix of the visit -/
lemma deckElt_eq_trMat {G : Cover (g := g) (κ := κ) μ} {p : G.Mt} (hp : G.pr p ∈ G.good)
    (hs : G.sec (G.pr p) = p) (j : ℕ) {Y : unitAreaLocus A} (hY : Y = SL2.aSL (j : ℝ) • G.pr p) :
    (G.deckElt (SL2.aSL (-(j : ℝ))) Y)⁻¹ = Sat13Rel.trMat G j p := by
  have hYg : Y ∈ G.good := by rw [hY]; exact (G.smul_mem_good_iff _ _).2 hp
  have hYb : SL2.aSL (-(j : ℝ)) • Y = G.pr p := by
    rw [hY, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
  have h1 := G.deckElt_spec (SL2.aSL (-(j : ℝ))) hYg
  rw [hYb, hs] at h1
  symm
  show Sat10Rel.mk G (SL2.aSL (j : ℝ) • p) = _
  refine mk_unique' ?_
  rw [G.pr_smul, ← hY, inv_smul_eq_iff, G.deck_comm, h1, smul_smul, SL2.aSL_mul, add_neg_cancel,
    SL2.aSL_zero, one_smul]

/-- **the representative read at the visit `j`** (tex 3383–3387): `u ∙ J v_j = ‖w_Y‖ Ω(T u, f_Y)`,
`v_j` the representative of `F_Y/G_Y` in the flat coordinates at the visit, `T` the transport -/
theorem flatRep_pair {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good) (hs : I.G.sec (I.G.pr p) = p) (j : ℕ)
    {Y : unitAreaLocus A} (hY : Y = SL2.aSL (j : ℝ) • I.G.pr p)
    (hW : eucl (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI Y)) ≠ 0)
    (u : Fin I.G.V.dV → ℝ) :
    I.G.V.absP u ⬝ᵥ (I.G.V.J *ᵥ
      flatRep I FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) j Y) =
    eucl (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI Y)) *
      I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ u) (fN I FI Fl hr1 Y) := by
  have h1 : I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ u) (fN I FI Fl hr1 Y) =
      I.G.V.Ωf u (I.G.ρ (Sat13Rel.trMat I.G j p) (fN I FI Fl hr1 Y)) := by
    rw [← I.G.ρ_symp (Sat13Rel.trMat I.G j p), rho_cancel]
  rw [h1, VModel.Ωf_apply, I.G.absP_ρ, flatRep, deckElt_eq_trMat hp hs j hY, absP_fN Y hW,
    mulVec_smul, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- the matrix of the visit `0` at a section point is the identity -/
lemma trMat_zero {G : Cover (g := g) (κ := κ) μ} {Y : unitAreaLocus A} (hY : Y ∈ G.good) :
    Sat13Rel.trMat G 0 (G.sec Y) = 1 := by
  show Sat10Rel.mk G (SL2.aSL ((0 : ℕ) : ℝ) • G.sec Y) = _
  refine mk_unique' ?_
  rw [Nat.cast_zero, SL2.aSL_zero, one_smul, one_smul, G.pr_sec _ hY.2]

/-- the same at the terminal point itself -/
theorem flatRep_pair0 {Y : unitAreaLocus A} (hY : Y ∈ I.G.good)
    (hW : eucl (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI Y)) ≠ 0)
    (u : Fin I.G.V.dV → ℝ) :
    I.G.V.absP u ⬝ᵥ (I.G.V.J *ᵥ
      flatRep I FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) 0 Y) =
    eucl (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI Y)) *
      I.G.V.Ωf u (fN I FI Fl hr1 Y) := by
  have hprY : I.G.pr (I.G.sec Y) = Y := I.G.pr_sec _ hY.2
  rw [flatRep_pair (p := I.G.sec Y) (by rw [hprY]; exact hY) (by rw [hprY]) 0
    (by rw [hprY, Nat.cast_zero, SL2.aSL_zero, one_smul]) hW, trMat_zero hY, inv_one, map_one]
  rfl

/-- **the scalar coordinate of the displacement** (tex 3382–3392, 3401–3403): the factor
`γ₁ = e^{j-m} (l ∙ v_j) / Ω(e, v_Y)` times `ξ₂ = e^m Ω(H x, q_j)`, `q_j = v_j / (l ∙ v_j)`, is
`e^j Ω(T H x, f_Y) / Ω(e, f_Y)`; the unit covector `l` and the integer `m` cancel -/
theorem scalar_eq {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good) (hs : I.G.sec (I.G.pr p) = p) (j : ℕ)
    {Y : unitAreaLocus A} (hY : Y = SL2.aSL (j : ℝ) • I.G.pr p)
    (hW : eucl (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI Y)) ≠ 0)
    {l : Fin I.G.V.N → ℝ}
    (hl : l ⬝ᵥ flatRep I FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) j Y ≠ 0) (mm : ℤ)
    (e u : Fin I.G.V.dV → ℝ) :
    Real.exp ((j : ℝ) - mm) *
        (l ⬝ᵥ flatRep I FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) j Y) /
        (I.G.V.absP e ⬝ᵥ (I.G.V.J *ᵥ
          flatRep I FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) 0 Y)) *
      (Real.exp mm * (I.G.V.absP u ⬝ᵥ (I.G.V.J *ᵥ
        qFlat I FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) j Y l))) =
    Real.exp j * I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ u) (fN I FI Fl hr1 Y) /
      I.G.V.Ωf e (fN I FI Fl hr1 Y) := by
  have hYg : Y ∈ I.G.good := by rw [hY]; exact (I.G.smul_mem_good_iff _ _).2 hp
  rw [qFlat, mulVec_smul, dotProduct_smul, smul_eq_mul, flatRep_pair hp hs j hY hW,
    flatRep_pair0 hYg hW]
  set c := eucl (I.wCan FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) (τB FI Y))
  set d := l ⬝ᵥ flatRep I FI (Fl r (Nat.le_of_succ_le hr1)) (Fl (r + 1) hr1) j Y
  set s := I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ u) (fN I FI Fl hr1 Y)
  set t := I.G.V.Ωf e (fN I FI Fl hr1 Y)
  have h1 : Real.exp ((j : ℝ) - mm) * Real.exp mm = Real.exp j := by
    rw [← Real.exp_add, sub_add_cancel]
  rw [← h1]
  by_cases ht : t = 0
  · rw [ht]; simp
  · field_simp

end Rep

section Frame

variable {I : StratumInputs 𝔐 μ} {dw dq : ℕ} {D : I.CoordData dw dq}

/-- **the frame at the normalized centre** (tex 2674–2683): only the length of the column `y`
changes -/
lemma cz_Z0 {q : I.G.Mt} (hA : D.A (Z0 I q) = D.A q) (he : D.e (Z0 I q) = D.e q) (t : ℝ)
    (z : Fin dq → ℝ) (u : Fin (dw + 1) → ℝ) :
    ∃ u', D.Z q *ᵥ cz t z u = D.Z (Z0 I q) *ᵥ cz t z u' := by
  refine ⟨Fin.cons (Real.exp (nrm I q) * u 0) fun k => u k.succ, ?_⟩
  have h1 : Real.exp (nrm I q) * Real.exp (-nrm I q) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Z_cz, Z_cz, he, Mw_mulVec, Mw_mulVec, hA, dev_Z0, Fin.cons_zero, smul_smul]
  congr 2
  · rw [mul_right_comm, h1, one_mul]

end Frame

section Main

/-- **codes and coordinates of the pairs at late visits, positive stages** (tex 3404–3438).

Order of the constants: compact sets `K` (marked earlier points), `L` (marked terminal points), the
bound `C_q` of `‖q_j‖`, `κ₂`, the widths `c₁, c₂`, the loss `ε`; then the exceptional terminal
points `Bad j`; then a compact set `T` of centres on which the codes, the coordinates and the frame
of
`W⁺` are continuous (the sets of the inner regularity, tex 3359–3364), and `e > 0`; then the first
visit.

For a pair as in `exists_near_pos` whose terminal lifts `q₁ = sec Y`, `q₂` lie in `T`, have one
label and are joined by the lifted segment (`Sat17Com.LiftAll`), the codes agree up to `e` and the
coordinates of `q₂` centred at `q₁` are within `e` of
`(-log κ, e^j Ω(T H x, f_Y) / Ω(e, f_Y), z(e^j Δ x))` -/
theorem exists_pos_close [𝔐.CoverFacts] (hg : 2 ≤ g)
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
    (hr1 : r + 1 ≤ I.G.V.N - 2) {K L : Set I.G.Mt} (hK : IsCompact K) (hL : IsCompact L)
    {Cq : ℝ} (hCq : 0 ≤ Cq) {κ₂ : ℝ} (hκ₂ : 0 ≤ κ₂)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (I7 : Sec7Inputs I.G) (GD : GeomData I) {s : ℕ}
    (Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) (s + ℓ) (I.G.V.r - s))
    (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (hZ0 : ∀ η q, (Pc.D η).A (Z0 I q) = (Pc.D η).A q ∧ (Pc.D η).e (Z0 I q) = (Pc.D η).e q)
    (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) :
    ∃ (jB : ℕ) (Bad : ℕ → Set (unitAreaLocus A)),
      (∀ j, jB ≤ j → ν (Bad j) ≤ ε) ∧
      ∀ T : Set I.G.Mt, IsCompact T →
      (∀ q ∈ T, NFrame (Pc.D (lab (I.G.pr q))) q ∧
        Pf (Z0 I q) = (Pc.D (lab (I.G.pr q))).Mm (Z0 I q) ∧
          IsProbabilityMeasure (lab (I.G.pr q))) →
      ContinuousOn (cenCode I GD Pf lab) T →
      ContinuousOn (fun q => (coordsN (Pc.D (lab (I.G.pr q))) q).1) T →
      ContinuousOn (frZ Pc lab) T → ∀ e : ℝ, 0 < e → ∃ j₁ : ℕ,
      ∀ {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {q : ℕ} (P : PlaqueAtlas I.G Wf q)
        (a a' : ℕ × P.𝒜) (x : Fin q → ℝ) (j : ℕ) (Y : unitAreaLocus A),
        j₁ ≤ j → P.cmp a.2 ∈ I.G.completeC → P.cmp a'.2 ∈ I.G.completeC →
        ‖labRow I.G P a' - (I.G.dev (P.plaqueEv (a.2, x))).2‖ ≤ 1 →
        (∀ w, I.G.V.Ωf w (I.G.dev (P.plaqueEv (a.2, x))).2 = 0 → ‖w‖ ≤ 1 →
          |I.G.V.Ωf ((I.G.dev (P.plaqueEv (a.2, x))).1 + w) (labRow I.G P a') - 1| ≤ 1 / 2) →
        IsUnit (annL I.G.V (labFrame I.G P a) (labFrame I.G P a')).det →
        (∀ c, (∀ z, I.G.V.absP (labFrame I.G P a *ᵥ z) = 0 → c ⬝ᵥ z = 0) →
          eucl (labFrame I.G P a *ᵥ c) ≤
            κ₂ * eucl (I.G.V.incl (I.G.V.absP (labFrame I.G P a *ᵥ c)))) →
        P.plaqueEv (a.2, x) ∈ K → I.G.pr (P.plaqueEv (a.2, x)) ∈ I.G.good →
        I.G.sec (I.G.pr (P.plaqueEv (a.2, x))) = P.plaqueEv (a.2, x) →
        Y = SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x)) → Y ∉ Bad j → I.G.sec Y ∈ L →
        I.qnPin FI Fl hr1 j Y ≤ Cq → I.relStab (lab Y) ≤ I.G.V.K →
        LinearMap.range (labFrame I.G P a).mulVecLin =
          Submodule.span ℝ {(I.G.dev (P.plaqueEv (a.2, x))).1} ⊔ (I.relStab (lab Y) ⊔
            LinearMap.range (I.relPl FI Fl ℓ (P.plaqueEv (a.2, x))).mulVecLin) →
        FrAt FI Fl (lab Y) s ℓ (Pc.D (lab Y)) (I.G.sec Y) →
        (∀ c, eucl (absProj I.G *ᵥ (gIncL I.G P a a' *ᵥ c)) ≤ c₁ * (Real.exp (-(j : ℝ)) *
          bT I FI Fl hr1 j Y) * eucl (labFrame I.G P a *ᵥ c)) →
        (∀ c, eucl ((1 - absProj I.G) *ᵥ (gIncL I.G P a a' *ᵥ c)) ≤
          c₂ * Real.exp (-(j : ℝ)) * eucl (labFrame I.G P a *ᵥ c)) →
        I.G.pr (P.plaqueEv (a'.2, PhiB P j a a' x)) ∈ I.G.good →
        Sat13Rel.trMat I.G j (P.plaqueEv (a'.2, PhiB P j a a' x)) =
          Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)) →
        ∀ q₂ : I.G.Mt,
          q₂ = I.G.sec (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a'.2, PhiB P j a a' x))) →
        I.G.sec Y ∈ T → q₂ ∈ T → lab (I.G.pr q₂) = lab Y → LiftSeg (I.G.sec Y) q₂ →
        0 < bT I FI Fl hr1 j Y ∧
        dist (cenCode I GD Pf lab (I.G.sec Y)) (cenCode I GD Pf lab q₂) +
          dist (relC (coordsN (Pc.D (lab (I.G.pr (I.G.sec Y)))) (I.G.sec Y)).1
            (coordsN (Pc.D (lab (I.G.pr q₂))) q₂).1)
          (-Real.log (I.G.V.Ωf (rowX P a.2 x) (labRow I.G P a')),
            Real.exp j * I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j
              (P.plaqueEv (a.2, x)))⁻¹ (HmB P a a' (rowX P a.2 x))) (fN I FI Fl hr1 Y) /
                I.G.V.Ωf ((Pc.D (lab Y)).e (I.G.sec Y)) (fN I FI Fl hr1 Y),
            zCo I.G.V (labFrame I.G P a) (Pc.D (lab Y)).ιQ
              (Real.exp j • DeB P a a' (rowX P a.2 x))) ≤ e := by
  obtain ⟨Cw, jB, Bad, hBad, H⟩ := exists_near_pos hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O
    hrow ν hU hsys hheight hgood hY hδ1 hRd hgap hFl hℓ hr hr1 hK hL hCq hκ₂ hc₁ hc₂ hε
  refine ⟨jB, Bad, hBad, fun T hT hN hc1 hc2 hc3 e he => ?_⟩
  obtain ⟨δ', hδ', hcl⟩ := exists_close (Pc := Pc) (lab := lab) I7 GD hT hN hc1 hc2 hc3 Cw he
  obtain ⟨j₁, hj₁⟩ := H δ' hδ'
  refine ⟨j₁, ?_⟩
  intro Wf q P a a' x j Y hj ha ha' hr1' hrs htr hlow hpK hpg hps hYd hYB hYL hq hSK hpl hFr h7
    h8 hp'g hT' q₂ hq₂ hT1 hT2 hlab hS
  obtain ⟨ω, w, u, g1, g2, g3, g4, g5, -, g6, g7⟩ := hj₁ P a a' x j Y (lab Y) (Pc.D (lab Y)) hj ha
    ha' hr1' hrs htr hlow hpK hpg hps hYd hYB hYL hq hSK hpl hFr h7 h8 hp'g hT'
  refine ⟨g6, ?_⟩
  rw [← hq₂] at g4 g5
  have hYg : Y ∈ I.G.good := by rw [hYd]; exact (I.G.smul_mem_good_iff _ _).2 hpg
  have hprY : I.G.pr (I.G.sec Y) = Y := I.G.pr_sec _ hYg.2
  obtain ⟨u', hu'⟩ := cz_Z0 (hZ0 (lab Y) (I.G.sec Y)).1 (hZ0 (lab Y) (I.G.sec Y)).2
    (Real.exp j * I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j
      (P.plaqueEv (a.2, x)))⁻¹ (HmB P a a' (rowX P a.2 x))) (fN I FI Fl hr1 Y) /
        I.G.V.Ωf ((Pc.D (lab Y)).e (I.G.sec Y)) (fN I FI Fl hr1 Y))
    (zCo I.G.V (labFrame I.G P a) (Pc.D (lab Y)).ιQ (Real.exp j • DeB P a a' (rowX P a.2 x))) u
  rw [hu'] at g7
  have h1 := abs_le.1 g1
  have h2 := hcl (I.G.sec Y) hT1 q₂ hT2 (by rw [hlab, hprY]) hS _ ω w _
    ⟨by linarith [h1.1], by linarith [h1.2]⟩ g2 g3 g4 g5 (by
      rw [frZ, hprY]; exact g7)
  exact h2

end Main

end Sat17Com
end RationalBilliards
