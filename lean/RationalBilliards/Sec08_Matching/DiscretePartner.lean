/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.PartnerBorelFunction

/-!
# The corrected partner of the discrete stages

The corrected partner exists, is a Borel function of the data and satisfies the correction equation
(8.7) with the bounds of Lemma 8.3: at a positive stage (`exists_partner_pos_B`) and at a stage
with `S = K` (`exists_partner_neg_B`, `Q = 0`), tex 3055–3150.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 Sat10Len Sat13Disc Sat10Rel Sat14Com
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

lemma hBm_apply {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    {p : ℕ} (P : PlaqueAtlas G Wf p) (a a' : ℕ × P.𝒜) (v : Fin G.V.dV → ℝ) :
    (hBm G.V (labFrame G P a) (labFrame G P a')).mulVecLin v =
      gIncL G P a a' *ᵥ coF (labFrame G P a) v := by
  rw [mulVecLin_apply, hBm, ← mulVec_mulVec, coFm_mulVec]; rfl

/-- if `K ⊂ D` then `Q = 0` -/
lemma relQ_eq_bot {V : VModel} {q : ℕ} {F : Matrix (Fin V.dV) (Fin q) ℝ}
    (h : V.K ≤ LinearMap.range F.mulVecLin) : relQ V F = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
  obtain ⟨c, rfl⟩ := h hw.1
  exact eq_zero_of_parts V hw.1 (dotProduct_self_eq_zero.1 (hw.2 c hw.1))

/-- if `K ⊂ D` then `Δ = 0` -/
lemma rel_inc_zero {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    {p : ℕ} (P : PlaqueAtlas G Wf p) {a a' : ℕ × P.𝒜}
    (htr : IsUnit (annL G.V (labFrame G P a) (labFrame G P a')).det)
    (h : G.V.K ≤ LinearMap.range (labFrame G P a).mulVecLin) (c : Fin (p + 1) → ℝ) :
    (1 - absProj G) *ᵥ (gIncL G P a a' *ᵥ c) = 0 := by
  have h9 : (1 - absProj G) *ᵥ (gIncL G P a a' *ᵥ c) ∈ relQ G.V (labFrame G P a) := by
    refine ⟨?_, fun c' hc' => ?_⟩
    · rw [sub_mulVec, one_mulVec, Sat13Disc.absProj_eq, map_sub, VModel.absP_incl, sub_self]
    · have e : relP G.V (G.V.incl (G.V.absP (gIncL G P a a' *ᵥ c))) = 0 := by
        show (G.V.adapt (G.V.adapt.symm (G.V.absP (gIncL G P a a' *ᵥ c), 0))).2 = 0
        rw [LinearEquiv.apply_symm_apply]
      rw [sub_mulVec, one_mulVec, Sat13Disc.absProj_eq, map_sub, e, sub_zero]
      exact (gIncN_mem G.V htr c).2 c' hc'
  rw [relQ_eq_bot h, Submodule.mem_bot] at h9
  exact h9

/-- the plane `ℝx + (ℝy + Ê_k)^⊥` contains `K` and the annihilator of `Ê_k` -/
lemma plane_neg {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {k : ℕ} (hk : k ≤ I.G.V.N - 2)
    {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good) {D : Submodule ℝ (Fin I.G.V.dV → ℝ)}
    (hD : D = Submodule.span ℝ {(I.G.dev p).1} ⊔
      I.omegaPerp (LinearMap.range (I.relPl FI Fl k p).mulVecLin)) :
    I.G.V.K ≤ D ∧ ∀ v, (∀ u, I.G.V.Ωf v (I.ptLift FI Fl k p *ᵥ u) = 0) → v ∈ D := by
  subst hD
  refine ⟨fun w hw => Submodule.mem_sup_right fun f _ => (I.G.V.mem_K_iff w).1 hw f, fun v hv => ?_⟩
  have e1 : v = I.G.V.Ωf v (I.G.dev p).2 • (I.G.dev p).1 +
      (v - I.G.V.Ωf v (I.G.dev p).2 • (I.G.dev p).1) := by abel
  rw [e1]
  refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) ?_
  rintro _ ⟨u, rfl⟩
  have hR := isUnit_onR (FI := FI) (Fl := Fl) hk (I.G.pr p)
  have e2 : ∀ w, I.ptLift FI Fl k p *ᵥ w =
      liftFr I FI Fl k p *ᵥ ((onR I FI Fl k (I.G.pr p))⁻¹ *ᵥ w) := fun w => by
    rw [liftFr, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR, Matrix.mul_one]
  have e3 : ∀ w, I.G.V.Ωf (I.G.dev p).1 (I.ptLift FI Fl k p *ᵥ w) = 0 := fun w => by
    rw [e2, liftFr_eq _ hp]; exact (frV_perp hp _).1
  have e4 : I.G.V.Ωf (I.G.dev p).1 (I.G.dev p).2 = 1 := I.G.dev_area p
  rw [mulVecLin_apply, StratumInputs.relPl, CD2.snocCol_mulVec, map_add, map_smul, map_sub,
    LinearMap.sub_apply, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, e3, e4, hv]
  simp

/-- **the partner at a positive discrete stage** (tex 3055–3150).

Order: `K, L, C_q, κ₂, ε`; then `C₈, C₉, C_σ, j₀, Bad, r₀, θ`; then the widths `c₁, c₂`. -/
theorem exists_partner_pos_B [𝔐.CoverFacts] (hg : 2 ≤ g)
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
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (C₈ C₉ Cσ : ℝ) (j₀ : ℕ) (Bad : ℕ → Set (unitAreaLocus A)), 0 ≤ C₈ ∧ 0 ≤ C₉ ∧ 0 ≤ Cσ ∧
      (∀ j, j₀ ≤ j → ν (Bad j) ≤ ε) ∧ ∃ r₀ > 0, ∃ θ > 0,
      ∀ {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {q : ℕ} (P : PlaqueAtlas I.G Wf q)
        (a a' : ℕ × P.𝒜), P.cmp a.2 ∈ I.G.completeC → P.cmp a'.2 ∈ I.G.completeC →
        ‖labRow I.G P a' - labRow I.G P a‖ ≤ r₀ →
        IsUnit (annL I.G.V (labFrame I.G P a) (labFrame I.G P a')).det →
        (∀ c, (∀ z, I.G.V.absP (labFrame I.G P a *ᵥ z) = 0 → c ⬝ᵥ z = 0) →
          eucl (labFrame I.G P a *ᵥ c) ≤
            κ₂ * eucl (I.G.V.incl (I.G.V.absP (labFrame I.G P a *ᵥ c)))) →
        ∀ (j : ℕ) (Dom : Set (Fin q → ℝ)) (c₁ c₂ : ℝ), 0 ≤ c₁ → 0 ≤ c₂ →
        Cσ * Real.exp (-(δ.1 * j)) * (C₈ * c₁ + C₉ * c₂) ≤ θ →
        (∀ x ∈ Dom, P.plaqueEv (a.2, x) ∈ K ∧ I.G.pr (P.plaqueEv (a.2, x)) ∈ I.G.good ∧
          I.G.sec (I.G.pr (P.plaqueEv (a.2, x))) = P.plaqueEv (a.2, x) ∧
          SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x)) ∉ Bad j ∧
          I.G.sec (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x))) ∈ L ∧
          I.qnPin FI Fl hr1 j (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x))) ≤ Cq ∧
          (∃ S, S ≤ I.G.V.K ∧ LinearMap.range (labFrame I.G P a).mulVecLin =
            Submodule.span ℝ {(I.G.dev (P.plaqueEv (a.2, x))).1} ⊔
              (S ⊔ LinearMap.range (I.relPl FI Fl ℓ (P.plaqueEv (a.2, x))).mulVecLin)) ∧
          (∀ c, eucl (absProj I.G *ᵥ (gIncL I.G P a a' *ᵥ c)) ≤ c₁ * (Real.exp (-(j : ℝ)) *
            bT I FI Fl hr1 j (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x)))) *
              eucl (labFrame I.G P a *ᵥ c)) ∧
          ∀ c, eucl ((1 - absProj I.G) *ᵥ (gIncL I.G P a a' *ᵥ c)) ≤
            c₂ * Real.exp (-(j : ℝ)) * eucl (labFrame I.G P a *ᵥ c)) →
        Partner P j a.2 a'.2 Dom (PhiB P j a a') (C₈ * c₁ + C₉ * c₂) (Cσ * Real.exp (-(δ.1 * j)))
            := by
  have hℓN : ℓ ≤ I.G.V.N - 2 := by omega
  have hℓn : ℓ ≤ (I.G.V.N - 2) / 2 := by omega
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨a₁, b₁, ha₁, hb₁, hF₁⟩ := exists_frBd I.G hL
  obtain ⟨B, Cs, hB, hCs0, hΩ, hCs⟩ := exists_splitBd I.G hL
  have LT := Sat8Rel.liftTail_stratum hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν hU hsys
    hheight hgood Fl hFl.2.1 ℓ hℓn
  obtain ⟨C, hC, hLB⟩ := Sat11Com.exists_liftBd I.G (I.canonFrames FI Fl ℓ) LT hε2
  have hRI := cRI_nonneg I.G.V; have hRP := cRP_nonneg I.G.V
  obtain ⟨CP, hCP, hPY⟩ := exists_PYB_le I.G hL
    (c₀ := cRI I.G.V * cRP I.G.V * (a₁ * ((1 + C) * (b₁⁻¹ * Cs)))) (by positivity)
  obtain ⟨C₈, Cσ, j₀, B₁, hC₈, hCσ, hB₁, hbd⟩ := exists_corrBd_pos hg hκ x₀ hμ herg hsupp hdich
    huniq hlen I FI O hrow ν hU hsys hheight hgood hY hδ1 hRd hgap hFl hℓ hr hr1 hK hL hCP hCq hε2
  obtain ⟨r₀, hr₀, θ, hθ, hmap⟩ := exists_partner_B I.G hK
  set N0 : Set (unitAreaLocus A) := {Y | ¬ ∀ j : ℕ, ∀ i ≤ (I.G.V.N - 2) / 2, ∀ p : I.G.Mt,
      I.G.sec (I.G.pr p) = p → Y = SL2.aSL (j : ℝ) • I.G.pr p →
        LinearMap.range (I.relPl FI Fl i p).mulVecLin =
          (LinearMap.range (I.relPl FI Fl i (I.G.sec Y)).mulVecLin).map
            (I.G.ρ (Sat13Rel.trMat I.G j p)).toLinearMap} with hN0
  have hN0m : ν N0 = 0 := ae_iff.1 (ae_relPl hRd hgap hFl hgood)
  have hπ := cPi_nonneg I.G.V hκ₂
  refine ⟨C₈ * cPi I.G.V κ₂, cPi I.G.V κ₂, Cσ, j₀, fun j => B₁ j ∪ ((fun x : unitAreaLocus A =>
    SL2.aSL (-((0 : ℕ) : ℝ)) • x) ⁻¹' (Sat11Com.LiftBd I.G (I.canonFrames FI Fl ℓ) C)ᶜ) ∪ N0,
    by positivity, hπ, hCσ, fun j hj => ?_, r₀, hr₀, θ, hθ, ?_⟩
  · refine (measure_union_le _ _).trans ?_
    rw [hN0m, add_zero]
    exact (measure_union_le _ _).trans ((add_le_add (hB₁ j hj) (hLB 0)).trans_eq
      (ENNReal.add_halves ε))
  · intro Wf q P a a' ha ha' hrow' htr hlow j Dom c₁ c₂ hc₁ hc₂ hsm hx
    obtain ⟨h, hh0, hh, hsz⟩ := graphOp_of_inc (FI := FI) (Fl := Fl) (hr1 := hr1) P ha ha' htr
      hκ₂ hlow
    obtain rfl : h = (hBm I.G.V (labFrame I.G P a) (labFrame I.G P a')).mulVecLin :=
      LinearMap.ext fun v => by rw [hh0, hBm_apply]
    have e : C₈ * cPi I.G.V κ₂ * c₁ + cPi I.G.V κ₂ * c₂ =
        C₈ * (cPi I.G.V κ₂ * c₁) + cPi I.G.V κ₂ * c₂ := by ring
    rw [e] at hsm ⊢
    refine hmap P a a' ha ha' hrow' hh j Dom _ _ (by positivity) (by positivity) hsm
      fun x hxD => ?_
    obtain ⟨hpK, hpg, hps, hYB, hYL, hq, ⟨S, hSK, hpl⟩, h7, h8⟩ := hx x hxD
    refine ⟨hpK, hpg, hps, ?_⟩
    set p := P.plaqueEv (a.2, x) with hp
    set Y := SL2.aSL (j : ℝ) • I.G.pr p with hYd
    simp only [mem_union, not_or, mem_preimage, mem_compl_iff, not_not] at hYB
    obtain ⟨⟨h1, h2⟩, h3⟩ := hYB
    rw [hN0, mem_ofPred_eq, not_not] at h3
    rw [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul] at h2
    have hYg : Y ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 hpg
    have hpX := planeX_eq_labFrame P ha
    refine hbd P a.2 a'.2 x j Y ha h1 hpK hpg hps hYd hYL hq ?_ ?_ _ _ _ _ (corrOps_B ha hh _)
      (relQ_le_K _) (hPY P a x j ha hpg hYL fun u hu hu0 q hq => ?_) _ _
      (hsz j Y c₁ c₂ hc₁ hc₂ (bT_nonneg _ _ _ _ _ _) h7 h8)
    · rw [hpX, hpl]
      refine Submodule.mem_sup_right (Submodule.mem_sup_right ⟨Pi.single (Fin.last ℓ) 1, ?_⟩)
      rw [mulVecLin_apply, StratumInputs.relPl, CD2.snocCol_mulVec]
      have e1 : (fun k : Fin ℓ => (Pi.single (Fin.last ℓ) (1 : ℝ) : Fin (ℓ + 1) → ℝ) k.castSucc) =
          0 := by
        funext k; simp [(Fin.castSucc_lt_last k).ne]
      rw [e1, mulVec_zero, zero_add, Pi.single_eq_same, one_smul]
    · intro u
      rw [hpX, hpl]
      refine Submodule.mem_sup_right (Submodule.mem_sup_right ⟨Fin.snoc u 0, ?_⟩)
      rw [mulVecLin_apply, StratumInputs.relPl, CD2.snocCol_mulVec]
      simp [hp]
    · have hSD : S ≤ LinearMap.range (labFrame I.G P a).mulVecLin := by
        rw [hpl]; exact le_sup_left.trans le_sup_right
      exact angle_pos hℓN hYg ha₁.le hb₁ hC (mul_nonneg hRI hRP)
        (hF₁ _ hYL (by rw [I.G.pr_sec _ hYg.2]; exact hYg)) h2 (hCs _ hYL) hSK (relQ_le_K _)
        (fun s hs w hw => angle_relQ (hSD hs) (hSK hs) hw)
        (plane_term hpg j hYd (h3 j ℓ hℓn p hps hYd) hSK (by rw [← hpl, ← hpX]; exact hu)) hu0 hq

/-- **the partner at a stage with `S = K`** (tex 3055–3150, `Q = 0`) -/
theorem exists_partner_neg_B [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    {δ cy : {c : ℝ // 0 < c}} {Cy : ℝ≥0} (hY : YTail I ν δ cy Cy) (hδ1 : δ.1 ≤ 1)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {Kc : ℕ → Set (unitAreaLocus A)}
    {Γm Γp : ℕ → ℝ} (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl)
    {r : ℕ} (hrn : r + 1 ≤ (I.G.V.N - 2) / 2)
    (hr1 : r + 1 ≤ I.G.V.N - 2) {K L : Set I.G.Mt} (hK : IsCompact K) (hL : IsCompact L)
    {κ₂ : ℝ} (hκ₂ : 0 ≤ κ₂) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (C₈ Cσ : ℝ) (j₀ : ℕ) (Bad : ℕ → Set (unitAreaLocus A)), 0 ≤ C₈ ∧ 0 ≤ Cσ ∧
      (∀ j, j₀ ≤ j → ν (Bad j) ≤ ε) ∧ ∃ r₀ > 0, ∃ θ > 0,
      ∀ {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {q : ℕ} (P : PlaqueAtlas I.G Wf q)
        (a a' : ℕ × P.𝒜), P.cmp a.2 ∈ I.G.completeC → P.cmp a'.2 ∈ I.G.completeC →
        ‖labRow I.G P a' - labRow I.G P a‖ ≤ r₀ →
        IsUnit (annL I.G.V (labFrame I.G P a) (labFrame I.G P a')).det →
        (∀ c, (∀ z, I.G.V.absP (labFrame I.G P a *ᵥ z) = 0 → c ⬝ᵥ z = 0) →
          eucl (labFrame I.G P a *ᵥ c) ≤
            κ₂ * eucl (I.G.V.incl (I.G.V.absP (labFrame I.G P a *ᵥ c)))) →
        ∀ (j : ℕ) (Dom : Set (Fin q → ℝ)) (c₁ : ℝ), 0 ≤ c₁ →
        Cσ * Real.exp (-(δ.1 * j)) * (C₈ * c₁) ≤ θ →
        (∀ x ∈ Dom, P.plaqueEv (a.2, x) ∈ K ∧ I.G.pr (P.plaqueEv (a.2, x)) ∈ I.G.good ∧
          I.G.sec (I.G.pr (P.plaqueEv (a.2, x))) = P.plaqueEv (a.2, x) ∧
          SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x)) ∉ Bad j ∧
          I.G.sec (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x))) ∈ L ∧
          (LinearMap.range (labFrame I.G P a).mulVecLin =
            Submodule.span ℝ {(I.G.dev (P.plaqueEv (a.2, x))).1} ⊔ I.omegaPerp
              (LinearMap.range (I.relPl FI Fl (r + 1) (P.plaqueEv (a.2, x))).mulVecLin)) ∧
          ∀ c, eucl (absProj I.G *ᵥ (gIncL I.G P a a' *ᵥ c)) ≤ c₁ * (Real.exp (-(j : ℝ)) *
            bT I FI Fl hr1 j (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x)))) *
              eucl (labFrame I.G P a *ᵥ c)) →
        Partner P j a.2 a'.2 Dom (PhiB P j a a') (C₈ * c₁) (Cσ * Real.exp (-(δ.1 * j))) := by
  obtain ⟨CP, hCP, hPY⟩ := exists_PYB_le I.G hL (c₀ := 0) le_rfl
  obtain ⟨C₈, Cσ, j₀, B₁, hC₈, hCσ, hB₁, hbd⟩ := exists_corrBd_neg hg hκ x₀ hμ herg hsupp hdich
    huniq I FI O hrow ν hU hheight hgood hY hδ1 hRd hgap hFl hrn hr1 hK hL hCP hε
  obtain ⟨r₀, hr₀, θ, hθ, hmap⟩ := exists_partner_B I.G hK
  have hπ := cPi_nonneg I.G.V hκ₂
  refine ⟨C₈ * cPi I.G.V κ₂, Cσ, j₀, B₁, by positivity, hCσ, hB₁, r₀, hr₀, θ, hθ, ?_⟩
  intro Wf q P a a' ha ha' hrow' htr hlow j Dom c₁ hc₁ hsm hx
  obtain ⟨h, hh0, hh, hsz⟩ := graphOp_of_inc (FI := FI) (Fl := Fl) (hr1 := hr1) P ha ha' htr
    hκ₂ hlow
  obtain rfl : h = (hBm I.G.V (labFrame I.G P a) (labFrame I.G P a')).mulVecLin :=
    LinearMap.ext fun v => by rw [hh0, hBm_apply]
  have e : C₈ * cPi I.G.V κ₂ * c₁ = C₈ * (cPi I.G.V κ₂ * c₁) + 0 := by ring
  rw [e] at hsm ⊢
  have hpX := planeX_eq_labFrame P ha
  refine hmap P a a' ha ha' hrow' hh j Dom _ _ (by positivity) (by positivity) hsm fun x hxD => ?_
  obtain ⟨hpK, h1, h2, h3, h4, h5, h7⟩ := hx x hxD
  refine ⟨hpK, h1, h2, ?_⟩
  obtain ⟨hKr, hann⟩ := plane_neg hr1 h1 h5
  have hQ := relQ_eq_bot hKr
  refine hbd P a.2 a'.2 x j _ ha h3 hpK h1 h2 rfl h4 (fun v hv => by rw [hpX]; exact hann v hv)
    _ _ _ _ (corrOps_B ha hh _) (relQ_le_K _) (hPY P a x j ha h1 h4 fun u hu hu0 w hw => ?_) _ _ ?_
  · rw [hQ, Submodule.mem_bot] at hw
    rw [hw, zero_mul]
    exact ((eucl_le_norm _).trans_eq (by rw [norm_zero, mul_zero]))
  · have h8 := hsz j _ c₁ 0 hc₁ le_rfl (bT_nonneg _ _ _ _ _ _) h7 fun c => by
      rw [rel_inc_zero P htr hKr c, zero_mul, zero_mul]
      exact ((eucl_le_norm _).trans_eq (by rw [norm_zero, mul_zero]))
    rwa [mul_zero] at h8

end Sat15Com
end RationalBilliards
