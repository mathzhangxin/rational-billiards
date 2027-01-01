/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.DiscretePartner
import RationalBilliards.Sec08_Matching.PartnerMapExpansion
import RationalBilliards.Sec08_Matching.MessageCodeBounds

/-!
# The corrected partner at every matched pair of a retained source

Paper, tex 3055–3150, 3224–3246.  `Sat15ComHexpS` gives the partner equation at almost every
matched pair.  The depth comparison needs the place of the partner at every pair
(`Sat11Depth.Pair`), and on the hits of the patches everything it uses holds at every source:

* `PartSupply`: the pointwise conclusion of `Sat15Com.exists_partner_pos_B`, `exists_partner_neg_B`
  in one form (`Rl`: whether the relative part of the increment is used, `Pln`: the plane of the
  label); `exists_supply_pos`, `exists_supply_neg`;
* `HitOK`: what is known of a retained hit;
* `pair85`: for two labels with one patch index and one cell of the message code, the partner map
  expands, the partner is near the source in its cube, it has the same matrix and ends in `Vt`.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat16Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 Sat10Len Sat13Disc Sat15Disc DiscreteAssembly StageDiscV7
open StageIncV3 Disc38AbsTest Sat12Disc Sat15Com Sat10Inc Sat7DiscMsg StratumDisc2
open Thm18.Cover Thm18.Cover.FlatBundle Sat9Sec ChartRestStage Sat12Rel Sat9Box

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **the partner at one pair of labels and one integer**, the two kinds of discrete stage in one
form (tex 3055–3150; `exists_supply_pos`, `exists_supply_neg`) -/
def PartSupply (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
    (Rl : Prop) (Pln : Submodule ℝ (Fin I.G.V.dV → ℝ) → I.G.Mt → Prop) (K L : Set I.G.Mt)
    (Cq κ₂ : ℝ) (Bad : ℕ → Set (unitAreaLocus A)) (Cp Cσ δ r₀ θ : ℝ) : Prop :=
  ∀ {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {q : ℕ} (P : PlaqueAtlas I.G Wf q)
    (a a' : ℕ × P.𝒜), P.cmp a.2 ∈ I.G.completeC → P.cmp a'.2 ∈ I.G.completeC →
    ‖labRow I.G P a' - labRow I.G P a‖ ≤ r₀ →
    IsUnit (annL I.G.V (labFrame I.G P a) (labFrame I.G P a')).det →
    LowBd I.G.V (labFrame I.G P a) κ₂ →
    ∀ (j : ℕ) (Dom : Set (Fin q → ℝ)) (c : ℝ), 0 ≤ c →
    Cσ * Real.exp (-(δ * j)) * (Cp * c) ≤ θ →
    (∀ x ∈ Dom, P.plaqueEv (a.2, x) ∈ K ∧ I.G.pr (P.plaqueEv (a.2, x)) ∈ I.G.good ∧
      I.G.sec (I.G.pr (P.plaqueEv (a.2, x))) = P.plaqueEv (a.2, x) ∧
      SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x)) ∉ Bad j ∧
      I.G.sec (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x))) ∈ L ∧
      I.qnPin FI Fl hr1 j (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x))) ≤ Cq ∧
      Pln (LinearMap.range (labFrame I.G P a).mulVecLin) (P.plaqueEv (a.2, x)) ∧
      (∀ e, eucl (absProj I.G *ᵥ (gIncL I.G P a a' *ᵥ e)) ≤ c * (Real.exp (-(j : ℝ)) *
        bT I FI Fl hr1 j (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x)))) *
          eucl (labFrame I.G P a *ᵥ e)) ∧
      (Rl → ∀ e, eucl ((1 - absProj I.G) *ᵥ (gIncL I.G P a a' *ᵥ e)) ≤
        c * Real.exp (-(j : ℝ)) * eucl (labFrame I.G P a *ᵥ e))) →
    Partner P j a.2 a'.2 Dom (PhiB P j a a') (Cp * c) (Cσ * Real.exp (-(δ * j)))

/-- the plane of a label at a positive stage: `D = ℝx + S + (F_ℓ)`, `S ≤ K` (tex 2465) -/
def PlnPos (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (ℓ : ℕ)
    (U : Submodule ℝ (Fin I.G.V.dV → ℝ)) (q : I.G.Mt) : Prop :=
  ∃ S, S ≤ I.G.V.K ∧ U = Submodule.span ℝ {(I.G.dev q).1} ⊔
    (S ⊔ LinearMap.range (I.relPl FI Fl ℓ q).mulVecLin)

/-- the plane of a label at a stage with `S = K`: `D = ℝx + (ℝy + F_k)^⊥` (tex 2497) -/
def PlnNeg (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (k : ℕ)
    (U : Submodule ℝ (Fin I.G.V.dV → ℝ)) (q : I.G.Mt) : Prop :=
  U = Submodule.span ℝ {(I.G.dev q).1} ⊔ I.omegaPerp (LinearMap.range (I.relPl FI Fl k q).mulVecLin)

/-- **the supply at the positive stages** (tex 3055–3150) -/
theorem exists_supply_pos [𝔐.CoverFacts] (hg : 2 ≤ g)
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
    {Cq : ℝ} (hCq : 0 ≤ Cq) {κ₂ : ℝ} (hκ₂ : 0 ≤ κ₂) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (Cp Cσ : ℝ) (j₀ : ℕ) (Bad : ℕ → Set (unitAreaLocus A)), 0 ≤ Cp ∧ 0 ≤ Cσ ∧
      (∀ j, j₀ ≤ j → ν (Bad j) ≤ ε) ∧ ∃ r₀ > 0, ∃ θ > 0,
        PartSupply I FI Fl hr1 True (PlnPos I FI Fl ℓ) K L Cq κ₂ Bad Cp Cσ δ.1 r₀ θ := by
  obtain ⟨C₈, C₉, Cσ, j₀, Bad, hC₈, hC₉, hCσ, hBad, r₀, hr₀, θ, hθ, H⟩ := exists_partner_pos_B hg
      hκ x₀
    hμ herg hsupp hdich huniq hlen I FI O hrow ν hU hsys hheight hgood hY hδ1 hRd hgap hFl hℓ hr hr1
    hK hL hCq hκ₂ hε
  refine ⟨C₈ + C₉, Cσ, j₀, Bad, by positivity, hCσ, hBad, r₀, hr₀, θ, hθ, ?_⟩
  intro Wf q P a a' ha ha' hrw htr hlow j Dom c hc hsm hx
  have e : (C₈ + C₉) * c = C₈ * c + C₉ * c := by ring
  rw [e] at hsm ⊢
  refine H P a a' ha ha' hrw htr hlow j Dom c c hc hc hsm fun x hxD => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hx x hxD
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9 trivial⟩

/-- **the supply at the stages with `S = K`** (tex 3055–3150) -/
theorem exists_supply_neg [𝔐.CoverFacts] (hg : 2 ≤ g)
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
    (hr1 : r + 1 ≤ I.G.V.N - 2) {K L : Set I.G.Mt} (hK : IsCompact K) (hL : IsCompact L) (Cq : ℝ)
    {κ₂ : ℝ} (hκ₂ : 0 ≤ κ₂) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (Cp Cσ : ℝ) (j₀ : ℕ) (Bad : ℕ → Set (unitAreaLocus A)), 0 ≤ Cp ∧ 0 ≤ Cσ ∧
      (∀ j, j₀ ≤ j → ν (Bad j) ≤ ε) ∧ ∃ r₀ > 0, ∃ θ > 0,
        PartSupply I FI Fl hr1 False (PlnNeg I FI Fl (r + 1)) K L Cq κ₂ Bad Cp Cσ δ.1 r₀ θ := by
  obtain ⟨C₈, Cσ, j₀, Bad, hC₈, hCσ, hBad, r₀, hr₀, θ, hθ, H⟩ := exists_partner_neg_B hg hκ x₀
    hμ herg hsupp hdich huniq I FI O hrow ν hU hheight hgood hY hδ1 hRd hgap hFl hrn hr1
    hK hL hκ₂ hε
  refine ⟨C₈, Cσ, j₀, Bad, hC₈, hCσ, hBad, r₀, hr₀, θ, hθ, ?_⟩
  intro Wf q P a a' ha ha' hrw htr hlow j Dom c hc hsm hx
  refine H P a a' ha ha' hrw htr hlow j Dom c hc hsm fun x hxD => ?_
  obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, -⟩ := hx x hxD
  exact ⟨h1, h2, h3, h4, h5, h7, h8⟩

/-! ## The constants of the code in the dimension of `V` -/

/-- `CLs` for constants of the dimension of `V` -/
noncomputable def CLd (V : VModel) (κ₂ : ℝ) : ℝ :=
  2 * θV V κ₂ * ((V.dV : ℝ) * V.dV) + cAbsV V * ((V.dV : ℝ) * V.dV)

lemma CLs_eq {K : DiscreteConstants} {V : VModel} (hd : K.d = V.dV) (κ₂ : ℝ) :
    CLs K V κ₂ = CLd V κ₂ := by
  unfold CLs CLd Ldd; rw [hd]

lemma CLd_nonneg (V : VModel) {κ₂ : ℝ} (h : 0 ≤ κ₂) : 0 ≤ CLd V κ₂ := by
  have h1 := zero_le_one.trans (one_le_θV (V := V) h)
  have h3 := cIn_nonneg V; have h4 := cAP_nonneg V
  unfold CLd cAbsV; positivity

lemma patchSmall_congr {K K' : DiscreteConstants} {V : VModel} (hd : K.d = V.dV) (hd' : K'.d = V.dV)
    {κ₂ ρ : ℝ} (h : PatchSmall K V κ₂ ρ) : PatchSmall K' V κ₂ ρ := by
  unfold PatchSmall Ldd at h ⊢
  rw [hd'] ; rw [hd] at h; exact h

/-- the constant between the widths of the cells and the size of the correction -/
noncomputable def cWid (V : VModel) (κ₂ CW : ℝ) : ℝ :=
  (1 + cIn V * cAP V) * CLd V κ₂ * (Real.exp 2 * CW + 1)

lemma cWid_nonneg (V : VModel) {κ₂ CW : ℝ} (h : 0 ≤ κ₂) (hC : 0 ≤ CW) : 0 ≤ cWid V κ₂ CW := by
  have h1 := CLd_nonneg V h; have h3 := cIn_nonneg V; have h4 := cAP_nonneg V
  unfold cWid; positivity

section Hit

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

variable (I) in
/-- **what is known of a retained hit `(a, x)` of a fine cube at the visit `j`** (tex 2943–2957,
3055–3062, 3687–3689) -/
structure HitOK (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
    (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (n : ℕ)
    (Rl : Prop) (Pln : Submodule ℝ (Fin I.G.V.dV → ℝ) → I.G.Mt → Prop) (K L : Set I.G.Mt)
    (Cq κ₂ Rb CW : ℝ) (Bad : ℕ → Set (unitAreaLocus A)) (W : ℕ → unitAreaLocus A → ℝ)
    (𝒢 : Set (ℕ × (atl D Wf).𝒜)) (lbl : ℕ × (atl D Wf).𝒜 → Measure (unitAreaLocus A)) (j : ℕ)
    (a : ℕ × (atl (sub D n) Wf).𝒜) (x : Fin p → ℝ) : Prop where
  cube : x ∈ Icc (0 : Fin p → ℝ) 1
  mem : (atl (sub D n) Wf).plaqueEv (a.2, x) ∈ K
  good : I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x)) ∈ I.G.good
  sec : I.G.sec (I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x))) = (atl (sub D n) Wf).plaqueEv
    (a.2, x)
  bad : SL2.aSL (j : ℝ) • I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x)) ∉ Bad j
  term : I.G.sec (SL2.aSL (j : ℝ) • I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x))) ∈ L
  qn : I.qnPin FI Fl hr1 j (SL2.aSL (j : ℝ) • I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x))) ≤ Cq
  pln : Pln (LinearMap.range (labFrame I.G (atl D Wf) (glT D Wf n a)).mulVecLin)
    ((atl (sub D n) Wf).plaqueEv (a.2, x))
  src : SrcOK I.G (atl D Wf) 𝒢 lbl I.relStab Rb κ₂ (glT D Wf n a)
  depth : Real.exp (-W j (SL2.aSL (j : ℝ) • I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x)))) ≤
    CW * (Real.exp (-(j : ℝ)) *
      bT I FI Fl hr1 j (SL2.aSL (j : ℝ) • I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x))))
  small : Rl → bT I FI Fl hr1 j (SL2.aSL (j : ℝ) • I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x)))
    ≤ 1

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {n : ℕ}

/-- **Lemma 8.5 at two labels of one matching cell** (tex 3055–3150, 3224–3246) -/
theorem pair85 {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2}
    {Rl : Prop} {Pln : Submodule ℝ (Fin I.G.V.dV → ℝ) → I.G.Mt → Prop} {Kb L Vt : Set I.G.Mt}
    {Cq κ₂ Rb CW : ℝ} {Bad : ℕ → Set (unitAreaLocus A)} {W : ℕ → unitAreaLocus A → ℝ}
    {𝒢 : Set (ℕ × (atl D Wf).𝒜)} {lbl : ℕ × (atl D Wf).𝒜 → Measure (unitAreaLocus A)}
    {Cp Cσ δy r₁ θ₁ : ℝ} (hCp : 0 ≤ Cp) (hCσ : 0 ≤ Cσ)
    (hSu : PartSupply I FI Fl hr1 Rl Pln Kb L Cq κ₂ Bad Cp Cσ δy r₁ θ₁)
    {ρs δm c₁ C₂ r₂ θ₂ : ℝ} {CT : ℝ≥0} (hLem : Lem85 I.G Kb L Vt ρs δm c₁ C₂ r₂ θ₂ CT)
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {pG : (atl D Wf).𝒜 → ℕ} {ρ : ℝ}
    {pix : ℕ × (atl D Wf).𝒜 → ℕ} (hP : PixOK I.G (atl D Wf) hd pG 𝒢 Rb ρ pix)
    (hG : ∀ a ∈ 𝒢, LabOK I.G (atl D Wf) lbl I.relStab a) (hκ₂ : 0 ≤ κ₂) (hρ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ r₁) (hs : PatchSmall K I.G.V κ₂ ρ) (hCW : 0 ≤ CW)
    {a a' : ℕ × (atl (sub D n) Wf).𝒜} {rp : ℝ} (hrp : rp ≤ r₂)
    (hab : PairBd (atl (sub D n) Wf) Kb ρs rp δm c₁ C₂ a.2 a'.2)
    (hp : pix (glT D Wf n a) = pix (glT D Wf n a'))
    {q : Bool} {LC : GeomAtlas.LabelCode (unitAreaLocus A)} {hlbl : Measurable lbl}
    {hpix : Measurable pix} {c cr δ : ℝ} {hc : 0 < c} {hcr : 0 < cr} {hδ : 0 < δ} {j : ℕ} {mz : ℤ}
    (h : ∀ k, |(stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ).pc (glT D Wf n a') k -
      (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ).pc (glT D Wf n a) k| ≤
        c * Real.exp (-(mz : ℝ)))
    (h' : ∀ k, |(stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ).gc (glT D Wf n a') k -
      (stdCode I.G (atl D Wf) hd q LC hlbl hpix hc hcr hδ).gc (glT D Wf n a) k| ≤
        cr * Real.exp (-(j : ℝ)))
    {Dom : Set (Fin p → ℝ)} (hDm : MeasurableSet Dom)
    (hD : ∀ x ∈ Dom, HitOK I FI Fl hr1 D Wf n Rl Pln Kb L Cq κ₂ Rb CW Bad W 𝒢 lbl j a x ∧
      Real.exp (-(mz : ℝ)) ≤ Real.exp 2 * Real.exp (-W j (SL2.aSL (j : ℝ) •
        I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x)))))
    {cb : ℝ} (hcb : c ≤ cb) (hcrb : cr ≤ cb)
    (k₁ : Cσ * Real.exp (-(δy * j)) * (Cp * (cWid I.G.V κ₂ CW * cb)) ≤ θ₁)
    (k₂ : Cp * (cWid I.G.V κ₂ CW * cb) ≤ θ₂)
    (k₃ : Cσ * Real.exp (-(δy * j)) * (Cp * (cWid I.G.V κ₂ CW * cb)) ≤ θ₂) :
    ExpandsOn Dom (fun x => fromZ D Wf n a' (PhiB (atl D Wf) j (glT D Wf n a) (glT D Wf n a')
        (toZ D Wf n a x))) 1 CT ∧
      ∀ x ∈ Dom, dist x (fromZ D Wf n a' (PhiB (atl D Wf) j (glT D Wf n a) (glT D Wf n a')
          (toZ D Wf n a x))) ≤ δm ∧
        Sat13Rel.trMat I.G j ((atl (sub D n) Wf).plaqueEv (a'.2, fromZ D Wf n a'
          (PhiB (atl D Wf) j (glT D Wf n a) (glT D Wf n a') (toZ D Wf n a x)))) =
            Sat13Rel.trMat I.G j ((atl (sub D n) Wf).plaqueEv (a.2, x)) ∧
        I.G.sec (SL2.aSL (j : ℝ) • I.G.pr ((atl (sub D n) Wf).plaqueEv (a'.2, fromZ D Wf n a'
          (PhiB (atl D Wf) j (glT D Wf n a) (glT D Wf n a') (toZ D Wf n a x))))) ∈ Vt := by
  have hcb0 : 0 ≤ cb := hc.le.trans hcb
  have hM := cWid_nonneg I.G.V (CW := CW) hκ₂ hCW
  have hκ0 : 0 ≤ Cp * (cWid I.G.V κ₂ CW * cb) := mul_nonneg hCp (mul_nonneg hM hcb0)
  have hσ0 : 0 ≤ Cσ * Real.exp (-(δy * j)) := by positivity
  have hpart : Partner (atl D Wf) j (glT D Wf n a).2 (glT D Wf n a').2 (toZ D Wf n a '' Dom)
      (PhiB (atl D Wf) j (glT D Wf n a) (glT D Wf n a')) (Cp * (cWid I.G.V κ₂ CW * cb))
      (Cσ * Real.exp (-(δy * j))) := by
    by_cases hne : Dom.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.1 hne, image_empty]
      exact ⟨⊥, ⊥, 0, 0, fun x hx => hx.elim⟩
    -- the bounds of the code at a source
    have key : ∀ x ∈ Dom, CodeBd I FI Fl hr1 (atl D Wf) κ₂ r₁ (cWid I.G.V κ₂ CW * cb) j
        (SL2.aSL (j : ℝ) • I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x))) (glT D Wf n a)
          (glT D Wf n a') ∧ (Rl → ∀ e, eucl ((1 - absProj I.G) *ᵥ (gIncL I.G (atl D Wf)
            (glT D Wf n a) (glT D Wf n a') *ᵥ e)) ≤ cWid I.G.V κ₂ CW * cb * Real.exp (-(j : ℝ)) *
              eucl (labFrame I.G (atl D Wf) (glT D Wf n a) *ᵥ e)) := by
      intro x hx
      obtain ⟨hO, hm⟩ := hD x hx
      set Y := SL2.aSL (j : ℝ) • I.G.pr ((atl (sub D n) Wf).plaqueEv (a.2, x)) with hY
      have hb := bT_nonneg I FI Fl hr1 j Y
      have hE2 := Real.exp_pos 2; have hEj := Real.exp_pos (-(j : ℝ))
      have hsY : c * Real.exp (-(mz : ℝ)) ≤
          (c * (Real.exp 2 * CW)) * (Real.exp (-(j : ℝ)) * bT I FI Fl hr1 j Y) := by
        calc c * Real.exp (-(mz : ℝ)) ≤ c * (Real.exp 2 * (CW * (Real.exp (-(j : ℝ)) *
              bT I FI Fl hr1 j Y))) := by
              refine mul_le_mul_of_nonneg_left (hm.trans ?_) hc.le
              exact mul_le_mul_of_nonneg_left hO.depth hE2.le
          _ = _ := by ring
      obtain ⟨hB, hR⟩ := codeBd_std (FI := FI) (Fl := Fl) (hr1 := hr1) hP hG hκ₂ hρ hs hO.src hp
        (by positivity) (by positivity) h h' (r₀ := r₁) (c₀ := c * (Real.exp 2 * CW))
        (Bm := bT I FI Fl hr1 j Y) hρ₁ (by positivity) j Y hsY le_rfl (cq := cr) le_rfl
      rw [CLs_eq hd] at hB hR
      have hL := CLd_nonneg I.G.V hκ₂
      have hi := cIn_nonneg I.G.V; have hA := cAP_nonneg I.G.V
      refine ⟨⟨hB.row, hB.htr, hB.low, fun e => (hB.abs e).trans ?_⟩, fun hRl e =>
        (hR e).trans ?_⟩
      · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (eucl_nonneg _)
        calc CLd I.G.V κ₂ * (cIn I.G.V * cAP I.G.V) * (c * (Real.exp 2 * CW))
            ≤ CLd I.G.V κ₂ * (1 + cIn I.G.V * cAP I.G.V) * (cb * (Real.exp 2 * CW + 1)) := by
              gcongr <;> linarith
          _ = _ := by unfold cWid; ring
      · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hEj.le) (eucl_nonneg _)
        have hb1 := hO.small hRl
        have hq1 : κQ q ≤ 1 := by unfold κQ; split_ifs <;> norm_num
        have hq0 := κQ_nonneg q
        have h3 : c * (Real.exp 2 * CW) * bT I FI Fl hr1 j Y + κQ q * cr ≤
            cb * (Real.exp 2 * CW + 1) := by
          have h4 : c * (Real.exp 2 * CW) * bT I FI Fl hr1 j Y ≤ cb * (Real.exp 2 * CW) * 1 := by
            gcongr
          have h5 : κQ q * cr ≤ 1 * cb := mul_le_mul hq1 hcrb hcr.le zero_le_one
          linarith
        calc (1 + cIn I.G.V * cAP I.G.V) * CLd I.G.V κ₂ *
              (c * (Real.exp 2 * CW) * bT I FI Fl hr1 j Y + κQ q * cr)
            ≤ (1 + cIn I.G.V * cAP I.G.V) * CLd I.G.V κ₂ * (cb * (Real.exp 2 * CW + 1)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = _ := by unfold cWid; ring
    obtain ⟨x₁, hx₁⟩ := hne
    obtain ⟨hB, -⟩ := key x₁ hx₁
    refine hSu (atl D Wf) (glT D Wf n a) (glT D Wf n a') hab.cmpl hab.cmpl' hB.row hB.htr hB.low
      j _ _ (mul_nonneg hM hcb0) k₁ ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hB', hR'⟩ := key x hx
    obtain ⟨hO, -⟩ := hD x hx
    rw [ev_glob]
    exact ⟨hO.mem, hO.good, hO.sec, hO.bad, hO.term, hO.qn, hO.pln, hB'.abs, hR'⟩
  have hfine := partner_sub (D := D) (Wf := Wf) (n := n) hab.cmpl hab.cmpl' (Dom := Dom)
    (fun x hx => Set.mem_image_of_mem _ hx) hpart
  exact hLem (atl (sub D n) Wf) rp a.2 a'.2 hrp hab j Dom _ _ _ hκ0 hσ0 k₂ k₃ hDm
    (fun x hx => (hD x hx).1.cube) (fun x hx => (hD x hx).1.good)
    (fun x hx => (hD x hx).1.term) hfine

end Hit

end Sat16Com
end RationalBilliards
