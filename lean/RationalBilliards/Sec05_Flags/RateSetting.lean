/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.StageGoodBlocks
import RationalBilliards.Sec07_Leaves.LabelsGeneric

/-!
# The setting of Lemma 4.2 on the stratum and the data of Lemma 5.7

`Top10.rateSetting`: the setting of Lemma 4.2 for the planes of the stages; the exponents `Γ^±` of
Lemma 5.7 (tex 1911–1916) with their gap from Theorem 1.11, and the data of Lemma 5.7 collected
(`Top10.l57Inputs_of`).
-/

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18
namespace Top10

open Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts CD2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]

/-! ### The setting of Lemma 4.2 built from the data of Theorem 1.10 -/

/-- **The setting of Lemma 4.2 (`StageGoodBlocks.RateSetting`) built from the data of
Theorem 1.10** (no free field): `hg, hκ, x₀, hμ, herg, hsupp, hdich, huniq, O` are the top-level
data; `hdec` is the theorem `hasErgodicDecomposition_upperTriangular` (Lemma 2.3's ergodic
decomposition); the heights `F` are the regularized heights of Lemma 2.1 (`SurfaceModel.height`,
`isRegularHeight_height`), `a₀ = ∅`; the bound `Cb` of (4.4) is the bound of the backward height
moments of `ν` in the hypothesis of Theorem 1.10 ("`sup_i ∫ f_𝒩 dρ_i < ∞`", tex 1308–1311). -/
noncomputable def rateSetting (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts] (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (ν : Measure (unitAreaLocus A))
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b) :
    StageGoodBlocks.RateSetting I FI where
  hg := hg
  hκ := hκ
  x₀ := x₀
  hμ := hμ
  herg := herg
  hsupp := hsupp
  hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular hg hκ 𝔐
  hdich := hdich
  huniq := huniq
  F := fun a => 𝔐.height hg hκ a.1
  hF := fun a => 𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  a₀ := ⟨∅, Or.inl rfl⟩
  O := O
  Cb := fun a => (hheight a.1 a.2).choose
  hCb := fun a => (hheight a.1 a.2).choose_spec.1

variable {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- **Test T1** (`Λ := I.Λ`): the rate hypotheses `hΛ0, hΛ, hΛn, hΛ'` of `top9` hold for the
rates of the Oseledets input. -/
theorem rates_of_I (I : StratumInputs 𝔐 μ) [IsProbabilityMeasure μ] :
    I.Λ 0 = 0 ∧ (∀ ℓ, 0 < ℓ → ℓ < (I.G.V.N - 2) / 2 → 0 < I.Λ ℓ) ∧
      0 ≤ I.Λ ((I.G.V.N - 2) / 2) ∧
      (∀ k, 1 ≤ k → k ≤ (I.G.V.N - 2) / 2 → 0 < I.Λ k) :=
  ⟨I.Λ_zero, fun _ h0 _ => I.Λ_pos h0 (by omega), I.Λ_nonneg (by omega),
    fun _ h0 h1 => I.Λ_pos (by omega) (by omega)⟩

/-! ### The exterior exponents of Lemma 5.5 and the data `L57Inputs` -/

/-- **`Γ_{k-1}` at `k = i + 1`** (tex 1911–1916): `Γ_h` is "the sum of the first `h` entries of
`1, λ_1, …, λ_n, 0, …, 0, λ_{n+1}, …, λ_{2n}, −1`"; this is the exterior exponent of the relative
transport in degree `N + r − i` (sum of all entries minus the last `i`, by `λ_{2n+1-j} = -λ_j`):
`Γ_i = 1 + Λ_{i-1}` for `i ≥ 1`, `Γ_0 = 0`. -/
noncomputable def Γm (I : StratumInputs 𝔐 μ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else I.Λ (i - 1) + 1

/-- **`Γ_{k+1}` at `k = i + 1`** (tex 1911–1916), the exterior exponent in degree
`N + r − i − 2`: `1 + Λ_{i+1}` for `i < n`; at `i = n` the entry after `λ_n` is `0` when the
relative part is nonzero (`r > 0`), so `Γ_{n+2} = 1 + Λ_n`, and `λ_{n+1}` when `r = 0`. -/
noncomputable def Γp (I : StratumInputs 𝔐 μ) (i : ℕ) : ℝ :=
  if i < (I.G.V.N - 2) / 2 ∨ I.G.V.r = 0 then I.Λ (i + 1) + 1 else I.Λ i + 1

/-- **The field `gap` of `L57Inputs` is a theorem** (Theorem 3.1 = 1.11, simplicity, via
`Λ_gap`, `Λ_one_lt`, `Λ_symm`): `Γ_{k-1} + Γ_{k+1} < 2Γ_k`, `Γ_k = Λ_i + 1`, `k = i + 1`,
for every `i ≤ n`. -/
theorem gap_Γ (I : StratumInputs 𝔐 μ) [IsProbabilityMeasure μ] :
    ∀ i ≤ (I.G.V.N - 2) / 2, Γm I i + Γp I i < 2 * (I.Λ i + 1) := by
  intro i hi
  have h0 := I.Λ_zero
  have h1 := I.Λ_one_lt
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp only [Γm, Γp, ite_true]
    split_ifs <;> linarith
  have hgap := I.Λ_gap
  have hg1 : I.Λ (i - 1) + I.Λ (i + 1) < 2 * I.Λ i := by
    have := hgap (I.G.V.N - 2 - i) (by omega) (by omega)
    rwa [show I.G.V.N - 2 - (I.G.V.N - 2 - i) = i by omega] at this
  simp only [Γm, Γp, Nat.pos_iff_ne_zero.1 hi0, ite_false]
  split_ifs with hc
  · linarith
  · push Not at hc
    have hs := I.Λ_symm (l := i + 1) (by omega)
    rcases Nat.even_or_odd (I.G.V.N - 2) with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [show I.G.V.N - 2 - (i + 1) = i - 1 by omega] at hs
      linarith
    · rw [show I.G.V.N - 2 - (i + 1) = i by omega] at hs
      linarith

section VolB

open Cover.FlatBundle

/-- **The absolute part of the lifted plane `Ê_i` is the flat frame of `F_i`** (Proposition 5.3,
"the absolute part of `Ê_k` is the plane `F_k ⊂ B`"; algebra of the deck conventions): at a
center `p` over the good locus, the absolute block of `EA i p` (adapted coordinates) is
`flatFrame p (frS (F_i [p]))`, the frame of the canonical plane at `[p] = toBase p` read at `p`
(`bframe_mul_orthB`, `repElt_spec`, `dkB_unique`). -/
theorem absPart_EA_eq (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    {i : ℕ} (hi : i ≤ I.G.V.N - 2) {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good) :
    I.G.absPart (I.EA FI Fl i p) = flatFrame FI p (frS FI i (Fl i hi (toBase FI p)).1) := by
  set x := I.G.pr p
  have hrep : I.G.repElt p • I.G.sec x = p := I.G.repElt_spec hp
  have htb : toBase FI p = τB FI x := by
    rw [τB, ← toBase_deck FI (I.G.repElt p) (I.G.sec x), hrep]
  have hdk : dkB FI p = dkB FI (I.G.sec x) * (I.G.repElt p)⁻¹ := by
    refine dkB_unique FI ?_
    have h1 : (I.G.repElt p)⁻¹ • p = I.G.sec x := inv_smul_eq_iff.2 hrep.symm
    rw [mul_smul, h1, dkB_spec, htb]
    rfl
  have hinv : ∀ γ : I.G.Γ, I.G.ρabs γ⁻¹ * I.G.ρabs γ = 1 := fun γ => by
    rw [← I.G.ρabs_mul, inv_mul_cancel, I.G.ρabs_one]
  -- `bframe (s x) Oᵀ = ρabs(δ⁻¹) bframe(σ(τ x))`
  have hO : I.G.bframe (I.G.sec x) * (orthB FI x).transpose =
      I.G.ρabs (dkB FI (I.G.sec x))⁻¹ * I.G.bframe (secB FI (τB FI x)) := by
    have h1 := congrArg (fun M => M * (orthB FI x).transpose) (bframe_mul_orthB FI x)
    simp only [Matrix.mul_assoc, orthB_mul_transpose, Matrix.mul_one] at h1
    rw [h1, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hcf : I.canonFrames FI Fl i x = relFrame FI i (Fl i hi) x := by
    simp only [StratumInputs.canonFrames, hi, ↓reduceDIte]
  refine FlatGr.mat_ext_mulVec fun c => ?_
  rw [I.absPart_EA_mulVec, I.ptLift_mulVec, I.G.absP_ρ, StratumInputs.harmVec, VModel.absP_vec,
    hcf, relFrame, flatFrame, hdk, _root_.mul_inv_rev, inv_inv, I.G.ρabs_mul, htb]
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (I.G.ρabs (I.G.repElt p)) (I.G.bframe (I.G.sec x)), hO]
  simp only [Matrix.mul_assoc]

/-- **Proposition 5.3 (ii) for the canonical flag of `ν`** (tex 1735–1745, "The backward volume on
`F_i` over time `j` is `exp(−jΛ_i+o(j))`"): for a canonical flag (`IsCanonFlag`, the unique
`U`-invariant lifts), `F_i` has the volume rate `-Λ_i` almost surely for `τ_*ν`.  Proof:
`canonical_plane_of_oseledets` (Lemma 4.2 with the Oseledets input, the gap `Λ_gap` of Theorem 1.11,
the heights (4.4) of `ν` transported by `τ`) gives a plane field `F` with the rate and uniqueness
of `U`-invariant lifts; the graph measure of `F_i` is such a lift, hence equal to that of `F`, and
the (measurable) rate event transfers.  Hypotheses: the setting of Theorem 1.10 (D/X as in `top9`),
`hgood`, the height bounds `Cb, hH` of `ν` (statement of Theorem 1.10). -/
theorem ae_volRate_canon [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (Cb : 𝔐.excludedLoci x₀ → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞)
    (hH : ∀ (j : ℕ) (a : 𝔐.excludedLoci x₀),
      ∫⁻ y, 𝔐.height hg hκ a.1 y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ Cb a)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (hFl : I.IsCanonFlag FI ν Fl) {i : ℕ} (hi : i ≤ I.G.V.N - 2) :
    ∀ᵐ ω ∂(ν.map (τB FI)), VolRate FI (Fl i hi) (I.Λ i) ω := by
  have : IsProbabilityMeasure μ := hμ.2.1
  obtain ⟨hm, hπ, hFU, -, -, -⟩ := hFl
  set F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun a => 𝔐.height hg hκ a.1
  have hF : ∀ a : 𝔐.excludedLoci x₀, IsRegularHeight a.1 (F a) := fun a =>
    𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  set a₀ : 𝔐.excludedLoci x₀ := ⟨∅, Or.inl rfl⟩
  set ρ := ν.map (τB FI) with hρdef
  have hρU := map_τB_uSL FI ν hU hgood
  have hZ : ∀ g : SL(2, ℝ), Measurable fun z : Cover.FlatBundle FI 0 => g • z := fun g =>
    (continuous_const_smul g).measurable
  have hXm : ∀ g : SL(2, ℝ), Measurable fun x : unitAreaLocus A => g • x := fun g =>
    (continuous_const_smul g).measurable
  have hHρ : ∀ (s : ℕ) (a : 𝔐.excludedLoci x₀),
      ∫⁻ z, F a (proj FI 0 z) ∂(ρ.map fun z => SL2.aSL (-(s : ℝ)) • z) ≤ Cb a := by
    intro s a
    have hFm : Measurable (F a) := (hF a).lsc.measurable
    have hfπ : Measurable fun z : Cover.FlatBundle FI 0 => F a (proj FI 0 z) :=
      hFm.comp (continuous_proj FI 0).measurable
    rw [hρdef, Measure.map_map (hZ _) (measurable_τB FI),
      lintegral_map hfπ ((hZ _).comp (measurable_τB FI))]
    calc ∫⁻ x, F a (proj FI 0 (((fun z => SL2.aSL (-(s : ℝ)) • z) ∘ τB FI) x)) ∂ν
        = ∫⁻ x, F a (SL2.aSL (-(s : ℝ)) • x) ∂ν := by
          refine lintegral_congr_ae (hgood.mono fun x hx => ?_)
          simp only [Function.comp_apply]
          rw [proj_smul, proj_τB FI hx]
      _ = ∫⁻ y, F a y ∂(ν.map fun y => SL2.aSL (-(s : ℝ)) • y) :=
          (lintegral_map hFm (hXm _)).symm
      _ ≤ Cb a := hH s a
  obtain ⟨Fk, hFkm, -, -, hrate, -, hun⟩ :=
    Cover.FlatBundle.canonical_plane_of_oseledets I FI hg hκ x₀ hμ herg hsupp
      (ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular hg hκ 𝔐) hdich huniq F hF a₀
      O i hi (fun h0 h1 => I.Λ_gap i h0 h1) Cb hCb ρ hρU hHρ
  -- the canonical flag is the canonical plane field, as graph measures
  have hπm : Measurable fun z : bSub FI i => piB FI i z.1 :=
    (continuous_piB FI i).measurable.comp measurable_subtypeVal
  have heq : ρ.map (Fl i hi) = ρ.map Fk := by
    refine hun _ inferInstance (hFU i hi) ?_
    rw [Measure.map_map hπm (hm i hi)]
    have : (fun z : bSub FI i => piB FI i z.1) ∘ Fl i hi = id := funext fun ω => hπ i hi ω
    rw [this, Measure.map_id]
  set E := {z : bSub FI i | Tendsto (fun N : ℕ =>
    (bGrowthSetup FI i (fun a => a.1) F hF a₀).c (SL2.aSL (-(N : ℝ))) z / N) atTop
    (𝓝 (-I.Λ i))}
  have hEm : MeasurableSet E := measurableSet_tendsto _ fun N =>
    (((bGrowthSetup FI i (fun a => a.1) F hF a₀).c_cont _).measurable.div_const _)
  have h1 : ∀ᵐ z ∂(ρ.map Fk), z ∈ E := (ae_map_iff hFkm.aemeasurable hEm).2 hrate
  rw [← heq] at h1
  have h2 : ∀ᵐ ω ∂ρ, Fl i hi ω ∈ E := ae_of_ae_map (hm i hi).aemeasurable h1
  exact ae_volRate FI (fun a => a.1) F hF a₀ hi ρ (hπ i hi) h2

/-- **The field `vol` of `L57Inputs` is derived** (Proposition 5.3 (ii) read at the centers):
`ae_volRate_canon` transported to `M̃` by `absPart_EA_eq` and `flatFrame_vol_le`. -/
theorem vol_of_canon [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (Cb : 𝔐.excludedLoci x₀ → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞)
    (hH : ∀ (j : ℕ) (a : 𝔐.excludedLoci x₀),
      ∫⁻ y, 𝔐.height hg hκ a.1 y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ Cb a)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (hFl : I.IsCanonFlag FI ν Fl) (Kc : ℕ → Set (unitAreaLocus A)) :
    ∀ i ≤ (I.G.V.N - 2) / 2, ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → ∀ n, ∀ ε > 0,
      ∀ᶠ L : ℕ in atTop, L ∈ I.retK Kc n p →
        gramDet (I.G.hL (SL2.aSL (-(L : ℝ)) • p) * I.G.absPart (I.EA FI Fl i p)) ≤
          Real.exp (2 * (-I.Λ i + ε) * L) * gramDet (I.G.hL p * I.G.absPart (I.EA FI Fl i p)) := by
  intro i hi
  have hi' : i ≤ I.G.V.N - 2 := hi.trans (Nat.div_le_self _ _)
  have hr := ae_of_ae_map (measurable_τB FI).aemeasurable
    (ae_volRate_canon hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU hgood Cb hCb hH Fl hFl hi')
  filter_upwards [hr, hgood] with x hx hxg p hp n ε hε
  subst hp
  have htb : toBase FI p = τB FI (I.G.pr p) := by
    rw [τB, ← toBase_deck FI (I.G.repElt p) (I.G.sec (I.G.pr p)), I.G.repElt_spec hxg]
  rw [absPart_EA_eq I FI Fl hi' hxg]
  rw [← htb] at hx
  exact (flatFrame_vol_le FI hx hε).mono fun L hL _ => hL

end VolB

/-- **The inputs of Lemma 5.7 that remain hypotheses**: the fields `ext`, `vol`, `tail` of
`StratumInputs.L57Inputs` (classification and quotes there: Lemma 5.5 (3), tex 1808–1810,
1849–1852; Proposition 5.3 (ii), "The backward volume on `F_i` over time `j` is `exp(−jΛ_i+o(j))`";
proof of Proposition 5.3 (iii), tex 1748–1751), with the exterior exponents pinned to `Γm I`,
`Γp I`.  The fields `compact, exhaust` are top-level (D), `gap` is `gap_Γ`, `ret` is derived
(`l57Inputs_of`). -/
structure L57Rest (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Kc : ℕ → Set (unitAreaLocus A)) (ν : Measure (unitAreaLocus A)) : Prop where
  ext : ∀ i ≤ (I.G.V.N - 2) / 2, ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → ∀ n, ∀ ε > 0,
    ∀ᶠ L : ℕ in atTop, L ∈ I.retK Kc n p →
      extNormSq (I.G.V.N + I.G.V.r - i) (I.G.trR (SL2.aSL (-(L : ℝ))) p) ≤
          Real.exp (2 * (Γm I i + ε) * L) ∧
        extNormSq (I.G.V.N + I.G.V.r - (i + 2)) (I.G.trR (SL2.aSL (-(L : ℝ))) p) ≤
          Real.exp (2 * (Γp I i + ε) * L)
  tail : ∀ i ≤ (I.G.V.N - 2) / 2, ∀ ξ : ℝ, 0 < ξ → ∃ C C' c : ℝ, 0 ≤ C' ∧ 0 < c ∧
    ∀ L : ℕ, ν {x | ∃ p : I.G.Mt, I.G.pr p = x ∧ C * Real.exp (ξ * L) <
      frob (I.G.slopeM (I.EA FI Fl i p) (SL2.aSL (-(L : ℝ)) • p))} ≤
        ENNReal.ofReal (C' * Real.exp (-(c * L)))

/-- **The data of Lemma 5.7 (`L57Inputs`)**: `gap` is `gap_Γ`; `ret` ("At arbitrarily late
compact returns, which exist by Corollary 4.5", tex 1755) is `ae_lateCompactReturns` with the
uniform tightness of the backward push-forwards of `ν` (`tight_bwd_of_height`, from the height
moments of Theorem 1.10) and the exhaustion `hexh`. -/
theorem l57Inputs_of [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (hFl : I.IsCanonFlag FI ν Fl)
    (Kc : ℕ → Set (unitAreaLocus A)) (hKc : ∀ n, IsCompact (Kc n))
    (hexh : ∀ K : Set (unitAreaLocus A), IsCompact K → ∃ n, K ⊆ Kc n)
    (H : L57Rest I FI Fl Kc ν) : I.L57Inputs FI Fl Kc (Γm I) (Γp I) ν where
  compact := hKc
  exhaust := hexh
  gap := by have : IsProbabilityMeasure μ := hμ.2.1; exact gap_Γ I
  ret := by
    filter_upwards [ae_lateCompactReturns ν (tight_bwd_of_height hg hκ 𝔐 x₀ ν hheight)] with
      x ⟨K, hK, hfr⟩
    obtain ⟨n, hn⟩ := hexh K hK
    exact ⟨n, hfr.mono fun L hL => hn hL⟩
  ext := H.ext
  vol := vol_of_canon hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU hgood
    (fun a => (hheight a.1 a.2).choose) (fun a => (hheight a.1 a.2).choose_spec.1)
    (fun j a => (hheight a.1 a.2).choose_spec.2 j) Fl hFl Kc
  tail := H.tail

variable {I : StratumInputs 𝔐 μ}

end Top10

end Thm18
end RationalBilliards
