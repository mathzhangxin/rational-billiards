/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.SourceConditionsTight
import RationalBilliards.Sec10_Mixed.SectionVolume
import RationalBilliards.Sec10_Mixed.TerminalVector

/-!
# The growth bounds of Lemma 10.1 at the visits

Paper, tex 1717-1734 (Prop. 5.3), 1782-1812 (Lemma 5.5), 1946-1966, 2003-2077 (Cor. 5.9),
4236-4256 (Lemma 10.1 and the backward estimate of the correction).

Their growth parts are events of the source and of the visit with exponentially small exceptions.

* `GrowGood`: the four events at a source `ω` and a visit `j`, with `i = ℓ + 1`;
* `depth_mass`: `b_j = ‖w‖ / D_j ≤ e^{(-λ_i + ε) j}` off mass `C e^{-cj}` (tex 2003-2010);
* `GrowC`: the constants, a record that is **constructed**: `exists_growC`.
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Mix

open Thm18 Thm18.StratumInputs Dynamics Moduli FlatGr Thm18.Cover Thm18.Cover.FlatBundle RelFlat
  MixedCase StageMixedV6 StageCodingV3 StageIncV3 StageDiscV7 Sat9Mix DiscreteAssembly
  StageMixRelV9 Sat8Depth Sat10Mix Cor59Alg RelPrefix58 Sat11Com

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- the index `i = ℓ + 1` of the mixed stage, `l + 2 = 2n - ℓ` -/
def iM (N l : ℕ) : ℕ := N - 2 - (l + 1)

/-- `i = ℓ + 1 ≤ n` at the index `l` of the stage `ℓ` -/
lemma two_iM_le (I : StratumInputs 𝔐 μ) {ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) :
    2 * iM I.G.V.N (lenIdx I ℓ) ≤ I.G.V.N - 2 := by
  have h1 := lenIdx_succ I hℓ
  unfold StratumInputs.rkP at h1
  obtain ⟨n, hn⟩ := I.even_dimB
  unfold iM
  omega

/-- the exponent `λ_i` (tex 4236) -/
noncomputable def lamM (I : StratumInputs 𝔐 μ) (l : ℕ) : ℝ :=
  I.Λ (iM I.G.V.N l) - I.Λ (iM I.G.V.N l - 1)

/-- `max(λ_{i+1}, 0)` (tex 4240) -/
noncomputable def muM (I : StratumInputs 𝔐 μ) (l : ℕ) : ℝ :=
  max (I.Λ (iM I.G.V.N l + 1) - I.Λ (iM I.G.V.N l)) 0

/-- **The growth events of Lemma 10.1 at a source `ω` and a visit `j`**, slacks `εr, δ`:
* `ext` (Lemma 5.5, tex 4240-4246): the exterior norm in degree `i + 1` of the relative cocycle;
* `flag` (Prop. 5.3, tex 4240-4241): the volume of the transport on the flag plane `F_i`;
* `back` (Lemma 5.5 in degree one, tex 4254-4256): the backward norm;
* `dep` (Cor. 5.9, tex 2003-2010, 4142-4149): the quotient factor `b_j`. -/
structure GrowGood (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2)
    (εr δ : ℝ) (j : ℕ) (ω : unitAreaLocus A) : Prop where
  ext : extNormSq (iM I.G.V.N l + 1)
      (I.G.relCocycle.M (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • ω)) ≤
    Real.exp ((I.Λ (iM I.G.V.N l) + muM I l + εr) * j) ^ 2
  flag : (I.Λ (iM I.G.V.N l) - εr) * j ≤ -FlatBundle.c FI (iM I.G.V.N l) (SL2.aSL (-(j : ℝ)))
    (Fl (iM I.G.V.N l) (Nat.sub_le _ _) (τB FI ω)).1
  back : extNormSq 1 (I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) ω) ≤ Real.exp ((1 - δ) * j) ^ 2
  dep : eucl (I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl) (τB FI ω)) /
    depQ I FI Fl hl j ω ≤ Real.exp ((-lamM I l + εr) * j)

/-- **The constants of the growth events** (a derived record, `exists_growC`, not an input): the
slack `εr` with `4 εr ≤ λ_i - max(λ_{i+1}, 0)`, the gap `δ` of the backward norm, and the
exponentially small mass of the exceptions at every visit -/
structure GrowC (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2)
    (ν : Measure (unitAreaLocus A)) where
  εr : ℝ
  hεr : 0 < εr
  hgap : 4 * εr ≤ lamM I l - muM I l
  δ : ℝ
  hδ : 0 < δ
  C : ℝ
  c : ℝ
  hc : 0 < c
  mass : ∀ j : ℕ, ν {ω | ¬ GrowGood I FI Fl hl εr δ j ω} ≤ ENNReal.ofReal (C * Real.exp (-c * j))

/-- **the rate of `b_j` with exponential exceptions** (tex 1956, 2003-2010) -/
theorem depth_mass [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} (hFl : I.IsCanonFlag FI ν Fl)
    {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ j : ℕ, ν {ω | ¬ eucl (I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl))
      (Fl (l + 1 + 1) hl) (τB FI ω)) / depQ I FI Fl hl j ω ≤
        Real.exp ((-lamM I l + ε) * j)} ≤ ENNReal.ofReal (C * Real.exp (-c * j)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  obtain ⟨F, hF, Cb, hCb, hρp, hρ, hHB⟩ := Sat10Mix.flat_heights hg hκ x₀ I FI ν hgood hU hheight
  obtain ⟨hm, hπ, hFU, -, hun, -⟩ := hFl
  have hr' : l + 1 ≤ I.G.V.N - 2 := Nat.le_of_succ_le hl
  have hnest := ae_nested_stratum FI (l + 1) (fun a : 𝔐.excludedLoci x₀ => a.1) F hF
    ⟨∅, Or.inl rfl⟩ hl Cb hCb (ν.map (τB FI)) hρ hHB (hm _ hr') (hπ _ hr') (hun _ hr')
    (hm _ hl) (hπ _ hl) (hun _ hl)
  set w := I.wCan FI (Fl (l + 1) hr') (Fl (l + 1 + 1) hl) with hw
  have hw0 : ∀ ω, (frS FI (l + 1) (Fl (l + 1) hr' ω).1).transpose *ᵥ w ω = 0 := fun ω =>
    termRep_orth (frS_pos FI (l + 1) (Fl (l + 1) hr' ω)) _
  have hwF : ∀ᵐ ω ∂(ν.map (τB FI)), ∃ E : Matrix (Fin (l + 1 + 1)) (Fin (l + 1 + 1)) ℝ,
      IsUnit E.det ∧ snocCol (frS FI (l + 1) (Fl (l + 1) hr' ω).1) (w ω) =
        frS FI (l + 1 + 1) (Fl (l + 1 + 1) hl ω).1 * E := by
    filter_upwards [hnest] with ω ⟨c, hc⟩
    exact termRep_frame (frS_pos FI (l + 1) (Fl (l + 1) hr' ω))
      (frS_pos FI (l + 1 + 1) (Fl (l + 1 + 1) hl ω)) hc
  obtain ⟨C, c₀, hc₀, h⟩ := hb_stratum I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF
    ⟨∅, Or.inl rfl⟩ O Cb hCb (ν.map (τB FI)) hHB hl (hm _ hr') (hπ _ hr') (hFU _ hr')
    (hm _ hl) (hπ _ hl) (hFU _ hl) hw0 hwF hε
  have e : I.Λ (l + 1 + 1) - I.Λ (l + 1) = -lamM I l := by
    rw [lamM, L57R.Λ_eq_compl I hl, L57R.Λ_eq_compl I hr']
    have e1 : I.G.V.N - 2 - (l + 1 + 1) = iM I.G.V.N l - 1 := by unfold iM; omega
    rw [e1]; unfold iM; ring
  refine ⟨C, c₀, hc₀, fun j => ?_⟩
  refine le_trans ?_ ((Measure.le_map_apply (μ := ν)
    (measurable_τB FI).aemeasurable _).trans (h j).1)
  refine measure_mono fun ω hω => ?_
  have h1 := not_le.1 hω
  show Real.exp ((I.Λ (l + 1 + 1) - I.Λ (l + 1) + ε) * j) < _
  rw [e]
  exact h1

/-- a sum of four exponentially small masses -/
lemma exp_add4 {C₁ C₂ C₃ C₄ c₁ c₂ c₃ c₄ : ℝ} (j : ℕ) :
    ENNReal.ofReal (C₁ * Real.exp (-c₁ * j)) + (ENNReal.ofReal (C₂ * Real.exp (-c₂ * j)) +
      (ENNReal.ofReal (C₃ * Real.exp (-c₃ * j)) + ENNReal.ofReal (C₄ * Real.exp (-c₄ * j)))) ≤
      ENNReal.ofReal ((|C₁| + |C₂| + |C₃| + |C₄|) *
        Real.exp (-(min (min c₁ c₂) (min c₃ c₄)) * j)) := by
  set c' := min (min c₁ c₂) (min c₃ c₄) with hc'
  have key : ∀ {C c : ℝ}, c' ≤ c → ENNReal.ofReal (C * Real.exp (-c * j)) ≤
      ENNReal.ofReal (|C| * Real.exp (-c' * j)) := fun {C c} h => by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (abs_nonneg _))
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have hp : ∀ C c : ℝ, 0 ≤ |C| * Real.exp (-c * j) := fun C c =>
    mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  refine (add_le_add (key ((min_le_left _ _).trans (min_le_left _ _)))
    (add_le_add (key ((min_le_left _ _).trans (min_le_right _ _)))
      (add_le_add (key ((min_le_right _ _).trans (min_le_left _ _)))
        (key ((min_le_right _ _).trans (min_le_right _ _)))))).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (hp _ _) (hp _ _), ← ENNReal.ofReal_add (hp _ _)
    (add_nonneg (hp _ _) (hp _ _)), ← ENNReal.ofReal_add (hp _ _)
    (add_nonneg (hp _ _) (add_nonneg (hp _ _) (hp _ _)))]
  congr 1; ring

/-- **The growth constants exist** (tex 1717-1734, 1782-1812, 2003-2010), from the hypotheses of the
top theorem; `hi`: `i = ℓ + 1 ≤ n` -/
theorem exists_growC [𝔐.CoverFacts] (hg : 2 ≤ g)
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
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} (hFl : I.IsCanonFlag FI ν Fl)
    {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2) (hi : 2 * iM I.G.V.N l ≤ I.G.V.N - 2) :
    Nonempty (GrowC I FI Fl hl ν) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hi1 : 1 ≤ iM I.G.V.N l := by unfold iM; omega
  have hir : iM I.G.V.N l + 1 ≤ I.G.V.N - 2 + I.G.V.r := by omega
  have hgap : 0 < lamM I l - muM I l := by
    have h1 := I.Λ_gap (l + 1) (by omega) (by omega)
    rw [show I.G.V.N - 2 - (l + 1) = iM I.G.V.N l from rfl] at h1
    obtain ⟨b, hb⟩ : ∃ b, iM I.G.V.N l = b + 1 := ⟨iM I.G.V.N l - 1, by omega⟩
    have h2 := L57R.Λ_lt_succ I (l := b) (by omega)
    unfold lamM muM
    rw [hb] at h1 ⊢
    simp only [Nat.add_sub_cancel] at h1 ⊢
    rcases max_cases (I.Λ (b + 1 + 1) - I.Λ (b + 1)) 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  set ε := (lamM I l - muM I l) / 4 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨C₁, c₁, hc₁, h1⟩ := wedge_mass hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν hU hsys
    hheight hgood hi hir hε0
  obtain ⟨C₂, c₂, hc₂, h2⟩ := flag_mass hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hheight hgood Fl
    hFl (k := iM I.G.V.N l) (Nat.sub_le _ _) hε0
  obtain ⟨δ, C₃, c₃, hδ, hc₃, h3⟩ := back_mass hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν hU
    hsys hheight hgood (by omega)
  obtain ⟨C₄, c₄, hc₄, h4⟩ := depth_mass hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU hheight
    hgood hFl hl hε0
  refine ⟨{ εr := ε, hεr := hε0, hgap := by rw [hε]; linarith, δ := δ, hδ := hδ
            C := |C₁| + |C₂| + |C₃| + |C₄|
            c := min (min c₁ c₂) (min c₃ c₄)
            hc := lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄)
            mass := fun j => ?_ }⟩
  refine le_trans ?_ (exp_add4 j)
  refine le_trans ?_ (add_le_add (h1 j) (add_le_add (h2 j) (add_le_add (h3 j) (h4 j))))
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl
    ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))))
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
  obtain ⟨a1, a2, a3, a4⟩ := hcon
  exact hω ⟨a1, a2, a3, a4⟩

end Sat15Mix
end RationalBilliards
