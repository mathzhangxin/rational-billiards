/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec05_Lemmas55_58_Sec11_Estimate
import RationalBilliards.Sec05_Flags.FullKernelCocycle

/-!
# Lemma 5.5 with the full relative kernel, and Lemma 5.6 in the ambient norm

Section 5.1 uses the full relative kernel `K_all`: the ambient harmonic norm of a class `w` at a
point `Z` is `|v|² + |z|²` with `v` its absolute class in the Hodge norm and `z ∈ K_all` its
difference from the harmonic representative, in a fixed Euclidean norm of `K_all`.  The `J` norm of
Section 5.3 keeps only the component of `z` in the tangent kernel `K`.

* `Setting.KallCoord`: Euclidean coordinates of `K_all`; `Setting.relFull`: the transport of the
  preimage of `B` in the entire relative bundle, `(v, z) ↦ (A v, z + C v)`, `z ∈ K_all`;
* `Setting.lemma_5_5_full`: **consequence (3) of Lemma 5.5** (tex 1849-1852);
* `Setting.relRate_one_lt`: "`M_1 < 1`" (consequence (1), tex 1836), also with `K_all`;
* `Setting.ambQ`: the ambient harmonic norm on `V`; `Setting.lemma_5_6_ambient`: **Lemma 5.6 in the
  ambient harmonic norm** (tex 1854-1870).  `Setting.lemma_5_6` is the same estimate in the norm
  `harmQ`, whose kernel coordinate is the one in `K`.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- the harmonic representatives, the marking of the relative classes and the kernel `K_all` -/
noncomputable def per : Sat11Top.HarmPeriods S.P.𝔐 S.I.G := S.T.C₀.per

/-- (D) the relative class of the harmonic representative of the absolute class `a` at `p`, linear
in `a` (tex 1645-1646) -/
noncomputable def harmR (p : S.I.G.Mt) :
    (Fin S.I.G.V.N → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) :=
  (S.T.C₀.mc.nrmIn S.T.C₀.harm).harmL p

theorem harmR_eq (p : S.I.G.Mt) (a : Fin S.I.G.V.N → ℝ) : S.harmR p a = S.per.harm p a := rfl

theorem harmR_cont (a : Fin S.I.G.V.N → ℝ) : Continuous fun p => S.harmR p a :=
  (S.T.C₀.mc.nrmIn S.T.C₀.harm).harm_cont a

theorem deckM : S.per.DeckMarking S.I.G.ρ := S.T.C₀.mc.deckM S.T.C₀.harm S.T.C₀.deck

/-- (D) **the full relative kernel** `K_all ⊂ H¹(S, Σ; ℝ)`, the classes of the functions on the
zeros -/
noncomputable def Kall : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) :=
  LinearMap.range S.per.kap

/-- (D) Euclidean coordinates `K_all ≅ ℝ^R`, the restriction of a linear map `pA` of
`H¹(S, Σ; ℝ)`.  Every Euclidean norm on `K_all` is `|pA z|` for one of them; the estimates below
hold for all of them ("a fixed labelled Euclidean norm", tex 1784-1785). -/
structure KallCoord (R : ℕ) where
  pA : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin R → ℝ)
  inj : ∀ k ∈ S.Kall, pA k = 0 → k = 0
  surj : ∀ z, ∃ k ∈ S.Kall, pA k = z

theorem exists_kallCoord : Nonempty (S.KallCoord (Module.finrank ℝ S.Kall)) := by
  obtain ⟨π, hπ⟩ := S.Kall.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 Subtype.coe_injective)
  let e : S.Kall ≃ₗ[ℝ] (Fin (Module.finrank ℝ S.Kall) → ℝ) :=
    (Module.finBasis ℝ S.Kall).equivFun
  have hk : ∀ k : S.Kall, π k = k := fun k => LinearMap.congr_fun hπ k
  refine ⟨⟨e.toLinearMap ∘ₗ π, fun k hkm h0 => ?_,
    fun z => ⟨(e.symm z : S.Kall), (e.symm z).2, ?_⟩⟩⟩
  · have h1 : e (π k) = 0 := h0
    rw [hk ⟨k, hkm⟩, map_eq_zero_iff e e.injective] at h1
    exact congrArg Subtype.val h1
  · change e (π _) = z
    rw [hk, LinearEquiv.apply_symm_apply]

variable {S} in
/-- (D) **the relative cocycle on the preimage of `B` in the entire relative bundle**
(tex 1645-1652, 1849-1852): coordinates `(v, z)` with `v ∈ B` in Hodge-orthonormal coordinates and
`z ∈ K_all` the difference from the harmonic representative -/
noncomputable def relFull {R : ℕ} (c : S.KallCoord R) :
    RelCocycle (unitAreaLocus S.P.A) (S.I.G.V.N - 2) R :=
  FullKernel.relAll S.per c.pA S.harmR S.harmR_eq S.deckM S.harmR_cont

/-- the harmonic representatives at two points differ by a class of `K_all` -/
theorem harmR_sub_mem (p q : S.I.G.Mt) (a : Fin S.I.G.V.N → ℝ) :
    S.harmR p a - S.harmR q a ∈ S.Kall := by
  obtain ⟨f, hf⟩ := S.per.exists_diff p q a
  exact ⟨f, hf.symm⟩

variable {S} in
/-- **`relFull` is the transport**: the class with harmonic coordinates `(v, z)` at the point
`s(Z)`, `v = Ψ_B α ∈ B`, has at `h s(Z)` the same absolute class and the kernel coordinate
`z + C(h, Z) α` (flat transport is the identity of the marked space) -/
theorem relFull_transport {R : ℕ} (c : S.KallCoord R) (h : SL(2, ℝ)) {Z : unitAreaLocus S.P.A}
    (hZ : Z ∈ S.I.G.good) (α : Fin (S.I.G.V.N - 2) → ℝ) {k : Fin (abelianPeriodDim g m) → ℝ}
    (hk : k ∈ S.Kall) : ∃ k' ∈ S.Kall,
      S.harmR (S.I.G.sec Z) (S.I.G.bframe (S.I.G.sec Z) *ᵥ α) + k =
        S.harmR (h • S.I.G.sec Z) (S.I.G.bframe (S.I.G.sec Z) *ᵥ α) + k' ∧
      c.pA k' = c.pA k + (relFull c).C h Z *ᵥ α := by
  refine ⟨k + (S.harmR (S.I.G.sec Z) (S.I.G.bframe (S.I.G.sec Z) *ᵥ α) -
    S.harmR (h • S.I.G.sec Z) (S.I.G.bframe (S.I.G.sec Z) *ᵥ α)),
    S.Kall.add_mem hk (S.harmR_sub_mem _ _ _), by abel, ?_⟩
  change _ = _ + FullKernel.shearAll c.pA S.harmR h Z *ᵥ α
  rw [map_add, FullKernel.shearAll, ite_eq_left hZ, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
    FullKernel.hAll_mulVec, FullKernel.hAll_mulVec, map_sub]

/-! ### Consequences (1) and (3) of Lemma 5.5 -/

/-- **`M_1 < 1`** (consequence (1), tex 1836) for a kernel of any dimension `r'`: `r' = dim K` gives
`M_1` of Lemma 5.5, `r' = dim K_all` gives "in degree one the resulting exponent is strictly below
one" (consequence (3)).  `1 ≤ dim B + r'` says that the space is not zero. -/
theorem relRate_one_lt {r' : ℕ} (hdr : 1 ≤ S.dimB + r') :
    RelCocycle.relRate S.Λ S.dimB r' 1 < 1 := by
  have := S.isProb
  obtain ⟨b, -, hb1, -, hrate⟩ := RelCocycle.exists_eq_relRate (Λ := S.Λ) (i := 1) hdr
  rw [hrate]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb1 with rfl | rfl
  · change S.I.Λ 0 < 1
    rw [S.I.Λ_zero]; exact zero_lt_one
  · exact S.I.Λ_one_lt

/-- `M_1 < 1` when `π⁻¹ B` is not zero (tex 1836) -/
theorem Mrate_one_lt (hdr : 1 ≤ S.dimB + S.I.G.V.r) : S.Mrate 1 < 1 := S.relRate_one_lt hdr

variable {S} in
/-- **Lemma 5.5 for a triangular extension of the cocycle on `B`** by a trivial bundle of dimension
`r'`, whose one-step shears have exponential tails (tex 1798-1832); the maximum is over the numbers
`b` of absolute slots with `i - b ≤ r'` -/
theorem Initial.extNorm_general {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν) {r' : ℕ}
    (R : RelCocycle (unitAreaLocus S.P.A) (S.I.G.V.N - 2) r') (hRA : R.A = S.I.G.balCocycle)
    (hstep : R.StepTails (backwardClass ν)) {i : ℕ} (hi : i ≤ S.dimB + r') {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ p j : ℕ,
      (ν.map fun y => SL2.aSL (-(p : ℝ)) • y) {Z | ε * j <
        |Real.log (extNormSq i (R.M (SL2.aSL (j : ℝ)) (SL2.aSL (-(j : ℝ)) • Z))) / 2
          - j * RelCocycle.relRate S.Λ S.dimB r' i|} ≤ ENNReal.ofReal (C * Real.exp (-c * j)) ∧
      (ν.map fun y => SL2.aSL (-(p : ℝ)) • y) {Z | ε * j <
        |Real.log (extNormSq i (R.M (SL2.aSL (-(j : ℝ))) Z)) / 2
          - j * RelCocycle.relRate S.Λ S.dimB r' i|} ≤ ENNReal.ofReal (C * Real.exp (-c * j)) := by
  have := S.isProb
  have := S.coverFacts
  have := h.prob
  choose Cb hCb hH using fun a : S.Loci => h.height a.1 a.2
  let Λ' : ℕ → ℝ := fun b => if b ≤ S.I.G.V.N - 2 then S.I.Λ b else 0
  have hΛ' : ∀ b, 0 ≤ Λ' b := fun b => by
    by_cases hb : b ≤ S.I.G.V.N - 2
    · simp only [Λ', hb, ↓reduceIte]; exact S.I.Λ_nonneg hb
    · simp only [Λ', hb, ↓reduceIte, le_refl]
  have hΛΛ' : ∀ b ≤ S.I.G.V.N - 2, S.I.Λ b = Λ' b := fun b hb => by
    simp only [Λ', hb, ↓reduceIte]
  have hnorm := RelCocycle.normRates_congr (Λ := S.I.Λ) (Λ' := Λ') _ _ hΛΛ'
    (Cover.normRates_backwardClass_of_oseledets S.I S.FI S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic
      S.hμ.support S.hdec S.hdich S.huniq S.ht S.ht_reg S.loc₀ S.osel ν h.uInv h.ae_good Cb hCb
      (fun j a => hH a j))
  have hnorm' : R.NormRates (backwardClass ν) Λ' := by
    intro b hb ε hε
    rw [hRA]
    exact hnorm b hb ε hε
  have hrate : RelCocycle.relRate Λ' (S.I.G.V.N - 2) r' i =
      RelCocycle.relRate S.Λ S.dimB r' i :=
    (L57R.relRate_congr hΛΛ').symm
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := R.ext_norm_bound_inv measurable_smul_unitArea
    (backwardClass ν) (fun ρ h => backwardClass_prob measurable_smul_unitArea ν h)
    (fun ρ h s => backwardClass_map measurable_smul_unitArea h (Nat.cast_nonneg s)) Λ' hΛ'
    hnorm' hstep hi hε
  obtain ⟨C₂, c₂, hc₂, h₂⟩ := R.ext_norm_bound measurable_smul_unitArea
    (backwardClass ν) (fun ρ h => backwardClass_prob measurable_smul_unitArea ν h)
    (fun ρ h s => backwardClass_map measurable_smul_unitArea h (Nat.cast_nonneg s)) Λ' hΛ'
    hnorm' hstep hi hε
  rw [hrate] at h₁ h₂
  have hexp : ∀ {C' c' : ℝ} (j : ℕ), c₁ ⊓ c₂ ≤ c' → C' ≤ |C₁| + |C₂| →
      C' * Real.exp (-c' * j) ≤ (|C₁| + |C₂|) * Real.exp (-(c₁ ⊓ c₂) * j) := by
    intro C' c' j hc hC'
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h3 : Real.exp (-c' * j) ≤ Real.exp (-(c₁ ⊓ c₂) * j) :=
      Real.exp_le_exp.2 (by nlinarith)
    exact (mul_le_mul_of_nonneg_right hC' (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left h3 (by positivity))
  refine ⟨|C₁| + |C₂|, c₁ ⊓ c₂, lt_min hc₁ hc₂, fun p j => ?_⟩
  have hcl : backwardClass ν (ν.map fun y => SL2.aSL (-(p : ℝ)) • y) :=
    ⟨p, Nat.cast_nonneg p, rfl⟩
  have hp : IsProbabilityMeasure (ν.map fun y : unitAreaLocus S.P.A => SL2.aSL (-(p : ℝ)) • y) :=
    (h.earlier p).prob
  constructor
  · rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal ((h₁ j _ hcl).trans (hexp j inf_le_left
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))))
  · rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal ((h₂ j _ hcl).trans (hexp j inf_le_right
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))))

variable {S} in
/-- the one-step shears in the entire relative bundle have exponential tails (Lemma 5.2) -/
theorem Initial.stepTails_full {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν) {R : ℕ}
    (c : S.KallCoord R) : (relFull c).StepTails (backwardClass ν) := by
  have := S.coverFacts
  have := h.prob
  obtain ⟨C, hC, hCs⟩ := BackwardMoments.sysmoment S.hg S.hκ S.P.𝔐 (Sat6.hlen S.P.𝔐) ν h.sys ν
    ENNReal.one_ne_top (by rw [one_smul])
  refine FullKernel.stepTails_all S.per c.pA S.harmR S.harmR_eq S.deckM S.harmR_cont S.hg S.hκ _
    (fun ρ' h => backwardClass_prob measurable_smul_unitArea ν h)
    (fun ρ' h => backwardClass_map measurable_smul_unitArea h zero_le_one) hC ?_
  rintro ρ' ⟨s, hs, rfl⟩
  exact hCs s hs

/-- **Consequence (3) of Lemma 5.5** (tex 1849-1852): "The same exterior estimate applies to the
preimage of `B` in the entire relative bundle with its harmonic splitting: simply use `K_all`
instead of `K` in the block proof and in the maximum."  `R = dim K_all` (`KallCoord.pA` is a
bijection of `K_all` with `ℝ^R`), and the rate in degree `i` is
`max {Λ_b : 0 ≤ b ≤ 2n, 0 ≤ i - b ≤ R}`.  The norm is the harmonic norm of the entire relative
bundle.  "In degree one the resulting exponent is strictly below one whenever this space is nonzero"
is `relRate_one_lt`. -/
theorem lemma_5_5_full {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν) {R : ℕ}
    (c : S.KallCoord R) {i : ℕ} (hi : i ≤ S.dimB + R) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ p j : ℕ,
      (ν.map fun y => SL2.aSL (-(p : ℝ)) • y) {Z | ε * j <
        |Real.log (extNormSq i ((relFull c).M (SL2.aSL (j : ℝ)) (SL2.aSL (-(j : ℝ)) • Z))) / 2
          - j * RelCocycle.relRate S.Λ S.dimB R i|} ≤ ENNReal.ofReal (C * Real.exp (-c' * j)) ∧
      (ν.map fun y => SL2.aSL (-(p : ℝ)) • y) {Z | ε * j <
        |Real.log (extNormSq i ((relFull c).M (SL2.aSL (-(j : ℝ))) Z)) / 2
          - j * RelCocycle.relRate S.Λ S.dimB R i|} ≤ ENNReal.ofReal (C * Real.exp (-c' * j)) :=
  h.extNorm_general (relFull c) rfl (h.stepTails_full c) hi hε

/-- **"Thus `dT` on `π⁻¹ B` tends to zero in probability at compact hits"** (consequence (1), tex
1836-1837), `d = e^{-j}`, `T = A(a_j, a_{-j} Y)`: with exponential bounds, in the harmonic norm of
the entire relative bundle, and on all hits.  `π⁻¹ B ⊂ V` is a part of the space on which the norm
is taken. -/
theorem dT_tendsto {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν) {R : ℕ}
    (c : S.KallCoord R) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun j : ℕ => ν {Y | δ < Real.exp (-(j : ℝ)) *
      √(extNormSq 1 ((relFull c).M (SL2.aSL (j : ℝ)) (SL2.aSL (-(j : ℝ)) • Y)))}) atTop (𝓝 0) := by
  by_cases hdr : 1 ≤ S.dimB + R
  swap
  · -- the space is zero
    have h0 : ∀ M : Matrix (Fin (S.I.G.V.N - 2 + R)) (Fin (S.I.G.V.N - 2 + R)) ℝ,
        extNormSq 1 M = 0 := by
      intro M
      have hd : S.I.G.V.N - 2 + R = 0 := by
        have : S.dimB = S.I.G.V.N - 2 := rfl
        omega
      refine le_antisymm (extNormSq_le_of_forall le_rfl fun P => ?_) (extNormSq_nonneg _)
      have : IsEmpty (Fin (S.I.G.V.N - 2 + R)) := by rw [hd]; infer_instance
      rw [zero_mul, gramDet, Matrix.det_unique]
      simp [Matrix.mul_apply]
    simp only [h0, Real.sqrt_zero, mul_zero, not_lt.2 hδ.le, Set.ofPred_false, measure_empty]
    exact tendsto_const_nhds
  have hM := S.relRate_one_lt hdr
  set M₁ := RelCocycle.relRate S.Λ S.dimB R 1 with hM₁
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = (1 - M₁) / 2 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεd]; linarith
  obtain ⟨C, c', hc', hb⟩ := S.lemma_5_5_full h c hdr hε
  have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal (C * Real.exp (-c' * j))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun j : ℕ => Real.exp (-c' * j)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (by linarith))
    simpa using ENNReal.tendsto_ofReal (h2.const_mul C)
  have hev := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hε).eventually_ge_atTop
    (-Real.log δ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev] with j hj
  have h1 := (hb 0 j).1
  have e0 : (fun y : unitAreaLocus S.P.A => SL2.aSL (-((0 : ℕ) : ℝ)) • y) = id := by
    funext y; simp [SL2.aSL_zero]
  rw [e0, Measure.map_id] at h1
  refine (measure_mono fun Y hY => ?_).trans h1
  by_contra hno
  rw [Set.mem_ofPred_eq, not_lt] at hno
  set E := extNormSq 1 ((relFull c).M (SL2.aSL (j : ℝ)) (SL2.aSL (-(j : ℝ)) • Y)) with hE
  have hE0 : 0 ≤ E := extNormSq_nonneg _
  suffices hs : Real.exp (-(j : ℝ)) * √E ≤ δ from
    absurd (show δ < Real.exp (-(j : ℝ)) * √E from hY) (not_lt.2 hs)
  rcases hE0.eq_or_lt with h0 | h0
  · rw [← h0, Real.sqrt_zero, mul_zero]; exact hδ.le
  have h2 := (abs_le.1 hno).2
  have h3 : √E = Real.exp (Real.log E / 2) := by
    rw [← Real.log_sqrt h0.le, Real.exp_log (Real.sqrt_pos.2 h0)]
  rw [h3, ← Real.exp_add, ← Real.le_log_iff_exp_le hδ]
  have h4 : ε * j + ε * j = (1 - M₁) * j := by rw [hεd]; ring
  linarith

/-! ### Lemma 5.6 in the ambient harmonic norm -/

variable {S} in
/-- (D) the component of `w ∈ V` in `K_all` in the harmonic splitting at `p`: `w` minus the harmonic
representative of its absolute class, in Euclidean coordinates of `K_all` -/
noncomputable def ambRes {R : ℕ} (c : S.KallCoord R) (p : S.I.G.Mt) :
    (Fin S.I.G.V.dV → ℝ) →ₗ[ℝ] (Fin R → ℝ) :=
  c.pA ∘ₗ (S.per.inc - S.harmR p ∘ₗ S.I.G.V.absP)

variable {S} in
/-- (D) **the square of the ambient harmonic norm** of `w ∈ V` at `p` (tex 1636-1646, 1783-1787):
the Hodge norm of the absolute class and the Euclidean norm of the component in `K_all` -/
noncomputable def ambQ {R : ℕ} (c : S.KallCoord R) (p : S.I.G.Mt) (w : Fin S.I.G.V.dV → ℝ) : ℝ :=
  S.I.G.V.quad (S.I.G.hodgeG p) w + ambRes c p w ⬝ᵥ ambRes c p w

theorem inc_sub_harmR_mem (p : S.I.G.Mt) (w : Fin S.I.G.V.dV → ℝ) :
    S.per.inc w - S.harmR p (S.I.G.V.absP w) ∈ S.Kall := by
  obtain ⟨f, hf⟩ := ((S.per.harm_spec p (S.I.G.V.absP w) _).1 rfl).1
  obtain ⟨f₁, hf₁⟩ := S.per.inc_K (S.I.G.V.adapt w).2
  have hw : w = S.I.G.V.vec (S.I.G.V.absP w) 0 + S.I.G.V.vec 0 (S.I.G.V.adapt w).2 := by
    rw [Cover.vec_add_vec, add_zero, zero_add]
    exact (S.I.G.V.adapt.symm_apply_apply w).symm
  refine ⟨f₁ - f, ?_⟩
  rw [map_sub, ← hf₁, ← hf, S.harmR_eq]
  conv_rhs => rw [hw, map_add]
  rw [← hw]
  abel

variable {S} {R : ℕ} (c : S.KallCoord R)

/-- the row `y` is its own harmonic representative (`y = Im ω`) -/
theorem ambRes_row (p : S.I.G.Mt) : ambRes c p (S.I.G.dev p).2 = 0 := by
  have hhol := fun x => @TauCeti.RiemannSurface.OneForm.HolomorphicAt.const_smul S.P.𝔐.S₀ _
    (S.P.𝔐.α (S.I.G.pr p)).complexCharts _ _ ((S.P.𝔐.α (S.I.G.pr p)).holomorphic x) (-Complex.I)
  have h1 := S.per.harm_of_form p (S.I.G.dev p).2 (-Complex.I • (S.P.𝔐.α (S.I.G.pr p)).ω) hhol
    fun i j γ hγ => by
      rw [Sat11Top.HarmData.formPeriod_smul, ← S.per.ev_dev p i j γ hγ]
      simp
  change c.pA (S.per.inc (S.I.G.dev p).2 - S.harmR p (S.I.G.V.absP (S.I.G.dev p).2)) = 0
  rw [S.harmR_eq, ← h1, sub_self, map_zero]

theorem ambQ_nonneg (p : S.I.G.Mt) (w : Fin S.I.G.V.dV → ℝ) : 0 ≤ ambQ c p w :=
  add_nonneg (S.I.G.quad_hodgeG_nonneg p w) (dotProduct_self_nonneg' _)

/-- the ambient norm does not depend on the marking -/
theorem ambQ_deck (γ : S.I.G.Γ) (p : S.I.G.Mt) (w : Fin S.I.G.V.dV → ℝ) :
    ambQ c (γ • p) (S.I.G.ρ γ w) = ambQ c p w := by
  have h1 : ambRes c (γ • p) (S.I.G.ρ γ w) = ambRes c p w := by
    obtain ⟨T, hT, hK, h, -⟩ :=
      Sat11Top.HarmData.harm_deck S.deckM S.I.G.pr_deck γ p (S.I.G.V.absP w) 0
    rw [S.I.G.absP_ρ, S.I.G.V.absP_vec] at h
    obtain ⟨f, hf⟩ := S.inc_sub_harmR_mem p w
    change c.pA (S.per.inc (S.I.G.ρ γ w) - S.harmR (γ • p) (S.I.G.V.absP (S.I.G.ρ γ w))) =
      c.pA (S.per.inc w - S.harmR p (S.I.G.V.absP w))
    rw [S.I.G.absP_ρ, S.harmR_eq, ← h, ← hT, ← map_sub, ← S.harmR_eq, ← hf, hK]
  rw [ambQ, ambQ, h1, S.I.G.hodge_deck]

/-- the Hodge norm of a class of `B` along the transport from `s(Z)` -/
theorem quad_smul_bframe (h : SL(2, ℝ)) {Z : unitAreaLocus S.P.A} (hZ : Z ∈ S.I.G.good)
    (α : Fin (S.I.G.V.N - 2) → ℝ) (w : Fin S.I.G.V.dV → ℝ)
    (hw : S.I.G.V.absP w = S.I.G.bframe (S.I.G.sec Z) *ᵥ α) :
    S.I.G.V.quad (S.I.G.hodgeG (h • S.I.G.sec Z)) w =
      (S.I.G.balCocycle h Z *ᵥ α) ⬝ᵥ (S.I.G.balCocycle h Z *ᵥ α) := by
  have hgd : ∀ {n k : ℕ} (Y : Matrix (Fin n) (Fin k) ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
      (c : Fin k → ℝ), c ⬝ᵥ ((Yᵀ * H * Y) *ᵥ c) = (Y *ᵥ c) ⬝ᵥ (H *ᵥ (Y *ᵥ c)) := by
    intro n k Y H c
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  set β := S.I.G.balCocycle h Z *ᵥ α
  set v := S.I.G.bframe (S.I.G.sec Z) *ᵥ α
  set γ := S.I.G.deckElt h Z
  have hsp : γ⁻¹ • (h • S.I.G.sec Z) = S.I.G.sec (h • Z) :=
    inv_smul_eq_iff.2 (S.I.G.deckElt_spec h hZ).symm
  have h1 : β ⬝ᵥ β = (S.I.G.bframe (S.I.G.sec (h • Z)) *ᵥ β) ⬝ᵥ
      (S.I.G.hodgeG (S.I.G.sec (h • Z)) *ᵥ (S.I.G.bframe (S.I.G.sec (h • Z)) *ᵥ β)) := by
    rw [← hgd, S.I.G.bframe_orth, Matrix.one_mulVec]
  have h2 : S.I.G.bframe (S.I.G.sec (h • Z)) *ᵥ β = S.I.G.ρabs γ⁻¹ *ᵥ v := by
    simp only [β, v, γ, Matrix.mulVec_mulVec, S.I.G.bframe_mul_balCocycle h hZ]
  have h3 := S.I.G.hodgeG_deck γ⁻¹ (h • S.I.G.sec Z)
  rw [hsp] at h3
  rw [h1, h2, VModel.quad, hw, h3, hgd]

/-- the ambient norm on the preimage of `B` along the transport from `s(Z)` is controlled by the
cocycle `relFull` -/
theorem ambQ_smul_le (h : SL(2, ℝ)) {Z : unitAreaLocus S.P.A} (hZ : Z ∈ S.I.G.good)
    {w : Fin S.I.G.V.dV → ℝ} (hw : S.I.G.inB (S.I.G.sec Z) (S.I.G.V.absP w)) :
    ambQ c (h • S.I.G.sec Z) w ≤
      extNormSq 1 ((relFull c).M h Z) * ambQ c (S.I.G.sec Z) w := by
  set p := S.I.G.sec Z
  set α := ((S.I.G.bframe p).transpose * S.I.G.hodgeG p) *ᵥ S.I.G.V.absP w
  have ha : S.I.G.V.absP w = S.I.G.bframe p *ᵥ α := (S.I.G.bframe_proj hw).symm
  have e1 := quad_smul_bframe h hZ α w ha
  have e0 := quad_smul_bframe 1 hZ α w ha
  rw [one_smul, S.I.G.balCocycle_one, Matrix.one_mulVec] at e0
  have e2 : ambRes c (h • p) w = ambRes c p w + (relFull c).C h Z *ᵥ α := by
    change c.pA (S.per.inc w - S.harmR (h • p) (S.I.G.V.absP w)) =
      c.pA (S.per.inc w - S.harmR p (S.I.G.V.absP w)) +
        FullKernel.shearAll c.pA S.harmR h Z *ᵥ α
    rw [FullKernel.shearAll, ite_eq_left hZ, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      FullKernel.hAll_mulVec, FullKernel.hAll_mulVec, ← ha, ← map_sub, ← map_add]
    congr 1
    abel
  rw [ambQ, ambQ, e1, e0, e2]
  exact extMat_dot_le _ _ α (ambRes c p w)

/-- `w = t y + w'` with `w' ∈ π⁻¹ B` is orthogonal for the ambient norm too -/
theorem yperp_split_amb (p : S.I.G.Mt) (w : Fin S.I.G.V.dV → ℝ)
    (hw : S.I.G.V.Ωf w (S.I.G.dev p).2 = 0) :
    ∃ (t : ℝ) (w' : Fin S.I.G.V.dV → ℝ), w = t • (S.I.G.dev p).2 + w' ∧
      S.I.G.inB p (S.I.G.V.absP w') ∧ ambQ c p w = t ^ 2 + ambQ c p w' := by
  have hRS : L57R.RowSplit S.I.G := S.T.hRS
  obtain ⟨t, w', hdec, hB, -⟩ := S.yperp_split p w hw
  refine ⟨t, w', hdec, hB, ?_⟩
  set y := (S.I.G.dev p).2
  have hy1 : (S.I.G.hL p *ᵥ S.I.G.V.absP y) ⬝ᵥ (S.I.G.hL p *ᵥ S.I.G.V.absP y) = 1 := by
    rw [← L57R.dot_hodgeG]; exact hRS.hodge_y p
  have hperp : (S.I.G.hL p *ᵥ S.I.G.V.absP y) ⬝ᵥ (S.I.G.hL p *ᵥ S.I.G.V.absP w') = 0 := by
    rw [← L57R.dot_hodgeG]
    have h1 := hRS.perp_y p (((S.I.G.bframe p).transpose * S.I.G.hodgeG p) *ᵥ S.I.G.V.absP w')
    rwa [S.I.G.bframe_proj hB] at h1
  have e1 : S.I.G.hL p *ᵥ S.I.G.V.absP w =
      t • (S.I.G.hL p *ᵥ S.I.G.V.absP y) + S.I.G.hL p *ᵥ S.I.G.V.absP w' := by
    rw [hdec, map_add, map_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
  have e2 : ambRes c p w = ambRes c p w' := by
    rw [hdec, map_add, map_smul, ambRes_row, smul_zero, zero_add]
  have hq : ∀ u, S.I.G.V.quad (S.I.G.hodgeG p) u =
      (S.I.G.hL p *ᵥ S.I.G.V.absP u) ⬝ᵥ (S.I.G.hL p *ᵥ S.I.G.V.absP u) := fun u =>
    L57R.dot_hodgeG _ _ _
  rw [ambQ, ambQ, hq, hq, e1, e2]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hy1,
    hperp, dotProduct_comm (S.I.G.hL p *ᵥ S.I.G.V.absP w') (S.I.G.hL p *ᵥ S.I.G.V.absP y)]
  ring

theorem ambQ_add_le (q : S.I.G.Mt) (u v : Fin S.I.G.V.dV → ℝ) :
    ambQ c q (u + v) ≤ 2 * ambQ c q u + 2 * ambQ c q v := by
  have hq : ∀ u, S.I.G.V.quad (S.I.G.hodgeG q) u =
      (S.I.G.hL q *ᵥ S.I.G.V.absP u) ⬝ᵥ (S.I.G.hL q *ᵥ S.I.G.V.absP u) := fun u =>
    L57R.dot_hodgeG _ _ _
  have hpar : ∀ {n : ℕ} (a b : Fin n → ℝ),
      (a + b) ⬝ᵥ (a + b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := by
    intro n a b
    have h1 := dotProduct_self_nonneg' (a - b)
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add] at h1 ⊢
    linarith [dotProduct_comm a b]
  rw [ambQ, ambQ, ambQ, hq, hq, hq, map_add, map_add, Matrix.mulVec_add]
  linarith [hpar (S.I.G.hL q *ᵥ S.I.G.V.absP u) (S.I.G.hL q *ᵥ S.I.G.V.absP v),
    hpar (ambRes c q u) (ambRes c q v)]

theorem ambQ_smul (q : S.I.G.Mt) (t : ℝ) (u : Fin S.I.G.V.dV → ℝ) :
    ambQ c q (t • u) = t ^ 2 * ambQ c q u := by
  rw [ambQ, ambQ, VModel.quad, VModel.quad, map_smul, map_smul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul]
  ring

variable (S) in
/-- (D) **(5.3) for one time `l`, in the ambient harmonic norm** (tex 1856-1860): at every centre
`p = (x, y)` above `Z`, `e^{-l} ‖A(a_{-l}, p)|_{y^⊥}‖ ≤ C e^{-δ l}` -/
def YperpAmb (c : S.KallCoord R) (C δ : ℝ) (l : ℕ) (Z : unitAreaLocus S.P.A) : Prop :=
  ∀ p : S.I.G.Mt, S.I.G.pr p = Z → ∀ w : Fin S.I.G.V.dV → ℝ, S.I.G.V.Ωf w (S.I.G.dev p).2 = 0 →
    Real.exp (-(l : ℝ)) * √(ambQ c (SL2.aSL (-(l : ℝ)) • p) w) ≤
      C * Real.exp (-(δ * l)) * √(ambQ c p w)

theorem ambQ_row (q : S.I.G.Mt) : ambQ c q (S.I.G.dev q).2 = 1 := by
  have hRS : L57R.RowSplit S.I.G := S.T.hRS
  rw [ambQ, ambRes_row, dotProduct_zero, add_zero]
  exact hRS.hodge_y q

/-- (5.3) at one time from the contraction of the cocycle `relFull` at that time (tex 1866-1870) -/
theorem yperpAmb_of_contraction {Z : unitAreaLocus S.P.A} (hZ : Z ∈ S.I.G.good) {δ : ℝ}
    (hδ1 : δ ≤ 1) {l : ℕ}
    (hl : √(extNormSq 1 ((relFull c).M (SL2.aSL (-(l : ℝ))) Z)) ≤ Real.exp ((1 - δ) * l)) :
    S.YperpAmb c 2 δ l Z := by
  have hRS : L57R.RowSplit S.I.G := S.T.hRS
  -- at the center `s(Z)`
  have hsec : ∀ w : Fin S.I.G.V.dV → ℝ, S.I.G.V.Ωf w (S.I.G.dev (S.I.G.sec Z)).2 = 0 →
      Real.exp (-(2 * (l : ℝ))) * ambQ c (SL2.aSL (-(l : ℝ)) • S.I.G.sec Z) w ≤
        2 * Real.exp (-(2 * (δ * l))) * ambQ c (S.I.G.sec Z) w := by
    intro w hw
    obtain ⟨t, w', hdec, hB, hQ⟩ := yperp_split_amb c _ w hw
    set p := S.I.G.sec Z
    set y := (S.I.G.dev p).2
    set q := SL2.aSL (-(l : ℝ)) • p
    have hdev : (S.I.G.dev q).2 = Real.exp l • y := by
      change (S.I.G.dev (SL2.aSL (-(l : ℝ)) • p)).2 = _
      rw [S.I.G.dev_aSL]; simp [y]
    have hyl : ambQ c q y = Real.exp (-(2 * (l : ℝ))) := by
      have h1 : y = Real.exp (-(l : ℝ)) • (S.I.G.dev q).2 := by
        rw [hdev, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
      rw [h1, ambQ_smul c, ambQ_row c q, mul_one, ← Real.exp_natCast_mul]
      congr 1; push_cast; ring
    set E := extNormSq 1 ((relFull c).M (SL2.aSL (-(l : ℝ))) Z)
    have hE0 : 0 ≤ E := extNormSq_nonneg _
    have hE : E ≤ Real.exp (2 * ((1 - δ) * l)) := by
      rw [← Real.sq_sqrt hE0, two_mul, Real.exp_add, sq]
      exact mul_le_mul hl hl (Real.sqrt_nonneg _) (Real.exp_pos _).le
    have hw'l : ambQ c q w' ≤ E * ambQ c p w' := ambQ_smul_le c _ hZ hB
    have hsplit := ambQ_add_le c q (t • y) w'
    rw [← hdec, ambQ_smul c, hyl] at hsplit
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hexp1 : Real.exp (-(2 * (l : ℝ))) * Real.exp (-(2 * (l : ℝ))) ≤
        Real.exp (-(2 * (δ * l))) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have hexp2 : Real.exp (-(2 * (l : ℝ))) * Real.exp (2 * ((1 - δ) * l)) =
        Real.exp (-(2 * (δ * l))) := by
      rw [← Real.exp_add]; ring_nf
    have hW0 := ambQ_nonneg c p w'
    have hepos := Real.exp_pos (-(2 * (l : ℝ)))
    calc Real.exp (-(2 * (l : ℝ))) * ambQ c q w
        ≤ Real.exp (-(2 * (l : ℝ))) * (2 * (t ^ 2 * Real.exp (-(2 * (l : ℝ)))) +
            2 * (Real.exp (2 * ((1 - δ) * l)) * ambQ c p w')) := by
          refine mul_le_mul_of_nonneg_left (hsplit.trans ?_) hepos.le
          have := hw'l.trans (mul_le_mul_of_nonneg_right hE hW0)
          linarith
      _ = 2 * t ^ 2 * (Real.exp (-(2 * (l : ℝ))) * Real.exp (-(2 * (l : ℝ)))) +
            2 * (Real.exp (-(2 * (l : ℝ))) * Real.exp (2 * ((1 - δ) * l))) *
              ambQ c p w' := by ring
      _ ≤ 2 * t ^ 2 * Real.exp (-(2 * (δ * l))) +
            2 * Real.exp (-(2 * (δ * l))) * ambQ c p w' := by
          rw [hexp2]
          have := mul_le_mul_of_nonneg_left hexp1 (by positivity : 0 ≤ 2 * t ^ 2)
          linarith
      _ = 2 * Real.exp (-(2 * (δ * l))) * ambQ c p w := by rw [hQ]; ring
  -- all centers above `Z`
  intro p hp w hw
  obtain ⟨γ, hγ⟩ := S.I.G.fiber (S.I.G.sec Z) p (by rw [S.I.G.pr_sec Z hZ.2, hp])
    (by rw [S.I.G.pr_sec Z hZ.2]; exact hZ.1)
  have e : S.I.G.ρ γ (S.I.G.ρ γ⁻¹ w) = w := by simp
  have hw0 : S.I.G.V.Ωf (S.I.G.ρ γ⁻¹ w) (S.I.G.dev (S.I.G.sec Z)).2 = 0 := by
    rw [← S.I.G.ρ_symp γ, e, ← hw, ← hγ, S.I.G.dev_deck]
  have h1 := hsec _ hw0
  rw [← ambQ_deck c γ, ← ambQ_deck c γ (S.I.G.sec Z), e, S.I.G.deck_comm, hγ] at h1
  have h2 := ambQ_nonneg c p w
  have h3 := ambQ_nonneg c (SL2.aSL (-(l : ℝ)) • p) w
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h2, Real.sq_sqrt h3, ← Real.exp_natCast_mul,
    ← Real.exp_natCast_mul]
  calc _ = Real.exp (-(2 * (l : ℝ))) * ambQ c (SL2.aSL (-(l : ℝ)) • p) w := by
        congr 2; push_cast; ring
    _ ≤ 2 * Real.exp (-(2 * (δ * l))) * ambQ c p w := h1
    _ ≤ 2 ^ 2 * Real.exp (-(2 * (δ * l))) * ambQ c p w := by
        gcongr; norm_num
    _ = _ := by congr 3; push_cast; ring

variable (S) in
/-- **Lemma 5.6 (Contraction on `y^⊥`), in the ambient harmonic norm** (tex 1853-1864), with the
kernel component in `K_all`.  Let `ν` satisfy the hypotheses of Theorem 1.10.  There are constants
`C, c, δ > 0` such that for all `j` and `l`, with `Z_j = a_{-j} Y`, `Y ∼ ν`:

1. outside mass `C e^{-cl}`, (5.3) holds: `e^{-l} ‖A(a_{-l}, Z_j)|_{y^⊥}‖ ≤ C e^{-δl}`, at every
   centre above `Z_j`;
2. for every `j`, almost surely (5.3) holds simultaneously for all sufficiently large `l`;
3. for `η > 0` there is one `L` such that for every `j` the inequalities (5.3) for all `l ≥ L` hold
   simultaneously outside mass `η`.

`Setting.lemma_5_6` is the same statement for the norm `harmQ`, with the kernel component in `K`. -/
theorem lemma_5_6_ambient {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    (c : S.KallCoord R) :
    ∃ C c' δ : ℝ, 0 < C ∧ 0 < c' ∧ 0 < δ ∧
      (∀ j l : ℕ, S.lawAt ν j {Z | ¬ S.YperpAmb c C δ l Z} ≤
        ENNReal.ofReal (C * Real.exp (-c' * l))) ∧
      (∀ j : ℕ, ∀ᵐ Z ∂(S.lawAt ν j), ∀ᶠ l : ℕ in atTop, S.YperpAmb c C δ l Z) ∧
      ∀ η : ℝ≥0∞, 0 < η → ∃ L : ℕ, ∀ j : ℕ,
        S.lawAt ν j {Z | ∃ l : ℕ, L ≤ l ∧ ¬ S.YperpAmb c C δ l Z} ≤ η := by
  have := S.coverFacts
  have := h.prob
  -- the contraction of the cocycle, uniformly over the earlier laws
  obtain ⟨δ, C₁, c', hδ, hc, hT⟩ : ∃ δ C₁ c' : ℝ, 0 < δ ∧ 0 < c' ∧ ∀ j l : ℕ,
      S.lawAt ν j {Z | Real.exp ((1 - δ) * l) <
        √(extNormSq 1 ((relFull c).M (SL2.aSL (-(l : ℝ))) Z))} ≤
          ENNReal.ofReal (C₁ * Real.exp (-c' * l)) := by
    by_cases hdr : 1 ≤ S.dimB + R
    swap
    · refine ⟨1, 1, 1, one_pos, one_pos, fun j l => ?_⟩
      have h0 : ∀ M : Matrix (Fin (S.I.G.V.N - 2 + R)) (Fin (S.I.G.V.N - 2 + R)) ℝ,
          extNormSq 1 M = 0 := by
        intro M
        have hd : S.I.G.V.N - 2 + R = 0 := by
          have : S.dimB = S.I.G.V.N - 2 := rfl
          omega
        refine le_antisymm (extNormSq_le_of_forall le_rfl fun P => ?_) (extNormSq_nonneg _)
        have : IsEmpty (Fin (S.I.G.V.N - 2 + R)) := by rw [hd]; infer_instance
        rw [zero_mul, gramDet, Matrix.det_unique]
        simp [Matrix.mul_apply]
      simp only [h0, Real.sqrt_zero, not_lt.2 (Real.exp_pos _).le, Set.ofPred_false, measure_empty]
      exact zero_le
    have hM := S.relRate_one_lt hdr
    set M₁ := RelCocycle.relRate S.Λ S.dimB R 1 with hM₁
    obtain ⟨ε, hεd⟩ : ∃ ε, ε = (1 - M₁) / 2 := ⟨_, rfl⟩
    have hε : 0 < ε := by rw [hεd]; linarith
    obtain ⟨C, c', hc', hb⟩ := S.lemma_5_5_full h c hdr hε
    refine ⟨ε, C, c', hε, hc', fun j l => (measure_mono fun Z hZ => ?_).trans (hb j l).2⟩
    by_contra hno
    rw [Set.mem_ofPred_eq, not_lt] at hno
    set E := extNormSq 1 ((relFull c).M (SL2.aSL (-(l : ℝ))) Z) with hE
    have hE0 : 0 ≤ E := extNormSq_nonneg _
    have hZ' : Real.exp ((1 - ε) * l) < √E := hZ
    have h0 : 0 < E := Real.sqrt_pos.1 ((Real.exp_pos _).trans hZ')
    have h2 := (abs_le.1 hno).2
    have h3 := (Real.lt_log_iff_exp_lt (Real.sqrt_pos.2 h0)).2 hZ'
    rw [Real.log_sqrt h0.le] at h3
    have h4 : ε * l + ε * l = (1 - M₁) * l := by rw [hεd]; ring
    linarith
  have hmain : ∀ j l : ℕ, S.lawAt ν j {Z | ¬ S.YperpAmb c (max C₁ 2) (min δ 1) l Z} ≤
      ENNReal.ofReal (max C₁ 2 * Real.exp (-c' * l)) := by
    intro j l
    refine (measure_mono_ae ?_).trans ((hT j l).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)))
    filter_upwards [(h.earlier j).ae_good] with Z hZ hbad
    by_contra hcon
    refine hbad ?_
    have h1 : √(extNormSq 1 ((relFull c).M (SL2.aSL (-(l : ℝ))) Z)) ≤
        Real.exp ((1 - δ) * l) := not_lt.1 hcon
    have h2 := yperpAmb_of_contraction c hZ (min_le_right δ 1)
      (h1.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by linarith [min_le_left δ 1]) (Nat.cast_nonneg l))))
    intro p hp w hw
    refine (h2 p hp w hw).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hC0 : (0 : ℝ) < max C₁ 2 := lt_max_of_lt_right two_pos
  have hgeo : Summable fun l : ℕ => max C₁ 2 * Real.exp (-c' * l) := by
    have h1 : Summable fun l : ℕ => Real.exp (-c') ^ l :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))
    refine (h1.mul_left (max C₁ 2)).congr fun l => ?_
    rw [← Real.exp_natCast_mul]
    ring_nf
  have htsum : ∑' l : ℕ, ENNReal.ofReal (max C₁ 2 * Real.exp (-c' * l)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity) hgeo]
    exact ENNReal.ofReal_ne_top
  refine ⟨max C₁ 2, c', min δ 1, hC0, hc, lt_min hδ one_pos, hmain, fun j => ?_, fun η hη => ?_⟩
  · filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top htsum
      (tsum_le_tsum (hmain j)))] with Z hZ
    filter_upwards [hZ] with l hl
    exact not_not.1 hl
  · obtain ⟨L, hL⟩ := ((ENNReal.tendsto_sum_nat_add _ htsum).eventually (ge_mem_nhds hη)).exists
    refine ⟨L, fun j => ?_⟩
    have hsub : {Z | ∃ l : ℕ, L ≤ l ∧ ¬ S.YperpAmb c (max C₁ 2) (min δ 1) l Z} ⊆
        ⋃ l : ℕ, {Z | ¬ S.YperpAmb c (max C₁ 2) (min δ 1) (l + L) Z} := by
      rintro Z ⟨l, hl, hZ⟩
      exact mem_iUnion.2 ⟨l - L, by rwa [mem_ofPred_eq, Nat.sub_add_cancel hl]⟩
    exact ((measure_mono hsub).trans (measure_iUnion_le _)).trans
      ((tsum_le_tsum fun l => hmain j (l + L)).trans hL)


end Setting

end Sat21
end RationalBilliards
