/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.CirclesAndSimplicity
import RationalBilliards.Sec12_Closing.RankPositive

/-!
# Theorem 1.11 for the growth of the Hodge norm

Paper v14, tex 488–505.  `theorem_1_11_of_class` states the simplicity of the spectrum through
exponents of tangent vectors in period charts (`KZ.SimpleSpectrum`) and does not say that the number
of exponents is the dimension of the balanced space `𝒱_a`.  Here:

* `sum_mult`: the multiplicities of a spectrum add up to `dim 𝒱_a`;
* **`theorem_1_11_hodge`**: there are `2 n + 2 = dim 𝒱_a` numbers `1 = χ_0 > … > χ_{2n+1} = -1`,
  symmetric, such that for almost every point and *every* nonzero class of `𝒱_a` the Hodge norm
  grows along the Teichmüller geodesic at one of the rates `χ_i`;
* `exists_hodge_spectrum`: the marked cover and the section exist for every ergodic affine measure;
* `theorem_1_11_measure`: Theorem 1.11 without a choice of surfaces;
* **`theorem_1_11_stratum`**: Theorem 1.11 for an affine measure `ν` of the stratum itself, ergodic
  there (tex 752–756): it is the image of an ergodic affine measure of the level cover, and the
  spectrum of every such measure is simple.

No `sorry`, no axiom of its own (cited: `Fi17.no_zero_exponents`, `EFW18.hull_balanced`).
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat20

open Dynamics Moduli Thm18 Sat19Com Ruelle79

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- **the multiplicities of a spectrum add up to `dim 𝒱_a`** -/
theorem sum_mult (C : CovDat (mkData 𝔐) μ)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (hH : C.StarFlat)
    (Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) :
    ∑ i, Sp.k i = 2 + ((C.geom hH.ask hμ).G.V.N - 2) := by
  classical
  have hprob := hμ.isProbabilityMeasure
  set C₀ := C.geom hH.ask hμ
  have hprop : Sat7.ProperMod C₀.G.toCover := C.properMod hH.ask hμ
  have hRS : L57R.RowSplit C₀.G.toCover := C₀.per.rowSplit
  let H := Sat7.hodgeFramesProper C₀.G.toCover hprop hRS Sp
  let τ : unitAreaLocus A ≃ᵐ unitAreaLocus A := MeasurableEquiv.smul (SL2.aSL 1)
  have hτ : MeasurePreserving τ μ μ :=
    ⟨τ.measurable, Thm18.hinvR_of_affine (g := g) (κ := κ) μ hμ _⟩
  obtain ⟨D⟩ := Sat19Met.met (unitAreaLocus A) μ τ hτ H.n H.T H.measurable_T H.det_T
    (integrable_logPlusNorm H.measurable_T H.bound)
    (integrable_logPlusNorm (measurable_inv_comp H.measurable_T) H.bound_inv)
  have hne : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
  have hΔ : ∀ᵐ x ∂μ, x ∈ D.Δ := by rw [ae_iff]; exact D.null_compl
  obtain ⟨x, hx, h1, h2⟩ := (hΔ.and (KZ.match_ae hμ Sp H D)).exists
  have h3 := D.sum_finrank_W hx
  choose r hr hl hk using h1
  have h4 : ∑ i, Sp.k i = ∑ r ∈ Finset.range (D.s x), Module.finrank ℝ (D.W x r) := by
    refine Finset.sum_bij (fun i _ => r i) (fun i _ => Finset.mem_range.2 (hr i))
      (fun i _ j _ hij => Sp.χ_anti.injective (by rw [← hl i, ← hl j, hij])) (fun q hq => ?_)
      (fun i _ => (hk i).symm)
    obtain ⟨i, hi⟩ := h2 q (Finset.mem_range.1 hq)
    exact ⟨i, Finset.mem_univ _, D.lam_injOn hx (hr i) (Finset.mem_range.1 hq) (by rw [hl, hi])⟩
  rw [h4, h3]; rfl

/-- any two spectra of the measure have the same exponents -/
theorem spectrum_unique (C : CovDat (mkData 𝔐) μ)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (hH : C.StarFlat)
    (S S' : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) (i : Fin S.p) : ∃ j, S'.χ j = S.χ i := by
  classical
  have hprob := hμ.isProbabilityMeasure
  set C₀ := C.geom hH.ask hμ
  have hprop : Sat7.ProperMod C₀.G.toCover := C.properMod hH.ask hμ
  have hRS : L57R.RowSplit C₀.G.toCover := C₀.per.rowSplit
  let H := Sat7.hodgeFramesProper C₀.G.toCover hprop hRS S
  let H' := Sat7.hodgeFramesProper C₀.G.toCover hprop hRS S'
  let τ : unitAreaLocus A ≃ᵐ unitAreaLocus A := MeasurableEquiv.smul (SL2.aSL 1)
  have hτ : MeasurePreserving τ μ μ :=
    ⟨τ.measurable, Thm18.hinvR_of_affine (g := g) (κ := κ) μ hμ _⟩
  obtain ⟨D⟩ := Sat19Met.met (unitAreaLocus A) μ τ hτ H.n H.T H.measurable_T H.det_T
    (integrable_logPlusNorm H.measurable_T H.bound)
    (integrable_logPlusNorm (measurable_inv_comp H.measurable_T) H.bound_inv)
  let D' : METData μ τ H'.T := D
  have hne : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨x, h, h'⟩ := ((KZ.match_ae hμ S H D).and (KZ.match_ae hμ S' H' D')).exists
  obtain ⟨r, hr, hl, -⟩ := h.1 i
  obtain ⟨j, hj⟩ := h'.2 r hr
  exact ⟨j, hj.trans hl⟩

/-- a simple spectrum is a spectrum with all multiplicities one -/
theorem exists_spectrum_one (h : KZ.SimpleSpectrum (g := g) (m := m) (κ := κ) A μ) :
    ∃ (n : ℕ) (S : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) (e : S.p = 2 * n + 2),
      (∀ i, S.k i = 1) ∧ S.χ ⟨0, by omega⟩ = 1 ∧ ∀ i, S.χ (Fin.rev i) = -S.χ i := by
  classical
  obtain ⟨n, χ, h1, h2, h3, h4⟩ := h
  let P : unitAreaLocus A → OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)) →
      Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) →
      (Fin (2 * n + 3) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)) → Prop := fun x e V F =>
    KZ.IsTangentSpace A μ.support e (x : X) V ∧
      F 0 = V ⊓ KZ.relDirections A e (x : X) ∧ F (Fin.last _) = V ∧ Monotone F ∧
      (∀ j, Module.finrank ℝ (F j) = Module.finrank ℝ (F 0) + (j : ℕ)) ∧
      ∀ (j : Fin (2 * n + 2)) (v : Fin (abelianPeriodDim g m) → ℝ),
        v ∈ F j.succ → v ∉ F j.castSucc → KZ.HasForwardExponent A e (x : X) v (χ (Fin.rev j))
  let V : unitAreaLocus A → OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)) → _ :=
    fun x e => if h : ∃ V F, P x e V F then h.choose else ⊥
  let F : unitAreaLocus A → OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)) → _ :=
    fun x e => if h : ∃ V F, P x e V F then h.choose_spec.choose else fun _ => ⊥
  refine ⟨n, { p := 2 * n + 2, χ := χ, k := fun _ => 1, V := V, E := F, χ_anti := h1
               k_pos := fun _ => le_rfl, filtration := ?_ }, rfl, fun _ => rfl, h2, h3⟩
  filter_upwards [h4] with x hx e he hxe
  have h := hx e he hxe
  have key : P x e (V x e) (F x e) := by
    have e1 : V x e = Exists.choose h := by simp only [V]; exact dite_eq_left h
    have e2 : F x e = (Exists.choose_spec h).choose := by simp only [F]; exact dite_eq_left h
    rw [e1, e2]; exact (Exists.choose_spec h).choose_spec
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key
  exact ⟨k1, k2, k3, k4, fun j => by
    rw [k5 j.succ, k5 j.castSucc, Fin.val_succ, Fin.val_castSucc, add_assoc], k6⟩

/-- **Theorem 1.11 for the Hodge norm** (tex 488–505): `C.mc` is the marked cover of the support of
`μ`, `σ` a measurable section, `Sat19St.nq C p a` the Hodge norm of the class `a ∈ 𝒱_a` at the
marked surface `p`; `C.mc.V₀.N = dim 𝒱_a ≥ 2` -/
theorem theorem_1_11_hodge (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (C : CovDat (mkData 𝔐) μ)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    {σ : unitAreaLocus A → C.mc.Mt} (hσ : Measurable σ)
    (hσ' : ∀ x ∈ μ.support, C.mc.pr (σ x) = x) :
    ∃ (n : ℕ) (χ : Fin (2 * n + 2) → ℝ), 2 * n + 2 = C.mc.V₀.N ∧ StrictAnti χ ∧
      χ 0 = 1 ∧ (∀ i, χ (Fin.rev i) = -χ i) ∧ ∀ᵐ x ∂μ, ∀ a : Fin C.mc.V₀.N → ℝ, a ≠ 0 →
        ∃ i, Tendsto (fun k : ℕ => Real.log (Sat19St.nq C (SL2.aSL k • σ x) a) / k) atTop
          (𝓝 (χ i)) := by
  have hH := Sat19St.star_flat C hg hκ hμ herg
  obtain ⟨n, S, e, hk, h0, hs⟩ := exists_spectrum_one (theorem_1_11_of_class hg hκ 𝔐 hμ herg)
  obtain ⟨Sp, hSp⟩ := Sat19St.exists_spec C hμ herg hσ hσ'
  have hsum := sum_mult C hμ hH S
  simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  have hN : 2 ≤ C.mc.V₀.N :=
    Thm18.Cover.two_le_N (C.geom hH.ask hμ).G.toCover (C.mc.neMt.some)
  refine ⟨n, fun i => S.χ (Fin.cast e.symm i), (e ▸ hsum : _ = 2 + (C.mc.V₀.N - 2)).trans
    (by omega), fun i j hij => S.χ_anti hij, h0,
    fun i => ?_, ?_⟩
  · rw [← hs]; exact congrArg S.χ (Fin.ext (by simp [Fin.val_rev, e]))
  · filter_upwards [hSp] with x hx a ha
    obtain ⟨i, hi⟩ := hx a ha
    obtain ⟨j, hj⟩ := spectrum_unique C hμ hH Sp S i
    refine ⟨Fin.cast e j, ?_⟩
    have : S.χ (Fin.cast e.symm (Fin.cast e j)) = Sp.χ i := hj
    rw [this]; exact hi

/-- **Theorem 1.11 for the Hodge norm, all objects constructed**: for every ergodic affine measure
there are a marked cover with its Hodge data and a section as in `theorem_1_11_hodge` -/
theorem exists_hodge_spectrum (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) :
    ∃ (C : CovDat (mkData 𝔐) μ) (σ : unitAreaLocus A → C.mc.Mt), Measurable σ ∧
      (∀ x ∈ μ.support, C.mc.pr (σ x) = x) ∧
      ∃ (n : ℕ) (χ : Fin (2 * n + 2) → ℝ), 2 * n + 2 = C.mc.V₀.N ∧ StrictAnti χ ∧
        χ 0 = 1 ∧ (∀ i, χ (Fin.rev i) = -χ i) ∧ ∀ᵐ x ∂μ, ∀ a : Fin C.mc.V₀.N → ℝ, a ≠ 0 →
          ∃ i, Tendsto (fun k : ℕ => Real.log (Sat19St.nq C (SL2.aSL k • σ x) a) / k) atTop
            (𝓝 (χ i)) := by
  have hprob := hμ.isProbabilityMeasure
  obtain ⟨x₀, hsupp⟩ := exists_dense_orbit μ
  obtain ⟨C⟩ := exists_covDat (mkData 𝔐) hμ x₀ hsupp
  obtain ⟨σ, h1, h2⟩ := Sat19St.exists_sg C.mc
  exact ⟨C, σ, h1, h2, theorem_1_11_hodge hg hκ C hμ herg h1 h2⟩

/-- **Theorem 1.11** for every ergodic affine measure: no choice of surfaces is needed -/
theorem theorem_1_11_measure (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) :
    KZ.SimpleSpectrum (g := g) (m := m) (κ := κ) A μ :=
  let ⟨𝔐⟩ := SurfaceModel.nonempty g κ A
  theorem_1_11_of_class hg hκ 𝔐 hμ herg

/-- **Theorem 1.11 for the affine measures of the stratum itself** -/
theorem theorem_1_11_stratum (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    {ν : Measure 𝔐.Stratum} (hν : 𝔐.IsAffineMeasure ν) :
    (∃ μ : Measure (unitAreaLocus A), IsAffineInvariantMeasure (abelianPeriodDim g m) A μ ∧
      ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ ∧ μ.map 𝔐.proj = ν) ∧
    ∀ μ : Measure (unitAreaLocus A), IsAffineInvariantMeasure (abelianPeriodDim g m) A μ →
      ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ → μ.map 𝔐.proj = ν →
        KZ.SimpleSpectrum (g := g) (m := m) (κ := κ) A μ :=
  ⟨hν.affine, fun _ hμ herg _ => theorem_1_11_measure hg hκ hμ herg⟩

end Sat20
end RationalBilliards
