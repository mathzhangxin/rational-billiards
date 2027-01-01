/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.HodgeNormDeck

/-!
# The second variation vanishes almost everywhere

The increments of `ph = log det` of the Hodge norm on `𝒱_a` are deck invariant, bounded along
bounded times, and have integral `0` over the four directions of `det_low`, because the affine
measure is invariant.  The lower bound `det_low` then gives:

* **`ae_flat`**: over `μ`-almost every point, for every class `v ∈ 𝒱_a`, the harmonic component
  `Kk v` of the conjugate form and its star `i Kk v` have classes in `𝒱_a`.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat19St

open Dynamics Moduli Thm18 Sat11Top Sec13 Sat13 Cx TauCeti.RiemannSurface Sat19Com Sat17

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}

variable {μ : Measure (unitAreaLocus A)} (C : CovDat (mkData 𝔐) μ)

lemma Kk_add (p : C.mc.Mt) (u w : Wd g m) : Kk C p (u + w) = Kk C p u + Kk C p w := by
  simp only [Kk, map_add, pE]; abel

lemma Kk_smul (p : C.mc.Mt) (r : ℝ) (w : Wd g m) : Kk C p (r • w) = r • Kk C p w := by
  simp only [Kk, map_smul, pE, smul_add, smul_sub]

/-- `Kk` as a linear map -/
noncomputable def KkL (p : C.mc.Mt) : Wd g m →ₗ[ℝ] Lp ℂ 2 (nu C p) where
  toFun := Kk C p
  map_add' := Kk_add C p
  map_smul' := Kk_smul C p

/-- `K 𝒱_a ⊆ 𝒱_a` and `∗ K 𝒱_a ⊆ 𝒱_a` at `p` -/
def Flt (p : C.mc.Mt) : Prop := ∀ a, (∃ b, Kk C p (Va C a) = FL C p (Va C b)) ∧
  ∃ b, iL (nu C p) (Kk C p (Va C a)) = FL C p (Va C b)

/-- the sum of the increments in the four directions -/
noncomputable def dl (t : ℝ) (p : C.mc.Mt) : ℝ :=
  ph C (SL2.aSL t • p) + ph C (SL2.aSL (-t) • p) + ph C (SL2.aSL t • r₀ • p) +
    ph C (SL2.aSL (-t) • r₀ • p) - 4 * ph C p

/-- small second variation along a sequence of times: no defect -/
theorem flt_of_tendsto (p : C.mc.Mt) {t : ℕ → ℝ} (ht : ∀ n, 0 < t n)
    (ht0 : Tendsto t atTop (𝓝 0))
    (h : Tendsto (fun n => dl C (t n) p / t n ^ 2 + cN C.mc.V₀.N * t n) atTop (𝓝 0)) :
    Flt C p := by
  obtain ⟨M, hM, hu⟩ := ex_basis C p
  have hb : ∀ k, 0 ≤ bes C p M k := fun k => by rw [bes_eq C p hM]; positivity
  have h1 : 4 * ∑ i, (bes C p M (Kk C p (Va C (Mᵀ i))) +
      bes C p M (iL (nu C p) (Kk C p (Va C (Mᵀ i))))) ≤ 0 := by
    refine ge_of_tendsto h ?_
    have e1 : ∀ᶠ n in atTop, t n < 1 / 2 := ht0.eventually (gt_mem_nhds (by norm_num))
    have e2 : ∀ᶠ n in atTop, C.mc.V₀.N * (36 * t n) < 1 / 2 := by
      have : Tendsto (fun n => C.mc.V₀.N * (36 * t n)) atTop (𝓝 (C.mc.V₀.N * (36 * 0))) :=
        (ht0.const_mul _).const_mul _
      rw [mul_zero, mul_zero] at this
      exact this.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [e1, e2] with n h1 h2
    have hp := ht n
    have ha : |t n| = t n := abs_of_pos hp
    have h3 := det_low C p hM hu (t := t n) (by rw [ha]; exact h1.le) (by rw [ha]; exact h2.le)
    rw [ha] at h3
    have h4 : (dl C (t n) p / t n ^ 2 + cN C.mc.V₀.N * t n) =
        (dl C (t n) p + cN C.mc.V₀.N * t n ^ 3) / t n ^ 2 := by
      field_simp
    rw [h4, le_div_iff₀ (by positivity)]
    unfold dl
    linarith
  have h2 : ∀ i, bes C p M (Kk C p (Va C (Mᵀ i))) ≤ 0 ∧
      bes C p M (iL (nu C p) (Kk C p (Va C (Mᵀ i)))) ≤ 0 := fun i => by
    have h3 := Finset.single_le_sum (f := fun i => bes C p M (Kk C p (Va C (Mᵀ i))) +
      bes C p M (iL (nu C p) (Kk C p (Va C (Mᵀ i))))) (fun i _ => add_nonneg (hb _) (hb _))
      (Finset.mem_univ i)
    have h4 := hb (Kk C p (Va C (Mᵀ i)))
    have h5 := hb (iL (nu C p) (Kk C p (Va C (Mᵀ i))))
    beta_reduce at h3
    constructor <;> linarith
  let R := LinearMap.range (FL C p ∘ₗ Va C)
  have key : ∀ (f : Wd g m →ₗ[ℝ] Lp ℂ 2 (nu C p)), (∀ i, ∃ b, f (Va C (Mᵀ i)) = FL C p (Va C b)) →
      ∀ a, ∃ b, f (Va C a) = FL C p (Va C b) := fun f hf a => by
    have h3 : a = ∑ i, (M⁻¹ *ᵥ a) i • Mᵀ i := by
      have h4 : M *ᵥ (M⁻¹ *ᵥ a) = a := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
      conv_lhs => rw [← h4]
      rw [Matrix.mulVec_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext k; simp [Matrix.transpose_apply, mul_comm]
    have h5 : f (Va C a) ∈ R := by
      rw [h3, map_sum, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul, map_smul]
      obtain ⟨b, hb⟩ := hf i
      exact Submodule.smul_mem _ _ ⟨b, hb.symm⟩
    obtain ⟨b, hb⟩ := h5
    exact ⟨b, hb.symm⟩
  intro a
  exact ⟨key (KkL C p) (fun i => bes_zero C p hM (h2 i).1) a,
    key (iL (nu C p) ∘ₗ KkL C p) (fun i => bes_zero C p hM (h2 i).2) a⟩

/-- the rotation by `π/4` does not change `ph` -/
lemma ph_r0 (p : C.mc.Mt) : ph C (r₀ • p) = ph C p := by
  have h : Gm C (r₀ • p) = Gm C p := by
    ext i j
    exact inner_of_norm (f := FL C p ∘ₗ Va C) (f' := FL C (r₀ • p) ∘ₗ Va C) (G := LinearMap.id)
      (fun w => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
        (rot_norm C (Real.pi / 4) p (Va C w))) _ _
  unfold ph; rw [h]

/-- the increments along short times are bounded below -/
lemma ph_low : ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : ℝ) (p : C.mc.Mt), |t| ≤ 1 / 2 →
    C.mc.V₀.N * (36 * |t|) ≤ 1 / 2 → -B ≤ ph C (SL2.aSL t • p) - ph C p := by
  refine ⟨C.mc.V₀.N + C.mc.V₀.N ^ 2 +
    (1292 * C.mc.V₀.N ^ 2 + 2 * C.mc.V₀.N * (36 * C.mc.V₀.N) ^ 3), by positivity,
    fun t p ht hN => ?_⟩
  obtain ⟨M, hM, hu⟩ := ex_basis C p
  have hc : ∀ x, ‖cL (nu C p) x‖ ≤ ‖x‖ := fun x =>
    abs_le_of_sq_le_sq' (cj.norm_c x).le (norm_nonneg _) |>.2
  have h := det_one C cj hc ht (first1 C ht p) hM hu hN
  refine le_trans ?_ h
  have h1 : -(C.mc.V₀.N : ℝ) ≤ ∑ i, (‖FL C (SL2.aSL t • p) (Va C (Mᵀ i))‖ ^ 2 - 1) := by
    calc -(C.mc.V₀.N : ℝ) = ∑ _i : Fin C.mc.V₀.N, (-1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        linarith [sq_nonneg ‖FL C (SL2.aSL t • p) (Va C (Mᵀ i))‖]
  have ht0 := abs_nonneg t
  have h2 : t ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith
  have h3 : |t| ^ 3 ≤ 1 := pow_le_one₀ ht0 (by linarith)
  have h4 : ∑ i, ∑ j, inner ℝ (cL (nu C p) (FL C p (Va C (Mᵀ i)))) (FL C p (Va C (Mᵀ j))) ^ 2 ≤
      (C.mc.V₀.N : ℝ) ^ 2 := by
    calc _ ≤ ∑ _i : Fin C.mc.V₀.N, ∑ _j : Fin C.mc.V₀.N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            have h5 := abs_real_inner_le_norm (cL (nu C p) (FL C p (Va C (Mᵀ i))))
              (FL C p (Va C (Mᵀ j)))
            have h6 := hc (FL C p (Va C (Mᵀ i)))
            have h7 : ‖FL C p (Va C (Mᵀ i))‖ = 1 := hM.1 i
            have h8 : ‖FL C p (Va C (Mᵀ j))‖ = 1 := hM.1 j
            rw [h7] at h6; rw [h8, mul_one] at h5
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h5.trans h6)
      _ = _ := by simp [sq]
  have h5 : 0 ≤ ∑ i, ∑ j,
      inner ℝ (cL (nu C p) (FL C p (Va C (Mᵀ i)))) (FL C p (Va C (Mᵀ j))) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h6 : 2 * t ^ 2 * ∑ i, ∑ j,
      inner ℝ (cL (nu C p) (FL C p (Va C (Mᵀ i)))) (FL C p (Va C (Mᵀ j))) ^ 2 ≤
        (C.mc.V₀.N : ℝ) ^ 2 := by
    nlinarith [sq_nonneg t]
  have h7 : (1292 * (C.mc.V₀.N : ℝ) ^ 2 + 2 * C.mc.V₀.N * (36 * C.mc.V₀.N) ^ 3) * |t| ^ 3 ≤
      1292 * (C.mc.V₀.N : ℝ) ^ 2 + 2 * C.mc.V₀.N * (36 * C.mc.V₀.N) ^ 3 :=
    mul_le_of_le_one_right (by positivity) h3
  linarith

/-- **the four increments of a function that is deck invariant up to constants have integral `0`**
for the invariant measure -/
theorem incr_abs (G : MarkedCover (g := g) (κ := κ) μ)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) {φ : G.Mt → ℝ}
    (hφ : Continuous φ) (hd : ∀ γ : G.Γ, ∃ c : ℝ, ∀ p, φ (γ • p) = φ p + c) (r : SL(2, ℝ))
    (hr : ∀ p, φ (r • p) = φ p) {B t₀ : ℝ}
    (hB : ∀ (s : ℝ) (p : G.Mt), |s| ≤ t₀ → -B ≤ φ (SL2.aSL s • p) - φ p)
    {σ : unitAreaLocus A → G.Mt} (hσ : Measurable σ) (hσ' : ∀ x ∈ μ.support, G.pr (σ x) = x)
    {t : ℝ} (ht : |t| ≤ t₀) :
    Integrable (fun x => φ (SL2.aSL t • σ x) + φ (SL2.aSL (-t) • σ x) + φ (SL2.aSL t • r • σ x) +
      φ (SL2.aSL (-t) • r • σ x) - 4 * φ (σ x)) μ ∧
    ∫ x, (φ (SL2.aSL t • σ x) + φ (SL2.aSL (-t) • σ x) + φ (SL2.aSL t • r • σ x) +
      φ (SL2.aSL (-t) • r • σ x) - 4 * φ (σ x)) ∂μ = 0 := by
  have hprob := hμ.isProbabilityMeasure
  have ht' : |-t| ≤ t₀ := by rwa [abs_neg]
  have hact : ∀ h : SL(2, ℝ), Continuous fun p : G.Mt => h • p := fun h =>
    G.act_cont.comp (continuous_const.prodMk continuous_id)
  let F : ℝ → unitAreaLocus A → ℝ := fun s x => φ (SL2.aSL s • σ x) - φ (σ x)
  have hFm : ∀ s, Measurable (F s) := fun s =>
    ((hφ.comp (hact _)).measurable.comp hσ).sub (hφ.measurable.comp hσ)
  have hFb : ∀ s, |s| ≤ t₀ → ∀ x, |F s x| ≤ B := by
    intro s hs x
    have h1 := hB s (σ x) hs
    have h2 := hB (-s) (SL2.aSL s • σ x) (by rwa [abs_neg])
    rw [smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul] at h2
    exact abs_le.2 ⟨h1, by simp only [F]; linarith⟩
  have hFi : ∀ s, |s| ≤ t₀ → Integrable (F s) μ := fun s hs =>
    Integrable.of_bound (hFm s).aestronglyMeasurable B
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hFb s hs x)
  have hlift : ∀ x, Sat19Br.Sng G x → ∀ p, G.pr p = x → ∀ h : SL(2, ℝ),
      φ (h • p) - φ p = φ (h • σ x) - φ (σ x) := by
    intro x hx p hp h
    obtain ⟨γ, hγ⟩ := hx.fib (hσ' x hx.1) hp
    obtain ⟨c, hc⟩ := hd γ
    rw [← hγ, ← G.deck_comm, hc, hc]; ring
  have hinv : ∀ h : SL(2, ℝ), MeasurePreserving (MeasurableEquiv.smul h) μ μ := fun h =>
    ⟨(MeasurableEquiv.smul h).measurable, hinvR_of_affine (g := g) (κ := κ) μ hμ _⟩
  have hsng := Sat19Br.ae_sng G hμ
  have i1 : ∫ x, F (-t) x ∂μ = -∫ x, F t x ∂μ := by
    rw [← (hinv (SL2.aSL t)).integral_comp' (F (-t)), ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hsng] with x hx
    have h1 := hlift _ (hx.smul (SL2.aSL t)) (SL2.aSL t • σ x)
      (by rw [G.pr_smul, hσ' x hx.1]) (SL2.aSL (-t))
    rw [smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul] at h1
    show F (-t) (SL2.aSL t • x) = -(F t x)
    simp only [F]
    rw [← h1]; ring
  have i2 : ∀ s, (fun x => φ (SL2.aSL s • r • σ x) - φ (σ x)) =ᵐ[μ]
      fun x => F s (MeasurableEquiv.smul r x) := fun s => by
    filter_upwards [hsng] with x hx
    have h1 := hlift _ (hx.smul r) (r • σ x) (by rw [G.pr_smul, hσ' x hx.1]) (SL2.aSL s)
    show _ = F s (r • x)
    simp only [F]
    rw [← h1, hr]
  have i3 : ∀ s, |s| ≤ t₀ → Integrable (fun x => F s (MeasurableEquiv.smul r x)) μ ∧
      ∫ x, F s (MeasurableEquiv.smul r x) ∂μ = ∫ x, F s x ∂μ := fun s hs =>
    ⟨(hinv r).integrable_comp_of_integrable (hFi s hs), (hinv r).integral_comp' (F s)⟩
  have e : (fun x => φ (SL2.aSL t • σ x) + φ (SL2.aSL (-t) • σ x) + φ (SL2.aSL t • r • σ x) +
      φ (SL2.aSL (-t) • r • σ x) - 4 * φ (σ x)) =ᵐ[μ] fun x => F t x + F (-t) x +
        (F t (MeasurableEquiv.smul r x) + F (-t) (MeasurableEquiv.smul r x)) := by
    filter_upwards [i2 t, i2 (-t)] with x h1 h2
    rw [← h1, ← h2]
    simp only [F]; ring
  have j1 := (hFi t ht).add (hFi (-t) ht')
  have j2 := (i3 t ht).1.add (i3 (-t) ht').1
  refine ⟨(integrable_congr e).2 (j1.add j2), ?_⟩
  rw [integral_congr_ae e]
  have e1 := integral_add j1 j2
  have e2 := integral_add (hFi t ht) (hFi (-t) ht')
  have e3 := integral_add (i3 t ht).1 (i3 (-t) ht').1
  simp only [Pi.add_apply] at e1 e2 e3
  rw [e1, e2, e3, (i3 t ht).2, (i3 (-t) ht').2, i1]
  ring

/-- the second variation of `ph` has integral `0` for short times -/
theorem ph_incr (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    {σ : unitAreaLocus A → C.mc.Mt} (hσ : Measurable σ)
    (hσ' : ∀ x ∈ μ.support, C.mc.pr (σ x) = x) :
    ∃ t₀ > 0, ∀ t, |t| ≤ t₀ → Integrable (fun x => dl C t (σ x)) μ ∧
      ∫ x, dl C t (σ x) ∂μ = 0 := by
  obtain ⟨B, hB, hB'⟩ := ph_low C
  refine ⟨1 / (2 * (36 * (C.mc.V₀.N + 1))), by positivity, fun t ht => ?_⟩
  have hNN : (0 : ℝ) ≤ C.mc.V₀.N := Nat.cast_nonneg _
  have c1 : ∀ s, |s| ≤ 1 / (2 * (36 * ((C.mc.V₀.N : ℝ) + 1))) → |s| ≤ 1 / 2 ∧
      C.mc.V₀.N * (36 * |s|) ≤ 1 / 2 := fun s hs => by
    rw [le_div_iff₀ (by positivity)] at hs
    have := abs_nonneg s
    constructor <;> nlinarith
  exact incr_abs C.mc hμ (ph_cont C) (ph_deck C) r₀ (ph_r0 C)
    (fun s p hs => hB' s p (c1 s hs).1 (c1 s hs).2) hσ hσ' ht

/-- **over almost every point `K 𝒱_a ⊆ 𝒱_a` and `∗ K 𝒱_a ⊆ 𝒱_a`** -/
theorem ae_flat (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) :
    ∀ᵐ x ∂μ, ∀ p, C.mc.pr p = x → Flt C p := by
  have hprob := hμ.isProbabilityMeasure
  obtain ⟨σ, hσ, hσ'⟩ := exists_sg C.mc
  obtain ⟨t₀, ht₀, h0⟩ := ph_incr C hμ hσ hσ'
  have hNN : (0 : ℝ) ≤ C.mc.V₀.N := Nat.cast_nonneg _
  have hcN : 0 ≤ cN C.mc.V₀.N := by unfold cN; positivity
  set t₁ := min t₀ (1 / (2 * (36 * ((C.mc.V₀.N : ℝ) + 1)))) with ht₁
  have ht1 : 0 < t₁ := lt_min ht₀ (by positivity)
  let t : ℕ → ℝ := fun n => t₁ * (1 / 2) ^ n
  have htp : ∀ n, 0 < t n := fun n => by positivity
  have htle : ∀ n, t n ≤ t₁ := fun n =>
    mul_le_of_le_one_right ht1.le (pow_le_one₀ (by norm_num) (by norm_num))
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul t₁
    rwa [mul_zero] at this
  let f : ℕ → unitAreaLocus A → ℝ := fun n x => dl C (t n) (σ x) / t n ^ 2 + cN C.mc.V₀.N * t n
  have hfn : ∀ n x, 0 ≤ f n x := fun n x => by
    obtain ⟨M, hM, hu⟩ := ex_basis C (σ x)
    have ha : |t n| = t n := abs_of_pos (htp n)
    have h1 : t n ≤ 1 / (2 * (36 * ((C.mc.V₀.N : ℝ) + 1))) := (htle n).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have hp := htp n
    have h3 := det_low C (σ x) hM hu (t := t n) (by rw [ha]; nlinarith) (by rw [ha]; nlinarith)
    rw [ha] at h3
    have hb : ∀ k, 0 ≤ bes C (σ x) M k := fun k => by rw [bes_eq C (σ x) hM]; positivity
    have h5 : 0 ≤ ∑ i, (bes C (σ x) M (Kk C (σ x) (Va C (Mᵀ i))) +
      bes C (σ x) M (iL (nu C (σ x)) (Kk C (σ x) (Va C (Mᵀ i))))) :=
      Finset.sum_nonneg fun i _ => add_nonneg (hb _) (hb _)
    have h4 : f n x = (dl C (t n) (σ x) + cN C.mc.V₀.N * t n ^ 3) / t n ^ 2 := by
      simp only [f]; field_simp
    rw [h4]
    refine div_nonneg ?_ (by positivity)
    have h6 : 0 ≤ 4 * t n ^ 2 * ∑ i, (bes C (σ x) M (Kk C (σ x) (Va C (Mᵀ i))) +
      bes C (σ x) M (iL (nu C (σ x)) (Kk C (σ x) (Va C (Mᵀ i))))) := by positivity
    unfold dl
    linarith
  have hin : ∀ n, Integrable (f n) μ ∧ ∫ x, f n x ∂μ = cN C.mc.V₀.N * t n := fun n => by
    obtain ⟨h1, h2⟩ := h0 (t n) (by
      rw [abs_of_pos (htp n)]; exact (htle n).trans (min_le_left _ _))
    refine ⟨(h1.div_const _).add (integrable_const _), ?_⟩
    have h3 := integral_add (h1.div_const (t n ^ 2)) (integrable_const (cN C.mc.V₀.N * t n) (μ :=
        μ))
    refine h3.trans ?_
    rw [integral_div, h2, zero_div, zero_add, integral_const]; simp
  have hs : ∫⁻ x, ∑' n, ENNReal.ofReal (f n x) ∂μ ≠ ∞ := by
    rw [lintegral_tsum fun n => (hin n).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    have h1 : ∀ n, ∫⁻ x, ENNReal.ofReal (f n x) ∂μ = ENNReal.ofReal (cN C.mc.V₀.N * t n) :=
        fun n => by
      rw [← (hin n).2, ofReal_integral_eq_lintegral_ofReal (hin n).1
        (Eventually.of_forall fun x => hfn n x)]
    simp only [h1]
    have h2 : Summable fun n => cN C.mc.V₀.N * t n :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        t₁).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hcN (htp n).le) h2]
    exact ENNReal.ofReal_ne_top
  have hae := ae_lt_top' (AEMeasurable.tsum fun n =>
    (hin n).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal) hs
  filter_upwards [hae, Sat19Br.ae_sng C.mc hμ] with x hx hsx p hp
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have h2 : Tendsto (fun n => f n x) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    refine this.congr fun n => ?_
    exact ENNReal.toReal_ofReal (hfn n x)
  refine flt_of_tendsto C p htp ht0 (h2.congr fun n => ?_)
  obtain ⟨γ, hγ⟩ := hsx.fib (hσ' x hsx.1) hp
  obtain ⟨c, hc⟩ := ph_deck C γ
  have h3 : dl C (t n) p = dl C (t n) (σ x) := by
    unfold dl
    rw [← hγ, ← C.mc.deck_comm, ← C.mc.deck_comm, ← C.mc.deck_comm, ← C.mc.deck_comm,
      ← C.mc.deck_comm, hc, hc, hc, hc, hc]
    ring
  simp only [f]; rw [h3]

end Sat19St
end RationalBilliards
