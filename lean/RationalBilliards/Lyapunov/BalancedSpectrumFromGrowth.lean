/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.OseledetsAE

/-!
# The spectrum of the cocycle on `B` from the growth rates

`bSpectrum_of_rates`: the exponents on `B` are simple, because a repeated exponent would make two
consecutive increments of the rates `Λ_l` equal; `ext_growth_eq`: the growth of the exterior norms
at a regular point. Paper: tex 787–795.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat6

open OseledetsAE Ruelle79

/-- **Growth of the exterior norms at a regular point**: if the columns of `E` have rates `a_i` and
`σ` selects `k` columns of largest rates, a limit of `(1/2n) log ‖⋀^k A_n‖²` is `∑_j a_{σ j}`. -/
theorem ext_growth_eq {m k : ℕ} (A : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (hdet : ∀ n, |(A n).det| = 1) (E : Matrix (Fin m) (Fin m) ℝ) (hE : E.det ≠ 0)
    (a : Fin m → ℝ)
    (hrate : ∀ i, Tendsto (fun n : ℕ => Real.log (Ruelle79.eucl (A n *ᵥ fun r => E r i)) / n) atTop
      (𝓝 (a i)))
    (hsum : ∑ i, a i ≤ 0) (σ : Fin k → Fin m) (hσ : Function.Injective σ) (θ : ℝ)
    (htop : ∀ j, θ ≤ a (σ j)) (hbot : ∀ i, i ∉ Set.range σ → a i ≤ θ) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => Real.log (extNormSq k (A n)) / (2 * n)) atTop (𝓝 L)) :
    L = ∑ j, a (σ j) := by
  classical
  have hEu : IsUnit E.det := isUnit_iff_ne_zero.2 hE
  set F : Matrix (Fin m) (Fin k) ℝ := E.submatrix id σ with hF
  have hblock : (E⁻¹ * F).submatrix σ id = 1 := by
    have h1 : E⁻¹ * F = (1 : Matrix (Fin m) (Fin m) ℝ).submatrix id σ := by
      rw [← Matrix.nonsing_inv_mul E hEu]
      ext i j
      simp [hF, Matrix.mul_apply]
    rw [h1]
    ext i j
    simp [Matrix.one_apply, hσ.eq_iff]
  have hgen := tendsto_log_gramDet_generic A hdet E hE a hrate hsum σ hσ θ htop hbot F (by
    rw [hblock, Matrix.det_one]; exact one_ne_zero)
  have hAu : ∀ n, IsUnit (A n).det := fun n => isUnit_iff_ne_zero.2 fun h0 => by
    have := hdet n; rw [h0, abs_zero] at this; exact zero_ne_one this
  have hFinj : Function.Injective F.mulVec := by
    intro v w hvw
    have h1 : ((E⁻¹ * F).submatrix σ id) *ᵥ v = ((E⁻¹ * F).submatrix σ id) *ᵥ w := by
      have h2 : ∀ u, ((E⁻¹ * F).submatrix σ id) *ᵥ u = fun i => (E⁻¹ *ᵥ (F *ᵥ u)) (σ i) := by
        intro u
        rw [Matrix.mulVec_mulVec]
        rfl
      rw [h2, h2]
      change F *ᵥ v = F *ᵥ w at hvw
      rw [hvw]
    rwa [hblock, Matrix.one_mulVec, Matrix.one_mulVec] at h1
  have hF0 : 0 < gramDet F := (gramDet_pos_iff F).2 hFinj
  have hAF : ∀ n, 0 < gramDet (A n * F) := fun n => gramDet_mul_left_pos (hAu n) hFinj
  have hext : ∀ n, 0 < extNormSq k (A n) := by
    intro n
    have h1 := gramDet_mul_le_extNormSq (A n) F
    by_contra h
    have h2 : extNormSq k (A n) * gramDet F ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hF0.le
    linarith [hAF n]
  refine le_antisymm ?_ ?_
  · -- upper bound
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, (k : ℝ) * δ ≤ ε :=
      ⟨ε / (k + 1), by positivity, by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith⟩
    set P : ℕ → Matrix (Fin m) (Fin m) ℝ := fun n => A n * E with hP
    have hcolb : ∀ᶠ n : ℕ in atTop, ∀ i, colNorm (P n) i ^ 2 ≤ Real.exp (2 * n * (a i + δ)) := by
      refine Filter.eventually_all.2 fun i => ?_
      filter_upwards [(hrate i).eventually (gt_mem_nhds (show a i < a i + δ by linarith)),
        eventually_gt_atTop 0] with n hn hn0
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
      have hcol : colNorm (P n) i = Ruelle79.eucl (A n *ᵥ fun r => E r i) := by
        rw [colNorm, hP, col_mul_eq]
      rw [hcol]
      have hle : Ruelle79.eucl (A n *ᵥ fun r => E r i) ≤ Real.exp (n * (a i + δ)) := by
        rcases (Ruelle79.eucl_nonneg (A n *ᵥ fun r => E r i)).lt_or_eq with hpos | hz
        · rw [div_lt_iff₀ hn'] at hn
          rw [← Real.log_le_iff_le_exp hpos]
          nlinarith
        · rw [← hz]; exact (Real.exp_pos _).le
      calc Ruelle79.eucl (A n *ᵥ fun r => E r i) ^ 2 ≤ Real.exp (n * (a i + δ)) ^ 2 :=
            pow_le_pow_left₀ (Ruelle79.eucl_nonneg _) hle 2
        _ = Real.exp (2 * n * (a i + δ)) := by rw [sq, ← Real.exp_add]; ring_nf
    have himgσ : (Finset.univ.image σ).card = k := by
      rw [Finset.card_image_of_injective _ hσ, Finset.card_univ, Fintype.card_fin]
    have hexch : ∀ S : {S : Finset (Fin m) // S.card = k},
        ∑ j, a (subsetEmb S j) ≤ ∑ j, a (σ j) := by
      intro S
      have e : ∑ j, a (subsetEmb S j) = ∑ i ∈ S.1, a i := by
        rw [← image_subsetEmb S, Finset.sum_image (fun x _ y _ h => subsetEmb_injective S h)]
      have e' : ∑ j, a (σ j) = ∑ i ∈ Finset.univ.image σ, a i := by
        rw [Finset.sum_image (fun x _ y _ h => hσ h)]
      rw [e, e']
      refine sum_le_sum_of_top (θ := θ) (by rw [S.2, himgσ]) (fun i hi => ?_) (fun i hi => ?_)
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi; exact htop j
      · refine hbot i fun ⟨j, hj⟩ => hi ?_
        rw [← hj]; exact Finset.mem_image_of_mem σ (Finset.mem_univ j)
    set T := ∑ j, a (σ j) with hT
    set K : ℝ := (m.choose k : ℝ) * (extNormSq k E⁻¹ + 1) with hK
    have hEi : 0 ≤ extNormSq k E⁻¹ := extNormSq_nonneg _
    have hbound : ∀ᶠ n : ℕ in atTop, Real.log (extNormSq k (A n)) / (2 * n) ≤
        Real.log (K + 1) / (2 * n) + (T + k * δ) := by
      filter_upwards [hcolb, eventually_gt_atTop 0] with n hn hn0
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
      have hM : extNormSq k (P n) ≤ (m.choose k : ℝ) * Real.exp (2 * n * (T + k * δ)) := by
        refine extNormSq_le_choose_mul (Real.exp_pos _).le fun S => ?_
        refine (gramDet_le_prod_col _).trans ?_
        calc ∏ j, (fun r => (P n).submatrix id (subsetEmb S) r j) ⬝ᵥ
              (fun r => (P n).submatrix id (subsetEmb S) r j)
            = ∏ j, colNorm (P n) (subsetEmb S j) ^ 2 := by
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [colNorm, Ruelle79.eucl_sq]; rfl
          _ ≤ ∏ j, Real.exp (2 * n * (a (subsetEmb S j) + δ)) :=
              Finset.prod_le_prod₀ (fun j _ => sq_nonneg _) fun j _ => hn _
          _ = Real.exp (2 * n * (∑ j, a (subsetEmb S j) + k * δ)) := by
              rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ Real.exp (2 * n * (T + k * δ)) := by
              refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
              linarith [hexch S]
      have hAP : A n = P n * E⁻¹ := by
        rw [hP, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hEu, Matrix.mul_one]
      have hle : extNormSq k (A n) ≤ (K + 1) * Real.exp (2 * n * (T + k * δ)) := by
        have h1 : extNormSq k (A n) ≤ extNormSq k (P n) * extNormSq k E⁻¹ := by
          conv_lhs => rw [hAP]
          exact extNormSq_mul_le _ _
        have h2 : extNormSq k (P n) * extNormSq k E⁻¹ ≤
            (m.choose k : ℝ) * Real.exp (2 * n * (T + k * δ)) * extNormSq k E⁻¹ :=
          mul_le_mul_of_nonneg_right hM hEi
        have h3 : (0 : ℝ) ≤ (m.choose k : ℝ) := Nat.cast_nonneg _
        have h4 := Real.exp_pos (2 * n * (T + k * δ))
        rw [hK]
        nlinarith [mul_nonneg h3 h4.le]
      have hK0 : 0 < K + 1 := by rw [hK]; positivity
      have h5 := Real.log_le_log (hext n) hle
      rw [Real.log_mul hK0.ne' (Real.exp_pos _).ne', Real.log_exp] at h5
      rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
      linarith
    have hz : Tendsto (fun n : ℕ => Real.log (K + 1) / (2 * (n : ℝ)) + (T + k * δ)) atTop
        (𝓝 (0 + (T + k * δ))) :=
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))).add_const _
    have h6 := le_of_tendsto_of_tendsto hL hz hbound
    linarith
  · -- lower bound
    have hz : Tendsto (fun n : ℕ => Real.log (gramDet (A n * F)) / (2 * n) -
        Real.log (gramDet F) / (2 * (n : ℝ))) atTop (𝓝 (∑ j, a (σ j) - 0)) :=
      hgen.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))
    rw [sub_zero] at hz
    refine le_of_tendsto_of_tendsto' hz hL fun n => ?_
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 := Real.log_le_log (hAF n) (gramDet_mul_le_extNormSq (A n) F)
    rw [Real.log_mul (hext n).ne' hF0.ne'] at h1
    linarith

open Dynamics Moduli Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the cocycle on `B` has determinant `±1` -/
lemma abs_det_balCocycle (G : Cover (g := g) (κ := κ) μ) (h : SL(2, ℝ)) (x : unitAreaLocus A) :
    |(G.balCocycle h x).det| = 1 := by
  have hJ : G.V.Jb.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det G.V.Jb_orth
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have h1 := congrArg Matrix.det (G.balCocycle_symp h x)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
  have h2 : (G.balCocycle h x).det ^ 2 = 1 :=
    mul_right_cancel₀ hJ (by linear_combination h1)
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs]; exact h2)

/-- the increments of `Λ` are the exponents (as `L57R.Λ_succ_sub`) -/
lemma Λ_succ_sub' {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ) (l : ℕ)
    (h : l + 1 < I.kzI.spec.p) : I.Λ (l + 1) - I.Λ l = I.kzI.spec.χ ⟨l + 1, h⟩ := by
  rw [I.Λ_eq_psum, I.Λ_eq_psum, AssemblyLambda.psum_succ, dite_eq_left h]
  ring

/-- **`BSpectrum` from the rates**: the bridge of the Oseledets data of the cocycle on `B` to the
exponents `λ_i` and their partial sums `Λ_l` (tex 787–795). -/
theorem bSpectrum_of_rates {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) : BSpectrum I.G I.Λ := by
  classical
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have key : ∀ D : METData μ (MeasurableEquiv.smul (SL2.aSL 1) :
      unitAreaLocus A ≃ᵐ unitAreaLocus A) (I.G.balCocycle (SL2.aSL 1)),
      ∀ᵐ x ∂μ, D.s x = I.G.V.N - 2 ∧ ∀ l (hl : l ≤ I.G.V.N - 2),
        ∑ i : Fin l, D.lam x (Fin.rev (Fin.castLE hl i)) = I.Λ l := by
    intro D
    have hΔ : ∀ᵐ x ∂μ, x ∈ D.Δ := by rw [ae_iff]; exact D.null_compl
    filter_upwards [hΔ, I.rates, I.G.ae_Ωs, Measure.support_mem_ae (μ := μ)] with x hx hr h4 h5
    have hgood : x ∈ I.G.good := ⟨h4, h5⟩
    set M : ℕ → Matrix (Fin (I.G.V.N - 2)) (Fin (I.G.V.N - 2)) ℝ :=
      fun n => I.G.balCocycle (SL2.aSL (n : ℝ)) x with hM
    have hlim : ∀ l ≤ I.G.V.N - 2,
        Tendsto (fun n : ℕ => Real.log (extNormSq l (M n)) / (2 * n)) atTop (𝓝 (I.Λ l)) := by
      intro l hl
      refine (hr (I.G.sec x) (I.G.pr_sec x h5) l hl).1.congr fun n => ?_
      have := I.G.extNormSq_trB_eq l (SL2.aSL (n : ℝ)) hgood (I.G.pr_sec x h5)
      rw [hM]
      simp only
      rw [← this]
      rfl
    obtain ⟨E, ρr, hE, hρs, hEW, hgroup, hspan⟩ := OseledetsAE.exists_adapted_basis D hx
    set a : Fin (I.G.V.N - 2) → ℝ := fun i => D.lam x (ρr i) with ha
    have hEu : IsUnit E := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hE)
    have hEinj : Function.Injective E.mulVec := Matrix.mulVec_injective_iff_isUnit.2 hEu
    have hcol0 : ∀ i, (fun k => E k i) ≠ 0 := fun i h0 => by
      have h1 : E *ᵥ Pi.single i 1 = E *ᵥ 0 := by
        rw [Matrix.mulVec_single_one, Matrix.mulVec_zero]
        exact h0
      have h2 := congrFun (hEinj h1) i
      simp at h2
    have hrate : ∀ i, Tendsto (fun k : ℕ => Real.log (Ruelle79.eucl
        (M k *ᵥ fun r => E r i)) / k) atTop (𝓝 (a i)) := by
      intro i
      refine (D.rate_nat hx (hEW i) (hcol0 i)).congr fun k => ?_
      have e : iter (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus A ≃ᵐ unitAreaLocus A)
          (I.G.balCocycle (SL2.aSL 1)) k x = I.G.balCocycle (SL2.aSL (k : ℝ)) x :=
        I.G.iter_balCocycle x k
      rw [e]
    have hbwd : ∀ i, Tendsto (fun k : ℕ => Real.log (Ruelle79.eucl
        (I.G.balCocycle (SL2.aSL (-(k : ℝ))) x *ᵥ fun r => E r i)) / k) atTop (𝓝 (-a i)) := by
      intro i
      have h := (D.rate_atBot x hx (ρr i) _ (hEW i) (hcol0 i)).comp
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℤ)))
      refine h.neg.congr fun k => ?_
      simp only [Function.comp_apply]
      rw [I.G.iterZ_neg_balCocycle x k]
      push_cast
      rw [div_neg, neg_neg]
    have hsum : ∑ i, a i ≤ 0 := by
      have h := OseledetsAE.sum_rates_nonneg (fun k => I.G.balCocycle (SL2.aSL (-(k : ℝ))) x)
        (fun k => abs_det_balCocycle I.G _ x) E hE (fun i => -a i) hbwd
      simp only [Finset.sum_neg_distrib] at h
      linarith
    -- the partial sums at a set of largest exponents
    have htopsum : ∀ (T : Finset (Fin (I.G.V.N - 2))) (θ : ℝ), (∀ i ∈ T, θ ≤ a i) →
        (∀ i ∉ T, a i ≤ θ) → I.Λ T.card = ∑ i ∈ T, a i := by
      intro T θ h1 h2
      have hTc : T.card ≤ I.G.V.N - 2 := by simpa using T.card_le_univ
      set σ := T.orderEmbOfFin rfl with hσ
      have hrange : Set.range σ = (T : Set _) := T.range_orderEmbOfFin rfl
      have h3 := ext_growth_eq M (fun n => abs_det_balCocycle I.G _ x) E hE a hrate hsum σ
        σ.injective θ (fun j => h1 _ (T.orderEmbOfFin_mem rfl j)) (fun i hi => h2 i (by
          rw [hrange] at hi; exact hi)) (hlim _ hTc)
      have h4 : Finset.univ.image σ = T := Finset.image_orderEmbOfFin_univ T rfl
      have h5 : ∑ i ∈ Finset.univ.image σ, a i = ∑ j, a (σ j) :=
        Finset.sum_image (fun x _ y _ h => σ.injective h)
      rw [h4] at h5
      rw [h3, h5]
    -- no repeated exponent
    have hp := I.le_p
    have hinj : Function.Injective ρr := by
      intro i₁ i₂ h12
      by_contra hne
      set v := a i₁ with hv
      have hv2 : a i₂ = v := by rw [hv, ha]; simp only [h12]
      set S := Finset.univ.filter fun i => v < a i with hS'
      have hi1 : i₁ ∉ S := by simp [hS', hv]
      have hi2 : i₂ ∉ insert i₁ S := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hne h.symm, by simp [hS', hv2]⟩
      have e0 := htopsum S v (fun i hi => (Finset.mem_filter.1 hi).2.le)
        (fun i hi => not_lt.1 fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      have e1 := htopsum (insert i₁ S) v (fun i hi => by
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact le_rfl
          · exact (Finset.mem_filter.1 hi).2.le)
        (fun i hi => not_lt.1 fun h => hi (Finset.mem_insert_of_mem
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)))
      have e2 := htopsum (insert i₂ (insert i₁ S)) v (fun i hi => by
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact hv2.ge
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact le_rfl
          · exact (Finset.mem_filter.1 hi).2.le)
        (fun i hi => not_lt.1 fun h => hi (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))))
      have hcle : (insert i₂ (insert i₁ S)).card ≤ I.G.V.N - 2 := by
        simpa using (insert i₂ (insert i₁ S)).card_le_univ
      rw [Finset.card_insert_of_notMem hi2, Finset.card_insert_of_notMem hi1] at e2 hcle
      rw [Finset.card_insert_of_notMem hi1] at e1
      rw [Finset.sum_insert hi2, Finset.sum_insert hi1, hv2] at e2
      rw [Finset.sum_insert hi1] at e1
      have hp1 : S.card + 1 < I.kzI.spec.p := by omega
      have hp2 : S.card + 1 + 1 < I.kzI.spec.p := by omega
      have d1 := Λ_succ_sub' I S.card hp1
      have d2 := Λ_succ_sub' I (S.card + 1) hp2
      have hlt := I.kzI.spec.χ_anti (show (⟨S.card + 1, hp1⟩ : Fin I.kzI.spec.p) <
        ⟨S.card + 1 + 1, hp2⟩ from Fin.mk_lt_mk.2 (Nat.lt_succ_self _))
      linarith
    have hfin := D.sum_finrank_W hx
    have hpos : ∀ r ∈ Finset.range (D.s x), 1 ≤ Module.finrank ℝ (D.W x r) := fun r hr' =>
      Submodule.one_le_finrank_iff.2 (D.W_ne_bot hx (Finset.mem_range.1 hr'))
    have hs1 : D.s x ≤ I.G.V.N - 2 := by
      have := Finset.sum_le_sum hpos
      rw [hfin] at this
      simpa using this
    have hs2 : I.G.V.N - 2 ≤ D.s x := by
      have := Fintype.card_le_of_injective (fun i => (⟨ρr i, hρs i⟩ : Fin (D.s x)))
        (fun i j h => hinj (Fin.mk.inj_iff.1 h))
      simpa using this
    have hs : D.s x = I.G.V.N - 2 := le_antisymm hs1 hs2
    refine ⟨hs, fun l hl => ?_⟩
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · simp [I.Λ_zero]
    set T := Finset.univ.filter fun i => I.G.V.N - 2 - l ≤ ρr i with hT
    have hfr : ∀ r < I.G.V.N - 2, Module.finrank ℝ (D.W x r) = 1 :=
      Cover.finrank_W_eq_one D hx hs
    have hsumT : ∀ f : ℕ → ℝ, ∑ i ∈ T, f (ρr i) = ∑ i : Fin l, f (I.G.V.N - 2 - 1 - i) := by
      intro f
      rw [hT, hgroup (fun r => I.G.V.N - 2 - l ≤ r) f, hs]
      rw [Finset.sum_congr rfl fun r hr => by
        rw [hfr r (Finset.mem_range.1 (Finset.mem_filter.1 hr).1), Nat.cast_one, one_mul]]
      symm
      refine Finset.sum_bij (fun i _ => I.G.V.N - 2 - 1 - i) (fun i _ => ?_) (fun i _ j _ h => ?_)
        (fun r hr => ?_) (fun i _ => rfl)
      · have := i.2
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      · have := i.2; have := j.2
        ext; omega
      · simp only [Finset.mem_filter, Finset.mem_range] at hr
        exact ⟨⟨I.G.V.N - 2 - 1 - r, by omega⟩, Finset.mem_univ _, by simp only; omega⟩
    have hcard : T.card = l := by
      have h := hsumT fun _ => 1
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h
      exact_mod_cast h
    have hmono : ∀ r r', r ≤ r' → r' < I.G.V.N - 2 → D.lam x r ≤ D.lam x r' := by
      intro r r' h h'
      rcases h.lt_or_eq with h | rfl
      · exact (D.lam_strictMono x hx r r' h (by rw [hs]; exact h')).le
      · exact le_rfl
    have h6 := htopsum T (D.lam x (I.G.V.N - 2 - l))
      (fun i hi => hmono _ _ (Finset.mem_filter.1 hi).2 (by have := hρs i; omega))
      (fun i hi => hmono _ _ (by
        have : ¬ I.G.V.N - 2 - l ≤ ρr i := fun h =>
          hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        omega) (by omega))
    rw [hcard, hsumT] at h6
    rw [h6]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [Fin.val_rev, Fin.val_castLE]
    omega
  exact ⟨fun D => (key D).mono fun x h => h.1, fun D => (key D).mono fun x h => h.2⟩

end Sat6
end RationalBilliards
