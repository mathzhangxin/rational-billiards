/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec04_Lemmas41_42
import RationalBilliards.Sec04_Walks.GrowthFromErgodicTheorem

/-!
# Remark 4.3: the estimates of Lemma 4.2 need an invariant law of the planes

* `Setting.remark_4_3_bottom` (tex 1543–1547): over the affine measure the bottom Oseledets plane
  has backward rate `+Λ_l` (for `l = 1`: the bottom line has backward rate `+λ_1`), the opposite of
  the rate in (4.3);
* `Setting.remark_4_3_tensor` (tex 1547–1551): in dimension four the inverse symplectic tensor in
  `⋀² B` is invariant, its rate zero is below `Λ_2`, and it is not a simple wedge.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 FlatGr Thm18 Thm18.Cover Thm18.Cover.FlatBundle

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- (D) **the bottom plane**: the sum of the Oseledets spaces of the `l` smallest exponents
`-λ_l ≤ … ≤ -λ_1`, for almost every point `x` of `M`, as an `l`-plane of `B` over the point of
`M̃ / Γ` above `x` -/
noncomputable def bottom (l : ℕ) (hl : 2 * l ≤ S.dimB) (x : unitAreaLocus S.P.A) : S.Planes l :=
  ofFrame S.FI l (by have hd : S.dimB = S.I.G.V.N - 2 := rfl; omega) (τB S.FI x)
    (orthB S.FI x * fromSum ((S.osel l hl).Q x))

variable {l : ℕ} (hl : 2 * l ≤ S.dimB)

theorem base_bottom (x : unitAreaLocus S.P.A) : S.base (S.bottom l hl x) = τB S.FI x :=
  piB_ofFrame S.FI l _ _ _

theorem measurable_bottom : Measurable (S.bottom l hl) := by
  have hQ : Measurable fun x => fromSum ((S.osel l hl).Q x) := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    have h1 : Measurable fun x => (S.osel l hl).Q x i :=
      (measurable_pi_apply i).comp (S.osel l hl).measurable_Q
    exact (measurable_pi_apply ((Equiv.emptySum (Fin 0) (Fin l)).symm j)).comp h1
  exact (measurable_ofFrame S.FI l _).comp ((measurable_τB S.FI).prodMk
    (measurable_matrix_mul (measurable_orthB S.FI) hQ))

/-- the frame of the bottom plane -/
theorem frS_bottom (x : unitAreaLocus S.P.A) : ∃ c : Matrix (Fin l) (Fin l) ℝ, IsUnit c.det ∧
    frS S.FI l (S.bottom l hl x).1 = orthB S.FI x * fromSum ((S.osel l hl).Q x) * c := by
  have hk : l ≤ S.I.G.V.N - 2 := by have hd : S.dimB = S.I.G.V.N - 2 := rfl; omega
  obtain ⟨c, hc, h⟩ := frS_ofFrame S.FI l hk (τB S.FI x)
    (orthB S.FI x * fromSum ((S.osel l hl).Q x))
  refine ⟨c, hc, h.trans ?_⟩
  have hpos : 0 < gramDet (orthB S.FI x * fromSum ((S.osel l hl).Q x)) :=
    gramDet_mul_left_pos (Matrix.isUnit_det_of_left_inverse (orthB_orth S.FI x))
      (fromSum_injective ((S.osel l hl).inj x))
  rw [defFrame, ite_eq_left hpos]

/-- the bottom planes are carried to each other by the geodesic flow -/
theorem bottom_smul {x : unitAreaLocus S.P.A} (hx : x ∈ S.I.G.good)
    (hE : x ∈ (S.osel l hl).E) (t : ℝ) :
    S.bottom l hl (SL2.aSL t • x) = SL2.aSL t • S.bottom l hl x := by
  have hk : l ≤ S.I.G.V.N - 2 := by have hd : S.dimB = S.I.G.V.N - 2 := rfl; omega
  have hx' : SL2.aSL t • x ∈ S.I.G.good := (S.I.G.smul_mem_good_iff _ x).2 hx
  obtain ⟨gh, y, gl, -, hgl, he⟩ := (S.osel l hl).equiv (SL2.aSL t) (by simp [SL2.aSL, SL2.a]) x hE
  obtain ⟨c, hc, h1⟩ := S.frS_bottom hl x
  obtain ⟨c', hc', h2⟩ := S.frS_bottom hl (SL2.aSL t • x)
  obtain ⟨c'', hc'', h3⟩ := frS_smul_bSub S.FI (SL2.aSL t) (S.bottom l hl x)
  have hπ : piB S.FI l (S.bottom l hl x).1 = τB S.FI x := S.base_bottom hl x
  have hfs : S.I.G.balCocycle (SL2.aSL t) x * fromSum ((S.osel l hl).Q x) =
      fromSum ((S.osel l hl).Q (SL2.aSL t • x)) * gl := by
    have h4 := congrArg fromSum he
    ext i j
    have h5 := congrFun (congrFun h4 i) j
    simpa [fromSum, Matrix.mul_apply, frameChange, Matrix.fromBlocks] using h5
  have h6 : frS S.FI l (SL2.aSL t • S.bottom l hl x).1 =
      frS S.FI l (S.bottom l hl (SL2.aSL t • x)).1 * (c'⁻¹ * gl * c * c'') := by
    rw [h3, hπ, h1, h2]
    have h7 : c' * c'⁻¹ = 1 := Matrix.mul_nonsing_inv _ hc'
    calc cocB S.FI (SL2.aSL t) (τB S.FI x) * (orthB S.FI x * fromSum ((S.osel l hl).Q x) * c) * c''
        = (cocB S.FI (SL2.aSL t) (τB S.FI x) * orthB S.FI x) *
            fromSum ((S.osel l hl).Q x) * (c * c'') := by simp only [Matrix.mul_assoc]
      _ = orthB S.FI (SL2.aSL t • x) * (S.I.G.balCocycle (SL2.aSL t) x *
            fromSum ((S.osel l hl).Q x)) * (c * c'') := by
          rw [cocB_mul_orthB S.FI _ hx]; simp only [Matrix.mul_assoc]
      _ = orthB S.FI (SL2.aSL t • x) * fromSum ((S.osel l hl).Q (SL2.aSL t • x)) *
            (c' * c'⁻¹) * (gl * (c * c'')) := by
          rw [hfs, h7, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hcu : IsUnit (c'⁻¹ * gl * c * c'').det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
    exact (((Matrix.isUnit_nonsing_inv_det _ hc').mul hgl).mul hc).mul hc''
  refine (stratumPlaneBundle S.FI l (fun a : S.Loci => a.1) S.ht S.ht_reg S.loc₀ hk).frame_ext _ _
    ?_ ⟨_, hcu, h6⟩
  change piB S.FI l (S.bottom l hl (SL2.aSL t • x)).1 = piB S.FI l (SL2.aSL t • (S.bottom l hl x).1)
  rw [piB_smul, hπ, ← τB_smul S.FI _ hx]
  exact S.base_bottom hl _

/-- the logarithmic volume of the bottom plane along `h`, in the frames of the Oseledets theorem -/
theorem logJacB_bottom {x : unitAreaLocus S.P.A} (hx : x ∈ S.I.G.good) (h : SL(2, ℝ)) :
    S.logJacB h (S.bottom l hl x) =
      logJac (S.I.G.trB h (S.I.G.sec x)) (fromSum ((S.osel l hl).Q x)) := by
  have hk : l ≤ S.I.G.V.N - 2 := by have hd : S.dimB = S.I.G.V.N - 2 := rfl; omega
  have h1 := (stratumPlaneBundle S.FI l (fun a : S.Loci => a.1) S.ht S.ht_reg S.loc₀ hk).c_eq h
    (S.bottom l hl x)
  have hπ : piB S.FI l (S.bottom l hl x).1 = τB S.FI x := S.base_bottom hl x
  change S.logJacB h (S.bottom l hl x) = logJac (cocB S.FI h (piB S.FI l (S.bottom l hl x).1))
    (frS S.FI l (S.bottom l hl x).1) at h1
  obtain ⟨c, hc, h2⟩ := S.frS_bottom hl x
  rw [h1, hπ, h2, logJac_mul_right (isUnit_cocB S.FI _ _) _ hc]
  have hO := orthB_orth S.FI x
  have hO' := orthB_orth S.FI (h • x)
  set Q := fromSum ((S.osel l hl).Q x)
  have e1 : gramDet (cocB S.FI h (τB S.FI x) * (orthB S.FI x * Q)) =
      gramDet (S.I.G.trB h (S.I.G.sec x) * Q) := by
    rw [← Matrix.mul_assoc, cocB_mul_orthB S.FI _ hx, gramDet, gramDet]
    congr 1
    calc (orthB S.FI (h • x) * S.I.G.balCocycle h x * Q).transpose *
          (orthB S.FI (h • x) * S.I.G.balCocycle h x * Q)
        = Q.transpose * ((S.I.G.balCocycle h x).transpose *
            ((orthB S.FI (h • x)).transpose * orthB S.FI (h • x)) * S.I.G.balCocycle h x) * Q := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Q.transpose * ((S.I.G.trB h (S.I.G.sec x)).transpose *
            S.I.G.trB h (S.I.G.sec x)) * Q := by
          rw [hO', Matrix.mul_one, S.I.G.gram_balCocycle h hx, ← S.I.G.bframe_gram_trB]
      _ = _ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have e2 : gramDet (orthB S.FI x * Q) = gramDet Q := by
    rw [gramDet, gramDet, Matrix.transpose_mul]
    congr 1
    calc Q.transpose * (orthB S.FI x).transpose * (orthB S.FI x * Q)
        = Q.transpose * ((orthB S.FI x).transpose * orthB S.FI x) * Q := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hO, Matrix.mul_one]
  rw [logJac, logJac, e1, e2]

/-- **Remark 4.3, first example** (tex 1543–1547): "over the affine measure the bottom line has
backward rate `+λ_1` in the balanced space, opposite to the rate for a `U`-invariant line."  Here
for the bottom plane of every dimension `l ≤ n`: there is a measurable field of `l`-planes of `B`
over `M̃ / Γ`, defined almost everywhere for the affine measure, with
`N⁻¹ log Jac(A(a_{-N}, Y)|_F) → +Λ_l`; for `U`-invariant laws the limit is `-Λ_l` by (4.3)
(`lemma_4_2`), and `Λ_l > 0` for `l > 0`.  For `l = 1`, `Λ_1 = λ_1`. -/
theorem remark_4_3_bottom : (0 < l → 0 < S.Λ l) ∧ ∀ᵐ x ∂S.μ,
    Tendsto (fun N : ℕ => S.logJacB (SL2.aSL (-(N : ℝ))) (S.bottom l hl x) / N) atTop
      (𝓝 (S.Λ l)) := by
  have hprob := S.isProb
  have hd : S.dimB = S.I.G.V.N - 2 := rfl
  refine ⟨fun h0 => S.I.Λ_pos h0 (by omega), ?_⟩
  have hs : IsQuadraticConeScaling S.P.A := S.P.str.periodManifold.isQuadraticConeScaling
  have hlc : LocallyCompactSpace (unitAreaLocus S.P.A) :=
    (isClosed_unitAreaLocus S.P.A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hmet : TopologicalSpace.MetrizableSpace (unitAreaLocus S.P.A) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable (unitAreaLocus S.P.A)
  have : S.μ.InnerRegularCompactLTTop := inferInstance
  have : SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus S.P.A) S.μ :=
    S.hμ.affine.smulInvariantMeasure_sl2
  have := S.hμ.ergodic
  have he := ergodic_aSL_one S.μ
  have hmX : ∀ h : SL(2, ℝ), Measurable fun x : unitAreaLocus S.P.A => h • x := fun h =>
    (continuous_const_smul h).measurable
  -- the flow
  set T : ℕ → unitAreaLocus S.P.A → unitAreaLocus S.P.A := fun n x => SL2.aSL (-(n : ℝ)) • x
  have hTmp : ∀ n, MeasurePreserving (T n) S.μ S.μ := fun n => measurePreserving_smul _ _
  -- good points along the whole backward orbit
  have hgood : ∀ᵐ x ∂S.μ, x ∈ S.I.G.good := by
    filter_upwards [S.I.G.ae_Ωs, Measure.support_mem_ae (μ := S.μ)] with x h1 h2 using ⟨h1, h2⟩
  have hall : ∀ᵐ x ∂S.μ, ∀ n : ℕ, T n x ∈ S.I.G.good ∧ T n x ∈ (S.osel l hl).E :=
    ae_all_iff.2 fun n => (hTmp n).quasiMeasurePreserving.ae (hgood.and (S.osel l hl).ae_E)
  have hinvsmul : ∀ (n : ℕ) (x : unitAreaLocus S.P.A), SL2.aSL (n : ℝ) • T n x = x := by
    intro n x
    simp only [T, ← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  have hbot : ∀ᵐ x ∂S.μ, ∀ n : ℕ,
      S.bottom l hl (T n x) = SL2.aSL (-(n : ℝ)) • S.bottom l hl x := by
    filter_upwards [hall] with x hx n
    have h1 := S.bottom_smul hl (hx n).1 (hx n).2 n
    rw [hinvsmul] at h1
    rw [h1, ← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
  -- the forward rate `-Λ_l`
  have hfwd : ∀ᵐ x ∂S.μ, Tendsto (fun n : ℕ => S.logJacB (SL2.aSL n) (S.bottom l hl x) / n) atTop
      (𝓝 (-S.Λ l)) := by
    filter_upwards [hgood, (S.osel l hl).ae_E] with x hx hE
    have h1 := (S.osel l hl).rate x hE
    have h2 := tendsto_const_div_atTop_nhds_zero_nat
      (Real.log (gramDet (fromSum ((S.osel l hl).Q x))) / 2)
    have h3 := h1.sub h2
    rw [sub_zero] at h3
    refine h3.congr fun n => ?_
    rw [S.logJacB_bottom hl hx, logJac, sub_div, sub_div, div_div, div_div]
  -- the additive function of the backward flow
  set φ : unitAreaLocus S.P.A → ℝ := fun x => S.logJacB (SL2.aSL (-1)) (S.bottom l hl x) with hφ
  have hφm : Measurable φ := (continuous_c S.FI l _).measurable.comp
    (measurable_subtypeVal.comp (S.measurable_bottom hl))
  have hφb : ∀ x, |φ x| ≤ Real.log S.I.G.Sc := fun x =>
    abs_c_aSL_le S.FI l (by
      have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
      rw [abs_neg, abs_one, mul_one, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]) _
  have hφi : Integrable φ S.μ := Integrable.of_bound hφm.aestronglyMeasurable _
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hφb x)
  have hsum : ∀ᵐ x ∂S.μ, ∀ n : ℕ, S.logJacB (SL2.aSL (-(n : ℝ))) (S.bottom l hl x) =
      ∑ k ∈ Finset.range n, φ (T k x) := by
    filter_upwards [hbot] with x hx n
    induction n with
    | zero =>
      have h0 := c_mul S.FI l 1 1 (S.bottom l hl x).1
      rw [one_mul, one_smul] at h0
      rw [Nat.cast_zero, neg_zero, SL2.aSL_zero, Finset.sum_range_zero]
      change c S.FI l 1 (S.bottom l hl x).1 = 0
      linarith
    | succ n ih =>
      have e : SL2.aSL (-((n + 1 : ℕ) : ℝ)) = SL2.aSL (-1) * SL2.aSL (-(n : ℝ)) := by
        rw [SL2.aSL_mul]; congr 1; push_cast; ring
      rw [Finset.sum_range_succ, ← ih, e, add_comm]
      have h1 := c_mul S.FI l (SL2.aSL (-1)) (SL2.aSL (-(n : ℝ))) (S.bottom l hl x).1
      refine h1.trans (congrArg (· + _) ?_)
      change c S.FI l (SL2.aSL (-1)) (SL2.aSL (-(n : ℝ)) • S.bottom l hl x).1 = φ (T n x)
      rw [← hx n]
  -- Birkhoff for `a_{-1}`
  have hberg : Ergodic (T 1) S.μ := by
    refine ⟨hTmp 1, ⟨fun s hs hinv => ?_⟩⟩
    refine he.toPreErgodic.aeconst_set hs ?_
    have h1 : (fun x => SL2.aSL 1 • x) ⁻¹' (T 1 ⁻¹' s) = s := by
      ext x
      simp only [mem_preimage, T, ← mul_smul, SL2.aSL_mul, Nat.cast_one, neg_add_cancel,
        SL2.aSL_zero, one_smul]
    have h2 := he.toMeasurePreserving.quasiMeasurePreserving.preimage_ae_eq hinv
    rw [h1] at h2
    exact h2.symm
  have hiter : ∀ k x, (T 1)^[k] x = T k x := by
    intro k x
    induction k with
    | zero => simp [T, SL2.aSL_zero]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [T, ← mul_smul, SL2.aSL_mul]
      congr 2; push_cast; ring
  have hB := ae_tendsto_birkhoffAverage_integral hberg hφi
  have hlim : ∀ᵐ x ∂S.μ, Tendsto (fun N : ℕ =>
      S.logJacB (SL2.aSL (-(N : ℝ))) (S.bottom l hl x) / N) atTop (𝓝 (∫ y, φ y ∂S.μ)) := by
    filter_upwards [hB, hsum] with x hx hs
    refine hx.congr fun n => ?_
    rw [birkhoffAverage, birkhoffSum, smul_eq_mul, hs n, div_eq_inv_mul]
    simp only [hiter]
  -- the mean is `Λ_l`: compare in measure with the forward rate at `a_{-N} x`
  have hmean : ∫ y, φ y ∂S.μ = S.Λ l := by
    have hm : ∀ h, Measurable fun x => S.logJacB h (S.bottom l hl x) := fun h =>
      (continuous_c S.FI l h).measurable.comp
        (measurable_subtypeVal.comp (S.measurable_bottom hl))
    have h1 : TendstoInMeasure S.μ (fun (n : ℕ) x => S.logJacB (SL2.aSL n) (S.bottom l hl x) / n)
        atTop fun _ => -S.Λ l :=
      tendstoInMeasure_of_tendsto_ae
        (fun n => ((hm _).div_const _).aestronglyMeasurable) hfwd
    have h2 : TendstoInMeasure S.μ (fun (n : ℕ) x =>
        S.logJacB (SL2.aSL (-(n : ℝ))) (S.bottom l hl x) / n) atTop fun _ => S.Λ l := by
      intro ε hε
      refine (h1 ε hε).congr fun n => ?_
      have hset : MeasurableSet {x | ε ≤
          edist (S.logJacB (SL2.aSL n) (S.bottom l hl x) / n) (-S.Λ l)} :=
        measurableSet_le measurable_const (((hm _).div_const _).edist measurable_const)
      rw [← (hTmp n).measure_preimage hset.nullMeasurableSet]
      refine measure_congr (eventuallyEqSet_iff.2 ?_)
      filter_upwards [hbot] with x hx
      have h3 := c_mul S.FI l (SL2.aSL n) (SL2.aSL (-(n : ℝ))) (S.bottom l hl x).1
      have h0 := c_mul S.FI l 1 1 (S.bottom l hl x).1
      rw [one_mul, one_smul] at h0
      rw [SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero] at h3
      have h4 : S.logJacB (SL2.aSL n) (S.bottom l hl (T n x)) =
          -S.logJacB (SL2.aSL (-(n : ℝ))) (S.bottom l hl x) := by
        rw [hx n]
        change c S.FI l (SL2.aSL n) (SL2.aSL (-(n : ℝ)) • (S.bottom l hl x).1) =
          -c S.FI l (SL2.aSL (-(n : ℝ))) (S.bottom l hl x).1
        linarith
      simp only [mem_preimage, mem_ofPred_eq, h4, neg_div, edist_neg_neg]
    have h3 : TendstoInMeasure S.μ (fun (n : ℕ) x =>
        S.logJacB (SL2.aSL (-(n : ℝ))) (S.bottom l hl x) / n) atTop fun _ => ∫ y, φ y ∂S.μ :=
      tendstoInMeasure_of_tendsto_ae
        (fun n => ((hm _).div_const _).aestronglyMeasurable) hlim
    obtain ⟨x, hx⟩ := (tendstoInMeasure_ae_unique h3 h2).exists
    exact hx
  rw [hmean] at hlim
  exact hlim

/-- an alternating matrix `v wᵀ - w vᵀ`, the coordinates of the simple wedge `v ∧ w`, has
determinant zero in dimension at least three -/
lemma det_wedge {d : ℕ} (hd : 2 < d) (v w : Fin d → ℝ) :
    (Matrix.vecMulVec v w - Matrix.vecMulVec w v).det = 0 := by
  -- a nonzero vector orthogonal to `v` and `w`
  let f : (Fin d → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.pi ![dotProductBilin ℝ ℝ v, dotProductBilin ℝ ℝ w]
  obtain ⟨x, hx0, hx⟩ : ∃ x : Fin d → ℝ, x ≠ 0 ∧ f x = 0 := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by simpa using hd))
    exact ⟨x, hx0, hx⟩
  have h1 : v ⬝ᵥ x = 0 := congrFun hx 0
  have h2 : w ⬝ᵥ x = 0 := congrFun hx 1
  by_contra hne
  refine hx0 (Matrix.eq_zero_of_mulVec_eq_zero hne ?_)
  rw [Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, h1, h2]
  simp

/-- **Remark 4.3, second example** (tex 1547–1551): "In dimension four the inverse symplectic
tensor in the second exterior power is invariant and has rate zero, which is below `Λ_2`.  This
tensor is not a simple wedge."  An element of `⋀² B` is written as its alternating matrix `T` in a
Hodge-orthonormal frame, `v ∧ w` as `v wᵀ - w vᵀ`, and a linear map `A` acts by `T ↦ A T Aᵀ`; `T₀`
is the inverse of the matrix of the symplectic form.  So `T₀` is fixed by the cocycle for **every**
`h` and `Y` (its norm does not change along any orbit: the rate is zero), `0 < Λ_2`, and `T₀` is no
multiple of a simple wedge. -/
theorem remark_4_3_tensor (h4 : S.dimB = 4) :
    ∃ T₀ : Matrix (Fin S.dimB) (Fin S.dimB) ℝ, T₀ = (S.I.G.V.Jb)⁻¹ ∧ T₀.transpose = -T₀ ∧
      (∀ (h : SL(2, ℝ)) (Y : S.Base), cocB S.FI h Y * T₀ * (cocB S.FI h Y).transpose = T₀) ∧
      0 < S.Λ 2 ∧ ∀ v w : Fin S.dimB → ℝ, T₀ ≠ Matrix.vecMulVec v w - Matrix.vecMulVec w v := by
  have := S.isProb
  have hd : S.dimB = S.I.G.V.N - 2 := rfl
  set J := S.I.G.V.Jb with hJ
  have hJo : J.transpose * J = 1 := S.I.G.V.Jb_orth
  have hJa : J.transpose = -J := S.I.G.V.Jb_anti
  have hinv : J⁻¹ = J.transpose := Matrix.inv_eq_left_inv hJo
  have hJu : IsUnit J.det := Matrix.isUnit_det_of_left_inverse hJo
  refine ⟨J⁻¹, rfl, ?_, fun h Y => ?_, S.I.Λ_pos two_pos (by omega), fun v w he => ?_⟩
  · rw [hinv, Matrix.transpose_transpose, hJa, neg_neg]
  · set A := cocB S.FI h Y
    have hA : A.transpose * J * A = J := cocB_symp S.FI h Y
    have hAu : IsUnit A.det := isUnit_cocB S.FI h Y
    -- `A J⁻¹ Aᵀ J = 1`
    have h1 : A * J⁻¹ * A.transpose * J = 1 := by
      have h2 : A * (J⁻¹ * (A.transpose * J)) = 1 := by
        refine mul_eq_one_comm.1 ?_
        rw [Matrix.mul_assoc, hA, Matrix.nonsing_inv_mul _ hJu]
      calc A * J⁻¹ * A.transpose * J = A * (J⁻¹ * (A.transpose * J)) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := h2
    exact (Matrix.inv_eq_left_inv h1).symm
  · have h1 : (J⁻¹).det = 0 := by rw [he]; exact det_wedge (by omega) v w
    exact (Matrix.isUnit_nonsing_inv_det _ hJu).ne_zero h1

end Setting

end Sat21
end RationalBilliards
