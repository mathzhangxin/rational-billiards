/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Lyapunov.SubadditiveErgodic
import RationalBilliards.Lyapunov.SingularValues
import RationalBilliards.Sec03_Simplicity.Basic

/-!
# The exponents of a cocycle

For the multiplicative ergodic theorem [Ru79].  `exists_exp`: the exponents `χ i` of an integrable
cocycle exist almost everywhere (subadditive ergodic theorem for the compounds), are measurable and
invariant, and the factors grow subexponentially.  `Pt`: the pointwise conditions; `Pt.exists_reg`:
they give the hypotheses `Reg` of the convergence theorem for spectral projections.  `exp_back`: the
exponents of the backward cocycle are the negatives, in the reverse order.
-/

open Set Filter Topology MeasureTheory Matrix Ruelle79

namespace RationalBilliards
namespace Sat19Met

variable {Ω : Type*} {m : ℕ}

lemma iter_add (τ : Ω → Ω) (T : Ω → Matrix (Fin m) (Fin m) ℝ) (n k : ℕ) (x : Ω) :
    iter τ T (n + k) x = iter τ T k (τ^[n] x) * iter τ T n x := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [← Nat.add_assoc, iter, ih, iter, ← Matrix.mul_assoc]
    congr 3
    rw [Nat.add_comm, Function.iterate_add_apply]

lemma iter_one (τ : Ω → Ω) (T : Ω → Matrix (Fin m) (Fin m) ℝ) (x : Ω) : iter τ T 1 x = T x := by
  simp [iter]

lemma iter_succ' (τ : Ω → Ω) (T : Ω → Matrix (Fin m) (Fin m) ℝ) (n : ℕ) (x : Ω) :
    iter τ T (n + 1) x = iter τ T n (τ x) * T x := by
  rw [Nat.add_comm, iter_add, iter_one]; rfl

lemma iter_unit (τ : Ω → Ω) {T : Ω → Matrix (Fin m) (Fin m) ℝ} (hT : ∀ x, IsUnit (T x).det)
    (n : ℕ) (x : Ω) : IsUnit (iter τ T n x).det := by
  induction n with
  | zero => simp [iter]
  | succ n ih => rw [iter, Matrix.det_mul]; exact (hT _).mul ih

/-- the backward cocycle, over `τ⁻¹` -/
noncomputable def bk (τ : Ω ≃ Ω) (T : Ω → Matrix (Fin m) (Fin m) ℝ) :
    Ω → Matrix (Fin m) (Fin m) ℝ := fun x => (T (τ.symm x))⁻¹

lemma iterInv_eq (τ : Ω ≃ Ω) (T : Ω → Matrix (Fin m) (Fin m) ℝ) (n : ℕ) (x : Ω) :
    iterInv τ T n x = iter τ.symm (bk τ T) n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterInv, iter, ih, bk, Function.iterate_succ_apply']

lemma iter_back (τ : Ω ≃ Ω) {T : Ω → Matrix (Fin m) (Fin m) ℝ}
    (n : ℕ) (x : Ω) :
    iter τ.symm (bk τ T) n x = (iter τ T n (τ.symm^[n] x))⁻¹ := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter_succ' τ T, Matrix.mul_inv_rev, iter, ih, bk, Function.iterate_succ_apply',
      τ.apply_symm_apply]

/-! ### Norms -/

lemma norm_eM_le (A : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ‖eM A x‖ ≤ Real.exp (logPlusNorm A) * ‖x‖ := by
  have h0 : ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ ≤ ∑ i, |y i| := fun y => by
    have h1 := (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr y
    conv_lhs => rw [← h1]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_smul, OrthonormalBasis.norm_eq_one, mul_one]; rfl
  have h1 : Real.exp (logPlusNorm A) = max 1 (∑ i, ∑ j, |A i j|) :=
    Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  rw [h1]
  refine (h0 _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [eM_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (abs_nonneg _)

lemma lp_nonneg (A : Matrix (Fin m) (Fin m) ℝ) : 0 ≤ logPlusNorm A :=
  Real.log_nonneg (le_max_left _ _)

lemma log_cN_le {l : ℕ} (hl : l ≤ m) {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det) :
    Real.log (cN l A) ≤ Real.log (cK l m) + l * logPlusNorm A := by
  have h1 := Real.log_le_log (cN_pos hl hA) (cN_le_pow l A)
  have h2 : (0 : ℝ) < max 1 (∑ i, ∑ j, |A i j|) := lt_of_lt_of_le one_pos (le_max_left _ _)
  rwa [Real.log_mul (by linarith [one_le_cK l m]) (by positivity), Real.log_pow] at h1

lemma measurable_lp : Measurable (logPlusNorm (m := m)) := by
  refine Real.measurable_log.comp ?_
  refine Continuous.measurable ?_
  fun_prop

variable [MeasurableSpace Ω]

lemma measurable_iter {τ : Ω → Ω} (hτ : Measurable τ) {T : Ω → Matrix (Fin m) (Fin m) ℝ}
    (hT : Measurable T) (n : ℕ) : Measurable (iter τ T n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_matrix_mul (hT.comp (hτ.iterate n)) ih

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- one function along an orbit is `o(n)` -/
lemma tail_zero {τ : Ω → Ω} (hτ : MeasurePreserving τ μ μ) {f : Ω → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => f (τ^[n] x) / n) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_birkhoffLimit hτ hf] with x hx
  have h1 : Tendsto (fun n : ℕ => birkhoffSum τ f n x / n) atTop (𝓝 (birkhoffLimit τ f x)) := by
    refine hx.congr fun n => ?_
    rw [birkhoffAverage, smul_eq_mul]; field_simp
  have h2 : Tendsto (fun n : ℕ => birkhoffSum τ f (n + 1) x / ((n + 1 : ℕ) : ℝ)) atTop
      (𝓝 (birkhoffLimit τ f x)) := h1.comp (tendsto_add_atTop_nat 1)
  have h3 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  have h4 := (h2.mul h3).sub h1
  rw [mul_one, sub_self] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h5 : (n : ℝ) ≠ 0 := by positivity
  have h6 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_mul_div_cancel₀ h6, birkhoffSum_succ, Pi.add_apply, Function.comp_apply]
  ring

/-- the subadditive theorem for one compound -/
lemma exists_cl {τ : Ω → Ω} (hτ : MeasurePreserving τ μ μ) {T : Ω → Matrix (Fin m) (Fin m) ℝ}
    (hT : Measurable T) (hu : ∀ x, IsUnit (T x).det) (h1 : Integrable (fun x =>
        logPlusNorm (T x)) μ)
    (h2 : Integrable (fun x => logPlusNorm (T x)⁻¹) μ) {l : ℕ} (hl : l ≤ m) :
    ∃ L : Ω → ℝ, Measurable L ∧ (∀ᵐ x ∂μ, L (τ x) = L x) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => Real.log (cN l (iter τ T n x)) / n) atTop (𝓝 (L x)) := by
  let g : ℕ → Ω → ℝ := fun n x => if n = 0 then 0 else Real.log (cN l (iter τ T n x))
  let φ : Ω → ℝ := fun x => Real.log (cK l m) + l * (logPlusNorm (T x) + logPlusNorm (T x)⁻¹)
  have hK : 0 ≤ Real.log (cK l m) := Real.log_nonneg (one_le_cK l m)
  have hui : ∀ x, IsUnit ((T x)⁻¹).det := fun x => by
    rw [Matrix.det_nonsing_inv]; exact (Ring.inverse_unit (hu x).unit).symm ▸ ((hu x).unit⁻¹).isUnit
  have hun := iter_unit τ hu
  have hui' : ∀ n x, IsUnit ((iter τ T n x)⁻¹).det := fun n x => by
    rw [Matrix.det_nonsing_inv]
    exact (Ring.inverse_unit (hun n x).unit).symm ▸ ((hun n x).unit⁻¹).isUnit
  have e1 : ∀ x, Real.log (cN l (T x)) ≤ φ x := fun x => by
    refine (log_cN_le hl (hu x)).trans ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (lp_nonneg (T x)⁻¹)
    show _ ≤ Real.log (cK l m) + l * (logPlusNorm (T x) + logPlusNorm (T x)⁻¹)
    linarith
  have e2 : ∀ x, Real.log (cN l (T x)⁻¹) ≤ φ x := fun x => by
    refine (log_cN_le hl (hui x)).trans ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (lp_nonneg (T x))
    show _ ≤ Real.log (cK l m) + l * (logPlusNorm (T x) + logPlusNorm (T x)⁻¹)
    linarith
  have lm : ∀ A B : Matrix (Fin m) (Fin m) ℝ, IsUnit A.det → IsUnit B.det →
      Real.log (cN l (A * B)) ≤ Real.log (cN l A) + Real.log (cN l B) := fun A B hA hB => by
    rw [← Real.log_mul (cN_pos hl hA).ne' (cN_pos hl hB).ne']
    refine Real.log_le_log (cN_pos hl ?_) (cN_mul l A B)
    rw [Matrix.det_mul]; exact hA.mul hB
  have e3 : ∀ n x, Real.log (cN l (iter τ T (n + 1) x)) ≤ birkhoffSum τ φ (n + 1) x := by
    intro n x
    induction n with
    | zero => rw [iter_one, birkhoffSum_one]; exact e1 x
    | succ n ih =>
      rw [iter, birkhoffSum_succ, Pi.add_apply, Function.comp_apply]
      have := lm _ _ (hu (τ^[n + 1] x)) (hun (n + 1) x)
      linarith [e1 (τ^[n + 1] x)]
  have e4 : ∀ n x, Real.log (cN l (iter τ T (n + 1) x)⁻¹) ≤ birkhoffSum τ φ (n + 1) x := by
    intro n x
    induction n with
    | zero => rw [iter_one, birkhoffSum_one]; exact e2 x
    | succ n ih =>
      rw [iter, Matrix.mul_inv_rev, birkhoffSum_succ, Pi.add_apply, Function.comp_apply]
      have := lm _ _ (hui' (n + 1) x) (hui (τ^[n + 1] x))
      linarith [e2 (τ^[n + 1] x)]
  obtain ⟨L, hL1, hL2, hL3⟩ := kingman hτ (g := g) (φ := φ) (fun n => by
      by_cases hn : n = 0
      · subst hn; exact measurable_const
      · have : g n = fun x => Real.log (cN l (iter τ T n x)) := funext fun x => by simp [g, hn]
        rw [this]
        exact Real.measurable_log.comp ((measurable_cN l).comp
            (measurable_iter hτ.measurable hT n)))
    (measurable_const.add (measurable_const.mul ((measurable_lp.comp hT).add
      (measurable_lp.comp (measurable_matrix_inv hT)))))
    ((integrable_const _).add ((h1.add h2).const_mul _))
    (fun n k x => by
      by_cases hn : n = 0
      · subst hn; simp [g]
      by_cases hk : k = 0
      · subst hk; simp [g]
      have hnk : n + k ≠ 0 := by omega
      simp only [g, hn, hk, hnk, ite_false]
      rw [iter_add]
      have := lm _ _ (hun k (τ^[n] x)) (hun n x)
      linarith)
    (fun n x => by
      by_cases hn : n = 0
      · subst hn; simp [g]
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp only [g, hn, ite_false]
      rw [abs_le]
      refine ⟨?_, e3 n x⟩
      have h3 := Real.log_nonneg (cN_inv hl (hun (n + 1) x))
      rw [Real.log_mul (cN_pos hl (hun _ x)).ne' (cN_pos hl (hui' _ x)).ne'] at h3
      have := e4 n x
      show -(birkhoffSum τ φ (n + 1) x) ≤ Real.log (cN l (iter τ T (n + 1) x))
      linarith)
  refine ⟨L, hL1, hL2, ?_⟩
  filter_upwards [hL3] with x hx
  refine hx.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp [g, hn]

/-- the pointwise conditions at `x` for the exponents `χ` -/
structure Pt (τ : Ω → Ω) (T : Ω → Matrix (Fin m) (Fin m) ℝ) (χ : Fin m → ℝ) (x : Ω) : Prop where
  lim : ∀ i, Tendsto (fun n : ℕ => sl i (iter τ T n x) / n) atTop (𝓝 (χ i))
  t1 : Tendsto (fun n : ℕ => logPlusNorm (T (τ^[n] x)) / n) atTop (𝓝 0)
  t2 : Tendsto (fun n : ℕ => logPlusNorm (T (τ^[n] x))⁻¹ / n) atTop (𝓝 0)

/-- **the exponents exist** -/
theorem exists_exp {τ : Ω → Ω} (hτ : MeasurePreserving τ μ μ) {T : Ω → Matrix (Fin m) (Fin m) ℝ}
    (hT : Measurable T) (hu : ∀ x, IsUnit (T x).det) (h1 : Integrable (fun x =>
        logPlusNorm (T x)) μ)
    (h2 : Integrable (fun x => logPlusNorm (T x)⁻¹) μ) :
    ∃ χ : Fin m → Ω → ℝ, (∀ i, Measurable (χ i)) ∧ (∀ᵐ x ∂μ, ∀ i, χ i (τ x) = χ i x) ∧
      ∀ᵐ x ∂μ, Pt τ T (fun i => χ i x) x := by
  have h0 := fun l : Fin (m + 1) => exists_cl hτ hT hu h1 h2 (Nat.lt_succ_iff.1 l.2)
  choose L hL1 hL2 hL3 using h0
  refine ⟨fun i x => L i.succ x - L i.castSucc x, fun i => (hL1 _).sub (hL1 _), ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 hL2] with x hx i
    rw [hx, hx]
  · filter_upwards [ae_all_iff.2 hL3, tail_zero hτ h1, tail_zero hτ h2] with x hx h3 h4
    refine ⟨fun i => ?_, h3, h4⟩
    refine ((hx i.succ).sub (hx i.castSucc)).congr fun n => ?_
    rw [← sub_div]; rfl

omit [MeasurableSpace Ω] in
/-- the pointwise conditions give the hypotheses of the convergence theorem -/
theorem Pt.exists_reg {τ : Ω → Ω} {T : Ω → Matrix (Fin m) (Fin m) ℝ} {χ : Fin m → ℝ} {x : Ω}
    (hu : ∀ x, IsUnit (T x).det) (h : Pt τ T χ x) :
    ∃ (b : ℕ → OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (σ : ℕ → Fin m → ℝ),
      Reg (fun n => eM (iter τ T n x)) b σ χ ∧ Antitone χ ∧
      ∀ n i, ((iter τ T n x)ᵀ * iter τ T n x) *ᵥ ⇑(b n i) = σ n i ^ 2 • ⇑(b n i) := by
  have hun := iter_unit τ hu
  choose b σ hsv ha he using fun n => exists_sv (hun n x)
  have hl : ∀ i, Tendsto (fun n : ℕ => Real.log (σ n i) / n) atTop (𝓝 (χ i)) := fun i => by
    have h1 : Tendsto (fun n : ℕ => (Real.log (σ n i) - sl i (iter τ T n x)) / n) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ => cL m / n) (fun n => ?_)
        (tendsto_const_div_atTop_nhds_zero_nat _)
      rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, abs_sub_comm]
      exact div_le_div_of_nonneg_right (sl_sub (hun n x) (hsv n) (ha n) i) (Nat.cast_nonneg _)
    have h2 := h1.add (h.lim i)
    rw [zero_add] at h2
    refine h2.congr fun n => ?_
    rw [← add_div, sub_add_cancel]
  refine ⟨b, σ, ⟨hsv, hl, fun δ hδ => ?_⟩, fun i j hij => ?_, he⟩
  · filter_upwards [h.t1.eventually (gt_mem_nhds hδ), h.t2.eventually (gt_mem_nhds hδ),
      eventually_gt_atTop 0] with n h1 h2 hn y
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_lt_iff₀ hn0] at h1 h2
    have e1 : eM (iter τ T (n + 1) x) y = eM (T (τ^[n] x)) (eM (iter τ T n x) y) := by
      rw [iter, eM_mul]; rfl
    have e2 : eM (T (τ^[n] x))⁻¹ (eM (iter τ T (n + 1) x) y) = eM (iter τ T n x) y := by
      have : eM (T (τ^[n] x))⁻¹ * eM (iter τ T (n + 1) x) = eM (iter τ T n x) := by
        rw [← eM_mul, iter, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hu _), Matrix.one_mul]
      exact congrArg (fun F : _ →L[ℝ] EuclideanSpace ℝ (Fin m) => F y) this
    constructor
    · rw [e1]
      refine (norm_eM_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact Real.exp_le_exp.2 (by linarith)
    · conv_lhs => rw [← e2]
      refine (norm_eM_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact Real.exp_le_exp.2 (by linarith)
  · refine le_of_tendsto_of_tendsto' (hl j) (hl i) fun n => ?_
    exact div_le_div_of_nonneg_right (Real.log_le_log ((hsv n).pos _) (ha n hij))
      (Nat.cast_nonneg _)

/-- a sequence that converges along the forward and the pulled back orbit has the same limit -/
lemma lim_back {τ : Ω → Ω} (hτ : MeasurePreserving τ μ μ) {f : ℕ → Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) {h h' : Ω → ℝ} (hh : Measurable h) (hi : ∀ᵐ x ∂μ, h (τ x) = h x)
    (h1 : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (h x)))
    (h2 : ∀ᵐ x ∂μ, Tendsto (fun n => f n (τ^[n] x)) atTop (𝓝 (h' x))) : h =ᵐ[μ] h' := by
  have hin : ∀ᵐ x ∂μ, ∀ n, h (τ^[n] x) = h x := by
    refine ae_all_iff.2 fun n => ?_
    induction n with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      filter_upwards [ih, (hτ.iterate n).quasiMeasurePreserving.ae hi] with x h3 h4
      rw [Function.iterate_succ_apply', h4, h3]
  have k1 : TendstoInMeasure μ f atTop h :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hf n).aestronglyMeasurable) h1
  have k2 : TendstoInMeasure μ (fun n x => f n (τ^[n] x)) atTop h' :=
    tendstoInMeasure_of_tendsto_ae
      (fun n => ((hf n).comp (hτ.measurable.iterate n)).aestronglyMeasurable) h2
  have k3 : TendstoInMeasure μ (fun n x => f n (τ^[n] x)) atTop h := by
    intro ε hε
    refine (k1 ε hε).congr fun n => ?_
    have hs : MeasurableSet {x | ε ≤ edist (f n x) (h x)} :=
      measurableSet_le measurable_const ((hf n).edist hh)
    rw [← (hτ.iterate n).measure_preimage hs.nullMeasurableSet]
    refine measure_congr ?_
    filter_upwards [hin] with x hx
    show ε ≤ edist (f n (τ^[n] x)) (h (τ^[n] x)) ↔ ε ≤ edist (f n (τ^[n] x)) (h x)
    rw [hx n]
  exact tendstoInMeasure_ae_unique k3 k2

/-- **the exponents of the backward cocycle** -/
theorem exp_back (τ : Ω ≃ᵐ Ω) (hτ : MeasurePreserving τ μ μ) {T : Ω → Matrix (Fin m) (Fin m) ℝ}
    (hT : Measurable T) (hu : ∀ x, IsUnit (T x).det) {χ χ' : Fin m → Ω → ℝ}
    (hm : ∀ i, Measurable (χ i)) (hi : ∀ᵐ x ∂μ, ∀ i, χ i (τ x) = χ i x)
    (h1 : ∀ᵐ x ∂μ, Pt τ T (fun i => χ i x) x)
    (h2 : ∀ᵐ x ∂μ, Pt τ.symm (bk τ.toEquiv T) (fun i => χ' i x) x) :
    ∀ᵐ x ∂μ, ∀ i, χ' i x = -χ (Fin.rev i) x := by
  have hτ' : MeasurePreserving τ.symm μ μ := hτ.symm τ
  refine ae_all_iff.2 fun i => ?_
  have hi' : ∀ᵐ x ∂μ, χ (Fin.rev i) (τ.symm x) = χ (Fin.rev i) x := by
    filter_upwards [hτ'.quasiMeasurePreserving.ae hi] with x hx
    rw [← hx, τ.apply_symm_apply]
  have key := lim_back hτ' (f := fun n x => sl (Fin.rev i) (iter τ T n x) / n)
    (h := χ (Fin.rev i)) (h' := fun x => -χ' i x)
    (fun n => ((measurable_sl _).comp (measurable_iter τ.measurable hT n)).div_const _)
    (hm _) hi' (h1.mono fun x hx => hx.lim _) (h2.mono fun x hx => by
      have h3 : Tendsto (fun n : ℕ => (sl i (iter τ.symm (bk τ.toEquiv T) n x) +
          sl (Fin.rev i) (iter τ T n (τ.symm^[n] x))) / n) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n : ℕ => 2 * cL m / n) (fun n => ?_)
          (tendsto_const_div_atTop_nhds_zero_nat _)
        rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have := iter_back τ.toEquiv (T := T) n x
        rw [show iter τ.symm (bk τ.toEquiv T) n x = (iter τ T n (τ.symm^[n] x))⁻¹ from this]
        exact sl_inv (iter_unit τ hu n _) i
      have h4 := h3.sub (hx.lim i)
      rw [zero_sub] at h4
      refine h4.congr fun n => ?_
      rw [← sub_div, add_sub_cancel_left])
  filter_upwards [key] with x hx
  rw [hx, neg_neg]

end Sat19Met
end RationalBilliards
