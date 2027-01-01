/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Lyapunov.Splitting

/-!
# The good points of a cocycle

For the multiplicative ergodic theorem [Ru79].  `GoodP`: the spectral projections of the products at
a point converge.  `step_F`, `step_B`: the slow spaces are carried to each other by the cocycle.
`aem_Fl`: they are measurable (limits of resolvents).  `trans_ae`: the forward and the backward slow
spaces are transverse almost everywhere (Poincaré recurrence to a set on which the forward bound is
uniform).
-/

open Set Filter Topology MeasureTheory Matrix Ruelle79

namespace RationalBilliards
namespace Sat19Met

variable {Ω : Type*} {m : ℕ}

/-- the spectral projections converge at `x` -/
def GoodP (τ : Ω → Ω) (T : Ω → Matrix (Fin m) (Fin m) ℝ) (χ : Fin m → ℝ)
    (P : ℝ → EV m →L[ℝ] EV m) (x : Ω) : Prop :=
  ∃ (b : ℕ → OrthonormalBasis (Fin m) ℝ (EV m)) (σ : ℕ → Fin m → ℝ),
    Reg (fun n => eM (iter τ T n x)) b σ χ ∧ LimP (fun n => eM (iter τ T n x)) b χ P ∧
    ∀ n i, ((iter τ T n x)ᵀ * iter τ T n x) *ᵥ ⇑(b n i) = σ n i ^ 2 • ⇑(b n i)

open Classical in
/-- the limits of the spectral projections -/
noncomputable def PP (τ : Ω → Ω) (T : Ω → Matrix (Fin m) (Fin m) ℝ) (χ : Fin m → ℝ) (x : Ω) :
    ℝ → EV m →L[ℝ] EV m :=
  if h : ∃ P, GoodP τ T χ P x then h.choose else 0

lemma Pt.good {τ : Ω → Ω} {T : Ω → Matrix (Fin m) (Fin m) ℝ} {χ : Fin m → ℝ} {x : Ω}
    (hu : ∀ x, IsUnit (T x).det) (h : Pt τ T χ x) : GoodP τ T χ (PP τ T χ x) x ∧ Antitone χ := by
  obtain ⟨b, σ, H, ha, he⟩ := h.exists_reg hu
  obtain ⟨P, h1, h2⟩ := H.exists_lim
  have h3 : ∃ P, GoodP τ T χ P x := ⟨P, b, σ, H, ⟨h1, h2⟩, he⟩
  refine ⟨?_, ha⟩
  unfold PP
  rw [dite_eq_left h3]
  exact h3.choose_spec

/-! ### Growth and the cocycle -/

lemma growth_shift {f : ℕ → ℝ} (a : ℝ) :
    (∀ δ > 0, ∃ C : ℝ, ∀ n : ℕ, f (n + 1) ≤ C * Real.exp (n * (a + δ))) ↔
      ∀ δ > 0, ∃ C : ℝ, ∀ n : ℕ, f n ≤ C * Real.exp (n * (a + δ)) := by
  refine forall₂_congr fun δ hδ => ?_
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨max (f 0) (C * Real.exp (-(a + δ))), fun n => ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      refine (hC n).trans (le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      push_cast; ring
  · rintro ⟨C, hC⟩
    refine ⟨C * Real.exp (a + δ), fun n => (hC (n + 1)).trans (le_of_eq ?_)⟩
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast; ring

lemma GoodP.iff {τ : Ω → Ω} {T : Ω → Matrix (Fin m) (Fin m) ℝ} {χ : Fin m → ℝ}
    {P : ℝ → EV m →L[ℝ] EV m} {x : Ω} (h : GoodP τ T χ P x) (a : ℝ) (u : EV m) :
    Fl χ P a u = u ↔
      ∀ δ > 0, ∃ C : ℝ, ∀ n : ℕ, ‖eM (iter τ T n x) u‖ ≤ C * Real.exp (n * (a + δ)) := by
  obtain ⟨b, σ, H, L, -⟩ := h
  exact L.Fl_iff H a u

/-- the slow spaces are invariant -/
lemma step_F {τ : Ω → Ω} {T : Ω → Matrix (Fin m) (Fin m) ℝ} {χ : Fin m → ℝ}
    {P P₁ : ℝ → EV m →L[ℝ] EV m} {x : Ω} (h : GoodP τ T χ P x) (h₁ : GoodP τ T χ P₁ (τ x))
    (a : ℝ) (u : EV m) : Fl χ P₁ a (eM (T x) u) = eM (T x) u ↔ Fl χ P a u = u := by
  rw [h.iff, h₁.iff, ← growth_shift (f := fun n => ‖eM (iter τ T n x) u‖)]
  have : ∀ n, eM (iter τ T n (τ x)) (eM (T x) u) = eM (iter τ T (n + 1) x) u := fun n => by
    rw [iter_succ', eM_mul]; rfl
  simp only [this]

lemma eM_inv_apply {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det) (u : EV m) :
    eM A⁻¹ (eM A u) = u ∧ eM A (eM A⁻¹ u) = u := by
  constructor
  · have : eM A⁻¹ * eM A = 1 := by rw [← eM_mul, Matrix.nonsing_inv_mul _ hA, eM_one]
    exact congrArg (fun F : EV m →L[ℝ] EV m => F u) this
  · have : eM A * eM A⁻¹ = 1 := by rw [← eM_mul, Matrix.mul_nonsing_inv _ hA, eM_one]
    exact congrArg (fun F : EV m →L[ℝ] EV m => F u) this

lemma step_B {τ : Ω ≃ Ω} {T : Ω → Matrix (Fin m) (Fin m) ℝ} (hu : ∀ x, IsUnit (T x).det)
    {χ : Fin m → ℝ} {P P₁ : ℝ → EV m →L[ℝ] EV m} {x : Ω} (h : GoodP τ.symm (bk τ T) χ P x)
    (h₁ : GoodP τ.symm (bk τ T) χ P₁ (τ x)) (a : ℝ) (u : EV m) :
    Fl χ P₁ a (eM (T x) u) = eM (T x) u ↔ Fl χ P a u = u := by
  have h2 := step_F (x := τ x) h₁ (P₁ := P) (by rwa [τ.symm_apply_apply]) a (eM (T x) u)
  rw [bk, τ.symm_apply_apply, (eM_inv_apply (hu x) u).1] at h2
  exact h2.symm

/-! ### Measurability -/

section Meas

variable [MeasurableSpace Ω] {μ : Measure Ω}

lemma aem_Fl {τ : Ω → Ω} (hτ : Measurable τ) {T : Ω → Matrix (Fin m) (Fin m) ℝ} (hT : Measurable T)
    {X : Ω → Fin m → ℝ} {P : Ω → ℝ → EV m →L[ℝ] EV m} {a : Ω → ℝ} (ha : Measurable a)
    (hg : ∀ᵐ x ∂μ, GoodP τ T (X x) (P x) x) (hne : ∀ᵐ x ∂μ, ∀ i, X x i ≠ a x) :
    AEMeasurable (fun x => mE (Fl (X x) (P x) (a x))) μ := by
  let f : ℕ → Ω → Matrix (Fin m) (Fin m) ℝ := fun n x =>
    (1 + Real.exp (-(2 * n * a x)) • ((iter τ T n x)ᵀ * iter τ T n x))⁻¹
  have hf : ∀ n, Measurable (f n) := fun n => by
    have h1 := measurable_iter hτ hT n
    have h2 := measurable_matrix_mul (measurable_matrix_transpose h1) h1
    refine measurable_matrix_inv (Measurable.of_eval_matrix _ fun i j => ?_)
    have h3 : Measurable fun x => Real.exp (-(2 * n * a x)) :=
      Real.measurable_exp.comp ((ha.const_mul _).neg)
    exact measurable_const.add (h3.mul h2.eval_matrix)
  have h1 : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (mE (Fl (X x) (P x) (a x)))) := by
    filter_upwards [hg, hne] with x hx hx'
    obtain ⟨b, σ, H, L, he⟩ := hx
    refine ((continuous_mE.tendsto _).comp (L.tendsto_res H hx')).congr fun n => ?_
    exact (res_eq (he n) (Real.exp_pos _).le).symm
  refine aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun j => ?_
  refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun n x => f n x i j)
    (fun n => ((hf n).eval_matrix).aemeasurable) ?_
  filter_upwards [h1] with x hx
  exact ((continuous_apply_apply i j).tendsto _).comp hx

lemma aem_mul {M N : Ω → Matrix (Fin m) (Fin m) ℝ} (hM : AEMeasurable M μ)
    (hN : AEMeasurable N μ) : AEMeasurable (fun x => M x * N x) μ :=
  (measurable_matrix_mul (measurable_fst (α := Matrix (Fin m) (Fin m) ℝ)
    (β := Matrix (Fin m) (Fin m) ℝ)) measurable_snd).comp_aemeasurable (hM.prodMk hN)

lemma aem_add {M N : Ω → Matrix (Fin m) (Fin m) ℝ} (hM : AEMeasurable M μ)
    (hN : AEMeasurable N μ) : AEMeasurable (fun x => M x + N x) μ :=
  aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun j =>
    (aemeasurable_pi_iff.1 (aemeasurable_pi_iff.1 hM i) j).add
      (aemeasurable_pi_iff.1 (aemeasurable_pi_iff.1 hN i) j)

lemma aem_sub {M N : Ω → Matrix (Fin m) (Fin m) ℝ} (hM : AEMeasurable M μ)
    (hN : AEMeasurable N μ) : AEMeasurable (fun x => M x - N x) μ :=
  aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun j =>
    (aemeasurable_pi_iff.1 (aemeasurable_pi_iff.1 hM i) j).sub
      (aemeasurable_pi_iff.1 (aemeasurable_pi_iff.1 hN i) j)

lemma aem_inv {M : Ω → Matrix (Fin m) (Fin m) ℝ} (hM : AEMeasurable M μ) :
    AEMeasurable (fun x => (M x)⁻¹) μ :=
  (measurable_matrix_inv (measurable_id (α := Matrix (Fin m) (Fin m) ℝ))).comp_aemeasurable hM

/-- the operator norm of a matrix is measurable -/
lemma measurable_nM : Measurable fun M : Matrix (Fin m) (Fin m) ℝ => ‖eM M‖ := by
  refine Continuous.measurable (continuous_norm.comp ?_)
  exact LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).toLinearEquiv.toLinearMap

/-- Poincaré's recurrence theorem -/
lemma poinc [IsProbabilityMeasure μ] {θ : Ω → Ω} (hθ : MeasurePreserving θ μ μ) {s : Set Ω}
    (hs : NullMeasurableSet s μ) : ∀ᵐ x ∂μ, x ∈ s → ∃ᶠ n in atTop, θ^[n] x ∈ s := by
  let B : ℕ → Set Ω := fun N => ⋃ n, θ^[N + n] ⁻¹' s
  have hB : ∀ N, NullMeasurableSet (B N) μ := fun N =>
    NullMeasurableSet.iUnion fun n => hs.preimage (hθ.iterate _).quasiMeasurePreserving
  have h1 : ∀ N, B (N + 1) ⊆ B N := fun N x hx => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨n + 1, ?_⟩
    rwa [show N + (n + 1) = N + 1 + n by ring]
  have h2 : ∀ N, θ ⁻¹' (B N) = B (N + 1) := fun N => by
    ext x
    simp only [B, mem_preimage, mem_iUnion]
    refine exists_congr fun n => ?_
    rw [← Function.iterate_succ_apply, show (N + n).succ = N + 1 +
        n by simp only [Nat.succ_eq_add_one]; ring]
  have h3 : ∀ N, B (N + 1) =ᵐ[μ] B N := fun N => by
    refine ae_eq_of_subset_of_measure_ge (h1 N) ?_ (hB _) (measure_ne_top μ _)
    rw [← h2 N, hθ.measure_preimage (hB N)]
  have h4 : ∀ᵐ x ∂μ, ∀ N, (x ∈ B (N + 1) ↔ x ∈ B N) :=
    ae_all_iff.2 fun N => (h3 N).mono fun x hx => hx
  filter_upwards [h4] with x hx hxs
  have h5 : ∀ N, x ∈ B N := fun N => by
    induction N with
    | zero => exact mem_iUnion.2 ⟨0, hxs⟩
    | succ N ih => exact (hx N).2 ih
  refine frequently_atTop.2 fun N => ?_
  obtain ⟨n, hn⟩ := mem_iUnion.1 (h5 N)
  exact ⟨N + n, N.le_add_right n, hn⟩

/-- recurrence to a set with uniform bounds -/
lemma recur [IsProbabilityMeasure μ] {θ : Ω → Ω} (hθ : MeasurePreserving θ μ μ) {Z : ℕ → Ω → ℝ}
    (hZ : ∀ j, AEMeasurable (Z j) μ) (hb : ∀ᵐ x ∂μ, ∃ K : ℕ, ∀ j, Z j x ≤ K) :
    ∀ᵐ x ∂μ, ∃ K : ℕ, ∃ᶠ n in atTop, ∀ j, Z j (θ^[n] x) ≤ K := by
  have h1 : ∀ K : ℕ, NullMeasurableSet {x | ∀ j, Z j x ≤ K} μ := fun K => by
    have : {x | ∀ j, Z j x ≤ K} = ⋂ j, {x | Z j x ≤ K} := by ext x; simp
    rw [this]
    exact NullMeasurableSet.iInter fun j => nullMeasurableSet_le (hZ j) aemeasurable_const
  have h2 := ae_all_iff.2 fun K : ℕ => poinc hθ (h1 K)
  filter_upwards [hb, h2] with x ⟨K, hK⟩ h3
  exact ⟨K, h3 K hK⟩

end Meas

/-! ### Transversality -/

variable {k : ℕ}

/-- the forward projections -/
noncomputable def Pf (τ : Ω ≃ Ω) (T : Ω → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (X : Ω → Fin (k + 1) → ℝ) (x : Ω) := PP τ T (X x) x

/-- the backward projections -/
noncomputable def Pb (τ : Ω ≃ Ω) (T : Ω → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (X : Ω → Fin (k + 1) → ℝ) (x : Ω) := PP τ.symm (bk τ T) (bx (X x)) x

/-- the good points, before transversality -/
structure G0 (τ : Ω ≃ Ω) (T : Ω → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (X : Ω → Fin (k + 1) → ℝ) (x : Ω) : Prop where
  anti : Antitone (X x)
  gf : GoodP τ T (X x) (Pf τ T X x) x
  gb : GoodP τ.symm (bk τ T) (bx (X x)) (Pb τ T X x) x
  inv : X (τ x) = X x

variable {τ : Ω ≃ Ω} {T : Ω → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {X : Ω → Fin (k + 1) → ℝ}

lemma G0.stepF {x : Ω} (h : G0 τ T X x) (h₁ : G0 τ T X (τ x)) (r : ℕ) (u : EV (k + 1)) :
    FF (X (τ x)) (Pf τ T X (τ x)) r (eM (T x) u) = eM (T x) u ↔
      FF (X x) (Pf τ T X x) r u = u := by
  have h2 := h₁.gf
  rw [h.inv] at h2 ⊢
  exact step_F h.gf h2 _ u

lemma G0.stepB (hu : ∀ x, IsUnit (T x).det) {x : Ω} (h : G0 τ T X x) (h₁ : G0 τ T X (τ x)) (r : ℕ)
    (u : EV (k + 1)) : BB (X (τ x)) (Pb τ T X (τ x)) r (eM (T x) u) = eM (T x) u ↔
      BB (X x) (Pb τ T X x) r u = u := by
  have h2 := h₁.gb
  rw [h.inv] at h2 ⊢
  exact step_B hu h.gb h2 _ u

/-- the backward orbit of a vector of a forward slow space -/
lemma orbF (hu : ∀ x, IsUnit (T x).det) {x : Ω} (h : ∀ n, G0 τ T X (τ.symm^[n] x)) (r : ℕ)
    {u : EV (k + 1)} (hx : FF (X x) (Pf τ T X x) r u = u) (n : ℕ) :
    X (τ.symm^[n] x) = X x ∧
    FF (X (τ.symm^[n] x)) (Pf τ T X (τ.symm^[n] x)) r (eM (iter τ.symm (bk τ T) n x) u) =
      eM (iter τ.symm (bk τ T) n x) u := by
  induction n with
  | zero => refine ⟨rfl, ?_⟩; simpa [iter, eM_one] using hx
  | succ n ih =>
    have e : τ (τ.symm^[n + 1] x) = τ.symm^[n] x := by
      rw [Function.iterate_succ_apply', τ.apply_symm_apply]
    have h1 := (h (n + 1)).inv
    rw [e] at h1
    refine ⟨h1.symm.trans ih.1, ?_⟩
    refine ((h (n + 1)).stepF (by rw [e]; exact h n) r _).1 ?_
    have h2 : eM (T (τ.symm^[n + 1] x)) (eM (iter τ.symm (bk τ T) (n + 1) x) u) =
        eM (iter τ.symm (bk τ T) n x) u := by
      rw [iter, eM_mul, bk, ← Function.iterate_succ_apply' τ.symm n x]
      exact (eM_inv_apply (hu _) _).2
    rw [h2, e]
    exact ih.2

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **the forward and the backward slow spaces are transverse** -/
theorem trans_ae (τ : Ω ≃ᵐ Ω) (hτ : MeasurePreserving τ μ μ) (hT : Measurable T)
    (hu : ∀ x, IsUnit (T x).det) (hX : Measurable X) (hg : ∀ᵐ x ∂μ, G0 τ.toEquiv T X x) :
    ∀ᵐ x ∂μ, ∀ r u, FF (X x) (Pf τ.toEquiv T X x) r u = u →
      BB (X x) (Pb τ.toEquiv T X x) r u = u → u = 0 := by
  have hτ' : MeasurePreserving τ.symm μ μ := hτ.symm τ
  refine ae_all_iff.2 fun r => ?_
  let a : Ω → ℝ := fun x => lv (X x) r - gap (X x) / 2
  let e : Ω → ℝ := fun x => gap (X x) / 16
  have hgm : Measurable fun x => gap (X x) := measurable_gap.comp hX
  have ham : Measurable a := ((measurable_lv r).comp hX).sub (hgm.div_const _)
  have hem : Measurable e := hgm.div_const _
  let Z : ℕ → Ω → ℝ := fun j x =>
    ‖eM (iter τ T j x * mE (FF (X x) (Pf τ.toEquiv T X x) r))‖ * Real.exp (-(j * (a x + e x)))
  have hF : AEMeasurable (fun x => mE (FF (X x) (Pf τ.toEquiv T X x) r)) μ := by
    refine aem_Fl τ.measurable hT ham (hg.mono fun x hx => hx.gf) (hg.mono fun x hx i h => ?_)
    have h1 := (aF_iff hx.anti r i).1 h.le
    have := gap_pos (χ := X x)
    rcases lv_sep hx.anti r i with h2 | h2
    · have h3 : X x i = lv (X x) r - gap (X x) / 2 := h
      linarith
    · linarith
  have hZ : ∀ j, AEMeasurable (Z j) μ := fun j => by
    refine (measurable_nM.comp_aemeasurable
      (aem_mul (measurable_iter τ.measurable hT j).aemeasurable hF)).mul ?_
    exact (Real.measurable_exp.comp ((ham.add hem).const_mul _).neg).aemeasurable
  have hb : ∀ᵐ x ∂μ, ∃ K : ℕ, ∀ j, Z j x ≤ K := by
    filter_upwards [hg] with x hx
    obtain ⟨b, σ, H, L, -⟩ := hx.gf
    have he : 0 < e x := by
      have := gap_pos (χ := X x); show 0 < gap (X x) / 16; linarith
    obtain ⟨C, hC, hCn⟩ := L.upper H (a x) he
    obtain ⟨K, hK⟩ := exists_nat_ge C
    refine ⟨K, fun j => le_trans ?_ hK⟩
    have h1 : ‖eM (iter τ T j x * mE (FF (X x) (Pf τ.toEquiv T X x) r))‖ ≤
        C * Real.exp (j * (a x + e x)) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
      rw [eM_mul, eM_mE]
      refine (hCn j (FF (X x) (Pf τ.toEquiv T X x) r z)
        ((L.Fl_eq_iff _ _).1 (L.Fl_idem _ z))).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2 := L.Fl_symm (a x) z (FF (X x) (Pf τ.toEquiv T X x) r z)
      have h3 : FF (X x) (Pf τ.toEquiv T X x) r (FF (X x) (Pf τ.toEquiv T X x) r z) =
        FF (X x) (Pf τ.toEquiv T X x) r z := L.Fl_idem _ z
      have h4 : inner ℝ (FF (X x) (Pf τ.toEquiv T X x) r z) (FF (X x) (Pf τ.toEquiv T X x) r z) =
          inner ℝ z (FF (X x) (Pf τ.toEquiv T X x) r z) := by
        refine h2.trans ?_
        exact congrArg _ h3
      rw [real_inner_self_eq_norm_sq] at h4
      have h5 := real_inner_le_norm z (FF (X x) (Pf τ.toEquiv T X x) r z)
      by_contra h6
      push Not at h6
      nlinarith [norm_nonneg z]
    calc Z j x ≤ C * Real.exp (j * (a x + e x)) * Real.exp (-(j * (a x + e x))) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = C := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have horb : ∀ᵐ x ∂μ, ∀ n, G0 τ.toEquiv T X (τ.symm^[n] x) :=
    ae_all_iff.2 fun n => (hτ'.iterate n).quasiMeasurePreserving.ae hg
  filter_upwards [recur hτ' hZ hb, horb] with x ⟨K, hK⟩ hx u huF huB
  have hx0 : G0 τ.toEquiv T X x := hx 0
  have hgp := gap_pos (χ := X x)
  obtain ⟨C, hC⟩ := (hx0.gb.iff _ u).1 huB (gap (X x) / 16) (by linarith)
  by_contra hu0
  have hu1 : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hlim : Tendsto (fun n : ℕ => (K : ℝ) * C * Real.exp (-((n : ℝ) * (gap (X x) / 8)))) atTop
      (𝓝 ((K : ℝ) * C * 0)) := by
    refine Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)
  rw [mul_zero] at hlim
  obtain ⟨n, hn1, hn2⟩ := (hK.and_eventually (hlim.eventually (gt_mem_nhds hu1))).exists
  obtain ⟨hXn, hFn⟩ := orbF hu hx r huF n
  set y := τ.symm^[n] x with hy
  set w := eM (iter τ.symm (bk τ.toEquiv T) n x) u with hw
  have h1 : eM (iter τ T n y) w = u := by
    have h2 := iter_back τ.toEquiv (T := T) n x
    have h3 : w = eM (iter τ T n y)⁻¹ u := by rw [hw]; exact congrArg (fun M => eM M u) h2
    rw [h3]
    exact (eM_inv_apply (iter_unit τ hu n y) u).2
  have h2 := hn1 n
  have h3 : ‖u‖ ≤ ‖eM (iter τ T n y * mE (FF (X y) (Pf τ.toEquiv T X y) r))‖ * ‖w‖ := by
    have h4 : eM (iter τ T n y * mE (FF (X y) (Pf τ.toEquiv T X y) r)) w = u := by
      rw [eM_mul, eM_mE]
      show eM (iter τ T n y) (FF (X y) (Pf τ.toEquiv T X y) r w) = u
      have h5 : FF (X y) (Pf τ.toEquiv T X y) r w = w := hFn
      rw [h5, h1]
    conv_lhs => rw [← h4]
    exact ContinuousLinearMap.le_opNorm _ _
  have hay : a y + e y = lv (X x) r - gap (X x) / 2 + gap (X x) / 16 := by
    show lv (X y) r - gap (X y) / 2 + gap (X y) / 16 = _
    rw [show X y = X x from hXn]
  have h4 : ‖eM (iter τ T n y * mE (FF (X y) (Pf τ.toEquiv T X y) r))‖ ≤
      K * Real.exp (n * (a y + e y)) := by
    have h5 : Z n y ≤ K := h2
    have h6 : ‖eM (iter τ T n y * mE (FF (X y) (Pf τ.toEquiv T X y) r))‖ =
        Z n y * Real.exp (n * (a y + e y)) := by
      show _ = _ * Real.exp (-(n * (a y + e y))) * _
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [h6]
    exact mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
  have h5 : ‖u‖ ≤ (K : ℝ) * C * Real.exp (-((n : ℝ) * (gap (X x) / 8))) := by
    refine h3.trans ((mul_le_mul h4 (hC n) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_))
    rw [hay]
    calc _ = (K : ℝ) * C * (Real.exp (n * (lv (X x) r - gap (X x) / 2 + gap (X x) / 16)) *
          Real.exp (n * (-lv (X x) r + gap (X x) / 4 + gap (X x) / 16))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  linarith

end Sat19Met
end RationalBilliards
