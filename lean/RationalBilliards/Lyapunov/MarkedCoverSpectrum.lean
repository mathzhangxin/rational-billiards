/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Lyapunov.HodgeChartComparison
import RationalBilliards.Hodge.StarAlongFlow
import RationalBilliards.Lyapunov.MultiplicativeErgodic
import RationalBilliards.Axioms.ExternalCited

/-!
# The Lyapunov spectrum on `𝒱_a` for the constructed marked cover

`Lyapunov/ChartSpectrum.lean` constructs `KZ.Spectrum` for a cover with a symplectic model.  Here it
is
constructed for the marked cover of `MarkedCover/ConstructionGeometry.lean`, without the symplectic
form and without the
Hodge star, from the multiplicative ergodic theorem (`Sat19Met.met`, a theorem) in the frames
`Gm^{-1/2}`:

* `exists_frame`: a Borel Hodge-orthonormal frame of `𝒱_a`;
* `exists_coc`: the cocycle of `a_1` in this frame along a Borel section, bounded with its inverse;
* `exists_spec`: the spectrum, with the rates of the classes of `𝒱_a` on almost every orbit;
* **`no_const`**: no nonzero class of `𝒱_a` has constant Hodge norm along almost every orbit, by
  [Fi17, Corollary 1.3 (i)] (the existing axiom `Fi17.no_zero_exponents`).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat19St

open Dynamics Moduli Thm18 Sat11Top Sec13 Sat13 Cx TauCeti.RiemannSurface Sat19Com Sat17 Ruelle79

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}

variable {μ : Measure (unitAreaLocus A)} (C : CovDat (mkData 𝔐) μ)

/-- the energy in time `t` is at most `e^{2|t|}` times the energy -/
lemma nq_le (q : C.mc.Mt) (t : ℝ) (b : Fin C.mc.V₀.N → ℝ) :
    nq C (SL2.aSL t • q) b ≤ Real.exp |t| * nq C q b := by
  have h1 := move1 C t q (Va C b) (x := 0) (Submodule.zero_mem _)
  rw [add_zero] at h1
  have h2 := (cj (ν := nu C q)).abs_c (FL C q (Va C b))
  have h3 : en (cL (nu C q)) t (FL C q (Va C b)) ≤ Real.exp (2 * |t|) * ‖FL C q (Va C b)‖ ^ 2 := by
    unfold en
    rw [abs_le] at h2
    have h4 : Real.exp (2 * |t|) = Real.cosh (2 * t) + |Real.sinh (2 * t)| := by
      rw [Real.abs_sinh, ← Real.cosh_abs (2 * t), abs_mul, abs_two, Real.cosh_add_sinh]
    rw [h4]
    nlinarith [abs_nonneg (Real.sinh (2 * t)), le_abs_self (Real.sinh (2 * t)),
      neg_abs_le (Real.sinh (2 * t)), sq_nonneg ‖FL C q (Va C b)‖,
      mul_nonneg (sub_nonneg.2 (le_abs_self (Real.sinh (2 * t))))
        (by linarith : (0 : ℝ) ≤ ‖FL C q (Va C b)‖ ^ 2 +
          inner ℝ (cL (nu C q) (FL C q (Va C b))) (FL C q (Va C b))),
      mul_nonneg (by linarith [neg_abs_le (Real.sinh (2 * t))] :
          (0 : ℝ) ≤ |Real.sinh (2 * t)| + Real.sinh (2 * t))
        (by linarith : (0 : ℝ) ≤ ‖FL C q (Va C b)‖ ^ 2 -
          inner ℝ (cL (nu C q) (FL C q (Va C b))) (FL C q (Va C b)))]
  have h5 : Real.exp (2 * |t|) = Real.exp |t| ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h5, ← mul_pow] at h3
  exact abs_le_of_sq_le_sq' (h1.trans h3) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) |>.2

section Sq

open scoped MatrixOrder Matrix.Norms.L2Operator

lemma exists_sqrt {T : Type*} [MeasurableSpace T] {N : ℕ} {G : T → Matrix (Fin N) (Fin N) ℝ}
    (hm : Measurable G) (hG : ∀ q, (G q).PosDef) {f : T → (Fin N → ℝ) → ℝ} (hf0 : ∀ q b, 0 ≤ f q b)
    (hf : ∀ q b, f q b ^ 2 = b ⬝ᵥ (G q *ᵥ b)) :
    ∃ S : T → Matrix (Fin N) (Fin N) ℝ, Measurable S ∧ (∀ q, IsUnit (S q).det) ∧
      ∀ q b, Ruelle79.eucl (S q *ᵥ b) = f q b := by
  refine ⟨fun q => CFC.sqrt (G q), Sat13.Frame.measurable_sqrtM.comp hm, fun q => ?_, fun q b => ?_⟩
  · have hSS := CFC.sqrt_mul_sqrt_self (G q) (Matrix.nonneg_iff_posSemidef.2 (hG q).posSemidef)
    have : IsUnit (CFC.sqrt (G q) * CFC.sqrt (G q)).det := by
      rw [hSS]; exact (Matrix.isUnit_iff_isUnit_det _).1 (hG q).isUnit
    rw [Matrix.det_mul] at this
    exact isUnit_of_mul_isUnit_left this
  · have hSS := CFC.sqrt_mul_sqrt_self (G q) (Matrix.nonneg_iff_posSemidef.2 (hG q).posSemidef)
    have hS0 : (CFC.sqrt (G q)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (G q))
    have hSt : (CFC.sqrt (G q))ᵀ = CFC.sqrt (G q) := by
      have := hS0.1
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have h1 : (CFC.sqrt (G q) *ᵥ b) ⬝ᵥ (CFC.sqrt (G q) *ᵥ b) = f q b ^ 2 := by
      rw [hf, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSt, Matrix.mulVec_mulVec, hSS,
        dotProduct_comm]
    rw [Ruelle79.eucl, h1, Real.sqrt_sq (hf0 q b)]

end Sq

/-- **a Borel Hodge-orthonormal frame of `𝒱_a`**, as the matrix of the coordinates -/
theorem exists_frame : ∃ S : C.mc.Mt → Matrix (Fin C.mc.V₀.N) (Fin C.mc.V₀.N) ℝ, Measurable S ∧
    (∀ q, IsUnit (S q).det) ∧ ∀ q b, Ruelle79.eucl (S q *ᵥ b) = nq C q b := by
  have hG : ∀ q, (Gm C q).PosDef := fun p => by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun a ha => ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext i j
      exact real_inner_comm (FL C p (Va C (Pi.single i 1))) (FL C p (Va C (Pi.single j 1)))
    · rw [star_trivial, ← nq_sq]
      have := nq_pos C p ha
      positivity
  exact exists_sqrt (Gm_cont C).measurable hG (nq_nonneg C) (nq_sq C)

lemma rA_det (γ : C.mc.Γ) : IsUnit (LinearMap.toMatrix' (rA C γ)).det := by
  obtain ⟨p⟩ := C.mc.neMt
  have h := congrArg Matrix.det (Gm_deck C γ p)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  exact isUnit_iff_ne_zero.2 fun h' => by
    rw [h', mul_zero] at h; exact (Gm_det_pos C p).ne h

lemma rA_mul (γ γ' : C.mc.Γ) (b : Fin C.mc.V₀.N → ℝ) :
    rA C γ (rA C γ' b) = rA C (γ * γ') b := by
  have h1 := absP_rho C γ (C.mc.ρ γ' (C.mc.V₀.vec b 0))
  have h2 : rA C (γ * γ') b = C.mc.V₀.absP (C.mc.ρ (γ * γ') (C.mc.V₀.vec b 0)) := rfl
  rw [h2, map_mul]
  exact h1.symm

lemma nq_deck (γ : C.mc.Γ) (p : C.mc.Mt) (b : Fin C.mc.V₀.N → ℝ) :
    nq C (γ • p) (rA C γ b) = nq C p b := Va_deck C γ p b

open Classical in
/-- **the cocycle of `a_1` on `𝒱_a` in Hodge frames along a Borel section** (tex 786, 805–812) -/
theorem coc_abs (G : MarkedCover (g := g) (κ := κ) μ) {N : ℕ}
    {ra : G.Γ → (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)} (hrm : ∀ γ γ' b, ra γ (ra γ' b) = ra (γ * γ') b)
    (hr1 : ∀ b, ra 1 b = b) (hrd : ∀ γ, IsUnit (LinearMap.toMatrix' (ra γ)).det)
    {nn : G.Mt → (Fin N → ℝ) → ℝ} (hnd : ∀ γ p b, nn (γ • p) (ra γ b) = nn p b)
    (hnl : ∀ q (t : ℝ) b, nn (SL2.aSL t • q) b ≤ Real.exp |t| * nn q b)
    {S : G.Mt → Matrix (Fin N) (Fin N) ℝ} (hSm : Measurable S)
    (hSu : ∀ q, IsUnit (S q).det) (hSe : ∀ q b, Ruelle79.eucl (S q *ᵥ b) = nn q b)
    {σ : unitAreaLocus A → G.Mt} (hσ : Measurable σ)
    (hσ' : ∀ x ∈ μ.support, G.pr (σ x) = x) :
    ∃ T : unitAreaLocus A → Matrix (Fin N) (Fin N) ℝ, Measurable T ∧
      (∀ x, IsUnit (T x).det) ∧ (∀ x c, Ruelle79.eucl (T x *ᵥ c) ≤ Real.exp 1 * Ruelle79.eucl c) ∧
      (∀ x c, Ruelle79.eucl ((T x)⁻¹ *ᵥ c) ≤ Real.exp 1 * Ruelle79.eucl c) ∧
      ∀ x, Sat19Br.Sng G x → ∀ (n : ℕ) c,
        Ruelle79.eucl (iter (fun y => SL2.aSL 1 • y) T n x *ᵥ (S (σ x) *ᵥ c)) =
          nn (SL2.aSL n • σ x) c := by
  let E : G.Γ → Set (unitAreaLocus A) := fun γ =>
    {x | γ • SL2.aSL 1 • σ x = σ (SL2.aSL 1 • x)}
  let γf : unitAreaLocus A → G.Γ := fun x => if h : ∃ γ, x ∈ E γ then h.choose else 1
  let R : G.Γ → Matrix (Fin N) (Fin N) ℝ := fun γ =>
    LinearMap.toMatrix' (ra γ)
  let T : unitAreaLocus A → Matrix (Fin N) (Fin N) ℝ := fun x =>
    if ∃ γ, x ∈ E γ then S (σ (SL2.aSL 1 • x)) * R (γf x) * (S (σ x))⁻¹ else 1
  have hcΓ : Countable G.Γ := G.countΓ
  have hγf : ∀ x, (∃ γ, x ∈ E γ) → γf x • SL2.aSL 1 • σ x = σ (SL2.aSL 1 • x) := fun x h => by
    simp only [γf, h, ↓reduceDIte]; exact h.choose_spec
  have hact : ∀ h : SL(2, ℝ), Continuous fun p : G.Mt => h • p := fun h =>
    G.act_cont.comp (continuous_const.prodMk continuous_id)
  have hσ1 : Measurable fun x => σ (SL2.aSL 1 • x) :=
    hσ.comp (continuous_const_smul (SL2.aSL 1)).measurable
  have hEm : ∀ γ, MeasurableSet (E γ) := fun γ =>
    measurableSet_eq_fun ((((G.deck_cont γ).comp (hact _)).measurable).comp hσ) hσ1
  have hEU : MeasurableSet {x | ∃ γ, x ∈ E γ} := by
    have : {x | ∃ γ, x ∈ E γ} = ⋃ γ, E γ := by ext x; simp
    rw [this]; exact MeasurableSet.iUnion hEm
  let mΓ : MeasurableSpace G.Γ := ⊤
  have hγm : Measurable γf := by
    refine measurable_to_countable' fun γ => ?_
    have h1 : γf ⁻¹' {γ} = E γ ∪ ({x | ∃ γ, x ∈ E γ}ᶜ ∩ {_x | γ = 1}) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff,
        mem_ofPred_eq]
      constructor
      · intro h
        by_cases hx : ∃ γ, x ∈ E γ
        · left; have := hγf x hx; rw [h] at this; exact this
        · right; refine ⟨hx, ?_⟩
          rw [← h]; simp only [γf, hx, ↓reduceDIte]
      · rintro (h | ⟨h1, h2⟩)
        · have h1 : γf x • SL2.aSL 1 • σ x = γ • SL2.aSL 1 • σ x := (hγf x ⟨γ, h⟩).trans h.symm
          have h2 := G.deck_free (γ⁻¹ * γf x) (SL2.aSL 1 • σ x) (by
            rw [mul_smul, h1, inv_smul_smul])
          exact (inv_mul_eq_one.1 h2).symm
        · simp only [γf, h1, ↓reduceDIte, h2]
    rw [h1]
    exact (hEm γ).union (hEU.compl.inter (MeasurableSet.const _))
  have hTm : Measurable T := by
    refine Measurable.ite hEU ?_ measurable_const
    have h1 : Measurable fun x => R (γf x) := (measurable_from_top (f := R)).comp hγm
    exact Sat13.Frame.measurable_mul (Sat13.Frame.measurable_mul (hSm.comp hσ1) h1)
      (measurable_inv_comp (hSm.comp hσ))
  -- the transport
  have hT : ∀ x, (∃ γ, x ∈ E γ) → ∀ b,
      T x *ᵥ (S (σ x) *ᵥ b) = S (σ (SL2.aSL 1 • x)) *ᵥ ra (γf x) b := fun x h b => by
    have h1 : T x = S (σ (SL2.aSL 1 • x)) * R (γf x) * (S (σ x))⁻¹ := ite_eq_left h
    have h2 : (S (σ x))⁻¹ *ᵥ (S (σ x) *ᵥ b) = b := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hSu _), Matrix.one_mulVec]
    rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2]
    simp only [R, LinearMap.toMatrix'_mulVec]
  have hTn : ∀ x, (∃ γ, x ∈ E γ) → ∀ b,
      Ruelle79.eucl (T x *ᵥ (S (σ x) *ᵥ b)) = nn (SL2.aSL 1 • σ x) b := fun x h b => by
    rw [hT x h, hSe, ← hγf x h, hnd]
  have hTu : ∀ x, IsUnit (T x).det := fun x => by
    by_cases h : ∃ γ, x ∈ E γ
    · have h1 : T x = S (σ (SL2.aSL 1 • x)) * R (γf x) * (S (σ x))⁻¹ := ite_eq_left h
      rw [h1, Matrix.det_mul, Matrix.det_mul]
      exact ((hSu _).mul (hrd _)).mul (Matrix.isUnit_nonsing_inv_det _ (hSu _))
    · have h1 : T x = 1 := ite_eq_right h
      rw [h1, Matrix.det_one]; exact isUnit_one
  have hsurj : ∀ q c, ∃ b, c = S q *ᵥ b := fun q c => ⟨(S q)⁻¹ *ᵥ c, by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hSu _), Matrix.one_mulVec]⟩
  have he : ∀ v : Fin N → ℝ, Ruelle79.eucl v ≤ Real.exp 1 * Ruelle79.eucl v := fun v =>
    le_mul_of_one_le_left (Ruelle79.eucl_nonneg v) (Real.one_le_exp zero_le_one)
  refine ⟨T, hTm, hTu, fun x c => ?_, fun x c => ?_, fun x hx n c => ?_⟩
  · by_cases h : ∃ γ, x ∈ E γ
    · obtain ⟨b, rfl⟩ := hsurj (σ x) c
      rw [hTn x h, hSe]
      have := hnl (σ x) 1 b
      rwa [abs_one] at this
    · have h1 : T x = 1 := ite_eq_right h
      rw [h1, Matrix.one_mulVec]; exact he c
  · by_cases h : ∃ γ, x ∈ E γ
    · obtain ⟨b, hb⟩ := hsurj (σ x) ((T x)⁻¹ *ᵥ c)
      have h1 : c = T x *ᵥ (S (σ x) *ᵥ b) := by
        rw [← hb, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hTu x), Matrix.one_mulVec]
      rw [hb, h1, hTn x h, hSe]
      have := hnl (SL2.aSL 1 • σ x) (-1) b
      rwa [smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul, abs_neg, abs_one] at this
    · have h1 : T x = 1 := ite_eq_right h
      rw [h1, inv_one, Matrix.one_mulVec]; exact he c
  · have hit : ∀ n : ℕ, (fun y : unitAreaLocus A => SL2.aSL 1 • y)^[n] x = SL2.aSL n • x := by
      intro n
      induction n with
      | zero => simp [SL2.aSL_zero]
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, smul_smul, SL2.aSL_mul]
        push_cast; rw [add_comm]
    have key : ∀ n : ℕ, ∃ γ : G.Γ, γ • SL2.aSL n • σ x = σ (SL2.aSL n • x) ∧
        iter (fun y => SL2.aSL 1 • y) T n x *ᵥ (S (σ x) *ᵥ c) =
          S (σ (SL2.aSL n • x)) *ᵥ ra γ c := by
      intro n
      induction n with
      | zero =>
        refine ⟨1, by simp [SL2.aSL_zero], ?_⟩
        rw [hr1, iter, Matrix.one_mulVec]; simp [SL2.aSL_zero]
      | succ n ih =>
        obtain ⟨γ, h1, h2⟩ := ih
        have hy := hx.smul (SL2.aSL n)
        have h3 : ∃ γ, SL2.aSL n • x ∈ E γ :=
          (hy.smul (SL2.aSL 1)).fib (by rw [G.pr_smul, hσ' _ hy.1])
            (hσ' _ (hy.smul (SL2.aSL 1)).1)
        have h4 : SL2.aSL ((n + 1 : ℕ) : ℝ) = SL2.aSL 1 * SL2.aSL n := by
          rw [SL2.aSL_mul]; push_cast; rw [add_comm]
        refine ⟨γf (SL2.aSL n • x) * γ, ?_, ?_⟩
        · rw [h4, mul_smul, mul_smul, mul_smul, G.deck_comm γ, h1, hγf _ h3]
        · rw [iter, hit, ← Matrix.mulVec_mulVec, h2, hT _ h3, hrm, h4, mul_smul]
    obtain ⟨γ, h1, h2⟩ := key n
    rw [h2, hSe, ← h1, hnd]

/-- the cocycle on the constructed cover -/
theorem exists_coc {S : C.mc.Mt → Matrix (Fin C.mc.V₀.N) (Fin C.mc.V₀.N) ℝ} (hSm : Measurable S)
    (hSu : ∀ q, IsUnit (S q).det) (hSe : ∀ q b, Ruelle79.eucl (S q *ᵥ b) = nq C q b)
    {σ : unitAreaLocus A → C.mc.Mt} (hσ : Measurable σ)
    (hσ' : ∀ x ∈ μ.support, C.mc.pr (σ x) = x) :
    ∃ T : unitAreaLocus A → Matrix (Fin C.mc.V₀.N) (Fin C.mc.V₀.N) ℝ, Measurable T ∧
      (∀ x, IsUnit (T x).det) ∧ (∀ x c, Ruelle79.eucl (T x *ᵥ c) ≤ Real.exp 1 * Ruelle79.eucl c) ∧
      (∀ x c, Ruelle79.eucl ((T x)⁻¹ *ᵥ c) ≤ Real.exp 1 * Ruelle79.eucl c) ∧
      ∀ x, Sat19Br.Sng C.mc x → ∀ (n : ℕ) c,
        Ruelle79.eucl (iter (fun y => SL2.aSL 1 • y) T n x *ᵥ (S (σ x) *ᵥ c)) =
          nq C (SL2.aSL n • σ x) c :=
  coc_abs C.mc (rA_mul C) (fun b => by
    show C.mc.V₀.absP (C.mc.ρ 1 (C.mc.V₀.vec b 0)) = b
    rw [map_one]; exact C.mc.V₀.absP_vec b 0) (rA_det C) (nq_deck C) (nq_le C) hSm hSu hSe hσ hσ'

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction {r : ℝ // 0 < r} X] in
/-- a class with a given rate along the integers has this forward exponent along all return times,
read in the chart (tex 488–492, 812) -/
theorem fwd_exp {x : unitAreaLocus A}
    {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))} {f : ℝ → ℝ}
    (hf : ∀ t, 0 < f t) (hle : ∀ s t, f s ≤ Real.exp |s - t| * f t) {U : Set X}
    (hU : IsOpen U) (hxU : (x : X) ∈ U) {Cc : ℝ} {v : Fin (abelianPeriodDim g m) → ℝ}
    (hcmp : ∀ t : ℝ, SL2.aSL t • (x : X) ∈ U →
      ∀ M, KZ.IsCocycleMatrix e e (SL2.aSL t) (x : X) M →
        f t ≤ Cc * Metric.infDist (M.mulVec v) (KZ.relDirections A e (x : X) : Set _) ∧
        Metric.infDist (M.mulVec v) (KZ.relDirections A e (x : X) : Set _) ≤ Cc * f t) {lam : ℝ}
    (hrate : Tendsto (fun n : ℕ => Real.log (f n) / n) atTop (𝓝 lam)) :
    KZ.HasForwardExponent A e (x : X) v lam := by
  intro t M ht hret hM
  have hfl : Tendsto (fun k => ⌊t k⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp ht
  have h1 : Tendsto (fun k => Real.log (f (⌊t k⌋₊ : ℝ)) / (⌊t k⌋₊ : ℝ)) atTop (𝓝 lam) :=
    hrate.comp hfl
  have h2 : Tendsto (fun k => (⌊t k⌋₊ : ℝ) / t k) atTop (𝓝 1) :=
    (tendsto_nat_floor_div_atTop (R := ℝ)).comp ht
  have h3 := h1.mul h2
  rw [mul_one] at h3
  have hdiff : Tendsto (fun k => (Real.log (Metric.infDist ((M k).mulVec v)
      (KZ.relDirections A e (x : X) : Set _)) - Real.log (f (⌊t k⌋₊ : ℝ))) / t k)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun k => (|Real.log Cc| + 1) / t k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [ht.eventually_gt_atTop 0, hret.eventually (hU.mem_nhds hxU), hM]
      with k hk hkU hkM
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hk]
    refine div_le_div_of_nonneg_right ?_ hk.le
    obtain ⟨c1, c2⟩ := hcmp (t k) hkU (M k) hkM
    have hp1 : 0 < f (t k) := hf _
    have hp2 : 0 < f (⌊t k⌋₊ : ℝ) := hf _
    set d := Metric.infDist ((M k).mulVec v) (KZ.relDirections A e (x : X) : Set _)
    have hd0 : 0 ≤ d := Metric.infDist_nonneg
    have hCd : 0 < Cc * d := hp1.trans_le c1
    have hd : 0 < d := lt_of_le_of_ne hd0 fun h => by
      rw [← h, mul_zero] at hCd; exact lt_irrefl _ hCd
    have hC : 0 < Cc := (pos_iff_pos_of_mul_pos hCd).2 hd
    have l1 : Real.log (f (t k)) ≤ Real.log Cc + Real.log d := by
      rw [← Real.log_mul hC.ne' hd.ne']; exact Real.log_le_log hp1 c1
    have l2 : Real.log d ≤ Real.log Cc + Real.log (f (t k)) := by
      rw [← Real.log_mul hC.ne' hp1.ne']; exact Real.log_le_log hd c2
    have hfl1 : |t k - (⌊t k⌋₊ : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [Nat.floor_le hk.le, Nat.lt_floor_add_one (t k)]
    have l3 : Real.log (f (t k)) ≤ 1 + Real.log (f (⌊t k⌋₊ : ℝ)) := by
      have h := Real.log_le_log hp1 (hle (t k) (⌊t k⌋₊ : ℝ))
      rw [Real.log_mul (Real.exp_pos _).ne' hp2.ne', Real.log_exp] at h
      linarith
    have l4 : Real.log (f (⌊t k⌋₊ : ℝ)) ≤ 1 + Real.log (f (t k)) := by
      have h := Real.log_le_log hp2 (hle (⌊t k⌋₊ : ℝ) (t k))
      rw [Real.log_mul (Real.exp_pos _).ne' hp1.ne', Real.log_exp, abs_sub_comm] at h
      linarith
    rw [abs_le]
    constructor <;> linarith [le_abs_self (Real.log Cc)]
  have h4 := hdiff.add h3
  rw [zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0, hfl.eventually_gt_atTop 0] with k hk hk'
  have hk'' : (⌊t k⌋₊ : ℝ) ≠ 0 := by exact_mod_cast hk'.ne'
  field_simp
  ring

set_option maxHeartbeats 1000000 in
/-- **the Lyapunov spectrum on `𝒱_a`** (tex 488–492), constructed for the marked cover without the
Hodge star; every nonzero class of `𝒱_a` has one of its exponents along almost every orbit -/
theorem exists_spec (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    {σ : unitAreaLocus A → C.mc.Mt} (hσ : Measurable σ)
    (hσ' : ∀ x ∈ μ.support, C.mc.pr (σ x) = x) :
    ∃ Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ, ∀ᵐ x ∂μ,
      ∀ a : Fin C.mc.V₀.N → ℝ, a ≠ 0 → ∃ i, Tendsto (fun n : ℕ =>
        Real.log (nq C (SL2.aSL n • σ x) a) / n) atTop (𝓝 (Sp.χ i)) := by
  classical
  have hprob : IsProbabilityMeasure μ := hμ.2.1
  have hsng := Sat19Br.ae_sng C.mc hμ
  obtain ⟨S, hSm, hSu, hSe⟩ := exists_frame C
  obtain ⟨T, hTm, hTu, hTb, hTi, hTn⟩ := exists_coc C hSm hSu hSe hσ hσ'
  let τ : unitAreaLocus A ≃ᵐ unitAreaLocus A := MeasurableEquiv.smul (SL2.aSL 1)
  have hτ : MeasurePreserving τ μ μ :=
    ⟨τ.measurable, Thm18.hinvR_of_affine (g := g) (κ := κ) μ hμ _⟩
  obtain ⟨D⟩ := Sat19Met.met (unitAreaLocus A) μ τ hτ _ T hTm hTu
    (integrable_logPlusNorm hTm hTb) (integrable_logPlusNorm (measurable_inv_comp hTm) hTi)
  have hΔ : ∀ᵐ x ∂μ, x ∈ D.Δ := by rw [ae_iff]; exact D.null_compl
  have hpol := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hτerg : Ergodic τ μ := ergodic_aSL_one μ
  obtain ⟨s₀, lam₀, m₀, hconst⟩ := D.ergodic_const hτerg
  have hne : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨x₀, hx₀, hs₀, hl₀⟩ := (hΔ.and hconst).exists
  -- the statement at one point and one chart
  let P : unitAreaLocus A → OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)) →
      Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) →
      (Fin (s₀ + 1) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)) → Prop := fun x e V E =>
    KZ.IsTangentSpace A μ.support e (x : X) V ∧
      E 0 = V ⊓ KZ.relDirections A e (x : X) ∧ E (Fin.last s₀) = V ∧ Monotone E ∧
      (∀ j : Fin s₀, Module.finrank ℝ (E j.succ) = Module.finrank ℝ (E j.castSucc) + m₀ j) ∧
      ∀ (j : Fin s₀) (v : Fin (abelianPeriodDim g m) → ℝ), v ∈ E j.succ → v ∉ E j.castSucc →
        KZ.HasForwardExponent A e (x : X) v (lam₀ j)
  have hP : ∀ᵐ (x : unitAreaLocus A) ∂μ,
      ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, (x : X) ∈ e.source →
      ∃ VE : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) ×
        (Fin (s₀ + 1) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)), P x e VE.1 VE.2 := by
    filter_upwards [hsng, hΔ, hconst] with x hx hxΔ hxc
    intro e he hxe
    obtain ⟨hs, hl⟩ := hxc
    have hpx : C.mc.pr (σ x) = x := hσ' x hx.1
    obtain ⟨V, π₀, U, Cc, htan, hU, hxU, hπV₀, hπK₀, hcmp⟩ := exists_cmp C (p := σ x)
      (by rw [hpx]; exact hx) he (by rw [hpx]; exact hxe)
    rw [hpx] at htan hxU hπK₀ hcmp
    set π := (S (σ x)).mulVecLin ∘ₗ π₀ with hπdef
    have hπa : ∀ v, π v = S (σ x) *ᵥ π₀ v := fun _ => rfl
    have hSi : ∀ b, S (σ x) *ᵥ b = 0 → b = 0 := fun b hb => by
      have h1 : (S (σ x))⁻¹ *ᵥ (S (σ x) *ᵥ b) = b := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hSu _), Matrix.one_mulVec]
      rw [← h1, hb, Matrix.mulVec_zero]
    have hπV : V.map π = ⊤ := by
      rw [hπdef, Submodule.map_comp, hπV₀, Submodule.map_top, LinearMap.range_eq_top]
      exact fun c => ⟨(S (σ x))⁻¹ *ᵥ c, by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hSu _),
          Matrix.one_mulVec]⟩
    have hπK : ∀ v ∈ V, π v = 0 ↔ v ∈ KZ.relDirections A e (x : X) := fun v hv => by
      rw [← hπK₀ v hv, hπa]
      exact ⟨hSi _, fun h => by rw [h, Matrix.mulVec_zero]⟩
    have hπK' : ∀ v ∈ V, π v = 0 ↔ v ∈ V ⊓ KZ.relDirections A e (x : X) := fun v hv =>
      ⟨fun h => ⟨hv, (hπK v hv).1 h⟩, fun h => (hπK v hv).2 h.2⟩
    have hdim := finrank_inf_comap V (V ⊓ KZ.relDirections A e (x : X)) π hπV hπK' inf_le_left
    refine ⟨(V, fun j => V ⊓ (D.fwd x j).comap π), htan, ?_, ?_, ?_, ?_, ?_⟩
    · show V ⊓ (D.fwd x 0).comap π = _
      rw [D.fwd_zero]
      ext v
      constructor
      · rintro ⟨h1, h2⟩; exact (hπK' v h1).1 h2
      · intro h; exact ⟨h.1, (hπK' v h.1).2 h⟩
    · show V ⊓ (D.fwd x (Fin.last s₀ : ℕ)).comap π = _
      rw [Fin.val_last, ← hs, D.fwd_top hxΔ, Submodule.comap_top, inf_top_eq]
    · intro a b hab
      exact inf_le_inf_left _ (Submodule.comap_mono (D.fwd_mono x hab))
    · intro j
      have hj : (j : ℕ) < D.s x := by rw [hs]; exact j.2
      show Module.finrank ℝ (V ⊓ (D.fwd x (j.succ : ℕ)).comap π : Submodule ℝ _) =
        Module.finrank ℝ (V ⊓ (D.fwd x (j.castSucc : ℕ)).comap π : Submodule ℝ _) + _
      rw [hdim, hdim, Fin.val_succ, Fin.val_castSucc, D.finrank_fwd_succ hxΔ hj, (hl j j.2).2,
        add_assoc]
    · intro j v hv1 hv0
      have hj : (j : ℕ) < D.s x := by rw [hs]; exact j.2
      have hv : v ∈ V := hv1.1
      have h1 : π v ∈ D.fwd x ((j : ℕ) + 1) := hv1.2
      have h0 : π v ∉ D.fwd x (j : ℕ) := fun h => hv0 ⟨hv, h⟩
      have hπv : π v ≠ 0 := fun h => h0 (by rw [h]; exact Submodule.zero_mem _)
      rw [← (hl j j.2).1]
      have hπv₀ : π₀ v ≠ 0 := fun h => hπv (by rw [hπa, h, Matrix.mulVec_zero])
      refine fwd_exp (f := fun t => nq C (SL2.aSL t • σ x) (π₀ v)) (fun t => nq_pos C _ hπv₀)
        (fun s t => ?_) hU hxU (fun t ht M hM => hcmp t ht M hM v hv) ?_
      · have h3 := nq_le C (SL2.aSL t • σ x) (s - t) (π₀ v)
        rwa [smul_smul, SL2.aSL_mul, sub_add_cancel] at h3
      · have h2 : HasRate (fun y => SL2.aSL 1 • y) T x (π v) (D.lam x j) := by
          refine D.fwd_rate x hxΔ j hj (π v) ?_ h0
          rw [iSup_le_eq_lt_succ]
          exact h1
        refine h2.congr fun n => ?_
        rw [hπa]
        exact congrArg (fun z => Real.log z / (n : ℝ)) (hTn x hx n _)
  let Vf : unitAreaLocus A → OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)) →
      Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) := fun x e =>
    if h : ∃ VE : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) ×
      (Fin (s₀ + 1) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)), P x e VE.1 VE.2
      then h.choose.1 else ⊥
  let Ef : unitAreaLocus A → OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)) →
      Fin (s₀ + 1) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) := fun x e =>
    if h : ∃ VE : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) ×
      (Fin (s₀ + 1) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)), P x e VE.1 VE.2
      then h.choose.2 else fun _ => ⊥
  refine ⟨{ p := s₀, χ := fun i => lam₀ (Fin.rev i), k := fun i => m₀ (Fin.rev i)
            V := Vf, E := Ef,
            χ_anti := ?_, k_pos := ?_, filtration := ?_ }, ?_⟩
  · intro i j hij
    have h1 : ((Fin.rev j : Fin s₀) : ℕ) < (Fin.rev i : Fin s₀) := Fin.rev_lt_rev.2 hij
    show lam₀ (Fin.rev j : Fin s₀) < lam₀ (Fin.rev i : Fin s₀)
    rw [← (hl₀ _ (Fin.rev j).2).1, ← (hl₀ _ (Fin.rev i).2).1]
    exact D.lam_strictMono x₀ hx₀ _ _ h1 (by rw [hs₀]; exact (Fin.rev i).2)
  · intro i
    show 1 ≤ m₀ (Fin.rev i : Fin s₀)
    rw [← (hl₀ _ (Fin.rev i).2).2]
    exact Nat.one_le_iff_ne_zero.2 fun h =>
      D.W_ne_bot hx₀ (by rw [hs₀]; exact (Fin.rev i).2) (Submodule.finrank_eq_zero.1 h)
  · filter_upwards [hP] with x hx
    intro e he hxe
    have h := hx e he hxe
    have key : P x e (Vf x e) (Ef x e) := by
      simp only [Vf, Ef, dite_eq_left h]
      exact h.choose_spec
    simp only [Fin.rev_rev]
    exact key
  · filter_upwards [hsng, hΔ, hconst] with x hx hxΔ hxc a ha
    obtain ⟨hs, hl⟩ := hxc
    have hc : S (σ x) *ᵥ a ≠ 0 := fun h => ha (by
      have h1 : (S (σ x))⁻¹ *ᵥ (S (σ x) *ᵥ a) = a := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hSu _), Matrix.one_mulVec]
      rw [← h1, h, Matrix.mulVec_zero])
    obtain ⟨r, hr, -, -, h2⟩ := D.exists_rate hxΔ hc
    rw [hs] at hr
    refine ⟨Fin.rev ⟨r, hr⟩, ?_⟩
    show Tendsto _ _ (𝓝 (lam₀ (Fin.rev (Fin.rev (⟨r, hr⟩ : Fin s₀)) : Fin s₀)))
    rw [Fin.rev_rev, ← (hl r hr).1]
    refine h2.congr fun n => ?_
    exact congrArg (fun z => Real.log z / (n : ℝ)) (hTn x hx n _)

/-- **no nonzero class of `𝒱_a` has constant Hodge norm along the flow**, over almost every point
([Fi17, Corollary 1.3 (i)]: no zero exponents on `p(TM)`) -/
theorem no_const (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    {σ : unitAreaLocus A → C.mc.Mt} (hσ : Measurable σ)
    (hσ' : ∀ x ∈ μ.support, C.mc.pr (σ x) = x) :
    ∀ᵐ x ∂μ, ∀ a, (∀ t : ℝ, ‖FL C (SL2.aSL t • σ x) (Va C a)‖ = ‖FL C (σ x) (Va C a)‖) →
      a = 0 := by
  obtain ⟨Sp, h⟩ := exists_spec C hμ herg hσ hσ'
  filter_upwards [h] with x hx a ha
  by_contra h0
  obtain ⟨i, hi⟩ := hx a h0
  refine Fi17.no_zero_exponents hg hκ μ hμ herg Sp i (tendsto_nhds_unique hi ?_)
  have h1 : (fun n : ℕ => Real.log (nq C (SL2.aSL n • σ x) a) / n) =
      fun n : ℕ => Real.log (nq C (σ x) a) / n := funext fun n => by
    unfold nq; rw [ha n]
  rw [h1]
  exact tendsto_const_div_atTop_nhds_zero_nat _

end Sat19St
end RationalBilliards
