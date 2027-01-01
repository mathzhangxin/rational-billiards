/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.SecondRowOnStratum
import RationalBilliards.Sec04_Walks.OseledetsAE

/-!
# Hodge frames of `𝒱_a` and the comparison with period charts

The Kontsevich–Zorich cocycle on `𝒱_a` over `a_1` in the frame `(πx, πy)` and a frame of `B`
(`Cover.blockT`); at almost every point its matrices along returns are comparable to the transition
matrices of the period charts (`Cover.chartComparison_of`); together `Cover.hodgeFramesOf`. Paper:
tex 763, 800–807, 813.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology Manifold Pointwise

noncomputable section

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Ruelle79

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

namespace Top42

/-! ### The Hodge frame data of `𝒱_a` built from the cover -/

/-- the standard symplectic form on the tautological plane, in the frame `(πx, πy)` -/
def J2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- the diagonal action of `a_1` on the tautological plane in the frame `(πx, πy)` read at the
two ends (tex 763: `a_1(x, y) = (e x, e^{-1} y)`) -/
def D2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![Real.exp (-1), Real.exp 1]

/-- its inverse -/
def D2i : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![Real.exp 1, Real.exp (-1)]

private lemma D2i_mul : D2i * D2 = 1 := by
  unfold D2i D2
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [← Real.exp_add]

private lemma D2_symp : D2ᵀ * J2 * D2 = J2 := by
  unfold D2 J2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, ← Real.exp_add]

private lemma J2_orth : J2ᵀ * J2 = 1 := by
  unfold J2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma abs_D2_le (i j : Fin 2) : |D2 i j| ≤ Real.exp 1 := by
  unfold D2
  fin_cases i <;> fin_cases j <;> simp [abs_of_pos (Real.exp_pos _),
    (Real.exp_pos 1).le, Real.exp_le_exp]

private lemma abs_D2i_le (i j : Fin 2) : |D2i i j| ≤ Real.exp 1 := by
  unfold D2i
  fin_cases i <;> fin_cases j <;> simp [abs_of_pos (Real.exp_pos _),
    (Real.exp_pos 1).le, Real.exp_le_exp]

/-- an entrywise bound `b` gives `|M c| ≤ √n · n b |c|` -/
private lemma eucl_mulVec_le_of_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {b : ℝ}
    (hb : ∀ i j, |M i j| ≤ b) (c : Fin n → ℝ) :
    eucl (M *ᵥ c) ≤ Real.sqrt n * (n * b) * eucl c := by
  have hb0 : ∀ i j, 0 ≤ b := fun i j => (abs_nonneg _).trans (hb i j)
  have hrow : ‖M *ᵥ c‖ ≤ n * b * eucl c := by
    refine (pi_norm_le_iff_of_nonneg (by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · have := hb0 ⟨0, h⟩ ⟨0, h⟩; have := eucl_nonneg c; positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    calc |(M *ᵥ c) i| = |∑ j, M i j * c j| := rfl
      _ ≤ ∑ j, |M i j * c j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, b * eucl c := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (hb i j) (abs_le_eucl c j) (abs_nonneg _) (hb0 i j)
      _ = n * b * eucl c := by simp [Finset.sum_const, Finset.card_univ]; ring
  calc eucl (M *ᵥ c) ≤ Real.sqrt n * ‖M *ᵥ c‖ := eucl_le_norm' _
    _ ≤ Real.sqrt n * (n * b * eucl c) := mul_le_mul_of_nonneg_left hrow (Real.sqrt_nonneg _)
    _ = _ := by ring

end Top42

namespace Cover

open Top42

variable (G : Cover (g := g) (κ := κ) μ)

/-- **The Kontsevich–Zorich cocycle on `𝒱_a` over `a_1` in the frame `(πx, πy, Ψ_B)`** (D): on
the tautological plane `diag(e^{-1}, e)` (tex 763, 806–807), on `B` the cocycle `A_B(a_1, ·)` in
the Hodge-orthonormal frames `Ψ_B = bframe` (`balCocycle`); the two are Hodge-orthogonal
flat-invariant summands of `𝒱_a` (tex 800–801), so the cocycle is block diagonal. -/
def blockT (y : unitAreaLocus A) :
    Matrix (Fin (2 + (G.V.N - 2))) (Fin (2 + (G.V.N - 2))) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks D2 0 0 (G.balCocycle (SL2.aSL 1) y))

/-- its inverse -/
def blockTinv (y : unitAreaLocus A) :
    Matrix (Fin (2 + (G.V.N - 2))) (Fin (2 + (G.V.N - 2))) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks D2i 0 0 (G.balCocycle (SL2.aSL (-1)) (SL2.aSL 1 • y)))

/-- the intersection form on `𝒱_a` in the frame `(πx, πy, Ψ_B)` -/
def blockJ : Matrix (Fin (2 + (G.V.N - 2))) (Fin (2 + (G.V.N - 2))) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks J2 0 0 G.V.Jb)

lemma blockTinv_mul (y : unitAreaLocus A) : G.blockTinv y * G.blockT y = 1 := by
  unfold blockTinv blockT
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply, ← G.balCocycle_mul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero,
    G.balCocycle_one, D2i_mul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.fromBlocks_one]
  exact Matrix.submatrix_one_equiv _

lemma blockT_inv (y : unitAreaLocus A) : (G.blockT y)⁻¹ = G.blockTinv y :=
  Matrix.inv_eq_left_inv (G.blockTinv_mul y)

lemma blockJ_orth : (G.blockJ)ᵀ * G.blockJ = 1 := by
  unfold blockJ
  rw [Matrix.transpose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    J2_orth, G.V.Jb_orth]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.transpose_zero,
    Matrix.fromBlocks_one]
  exact Matrix.submatrix_one_equiv _

lemma blockT_symp (y : unitAreaLocus A) :
    (G.blockT y)ᵀ * G.blockJ * G.blockT y = G.blockJ := by
  unfold blockT blockJ
  rw [Matrix.transpose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.transpose_zero]
  rw [D2_symp, G.balCocycle_symp]

lemma measurable_blockT : Measurable G.blockT := by
  have hb := G.measurable_balCocycle (SL2.aSL 1)
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [blockT, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const
  · exact hb.eval_matrix

private lemma abs_bal_le (t : ℝ) (y : unitAreaLocus A) (i j : Fin (G.V.N - 2)) :
    |G.balCocycle (SL2.aSL t) y i j| ≤ Real.exp |t| :=
  abs_entry_le (fun c => G.eucl_balCocycle_le t y c) i j

lemma abs_blockT_le (y : unitAreaLocus A) (i j : Fin (2 + (G.V.N - 2))) :
    |G.blockT y i j| ≤ Real.exp 1 := by
  simp only [blockT, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, abs_zero]
  · exact abs_D2_le a b
  · exact (Real.exp_pos 1).le
  · exact (Real.exp_pos 1).le
  · have := G.abs_bal_le 1 y a b; rwa [abs_one] at this

lemma abs_blockTinv_le (y : unitAreaLocus A) (i j : Fin (2 + (G.V.N - 2))) :
    |G.blockTinv y i j| ≤ Real.exp 1 := by
  simp only [blockTinv, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, abs_zero]
  · exact abs_D2i_le a b
  · exact (Real.exp_pos 1).le
  · exact (Real.exp_pos 1).le
  · have := G.abs_bal_le (-1) (SL2.aSL 1 • y) a b; rwa [abs_neg, abs_one] at this

/-- **The chart comparison for the cocycle `blockT`** ((G)+(D), the only geometric input left of
`KZ.HodgeFrames`): the field `chart` of `KZ.HodgeFrames` for the frame `(πx, πy, Ψ_B)`.  At almost
every `x`, in every period chart `e` at `x`: `π` reads the class in `𝒱_a = π(V)` (tex 771–773)
of a vector of the tangent space `V` in the frame `(πx, πy, Ψ_B(s x))` (Hodge-orthonormal: "The
pair `(πx, πy)` is Hodge-orthonormal in area one", "The tautological plane and `B` are
Hodge-orthogonal", tex 800–807); the flat transport along `a_k` exists in the chart when `a_k x`
returns to a neighbourhood `U` of `x`; and there the chart distance to the relative directions
of the transported vector is comparable to `|T_x^k π v|`, the Hodge norm at `a_k x` of the
transported class ("On compact sets all comparisons between flat and Hodge norms are uniform",
tex 813). -/
def ChartComparison (Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) : Prop :=
  ∀ᵐ (x : unitAreaLocus A) ∂μ, ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X,
    (x : X) ∈ e.source →
    ∃ (π : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (2 + (G.V.N - 2)) → ℝ)) (U : Set X)
      (Cc : ℝ),
      IsOpen U ∧ (x : X) ∈ U ∧ (Sp.V x e).map π = ⊤ ∧
      (∀ v ∈ Sp.V x e, π v = 0 ↔ v ∈ KZ.relDirections A e (x : X)) ∧
      ∀ k : ℕ, SL2.aSL (k : ℝ) • (x : X) ∈ U →
        (∃ M, KZ.IsCocycleMatrix e e (SL2.aSL (k : ℝ)) (x : X) M) ∧
        ∀ M, KZ.IsCocycleMatrix e e (SL2.aSL (k : ℝ)) (x : X) M → ∀ v ∈ Sp.V x e, π v ≠ 0 →
          eucl (iter (fun y => SL2.aSL 1 • y) G.blockT k x *ᵥ π v) ≤
            Cc * Metric.infDist (M.mulVec v) (KZ.relDirections A e (x : X) : Set _) ∧
          Metric.infDist (M.mulVec v) (KZ.relDirections A e (x : X) : Set _) ≤
            Cc * eucl (iter (fun y => SL2.aSL 1 • y) G.blockT k x *ᵥ π v)

/-- **`KZ.HodgeFrames` from the cover and the chart comparison**: the cocycle is `blockT`, the
form `blockJ`; measurability, invertibility, the Hodge bounds (from [Fo02], field `forni`, through
`eucl_balCocycle_le`), the symplectic identity (`balCocycle_symp`), the bound on the form and its
nondegeneracy are proved; only `chart` is the input `hc`. -/
def hodgeFrames (Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) (hc : G.ChartComparison Sp) :
    KZ.HodgeFrames A μ Sp where
  n := 2 + (G.V.N - 2)
  T := G.blockT
  measurable_T := G.measurable_blockT
  det_T y := Matrix.isUnit_det_of_left_inverse (G.blockTinv_mul y)
  C := Real.sqrt (2 + (G.V.N - 2) : ℕ) * ((2 + (G.V.N - 2) : ℕ) * Real.exp 1)
  bound y c := eucl_mulVec_le_of_entry _ (G.abs_blockT_le y) c
  bound_inv y c := by
    rw [G.blockT_inv]; exact eucl_mulVec_le_of_entry _ (G.abs_blockTinv_le y) c
  J _ := G.blockJ
  symp y := G.blockT_symp y
  CJ := ∑ i, ∑ j, |G.blockJ i j|
  form_le _ u v := abs_form_le _ u v
  det_J := Eventually.of_forall fun _ => Matrix.isUnit_det_of_left_inverse G.blockJ_orth
  chart := hc

end Cover

namespace ChartCmp

/-- a continuous, positively homogeneous function, positive off `0`, is comparable to the norm -/
theorem homog_bounds {N : ℕ} (f : (Fin N → ℝ) → ℝ) (hf : Continuous f) (h0 : f 0 = 0)
    (hs : ∀ t : ℝ, 0 < t → ∀ a, f (t • a) = t * f a) (hpos : ∀ a, a ≠ 0 → 0 < f a) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ a, c * ‖a‖ ≤ f a ∧ f a ≤ C * ‖a‖ := by
  set S := Metric.sphere (0 : Fin N → ℝ) 1 with hSdef
  have hS : IsCompact S := isCompact_sphere 0 1
  have hmem : ∀ a : Fin N → ℝ, a ≠ 0 → ‖a‖⁻¹ • a ∈ S := fun a ha => by
    rw [hSdef, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)]
  have hfa : ∀ a : Fin N → ℝ, a ≠ 0 → f a = ‖a‖ * f (‖a‖⁻¹ • a) := fun a ha => by
    rw [← hs _ (norm_pos_iff.2 ha), smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 ha), one_smul]
  rcases S.eq_empty_or_nonempty with hE | hne
  · refine ⟨1, 0, one_pos, le_rfl, fun a => ?_⟩
    have ha : a = 0 := by
      by_contra ha
      have := hmem a ha
      rw [hE] at this
      exact this
    subst ha
    simp [h0]
  · obtain ⟨u, hu, humin⟩ := hS.exists_isMinOn hne hf.continuousOn
    obtain ⟨w, hw, hwmax⟩ := hS.exists_isMaxOn hne hf.continuousOn
    have hne0 : ∀ z ∈ S, z ≠ 0 := fun z hz h => by
      rw [h, hSdef, mem_sphere_zero_iff_norm, norm_zero] at hz
      exact zero_ne_one hz
    refine ⟨f u, f w, hpos u (hne0 u hu), (hpos w (hne0 w hw)).le, fun a => ?_⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simp [h0]
    have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
    rw [hfa a ha]
    constructor
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (isMinOn_iff.1 humin _ (hmem a ha)) hn.le
    · rw [mul_comm (f w)]
      exact mul_le_mul_of_nonneg_left (isMaxOn_iff.1 hwmax _ (hmem a ha)) hn.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- the distance to a subspace is invariant under translation by the subspace -/
lemma infDist_add_mem (W : Submodule ℝ E) (z w : E) (hw : w ∈ W) :
    Metric.infDist (z + w) (W : Set E) = Metric.infDist z W := by
  have hiso : Isometry (fun y : E => y + w) := (IsometryEquiv.addRight w).isometry
  have himg : (fun y : E => y + w) '' (W : Set E) = W := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact W.add_mem hu hw
    · intro hy
      exact ⟨y - w, W.sub_mem hy hw, sub_add_cancel y w⟩
  have := Metric.infDist_image (x := z) (t := (W : Set E)) hiso
  rwa [himg] at this

/-- the distance to a subspace is positively homogeneous -/
lemma infDist_smul_pos (W : Submodule ℝ E) {t : ℝ} (ht : 0 < t) (z : E) :
    Metric.infDist (t • z) (W : Set E) = t * Metric.infDist z W := by
  have hW : t • (W : Set E) = W := by
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', SetLike.mem_coe, SetLike.mem_coe,
      W.smul_mem_iff (inv_ne_zero ht.ne')]
  have := infDist_smul₀ t (W : Set E) z
  rwa [hW, Real.norm_eq_abs, abs_of_pos ht] at this

end ChartCmp
namespace Cover

variable (G : Cover (g := g) (κ := κ) μ)

theorem eq_top_of_eventually (p : G.Mt) (S : Submodule ℝ (Fin G.V.dV → ℝ))
    (h : ∀ᶠ q in 𝓝 p, (G.dev q).1 ∈ S) : S = ⊤ := by
  obtain ⟨O, hOsub, hOopen, hpO⟩ := mem_nhds_iff.1 h
  let F : G.Mt → {q : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) // G.V.Ωf q.1 q.2 = 1} :=
    fun q => ⟨G.dev q, G.dev_area q⟩
  have hFO : IsOpen (F '' O) := G.dev_local.isOpenMap O hOopen
  have hx0 : (G.dev p).1 ∈ S := hOsub hpO
  have hker : ∀ u, G.V.Ωf u (G.dev p).2 = 0 → u ∈ S := by
    intro u hu
    let path : ℝ → {q : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) // G.V.Ωf q.1 q.2 = 1} :=
      fun t => ⟨((G.dev p).1 + t • u, (G.dev p).2), by
        simp only [LinearMap.map_add₂, LinearMap.map_smul₂, hu, G.dev_area p, smul_zero,
          add_zero]⟩
    have hpc : Continuous path := Continuous.subtype_mk (by fun_prop) _
    have h0 : path 0 = F p := Subtype.ext (by simp [path, F])
    have hmem : path ⁻¹' (F '' O) ∈ 𝓝 (0 : ℝ) :=
      hpc.continuousAt.preimage_mem_nhds (by rw [h0]; exact hFO.mem_nhds ⟨p, hpO, rfl⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
    have ht : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    obtain ⟨q, hqO, hq⟩ := hball ht
    have h1 : (G.dev q).1 = (G.dev p).1 + (ε / 2) • u := congrArg (fun z => z.1.1) hq
    have h2 : (ε / 2) • u ∈ S := by
      have := S.sub_mem (hOsub hqO) hx0
      rwa [h1, add_sub_cancel_left] at this
    exact (S.smul_mem_iff (ne_of_gt (by linarith))).1 h2
  refine eq_top_iff.2 fun u _ => ?_
  have hdec : u = (u - G.V.Ωf u (G.dev p).2 • (G.dev p).1) +
      G.V.Ωf u (G.dev p).2 • (G.dev p).1 := by abel
  rw [hdec]
  refine S.add_mem (hker _ ?_) (S.smul_mem _ hx0)
  simp only [LinearMap.map_sub₂, LinearMap.map_smul₂, G.dev_area p, smul_eq_mul, mul_one,
    sub_self]

/-- two linear maps agreeing on the developed first rows near `p` agree -/
theorem linearMap_eq_of_eventually {F : Type*} [AddCommGroup F] [Module ℝ F] (p : G.Mt)
    (L L' : (Fin G.V.dV → ℝ) →ₗ[ℝ] F) (h : ∀ᶠ q in 𝓝 p, L (G.dev q).1 = L' (G.dev q).1) :
    L = L' := by
  have hS := G.eq_top_of_eventually p (LinearMap.ker (L - L'))
    (h.mono fun q hq => by rw [LinearMap.mem_ker, LinearMap.sub_apply, hq, sub_self])
  refine LinearMap.ext fun w => ?_
  have hw : w ∈ LinearMap.ker (L - L') := by rw [hS]; trivial
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hw
  exact hw

open Top42 in
lemma blockT_mulVec_x (y : unitAreaLocus A) (c : Fin (2 + (G.V.N - 2)) → ℝ) :
    (G.blockT y *ᵥ c) (Fin.castAdd _ 0) = Real.exp (-1) * c (Fin.castAdd _ 0) := by
  simp [blockT, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec,
    D2]

open Top42 in
lemma blockT_mulVec_y (y : unitAreaLocus A) (c : Fin (2 + (G.V.N - 2)) → ℝ) :
    (G.blockT y *ᵥ c) (Fin.castAdd _ 1) = Real.exp 1 * c (Fin.castAdd _ 1) := by
  simp [blockT, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec,
    D2]

open Top42 in
lemma blockT_mulVec_B (y : unitAreaLocus A) (c : Fin (2 + (G.V.N - 2)) → ℝ) :
    (fun b => (G.blockT y *ᵥ c) (Fin.natAdd 2 b)) =
      G.balCocycle (SL2.aSL 1) y *ᵥ fun b => c (Fin.natAdd 2 b) := by
  ext b
  simp [blockT, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec]
  rfl

/-- the cocycle product of `blockT` along `a_1`: `diag(e^{-k}, e^k) ⊕ A_B(a_k, x)` -/
lemma iter_blockT (x : unitAreaLocus A) (c : Fin (2 + (G.V.N - 2)) → ℝ) (k : ℕ) :
    (iter (fun y => SL2.aSL 1 • y) G.blockT k x *ᵥ c) (Fin.castAdd _ 0) =
        Real.exp (-(k : ℝ)) * c (Fin.castAdd _ 0) ∧
      (iter (fun y => SL2.aSL 1 • y) G.blockT k x *ᵥ c) (Fin.castAdd _ 1) =
        Real.exp (k : ℝ) * c (Fin.castAdd _ 1) ∧
      (fun b => (iter (fun y => SL2.aSL 1 • y) G.blockT k x *ᵥ c) (Fin.natAdd 2 b)) =
        G.balCocycle (SL2.aSL (k : ℝ)) x *ᵥ fun b => c (Fin.natAdd 2 b) := by
  induction k with
  | zero =>
    simp only [iter, Matrix.one_mulVec, Nat.cast_zero, neg_zero, Real.exp_zero, one_mul,
      SL2.aSL_zero, G.balCocycle_one, true_and]
  | succ k ih =>
    obtain ⟨h0, h1, hB⟩ := ih
    have hit : (fun y : unitAreaLocus A => SL2.aSL 1 • y)^[k] x = SL2.aSL (k : ℝ) • x :=
      KZ.iterate_aSL_one x k
    simp only [iter, ← Matrix.mulVec_mulVec]
    refine ⟨?_, ?_, ?_⟩
    · rw [G.blockT_mulVec_x, h0]
      push_cast
      rw [neg_add, Real.exp_add]
      ring
    · rw [G.blockT_mulVec_y, h1]
      push_cast
      rw [Real.exp_add]
      ring
    · rw [G.blockT_mulVec_B, hB, hit, Matrix.mulVec_mulVec, ← G.balCocycle_mul, SL2.aSL_mul,
        show (1 : ℝ) + k = ((k + 1 : ℕ) : ℝ) by push_cast; ring]

/-- **The frame `(πx, πy, Ψ_B)` at `q`** (tex 800–807): coordinates `c` of `𝒱_a`. -/
def frameL (q : G.Mt) : (Fin (2 + (G.V.N - 2)) → ℝ) →ₗ[ℝ] (Fin G.V.N → ℝ) :=
  (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Fin.castAdd (G.V.N - 2) 0)).smulRight
      (G.V.absP (G.dev q).1) +
    (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (Fin.castAdd (G.V.N - 2) 1)).smulRight
      (G.V.absP (G.dev q).2) +
    (G.bframe q).mulVecLin ∘ₗ LinearMap.funLeft ℝ ℝ (Fin.natAdd 2)

lemma frameL_apply (q : G.Mt) (c : Fin (2 + (G.V.N - 2)) → ℝ) :
    G.frameL q c = c (Fin.castAdd _ 0) • G.V.absP (G.dev q).1 +
      c (Fin.castAdd _ 1) • G.V.absP (G.dev q).2 + G.bframe q *ᵥ fun b => c (Fin.natAdd 2 b) :=
  rfl

/-- **the frame is Hodge-orthonormal** (`L57R.RowSplit`, `bframe_orth`; tex 799–807) -/
lemma frame_quad (hRS : L57R.RowSplit G) (q : G.Mt) (c : Fin (2 + (G.V.N - 2)) → ℝ) :
    G.frameL q c ⬝ᵥ (G.hodgeG q *ᵥ G.frameL q c) = c ⬝ᵥ c := by
  set β : Fin (G.V.N - 2) → ℝ := fun b => c (Fin.natAdd 2 b) with hβ
  set uX := G.hL q *ᵥ G.V.absP (G.dev q).1
  set uY := G.hL q *ᵥ G.V.absP (G.dev q).2
  set uZ := G.hL q *ᵥ (G.bframe q *ᵥ β)
  have hXX : uX ⬝ᵥ uX = 1 := by
    rw [← L57R.dot_hodgeG]; exact hRS.hodge_x q
  have hYY : uY ⬝ᵥ uY = 1 := by
    rw [← L57R.dot_hodgeG]; exact hRS.hodge_y q
  have hXY : uX ⬝ᵥ uY = 0 := by
    rw [← L57R.dot_hodgeG]; exact hRS.hodge_xy q
  have hXZ : uX ⬝ᵥ uZ = 0 := by
    rw [← L57R.dot_hodgeG]; exact hRS.perp_x q β
  have hYZ : uY ⬝ᵥ uZ = 0 := by
    rw [← L57R.dot_hodgeG]; exact hRS.perp_y q β
  have hZZ : uZ ⬝ᵥ uZ = β ⬝ᵥ β := by
    rw [← L57R.dot_hodgeG]
    have h := G.bframe_orth q
    calc (G.bframe q *ᵥ β) ⬝ᵥ (G.hodgeG q *ᵥ (G.bframe q *ᵥ β))
        = β ⬝ᵥ (((G.bframe q).transpose * G.hodgeG q * G.bframe q) *ᵥ β) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec β,
            Matrix.vecMul_transpose]
      _ = β ⬝ᵥ β := by rw [h, Matrix.one_mulVec]
  have hYX : uY ⬝ᵥ uX = 0 := by rw [dotProduct_comm]; exact hXY
  have hZX : uZ ⬝ᵥ uX = 0 := by rw [dotProduct_comm]; exact hXZ
  have hZY : uZ ⬝ᵥ uY = 0 := by rw [dotProduct_comm]; exact hYZ
  rw [L57R.dot_hodgeG, frameL_apply, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [hXX, hYY, hXY, hYX, hXZ, hZX, hYZ, hZY, hZZ]
  have hcc : c ⬝ᵥ c = c (Fin.castAdd _ 0) * c (Fin.castAdd _ 0) +
      c (Fin.castAdd _ 1) * c (Fin.castAdd _ 1) + β ⬝ᵥ β := by
    simp only [dotProduct, Fin.sum_univ_add, Fin.sum_univ_two, hβ]
  rw [hcc]
  ring

/-- **flat transport in the frame**: along `a_k` the frame coordinates are transported by the
cocycle product of `blockT` (tex 763, 786–787, 800–807; deck element of the fundamental domain) -/
lemma frame_transport {x : unitAreaLocus A} (hx : x ∈ G.good) (k : ℕ)
    (c : Fin (2 + (G.V.N - 2)) → ℝ) :
    G.frameL (G.sec (SL2.aSL (k : ℝ) • x)) (iter (fun y => SL2.aSL 1 • y) G.blockT k x *ᵥ c) =
      G.ρabs (G.deckElt (SL2.aSL (k : ℝ)) x)⁻¹ *ᵥ G.frameL (G.sec x) c := by
  obtain ⟨h0, h1, hB⟩ := G.iter_blockT x c k
  set s' := G.sec (SL2.aSL (k : ℝ) • x) with hs'
  set γ := G.deckElt (SL2.aSL (k : ℝ)) x with hγdef
  have hγ : γ • s' = SL2.aSL (k : ℝ) • G.sec x := G.deckElt_spec _ hx
  have hdev := congrArg G.dev hγ
  rw [G.dev_deck, G.dev_aSL] at hdev
  have hinv : ∀ v, G.ρ γ⁻¹ (G.ρ γ v) = v := fun v => by
    rw [map_inv, LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply]
  have hX : G.ρabs γ⁻¹ *ᵥ G.V.absP (G.dev (G.sec x)).1 =
      Real.exp (-(k : ℝ)) • G.V.absP (G.dev s').1 := by
    rw [← G.absP_ρ]
    have : (G.dev (G.sec x)).1 = Real.exp (-(k : ℝ)) • G.ρ γ (G.dev s').1 := by
      have h1 : G.ρ γ (G.dev s').1 = _ := congrArg Prod.fst hdev
      rw [h1, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        one_smul]
    rw [this, map_smul, hinv, map_smul]
  have hY : G.ρabs γ⁻¹ *ᵥ G.V.absP (G.dev (G.sec x)).2 =
      Real.exp (k : ℝ) • G.V.absP (G.dev s').2 := by
    rw [← G.absP_ρ]
    have : (G.dev (G.sec x)).2 = Real.exp (k : ℝ) • G.ρ γ (G.dev s').2 := by
      have h2 : G.ρ γ (G.dev s').2 = _ := congrArg Prod.snd hdev
      rw [h2, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        one_smul]
    rw [this, map_smul, hinv, map_smul]
  have hBm := G.bframe_mul_balCocycle (SL2.aSL (k : ℝ)) hx
  rw [frameL_apply, frameL_apply, h0, h1, hB, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, hX, hY, Matrix.mulVec_mulVec, hBm,
    ← Matrix.mulVec_mulVec, smul_smul, smul_smul, mul_comm (Real.exp _) (c _),
    mul_comm (Real.exp _) (c _)]

/-- the Hodge norm is deck invariant, on `𝒱_a` -/
lemma quad_deck (γ : G.Γ) (q : G.Mt) (a : Fin G.V.N → ℝ) :
    (G.ρabs γ *ᵥ a) ⬝ᵥ (G.hodgeG (γ • q) *ᵥ (G.ρabs γ *ᵥ a)) = a ⬝ᵥ (G.hodgeG q *ᵥ a) := by
  have h := G.hodge_deck γ q (G.V.incl a)
  unfold VModel.quad at h
  rwa [G.absP_ρ, G.V.absP_incl] at h

/-- **the cocycle product of `blockT` reads the Hodge norm at `a_k s(x)`** of the class with
frame coordinates `c` at `s(x)` -/
theorem iter_dot_self {x : unitAreaLocus A} (hRS : L57R.RowSplit G) (hx : x ∈ G.good) (k : ℕ)
    (c : Fin (2 + (G.V.N - 2)) → ℝ) :
    (iter (fun y => SL2.aSL 1 • y) G.blockT k x *ᵥ c) ⬝ᵥ
        (iter (fun y => SL2.aSL 1 • y) G.blockT k x *ᵥ c) =
      G.frameL (G.sec x) c ⬝ᵥ
        (G.hodgeG (SL2.aSL (k : ℝ) • G.sec x) *ᵥ G.frameL (G.sec x) c) := by
  rw [← G.frame_quad hRS (G.sec (SL2.aSL (k : ℝ) • x)), G.frame_transport hx k c]
  set γ := G.deckElt (SL2.aSL (k : ℝ)) x
  have h := G.quad_deck γ (G.sec (SL2.aSL (k : ℝ) • x)) (G.ρabs γ⁻¹ *ᵥ G.frameL (G.sec x) c)
  rw [Matrix.mulVec_mulVec, ← G.ρabs_mul, mul_inv_cancel, G.ρabs_one, Matrix.one_mulVec,
    G.deckElt_spec _ hx] at h
  exact h.symm

/-- **Hodge norms near `p` are comparable to the Hodge norm at `p`** (continuity of the Hodge
norm, `hodgeG_cont`; "On compact sets all comparisons between flat and Hodge norms are
uniform", tex 813): given a lower bound `λ ‖b‖² ≤ ‖b‖²_{H(p)}`, near `p` the two quadratic forms
are within a factor `2`. -/
lemma eventually_quad_le (p : G.Mt) {lam : ℝ} (hlam : 0 < lam)
    (hlow : ∀ b : Fin G.V.N → ℝ, lam * ‖b‖ ^ 2 ≤ b ⬝ᵥ (G.hodgeG p *ᵥ b)) :
    ∀ᶠ q in 𝓝 p, ∀ b : Fin G.V.N → ℝ,
      b ⬝ᵥ (G.hodgeG q *ᵥ b) ≤ 2 * (b ⬝ᵥ (G.hodgeG p *ᵥ b)) ∧
        b ⬝ᵥ (G.hodgeG p *ᵥ b) ≤ 2 * (b ⬝ᵥ (G.hodgeG q *ᵥ b)) := by
  set δ := lam / (2 * ((G.V.N : ℝ) * G.V.N + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  have hent : ∀ᶠ q in 𝓝 p, ∀ i j, |G.hodgeG q i j - G.hodgeG p i j| < δ := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have hc : Continuous fun q => G.hodgeG q i j :=
      (continuous_apply j).comp ((continuous_apply i).comp G.hodgeG_cont)
    have := (hc.tendsto p).eventually (Metric.ball_mem_nhds (G.hodgeG p i j) hδpos)
    filter_upwards [this] with q hq
    rwa [Real.dist_eq] at hq
  filter_upwards [hent] with q hq b
  set D := G.hodgeG q - G.hodgeG p with hDdef
  have hD : ∀ i j, |D i j| ≤ δ := fun i j => by
    rw [hDdef, Matrix.sub_apply]; exact (hq i j).le
  have hbi : ∀ i, |b i| ≤ ‖b‖ := fun i => by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm b i
  have hrow : ∀ i, |(D *ᵥ b) i| ≤ G.V.N * δ * ‖b‖ := fun i => by
    calc |(D *ᵥ b) i| = |∑ j, D i j * b j| := rfl
      _ ≤ ∑ j, |D i j * b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin G.V.N, δ * ‖b‖ := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul (hD i j) (hbi j) (abs_nonneg _) hδpos.le
      _ = G.V.N * δ * ‖b‖ := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hdiff : |b ⬝ᵥ (G.hodgeG q *ᵥ b) - b ⬝ᵥ (G.hodgeG p *ᵥ b)| ≤
      G.V.N * G.V.N * δ * ‖b‖ ^ 2 := by
    rw [← dotProduct_sub, ← Matrix.sub_mulVec]
    calc |b ⬝ᵥ (D *ᵥ b)| = |∑ i, b i * (D *ᵥ b) i| := rfl
      _ ≤ ∑ i, |b i * (D *ᵥ b) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin G.V.N, ‖b‖ * (G.V.N * δ * ‖b‖) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (hbi i) (hrow i) (abs_nonneg _) (norm_nonneg _)
      _ = G.V.N * G.V.N * δ * ‖b‖ ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ]; ring
  have hNδ : (G.V.N : ℝ) * G.V.N * δ ≤ lam / 2 := by
    have hNN : (0 : ℝ) ≤ (G.V.N : ℝ) * G.V.N := by positivity
    rw [hδ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hb2 : 0 ≤ ‖b‖ ^ 2 := by positivity
  have h3 : (G.V.N : ℝ) * G.V.N * δ * ‖b‖ ^ 2 ≤ lam / 2 * ‖b‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hNδ hb2
  have hlb := hlow b
  obtain ⟨h1, h2⟩ := abs_le.1 hdiff
  constructor <;> nlinarith

/-- **The geometric inputs of the chart comparison** (G).  `Cover` describes the marked cover
`M̃ → M = supp μ` only; these three facts concern the ambient stratum's period charts and the
covering projection.  Each is stated at `μ`-almost every `x`, at the base point `s(x)` of the
Borel fundamental domain. -/
structure ChartInputs (Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) : Prop where
  /-- (G) **Period coordinates are flat for the action** (part (a) of the chart comparison):
  "In a marked chart, a surface is determined by its period class in `H¹(S, Σ; ℂ) =
  H¹(S, Σ; ℝ) ⊗ ℝ²` … The group `G` acts on the pair by matrix multiplication" (tex 760–763),
  read in the chart `e` at `x` and the same chart at the return `a_k x`: near `x`, the map
  `y ↦ a_k y` of the ambient stratum (points off `supp μ` included) reads `M ⊗ a_k` for a single
  matrix `M` (the change of marking along the orbit, i.e. the Kontsevich–Zorich cocycle "parallel
  transport along the action", tex 786).  This is a statement about the charts of the stratum `X`,
  which `Cover` does not describe. -/
  cocycle : ∀ᵐ (x : unitAreaLocus A) ∂μ, ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X,
    (x : X) ∈ e.source → ∀ k : ℕ, SL2.aSL (k : ℝ) • (x : X) ∈ e.source →
      ∃ M, KZ.IsCocycleMatrix e e (SL2.aSL (k : ℝ)) (x : X) M
  /-- (G) **The tangent space of `M` in the chart is the row space** (the inclusion `⊆`; the
  inclusion `⊇` is proved, `chartComparison_of`): "We denote by `V ⊂ H¹(S, Σ; ℝ)` the real
  tangent space of `M` in such a chart, so that `M` is locally the set of pairs of rows in `V`"
  (tex 766–769), "In the marked cover the row tangent space is the same vector space `V`
  throughout" (tex 2202–2203): the tangent space `Sp.V x e` of the spectrum is contained in the
  image of the row space under the reading map `ι` of the chart near `s(x)` (`Cover.chart`). -/
  tangent : ∀ᵐ (x : unitAreaLocus A) ∂μ, ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X,
    (x : X) ∈ e.source → ∀ ι : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ),
      (∀ᶠ q in 𝓝 (G.sec x), e (G.pr q : X) = (ι (G.dev q).1, ι (G.dev q).2)) →
        Sp.V x e ≤ LinearMap.range ι
  /-- (G) **`M̃ → M` is a covering** at single-branch points: "a connected marked covering with
  globally defined period rows" (tex 2184–2185) of the intrinsic branch, whose multiple-branch
  set "can be discarded" (tex 1008–1011): the projection of a neighbourhood of `s(x)` contains
  a neighbourhood of `x` in `M`.  (`Cover.fiber` says only that fibres are deck orbits; no field
  of `Cover` says that `pr` is open, which the returns of part (d) need.) -/
  pr_open : ∀ᵐ (x : unitAreaLocus A) ∂μ, ∀ O ∈ 𝓝 (G.sec x), ∃ U : Set X, IsOpen U ∧
    (x : X) ∈ U ∧ ∀ y ∈ μ.support, (y : X) ∈ U → ∃ q ∈ O, G.pr q = y

/-- **The chart comparison from the cover** (parts (b)–(d) derived): at almost every `x` (single
branch, in `M`), in every chart `e` at `x`,
* `π` = (frame coordinates at `s(x)`) ∘ `π_abs` ∘ `ι⁻¹`, where `ι` reads the developed rows in
  `e` near `s(x)` (`Cover.chart`); `Sp.V x e = ι V` (`⊇` from the tangent-space field of
  `Sp.filtration` and the local homeomorphism `dev_local`, `⊆` the input `tangent`), so `π` maps
  `Sp.V` onto `ℝ^n` with kernel `ι K = ι V ∩ W`;
* (d) returns: if `a_k x` is near `x`, then `a_k s(x)` has a deck translate `γ a_k s(x)` near
  `s(x)` (input `pr_open`, `fiber`);
* (b) the cocycle matrix `M` of the input `cocycle` is `ι ρ(γ) ι⁻¹` on `ι V` (`dev_deck`,
  `dev_aSL`, `pr_deck`, uniqueness on developed rows near `s(x)`);
* (c) `|T_x^k π v|` is the Hodge norm at `a_k s(x)` of the class (`iter_dot_self`: frames
  Hodge-orthonormal by `L57R.RowSplit` and `bframe_orth`, transported by `blockT`), hence the
  Hodge norm at `γ a_k s(x)` of `ρ(γ)` of it (`hodge_deck`), within a factor `2` of the Hodge
  norm at `s(x)` (`hodgeG_cont`), and that is comparable to the chart distance to `W`
  (finite dimension, `V ∩ W = ι K`). -/
theorem chartComparison_of (Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ)
    (hRS : L57R.RowSplit G) (hI : G.ChartInputs Sp) : G.ChartComparison Sp := by
  filter_upwards [G.ae_Ωs, Measure.support_mem_ae (μ := μ), hI.cocycle, hI.tangent, hI.pr_open,
    Sp.filtration] with x hΩ hsupp hcoc htan hopen hfil
  intro e he hxe
  have hgood : x ∈ G.good := ⟨hΩ, hsupp⟩
  have hpx : G.pr (G.sec x) = x := G.pr_sec x hsupp
  obtain ⟨ι, hι, hev, hK⟩ := G.chart (G.sec x) e he (by rw [hpx]; exact hxe)
  rw [hpx] at hK
  set p := G.sec x with hp
  set W := KZ.relDirections A e (x : X) with hW
  have hcpr : Continuous fun q : G.Mt => (G.pr q : X) := continuous_subtypeVal.comp G.pr_cont
  have htpr : Tendsto (fun q : G.Mt => (G.pr q : X)) (𝓝 p) (𝓝 (x : X)) := by
    have := hcpr.tendsto p
    simp only [hpx] at this
    exact this
  -- the tangent space is the developed row space
  have hVge : LinearMap.range ι ≤ Sp.V x e := by
    obtain ⟨⟨-, U, hU, hxU, -, heq⟩, -⟩ := hfil e he hxe
    have hprU : ∀ᶠ q in 𝓝 p, (G.pr q : X) ∈ U := htpr.eventually (hU.mem_nhds hxU)
    have hS := G.eq_top_of_eventually p ((Sp.V x e).comap ι) (by
      filter_upwards [hprU, hev] with q hqU hqe
      have hmem : e (G.pr q : X) ∈ e '' U ∩ (complexifiedSubspace (Sp.V x e) : Set _) := by
        rw [← heq]
        refine ⟨G.pr q, ⟨hqU, ⟨(1, G.pr q), ⟨trivial, G.pr_mem q⟩, ?_⟩⟩, rfl⟩
        simp [radialConeMap]
      have h2 := hmem.2
      rw [hqe] at h2
      exact h2.1)
    rw [LinearMap.range_le_iff_comap, hS]
  have hV : Sp.V x e = LinearMap.range ι := le_antisymm (htan e he hxe ι hev) hVge
  -- the frame at `p` is a linear isomorphism
  have hFinj : Function.Injective (G.frameL p) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h := G.frame_quad hRS p c
    rw [hc, zero_dotProduct] at h
    exact dotProduct_self_eq_zero.1 h.symm
  have hdim : 2 + (G.V.N - 2) = G.V.N := by
    have := LinearMap.finrank_le_finrank_of_injective hFinj
    simp only [Module.finrank_fin_fun] at this
    omega
  have hFsurj : Function.Surjective (G.frameL p) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp only [Module.finrank_fin_fun, hdim])).1 hFinj
  set FE := LinearEquiv.ofBijective (G.frameL p) ⟨hFinj, hFsurj⟩ with hFEdef
  have hFE : ∀ a, G.frameL p (FE.symm a) = a := fun a => FE.apply_symm_apply a
  -- the map `π`
  obtain ⟨ιl, hιl⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hι)
  set π := FE.symm.toLinearMap ∘ₗ G.V.absP ∘ₗ ιl with hπdef
  have hπι : ∀ w, π (ι w) = FE.symm (G.V.absP w) := fun w => by
    have : ιl (ι w) = w := by rw [← LinearMap.comp_apply ιl ι, hιl, LinearMap.id_apply]
    simp only [hπdef, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this]
  -- the two norms on `𝒱_a` at `p`
  have hQnn : ∀ (q : G.Mt) (b : Fin G.V.N → ℝ), 0 ≤ b ⬝ᵥ (G.hodgeG q *ᵥ b) := fun q b => by
    rw [L57R.dot_hodgeG]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hQpos : ∀ b : Fin G.V.N → ℝ, b ≠ 0 → 0 < b ⬝ᵥ (G.hodgeG p *ᵥ b) := fun b hb => by
    rw [← hFE b, G.frame_quad hRS p]
    have hc : FE.symm b ≠ 0 := fun h => hb (by rw [← hFE b, h, map_zero])
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) ?_
    exact fun h => hc (dotProduct_self_eq_zero.1 h.symm)
  have hWc : IsClosed (W : Set (Fin (abelianPeriodDim g m) → ℝ)) :=
    Submodule.isClosed_of_finiteDimensional W
  obtain ⟨c₁, C₁, hc₁, hC₁, hb₁⟩ := ChartCmp.homog_bounds
    (fun b : Fin G.V.N → ℝ => Real.sqrt (b ⬝ᵥ (G.hodgeG p *ᵥ b)))
    (Real.continuous_sqrt.comp (continuous_id.dotProduct
      (continuous_const.matrix_mulVec continuous_id)))
    (by simp)
    (fun t ht b => by
      have : (t • b) ⬝ᵥ (G.hodgeG p *ᵥ (t • b)) = (t * t) * (b ⬝ᵥ (G.hodgeG p *ᵥ b)) := by
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      rw [this, Real.sqrt_mul (mul_self_nonneg t), Real.sqrt_mul_self ht.le])
    (fun b hb => Real.sqrt_pos.2 (hQpos b hb))
  obtain ⟨c₂, C₂, hc₂, hC₂, hb₂⟩ := ChartCmp.homog_bounds
    (fun b : Fin G.V.N → ℝ => Metric.infDist (ι (G.V.incl b)) (W : Set _))
    (by
      have := (Metric.continuous_infDist_pt (W : Set (Fin (abelianPeriodDim g m) → ℝ))).comp
        (ι ∘ₗ G.V.incl).continuous_of_finiteDimensional
      exact this)
    (by simp only [map_zero]; exact Metric.infDist_zero_of_mem W.zero_mem)
    (fun t ht b => by
      simp only [map_smul]
      exact ChartCmp.infDist_smul_pos W ht _)
    (fun b hb => by
      refine lt_of_le_of_ne Metric.infDist_nonneg fun h => hb ?_
      have hmem : ι (G.V.incl b) ∈ W := (hWc.mem_iff_infDist_zero ⟨0, W.zero_mem⟩).2 h.symm
      have : ι (G.V.incl b) ∈ G.V.K.map ι := by
        rw [hK]; exact ⟨LinearMap.mem_range_self ι _, hmem⟩
      obtain ⟨w', hw'K, hw'⟩ := Submodule.mem_map.1 this
      rw [hι hw'] at hw'K
      have h0 : G.V.absP (G.V.incl b) = 0 := hw'K
      rwa [G.V.absP_incl] at h0)
  have hlow : ∀ b : Fin G.V.N → ℝ, c₁ ^ 2 * ‖b‖ ^ 2 ≤ b ⬝ᵥ (G.hodgeG p *ᵥ b) := fun b => by
    have h := (hb₁ b).1
    have h0 : 0 ≤ c₁ * ‖b‖ := by positivity
    have := mul_self_le_mul_self h0 h
    rw [Real.mul_self_sqrt (hQnn p b)] at this
    nlinarith
  -- a neighbourhood of `p` with the chart reading and comparable Hodge norms
  set O₀ := interior {q : G.Mt | e (G.pr q : X) = (ι (G.dev q).1, ι (G.dev q).2)} with hO₀def
  have hO₀ : IsOpen O₀ := isOpen_interior
  have hpO₀ : p ∈ O₀ := mem_interior_iff_mem_nhds.2 hev
  set O₁ := O₀ ∩ {q : G.Mt | ∀ b : Fin G.V.N → ℝ,
      b ⬝ᵥ (G.hodgeG q *ᵥ b) ≤ 2 * (b ⬝ᵥ (G.hodgeG p *ᵥ b)) ∧
        b ⬝ᵥ (G.hodgeG p *ᵥ b) ≤ 2 * (b ⬝ᵥ (G.hodgeG q *ᵥ b))} with hO₁def
  have hO₁ : O₁ ∈ 𝓝 p :=
    Filter.inter_mem (hO₀.mem_nhds hpO₀) (G.eventually_quad_le p (pow_pos hc₁ 2) hlow)
  obtain ⟨U', hU', hxU', hret⟩ := hopen O₁ hO₁
  refine ⟨π, U' ∩ e.source, 2 * C₁ / c₂ + 2 * C₂ / c₁, hU'.inter e.open_source, ⟨hxU', hxe⟩,
    ?_, ?_, ?_⟩
  · -- `π` maps `V` onto the frame coordinates
    rw [hV, eq_top_iff]
    rintro c -
    refine Submodule.mem_map.2 ⟨ι (G.V.incl (G.frameL p c)), LinearMap.mem_range_self ι _, ?_⟩
    rw [hπι, G.V.absP_incl]
    exact FE.symm_apply_apply c
  · -- its kernel on `V` is `V ∩ W`
    intro v hv
    rw [hV] at hv
    obtain ⟨w, rfl⟩ := hv
    rw [hπι, LinearEquiv.map_eq_zero_iff]
    constructor
    · intro hw
      have : ι w ∈ G.V.K.map ι := Submodule.mem_map_of_mem (LinearMap.mem_ker.2 hw)
      rw [hK] at this
      exact this.2
    · intro hw
      have : ι w ∈ G.V.K.map ι := by rw [hK]; exact ⟨LinearMap.mem_range_self ι w, hw⟩
      obtain ⟨w', hw'K, hw'⟩ := Submodule.mem_map.1 this
      rw [hι hw'] at hw'K
      exact hw'K
  · intro k hk
    refine ⟨hcoc e he hxe k hk.2, ?_⟩
    intro M hM v hv _
    rw [hV] at hv
    obtain ⟨w, rfl⟩ := hv
    -- (d) the return lifts to a deck translate near `p`
    have hkx : SL2.aSL (k : ℝ) • x ∈ μ.support := G.smul_mem_support _ hsupp
    obtain ⟨q, hqO₁, hqpr⟩ := hret _ hkx (by rw [coe_smul]; exact hk.1)
    obtain ⟨γ, hγ⟩ := G.fiber (SL2.aSL (k : ℝ) • p) q (by rw [G.pr_smul, hpx, hqpr])
      (by rw [G.pr_smul, hpx]; exact G.smul_Ωs _ _ hΩ)
    -- (b) the cocycle matrix is the deck transport on `ι V`
    have hMι : ∀ u, M *ᵥ ι u = ι (G.ρ γ u) := by
      have hL := G.linearMap_eq_of_eventually p (M.mulVecLin ∘ₗ ι)
        (ι ∘ₗ (G.ρ γ).toLinearMap) (by
          have h1 : ∀ᶠ q' in 𝓝 p, γ • SL2.aSL (k : ℝ) • q' ∈ O₀ := by
            have hc : Continuous fun q' : G.Mt => γ • SL2.aSL (k : ℝ) • q' :=
              (G.deck_cont γ).comp (G.continuous_smul_const _)
            exact hc.continuousAt.preimage_mem_nhds (hO₀.mem_nhds (by rw [hγ]; exact hqO₁.1))
          have h2 := htpr.eventually hM.2.2
          filter_upwards [h1, h2, hev] with q' hq1 hq2 hq3
          have hA : e (G.pr (γ • SL2.aSL (k : ℝ) • q') : X) =
              (ι (G.dev (γ • SL2.aSL (k : ℝ) • q')).1,
                ι (G.dev (γ • SL2.aSL (k : ℝ) • q')).2) := interior_subset hq1
          rw [G.pr_deck, G.pr_smul, coe_smul, hq2, hq3, G.dev_deck, G.dev_aSL] at hA
          have h1st := congrArg Prod.fst hA
          simp [SL2.aSL, SL2.a] at h1st
          simpa using h1st)
      intro u
      exact LinearMap.congr_fun hL u
    -- (c) the Hodge norm and the chart distance
    set b := G.ρabs γ *ᵥ G.V.absP w with hbdef
    have hT : (iter (fun y => SL2.aSL 1 • y) G.blockT k x *ᵥ π (ι w)) ⬝ᵥ
        (iter (fun y => SL2.aSL 1 • y) G.blockT k x *ᵥ π (ι w)) =
          b ⬝ᵥ (G.hodgeG q *ᵥ b) := by
      rw [G.iter_dot_self hRS hgood k, hπι, hFE, ← hγ, hbdef, G.quad_deck γ]
    have hD : Metric.infDist (M *ᵥ ι w) (W : Set _) =
        Metric.infDist (ι (G.V.incl b)) (W : Set _) := by
      rw [hMι]
      have hb : b = G.V.absP (G.ρ γ w) := (G.absP_ρ γ w).symm
      have hsplit : ι (G.ρ γ w) = ι (G.V.incl b) + ι (G.ρ γ w - G.V.incl b) := by
        rw [← map_add, add_sub_cancel]
      rw [hsplit, ChartCmp.infDist_add_mem W _ _ ?_]
      have := Submodule.mem_map_of_mem (f := ι) (G.V.sub_incl_mem_K (G.ρ γ w))
      rw [hK, ← hb] at this
      exact this.2
    obtain ⟨hqq1, hqq2⟩ := hqO₁.2 b
    set s := Real.sqrt (b ⬝ᵥ (G.hodgeG q *ᵥ b)) with hsdef
    set r := Real.sqrt (b ⬝ᵥ (G.hodgeG p *ᵥ b)) with hrdef
    set d := Metric.infDist (ι (G.V.incl b)) (W : Set _) with hddef
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hd0 : 0 ≤ d := Metric.infDist_nonneg
    have hs2 : s * s = b ⬝ᵥ (G.hodgeG q *ᵥ b) := Real.mul_self_sqrt (hQnn q b)
    have hr2 : r * r = b ⬝ᵥ (G.hodgeG p *ᵥ b) := Real.mul_self_sqrt (hQnn p b)
    have hsr : s ≤ 2 * r := by nlinarith
    have hrs : r ≤ 2 * s := by nlinarith
    obtain ⟨hr1, hr1'⟩ := hb₁ b
    obtain ⟨hd1, hd1'⟩ := hb₂ b
    have hnb_d : ‖b‖ ≤ d / c₂ := by rw [le_div_iff₀ hc₂]; linarith
    have hnb_r : ‖b‖ ≤ r / c₁ := by rw [le_div_iff₀ hc₁]; linarith
    have hE :
        RationalBilliards.eucl (iter (fun y => SL2.aSL 1 • y) G.blockT k x *ᵥ π (ι w)) = s := by
      rw [RationalBilliards.eucl, hT]
    rw [hE, hD]
    have hk1 : 0 ≤ 2 * C₂ / c₁ * d := by positivity
    have hk2 : 0 ≤ 2 * C₁ / c₂ * s := by positivity
    constructor
    · calc s ≤ 2 * r := hsr
        _ ≤ 2 * (C₁ * ‖b‖) := by linarith
        _ ≤ 2 * (C₁ * (d / c₂)) := by gcongr
        _ = 2 * C₁ / c₂ * d := by ring
        _ ≤ (2 * C₁ / c₂ + 2 * C₂ / c₁) * d := by
          rw [add_mul]; linarith
    · calc d ≤ C₂ * ‖b‖ := hd1'
        _ ≤ C₂ * (r / c₁) := by gcongr
        _ ≤ C₂ * (2 * s / c₁) := by gcongr
        _ = 2 * C₂ / c₁ * s := by ring
        _ ≤ (2 * C₁ / c₂ + 2 * C₂ / c₁) * s := by
          rw [add_mul]; linarith

/-- **`KZ.HodgeFrames` from the cover, `RowSplit` and the (G) inputs `ChartInputs`**: the frame
data `Cover.hodgeFrames` (cocycle `blockT`) with its field `chart` derived
(`chartComparison_of`). -/
def hodgeFramesOf (Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) (hRS : L57R.RowSplit G)
    (hI : G.ChartInputs Sp) : KZ.HodgeFrames A μ Sp :=
  G.hodgeFrames Sp (G.chartComparison_of Sp hRS hI)

end Cover

end Thm18
end RationalBilliards
