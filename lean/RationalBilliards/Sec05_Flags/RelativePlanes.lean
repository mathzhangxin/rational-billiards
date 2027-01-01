/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.FlagsSecondRow
import RationalBilliards.Sec07_Leaves.StagesAtGenericPoints
import RationalBilliards.Sec05_Flags.PrefixOnStratum

/-!
# Lemma 5.7 for the relative planes `ℝy + Ê_i`

Lemma 5.7 (tex 1884–1933) for two centres on one component: the relative planes
`P_i^r = ℝy + Ê_i ⊂ V` agree, because at late returns their volumes are least. Vectors of `V` are
written in adapted coordinates `(a, z)`, and the harmonic norm at a centre is the Euclidean norm of
the relative harmonic coordinates (`Cover.harmQ_eq`, Convention 5.1). Also a measurable rule for
the new direction `e` of (7.3).
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards

namespace RelPlanes

/-! ### Linear algebra of extension matrices and graphs -/

variable {d r : ℕ}

/-- the determinant of an extension matrix `[[A, 0], [C, 1]]` is `det A` -/
theorem det_extMat (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin r) (Fin d) ℝ) :
    (extMat A C).det = A.det := by
  unfold extMat
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- the dot product of concatenated vectors -/
lemma append_dot_append (a b : Fin d → ℝ) (z w : Fin r → ℝ) :
    Fin.append a z ⬝ᵥ Fin.append b w = a ⬝ᵥ b + z ⬝ᵥ w := by
  simp [dotProduct, Fin.sum_univ_add]

/-- **The graph matrix** `a ↦ (a, S a)` from `ℝ^d` to `ℝ^{d+r}`. -/
def grMat (S : Matrix (Fin r) (Fin d) ℝ) : Matrix (Fin (d + r)) (Fin d) ℝ :=
  Matrix.of fun p q => Fin.addCases (fun i => (1 : Matrix (Fin d) (Fin d) ℝ) i q)
    (fun k => S k q) p

lemma grMat_mulVec (S : Matrix (Fin r) (Fin d) ℝ) (a : Fin d → ℝ) :
    grMat S *ᵥ a = Fin.append a (S *ᵥ a) := by
  ext p
  induction p using Fin.addCases with
  | left p => simp [grMat, Matrix.mulVec, dotProduct, Matrix.one_apply]
  | right p => simp [grMat, Matrix.mulVec, dotProduct]

/-- **Volumes of graphs** ("the lift contributes at most `e^{o(l)}` by the slope estimate"):
if `|S a|² ≤ s |a|²`, the `m`-volume of the graph frame `(X, S X)` is at most `(1 + s)^m` times the
volume of `X` (squared volumes). -/
theorem gramDet_grMat_mul_le (S : Matrix (Fin r) (Fin d) ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hS : ∀ a, (S *ᵥ a) ⬝ᵥ (S *ᵥ a) ≤ s * (a ⬝ᵥ a)) {m : ℕ} (X : Matrix (Fin d) (Fin m) ℝ) :
    gramDet (grMat S * X) ≤ (1 + s) ^ m * gramDet X := by
  have h1 : 0 ≤ 1 + s := by linarith
  have h := gramDet_mul_le_of_opNorm (grMat S) X (c := √(1 + s)) (Real.sqrt_nonneg _)
    (fun a => by
      rw [grMat_mulVec, append_dot_append, Real.sq_sqrt h1]
      nlinarith [hS a])
  rwa [pow_mul, Real.sq_sqrt h1] at h

/-- **The slope factor is subexponential**: if `x_j ≤ e^{2(-Λ+ε) l_j} a` and
`y_j ≤ (1 + e^{2ε l_j})^i x_j` eventually for every `ε > 0`, then `y_j ≤ e^{2(-Λ+ε) l_j} b`
eventually for every `ε > 0` and every `b > 0` (the starting comparison `a/b` is absorbed). -/
theorem jac_le_of_slope {l : ℕ → ℝ} (hl : Tendsto l atTop atTop) {Λ : ℝ} {i : ℕ}
    {x y : ℕ → ℝ} {a b : ℝ} (hb : 0 < b)
    (hx : ∀ ε > 0, ∀ᶠ j in atTop, x j ≤ Real.exp (2 * (-Λ + ε) * l j) * a)
    (hy : ∀ ε > 0, ∀ᶠ j in atTop, y j ≤ (1 + Real.exp (2 * ε * l j)) ^ i * x j) :
    ∀ ε > 0, ∀ᶠ j in atTop, y j ≤ Real.exp (2 * (-Λ + ε) * l j) * b := by
  intro ε hε
  set ε₁ : ℝ := ε / (2 * (i + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hcon : ∀ᶠ j in atTop, 2 ^ i * |a| / b ≤ Real.exp (ε * l j) :=
    (Real.tendsto_exp_atTop.comp (hl.const_mul_atTop hε)).eventually_ge_atTop _
  filter_upwards [hx ε₁ hε₁0, hy ε₁ hε₁0, hcon, hl.eventually_ge_atTop 0] with j h1 h2 h3 h4
  have he1 : 1 ≤ Real.exp (2 * ε₁ * l j) := Real.one_le_exp (by positivity)
  have hpow : (1 + Real.exp (2 * ε₁ * l j)) ^ i ≤ 2 ^ i * Real.exp (2 * i * ε₁ * l j) := by
    calc (1 + Real.exp (2 * ε₁ * l j)) ^ i ≤ (2 * Real.exp (2 * ε₁ * l j)) ^ i :=
          pow_le_pow_left₀ (by positivity) (by linarith) i
      _ = 2 ^ i * Real.exp (2 * i * ε₁ * l j) := by
          rw [mul_pow, ← Real.exp_natCast_mul]
          congr 2
          ring
  have hxa : x j ≤ Real.exp (2 * (-Λ + ε₁) * l j) * |a| :=
    h1.trans (mul_le_mul_of_nonneg_left (le_abs_self a) (Real.exp_pos _).le)
  have hkey : 2 * (i : ℝ) * ε₁ + 2 * ε₁ = ε := by
    rw [hε₁]
    field_simp
  calc y j ≤ (1 + Real.exp (2 * ε₁ * l j)) ^ i * x j := h2
    _ ≤ (1 + Real.exp (2 * ε₁ * l j)) ^ i * (Real.exp (2 * (-Λ + ε₁) * l j) * |a|) :=
        mul_le_mul_of_nonneg_left hxa (by positivity)
    _ ≤ (2 ^ i * Real.exp (2 * i * ε₁ * l j)) * (Real.exp (2 * (-Λ + ε₁) * l j) * |a|) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (2 ^ i * |a| / b) * (Real.exp (ε * l j) * Real.exp (2 * (-Λ) * l j)) * b := by
        have hexp : Real.exp (ε * l j) * Real.exp (2 * (-Λ) * l j) =
            Real.exp (2 * i * ε₁ * l j) * Real.exp (2 * (-Λ + ε₁) * l j) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [← hkey]
          ring
        rw [hexp]
        field_simp
    _ ≤ Real.exp (ε * l j) * (Real.exp (ε * l j) * Real.exp (2 * (-Λ) * l j)) * b := by
        gcongr
    _ = Real.exp (2 * (-Λ + ε) * l j) * b := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

/-! ### A measurable new-direction rule -/

section NewDir

variable {d a b : ℕ}

/-- the column `m` of `P` is independent of the columns of `Q` -/
def NewCol (Q : Matrix (Fin d) (Fin a) ℝ) (P : Matrix (Fin d) (Fin b) ℝ) (m : Fin b) : Prop :=
  0 < gramDet (MixedCase.snocCol Q (P *ᵥ Pi.single m 1))

/-- `m` is the first independent column -/
def IsFirstNewCol (Q : Matrix (Fin d) (Fin a) ℝ) (P : Matrix (Fin d) (Fin b) ℝ) (m : Fin b) :
    Prop :=
  NewCol Q P m ∧ ∀ m' < m, ¬ NewCol Q P m'

open Classical in
/-- **The measurable new direction**: the coefficient vector `e_m` of the first column of `P`
independent of the columns of `Q` (`0` if there is none).  Replaces the `Classical.choice` of
`StratumInputs.newDir` by a rule that is a measurable function of the frames
(`measurable_newDirM`). -/
noncomputable def newDirM (Q : Matrix (Fin d) (Fin a) ℝ) (P : Matrix (Fin d) (Fin b) ℝ) :
    Fin b → ℝ :=
  ∑ m, if IsFirstNewCol Q P m then Pi.single m 1 else 0

/-- if some column is new, the rule picks the first one -/
theorem newDirM_eq {Q : Matrix (Fin d) (Fin a) ℝ} {P : Matrix (Fin d) (Fin b) ℝ}
    (h : ∃ m, NewCol Q P m) : ∃ m, NewCol Q P m ∧ newDirM Q P = Pi.single m 1 := by
  classical
  set S := Finset.univ.filter fun m => NewCol Q P m
  have hS : S.Nonempty := by
    obtain ⟨m, hm⟩ := h
    exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩⟩
  set m₀ := S.min' hS
  have hm₀ : NewCol Q P m₀ := (Finset.mem_filter.1 (S.min'_mem hS)).2
  have hfirst : IsFirstNewCol Q P m₀ := ⟨hm₀, fun m' hm' hn =>
    absurd (S.min'_le m' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩)) (not_le.2 hm')⟩
  have huniq : ∀ m, IsFirstNewCol Q P m → m = m₀ := by
    intro m hm
    rcases lt_trichotomy m m₀ with h1 | h1 | h1
    · exact absurd hm.1 (hfirst.2 m h1)
    · exact h1
    · exact absurd hm₀ (hm.2 m₀ h1)
  refine ⟨m₀, hm₀, ?_⟩
  unfold newDirM
  rw [Finset.sum_eq_single m₀]
  · simp only [hfirst, ↓reduceIte]
  · intro m _ hm
    have : ¬ IsFirstNewCol Q P m := fun h' => hm (huniq m h')
    simp only [this, ↓reduceIte]
  · intro h'
    exact absurd (Finset.mem_univ m₀) h'

/-- a vector in the column span of `Q` is not new -/
lemma not_newCol_of_mem {Q : Matrix (Fin d) (Fin a) ℝ} (hQ : 0 < gramDet Q) (c : Fin a → ℝ) :
    ¬ 0 < gramDet (MixedCase.snocCol Q (Q *ᵥ c)) := by
  have hc : Cor59Alg.coef Q (Q *ᵥ c) = c := by
    have hu : IsUnit (Q.transpose * Q).det := isUnit_iff_ne_zero.2 hQ.ne'
    rw [Cor59Alg.coef, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  rw [Cor59Alg.gramDet_snocCol_res hQ, Cor59Alg.res, hc, sub_self]
  simp [eucl]

/-- **The rule gives a new direction**: if `Q` (a frame of `F_{k-1}`) and `P` (a frame of `F_k`)
have full rank and `P` has more columns, `P (newDirM Q P)` is not in the column span of `Q`. -/
theorem newDirM_spec {Q : Matrix (Fin d) (Fin a) ℝ} {P : Matrix (Fin d) (Fin b) ℝ}
    (hQ : 0 < gramDet Q) (hP : 0 < gramDet P) (hab : a < b) :
    0 < gramDet (MixedCase.snocCol Q (P *ᵥ newDirM Q P)) ∧
      P *ᵥ newDirM Q P ∉ LinearMap.range Q.mulVecLin := by
  have hex : ∃ m, NewCol Q P m := by
    by_contra hno
    have hres : ∀ m, P *ᵥ Pi.single m 1 = Q *ᵥ Cor59Alg.coef Q (P *ᵥ Pi.single m 1) := by
      intro m
      have h0 : gramDet (MixedCase.snocCol Q (P *ᵥ Pi.single m 1)) = 0 :=
        le_antisymm (not_lt.1 fun h => hno ⟨m, h⟩) (gramDet_nonneg _)
      rw [Cor59Alg.gramDet_snocCol_res hQ] at h0
      have h1 : eucl (Cor59Alg.res Q (P *ᵥ Pi.single m 1)) = 0 := by
        rcases mul_eq_zero.1 h0 with h2 | h2
        · exact absurd h2 hQ.ne'
        · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
      have h2 : Cor59Alg.res Q (P *ᵥ Pi.single m 1) = 0 := by
        rw [eucl, Real.sqrt_eq_zero (dotProduct_self_nonneg' _)] at h1
        exact dotProduct_self_eq_zero.1 h1
      rw [Cor59Alg.res, sub_eq_zero] at h2
      exact h2
    set C : Matrix (Fin a) (Fin b) ℝ :=
      Matrix.of fun i m => Cor59Alg.coef Q (P *ᵥ Pi.single m 1) i with hC
    have hPQ : P = Q * C := by
      ext i m
      have := congrFun (hres m) i
      rw [Matrix.mulVec_single_one] at this
      simp only [Matrix.col_apply] at this
      rw [this, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      simp [hC]
    have hinj := (gramDet_pos_iff P).1 hP
    rw [hPQ] at hinj
    have hCinj : Function.Injective C.mulVecLin := fun v w hvw => hinj (by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact congrArg (Q *ᵥ ·) hvw)
    have := LinearMap.finrank_le_finrank_of_injective hCinj
    simp only [Module.finrank_fin_fun] at this
    omega
  obtain ⟨m, hm, he⟩ := newDirM_eq hex
  rw [he]
  refine ⟨hm, ?_⟩
  rintro ⟨c, hc⟩
  have hc' : Q *ᵥ c = P *ᵥ Pi.single m 1 := hc
  exact not_newCol_of_mem hQ c (by rw [hc']; exact hm)

/-- the snoc of a measurable frame field and a measurable vector field is measurable -/
lemma measurable_snocCol {β : Type*} [MeasurableSpace β] {Q : β → Matrix (Fin d) (Fin a) ℝ}
    {u : β → Fin d → ℝ} (hQ : Measurable Q) (hu : Measurable u) :
    Measurable fun x => MixedCase.snocCol (Q x) (u x) := by
  refine Measurable.of_eval_matrix _ fun i k => ?_
  induction k using Fin.lastCases with
  | last =>
    have h := (measurable_pi_apply i).comp hu
    simpa [MixedCase.snocCol, Function.comp_def] using h
  | cast k => simpa [MixedCase.snocCol] using hQ.eval_matrix (i := i) (j := k)

/-- the Gram determinant is continuous -/
lemma continuous_gramDet {l : ℕ} : Continuous fun M : Matrix (Fin d) (Fin l) ℝ => gramDet M :=
  (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_det

/-- **`newDirM` is a measurable function of measurable frame fields.** -/
theorem measurable_newDirM {β : Type*} [MeasurableSpace β] {Q : β → Matrix (Fin d) (Fin a) ℝ}
    {P : β → Matrix (Fin d) (Fin b) ℝ} (hQ : Measurable Q) (hP : Measurable P) :
    Measurable fun x => newDirM (Q x) (P x) := by
  classical
  have hcol : ∀ m, MeasurableSet {x | NewCol (Q x) (P x) m} := by
    intro m
    have hv : Measurable fun x => P x *ᵥ Pi.single m 1 := by
      refine Measurable.of_eval fun i => ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun j _ => (hP.eval_matrix (i := i) (j := j)).mul_const _
    exact measurableSet_lt measurable_const
      (continuous_gramDet.measurable.comp (measurable_snocCol hQ hv))
  have hfirst : ∀ m, MeasurableSet {x | IsFirstNewCol (Q x) (P x) m} := by
    intro m
    have e : {x | IsFirstNewCol (Q x) (P x) m} =
        {x | NewCol (Q x) (P x) m} ∩ ⋂ m' ∈ Finset.univ.filter (· < m),
          {x | NewCol (Q x) (P x) m'}ᶜ := by
      ext x
      simp [IsFirstNewCol]
    rw [e]
    exact (hcol m).inter (Finset.measurableSet_biInter _ fun m' _ => (hcol m').compl)
  unfold newDirM
  exact Finset.measurable_sum _ fun m _ =>
    Measurable.ite (hfirst m) measurable_const measurable_const

end NewDir

/-! ### Component-level measurable frames from almost surely constant planes -/

section CmpFrame

open FlatGr

variable {N k : ℕ}

/-- the orthogonal projection depends only on the plane: `projOf (M c) = projOf M` for `c`
invertible -/
theorem projOf_mul_unit {M : Matrix (Fin N) (Fin k) ℝ} {c : Matrix (Fin k) (Fin k) ℝ}
    (hc : IsUnit c.det) : projOf (M * c) = projOf M := by
  have hct : IsUnit c.transpose.det := by rwa [Matrix.det_transpose]
  rw [projOf, projOf, Matrix.transpose_mul,
    show c.transpose * M.transpose * (M * c) = c.transpose * (M.transpose * M) * c by
      simp only [Matrix.mul_assoc],
    Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  calc M * c * (c⁻¹ * ((M.transpose * M)⁻¹ * c.transpose⁻¹)) * (c.transpose * M.transpose)
      = M * (c * c⁻¹) * (M.transpose * M)⁻¹ * (c.transpose⁻¹ * c.transpose) * M.transpose := by
        simp only [Matrix.mul_assoc]
    _ = M * (M.transpose * M)⁻¹ * M.transpose := by
        rw [Matrix.mul_nonsing_inv _ hc, Matrix.nonsing_inv_mul _ hct, Matrix.mul_one,
          Matrix.mul_one]

/-- flattening of square matrices -/
def flat (P : Matrix (Fin N) (Fin N) ℝ) : Fin (N * N) → ℝ :=
  fun i => P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- unflattening -/
def unflat (v : Fin (N * N) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => v (finProdFinEquiv (i, j))

lemma unflat_flat (P : Matrix (Fin N) (Fin N) ℝ) : unflat (flat P) = P := by
  ext i j
  simp [flat, unflat]

lemma measurable_flat : Measurable (flat (N := N)) :=
  Measurable.of_eval fun _ => measurable_id.eval_matrix

lemma measurable_unflat : Measurable (unflat (N := N)) :=
  Measurable.of_eval_matrix _ fun _ _ => measurable_pi_apply _

/-- **Component-level measurable frames** (tex 2401–2405: "Data constant on components … can be
included in `b` without changing the conditional measures: disintegrate the tuple, where its
conditional distribution is a point mass, and take the measurable atom"; the frame is then
extracted measurably). Let `E` be a measurable field of `k`-frames, of full rank almost everywhere,
whose *plane* is almost surely constant on almost every leaf of a disintegration of `m` over `π`
(on the stratum: Lemma 5.7, `secondRow_relPlanes_eq`). Then there is a measurable field of
`k`-frames `F` on the label space with `F (π x) = E x c` (`c` invertible) for `m`-almost every `x`:
a frame of the same plane, depending only on the label.

Proof: the orthogonal projections onto the planes are leaf-almost surely constant
(`projOf_mul_unit`); their measurable atom (`Centered2.exists_measurable_atom`, on the flattened
matrices) is a measurable projection field on the labels; `colFrame` extracts a measurable frame
(`colFrame_projOf`).

Hypotheses: `hdis` (D) the disintegration (7.1); `hfull` (the frames have full rank almost
everywhere); `hconst` (Lemma 5.7, "the planes … agree for every two centers on a common component",
tex 1884–1888, read on almost every leaf). -/
theorem exists_cmp_frame {Y B : Type*} [MeasurableSpace Y] [MeasurableSpace B]
    [MeasurableSingletonClass B] {m : Measure Y} [SigmaFinite m] {π : Y → B} {β : Measure B}
    {κ : B → Measure Y} (hdis : IsFiberDisintegration m π β κ)
    {E : Y → Matrix (Fin N) (Fin k) ℝ} (hE : Measurable E)
    (hfull : ∀ᵐ x ∂m, 0 < gramDet (E x))
    (hconst : ∀ᵐ b ∂β, ∃ E₀ : Matrix (Fin N) (Fin k) ℝ,
      ∀ᵐ x ∂κ b, ∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧ E x = E₀ * c) :
    ∃ F : B → Matrix (Fin N) (Fin k) ℝ, Measurable F ∧
      ∀ᵐ x ∂m, ∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧ F (π x) = E x * c := by
  have hfm : Measurable fun x => flat (projOf (E x)) := measurable_flat.comp (measurable_projOf hE)
  obtain ⟨F₀, hF₀m, -, hF₀⟩ := Centered2.exists_measurable_atom hdis hfm (by
    filter_upwards [hconst] with b ⟨E₀, hE₀⟩
    refine ⟨flat (projOf E₀), ?_⟩
    filter_upwards [hE₀] with x ⟨c, hc, hx⟩
    rw [hx, projOf_mul_unit hc])
  refine ⟨fun b => colFrame k (unflat (F₀ b)), (measurable_colFrame k).comp
    (measurable_unflat.comp hF₀m), ?_⟩
  filter_upwards [hF₀, hfull] with x hx hpos
  obtain ⟨c, hc, hcc⟩ := colFrame_projOf hpos
  refine ⟨c, hc, ?_⟩
  rw [← hx, unflat_flat, hcc]

/-- the one-column frame of a vector -/
def colOf {d : ℕ} (y : Fin d → ℝ) : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ => y i

lemma mul_colOf {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ) :
    P * colOf y = colOf (P *ᵥ y) := by
  ext i j
  simp [colOf, Matrix.mul_apply, Matrix.mulVec, dotProduct]

lemma colOf_injective {d : ℕ} : Function.Injective (colOf (d := d)) := fun y y' h => by
  funext i
  exact congrFun (congrFun h i) 0

lemma gramDet_colOf_pos {d : ℕ} {y : Fin d → ℝ} (hy : y ≠ 0) : 0 < gramDet (colOf y) := by
  refine (gramDet_pos_iff _).2 fun c c' h => ?_
  have h0 : ∀ c : Fin 1 → ℝ, colOf y *ᵥ c = c 0 • y := fun c => by
    funext i
    simp [colOf, Matrix.mulVec, dotProduct, mul_comm]
  rw [h0, h0] at h
  have hc : c 0 = c' 0 := smul_left_injective ℝ hy h
  funext j
  rwa [Subsingleton.elim j 0]

/-- frames related by an invertible matrix have the same column span -/
lemma mem_range_mul_unit_iff {d n : ℕ} {M : Matrix (Fin d) (Fin n) ℝ}
    {c : Matrix (Fin n) (Fin n) ℝ} (hc : IsUnit c.det) (x : Fin d → ℝ) :
    x ∈ LinearMap.range (M * c).mulVecLin ↔ x ∈ LinearMap.range M.mulVecLin := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨c *ᵥ v, by
      change M *ᵥ (c *ᵥ v) = x
      rw [Matrix.mulVec_mulVec]
      exact hv⟩
  · rintro ⟨v, hv⟩
    refine ⟨c⁻¹ *ᵥ v, ?_⟩
    change (M * c) *ᵥ (c⁻¹ *ᵥ v) = x
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hc, Matrix.mul_one]
    exact hv

lemma gramDet_mul_unit_pos {d n : ℕ} {M : Matrix (Fin d) (Fin n) ℝ}
    {c : Matrix (Fin n) (Fin n) ℝ} (hM : 0 < gramDet M) (hc : IsUnit c.det) :
    0 < gramDet (M * c) := by
  refine (gramDet_pos_iff _).2 fun v w h => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
  have h1 := (gramDet_pos_iff M).1 hM h
  have h2 := congrArg (c⁻¹ *ᵥ ·) h1
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hc, Matrix.one_mulVec] at h2
  exact h2

/-- **The complement of a line in a plane**: if `y ≠ 0` lies in the column span `W` of a full
rank frame `M` with `k + 1` columns, then `projOf M - projOf y` is the orthogonal projection onto
`W ⊖ ℝy`: an orthogonal projection of trace `k`, with range in `W`, orthogonal to `y`. -/
theorem orthProj_sub_line {d k : ℕ} {M : Matrix (Fin d) (Fin (k + 1)) ℝ} (hM : 0 < gramDet M)
    {y : Fin d → ℝ} (hy0 : y ≠ 0) (hyM : y ∈ LinearMap.range M.mulVecLin) :
    IsOrthProj (projOf M - projOf (colOf y)) ∧ (projOf M - projOf (colOf y)).trace = k ∧
      (∀ u, (projOf M - projOf (colOf y)) *ᵥ u ∈ LinearMap.range M.mulVecLin) ∧
      (∀ u, y ⬝ᵥ ((projOf M - projOf (colOf y)) *ᵥ u) = 0) := by
  have hY := gramDet_colOf_pos hy0
  obtain ⟨⟨hMs, hMi⟩, hMt⟩ := projOf_mem hM
  obtain ⟨⟨hYs, hYi⟩, hYt⟩ := projOf_mem hY
  obtain ⟨c, hc⟩ := hyM
  have hc' : M *ᵥ c = y := hc
  -- `P_M y = y`, `P_Y y = y`
  have hMy : projOf M * colOf y = colOf y := by
    rw [← hc', ← mul_colOf, ← Matrix.mul_assoc, projOf_mul_self hM]
  have hYy : projOf (colOf y) * colOf y = colOf y := projOf_mul_self hY
  have hMyv : projOf M *ᵥ y = y := colOf_injective (by rw [← mul_colOf, hMy])
  have hYyv : projOf (colOf y) *ᵥ y = y := colOf_injective (by rw [← mul_colOf, hYy])
  have hMY : projOf M * projOf (colOf y) = projOf (colOf y) := by
    have e : projOf (colOf y) =
        colOf y * ((colOf y).transpose * colOf y)⁻¹ * (colOf y).transpose := rfl
    rw [e]
    simp only [← Matrix.mul_assoc]
    rw [hMy]
  have hYM : projOf (colOf y) * projOf M = projOf (colOf y) := by
    have := congrArg Matrix.transpose hMY
    rwa [Matrix.transpose_mul, hMs, hYs] at this
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_sub, hMs, hYs]
  · rw [sub_mul, mul_sub, mul_sub, hMi, hYi, hMY, hYM]
    abel
  · rw [Matrix.trace_sub, hMt, hYt]
    push_cast
    ring
  · intro u
    refine ⟨((M.transpose * M)⁻¹ * M.transpose) *ᵥ (u - projOf (colOf y) *ᵥ u), ?_⟩
    change M *ᵥ (((M.transpose * M)⁻¹ * M.transpose) *ᵥ (u - projOf (colOf y) *ᵥ u)) = _
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← projOf, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, hMY, Matrix.sub_mulVec]
  · intro u
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_sub, hMs, hYs,
      Matrix.sub_mulVec, hMyv, hYyv, sub_self, zero_dotProduct]

/-- **A frame of `W⁺` from `(y, A, e)`**: if `y ≠ 0` and the independent columns of `A`
(orthogonal to `y`) lie in `W`, `e ∉ W`, and `W ⊂ W⁺` with `e ∈ W⁺` and `dim W⁺ = n + 2`
(the column span of a full rank frame `Wp`), then every vector of `W⁺` is `a y + A v + t e`
(the sum (7.3) restricted to `W⁺ = W + ℝe` is direct and exhausts `W⁺`). -/
theorem exists_coeffs_of_dim {d n : ℕ} {Wp : Matrix (Fin d) (Fin (n + 2)) ℝ}
    (hWp : 0 < gramDet Wp) {W : Submodule ℝ (Fin d → ℝ)} {y e : Fin d → ℝ}
    {Am : Matrix (Fin d) (Fin n) ℝ} (hy0 : y ≠ 0) (hyW : y ∈ W) (hAW : ∀ v, Am *ᵥ v ∈ W)
    (hAinj : Function.Injective Am.mulVec) (hAy : ∀ v, y ⬝ᵥ (Am *ᵥ v) = 0) (heW : e ∉ W)
    (hW : W ≤ LinearMap.range Wp.mulVecLin) (he : e ∈ LinearMap.range Wp.mulVecLin) :
    ∀ w ∈ LinearMap.range Wp.mulVecLin, ∃ (a : ℝ) (v : Fin n → ℝ) (t : ℝ),
      w = a • y + Am *ᵥ v + t • e := by
  set f : (ℝ × (Fin n → ℝ) × ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    (LinearMap.fst ℝ ℝ ((Fin n → ℝ) × ℝ)).smulRight y +
      Am.mulVecLin ∘ₗ (LinearMap.fst ℝ (Fin n → ℝ) ℝ) ∘ₗ (LinearMap.snd ℝ ℝ ((Fin n → ℝ) × ℝ)) +
      ((LinearMap.snd ℝ (Fin n → ℝ) ℝ) ∘ₗ (LinearMap.snd ℝ ℝ ((Fin n → ℝ) × ℝ))).smulRight e
    with hf
  have hfapp : ∀ x : ℝ × (Fin n → ℝ) × ℝ, f x = x.1 • y + Am *ᵥ x.2.1 + x.2.2 • e := by
    intro x
    simp [hf]
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, v, t⟩ h0
    rw [hfapp] at h0
    dsimp only at h0
    have ht : t = 0 := by
      by_contra ht
      have : e = -t⁻¹ • (a • y + Am *ᵥ v) := by
        have h1 : t • e = -(a • y + Am *ᵥ v) := by
          rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
        rw [neg_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ ht, one_smul]
      exact heW (this ▸ W.smul_mem _ (W.add_mem (W.smul_mem _ hyW) (hAW v)))
    rw [ht, zero_smul, add_zero] at h0
    have ha : a = 0 := by
      have h1 := congrArg (y ⬝ᵥ ·) h0
      simp only [dotProduct_add, dotProduct_smul, hAy v, add_zero, dotProduct_zero,
        smul_eq_mul] at h1
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact h2
      · exact absurd (dotProduct_self_eq_zero.1 h2) hy0
    rw [ha, zero_smul, zero_add] at h0
    have hv : v = 0 := hAinj (by rw [h0, Matrix.mulVec_zero])
    simp [ha, hv, ht]
  have hle : LinearMap.range f ≤ LinearMap.range Wp.mulVecLin := by
    rintro w ⟨x, rfl⟩
    rw [hfapp]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hW (W.smul_mem _ hyW)) (hW (hAW _)))
      (Submodule.smul_mem _ _ he)
  have hdim1 : Module.finrank ℝ (LinearMap.range f) = n + 2 := by
    rw [LinearMap.finrank_range_of_inj hinj]
    simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    omega
  have hdim2 : Module.finrank ℝ (LinearMap.range Wp.mulVecLin) = n + 2 := by
    rw [LinearMap.finrank_range_of_inj ((gramDet_pos_iff Wp).1 hWp), Module.finrank_fin_fun]
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim1, hdim2])
  intro w hw
  rw [← heq] at hw
  obtain ⟨x, rfl⟩ := hw
  exact ⟨x.1, x.2.1, x.2.2, hfapp x⟩

end CmpFrame

end RelPlanes

namespace Thm18

open Dynamics Moduli FlatGr RelPlanes

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

section RelSecondRow

variable (G : Cover (g := g) (κ := κ) μ)

/-- **Relative harmonic coordinates at `p`** (Convention 5.1, tex 1636–1638, and the harmonic
splitting, tex 1645–1646): the vector of `V` with adapted coordinates `(a, z)` has coordinates
`(L(p) a, z - s(p) a)`, Hodge-orthonormal on the absolute part and Euclidean on the harmonic
kernel coordinate (`harmQ_eq_hLr`). -/
noncomputable def hLr (p : G.Mt) : Matrix (Fin (G.V.N + G.V.r)) (Fin (G.V.N + G.V.r)) ℝ :=
  extMat (G.hL p) (-G.hs p)

/-- the inverse of `hLr p` -/
noncomputable def hLrInv (p : G.Mt) : Matrix (Fin (G.V.N + G.V.r)) (Fin (G.V.N + G.V.r)) ℝ :=
  extMat (G.hframe p) (G.hs p * G.hframe p)

lemma hLr_mul_hLrInv (p : G.Mt) : G.hLr p * G.hLrInv p = 1 := by
  rw [hLr, hLrInv, extMat_mul, hL_mul_hframe, Matrix.neg_mul, neg_add_cancel, extMat_one]

lemma hLrInv_mul_hLr (p : G.Mt) : G.hLrInv p * G.hLr p = 1 := by
  rw [hLr, hLrInv, extMat_mul, hframe_mul_hL, Matrix.mul_assoc, hframe_mul_hL, Matrix.mul_one,
    add_neg_cancel, extMat_one]

lemma det_hLr (p : G.Mt) : (G.hLr p).det = (G.hL p).det := det_extMat _ _

lemma isUnit_hLr (p : G.Mt) : IsUnit (G.hLr p).det := by
  rw [det_hLr]; exact G.isUnit_hL p

lemma hLr_mulVec (p : G.Mt) (a : Fin G.V.N → ℝ) (z : Fin G.V.r → ℝ) :
    G.hLr p *ᵥ Fin.append a z = Fin.append (G.hL p *ᵥ a) (z - G.hs p *ᵥ a) := by
  rw [hLr, extMat_mulVec, Matrix.neg_mulVec, neg_add_eq_sub]

/-- adapted coordinates `(a, z) ∈ ℝ^{N+r}` of a vector of `V` -/
noncomputable def acoord (v : Fin G.V.dV → ℝ) : Fin (G.V.N + G.V.r) → ℝ :=
  Fin.append (G.V.adapt v).1 (G.V.adapt v).2

/-- **The ambient harmonic norm is the Euclidean norm of the relative harmonic coordinates.** -/
theorem harmQ_eq_hLr (p : G.Mt) (v : Fin G.V.dV → ℝ) :
    G.harmQ p v = (G.hLr p *ᵥ G.acoord v) ⬝ᵥ (G.hLr p *ᵥ G.acoord v) := by
  rw [acoord, hLr_mulVec, append_dot_append, harmQ, VModel.quad, G.hodgeG_eq, dot_mulVec_gram]
  rfl

/-- **The relative transport in relative harmonic coordinates** from `p` to `h p` (in the marked
cover flat transport is the identity of `V`, tex 2202–2203): `T_r = hLr(h p) hLr(p)⁻¹`.  For
`h = a_{-l}` this is the relative matrix `T = A(a_{-l}, Z)` of Lemma 5.7 "in fixed starting and
compact return norms" (tex 1916–1917), with the ambient harmonic norms at both ends. -/
noncomputable def trR (h : SL(2, ℝ)) (p : G.Mt) :
    Matrix (Fin (G.V.N + G.V.r)) (Fin (G.V.N + G.V.r)) ℝ :=
  G.hLr (h • p) * G.hLrInv p

/-- **The relative transport is an extension of the absolute one** (Section 5.3, tex 1782–1790:
the cocycle `[[A_a, 0], [C, I_K]]`): `T_r = [[trA, 0], [(s(p) - s(h p)) Ψ(p), 1]]`. -/
theorem trR_eq_extMat (h : SL(2, ℝ)) (p : G.Mt) :
    G.trR h p = extMat (G.trA h p) (-G.hs (h • p) * G.hframe p + G.hs p * G.hframe p) := by
  rw [trR, hLr, hLrInv, extMat_mul]
  rfl

/-- `|det T_r| = 1`: the paper's "`|det T| ≥ e^{-o(l)}`" holds exactly. -/
theorem det_sq_trR (h : SL(2, ℝ)) (p : G.Mt) : (G.trR h p).det ^ 2 = 1 := by
  rw [trR_eq_extMat, det_extMat, det_sq_trA]

lemma trR_mul_hLr (h : SL(2, ℝ)) (p : G.Mt) {l : ℕ}
    (P : Matrix (Fin (G.V.N + G.V.r)) (Fin l) ℝ) :
    G.trR h p * (G.hLr p * P) = G.hLr (h • p) * P := by
  rw [trR, Matrix.mul_assoc, ← Matrix.mul_assoc (G.hLrInv p), hLrInv_mul_hLr, Matrix.one_mul]

lemma trR_mulVec_hLr (h : SL(2, ℝ)) (p : G.Mt) (v : Fin (G.V.N + G.V.r) → ℝ) :
    G.trR h p *ᵥ (G.hLr p *ᵥ v) = G.hLr (h • p) *ᵥ v := by
  rw [Matrix.mulVec_mulVec, trR, Matrix.mul_assoc, hLrInv_mul_hLr, Matrix.mul_one]

/-- the absolute part `π E` of a frame `E` of `V` in adapted coordinates -/
def absPart {i : ℕ} (E : Matrix (Fin (G.V.N + G.V.r)) (Fin i) ℝ) :
    Matrix (Fin G.V.N) (Fin i) ℝ :=
  E.submatrix (Fin.castAdd G.V.r) id

/-- **The relative half of the path-and-chart argument of Lemma 5.7** (G): the return charts of
`SecondRowCharts` together with the comparison of the *ambient harmonic norms* (absolute Hodge norm
plus harmonic kernel coordinate) at the two returning endpoints: "Thus the estimates at the second
original center apply with the same matrix in the common marking, up to bounded endpoint
comparisons" (tex 1910–1913), and "all compact endpoint splittings are uniformly conditioned" (tex
1927–1928). On a compact return chart the harmonic splitting is continuous (`hs_cont`), so the
ambient harmonic norms at two points of the chart are comparable. -/
structure RelSecondRowCharts (p p' : G.Mt) extends G.SecondRowCharts p p' where
  /-- (G) "up to bounded endpoint comparisons", for the ambient harmonic norm (squared) -/
  compRel : ∀ (j : ℕ) (v : Fin (G.V.N + G.V.r) → ℝ),
    (G.hLr (SL2.aSL (-(l j : ℝ)) • p) *ᵥ v) ⬝ᵥ (G.hLr (SL2.aSL (-(l j : ℝ)) • p) *ᵥ v) ≤
      C * ((G.hLr (SL2.aSL (-(l j : ℝ)) • p') *ᵥ v) ⬝ᵥ (G.hLr (SL2.aSL (-(l j : ℝ)) • p') *ᵥ v))

variable {G}

/-- a norm comparison between two relative harmonic coordinate systems compares volumes -/
private lemma gramDet_hLr_le {q q' : G.Mt} {C : ℝ}
    (hc : ∀ v, (G.hLr q *ᵥ v) ⬝ᵥ (G.hLr q *ᵥ v) ≤ C * ((G.hLr q' *ᵥ v) ⬝ᵥ (G.hLr q' *ᵥ v)))
    {l : ℕ} (P : Matrix (Fin (G.V.N + G.V.r)) (Fin l) ℝ) :
    gramDet (G.hLr q * P) ≤ C ^ l * gramDet (G.hLr q' * P) := by
  have hK : ∀ v, ((G.hLr q * G.hLrInv q') *ᵥ v) ⬝ᵥ ((G.hLr q * G.hLrInv q') *ᵥ v) ≤
      C * (v ⬝ᵥ v) := by
    intro v
    have h1 := hc (G.hLrInv q' *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hLr_mul_hLrInv, Matrix.one_mulVec] at h1
    exact h1
  have h := gramDet_mul_le_pow hK (G.hLr q' * P)
  rwa [Matrix.mul_assoc, ← Matrix.mul_assoc (G.hLrInv q'), hLrInv_mul_hLr,
    Matrix.one_mul] at h

/-- relative volumes at the first endpoint are controlled by those at the second one -/
lemma RelSecondRowCharts.gramDet_le {p p' : G.Mt} (R : G.RelSecondRowCharts p p') (j : ℕ)
    {l : ℕ} (P : Matrix (Fin (G.V.N + G.V.r)) (Fin l) ℝ) :
    gramDet (G.hLr (SL2.aSL (-(R.l j : ℝ)) • p) * P) ≤
      R.C ^ l * gramDet (G.hLr (SL2.aSL (-(R.l j : ℝ)) • p') * P) :=
  gramDet_hLr_le (R.compRel j) P

/-- the positivity of a sub-frame -/
private lemma gramDet_pos_of_snocCol {d i : ℕ} {E : Matrix (Fin d) (Fin i) ℝ} {y : Fin d → ℝ}
    (h : 0 < gramDet (MixedCase.snocCol E y)) : 0 < gramDet E := by
  have h1 := RelDirections.gramDet_snocCol_le E y
  rcases (gramDet_nonneg E).lt_or_eq with h2 | h2
  · exact h2
  · rw [← h2, zero_mul] at h1
    linarith

/-- **The second volume bound of Lemma 5.7 for the relative planes, at one center** (tex
1925–1928: "The second follows by adjoining the contracting row to the flag. At the return the
lift contributes at most `e^{o(l)}` by the slope estimate, and all compact endpoint splittings are
uniformly conditioned"): along late returns `l_j` of `p`,
`Jac(T_r | ℝy + Ê_i) ≤ e^{-(Λ+1) l + o(l)}`.

Hypotheses (frames in adapted coordinates of `V`):
* `hP` (D): `[Ê_i | y]` has full rank (`y ∉ Ê_i`, since `πy ∉ B ⊃ E_i`).
* `hF` (Proposition 5.3 (ii), "The backward volume on `F_i` over time `j` is `exp(-jΛ_i+o(j))`",
  for the absolute part `π Ê_i = E_i`), along the returns.
* `hslope` (the slope estimate, proof of Proposition 5.3 (iii), tex 1746–1751: "The entire lift has
  norm at most `C_ξ e^{ξL}` outside mass `O_ξ(e^{-c_ξ L})`", read almost surely along the returns):
  at the return the transported plane `Ê_i` is the graph, over its absolute part, of a map `S` of
  norm `e^{o(l)}` (relative harmonic coordinates at the return).
* `hy` (G: "The actual row `y` has harmonic norm one and transports backwards to `e^{-l}` times
  the new second row", tex 1868–1869), in the ambient harmonic norm. -/
theorem relVol_adjoin {p : G.Mt} (lt : ℕ → ℕ) (hlt : Tendsto lt atTop atTop) {i : ℕ}
    (y : Fin (G.V.N + G.V.r) → ℝ) (E : Matrix (Fin (G.V.N + G.V.r)) (Fin i) ℝ)
    (hP : 0 < gramDet (MixedCase.snocCol E y)) {Λ : ℝ}
    (hF : ∀ ε > 0, ∀ᶠ j in atTop, gramDet (G.hL (SL2.aSL (-(lt j : ℝ)) • p) * G.absPart E) ≤
      Real.exp (2 * (-Λ + ε) * lt j) * gramDet (G.hL p * G.absPart E))
    (hslope : ∀ ε > 0, ∀ᶠ j in atTop, ∃ S : Matrix (Fin G.V.r) (Fin G.V.N) ℝ,
      G.hLr (SL2.aSL (-(lt j : ℝ)) • p) * E =
        grMat S * (G.hL (SL2.aSL (-(lt j : ℝ)) • p) * G.absPart E) ∧
      ∀ a, (S *ᵥ a) ⬝ᵥ (S *ᵥ a) ≤ Real.exp (2 * ε * lt j) * (a ⬝ᵥ a))
    (hy : ∀ ε > 0, ∀ᶠ j in atTop,
      (G.hLr (SL2.aSL (-(lt j : ℝ)) • p) *ᵥ y) ⬝ᵥ (G.hLr (SL2.aSL (-(lt j : ℝ)) • p) *ᵥ y) ≤
        Real.exp (2 * (-1 + ε) * lt j) * ((G.hLr p *ᵥ y) ⬝ᵥ (G.hLr p *ᵥ y))) :
    ∀ ε > 0, ∀ᶠ j in atTop,
      gramDet (G.trR (SL2.aSL (-(lt j : ℝ))) p * (G.hLr p * MixedCase.snocCol E y)) ≤
        Real.exp (2 * (-(Λ + 1) + ε) * lt j) * gramDet (G.hLr p * MixedCase.snocCol E y) := by
  have hl : Tendsto (fun j => (lt j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hlt
  have hLp := G.isUnit_hLr p
  have hQ : 0 < gramDet (G.hLr p * MixedCase.snocCol E y) :=
    gramDet_mul_left_pos hLp ((gramDet_pos_iff _).1 hP)
  have hE : 0 < gramDet (G.hLr p * E) :=
    gramDet_mul_left_pos hLp ((gramDet_pos_iff _).1 (gramDet_pos_of_snocCol hP))
  -- Jacobian on the lifted plane, through the slope estimate
  have hJ : ∀ ε > 0, ∀ᶠ j in atTop, gramDet (G.trR (SL2.aSL (-(lt j : ℝ))) p * (G.hLr p * E)) ≤
      Real.exp (2 * (-Λ + ε) * lt j) * gramDet (G.hLr p * E) := by
    have h := jac_le_of_slope hl (i := i) (Λ := Λ)
      (x := fun j => gramDet (G.hL (SL2.aSL (-(lt j : ℝ)) • p) * G.absPart E))
      (y := fun j => gramDet (G.hLr (SL2.aSL (-(lt j : ℝ)) • p) * E)) hE hF
      (fun ε hε => (hslope ε hε).mono fun j ⟨S, hS, hSn⟩ => by
        rw [hS]
        exact gramDet_grMat_mul_le S (Real.exp_pos _).le hSn _)
    intro ε hε
    filter_upwards [h ε hε] with j hj
    rw [trR_mul_hLr]
    exact hj
  have h := SecondRow.vol_adjoin hl (T := fun j => G.trR (SL2.aSL (-(lt j : ℝ))) p)
    (P := G.hLr p * E) (y := G.hLr p *ᵥ y) (by rw [← MixedCase.mul_snocCol]; exact hQ) hJ
    (fun ε hε => (hy ε hε).mono fun j hj => by rw [trR_mulVec_hLr]; exact hj)
  rwa [← MixedCase.mul_snocCol] at h

/-- `e^{ε l}` eventually dominates any constant -/
private lemma eventually_const_le_exp' {l : ℕ → ℝ} (hl : Tendsto l atTop atTop) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, c ≤ Real.exp (ε * l j) :=
  (Real.tendsto_exp_atTop.comp (hl.const_mul_atTop hε)).eventually_ge_atTop c

/-- **Lemma 5.7 on the stratum, relative planes `P_i^r = ℝy + Ê_i`** (tex 1884–1933): two
centers `p`, `p'` related by the return charts of `R` have the same plane `P_i^r` in the common
marking.  Frames in adapted coordinates of `V`: `[Ê_i | y]` at `p` and `[Ê_i' | y]` at `p'`, the
second row `y` being common ("a connected component of the fiber of the second row",
tex 1880–1882); `k = i + 1`, `d = N + r`.

Proof: the paper's, as in the absolute case, with the relative transport `T_j = trR (a_{-l_j}) p`
(`det² = 1`, `det_sq_trR`): least volumes "by taking the inverse exterior norm"
(`least_volume_of_extNormSq`), the volume of both planes by "adjoining the contracting row to the
flag", where "the lift contributes at most `e^{o(l)}` by the slope estimate" (`relVol_adjoin`, at
`p` and at `p'`, the latter transferred to the matrix of `p` by the endpoint comparison
`RelSecondRowCharts.gramDet_le` and a fixed starting comparison), and the singular value step
(`frames_eq_of_least_volumes`).

Hypotheses:
* `R` (G): the path-and-chart half, for the ambient harmonic norms (`RelSecondRowCharts`).
* `hext` (the relative exterior estimates, Lemma 5.5 and its consequence (3), "The same exterior
  estimate applies to the preimage of `B` in the entire relative bundle with its harmonic
  splitting", tex 1849–1852; G: "splitting off the actual row pair with factors `e^{±l}`", tex
  1923–1925): `‖∧^{d-h} T_j‖ ≤ e^{Γ_h l + o(l)}` for `h = k ∓ 1`, i.e. the least `h`-volume is
  `≥ e^{-Γ_h l - o(l)}` (the relative `Γ` sequence has `r' = dim K` zeros, tex 1914–1920).  In the
  absolute case the same input is stated in degree `h` and converted by symplectic duality; the
  relative transport is not symplectic, so the degree `d - h` is stated.
* `hF`, `hF'` (Proposition 5.3 (ii) for `E_i = π Ê_i`), `hslope`, `hslope'` (the slope estimate in
  the proof of Proposition 5.3 (iii)), `hy`, `hy'` (G), at `p` and at `p'` ("the estimates at the
  second original center apply", tex 1912); see `relVol_adjoin`.
* `hP`, `hP'` (D): full rank.
* `hgap` (Theorem 3.1, `λ_n > 0` and `λ_1 < 1`): "`2Γ_k − Γ_{k−1} − Γ_{k+1} > 0`" with
  `Γ_k = Λ + 1` (for `i = n` and `r' > 0` the next entry of the sequence is `0`, so the gap is
  `λ_n > 0`, `lam_pos_of_concave`). Conclusion: "Their starting planes therefore coincide":
  `[Ê_i' | y] = [Ê_i | y] c`. -/
theorem secondRow_relPlanes_eq {p p' : G.Mt} (R : G.RelSecondRowCharts p p') {i : ℕ}
    (hiN : i + 2 ≤ G.V.N + G.V.r) (y : Fin (G.V.N + G.V.r) → ℝ)
    (E E' : Matrix (Fin (G.V.N + G.V.r)) (Fin i) ℝ)
    (hP : 0 < gramDet (MixedCase.snocCol E y)) (hP' : 0 < gramDet (MixedCase.snocCol E' y))
    {Λ Γm Γp : ℝ} (hgap : Γm + Γp < 2 * (Λ + 1))
    (hext : ∀ ε > 0, ∀ᶠ j in atTop,
      extNormSq (G.V.N + G.V.r - i) (G.trR (SL2.aSL (-(R.l j : ℝ))) p) ≤
          Real.exp (2 * (Γm + ε) * R.l j) ∧
        extNormSq (G.V.N + G.V.r - (i + 2)) (G.trR (SL2.aSL (-(R.l j : ℝ))) p) ≤
          Real.exp (2 * (Γp + ε) * R.l j))
    (hF : ∀ ε > 0, ∀ᶠ j in atTop, gramDet (G.hL (SL2.aSL (-(R.l j : ℝ)) • p) * G.absPart E) ≤
      Real.exp (2 * (-Λ + ε) * R.l j) * gramDet (G.hL p * G.absPart E))
    (hF' : ∀ ε > 0, ∀ᶠ j in atTop,
      gramDet (G.hL (SL2.aSL (-(R.l j : ℝ)) • p') * G.absPart E') ≤
        Real.exp (2 * (-Λ + ε) * R.l j) * gramDet (G.hL p' * G.absPart E'))
    (hslope : ∀ ε > 0, ∀ᶠ j in atTop, ∃ S : Matrix (Fin G.V.r) (Fin G.V.N) ℝ,
      G.hLr (SL2.aSL (-(R.l j : ℝ)) • p) * E =
        grMat S * (G.hL (SL2.aSL (-(R.l j : ℝ)) • p) * G.absPart E) ∧
      ∀ a, (S *ᵥ a) ⬝ᵥ (S *ᵥ a) ≤ Real.exp (2 * ε * R.l j) * (a ⬝ᵥ a))
    (hslope' : ∀ ε > 0, ∀ᶠ j in atTop, ∃ S : Matrix (Fin G.V.r) (Fin G.V.N) ℝ,
      G.hLr (SL2.aSL (-(R.l j : ℝ)) • p') * E' =
        grMat S * (G.hL (SL2.aSL (-(R.l j : ℝ)) • p') * G.absPart E') ∧
      ∀ a, (S *ᵥ a) ⬝ᵥ (S *ᵥ a) ≤ Real.exp (2 * ε * R.l j) * (a ⬝ᵥ a))
    (hy : ∀ ε > 0, ∀ᶠ j in atTop,
      (G.hLr (SL2.aSL (-(R.l j : ℝ)) • p) *ᵥ y) ⬝ᵥ (G.hLr (SL2.aSL (-(R.l j : ℝ)) • p) *ᵥ y) ≤
        Real.exp (2 * (-1 + ε) * R.l j) * ((G.hLr p *ᵥ y) ⬝ᵥ (G.hLr p *ᵥ y)))
    (hy' : ∀ ε > 0, ∀ᶠ j in atTop,
      (G.hLr (SL2.aSL (-(R.l j : ℝ)) • p') *ᵥ y) ⬝ᵥ (G.hLr (SL2.aSL (-(R.l j : ℝ)) • p') *ᵥ y) ≤
        Real.exp (2 * (-1 + ε) * R.l j) * ((G.hLr p' *ᵥ y) ⬝ᵥ (G.hLr p' *ᵥ y))) :
    ∃ c : Matrix (Fin (i + 1)) (Fin (i + 1)) ℝ, IsUnit c.det ∧
      MixedCase.snocCol E' y = MixedCase.snocCol E y * c := by
  set T : ℕ → Matrix (Fin (G.V.N + G.V.r)) (Fin (G.V.N + G.V.r)) ℝ :=
    fun j => G.trR (SL2.aSL (-(R.l j : ℝ))) p with hT
  set lr : ℕ → ℝ := fun j => (R.l j : ℝ) with hlr
  have hl : Tendsto lr atTop atTop := tendsto_natCast_atTop_atTop.comp R.tendsto_l
  have hlr0 : ∀ j, 0 ≤ lr j := fun j => Nat.cast_nonneg _
  have hdet : ∀ ε > 0, ∀ᶠ j in atTop, Real.exp (-2 * ε * lr j) ≤ (T j).det ^ 2 := by
    intro ε hε
    refine Filter.Eventually.of_forall fun j => ?_
    rw [hT, det_sq_trR]
    exact Real.exp_le_one_iff.2 (by nlinarith [hlr0 j])
  have hm := SecondRow.least_volume_of_extNormSq (h := i) (by omega) (T := T) (l := lr)
    (Θ := Γm) (fun ε hε => (hext ε hε).mono fun j hj => hj.1) hdet
  have hp := SecondRow.least_volume_of_extNormSq (h := i + 2) hiN (T := T) (l := lr)
    (Θ := Γp) (fun ε hε => (hext ε hε).mono fun j hj => hj.2) hdet
  have hLp := G.isUnit_hLr p
  have hQ : 0 < gramDet (G.hLr p * MixedCase.snocCol E y) :=
    gramDet_mul_left_pos hLp ((gramDet_pos_iff _).1 hP)
  have hQ' : 0 < gramDet (G.hLr p * MixedCase.snocCol E' y) :=
    gramDet_mul_left_pos hLp ((gramDet_pos_iff _).1 hP')
  have hvol := relVol_adjoin R.l R.tendsto_l y E hP hF hslope hy
  have hQp' : 0 < gramDet (G.hLr p' * MixedCase.snocCol E' y) :=
    gramDet_mul_left_pos (G.isUnit_hLr p') ((gramDet_pos_iff _).1 hP')
  have hvol₀ := relVol_adjoin R.l R.tendsto_l y E' hP' hF' hslope' hy'
  have hvol' : ∀ ε > 0, ∀ᶠ j in atTop, gramDet (T j * (G.hLr p * MixedCase.snocCol E' y)) ≤
      Real.exp (2 * (-(Λ + 1) + ε) * lr j) * gramDet (G.hLr p * MixedCase.snocCol E' y) := by
    intro ε hε
    set c₀ : ℝ := |R.C ^ (i + 1)| * (gramDet (G.hLr p' * MixedCase.snocCol E' y) /
      gramDet (G.hLr p * MixedCase.snocCol E' y)) with hc₀
    filter_upwards [hvol₀ (ε / 2) (by linarith), eventually_const_le_exp' hl c₀ hε] with j h1 h2
    have h3 := R.gramDet_le j (MixedCase.snocCol E' y)
    rw [trR_mul_hLr] at h1
    rw [hT]
    dsimp only
    rw [trR_mul_hLr]
    have hpos := Real.exp_pos (2 * (-(Λ + 1) + ε / 2) * lr j)
    have hexp : Real.exp (2 * (-(Λ + 1) + ε) * lr j) =
        Real.exp (ε * lr j) * Real.exp (2 * (-(Λ + 1) + ε / 2) * lr j) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc gramDet (G.hLr (SL2.aSL (-(R.l j : ℝ)) • p) * MixedCase.snocCol E' y)
        ≤ R.C ^ (i + 1) * gramDet (G.hLr (SL2.aSL (-(R.l j : ℝ)) • p') *
            MixedCase.snocCol E' y) := h3
      _ ≤ |R.C ^ (i + 1)| * (Real.exp (2 * (-(Λ + 1) + ε / 2) * lr j) *
            gramDet (G.hLr p' * MixedCase.snocCol E' y)) :=
          (mul_le_mul_of_nonneg_right (le_abs_self _) (gramDet_nonneg _)).trans
            (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
      _ = |R.C ^ (i + 1)| * (gramDet (G.hLr p' * MixedCase.snocCol E' y) /
            gramDet (G.hLr p * MixedCase.snocCol E' y)) *
            (Real.exp (2 * (-(Λ + 1) + ε / 2) * lr j) *
              gramDet (G.hLr p * MixedCase.snocCol E' y)) := by
          field_simp
      _ ≤ Real.exp (ε * lr j) * (Real.exp (2 * (-(Λ + 1) + ε / 2) * lr j) *
              gramDet (G.hLr p * MixedCase.snocCol E' y)) := by
          exact mul_le_mul_of_nonneg_right h2 (mul_nonneg hpos.le (gramDet_nonneg _))
      _ = _ := by rw [hexp]; ring
  obtain ⟨c, hc, hcc⟩ := SecondRow.frames_eq_of_least_volumes (k := i + 1) (Nat.succ_pos i)
    (by omega) hl (Γm := Γm) (Γ := Λ + 1) (Γp := Γp) hgap hm hp hQ hQ' hvol hvol'
  refine ⟨c, hc, ?_⟩
  have e := congrArg (fun M => G.hLrInv p * M) hcc
  simp only [← Matrix.mul_assoc, hLrInv_mul_hLr, Matrix.one_mul] at e
  exact e

end RelSecondRow

end Cover

/-! ### Coordinate data (7.3) from component-level planes -/

section CoordAssembly

open FlatGr RelPlanes

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

namespace StratumInputs

private lemma measurable_mulVec' {β : Type*} [MeasurableSpace β] {d n : ℕ}
    {M : β → Matrix (Fin d) (Fin n) ℝ} {v : β → Fin n → ℝ} (hM : Measurable M)
    (hv : Measurable v) : Measurable fun x => M x *ᵥ v x := by
  refine Measurable.of_eval fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ =>
    (hM.eval_matrix (i := i) (j := j)).mul ((measurable_pi_apply j).comp hv)

/-- the second row of a center is nonzero (`Ω(x, y) = 1`, `dev_area`) -/
lemma dev_snd_ne_zero (p : I.G.Mt) : (I.G.dev p).2 ≠ 0 := by
  intro h
  have h1 := I.G.dev_area p
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- **The coordinate data (7.3) of a stage, constructed from planes** (tex 2401–2405, 2470–2477:
"All these parallel spaces are fixed on the component, since we include `y`"; "Data constant on
components … can be included in `b` …: take the measurable atom").  Given measurable point-level
frames of the stage space `W` (`Wf`, `dw + 1` columns, containing the second row `y`) and of the
larger space `W⁺ = W + ℝe`, of full rank almost everywhere, whose planes are almost surely constant
on almost every component (Lemma 5.7), there are coordinate data `D : CoordData dw dq` (measurable,
exactly constant on components, `ι_Q` prescribed) such that at almost every center `p`:
* the columns of `A p` lie in `W(p)`, are independent and orthogonal to `y` (so `(y, A p)` is a
  frame of `W(p)`: `A p` frames `W ⊖ ℝy`);
* `e p ∈ W⁺(p)` and `e p ∉ W(p)` (the new scalar direction).

Construction: component-level frames `F_W`, `F_{W⁺}` (`exists_cmp_frame`, the measurable atom);
`A p` is the column frame (`colFrame`) of the projection `projOf F_W − projOf y` onto `W ⊖ ℝy`
(`orthProj_sub_line`), with `y` the second row of the component (`comp_fiber`); `e p` is
`F_{W⁺}` applied to the measurable new direction `newDirM F_W F_{W⁺}` (`newDirM_spec`).

Hypotheses: `I7` (G), `η` finite (D); `hκ'` (D: the disintegration (7.1) over the components);
`hWfull`, `hWpfull` (full rank, Proposition 5.3 (iii) and the directness of (7.3)); `hWy` (D:
`y ∈ W`, "we include `y`", tex 2471); `hWconst`, `hWpconst` (Lemma 5.7, `secondRow_relPlanes_eq`,
read on almost every component). -/
theorem exists_coordData_of_planes (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] {β : Measure I.G.Cmp} {κ' : I.G.Cmp → Measure I.G.Mt}
    (hκ' : IsFiberDisintegration (I.G.lift η) I.G.comp β κ') {dw dq : ℕ}
    (ιQ : Matrix (Fin I.G.V.dV) (Fin dq) ℝ)
    (Wf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 1)) ℝ)
    (Wpf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 2)) ℝ)
    (hWm : Measurable Wf) (hWpm : Measurable Wpf)
    (hWfull : ∀ᵐ p ∂(I.G.lift η), 0 < gramDet (Wf p))
    (hWpfull : ∀ᵐ p ∂(I.G.lift η), 0 < gramDet (Wpf p))
    (hWy : ∀ᵐ p ∂(I.G.lift η), (I.G.dev p).2 ∈ LinearMap.range (Wf p).mulVecLin)
    (hWconst : ∀ᵐ b ∂β, ∃ W₀ : Matrix (Fin I.G.V.dV) (Fin (dw + 1)) ℝ,
      ∀ᵐ p ∂κ' b, ∃ c : Matrix (Fin (dw + 1)) (Fin (dw + 1)) ℝ, IsUnit c.det ∧ Wf p = W₀ * c)
    (hWpconst : ∀ᵐ b ∂β, ∃ W₀ : Matrix (Fin I.G.V.dV) (Fin (dw + 2)) ℝ,
      ∀ᵐ p ∂κ' b, ∃ c : Matrix (Fin (dw + 2)) (Fin (dw + 2)) ℝ, IsUnit c.det ∧ Wpf p = W₀ * c) :
    ∃ D : I.CoordData dw dq, D.ιQ = ιQ ∧ ∀ᵐ p ∂(I.G.lift η),
      (∀ v, D.A p *ᵥ v ∈ LinearMap.range (Wf p).mulVecLin) ∧
      Function.Injective (D.A p).mulVec ∧
      (∀ v, (I.G.dev p).2 ⬝ᵥ (D.A p *ᵥ v) = 0) ∧
      D.e p ∈ LinearMap.range (Wpf p).mulVecLin ∧ D.e p ∉ LinearMap.range (Wf p).mulVecLin := by
  have := I7.measurableEq
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨FW, hFWm, hFW⟩ := exists_cmp_frame hκ' hWm hWfull hWconst
  obtain ⟨FWp, hFWpm, hFWp⟩ := exists_cmp_frame hκ' hWpm hWpfull hWpconst
  have hym : Measurable fun p : I.G.Mt => colOf (I.G.dev p).2 :=
    Measurable.of_eval_matrix _ fun i _ =>
      (measurable_pi_apply i).comp (measurable_snd.comp I.G.dev_cont.measurable)
  let D : I.CoordData dw dq :=
    { A := fun p => colFrame dw (projOf (FW (I.G.comp p)) - projOf (colOf (I.G.dev p).2))
      e := fun p => FWp (I.G.comp p) *ᵥ newDirM (FW (I.G.comp p)) (FWp (I.G.comp p))
      ιQ := ιQ
      measurable_A := (measurable_colFrame dw).comp
        ((measurable_projOf (hFWm.comp I.G.measurable_comp)).sub (measurable_projOf hym))
      measurable_e := measurable_mulVec' (hFWpm.comp I.G.measurable_comp)
        (measurable_newDirM (hFWm.comp I.G.measurable_comp) (hFWpm.comp I.G.measurable_comp))
      const_A := fun p p' h => by simp only [h, I.G.comp_fiber p p' h]
      const_e := fun p p' h => by simp only [h] }
  refine ⟨D, rfl, ?_⟩
  filter_upwards [hFW, hFWp, hWfull, hWpfull, hWy] with p ⟨c, hc, hcp⟩ ⟨c', hc', hcp'⟩ hW hWp hy
  have hFpos : 0 < gramDet (FW (I.G.comp p)) := by rw [hcp]; exact gramDet_mul_unit_pos hW hc
  have hFppos : 0 < gramDet (FWp (I.G.comp p)) := by
    rw [hcp']; exact gramDet_mul_unit_pos hWp hc'
  have hrange : ∀ x, x ∈ LinearMap.range (FW (I.G.comp p)).mulVecLin ↔
      x ∈ LinearMap.range (Wf p).mulVecLin := fun x => by
    rw [hcp]; exact mem_range_mul_unit_iff hc x
  have hrange' : ∀ x, x ∈ LinearMap.range (FWp (I.G.comp p)).mulVecLin ↔
      x ∈ LinearMap.range (Wpf p).mulVecLin := fun x => by
    rw [hcp']; exact mem_range_mul_unit_iff hc' x
  obtain ⟨hO, htr, hran, horth⟩ := orthProj_sub_line hFpos (I.dev_snd_ne_zero p)
    ((hrange _).2 hy)
  obtain ⟨-, hnew⟩ := newDirM_spec hFpos hFppos (by omega)
  refine ⟨fun v => ?_, colFrame_injective hO htr, fun v => ?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := colFrame_mem
      (projOf (FW (I.G.comp p)) - projOf (colOf (I.G.dev p).2)) v (k := dw)
    have hu' : (projOf (FW (I.G.comp p)) - projOf (colOf (I.G.dev p).2)) *ᵥ u = D.A p *ᵥ v := hu
    rw [← hrange, ← hu']
    exact hran u
  · obtain ⟨u, hu⟩ := colFrame_mem
      (projOf (FW (I.G.comp p)) - projOf (colOf (I.G.dev p).2)) v (k := dw)
    have hu' : (projOf (FW (I.G.comp p)) - projOf (colOf (I.G.dev p).2)) *ᵥ u = D.A p *ᵥ v := hu
    rw [← hu']
    exact horth u
  · exact (hrange' _).1 ⟨_, rfl⟩
  · intro h
    exact hnew ((hrange _).2 h)

end StratumInputs

end CoordAssembly

end Thm18

end RationalBilliards
