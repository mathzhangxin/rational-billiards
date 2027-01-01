/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Lyapunov.SpectrumFromErgodicTheorem

/-!
# Growth of planes of `B` from the multiplicative ergodic theorem

The Kontsevich–Zorich cocycle on `B` has Oseledets data (`Cover.nonempty_metData`); the volume of a
plane grows at the sum of the rates of its columns when an invariant pairing with a plane of
opposite rates is nondegenerate (`Ruelle79.tendsto_log_gramDet_of_rates`); the resulting rates for
the flags of Section 4 are `Thm18.rates_of_met`.
-/

open MeasureTheory Filter Topology Matrix

noncomputable section

namespace Ruelle79

open RationalBilliards

variable {m : ℕ}

lemma isUnit_det_of_symp' {J A : Matrix (Fin m) (Fin m) ℝ} (hJo : Jᵀ * J = 1)
    (hA : Aᵀ * J * A = J) : IsUnit A.det := by
  have hJ : J.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hJo
    rw [det_mul, det_transpose, h0, mul_zero, det_one] at this
    exact zero_ne_one this
  have h := congrArg Matrix.det hA
  rw [det_mul, det_mul, det_transpose] at h
  refine isUnit_iff_ne_zero.2 fun h0 => hJ ?_
  rw [h0, zero_mul, zero_mul] at h
  exact h.symm

private lemma col_mul' {d l : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (Q : Matrix (Fin d) (Fin l) ℝ)
    (i : Fin l) : (fun a => (A * Q) a i) = A *ᵥ (fun a => Q a i) := by
  ext a; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma mulVec_ne_zero' {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det)
    {v : Fin m → ℝ} (hv : v ≠ 0) : A *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have := congrArg (fun w => A⁻¹ *ᵥ w) h
  simpa [mulVec_mulVec, nonsing_inv_mul _ hA] using this

/-- **Volume growth from vector rates and an invariant dual pairing** (for an arbitrary sequence
of matrices preserving a fixed orthogonal form `J`, so that it applies to forward and to backward
iterates): if the columns `q_i` of `Q` have rates `a_i`, the columns `q'_i` of `Q'` have rates
`b_i`, `Σ b = -Σ a` and `det(Q'ᵀ J Q) ≠ 0`, then `(1/2n) log vol(A_n Q)² → Σ a`. -/
theorem tendsto_log_gramDet_of_rates (J : Matrix (Fin m) (Fin m) ℝ) (hJo : Jᵀ * J = 1)
    (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (hA : ∀ n, (A n)ᵀ * J * A n = J) {l : ℕ}
    (Q Q' : Matrix (Fin m) (Fin l) ℝ) (a b : Fin l → ℝ)
    (hQ0 : ∀ i, (fun k => Q k i) ≠ 0) (hQ'0 : ∀ i, (fun k => Q' k i) ≠ 0)
    (hQ : ∀ i, Tendsto (fun n : ℕ => Real.log (eucl (A n *ᵥ fun k => Q k i)) / n) atTop
      (𝓝 (a i)))
    (hQ' : ∀ i, Tendsto (fun n : ℕ => Real.log (eucl (A n *ᵥ fun k => Q' k i)) / n) atTop
      (𝓝 (b i)))
    (hpair : (Q'ᵀ * J * Q).det ≠ 0) (hopp : ∑ i, b i = -∑ i, a i) :
    Tendsto (fun n : ℕ => Real.log (gramDet (A n * Q)) / (2 * n)) atTop (𝓝 (∑ i, a i)) := by
  have hAu : ∀ n, IsUnit (A n).det := fun n => isUnit_det_of_symp' hJo (hA n)
  set c := (Q'ᵀ * J * Q).det ^ 2 with hc
  have hcpos : 0 < c := by positivity
  set e : ℕ → Fin l → ℝ := fun n i => eucl (A n *ᵥ (fun k => Q k i)) with he
  set e' : ℕ → Fin l → ℝ := fun n i => eucl (A n *ᵥ (fun k => Q' k i)) with he'
  have hepos : ∀ n i, 0 < e n i := fun n i => eucl_pos (mulVec_ne_zero' (hAu n) (hQ0 i))
  have he'pos : ∀ n i, 0 < e' n i := fun n i => eucl_pos (mulVec_ne_zero' (hAu n) (hQ'0 i))
  have hup : ∀ n, gramDet (A n * Q) ≤ ∏ i, e n i ^ 2 := fun n => by
    refine (gramDet_le_prod_col _).trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
    rw [col_mul', he, eucl_sq]
  have hup' : ∀ n, gramDet (A n * Q') ≤ ∏ i, e' n i ^ 2 := fun n => by
    refine (gramDet_le_prod_col _).trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
    rw [col_mul', he', eucl_sq]
  have hlow : ∀ n, c ≤ (∏ i, e' n i ^ 2) * gramDet (A n * Q) := fun n => by
    have e1 : Q'ᵀ * J * Q = (A n * Q')ᵀ * (J * (A n * Q)) := by
      calc Q'ᵀ * J * Q = Q'ᵀ * ((A n)ᵀ * J * A n) * Q := by rw [hA n]
        _ = _ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
    have h1 := det_transpose_mul_sq_le (J * (A n * Q)) (A n * Q')
    rw [gramDet_orthogonal_mul hJo, ← e1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hup' n) (gramDet_nonneg _))
  have hprodpos : ∀ n, 0 < ∏ i, e' n i ^ 2 := fun n =>
    Finset.prod_pos fun i _ => pow_pos (he'pos n i) 2
  have hGpos : ∀ n, 0 < gramDet (A n * Q) := fun n => by
    by_contra h
    have := hlow n
    nlinarith [gramDet_nonneg (A n * Q), hprodpos n]
  have hlog_prod : ∀ (n : ℕ) (f : ℕ → Fin l → ℝ), (∀ i, 0 < f n i) →
      Real.log (∏ i, f n i ^ 2) = ∑ i, 2 * Real.log (f n i) := fun n f hf => by
    rw [Real.log_prod (fun i _ => (pow_pos (hf i) 2).ne')]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.log_pow]; push_cast; ring
  have hU : ∀ n : ℕ, 1 ≤ n → Real.log (gramDet (A n * Q)) / (2 * n) ≤
      ∑ i, Real.log (e n i) / n := fun n hn => by
    have hn' : (0 : ℝ) < 2 * n := by positivity
    have h := Real.log_le_log (hGpos n) (hup n)
    rw [hlog_prod n e (hepos n)] at h
    rw [div_le_iff₀ hn', Finset.sum_mul]
    refine h.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    field_simp
  have hL : ∀ n : ℕ, 1 ≤ n → Real.log c / (2 * n) - ∑ i, Real.log (e' n i) / n ≤
      Real.log (gramDet (A n * Q)) / (2 * n) := fun n hn => by
    have hn' : (0 : ℝ) < 2 * n := by positivity
    have h := Real.log_le_log hcpos (hlow n)
    rw [Real.log_mul (hprodpos n).ne' (hGpos n).ne', hlog_prod n e' (he'pos n)] at h
    rw [le_div_iff₀ hn', sub_mul, Finset.sum_mul]
    have : ∑ i, Real.log (e' n i) / n * (2 * n) = ∑ i, 2 * Real.log (e' n i) :=
      Finset.sum_congr rfl fun i _ => by field_simp
    rw [this, div_mul_cancel₀ _ hn'.ne']
    linarith
  have hlimU : Tendsto (fun n : ℕ => ∑ i, Real.log (e n i) / n) atTop (𝓝 (∑ i, a i)) :=
    tendsto_finsetSum _ fun i _ => hQ i
  have hlimL : Tendsto (fun n : ℕ => Real.log c / (2 * n) - ∑ i, Real.log (e' n i) / n) atTop
      (𝓝 (∑ i, a i)) := by
    have h1 : Tendsto (fun n : ℕ => Real.log c / (2 * n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have h2 : Tendsto (fun n : ℕ => ∑ i, Real.log (e' n i) / n) atTop (𝓝 (∑ i, b i)) :=
      tendsto_finsetSum _ fun i _ => hQ' i
    have := h1.sub h2
    rwa [zero_sub, hopp, neg_neg] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlimL hlimU
    (eventually_atTop.2 ⟨1, hL⟩) (eventually_atTop.2 ⟨1, hU⟩)

/-- For a strictly increasing `f : Fin l → Fin m`, `i ≤ f i`. -/
private lemma le_strictMono_val {l : ℕ} {f : Fin l → Fin m} (hf : StrictMono f) :
    ∀ i : Fin l, (i : ℕ) ≤ f i := by
  intro ⟨i, hi⟩
  induction i with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 : f ⟨k, by omega⟩ < f ⟨k + 1, hi⟩ := hf (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))
    have h3 : (f ⟨k, by omega⟩ : ℕ) < f ⟨k + 1, hi⟩ := h2
    simp only at h1 ⊢
    omega

/-- **Top sums**: for an antitone sequence `c` on `Fin m`, every `l`-subset has sum at most the
sum of the first `l` terms. -/
lemma sum_subsetEmb_le {l : ℕ} (hl : l ≤ m) {c : Fin m → ℝ} (hc : Antitone c)
    (S : {S : Finset (Fin m) // S.card = l}) :
    ∑ i : Fin l, c (subsetEmb S i) ≤ ∑ i : Fin l, c (Fin.castLE hl i) := by
  refine Finset.sum_le_sum fun i _ => hc ?_
  have h := le_strictMono_val (S.1.orderEmbOfFin S.2).strictMono i
  show (Fin.castLE hl i : ℕ) ≤ (subsetEmb S i : ℕ)
  simpa [subsetEmb] using h

/-- `(Pᵀ J R)_{ij}` is the pairing of the `i`-th column of `P` with the `j`-th column of `R`. -/
lemma transpose_mul_mul_apply {ι ι' : Type*} (J : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin m) ι ℝ) (R : Matrix (Fin m) ι' ℝ) (i : ι) (j : ι') :
    (Pᵀ * J * R) i j = form J (fun k => P k i) (fun k => R k j) := by
  simp only [form, Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma mulVec_of_cols {l : ℕ} (v : Fin l → Fin m → ℝ) (w : Fin l → ℝ) :
    (Matrix.of fun k i => v i k) *ᵥ w = ∑ i, w i • v i := by
  ext k
  simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma injective_of_cols {l : ℕ} {v : Fin l → Fin m → ℝ} (hv : LinearIndependent ℝ v) :
    Function.Injective (Matrix.of fun k i => v i k).mulVec := by
  intro w w' h
  have h' : ∑ i, (w - w') i • v i = 0 := by
    rw [← mulVec_of_cols, mulVec_sub, h, sub_self]
  have := Fintype.linearIndependent_iff.1 hv _ h'
  funext i
  exact sub_eq_zero.1 (this i)

/-- **Growth of the exterior norms from a basis of vectors with rates** (the content of
`StratumInputs.rates`, linear algebra + [Ru79] Thm 3.1).  Let `A_n` preserve an orthogonal form
`J`, and let `u_0, …, u_{m-1}` be a basis whose vectors have exponential rates `c_0 > ⋯ > c_{m-1}`
under `A_n`, with symmetric rates `c_{m-1-j} = -c_j` and the pairing pattern of a symplectic
Oseledets basis (`J(u_i, u_j) = 0` unless `j = m-1-i`, `J(u_i, u_{m-1-i}) ≠ 0`).  Then
`(1/2n) log ‖⋀^l A_n‖² → c_0 + ⋯ + c_{l-1}`.  Upper bound: `A_n = (A_n E) E⁻¹`, comparison with the
coordinate planes of the basis and Hadamard; lower bound: the plane of the top `l` vectors
(`tendsto_log_gramDet_of_rates`, partner = the bottom `l` vectors). -/
theorem tendsto_log_extNormSq_of_basis (J : Matrix (Fin m) (Fin m) ℝ) (hJo : Jᵀ * J = 1)
    (A : ℕ → Matrix (Fin m) (Fin m) ℝ) (hA : ∀ n, (A n)ᵀ * J * A n = J)
    (u : Fin m → Fin m → ℝ) (hu : LinearIndependent ℝ u)
    (c : Fin m → ℝ) (hc : StrictAnti c) (hsym : ∀ j, c (Fin.rev j) = -c j)
    (hrate : ∀ j, Tendsto (fun n : ℕ => Real.log (eucl (A n *ᵥ u j)) / n) atTop (𝓝 (c j)))
    (hpair0 : ∀ i j, j ≠ Fin.rev i → form J (u i) (u j) = 0)
    (hpair : ∀ i, form J (u i) (u (Fin.rev i)) ≠ 0) {l : ℕ} (hl : l ≤ m) :
    Tendsto (fun n : ℕ => Real.log (extNormSq l (A n)) / (2 * n)) atTop
      (𝓝 (∑ i : Fin l, c (Fin.castLE hl i))) := by
  have hu0 : ∀ j, u j ≠ 0 := fun j => hu.ne_zero j
  set Ct := ∑ i : Fin l, c (Fin.castLE hl i) with hCt
  -- the top plane and its partner
  set Q : Matrix (Fin m) (Fin l) ℝ := Matrix.of fun k i => u (Fin.castLE hl i) k with hQdef
  set Q' : Matrix (Fin m) (Fin l) ℝ := Matrix.of fun k i => u (Fin.rev (Fin.castLE hl i)) k
    with hQ'def
  have hMdiag : ∀ i j, i ≠ j → (Q'ᵀ * J * Q) i j = 0 := by
    intro i j hij
    rw [transpose_mul_mul_apply]
    refine hpair0 _ _ ?_
    rw [Fin.rev_rev]
    exact fun h => hij (Fin.castLE_injective hl h).symm
  have hMii : ∀ i, (Q'ᵀ * J * Q) i i ≠ 0 := by
    intro i
    rw [transpose_mul_mul_apply]
    have h := hpair (Fin.rev (Fin.castLE hl i))
    rwa [Fin.rev_rev] at h
  have hpairQ : (Q'ᵀ * J * Q).det ≠ 0 := by
    have e : Q'ᵀ * J * Q = Matrix.diagonal fun i => (Q'ᵀ * J * Q) i i := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · rw [hMdiag i j hij, Matrix.diagonal_apply_ne _ hij]
    rw [e, det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hMii i
  have hvol := tendsto_log_gramDet_of_rates J hJo A hA Q Q' (fun i => c (Fin.castLE hl i))
    (fun i => c (Fin.rev (Fin.castLE hl i))) (fun i => hu0 _) (fun i => hu0 _)
    (fun i => hrate _) (fun i => hrate _) hpairQ
    (by simp only [hsym, Finset.sum_neg_distrib])
  have hQinj : Function.Injective Q.mulVec :=
    injective_of_cols (hu.comp _ (Fin.castLE_injective hl))
  have hgQ : 0 < gramDet Q := (gramDet_pos_iff Q).2 hQinj
  have hAu : ∀ n, IsUnit (A n).det := fun n => isUnit_det_of_symp' hJo (hA n)
  have hgAQ : ∀ n, 0 < gramDet (A n * Q) := fun n =>
    (gramDet_pos_iff _).2 fun v w h => hQinj (by
      have := congrArg (fun z => (A n)⁻¹ *ᵥ z) h
      simp only [mulVec_mulVec] at this
      rwa [← Matrix.mul_assoc, nonsing_inv_mul _ (hAu n), Matrix.one_mul] at this)
  have hext_ge : ∀ n, gramDet (A n * Q) ≤ extNormSq l (A n) * gramDet Q := fun n =>
    gramDet_mul_le_extNormSq _ _
  have hextpos : ∀ n, 0 < extNormSq l (A n) := fun n => by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h hgQ.le
    linarith [hext_ge n, hgAQ n]
  -- the lower bound
  have hlowlim : Tendsto (fun n : ℕ => Real.log (gramDet (A n * Q)) / (2 * n) -
      Real.log (gramDet Q) / (2 * n)) atTop (𝓝 Ct) := by
    have h1 : Tendsto (fun n : ℕ => Real.log (gramDet Q) / (2 * n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    simpa using hvol.sub h1
  have hlow : ∀ n : ℕ, 1 ≤ n → Real.log (gramDet (A n * Q)) / (2 * n) -
      Real.log (gramDet Q) / (2 * n) ≤ Real.log (extNormSq l (A n)) / (2 * n) := by
    intro n hn
    have hn' : (0 : ℝ) < 2 * n := by positivity
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hn'.le
    have h := Real.log_le_log (hgAQ n) (hext_ge n)
    rw [Real.log_mul (hextpos n).ne' hgQ.ne'] at h
    linarith
  -- the upper bound
  set E : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k j => u j k with hEdef
  have hE : IsUnit E.det := by
    rw [← isUnit_iff_isUnit_det, ← linearIndependent_col_iff_isUnit]
    exact hu
  set K₀ := extNormSq l E⁻¹ with hK₀
  set nS := (Finset.univ : Finset {S : Finset (Fin m) // S.card = l}).card with hnS
  set K := (m.choose l : ℝ) * nS * K₀ with hK
  have hK0 : 0 ≤ K := by
    have := extNormSq_nonneg (l := l) E⁻¹
    positivity
  have hup : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, Real.log (extNormSq l (A n)) / (2 * n) ≤
      Real.log (K + 1) / (2 * n) + (Ct + l * ε) := by
    intro ε hε
    have hev : ∀ᶠ n : ℕ in atTop, ∀ j, Real.log (eucl (A n *ᵥ u j)) / n < c j + ε :=
      Filter.eventually_all.2 fun j =>
        (hrate j).eventually (gt_mem_nhds (by linarith))
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hn' : (0 : ℝ) < 2 * n := by positivity
    have hcol : ∀ j, eucl (A n *ᵥ u j) ^ 2 ≤ Real.exp (2 * n * (c j + ε)) := by
      intro j
      have hpos : 0 < eucl (A n *ᵥ u j) := eucl_pos (mulVec_ne_zero' (hAu n) (hu0 j))
      have h1 : Real.log (eucl (A n *ᵥ u j)) < n * (c j + ε) := by
        have := hn j
        rwa [div_lt_iff₀ hn0, mul_comm] at this
      have h2 : eucl (A n *ᵥ u j) < Real.exp (n * (c j + ε)) :=
        (Real.log_lt_iff_lt_exp hpos).1 h1
      calc eucl (A n *ᵥ u j) ^ 2 ≤ Real.exp (n * (c j + ε)) ^ 2 :=
            pow_le_pow_left₀ hpos.le h2.le 2
        _ = Real.exp (2 * n * (c j + ε)) := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have hS : ∀ S : {S : Finset (Fin m) // S.card = l},
        gramDet ((A n * E).submatrix id (subsetEmb S)) ≤ Real.exp (2 * n * (Ct + l * ε)) := by
      intro S
      refine (gramDet_le_prod_col _).trans ?_
      have e1 : ∀ i, (fun a => (A n * E).submatrix id (subsetEmb S) a i) =
          A n *ᵥ u (subsetEmb S i) := fun i => by
        rw [show (fun a => (A n * E).submatrix id (subsetEmb S) a i) =
          (fun a => (A n * E) a (subsetEmb S i)) from rfl, col_mul']
        rfl
      calc ∏ i, (fun a => (A n * E).submatrix id (subsetEmb S) a i) ⬝ᵥ
            (fun a => (A n * E).submatrix id (subsetEmb S) a i)
          = ∏ i, eucl (A n *ᵥ u (subsetEmb S i)) ^ 2 :=
            Finset.prod_congr rfl fun i _ => by rw [e1, eucl_sq]
        _ ≤ ∏ i, Real.exp (2 * n * (c (subsetEmb S i) + ε)) :=
            Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hcol _
        _ = Real.exp (2 * n * (∑ i, c (subsetEmb S i) + l * ε)) := by
            rw [← Real.exp_sum]; congr 1
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ Real.exp (2 * n * (Ct + l * ε)) := by
            refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hn'.le)
            linarith [sum_subsetEmb_le hl hc.antitone S]
    set B := Real.exp (2 * n * (Ct + l * ε)) with hB
    have hM : ∑ S : {S : Finset (Fin m) // S.card = l},
        gramDet ((A n * E).submatrix id (subsetEmb S)) ≤ nS * B := by
      calc _ ≤ ∑ _S : {S : Finset (Fin m) // S.card = l}, B := Finset.sum_le_sum fun S _ => hS S
        _ = nS * B := by rw [Finset.sum_const, nsmul_eq_mul]
    have hext1 : extNormSq l (A n * E) ≤ (m.choose l : ℝ) * (nS * B) := by
      refine extNormSq_le_choose_mul (by positivity) fun S => ?_
      refine le_trans ?_ hM
      exact Finset.single_le_sum (f := fun S : {S : Finset (Fin m) // S.card = l} =>
        gramDet ((A n * E).submatrix id (subsetEmb S))) (fun T _ => gramDet_nonneg _)
        (Finset.mem_univ S)
    have hext2 : extNormSq l (A n) ≤ (K + 1) * B := by
      have e : A n = A n * E * E⁻¹ := by rw [Matrix.mul_assoc, mul_nonsing_inv _ hE, mul_one]
      calc extNormSq l (A n) = extNormSq l (A n * E * E⁻¹) := by rw [← e]
        _ ≤ extNormSq l (A n * E) * K₀ := extNormSq_mul_le _ _
        _ ≤ (m.choose l : ℝ) * (nS * B) * K₀ :=
            mul_le_mul_of_nonneg_right hext1 (extNormSq_nonneg _)
        _ = K * B := by rw [hK]; ring
        _ ≤ (K + 1) * B := by nlinarith [Real.exp_pos (2 * n * (Ct + l * ε))]
    have hl1 := Real.log_le_log (hextpos n) hext2
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at hl1
    rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    linarith
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [hlowlim.eventually (lt_mem_nhds ha), eventually_ge_atTop 1] with n h1 h2
    exact lt_of_lt_of_le h1 (hlow n h2)
  · set ε := (b - Ct) / (4 * (l + 1)) with hε
    have hεpos : 0 < ε := by rw [hε]; apply div_pos <;> [linarith; positivity]
    have hlε : l * ε < (b - Ct) / 2 := by
      rw [hε]
      have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h0 : Tendsto (fun n : ℕ => Real.log (K + 1) / (2 * n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    filter_upwards [hup ε hεpos, h0.eventually (gt_mem_nhds (by linarith : (0:ℝ) < (b - Ct) / 2))]
      with n h1 h2
    linarith

section MET

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {τ : Ω ≃ᵐ Ω}
  {T : Ω → Matrix (Fin m) (Fin m) ℝ}

namespace METData

private lemma eq_zero_of_forall_W'' (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ)
    {J : Matrix (Fin m) (Fin m) ℝ} (hJ : IsUnit J.det) (u : Fin m → ℝ)
    (h : ∀ j, ∀ w ∈ D.W x j, form J u w = 0) : u = 0 := by
  have h0 : ∀ w, form J u w = 0 := fun w => by
    have hw : w ∈ ⨆ j, D.W x j := by rw [D.iSup_eq_top x hx]; trivial
    exact Submodule.iSup_induction _ (motive := fun w => form J u w = 0) hw h
      (form_zero_right J u) fun a b ha hb => by rw [form_add_right, ha, hb, add_zero]
  have := h0 (J⁻¹ *ᵥ u)
  rw [form, mulVec_mulVec, mul_nonsing_inv _ hJ, one_mulVec] at this
  exact dotProduct_self_eq_zero.1 this

/-- **Simple symplectic Oseledets data at a point** ([Ru79] Thm 3.1 + §3.2, `J`-invariance):
if the cocycle preserves a nondegenerate `J` and `x ∈ Δ` has `s(x) = m` exponents (simple
spectrum), then the exponents are symmetric, `λ^{(m-1-r)} = -λ^{(r)}`, and there is a basis
`u_r ∈ W_x^{(r)}` with `J(u_i, u_j) = 0` unless `j = m-1-i` and `J(u_i, u_{m-1-i}) ≠ 0`. -/
theorem simple_basis (D : METData ρ τ T) (hdet : ∀ x, IsUnit (T x).det)
    (J : Matrix (Fin m) (Fin m) ℝ) (hJdet : IsUnit J.det) (hJ : ∀ y, (T y)ᵀ * J * T y = J)
    {x : Ω} (hx : x ∈ D.Δ) (hs : D.s x = m) :
    ∃ u : Fin m → Fin m → ℝ, LinearIndependent ℝ u ∧ (∀ r : Fin m, u r ∈ D.W x r) ∧
      (∀ r : Fin m, D.lam x (Fin.rev r) = -D.lam x r) ∧
      (∀ i j : Fin m, j ≠ Fin.rev i → form J (u i) (u j) = 0) ∧
      (∀ i : Fin m, form J (u i) (u (Fin.rev i)) ≠ 0) := by
  classical
  have hr : ∀ r : Fin m, (r : ℕ) < D.s x := fun r => by rw [hs]; exact r.2
  -- symmetry of the exponents
  have hpart : ∀ r : Fin m, ∃ r' : Fin m, D.lam x r' = -D.lam x r := fun r => by
    obtain ⟨r', hr', hl, -⟩ := D.exists_partner hdet J hJdet hJ hx (hr r)
    exact ⟨⟨r', by omega⟩, hl⟩
  choose σ hσ using hpart
  have hσanti : StrictAnti σ := by
    intro a b hab
    by_contra hle
    push Not at hle
    have h1 : D.lam x a < D.lam x b := D.lam_strictMono x hx a b hab (hr b)
    rcases hle.lt_or_eq with hlt | heq
    · have := D.lam_strictMono x hx (σ a) (σ b) hlt (hr _)
      rw [hσ, hσ] at this; linarith
    · have := congrArg (D.lam x ∘ Fin.val) heq
      simp only [Function.comp_apply, hσ] at this; linarith
  have hσrev : ∀ r, σ r = Fin.rev r := by
    have hmono : StrictMono (Fin.rev ∘ σ) := fun a b hab => Fin.rev_lt_rev.2 (hσanti hab)
    intro r
    have := congrFun hmono.eq_id r
    simp only [Function.comp_apply, id] at this
    have h2 := congrArg Fin.rev this
    rwa [Fin.rev_rev] at h2
  have hsym : ∀ r : Fin m, D.lam x (Fin.rev r) = -D.lam x r := fun r => by
    rw [← hσrev, hσ]
  -- the basis
  have hex : ∀ r : Fin m, ∃ u ∈ D.W x r, u ≠ 0 := fun r =>
    Submodule.exists_mem_ne_zero_of_ne_bot (D.W_ne_bot hx (hr r))
  choose u hu hu0 using hex
  have hind : LinearIndependent ℝ u :=
    iSupIndep.linearIndependent (fun r : Fin m => D.W x r)
      ((D.indep x hx).comp Fin.val_injective) hu hu0
  -- each summand is a line
  have hdim : ∀ r : Fin m, Module.finrank ℝ (D.W x r) = 1 := by
    have hsum := D.sum_finrank_W hx
    rw [hs] at hsum
    have hpos : ∀ r ∈ Finset.range m, 1 ≤ Module.finrank ℝ (D.W x r) := fun r hr' =>
      Submodule.one_le_finrank_iff.2 (D.W_ne_bot hx (by rw [hs]; exact Finset.mem_range.1 hr'))
    intro r
    by_contra hne
    have hlt : ∑ _r ∈ Finset.range m, 1 < ∑ r ∈ Finset.range m, Module.finrank ℝ (D.W x r) :=
      Finset.sum_lt_sum hpos ⟨r, Finset.mem_range.2 r.2, by
        have := hpos r (Finset.mem_range.2 r.2); omega⟩
    simp at hlt; omega
  have hline : ∀ r : Fin m, D.W x r = Submodule.span ℝ {u r} := fun r => by
    refine (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 (hu r))
      ?_).symm
    rw [finrank_span_singleton (hu0 r), hdim]
  have hne : ∀ i j : Fin m, j ≠ Fin.rev i → D.lam x i + D.lam x j ≠ 0 := by
    intro i j hj h
    apply hj
    have h' : D.lam x j = D.lam x (Fin.rev i) := by rw [hsym]; linarith
    exact Fin.ext (D.lam_injOn hx (hr j) (hr _) h')
  have hpair0 : ∀ i j : Fin m, j ≠ Fin.rev i → form J (u i) (u j) = 0 := fun i j hj =>
    D.form_eq_zero hdet J hJ hx (hu i) (hu j) (hne i j hj)
  refine ⟨u, hind, hu, hsym, hpair0, fun i h0 => hu0 i ?_⟩
  refine D.eq_zero_of_forall_W'' hx hJdet (u i) fun j w hw => ?_
  by_cases hj : j < m
  · by_cases hji : (⟨j, hj⟩ : Fin m) = Fin.rev i
    · rw [show j = ((Fin.rev i : Fin m) : ℕ) from congrArg Fin.val hji, hline] at hw
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [form_smul_right, h0]; simp
    · exact D.form_eq_zero hdet J hJ hx (hu i) hw (hne i ⟨j, hj⟩ hji)
  · rw [D.W_eq_bot x hx j (by omega)] at hw
    rw [(Submodule.mem_bot ℝ).1 hw, form_zero_right]

/-- Backward rate along `n ∈ ℕ` ([Ru79] Thm 3.1, `k → -∞`): `(1/n) log ‖T_x^{-n} u‖ → -λ`. -/
lemma rate_neg_nat (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) {r : ℕ} {u : Fin m → ℝ}
    (hu : u ∈ D.W x r) (hu0 : u ≠ 0) :
    Tendsto (fun n : ℕ => Real.log (eucl (iterZ τ.toEquiv T (-(n : ℤ)) x *ᵥ u)) / n) atTop
      (𝓝 (-D.lam x r)) := by
  have hφ : Tendsto (fun n : ℕ => -(n : ℤ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  refine ((D.rate_atBot x hx r u hu hu0).comp hφ).neg.congr fun n => ?_
  simp only [Function.comp_apply, Int.cast_neg, Int.cast_natCast, div_neg, neg_neg]

/-- **Forward exterior growth at a point with simple spectrum** ([Ru79] Thm 3.1 for the summands,
no exterior-power clause): `(1/2n) log ‖⋀^l T_x^n‖² → λ^{(m-1)} + ⋯ + λ^{(m-l)}` (the `l`
largest exponents). -/
theorem tendsto_log_extNormSq_fwd (D : METData ρ τ T) (hdet : ∀ x, IsUnit (T x).det)
    (J : Matrix (Fin m) (Fin m) ℝ) (hJo : Jᵀ * J = 1) (hJ : ∀ y, (T y)ᵀ * J * T y = J)
    {x : Ω} (hx : x ∈ D.Δ) (hs : D.s x = m) {l : ℕ} (hl : l ≤ m) :
    Tendsto (fun n : ℕ => Real.log (extNormSq l (iter τ T n x)) / (2 * n)) atTop
      (𝓝 (∑ i : Fin l, D.lam x (Fin.rev (Fin.castLE hl i)))) := by
  have hJdet : IsUnit J.det := isUnit_det_of_symp' hJo (by rw [hJo, Matrix.one_mul])
  obtain ⟨u, hind, hu, hsym, hp0, hp⟩ := D.simple_basis hdet J hJdet hJ hx hs
  have hu0 : ∀ r, u r ≠ 0 := fun r => hind.ne_zero r
  refine tendsto_log_extNormSq_of_basis J hJo (fun n => iter τ T n x)
    (fun n => iter_symp τ T J hJ n x) (fun j => u (Fin.rev j))
    (hind.comp _ Fin.rev_injective) (fun j => D.lam x (Fin.rev j)) ?_ ?_
    (fun j => D.rate_nat hx (hu _) (hu0 _)) ?_ ?_ hl
  · intro a b hab
    exact D.lam_strictMono x hx _ _ (Fin.rev_lt_rev.2 hab) (by rw [hs]; exact (Fin.rev a).2)
  · intro j
    simp only [Fin.rev_rev]
    have := hsym j; linarith
  · intro i j hj
    refine hp0 _ _ fun h => hj ?_
    rw [← Fin.rev_rev j, h, Fin.rev_rev]
  · intro i
    have := hp (Fin.rev i)
    simpa using this

/-- **Backward exterior growth at a point with simple spectrum**: `(1/2n) log ‖⋀^l T_x^{-n}‖² →`
the same sum of the `l` largest exponents (by the symmetry of the spectrum). -/
theorem tendsto_log_extNormSq_bwd (D : METData ρ τ T) (hdet : ∀ x, IsUnit (T x).det)
    (J : Matrix (Fin m) (Fin m) ℝ) (hJo : Jᵀ * J = 1) (hJ : ∀ y, (T y)ᵀ * J * T y = J)
    {x : Ω} (hx : x ∈ D.Δ) (hs : D.s x = m) {l : ℕ} (hl : l ≤ m) :
    Tendsto (fun n : ℕ => Real.log (extNormSq l (iterZ τ.toEquiv T (-(n : ℤ)) x)) / (2 * n))
      atTop (𝓝 (∑ i : Fin l, D.lam x (Fin.rev (Fin.castLE hl i)))) := by
  have hJdet : IsUnit J.det := isUnit_det_of_symp' hJo (by rw [hJo, Matrix.one_mul])
  obtain ⟨u, hind, hu, hsym, hp0, hp⟩ := D.simple_basis hdet J hJdet hJ hx hs
  have hu0 : ∀ r, u r ≠ 0 := fun r => hind.ne_zero r
  have h := tendsto_log_extNormSq_of_basis J hJo (fun n => iterZ τ.toEquiv T (-(n : ℤ)) x)
    (fun n => iterZ_symp τ.toEquiv T J hdet hJ _ x) u hind (fun j => -D.lam x j) ?_ ?_
    (fun j => D.rate_neg_nat hx (hu _) (hu0 _)) hp0 hp hl
  · refine h.congr' (Eventually.of_forall fun n => rfl) |>.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hsym]
  · intro a b hab
    have := D.lam_strictMono x hx _ _ hab (by rw [hs]; exact b.2)
    simp only; linarith
  · intro j
    simp only [hsym, neg_neg]

/-- **Volume growth and isotropy of the bottom Oseledets space at a point with simple spectrum**
(the contents of `OseledetsInput.rate` and `OseledetsInput.iso`): if the columns of an injective
`Q` lie in `W_x^{(0)} ⊕ ⋯ ⊕ W_x^{(l-1)}` (the `l` smallest exponents), then
`(1/2n) log vol(T_x^n Q)² → -(λ^{(m-1)} + ⋯ + λ^{(m-l)})`, and `Q` is `J`-isotropic if `2l ≤ m`. -/
theorem bottom_rate_iso (D : METData ρ τ T) (hdet : ∀ x, IsUnit (T x).det)
    (J : Matrix (Fin m) (Fin m) ℝ) (hJo : Jᵀ * J = 1) (hJ : ∀ y, (T y)ᵀ * J * T y = J)
    {x : Ω} (hx : x ∈ D.Δ) (hs : D.s x = m) {l : ℕ} (hl : l ≤ m) (Q : Matrix (Fin m) (Fin l) ℝ)
    (hQinj : Function.Injective Q.mulVec)
    (hQ : ∀ i, (fun k => Q k i) ∈ ⨆ (r : ℕ) (_ : r < l), D.W x r) :
    Tendsto (fun n : ℕ => Real.log (gramDet (iter τ T n x * Q)) / (2 * n)) atTop
      (𝓝 (-∑ i : Fin l, D.lam x (Fin.rev (Fin.castLE hl i)))) ∧
    (2 * l ≤ m → ∀ i j, form J (fun k => Q k i) (fun k => Q k j) = 0) := by
  have hJdet : IsUnit J.det := isUnit_det_of_symp' hJo (by rw [hJo, Matrix.one_mul])
  obtain ⟨u, hind, hu, hsym, hp0, hp⟩ := D.simple_basis hdet J hJdet hJ hx hs
  have hu0 : ∀ r, u r ≠ 0 := fun r => hind.ne_zero r
  have hline : ∀ r : Fin m, D.W x r ≤ Submodule.span ℝ (Set.range fun i : Fin l =>
      u (Fin.castLE hl i)) ∨ l ≤ r := by
    intro r
    by_cases hr : (r : ℕ) < l
    · left
      have hdim : Module.finrank ℝ (D.W x r) ≤ 1 := by
        -- dimension one, as in `simple_basis`
        have hsum := D.sum_finrank_W hx
        rw [hs] at hsum
        have hpos : ∀ r' ∈ Finset.range m, 1 ≤ Module.finrank ℝ (D.W x r') := fun r' hr' =>
          Submodule.one_le_finrank_iff.2
            (D.W_ne_bot hx (by rw [hs]; exact Finset.mem_range.1 hr'))
        by_contra hne
        push Not at hne
        have hlt : ∑ _r ∈ Finset.range m, 1 <
            ∑ r' ∈ Finset.range m, Module.finrank ℝ (D.W x r') :=
          Finset.sum_lt_sum hpos ⟨r, Finset.mem_range.2 r.2, hne⟩
        simp at hlt; omega
      have hrs : (r : ℕ) < D.s x := by rw [hs]; exact r.2
      have h1 : 1 ≤ Module.finrank ℝ (D.W x r) :=
        Submodule.one_le_finrank_iff.2 (D.W_ne_bot hx hrs)
      have hfr : Module.finrank ℝ (Submodule.span ℝ {u r}) = Module.finrank ℝ (D.W x r) := by
        rw [finrank_span_singleton (hu0 r)]; omega
      have heq : D.W x r = Submodule.span ℝ {u r} :=
        (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 (hu r))
          hfr).symm
      rw [heq, Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩
    · right; omega
  -- the columns of `Q` lie in the span of the bottom basis vectors
  set Q₀ : Matrix (Fin m) (Fin l) ℝ := Matrix.of fun k i => u (Fin.castLE hl i) k with hQ₀
  have hspan : ∀ i, (fun k => Q k i) ∈ Submodule.span ℝ (Set.range fun i : Fin l =>
      u (Fin.castLE hl i)) := by
    intro i
    have hle : (⨆ (r : ℕ) (_ : r < l), D.W x r) ≤ Submodule.span ℝ (Set.range fun i : Fin l =>
        u (Fin.castLE hl i)) := by
      refine iSup₂_le fun r hr => ?_
      rcases hline ⟨r, by omega⟩ with h | h
      · exact h
      · exact absurd hr (by simpa using h)
    exact hle (hQ i)
  have hQ₀inj : Function.Injective Q₀.mulVec :=
    injective_of_cols (hind.comp _ (Fin.castLE_injective hl))
  -- `Q = Q₀ G` with `G` invertible
  have hcol : ∀ i, ∃ w : Fin l → ℝ, (fun k => Q k i) = Q₀ *ᵥ w := by
    intro i
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspan i)
    exact ⟨w, by rw [mulVec_of_cols, ← hw]⟩
  choose w hw using hcol
  set G : Matrix (Fin l) (Fin l) ℝ := Matrix.of fun a i => w i a with hG
  have hQG : Q = Q₀ * G := by
    ext k i
    have := congrFun (hw i) k
    rw [this, Matrix.mul_apply, mulVec, dotProduct]
    rfl
  have hGinj : Function.Injective G.mulVec := by
    intro v v' h
    apply hQinj
    rw [hQG, ← mulVec_mulVec, ← mulVec_mulVec, h]
  have hGdet : G.det ≠ 0 := by
    have := (Matrix.mulVec_injective_iff_isUnit).1 hGinj
    exact (isUnit_iff_isUnit_det G |>.1 this).ne_zero
  refine ⟨?_, ?_⟩
  · -- rate of the bottom plane
    set Q' : Matrix (Fin m) (Fin l) ℝ := Matrix.of fun k i => u (Fin.rev (Fin.castLE hl i)) k
    have hMdiag : ∀ i j, i ≠ j → (Q'ᵀ * J * Q₀) i j = 0 := by
      intro i j hij
      rw [transpose_mul_mul_apply]
      refine hp0 _ _ ?_
      rw [Fin.rev_rev]
      exact fun h => hij (Fin.castLE_injective hl h).symm
    have hpairQ : (Q'ᵀ * J * Q₀).det ≠ 0 := by
      have e : Q'ᵀ * J * Q₀ = Matrix.diagonal fun i => (Q'ᵀ * J * Q₀) i i := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · rw [hMdiag i j hij, Matrix.diagonal_apply_ne _ hij]
      rw [e, det_diagonal]
      refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
      rw [transpose_mul_mul_apply]
      have h := hp (Fin.rev (Fin.castLE hl i))
      rwa [Fin.rev_rev] at h
    have hv := tendsto_log_gramDet_of_rates J hJo (fun n => iter τ T n x)
      (fun n => iter_symp τ T J hJ n x) Q₀ Q' (fun i => D.lam x (Fin.castLE hl i))
      (fun i => D.lam x (Fin.rev (Fin.castLE hl i))) (fun i => hu0 _) (fun i => hu0 _)
      (fun i => D.rate_nat hx (hu _) (hu0 _)) (fun i => D.rate_nat hx (hu _) (hu0 _)) hpairQ
      (by simp only [hsym, Finset.sum_neg_distrib])
    have hc : Tendsto (fun n : ℕ => Real.log (G.det ^ 2) / (2 * n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have hsum : ∑ i : Fin l, D.lam x (Fin.castLE hl i) =
        -∑ i : Fin l, D.lam x (Fin.rev (Fin.castLE hl i)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hsym, neg_neg]
    have hAu : ∀ n, IsUnit (iter τ T n x).det := fun n =>
      isUnit_det_of_symp' hJo (iter_symp τ T J hJ n x)
    have hpos : ∀ n, 0 < gramDet (iter τ T n x * Q₀) := fun n =>
      (gramDet_pos_iff _).2 fun v v' h => hQ₀inj (by
        have := congrArg (fun z => (iter τ T n x)⁻¹ *ᵥ z) h
        simp only [mulVec_mulVec] at this
        rwa [← Matrix.mul_assoc, nonsing_inv_mul _ (hAu n), Matrix.one_mul] at this)
    refine ((hc.add hv).congr fun n => ?_).trans (by rw [zero_add, hsum])
    rw [hQG, ← Matrix.mul_assoc, gramDet_mul_right, Real.log_mul (by positivity)
      (hpos n).ne', add_div]
  · -- isotropy
    intro h2l i j
    have hiso0 : ∀ a b : Fin l, form J (u (Fin.castLE hl a)) (u (Fin.castLE hl b)) = 0 := by
      intro a b
      refine hp0 _ _ fun h => ?_
      have := congrArg Fin.val h
      simp only [Fin.val_rev, Fin.val_castLE] at this
      omega
    rw [hw i, hw j, mulVec_of_cols, mulVec_of_cols]
    simp only [form] at hiso0 ⊢
    rw [sum_dotProduct]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [mulVec_sum, dotProduct_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, hiso0 a b]
    simp

end METData

end MET

end Ruelle79

/-! ### The stratum: the cocycle on `B` and the transport `trB` -/

namespace RationalBilliards

open Ruelle79
open scoped MatrixGroups Manifold

/-- `‖⋀^l A‖` depends only on `AᵀA`. -/
lemma extNormSq_congr_gram {d l : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (h : Aᵀ * A = Bᵀ * B) :
    extNormSq l A = extNormSq l B := by
  have e : ∀ P : Matrix (Fin d) (Fin l) ℝ, gramDet (A * P) = gramDet (B * P) := fun P => by
    simp only [gramDet, transpose_mul]
    rw [show Pᵀ * Aᵀ * (A * P) = Pᵀ * (Aᵀ * A) * P by simp only [Matrix.mul_assoc], h]
    simp only [Matrix.mul_assoc]
  simp only [extNormSq, e]

/-- `vol(A P)` depends only on `AᵀA`. -/
lemma gramDet_congr_gram {d l : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (h : Aᵀ * A = Bᵀ * B)
    (P : Matrix (Fin d) (Fin l) ℝ) : gramDet (A * P) = gramDet (B * P) := by
  simp only [gramDet, transpose_mul]
  rw [show Pᵀ * Aᵀ * (A * P) = Pᵀ * (Aᵀ * A) * P by simp only [Matrix.mul_assoc], h]
  simp only [Matrix.mul_assoc]

private lemma mat_ext_mv {n k : ℕ} {M M' : Matrix (Fin n) (Fin k) ℝ}
    (h : ∀ c, M *ᵥ c = M' *ᵥ c) : M = M' := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

private lemma gram_dot' {n k : ℕ} (Y : Matrix (Fin n) (Fin k) ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin k → ℝ) : c ⬝ᵥ ((Yᵀ * H * Y) *ᵥ c) = (Y *ᵥ c) ⬝ᵥ (H *ᵥ (Y *ᵥ c)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

namespace Thm18

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-- The Gram matrix of the cocycle on `B`: `A_B(h, x)ᵀ A_B(h, x) = Ψ_B(s x)ᵀ H(h s(x)) Ψ_B(s x)`
(flat transport, Hodge-orthonormal frames, deck invariance of the Hodge norm). -/
lemma gram_balCocycle (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ G.good) :
    (G.balCocycle h x)ᵀ * G.balCocycle h x =
      (G.bframe (G.sec x))ᵀ * G.hodgeG (h • G.sec x) * G.bframe (G.sec x) := by
  set γ := G.deckElt h x
  have hsp : γ⁻¹ • (h • G.sec x) = G.sec (h • x) :=
    inv_smul_eq_iff.2 (G.deckElt_spec h hx).symm
  have e := G.bframe_mul_balCocycle h hx
  set Bc := G.balCocycle h x
  set q' := G.sec (h • x)
  calc Bcᵀ * Bc = Bcᵀ * ((G.bframe q')ᵀ * G.hodgeG q' * G.bframe q') * Bc := by
        rw [G.bframe_orth, Matrix.mul_one]
    _ = (G.bframe q' * Bc)ᵀ * G.hodgeG q' * (G.bframe q' * Bc) := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (G.ρabs γ⁻¹ * G.bframe (G.sec x))ᵀ * G.hodgeG q' * (G.ρabs γ⁻¹ * G.bframe (G.sec x)) := by
        rw [e]
    _ = (G.bframe (G.sec x))ᵀ * ((G.ρabs γ⁻¹)ᵀ * G.hodgeG (γ⁻¹ • (h • G.sec x)) * G.ρabs γ⁻¹) *
          G.bframe (G.sec x) := by
        rw [transpose_mul, hsp]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← G.hodgeG_deck]

/-- Deck translates of the frames of `B` differ by a Hodge-orthogonal matrix. -/
lemma exists_orth_bframe_deck (γ : G.Γ) (p : G.Mt) :
    ∃ O : Matrix (Fin (G.V.N - 2)) (Fin (G.V.N - 2)) ℝ,
      Oᵀ * O = 1 ∧ G.bframe (γ • p) = G.ρabs γ * G.bframe p * O := by
  have hu := G.isUnit_ρabs γ
  obtain ⟨O, hO⟩ : ∃ O, O = (G.bframe p)ᵀ * G.hodgeG p * ((G.ρabs γ)⁻¹ * G.bframe (γ • p)) :=
    ⟨_, rfl⟩
  have hΨO : G.bframe p * O = (G.ρabs γ)⁻¹ * G.bframe (γ • p) := by
    refine mat_ext_mv fun c => ?_
    have hv : G.inB p ((G.ρabs γ)⁻¹ *ᵥ (G.bframe (γ • p) *ᵥ c)) :=
      G.inB_deck (G.bframe_perp (γ • p) c)
    have := G.bframe_proj hv
    simp only [Matrix.mulVec_mulVec] at this ⊢
    rw [hO]
    simpa only [Matrix.mul_assoc] using this
  refine ⟨O, ?_, ?_⟩
  · have hH := G.hodgeG_deck γ p
    have hρ : ((G.ρabs γ)⁻¹)ᵀ * (G.ρabs γ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, mul_nonsing_inv _ hu, transpose_one]
    have hρ' : G.ρabs γ * (G.ρabs γ)⁻¹ = 1 := mul_nonsing_inv _ hu
    calc Oᵀ * O = Oᵀ * ((G.bframe p)ᵀ * G.hodgeG p * G.bframe p) * O := by
          rw [G.bframe_orth, Matrix.mul_one]
      _ = (G.bframe p * O)ᵀ * G.hodgeG p * (G.bframe p * O) := by
          rw [Matrix.transpose_mul (G.bframe p) O]; simp only [Matrix.mul_assoc]
      _ = (G.bframe (γ • p))ᵀ * (((G.ρabs γ)⁻¹)ᵀ * (G.ρabs γ)ᵀ) * G.hodgeG (γ • p) *
            (G.ρabs γ * (G.ρabs γ)⁻¹) * G.bframe (γ • p) := by
          rw [hΨO, hH, Matrix.transpose_mul ((G.ρabs γ)⁻¹)]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hρ, hρ', Matrix.mul_one, Matrix.mul_one, G.bframe_orth]
  · rw [Matrix.mul_assoc, hΨO, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]

/-- `‖⋀^l T_h(γ p)‖ = ‖⋀^l T_h(p)‖`: the transport on `B` in Hodge frames does not depend on the
marking up to orthogonal changes of frame. -/
lemma extNormSq_trB_deck (l : ℕ) (h : SL(2, ℝ)) (γ : G.Γ) (p : G.Mt) :
    extNormSq l (G.trB h (γ • p)) = extNormSq l (G.trB h p) := by
  obtain ⟨O, hO, he⟩ := G.exists_orth_bframe_deck γ p
  have hgram : (G.trB h (γ • p))ᵀ * G.trB h (γ • p) = (G.trB h p * O)ᵀ * (G.trB h p * O) := by
    have hH := G.hodgeG_deck γ (h • p)
    have hg := G.bframe_gram_trB h p
    rw [← G.bframe_gram_trB h (γ • p), he, ← G.deck_comm γ h p]
    calc (G.ρabs γ * G.bframe p * O)ᵀ * G.hodgeG (γ • h • p) * (G.ρabs γ * G.bframe p * O)
        = Oᵀ * ((G.bframe p)ᵀ * ((G.ρabs γ)ᵀ * G.hodgeG (γ • h • p) * G.ρabs γ) *
          G.bframe p) * O := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Oᵀ * ((G.trB h p)ᵀ * G.trB h p) * O := by rw [← hH, hg]
      _ = (G.trB h p * O)ᵀ * (G.trB h p * O) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [extNormSq_congr_gram hgram, extNormSq_mul_orthogonal hO]

/-- `T_h(s x)` and the cocycle `A_B(h, x)` have the same Gram matrix. -/
lemma gram_trB_sec (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ G.good) :
    (G.trB h (G.sec x))ᵀ * G.trB h (G.sec x) = (G.balCocycle h x)ᵀ * G.balCocycle h x := by
  rw [G.gram_balCocycle h hx, G.bframe_gram_trB]

/-- **Exterior norms of the transport on `B` at any lift are those of the cocycle on `B`.** -/
lemma extNormSq_trB_eq (l : ℕ) (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ G.good)
    {p : G.Mt} (hp : G.pr p = x) : extNormSq l (G.trB h p) = extNormSq l (G.balCocycle h x) := by
  have hps : G.pr (G.sec x) = G.pr p := by rw [G.pr_sec x hx.2, hp]
  obtain ⟨γ, rfl⟩ := G.fiber (G.sec x) p hps (by rw [G.pr_sec x hx.2]; exact hx.1)
  rw [G.extNormSq_trB_deck, extNormSq_congr_gram (G.gram_trB_sec h hx)]

/-- The iterates of the cocycle on `B` over `a_1` are the cocycle along `a_n`. -/
lemma iter_balCocycle (x : unitAreaLocus A) : ∀ n : ℕ,
    iter (fun y : unitAreaLocus A => SL2.aSL 1 • y) (G.balCocycle (SL2.aSL 1)) n x =
      G.balCocycle (SL2.aSL (n : ℝ)) x
  | 0 => by simp [iter, SL2.aSL_zero, G.balCocycle_one]
  | n + 1 => by
    have hit : ∀ k : ℕ, (fun y : unitAreaLocus A => SL2.aSL 1 • y)^[k] x =
        SL2.aSL (k : ℝ) • x := by
      intro k
      induction k with
      | zero => simp [SL2.aSL_zero]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, smul_smul, SL2.aSL_mul]
        push_cast; ring_nf
    rw [iter, iter_balCocycle x n, hit, ← G.balCocycle_mul, SL2.aSL_mul]
    push_cast; ring_nf

lemma balCocycle_aSL_neg_one (y : unitAreaLocus A) :
    G.balCocycle (SL2.aSL (-1)) y = (G.balCocycle (SL2.aSL 1) (SL2.aSL (-1) • y))⁻¹ := by
  have e := G.balCocycle_mul (SL2.aSL 1) (SL2.aSL (-1)) y
  rw [SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, G.balCocycle_one] at e
  exact (inv_eq_right_inv e.symm).symm

/-- The backward iterates of the cocycle on `B` over `a_1` are the cocycle along `a_{-n}`. -/
lemma iterInv_balCocycle (x : unitAreaLocus A) : ∀ n : ℕ,
    iterInv (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus A ≃ᵐ unitAreaLocus A).toEquiv
      (G.balCocycle (SL2.aSL 1)) n x = G.balCocycle (SL2.aSL (-(n : ℝ))) x
  | 0 => by simp [iterInv, SL2.aSL_zero, G.balCocycle_one]
  | n + 1 => by
    have hsymm : ∀ k : ℕ, ((MeasurableEquiv.smul (SL2.aSL 1) :
        unitAreaLocus A ≃ᵐ unitAreaLocus A).toEquiv.symm)^[k] x = SL2.aSL (-(k : ℝ)) • x := by
      intro k
      induction k with
      | zero => simp [SL2.aSL_zero]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        have hinv : (SL2.aSL 1)⁻¹ = SL2.aSL (-1) :=
          inv_eq_of_mul_eq_one_right (by rw [SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero])
        change (SL2.aSL 1)⁻¹ • SL2.aSL (-(k : ℝ)) • x = _
        rw [hinv, smul_smul, SL2.aSL_mul]
        push_cast; ring_nf
    rw [iterInv, iterInv_balCocycle x n, hsymm]
    have e := G.balCocycle_mul (SL2.aSL (-1)) (SL2.aSL (-(n : ℝ))) x
    rw [SL2.aSL_mul, G.balCocycle_aSL_neg_one, smul_smul, SL2.aSL_mul] at e
    have h1 : (-1 + -(n : ℝ)) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h1] at e
    rw [e]

lemma iterZ_neg_balCocycle (x : unitAreaLocus A) (n : ℕ) :
    iterZ (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus A ≃ᵐ unitAreaLocus A).toEquiv
      (G.balCocycle (SL2.aSL 1)) (-(n : ℤ)) x = G.balCocycle (SL2.aSL (-(n : ℝ))) x := by
  cases n with
  | zero => simp [iterZ, iter, SL2.aSL_zero, G.balCocycle_one]
  | succ k => exact G.iterInv_balCocycle x (k + 1)

/-- Hodge bound for the cocycle on `B` ([Fo02], field `forni`). -/
lemma eucl_balCocycle_le (t : ℝ) (x : unitAreaLocus A) (c : Fin (G.V.N - 2) → ℝ) :
    eucl (G.balCocycle (SL2.aSL t) x *ᵥ c) ≤ Real.exp |t| * eucl c := by
  by_cases hx : x ∈ G.good
  · have h1 : (G.balCocycle (SL2.aSL t) x *ᵥ c) ⬝ᵥ (G.balCocycle (SL2.aSL t) x *ᵥ c) =
        (G.bframe (G.sec x) *ᵥ c) ⬝ᵥ
          (G.hodgeG (SL2.aSL t • G.sec x) *ᵥ (G.bframe (G.sec x) *ᵥ c)) := by
      calc _ = c ⬝ᵥ (((G.balCocycle (SL2.aSL t) x)ᵀ * G.balCocycle (SL2.aSL t) x) *ᵥ c) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec c, Matrix.vecMul_transpose]
        _ = _ := by rw [G.gram_balCocycle _ hx, gram_dot']
    have h2 : (G.bframe (G.sec x) *ᵥ c) ⬝ᵥ (G.hodgeG (G.sec x) *ᵥ (G.bframe (G.sec x) *ᵥ c)) =
        c ⬝ᵥ c := by
      rw [← gram_dot', G.bframe_orth, Matrix.one_mulVec]
    have hf := G.forni t (G.sec x) (G.V.incl (G.bframe (G.sec x) *ᵥ c))
    rw [G.quad_incl, G.quad_incl, h2, ← h1] at hf
    unfold eucl
    rw [show Real.exp |t| = Real.sqrt (Real.exp |t| ^ 2) from
      (Real.sqrt_sq (Real.exp_pos _).le).symm, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    calc _ ≤ Real.exp (2 * |t|) * (c ⬝ᵥ c) := hf
      _ = Real.exp |t| ^ 2 * (c ⬝ᵥ c) := by rw [← Real.exp_natCast_mul]; norm_num
  · simp only [balCocycle, hx, ite_false, Matrix.one_mulVec]
    have := Real.one_le_exp (abs_nonneg t)
    nlinarith [eucl_nonneg c]

end Cover

/-! ### Successor input structures -/

open Ruelle79 in
/-- **The Lyapunov spectrum of the cocycle on `B`** (bridge to the paper's notation, tex 787–795:
"the exponents on `B` are `λ_1 > ⋯ > λ_n > 0 > λ_{n+1} > ⋯ > λ_{2n}` … by Theorem 1.11.  We put
`Λ_i = λ_1 + ⋯ + λ_i`").  For every Oseledets data `D` ([Ru79], `METData`) of the cocycle
`A_B(a_1, ·)` on `B` (`balCocycle`, Hodge frames at the base points `s(x)`) over `a_1`:
* `simple` (Theorem 1.11, through "the exponents on `B` are …", tex 787–793): almost every point has
  `dim B = 2n` distinct exponents;
* `topSum` (D: tex 794–795 "`Λ_i = λ_1 + ⋯ + λ_i`"): almost everywhere `Λ_l` is the sum of the `l`
  largest exponents (Ruelle's indices increase, so these are `λ^{(2n-1)}, …, λ^{(2n-l)}`).
The exponents of a cocycle are intrinsic (limits of `(1/n) log ‖A_n u‖`), so quantifying over
all `D` is the paper's definition, not a strengthening. -/
structure BSpectrum [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
    (G : Cover (g := g) (κ := κ) μ) (Λ : ℕ → ℝ) : Prop where
  simple : ∀ D : METData μ (MeasurableEquiv.smul (SL2.aSL 1) :
      unitAreaLocus A ≃ᵐ unitAreaLocus A) (G.balCocycle (SL2.aSL 1)),
    ∀ᵐ x ∂μ, D.s x = G.V.N - 2
  topSum : ∀ D : METData μ (MeasurableEquiv.smul (SL2.aSL 1) :
      unitAreaLocus A ≃ᵐ unitAreaLocus A) (G.balCocycle (SL2.aSL 1)),
    ∀ᵐ x ∂μ, ∀ l (hl : l ≤ G.V.N - 2), ∑ i : Fin l, D.lam x (Fin.rev (Fin.castLE hl i)) = Λ l

/-- **`StratumInputs` without the field `rates`** (successor): the Oseledets growth of the
exterior norms of the transport on `B` is derived from `Ruelle79.METStatement`
(`StratumInputsR.toStratumInputs`), given the bridge `bspec : BSpectrum G Λ` (simple spectrum on
`B` and `Λ_l = λ_1 + ⋯ + λ_l`, tex 787–795).  All other fields are those of `StratumInputs`, with
the same classification and paper references (see there). -/
structure StratumInputsR [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)
    (μ : Measure (unitAreaLocus A)) where
  /-- (A, B-data, D-data) the marked cover and its geometric structure (`Cover`). -/
  G : Cover (g := g) (κ := κ) μ
  /-- (external) the inputs of Theorem 1.11 (`KZ.Inputs`): the multiplicative ergodic theorem,
  [Fo02], [AEM17], [Fi17], [EFW18]. -/
  kzI : KZ.Inputs (g := g) (m := m) (κ := κ) A μ
  /-- (D) `Λ_l = λ_1 + ⋯ + λ_l`, the partial sums of the exponents on `B` (tex 793–794). -/
  Λ : ℕ → ℝ
  /-- (D) the exponents on `B` are those of `𝒱_a` without the top exponent `1` (multiplicity one,
  `kzI.top`), tex 785–793. -/
  Λ_eq : ∀ l, Λ l = topSum kzI.spec.χ kzI.spec.k (l + 1) - 1
  /-- +(D) the Lyapunov spectrum of the cocycle on `B` over `a_1` is simple and `Λ` is its sequence
  of partial sums (`BSpectrum`; tex 787–795). -/
  bspec : BSpectrum G Λ
  /-- (external) [EFW18, Theorem 1.2(1)] in the form `HullSymplectic`: "The `G`-algebraic hull on
  `B`
  is `Sp(B)`" (Section 3, fact (a), tex 1034–1036), for the cocycle on `B` in the frames `bframe`.
  -/
  hull : ∀ m' k : ℕ, HullSymplectic μ G.V.Jb G.balCocycle m' k
  /-- (G) Lemma 5.2, estimate (5.2): "`‖C(g, Z)‖ ≪ ‖g‖ (r_Z^{-1} + r_{gZ}^{-1}) r_{gZ}^{-1}`"
  (tex 1654–1658), with `C(g, p) = hs p - hs (g p)` the shear of the harmonic splitting (in the
  marked
  cover transport is the identity, tex 1647–1649), Hodge norm on the source and Euclidean norm on
  `K`; multiplied out by `r_Z r_{gZ}²` (weaker if a systole vanished).  The exponential tails under
  `ρ_s` ("Consequently, …") are a measure-theoretic consequence (with (2.2)) and are *not* assumed.
  -/
  shear : ∃ Cs : ℝ, ∀ (h : SL(2, ℝ)) (p : G.Mt) (a : Fin G.V.N → ℝ),
    ((G.hs p - G.hs (h • p)) *ᵥ a) ⬝ᵥ ((G.hs p - G.hs (h • p)) *ᵥ a) *
        (rsys 𝔐 (G.pr p) * rsys 𝔐 (G.pr (h • p)) ^ 2) ^ 2 ≤
      (Cs * entrySum h.val * (rsys 𝔐 (G.pr p) + rsys 𝔐 (G.pr (h • p)))) ^ 2 *
        (a ⬝ᵥ (G.hodgeG p *ᵥ a))
  /-- (G) The geometric half of Lemma 7.2 (design item 6): "Fix a center `p = (x, y)` satisfying
  (5.4) eventually and having arbitrarily late compact returns downstairs" (tex 2221–2222); the rest
  of the proof (tex 2224–2272) shows that its component is complete.  That almost every point has
  these two properties ("These conditions hold almost surely", tex 2222–2223) is dynamics and is
  not assumed. -/
  complete_of : ∀ p : G.Mt, G.YperpEventually p → G.LateCompactReturns p →
    G.comp p ∈ G.completeC
  /-- (G) "The action is continuous in the parameter, and locally continuous in the surface for each
  finite path on its domain, by finite chart continuation" (tex 2266–2268). -/
  R_cont : ContinuousOn (fun q : (Fin G.V.dV → ℝ) × G.Mt => G.Rw q.1 q.2)
    ((G.V.K : Set (Fin G.V.dV → ℝ)) ×ˢ (G.comp ⁻¹' G.completeC))
  /-- (G) on the complete locus `R_w` "preserves affine volume in marked charts, with inverse
  `R_{-w}`" (tex 2269–2271).  (The other half, "this partial flow has full domain almost surely",
  is Lemma 7.2 plus dynamics and is not assumed.) -/
  lift_R : ∀ w ∈ G.V.K, ((G.lift μ).restrict (G.comp ⁻¹' G.completeC)).map (G.Rw w) =
    (G.lift μ).restrict (G.comp ⁻¹' G.completeC)

end Thm18

/-! ### Consequences of `METStatement` (its base spaces live in `Type`) -/

namespace Thm18

open Dynamics Moduli FlatGr

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

open Ruelle79 in
/-- **Oseledets data of the cocycle on `B` from `METStatement`**: `a_1` preserves `μ`
(`hinvR_of_affine`), the cocycle is measurable, symplectic (so invertible) and `log⁺‖A^{±1}‖` is
bounded by the Hodge bound [Fo02] (`eucl_balCocycle_le`), hence integrable. -/
theorem nonempty_metData (hMET : METStatement)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) :
    Nonempty (METData μ (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus A ≃ᵐ unitAreaLocus A)
      (G.balCocycle (SL2.aSL 1))) := by
  have hprob : IsProbabilityMeasure μ := hμ.2.1
  have hτ : MeasurePreserving (MeasurableEquiv.smul (SL2.aSL 1) :
      unitAreaLocus A ≃ᵐ unitAreaLocus A) μ μ :=
    ⟨(MeasurableEquiv.smul (SL2.aSL 1)).measurable,
      Thm18.hinvR_of_affine (g := g) (κ := κ) μ hμ _⟩
  have hdet : ∀ x, IsUnit (G.balCocycle (SL2.aSL 1) x).det := fun x =>
    isUnit_det_of_symp' G.V.Jb_orth (G.balCocycle_symp _ x)
  have hinv : ∀ x, (G.balCocycle (SL2.aSL 1) x)⁻¹ =
      G.balCocycle (SL2.aSL (-1)) (SL2.aSL 1 • x) := fun x => by
    rw [G.balCocycle_aSL_neg_one, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
  have hm := G.measurable_balCocycle (SL2.aSL 1)
  exact hMET (unitAreaLocus A) μ _ hτ _ _ hm hdet
    (integrable_logPlusNorm hm fun x c => G.eucl_balCocycle_le 1 x c)
    (integrable_logPlusNorm (measurable_inv_comp hm) fun x c => by
      rw [hinv]; exact G.eucl_balCocycle_le (-1) _ c)

end Cover

open Ruelle79 in
/-- **`StratumInputs.rates` from the multiplicative ergodic theorem.**  At almost every `x` and
every lift `p`, `(1/2n) log ‖⋀^l T_{a_{±n}}(p)‖² → Λ_l`: the exterior norms of the transport at
`p` are those of the cocycle `A_B(a_{±n}, x)` (`extNormSq_trB_eq`, deck invariance of Hodge
norms), which are the iterates of `A_B(a_1, ·)` (`iter_balCocycle`, `iterZ_neg_balCocycle`), and
at a point of simple spectrum the exterior growth is the sum of the top exponents
(`METData.tendsto_log_extNormSq_fwd/bwd`), i.e. `Λ_l` (`BSpectrum.topSum`). -/
theorem rates_of_met (hMET : METStatement) [hS : IsAbelianStratum g κ A]
    {μ : Measure (unitAreaLocus A)} (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (G : Cover (g := g) (κ := κ) μ) (Λ : ℕ → ℝ) (hB : BSpectrum G Λ) :
    ∀ᵐ x ∂μ, ∀ p : G.Mt, G.pr p = x → ∀ l ≤ G.V.N - 2,
      Tendsto (fun n : ℕ => Real.log (extNormSq l ((G.bframe (SL2.aSL n • p)).transpose *
        G.hodgeG (SL2.aSL n • p) * G.bframe p)) / (2 * n)) atTop (𝓝 (Λ l)) ∧
      Tendsto (fun n : ℕ => Real.log (extNormSq l ((G.bframe (SL2.aSL (-(n : ℝ)) • p)).transpose *
        G.hodgeG (SL2.aSL (-(n : ℝ)) • p) * G.bframe p)) / (2 * n)) atTop (𝓝 (Λ l)) := by
  obtain ⟨D⟩ := G.nonempty_metData hMET hμ
  have hdet : ∀ x, IsUnit (G.balCocycle (SL2.aSL 1) x).det := fun x =>
    isUnit_det_of_symp' G.V.Jb_orth (G.balCocycle_symp _ x)
  have hJ : ∀ y, (G.balCocycle (SL2.aSL 1) y)ᵀ * G.V.Jb * G.balCocycle (SL2.aSL 1) y = G.V.Jb :=
    fun y => G.balCocycle_symp _ y
  have hΔ : ∀ᵐ x ∂μ, x ∈ D.Δ := by rw [ae_iff]; exact D.null_compl
  filter_upwards [hΔ, hB.simple D, hB.topSum D, G.ae_Ωs, Measure.support_mem_ae (μ := μ)] with
    x hx hs htop hΩ hsupp
  intro p hp l hl
  have hgood : x ∈ G.good := ⟨hΩ, hsupp⟩
  constructor
  · have h := D.tendsto_log_extNormSq_fwd hdet G.V.Jb G.V.Jb_orth hJ hx hs hl
    rw [htop l hl] at h
    refine h.congr fun n => ?_
    have e : iter (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus A ≃ᵐ unitAreaLocus A)
        (G.balCocycle (SL2.aSL 1)) n x = G.balCocycle (SL2.aSL (n : ℝ)) x :=
      G.iter_balCocycle x n
    rw [e, ← G.extNormSq_trB_eq l _ hgood hp]
    rfl
  · have h := D.tendsto_log_extNormSq_bwd hdet G.V.Jb G.V.Jb_orth hJ hx hs hl
    rw [htop l hl] at h
    refine h.congr fun n => ?_
    rw [G.iterZ_neg_balCocycle x n, ← G.extNormSq_trB_eq l _ hgood hp]
    rfl

open Ruelle79 in
/-- **Conversion**: `StratumInputsR` + `METStatement` (+ the affine invariance of `μ`, used for
`a_1`-invariance) gives `StratumInputs`. -/
def StratumInputsR.toStratumInputs (hMET : METStatement) [hS : IsAbelianStratum g κ A]
    {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (SI : StratumInputsR 𝔐 μ) :
    StratumInputs 𝔐 μ where
  G := SI.G
  kzI := SI.kzI
  Λ := SI.Λ
  Λ_eq := SI.Λ_eq
  rates := rates_of_met hMET hμ SI.G SI.Λ SI.bspec
  hull := SI.hull
  shear := SI.shear
  complete_of := SI.complete_of
  R_cont := SI.R_cont
  lift_R := SI.lift_R

end Thm18

end RationalBilliards
