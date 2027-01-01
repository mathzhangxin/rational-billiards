/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.Forecast

/-!
# Lemma 5.7 (comparison in the second row): the singular value step

Lemma 5.7 compares the planes `P_i^a = ℝπy + F_i` and `P_i^r = ℝy + Ê_i` at two centers `Z`,
`Z'` on a common component of the fiber of the second row.  Its proof has a geometric part
(the path from `Z` to `Z'` is carried into one return chart, so that the same flat matrix
`T = A(a_{-l}, Z)` acts on both planes at arbitrarily late returns `l`; this is flat geometry
and an *input* here) and a linear-algebra part, which this file proves:

* `frames_eq_of_least_volumes` (**the singular value step**): if the least `(k∓1)`-volumes of
  `T` are at least `e^{-Γ_{k∓1} l + o(l)}`, both planes have `Jac (T | P) ≤ e^{-Γ_k l + o(l)}`
  and `2Γ_k - Γ_{k-1} - Γ_{k+1} > 0`, then the two planes coincide.  "Since the second smallest
  singular value of `∧^k T` is `m_{k-1}m_{k+1}/m_k`, the two unit wedges approach the same least
  singular line. Their starting planes therefore coincide."  The quantitative core is
  `one_sub_minor_sq_le_of_least`: `1 - q² ≤ vol(TP)⁴ / (m_{k-1}² m_{k+1}²)` for a unit frame
  `P`, `q` its Plücker coordinate along the least singular `k`-plane (from the gap inequality
  `gramDet_mul_ge_of_gap` of `Basic/SingularGap.lean`).
* `least_volume_of_extNormSq` (first bound of the proof, "by taking the inverse exterior
  norm"): `m_h ≥ |det T| / ‖∧^{d-h} T‖`.
* `vol_adjoin` (second bound, "by adjoining the contracting row to the flag"): Hadamard's
  inequality `vol [M | u] ≤ vol(M) |u|`.

Volumes are Gram determinants (`gramDet`, squared volumes) of frames, as in
`Basic/SingularPlanes.lean`.  Several private lemmas of `Basic/SingularPlanes.lean` are repeated
here.
-/

open Finset Function Matrix Filter

namespace RationalBilliards

namespace SecondRow

private lemma transpose_submatrix_mul_self {d l : ℕ} {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O.transpose * O = 1) {f : Fin l → Fin d} (hf : Injective f) :
    (O.submatrix id f).transpose * O.submatrix id f = 1 := by
  ext i j
  have h := congrFun (congrFun hO (f i)) (f j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    Matrix.submatrix_apply, id, hf.eq_iff] at h ⊢
  exact h

private lemma gram_mul_submatrix_of_diag {d l : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {O : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ} (hO : O.transpose * O = 1)
    (hT : M.transpose * M = O * Matrix.diagonal σ * O.transpose)
    {f : Fin l → Fin d} (hf : Injective f) :
    (M * O.submatrix id f).transpose * (M * O.submatrix id f) = Matrix.diagonal (σ ∘ f) := by
  have h1 : O.transpose * (M.transpose * M) * O = Matrix.diagonal σ := by
    rw [hT]
    calc O.transpose * (O * Matrix.diagonal σ * O.transpose) * O
        = (O.transpose * O) * Matrix.diagonal σ * (O.transpose * O) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal σ := by rw [hO, Matrix.one_mul, Matrix.mul_one]
  have h2 : (M * O.submatrix id f).transpose * (M * O.submatrix id f) =
      (O.transpose * (M.transpose * M) * O).submatrix f f := by
    have e : M * O.submatrix id f = (M * O).submatrix id f := by
      ext i j
      simp [Matrix.mul_apply]
    rw [e]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id]
    have e2 : (M * O).transpose * (M * O) = O.transpose * (M.transpose * M) * O := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    have h := congrFun (congrFun e2 (f i)) (f j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    exact h
  rw [h2, h1, Matrix.submatrix_diagonal _ _ hf]

/-- the squared volume of the image of a frame of singular directions -/
private lemma gramDet_mul_sing {d l : ℕ} {T O : Matrix (Fin d) (Fin d) ℝ}
    {σ : Fin d → ℝ} (hO : O.transpose * O = 1)
    (hT : T.transpose * T = O * Matrix.diagonal σ * O.transpose)
    {f : Fin l → Fin d} (hf : Injective f) :
    gramDet (T * O.submatrix id f) = ∏ j, σ (f j) := by
  rw [gramDet, gram_mul_submatrix_of_diag hO hT hf, Matrix.det_diagonal]
  rfl

private lemma gramDet_sing {d l : ℕ} {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O.transpose * O = 1) {f : Fin l → Fin d} (hf : Injective f) :
    gramDet (O.submatrix id f) = 1 := by
  rw [gramDet, transpose_submatrix_mul_self hO hf, Matrix.det_one]

/-- the set of the `l` smallest indices -/
private def botSet {d l : ℕ} (h : l ≤ d) : {S : Finset (Fin d) // S.card = l} :=
  ⟨univ.image (Fin.castLE h), by
    rw [card_image_of_injective _ (Fin.castLE_injective h), card_univ, Fintype.card_fin]⟩

private lemma prod_botSet {d l : ℕ} (σ : Fin d → ℝ) (h : l ≤ d) :
    ∏ i ∈ (botSet h).1, σ i = ∏ j, σ (Fin.castLE h j) :=
  prod_image fun _ _ _ _ hab => Fin.castLE_injective h hab

/-- an increasing map `Fin l → Fin d` lies above the identity -/
private lemma val_le_of_strictMono {d l : ℕ} {f : Fin l → Fin d} (hf : StrictMono f) :
    ∀ (n : ℕ) (hn : n < l), n ≤ (f ⟨n, hn⟩).val := by
  intro n
  induction n with
  | zero => exact fun _ => Nat.zero_le _
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 : (f ⟨n, by omega⟩).val < (f ⟨n + 1, hn⟩).val :=
      hf (show (⟨n, by omega⟩ : Fin l) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
    omega

private lemma prod_subsetEmb {d l : ℕ} (σ : Fin d → ℝ) (S : {S : Finset (Fin d) // S.card = l}) :
    ∏ j, σ (subsetEmb S j) = ∏ i ∈ S.1, σ i := by
  rw [← image_subsetEmb S, prod_image fun a _ b _ h => subsetEmb_injective S h]

/-- for increasing `σ ≥ 0`, a `(k'+1)`-subset other than the smallest indices has product at
least that of the indices `0, …, k' - 1, k' + 1` -/
private lemma prod_ge_of_ne_botSet {d k' : ℕ} {σ : Fin d → ℝ} (hmono : Monotone σ)
    (hσ : ∀ i, 0 ≤ σ i) (h : k' + 1 < d) (S : {S : Finset (Fin d) // S.card = k' + 1})
    (hS : S ≠ botSet h.le) :
    (∏ j : Fin k', σ (Fin.castLE (by omega) j)) * σ ⟨k' + 1, h⟩ ≤ ∏ i ∈ S.1, σ i := by
  rw [← prod_subsetEmb, Fin.prod_univ_castSucc]
  have hlast : k' + 1 ≤ (subsetEmb S (Fin.last k')).val := by
    by_contra hlt
    refine hS (Subtype.ext ?_)
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by rw [S.2, (botSet h.le).2])
    rw [← image_subsetEmb S] at hi
    obtain ⟨j, -, rfl⟩ := mem_image.1 hi
    have h1 : (subsetEmb S j).val ≤ (subsetEmb S (Fin.last k')).val :=
      (subsetEmb_strictMono S).monotone (Fin.le_last j)
    show subsetEmb S j ∈ univ.image (Fin.castLE h.le)
    exact mem_image.2 ⟨⟨(subsetEmb S j).val, by omega⟩, mem_univ _, Fin.ext rfl⟩
  refine mul_le_mul ?_ ?_ (hσ _) (prod_nonneg fun j _ => hσ _)
  · refine Finset.prod_le_prod₀ (fun j _ => hσ _) fun j _ => hmono (Fin.le_def.2 ?_)
    have := val_le_of_strictMono (subsetEmb_strictMono S) j.val (by omega)
    have e : (⟨j.val, by omega⟩ : Fin (k' + 1)) = j.castSucc := Fin.ext rfl
    rw [e] at this
    simpa using this
  · exact hmono (Fin.le_def.2 hlast)

private lemma prod_castLE_succ {d k' : ℕ} (σ : Fin d → ℝ) (h : k' < d) :
    ∏ j : Fin (k' + 1), σ (Fin.castLE (by omega) j) =
      (∏ j : Fin k', σ (Fin.castLE (by omega) j)) * σ ⟨k', h⟩ := by
  rw [Fin.prod_univ_castSucc]
  rfl

/-- **one step of the singular value argument**: a unit `(k'+1)`-frame `P` is nearly aligned
with the least singular `(k'+1)`-plane of `T`, with
`1 - q² ≤ vol(TP)⁴ / (m_{k'}² m_{k'+2}²)`, where `m_h` is the least `h`-volume of `T` (the
product of the `h` smallest singular values) and `q` the Plücker coordinate of `P` along the
least singular plane.  This is "the second smallest singular value of `∧^k T` is
`m_{k-1} m_{k+1} / m_k`" in squared form. -/
theorem one_sub_minor_sq_le_of_least {d k' : ℕ} (h : k' + 1 < d)
    {T O : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ} (hO : O.transpose * O = 1)
    (hσ : ∀ i, 0 ≤ σ i) (hmono : Monotone σ)
    (hT : T.transpose * T = O * Matrix.diagonal σ * O.transpose)
    (hpos : 0 < (∏ j : Fin k', σ (Fin.castLE (by omega) j)) *
      ∏ j : Fin (k' + 2), σ (Fin.castLE (by omega) j))
    {P : Matrix (Fin d) (Fin (k' + 1)) ℝ} (hP : gramDet P = 1) :
    1 - minor (O.transpose * P) (botSet h.le) ^ 2 ≤
      gramDet (T * P) ^ 2 / ((∏ j : Fin k', σ (Fin.castLE (by omega) j)) *
        ∏ j : Fin (k' + 2), σ (Fin.castLE (by omega) j)) := by
  set m0 := ∏ j : Fin k', σ (Fin.castLE (by omega) j) with hm0
  set m1 := ∏ j : Fin (k' + 1), σ (Fin.castLE (by omega) j) with hm1
  set m2 := ∏ j : Fin (k' + 2), σ (Fin.castLE (by omega) j) with hm2
  set q := minor (O.transpose * P) (botSet h.le) with hq
  set V := gramDet (T * P) with hV
  have e1 : m1 = m0 * σ ⟨k', by omega⟩ := prod_castLE_succ σ (by omega)
  have e2 : m2 = m1 * σ ⟨k' + 1, h⟩ := prod_castLE_succ σ h
  have hm0n : 0 ≤ m0 := prod_nonneg fun j _ => hσ _
  have hσk : σ ⟨k', by omega⟩ ≤ σ ⟨k' + 1, h⟩ := hmono (Fin.le_def.2 (by simp))
  set M2 := m0 * σ ⟨k' + 1, h⟩ with hM2
  have hMm : m1 ≤ M2 := by
    rw [e1, hM2]
    exact mul_le_mul_of_nonneg_left hσk hm0n
  have hm1n : 0 ≤ m1 := by
    rw [e1]
    exact mul_nonneg hm0n (hσ _)
  have hkey : M2 * m1 = m0 * m2 := by
    rw [e2, e1, hM2]
    ring
  have hS₀ : ∏ i ∈ (botSet h.le).1, σ i = m1 := by
    rw [prod_botSet]
  have hgap : ∀ S : {S : Finset (Fin d) // S.card = k' + 1}, S ≠ botSet h.le →
      M2 ≤ ∏ i ∈ S.1, σ i := fun S hS => prod_ge_of_ne_botSet hmono hσ h S hS
  have hG := gramDet_mul_ge_of_gap hO hT (botSet h.le) hS₀ hgap hP
  rw [← hq, ← hV] at hG
  rw [le_div_iff₀ hpos]
  rcases le_or_gt (1 - q ^ 2) 0 with hneg | hq1
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg hpos.le).trans (sq_nonneg _)
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
  have hVm : m1 ≤ V := by nlinarith
  have hVM : M2 * (1 - q ^ 2) ≤ V := by nlinarith
  calc (1 - q ^ 2) * (m0 * m2) = (M2 * (1 - q ^ 2)) * m1 := by rw [← hkey]; ring
    _ ≤ V * m1 := mul_le_mul_of_nonneg_right hVM hm1n
    _ ≤ V * V := mul_le_mul_of_nonneg_left hVm (hm1n.trans hVm)
    _ = V ^ 2 := by ring

/-- a nondegenerate frame can be rescaled to have volume `1` -/
private lemma exists_isUnit_gramDet_mul_eq_one {d l : ℕ} {P : Matrix (Fin d) (Fin l) ℝ}
    (h : 0 < gramDet P) :
    ∃ c : Matrix (Fin l) (Fin l) ℝ, IsUnit c.det ∧ gramDet (P * c) = 1 := by
  cases l with
  | zero => exact ⟨1, by simp, by simp [gramDet]⟩
  | succ n =>
    obtain ⟨c, hc⟩ : ∃ c : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, c = Matrix.diagonal
      (Function.update (fun _ => (1 : ℝ)) (0 : Fin (n + 1)) (√(gramDet P))⁻¹) := ⟨_, rfl⟩
    have hdet : c.det = (√(gramDet P))⁻¹ := by
      rw [hc, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
      simp
    refine ⟨c, ?_, ?_⟩
    · rw [hdet]
      exact isUnit_iff_ne_zero.2 (inv_ne_zero (Real.sqrt_ne_zero'.2 h))
    · rw [gramDet_mul_right, hdet, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- the volume hypothesis is invariant under a change of frame -/
private lemma vol_normalize {d k : ℕ} {T : ℕ → Matrix (Fin d) (Fin d) ℝ} {l : ℕ → ℝ} {Γ : ℝ}
    {P : Matrix (Fin d) (Fin k) ℝ} {c : Matrix (Fin k) (Fin k) ℝ} (hc : gramDet (P * c) = 1)
    (hvol : ∀ ε > 0, ∀ᶠ j in atTop,
      gramDet (T j * P) ≤ Real.exp (2 * (-Γ + ε) * l j) * gramDet P) :
    ∀ ε > 0, ∀ᶠ j in atTop, gramDet (T j * (P * c)) ≤ Real.exp (2 * (-Γ + ε) * l j) := by
  intro ε hε
  filter_upwards [hvol ε hε] with j hj
  rw [← Matrix.mul_assoc, gramDet_mul_right]
  rw [gramDet_mul_right] at hc
  calc c.det ^ 2 * gramDet (T j * P) ≤ c.det ^ 2 * (Real.exp (2 * (-Γ + ε) * l j) * gramDet P) :=
        mul_le_mul_of_nonneg_left hj (sq_nonneg _)
    _ = Real.exp (2 * (-Γ + ε) * l j) := by rw [mul_left_comm, hc, mul_one]

/-- **Lemma 5.7, the singular value step, abstract form.**  `T j` is the flat matrix
`T = A(a_{-l}, Z)` at the `j`-th late backward return, at time `l j → ∞`, read in fixed starting
and compact return norms; `P`, `P'` are frames of the two planes `P_i^{a,r}` at the start, in
the common marking; `k = i + 1`.  Hypotheses:
* `hl` (G): "at arbitrarily late backward integer returns `l` of `Z` to one compact set".
* `hm`, `hp` (Lemma 5.5, Proposition 5.3 (ii), via `least_volume_of_extNormSq`):
  "`m_h ≥ e^{-Γ_h l - o(l)}` (`h = k-1, k, k+1`)", for `h = k ∓ 1`, `m_h` the least `h`-volume.
* `hvol`, `hvol'` (Proposition 5.3 (ii), via `vol_adjoin`; G: "the estimates at the second original
  center apply with the same matrix"): "`Jac(T|_{P_i^{a,r}}) ≤ e^{-Γ_k l + o(l)}` on both planes".
* `hgap` (Theorem 3.1, simplicity, and `λ_1 < 1`): "`2Γ_k - Γ_{k-1} - Γ_{k+1} > 0`". Conclusion:
  "Their starting planes therefore coincide." -/
theorem frames_eq_of_least_volumes {d k : ℕ} (hk : 0 < k) (hkd : k < d)
    {T : ℕ → Matrix (Fin d) (Fin d) ℝ} {l : ℕ → ℝ} (hl : Tendsto l atTop atTop)
    {Γm Γ Γp : ℝ} (hgap : Γm + Γp < 2 * Γ)
    (hm : ∀ ε > 0, ∀ᶠ j in atTop, ∀ Q : Matrix (Fin d) (Fin (k - 1)) ℝ, gramDet Q = 1 →
      Real.exp (-2 * (Γm + ε) * l j) ≤ gramDet (T j * Q))
    (hp : ∀ ε > 0, ∀ᶠ j in atTop, ∀ Q : Matrix (Fin d) (Fin (k + 1)) ℝ, gramDet Q = 1 →
      Real.exp (-2 * (Γp + ε) * l j) ≤ gramDet (T j * Q))
    {P P' : Matrix (Fin d) (Fin k) ℝ} (hP : 0 < gramDet P) (hP' : 0 < gramDet P')
    (hvol : ∀ ε > 0, ∀ᶠ j in atTop,
      gramDet (T j * P) ≤ Real.exp (2 * (-Γ + ε) * l j) * gramDet P)
    (hvol' : ∀ ε > 0, ∀ᶠ j in atTop,
      gramDet (T j * P') ≤ Real.exp (2 * (-Γ + ε) * l j) * gramDet P') :
    ∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧ P' = P * c := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hm' : ∀ ε > 0, ∀ᶠ j in atTop, ∀ Q : Matrix (Fin d) (Fin k') ℝ, gramDet Q = 1 →
      Real.exp (-2 * (Γm + ε) * l j) ≤ gramDet (T j * Q) := hm
  -- normalise the frames
  obtain ⟨c₁, hc₁, hP₁⟩ := exists_isUnit_gramDet_mul_eq_one hP
  obtain ⟨c₁', hc₁', hP₁'⟩ := exists_isUnit_gramDet_mul_eq_one hP'
  have hv₁ := vol_normalize hP₁ hvol
  have hv₁' := vol_normalize hP₁' hvol'
  -- the slack
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = (2 * Γ - Γm - Γp) / 16 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; linarith
  -- the eventual estimate
  have hmain : ∀ᶠ j in atTop, 1 - ((P * c₁).transpose * (P' * c₁')).det ^ 2 ≤
      4 * Real.exp (-(24 * ε) * l j) := by
    filter_upwards [hm' ε hε, hp ε hε, hv₁ ε hε, hv₁' ε hε] with j h0 h2 hv hv'
    obtain ⟨O, σ, hO, hσ, hmono, hT⟩ := exists_orthogonal_diag_sorted (T j)
    have hd0 := h0 (O.submatrix id (Fin.castLE (by omega)))
      (gramDet_sing hO (Fin.castLE_injective _))
    have hd2 := h2 (O.submatrix id (Fin.castLE (by omega)))
      (gramDet_sing hO (Fin.castLE_injective _))
    rw [gramDet_mul_sing hO hT (Fin.castLE_injective _)] at hd0 hd2
    set m0 := ∏ j : Fin k', σ (Fin.castLE (by omega) j) with hm0
    set m2 := ∏ j : Fin (k' + 2), σ (Fin.castLE (by omega) j) with hm2
    have hE : Real.exp (-2 * (Γm + ε) * l j) * Real.exp (-2 * (Γp + ε) * l j) ≤ m0 * m2 :=
      mul_le_mul hd0 hd2 (Real.exp_pos _).le ((Real.exp_pos _).le.trans hd0)
    have hpos : 0 < m0 * m2 := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hE
    have hbound : ∀ Q : Matrix (Fin d) (Fin (k' + 1)) ℝ, gramDet Q = 1 →
        gramDet (T j * Q) ≤ Real.exp (2 * (-Γ + ε) * l j) →
        1 - minor (O.transpose * Q) (botSet (by omega : k' + 1 ≤ d)) ^ 2 ≤
          Real.exp (-(24 * ε) * l j) := by
      intro Q hQ hvQ
      refine (one_sub_minor_sq_le_of_least (by omega) hO hσ hmono hT hpos hQ).trans ?_
      rw [div_le_iff₀ hpos]
      have hV2 : gramDet (T j * Q) ^ 2 ≤ Real.exp (2 * (-Γ + ε) * l j) ^ 2 :=
        pow_le_pow_left₀ (gramDet_nonneg _) hvQ 2
      refine hV2.trans ?_
      calc Real.exp (2 * (-Γ + ε) * l j) ^ 2 =
            Real.exp (-(24 * ε) * l j) *
              (Real.exp (-2 * (Γm + ε) * l j) * Real.exp (-2 * (Γp + ε) * l j)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul]
            congr 1
            rw [hεdef]
            push_cast
            ring
        _ ≤ Real.exp (-(24 * ε) * l j) * (m0 * m2) :=
            mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le
    have h := one_sub_det_sq_le hO (botSet (by omega : k' + 1 ≤ d)) hP₁ hP₁'
      (hbound _ hP₁ hv) (hbound _ hP₁' hv')
    linarith
  -- the limit
  have hlim : Tendsto (fun j => 4 * Real.exp (-(24 * ε) * l j)) atTop (nhds 0) := by
    have h1 : Tendsto (fun j => -(24 * ε) * l j) atTop atBot :=
      hl.const_mul_atTop_of_neg (by linarith)
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul 4
    simpa only [Function.comp_def, mul_zero] using h2
  have hD : 1 - ((P * c₁).transpose * (P' * c₁')).det ^ 2 ≤ 0 :=
    ge_of_tendsto hlim hmain
  have hCS := det_transpose_mul_sq_le (P' * c₁') (P * c₁)
  rw [hP₁, hP₁', mul_one] at hCS
  obtain ⟨c, hc, hcP⟩ := exists_mul_eq_of_det_sq_eq_one hP₁ hP₁' (le_antisymm hCS (by linarith))
  refine ⟨c₁ * c * c₁'⁻¹, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul]
    exact (hc₁.mul hc).mul (Matrix.isUnit_nonsing_inv_det_iff.2 hc₁')
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hcP, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hc₁', Matrix.mul_one]

/-- **Lemma 5.7, the first volume bound** ("by taking the inverse exterior norm"): the least
`h`-volume of `T` is `|det T| / ‖∧^{d-h} T‖`.  If `‖∧^{d-h} T j‖ ≤ e^{Θ l + o(l)}` (Lemma 5.5 and
the balanced estimates of Lemma 4.2, after "splitting off the actual row pair with factors
`e^{±l}`", which is (G)) and `|det T j| ≥ e^{-o(l)}` (G: the compact return norms are uniformly
comparable to the starting ones, in which `T` is symplectic), then every unit `h`-frame has
`vol (T j Q) ≥ e^{-Θ l - o(l)}`. -/
theorem least_volume_of_extNormSq {d h : ℕ} (hh : h ≤ d) {T : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {l : ℕ → ℝ} {Θ : ℝ}
    (hext : ∀ ε > 0, ∀ᶠ j in atTop, extNormSq (d - h) (T j) ≤ Real.exp (2 * (Θ + ε) * l j))
    (hdet : ∀ ε > 0, ∀ᶠ j in atTop, Real.exp (-2 * ε * l j) ≤ (T j).det ^ 2) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ Q : Matrix (Fin d) (Fin h) ℝ, gramDet Q = 1 →
      Real.exp (-2 * (Θ + ε) * l j) ≤ gramDet (T j * Q) := by
  intro ε hε
  filter_upwards [hext (ε / 2) (by linarith), hdet (ε / 2) (by linarith)] with j he hd Q hQ
  have h1 := det_sq_mul_gramDet_le hh (T j) Q
  rw [hQ, mul_one] at h1
  have hdpos : 0 < (T j).det ^ 2 := lt_of_lt_of_le (Real.exp_pos _) hd
  have hepos : 0 < extNormSq (d - h) (T j) := by
    by_contra hcon
    have h0 : extNormSq (d - h) (T j) = 0 := le_antisymm (not_lt.1 hcon) (extNormSq_nonneg _)
    rw [h0, mul_zero] at h1
    linarith
  have h2 : Real.exp (-2 * (Θ + ε) * l j) * extNormSq (d - h) (T j) ≤ (T j).det ^ 2 := by
    calc Real.exp (-2 * (Θ + ε) * l j) * extNormSq (d - h) (T j)
        ≤ Real.exp (-2 * (Θ + ε) * l j) * Real.exp (2 * (Θ + ε / 2) * l j) :=
          mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
      _ = Real.exp (-2 * (ε / 2) * l j) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ (T j).det ^ 2 := hd
  have h3 : Real.exp (-2 * (Θ + ε) * l j) * extNormSq (d - h) (T j) ≤
      gramDet (T j * Q) * extNormSq (d - h) (T j) := h2.trans h1
  exact le_of_mul_le_mul_right h3 hepos

/-! ### Adjoining the contracting row -/

/-- **Lemma 5.7, the second volume bound** ("by adjoining the contracting row to the flag"): if
`Jac (T j | P) ≤ e^{-Λ l + o(l)}` (Proposition 5.3 (ii), backward volume on `F_i`) and the row `y`
contracts, `|T j y| ≤ e^{-l + o(l)} |y|` (G: "the actual row `y` … transports backwards to `e^{-l}`
times the new second row", bounded at compact returns), and `y ∉ P` (D), then
`Jac (T j | P + ℝ y) ≤ e^{-(Λ + 1) l + o(l)}`.  (In the relative case the paper adds that "the lift
contributes at most `e^{o(l)}` by the slope estimate"; that comparison is not covered.) -/
theorem vol_adjoin {d i : ℕ} {T : ℕ → Matrix (Fin d) (Fin d) ℝ} {l : ℕ → ℝ}
    (hl : Tendsto l atTop atTop) {Λ : ℝ} {P : Matrix (Fin d) (Fin i) ℝ} {y : Fin d → ℝ}
    (hPy : 0 < gramDet (MixedCase.snocCol P y))
    (hP : ∀ ε > 0, ∀ᶠ j in atTop,
      gramDet (T j * P) ≤ Real.exp (2 * (-Λ + ε) * l j) * gramDet P)
    (hy : ∀ ε > 0, ∀ᶠ j in atTop,
      (T j *ᵥ y) ⬝ᵥ (T j *ᵥ y) ≤ Real.exp (2 * (-1 + ε) * l j) * (y ⬝ᵥ y)) :
    ∀ ε > 0, ∀ᶠ j in atTop, gramDet (T j * MixedCase.snocCol P y) ≤
      Real.exp (2 * (-(Λ + 1) + ε) * l j) * gramDet (MixedCase.snocCol P y) := by
  intro ε hε
  set K := gramDet P * (y ⬝ᵥ y) with hK
  have hK0 : 0 ≤ K := mul_nonneg (gramDet_nonneg _) (dotProduct_self_nonneg' y)
  have hev : ∀ᶠ j in atTop, K ≤ Real.exp (ε * l j) * gramDet (MixedCase.snocCol P y) := by
    have h1 : Tendsto (fun j => ε * l j) atTop atTop := hl.const_mul_atTop hε
    have h2 := (Real.tendsto_exp_atTop.comp h1).atTop_mul_const hPy
    exact h2.eventually_ge_atTop K
  filter_upwards [hP (ε / 4) (by linarith), hy (ε / 4) (by linarith), hev] with j h1 h2 h3
  rw [MixedCase.mul_snocCol]
  refine (RelDirections.gramDet_snocCol_le _ _).trans ?_
  have h4 : gramDet (T j * P) * ((T j *ᵥ y) ⬝ᵥ (T j *ᵥ y)) ≤
      Real.exp (2 * (-Λ + ε / 4) * l j) * gramDet P *
        (Real.exp (2 * (-1 + ε / 4) * l j) * (y ⬝ᵥ y)) :=
    mul_le_mul h1 h2 (dotProduct_self_nonneg' _)
      (mul_nonneg (Real.exp_pos _).le (gramDet_nonneg _))
  refine h4.trans ?_
  calc Real.exp (2 * (-Λ + ε / 4) * l j) * gramDet P *
        (Real.exp (2 * (-1 + ε / 4) * l j) * (y ⬝ᵥ y))
      = Real.exp (2 * (-(Λ + 1) + ε / 4 + ε / 4) * l j) * K := by
        rw [hK, mul_mul_mul_comm, ← Real.exp_add]
        congr 2
        ring
    _ ≤ Real.exp (2 * (-(Λ + 1) + ε / 4 + ε / 4) * l j) *
          (Real.exp (ε * l j) * gramDet (MixedCase.snocCol P y)) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = Real.exp (2 * (-(Λ + 1) + ε) * l j) * gramDet (MixedCase.snocCol P y) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring

end SecondRow

end RationalBilliards
