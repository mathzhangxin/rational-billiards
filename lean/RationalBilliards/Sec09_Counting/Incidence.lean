/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.ExtNorm
import RationalBilliards.Sec08_Matching.LinearCorrection

/-!
# Incidence conditional on the ergodic label (Lemma 9.2 of the paper)

Abstract form of Lemma 9.2 (`lem:incidence`): at a retained visit the conditional mass of each
prescribed matrix from time `-j` to time zero is `O(exp(-(D_* + Λ - ε) j))` for almost every
ergodic label, simultaneously for all matrices and times.

* `gramDet_mul_symplectic_perp` ("Symplectic duality between `V_a/P` and `F` identifies this
  last volume with `Jac(T_a|_F)`"): for a matrix `A` preserving a form `J` with `Jᵀ J = 1` (a
  symplectic form compatible with the Euclidean structure), a frame `Φ` of `F` and a frame `Ψ` of
  the `J`-orthogonal `P = F^⊥` (`Ψᵀ J Φ = 0`, `dim P = dim V - dim F`),
  `Jac(A|_P)² = Jac(A|_F)²`, i.e. `gramDet (A Ψ) · gramDet Φ = gramDet (A Φ) · gramDet Ψ`.  The
  proof compares the square frames `N = [Ψ | J Φ]` and `N' = [A Ψ | J A Φ]`, whose two blocks are
  orthogonal, through the block triangular matrix `N'ᵀ A N`.  In the paper's charts the
  Euclidean structure is only compatible up to compact constants; these constants are inputs.
* `section_hits_le` (the coarea identity at a fixed plaque label): the normalized section volume of
  the hits whose terminal first row `X = T x / d` lies in a region `U` is at most
  `c |det T|⁻¹ d^{D_*} σ'(U)`.
* `incidence_bound`: integrating over plaque labels against the conditional outer-label
  subprobability measure, using that the Jacobian is determined by the label and the matrix
  (so the growth bound at one retained hit bounds it on the whole section).
* `incidence_ae` (**Lemma 9.2**): the bound holds for almost every ergodic label simultaneously
  for all (countably many) prescribed matrices and all times.
-/

open MeasureTheory Set Module Matrix
open scoped ENNReal

namespace RationalBilliards

section Duality

variable {m k : ℕ}

private lemma sq_transpose_mul_sq {p : Type*} [Fintype p] [DecidableEq p]
    (X Y : Matrix (Fin (m + k)) p ℝ) :
    (X.submatrix finSumFinEquiv id)ᵀ * (Y.submatrix finSumFinEquiv id) = Xᵀ * Y := by
  rw [transpose_submatrix, submatrix_mul_equiv]
  rfl

private lemma sq_mul (A : Matrix (Fin (m + k)) (Fin (m + k)) ℝ)
    (X : Matrix (Fin (m + k)) (Fin m ⊕ Fin k) ℝ) :
    (A * X).submatrix finSumFinEquiv id =
      A.submatrix finSumFinEquiv finSumFinEquiv * X.submatrix finSumFinEquiv id := by
  rw [submatrix_mul_equiv]

/-- **Symplectic duality of Jacobians** (Lemma 9.2, "Symplectic duality between `V_a/P` and `F`
identifies this last volume with `Jac(T_a|_F)`").  Let `J` be a form with `Jᵀ J = 1` (the
symplectic form, in a compatible Euclidean structure), `A` a matrix with `Aᵀ J A = J` (the
transport `T_a`, symplectic), `Φ` a frame of `F` and `Ψ` a frame of `P = F^⊥` (the
`J`-orthogonal of `F`: `Ψᵀ J Φ = 0`; `P` has the complementary dimension `m`).  Then
`Jac(A|_P)² = Jac(A|_F)²`:
`gramDet (A Ψ) * gramDet Φ = gramDet (A Φ) * gramDet Ψ`.

Hypotheses: `hJ`, `hA` (D/G): the transport preserves the symplectic form; compatibility of the
Euclidean structure is exact here, whereas the paper's charts have it "up to compact constants"
(G).  `hΨΦ`, `hΦ`, `hΨ` (D): "`P = πD = F^⊥`" (`eq:WDP`, line 2464), frames of full rank. -/
theorem gramDet_mul_symplectic_perp {J A : Matrix (Fin (m + k)) (Fin (m + k)) ℝ}
    (hJ : Jᵀ * J = 1) (hA : Aᵀ * J * A = J)
    {Φ : Matrix (Fin (m + k)) (Fin k) ℝ} {Ψ : Matrix (Fin (m + k)) (Fin m) ℝ}
    (hΨΦ : Ψᵀ * J * Φ = 0) (hΦ : 0 < gramDet Φ) (hΨ : 0 < gramDet Ψ) :
    gramDet (A * Ψ) * gramDet Φ = gramDet (A * Φ) * gramDet Ψ := by
  -- `det A ^ 2 = 1`
  have hJdet : J.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hJ
    rw [det_mul, det_transpose, det_one] at h
    rw [sq]; exact h
  have hAdet : A.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hA
    rw [det_mul, det_mul, det_transpose] at h
    have hJ0 : J.det ≠ 0 := by
      intro h0; rw [h0] at hJdet; norm_num at hJdet
    have : A.det * A.det = 1 := by
      have h2 : (A.det * A.det - 1) * J.det = 0 := by linear_combination h
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · exact absurd h3 hJ0
    rw [sq]; exact this
  have hAunit : IsUnit A.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    rw [h0] at hAdet; norm_num at hAdet
  -- useful identities, right-associated
  have hAX : ∀ {p : Type} [Fintype p] (X : Matrix (Fin (m + k)) p ℝ),
      Aᵀ * (J * (A * X)) = J * X := by
    intro p _ X
    calc Aᵀ * (J * (A * X)) = (Aᵀ * J * A) * X := by simp only [Matrix.mul_assoc]
      _ = J * X := by rw [hA]
  have hATX : ∀ {p : Type} [Fintype p] (X : Matrix (Fin (m + k)) p ℝ),
      Aᵀ * (Jᵀ * (A * X)) = Jᵀ * X := by
    intro p _ X
    have hAT : Aᵀ * Jᵀ * A = Jᵀ := by
      have := congrArg Matrix.transpose hA
      simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc] using this
    calc Aᵀ * (Jᵀ * (A * X)) = (Aᵀ * Jᵀ * A) * X := by simp only [Matrix.mul_assoc]
      _ = Jᵀ * X := by rw [hAT]
  have hJX : ∀ {p : Type} [Fintype p] (X : Matrix (Fin (m + k)) p ℝ), Jᵀ * (J * X) = X := by
    intro p _ X
    rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have hΨΦ' : Ψᵀ * (J * Φ) = 0 := by rw [← Matrix.mul_assoc]; exact hΨΦ
  have hΦΨ : Φᵀ * (Jᵀ * Ψ) = 0 := by
    have := congrArg Matrix.transpose hΨΦ
    simpa only [transpose_mul, transpose_transpose, transpose_zero, Matrix.mul_assoc] using this
  -- the two square frames
  set N := fromCols Ψ (J * Φ) with hN
  set N' := fromCols (A * Ψ) (J * (A * Φ)) with hN'
  have hNN : Nᵀ * N = fromBlocks (Ψᵀ * Ψ) 0 0 (Φᵀ * Φ) := by
    rw [hN, transpose_fromCols, fromRows_mul_fromCols]
    simp only [transpose_mul, Matrix.mul_assoc, hΨΦ', hΦΨ, hJX]
  have hNN' : N'ᵀ * N' = fromBlocks ((A * Ψ)ᵀ * (A * Ψ)) 0 0 ((A * Φ)ᵀ * (A * Φ)) := by
    rw [hN', transpose_fromCols, fromRows_mul_fromCols]
    simp only [transpose_mul, Matrix.mul_assoc, hAX, hATX, hΨΦ', hΦΨ, hJX]
  have hN'AN : N'ᵀ * (A * N) = fromBlocks ((A * Ψ)ᵀ * (A * Ψ)) ((A * Ψ)ᵀ * (A * (J * Φ)))
      0 (Φᵀ * Φ) := by
    rw [hN', hN, mul_fromCols, transpose_fromCols, fromRows_mul_fromCols]
    simp only [transpose_mul, Matrix.mul_assoc, hATX, hΦΨ, hJX]
  -- determinants
  set e := (finSumFinEquiv : Fin m ⊕ Fin k ≃ Fin (m + k))
  have h1 : (N.submatrix e id).det ^ 2 = gramDet Ψ * gramDet Φ := by
    have := congrArg Matrix.det (sq_transpose_mul_sq (m := m) (k := k) N N)
    rw [det_mul, det_transpose, hNN, det_fromBlocks_zero₂₁] at this
    rw [sq, this]
    rfl
  have h2 : (N'.submatrix e id).det ^ 2 = gramDet (A * Ψ) * gramDet (A * Φ) := by
    have := congrArg Matrix.det (sq_transpose_mul_sq (m := m) (k := k) N' N')
    rw [det_mul, det_transpose, hNN', det_fromBlocks_zero₂₁] at this
    rw [sq, this]
    rfl
  have h3 : (N'.submatrix e id).det * A.det * (N.submatrix e id).det =
      gramDet (A * Ψ) * gramDet Φ := by
    have := congrArg Matrix.det (sq_transpose_mul_sq (m := m) (k := k) N' (A * N))
    rw [sq_mul, det_mul, det_mul, det_transpose, det_submatrix_equiv_self, hN'AN,
      det_fromBlocks_zero₂₁] at this
    rw [_root_.mul_assoc, this]
    rfl
  have hAΨ : 0 < gramDet (A * Ψ) :=
    gramDet_mul_left_pos hAunit ((gramDet_pos_iff Ψ).1 hΨ)
  have key : gramDet (A * Ψ) * gramDet (A * Φ) * (A.det ^ 2) * (gramDet Ψ * gramDet Φ) =
      (gramDet (A * Ψ) * gramDet Φ) ^ 2 := by
    rw [← h1, ← h2, ← h3]; ring
  rw [hAdet, mul_one] at key
  have hpos : 0 < gramDet (A * Ψ) * gramDet Φ := mul_pos hAΨ hΦ
  nlinarith [key, hpos]

end Duality

section Incidence

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [FiniteDimensional ℝ E']

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E']
  [BorelSpace E'] [FiniteDimensional ℝ E'] in
/-- on the section `ℓ = 1` the projective section map is `x ↦ M x / d` -/
lemma sectionMap_eq_of_section (M : E ≃L[ℝ] E') (l : E →L[ℝ] ℝ) (l' : E' →L[ℝ] ℝ) {d : ℝ}
    (hll : ∀ x, l' (M x) = d * l x) {x : E} (hx : l x = 1) :
    sectionMap M l' x = d⁻¹ • M x := by
  rw [sectionMap, hll, hx, mul_one]

/-- **The section bound at a fixed plaque label** (Lemma 9.2: "The coarea identity is
`Jac(d⁻¹T|_{D∩y^⊥}) = d^{-D_*} Jac(T|_D) ‖n_Y‖/‖n_y‖`.  Indeed, `n_Y(Tx) = d n_y(x)`, and the
outer factor `d⁻¹` acts in `D_* - 1` section directions"; "integrate first over the earlier
section at a fixed plaque label.  The terminal first row lies in a bounded region of its plane.
The map using that matrix is linear and injective").

Roles: `E = D`, `E' = TD` with Lebesgue measures `μ`, `μ'`; `M = T|_D`; `κ = |det_{D,TD} T|⁻¹`
(`hκ`, (D)); `l = n_y = Ω(·, y)|_D`, `l' = n_Y = Ω(·, Y₂)|_{TD}`; `hll` ((D) `Y₂ = d T y`, line
1635, with (G) the transport preserving `Ω`): "`n_Y(Tx) = d n_y(x)`"; `Sec ⊆ {n_y = 1}` the outer
section (D, `eq:section`, line 2510), `c • (sectionMeasure μ l).restrict Sec` its normalized section
volume `ℓ_a` (D, "normalized flat section volume"); `U` the terminal region (G); `H` the hits:
points of the section whose terminal first row `X = T x / d` (line 1635) lies in `U`. -/
theorem section_hits_le (μ : Measure E) (μ' : Measure E') [μ'.IsAddHaarMeasure]
    (M : E ≃L[ℝ] E') {κ : ℝ≥0∞} (hκ : μ.map M = κ • μ') (l : E →L[ℝ] ℝ) (l' : E' →L[ℝ] ℝ)
    {d : ℝ} (hd : 0 < d) (hll : ∀ x, l' (M x) = d * l x)
    {Sec : Set E} (hSecm : MeasurableSet Sec) (hSec : ∀ x ∈ Sec, l x = 1)
    (c : ℝ≥0∞) {U : Set E'} (hU : MeasurableSet U) {H : Set E}
    (hH : H ⊆ Sec ∩ {x | d⁻¹ • M x ∈ U}) :
    (c • (sectionMeasure μ l).restrict Sec) H ≤
      c * κ * ENNReal.ofReal (d ^ finrank ℝ E') * sectionMeasure μ' l' U := by
  have hsub : H ⊆ Sec ∩ sectionMap M l' ⁻¹' U := by
    intro x hx
    refine ⟨(hH hx).1, ?_⟩
    rw [mem_preimage, sectionMap_eq_of_section M l l' hll (hSec x (hH hx).1)]
    exact (hH hx).2
  have hDom : ∀ x ∈ Sec, l x = 1 ∧ 0 < l' (M x) ∧ l' (M x) ≤ d := by
    intro x hx
    rw [hll, hSec x hx, mul_one]
    exact ⟨rfl, hd, le_rfl⟩
  calc (c • (sectionMeasure μ l).restrict Sec) H
      ≤ (c • (sectionMeasure μ l).restrict Sec) (Sec ∩ sectionMap M l' ⁻¹' U) :=
        measure_mono hsub
    _ ≤ c * sectionMeasure μ l (Sec ∩ sectionMap M l' ⁻¹' U) := by
        rw [smul_apply, smul_eq_mul]
        exact mul_le_mul_right (Measure.restrict_apply_le _ _) c
    _ ≤ c * (κ * ENNReal.ofReal (d ^ finrank ℝ E') * sectionMeasure μ' l' U) := by
        gcongr
        exact sectionMeasure_inter_preimage_le μ μ' M hκ l l' hSecm hd hDom hU
    _ = c * κ * ENNReal.ofReal (d ^ finrank ℝ E') * sectionMeasure μ' l' U := by ring

/-- **The incidence bound integrated over plaque labels** (Lemma 9.2: "the Jacobian on the
whole section is determined by the label and the matrix.  Thus the probability of these hits is
at most a constant times `exp(-(D_*+Λ-ε)j)`"; "Integrate it against the conditional outer-label
subprobability measure given `η`. The mass of this subprobability measure is at most one").

Data, for plaque labels `a` (type `𝒜`), prescribed matrices `t` (type `𝒯`) and times `j`:
sections `Sec a`, normalizations `cn a ≤ c` (D: "Its normalizing volume lies between two positive
patch constants"), transports `M a t` with inverse Jacobians `κ a t` (D), `hll` as in
`section_hits_le` with `d = e^{-j}` (D, line 1633), terminal regions `U a t j` of section volume
`≤ V` (G: "The terminal first row lies in a bounded region of its plane"; the compact boxes),
retained hits `H a t j` with matrix `t` at time `j`.
* `hgrowth`: at a retained hit, `Jac(T|_D) ≫ exp((Λ - ε) j)` — Lemma 4.2 (uniform growth) for
  `Jac(T_a|_F)`, transferred to `Jac(T|_D)` by "bounded graph slopes and the identity on `S`" (G)
  and symplectic duality (`gramDet_mul_symplectic_perp`, up to compact constants (G)).  Since
  `κ a t` depends only on the label and the matrix, one retained hit gives the bound for `κ a t`.
* `hL` (D): `L` is the conditional outer-label subprobability measure, of mass at most one,
  "because we began with a restriction of the conditional source probability measure".
The exponent is `D_* = finrank E'`. -/
theorem incidence_bound {𝒜 𝒯 : Type*} [MeasurableSpace 𝒜]
    (μ : Measure E) (μ' : Measure E') [μ'.IsAddHaarMeasure]
    (l : 𝒜 → E →L[ℝ] ℝ) (Sec : 𝒜 → Set E) (hSecm : ∀ a, MeasurableSet (Sec a))
    (hSec : ∀ a, ∀ x ∈ Sec a, l a x = 1) (cn : 𝒜 → ℝ≥0∞) {c : ℝ≥0∞} (hc : ∀ a, cn a ≤ c)
    (M : 𝒜 → 𝒯 → E ≃L[ℝ] E') (κ : 𝒜 → 𝒯 → ℝ≥0∞) (hκ : ∀ a t, μ.map (M a t) = κ a t • μ')
    (l' : 𝒜 → 𝒯 → ℕ → E' →L[ℝ] ℝ)
    (hll : ∀ a t j x, l' a t j (M a t x) = Real.exp (-(j : ℝ)) * l a x)
    (U : 𝒜 → 𝒯 → ℕ → Set E') (hUm : ∀ a t j, MeasurableSet (U a t j)) {V : ℝ≥0∞}
    (hUV : ∀ a t j, sectionMeasure μ' (l' a t j) (U a t j) ≤ V)
    (H : 𝒜 → 𝒯 → ℕ → Set E)
    (hH : ∀ a t j, H a t j ⊆ Sec a ∩ {x | (Real.exp (-(j : ℝ)))⁻¹ • M a t x ∈ U a t j})
    {C₁ Λ ε : ℝ} (hgrowth : ∀ a t j, (H a t j).Nonempty →
      κ a t ≤ ENNReal.ofReal (C₁ * Real.exp (-((Λ - ε) * j))))
    (L : Measure 𝒜) (hL : L univ ≤ 1) (t : 𝒯) (j : ℕ) :
    ∫⁻ a, (cn a • (sectionMeasure μ (l a)).restrict (Sec a)) (H a t j) ∂L ≤
      c * V * ENNReal.ofReal (C₁ * Real.exp (-(((finrank ℝ E' : ℝ) + Λ - ε) * j))) := by
  set B := c * V * ENNReal.ofReal (C₁ * Real.exp (-(((finrank ℝ E' : ℝ) + Λ - ε) * j)))
  have hpt : ∀ a, (cn a • (sectionMeasure μ (l a)).restrict (Sec a)) (H a t j) ≤ B := by
    intro a
    rcases (H a t j).eq_empty_or_nonempty with h0 | hne
    · rw [h0, measure_empty]; exact zero_le
    have h1 := section_hits_le μ μ' (M a t) (hκ a t) (l a) (l' a t j) (Real.exp_pos _)
      (hll a t j) (hSecm a) (hSec a) (cn a) (hUm a t j) (hH a t j)
    refine h1.trans ?_
    have hexp : ENNReal.ofReal (Real.exp (-(j : ℝ)) ^ finrank ℝ E') =
        ENNReal.ofReal (Real.exp (-((finrank ℝ E' : ℝ) * j))) := by
      rw [← Real.exp_natCast_mul]
      congr 2
      ring
    rw [hexp]
    have hprod : ENNReal.ofReal (C₁ * Real.exp (-((Λ - ε) * j))) *
        ENNReal.ofReal (Real.exp (-((finrank ℝ E' : ℝ) * j))) =
        ENNReal.ofReal (C₁ * Real.exp (-(((finrank ℝ E' : ℝ) + Λ - ε) * j))) := by
      rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le, _root_.mul_assoc, ← Real.exp_add]
      congr 3
      ring
    calc cn a * κ a t * ENNReal.ofReal (Real.exp (-((finrank ℝ E' : ℝ) * j))) *
          sectionMeasure μ' (l' a t j) (U a t j)
        ≤ c * ENNReal.ofReal (C₁ * Real.exp (-((Λ - ε) * j))) *
          ENNReal.ofReal (Real.exp (-((finrank ℝ E' : ℝ) * j))) * V := by
          gcongr
          · exact hc a
          · exact hgrowth a t j hne
          · exact hUV a t j
      _ = B := by rw [_root_.mul_assoc c, hprod]; ring
  calc ∫⁻ a, (cn a • (sectionMeasure μ (l a)).restrict (Sec a)) (H a t j) ∂L
      ≤ ∫⁻ _a, B ∂L := lintegral_mono hpt
    _ = B * L univ := lintegral_const B
    _ ≤ B * 1 := by gcongr
    _ = B := mul_one B

/-- **Lemma 9.2 (incidence conditional on the ergodic label), abstract form.**  For almost every
ergodic label `η`, the conditional mass `q η t j` of each prescribed matrix `t` from time `-j` to
time zero at a retained visit is at most `C exp(-(D_* + Λ - ε) j)`, simultaneously for all
matrices and integer times.

Hypotheses as in `incidence_bound`, and
* `hL` (D): for almost every `η` the conditional outer-label measure has mass at most one;
* `hq` (D): the disintegration `d𝔪_j(a, x) = L_j(da) ℓ_a(dx)` of Section 8.1 conditioned on `η`,
  for each event separately (conditional measures are only defined almost everywhere);
* `[Countable 𝒯]` (D): "Countability of the marked matrices and times gives the simultaneous
  assertion". -/
theorem incidence_ae {𝒜 𝒯 Ξ : Type*} [MeasurableSpace 𝒜] [Countable 𝒯] [MeasurableSpace Ξ]
    (μ : Measure E) (μ' : Measure E') [μ'.IsAddHaarMeasure]
    (l : 𝒜 → E →L[ℝ] ℝ) (Sec : 𝒜 → Set E) (hSecm : ∀ a, MeasurableSet (Sec a))
    (hSec : ∀ a, ∀ x ∈ Sec a, l a x = 1) (cn : 𝒜 → ℝ≥0∞) {c : ℝ≥0∞} (hc : ∀ a, cn a ≤ c)
    (M : 𝒜 → 𝒯 → E ≃L[ℝ] E') (κ : 𝒜 → 𝒯 → ℝ≥0∞) (hκ : ∀ a t, μ.map (M a t) = κ a t • μ')
    (l' : 𝒜 → 𝒯 → ℕ → E' →L[ℝ] ℝ)
    (hll : ∀ a t j x, l' a t j (M a t x) = Real.exp (-(j : ℝ)) * l a x)
    (U : 𝒜 → 𝒯 → ℕ → Set E') (hUm : ∀ a t j, MeasurableSet (U a t j)) {V : ℝ≥0∞}
    (hUV : ∀ a t j, sectionMeasure μ' (l' a t j) (U a t j) ≤ V)
    (H : 𝒜 → 𝒯 → ℕ → Set E)
    (hH : ∀ a t j, H a t j ⊆ Sec a ∩ {x | (Real.exp (-(j : ℝ)))⁻¹ • M a t x ∈ U a t j})
    {C₁ Λ ε : ℝ} (hgrowth : ∀ a t j, (H a t j).Nonempty →
      κ a t ≤ ENNReal.ofReal (C₁ * Real.exp (-((Λ - ε) * j))))
    (P : Measure Ξ) (L : Ξ → Measure 𝒜) (hL : ∀ᵐ η ∂P, L η univ ≤ 1)
    (q : Ξ → 𝒯 → ℕ → ℝ≥0∞)
    (hq : ∀ t j, ∀ᵐ η ∂P, q η t j =
      ∫⁻ a, (cn a • (sectionMeasure μ (l a)).restrict (Sec a)) (H a t j) ∂(L η)) :
    ∀ᵐ η ∂P, ∀ t j, q η t j ≤
      c * V * ENNReal.ofReal (C₁ * Real.exp (-(((finrank ℝ E' : ℝ) + Λ - ε) * j))) := by
  have hq' : ∀ᵐ η ∂P, ∀ t j, q η t j =
      ∫⁻ a, (cn a • (sectionMeasure μ (l a)).restrict (Sec a)) (H a t j) ∂(L η) := by
    rw [ae_all_iff]
    intro t
    rw [ae_all_iff]
    exact hq t
  filter_upwards [hq', hL] with η hη hLη t j
  rw [hη t j]
  exact incidence_bound μ μ' l Sec hSecm hSec cn hc M κ hκ l' hll U hUm hUV H hH hgrowth
    (L η) hLη t j

end Incidence

end RationalBilliards
