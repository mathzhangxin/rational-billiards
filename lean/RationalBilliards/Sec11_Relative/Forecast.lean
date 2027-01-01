/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.PythagorasAndDisplacement

/-!
# Lemmas 11.5 and 11.6: the changed first interval and the upper bound (11.4)

Linear-algebra parts of Lemma 11.5 ("Two intervals with a common subplane") and Lemma 11.6
("Relative forecast"), with transported volumes as Gram determinants of matrix frames (as in
`Sec09_Counting/PlaneGap.lean`, `Sec10_Mixed/PythagorasAndDisplacement.lean`).

* `gramDet_snocCol_le`: Hadamard's inequality for one adjoined column.
* `rel_wedge_upper`: estimate (11.4), `‖T(p₀ ∧ w_𝓑)‖ ≤ G (ρ + v)` from the decomposition
  `w_𝓑 = e + z + 𝒫 S^{[j]} θ + u z_*`, the degree `d₀ - 1` bound and the prefix estimate.
* `rel_retained_in_test`: with `R = L m`, `L λ_n > D_loss + 2`, `ζ = e^{-(D_loss + 2) m}` and
  `2 ε L < 1`, the bound (11.4) puts the retained rows in the strict test (11.3) for large `m`.
* `gramDet_snocCol_ratio_ge`, `first_interval_loss_one`: adjoining one direction costs at most
  `‖(A')⁻¹‖` ("the distance formula"), so the first-interval loss exponent is `1`.
-/

open Matrix

namespace RationalBilliards

namespace RelDirections

open MixedCase

variable {d i : ℕ}

/-! ### Gram determinants: Hadamard's inequality for one adjoined column -/

/-- a degenerate frame stays degenerate when a column is adjoined -/
theorem gramDet_snocCol_eq_zero (M : Matrix (Fin d) (Fin i) ℝ) (u : Fin d → ℝ)
    (h : gramDet M = 0) : gramDet (snocCol M u) = 0 := by
  by_contra hne
  have hpos : 0 < gramDet (snocCol M u) := lt_of_le_of_ne (gramDet_nonneg _) (Ne.symm hne)
  have hinj := (gramDet_pos_iff _).1 hpos
  have hM : Function.Injective M.mulVec := by
    intro v w hvw
    have h1 : (snocCol M u).mulVec (Fin.snoc (α := fun _ => ℝ) v 0) =
        (snocCol M u).mulVec (Fin.snoc (α := fun _ => ℝ) w 0) := by
      have e : ∀ c : Fin i → ℝ,
          (snocCol M u).mulVec (Fin.snoc (α := fun _ => ℝ) c 0) = M.mulVec c := by
        intro c
        ext a
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      rw [e, e, hvw]
    have h2 := hinj h1
    funext k
    have := congrFun h2 k.castSucc
    simpa using this
  exact ((gramDet_pos_iff M).2 hM).ne' h

/-- **Hadamard's inequality for one column**: `vol([M | u])² ≤ vol(M)² |u|²` -/
theorem gramDet_snocCol_le (M : Matrix (Fin d) (Fin i) ℝ) (u : Fin d → ℝ) :
    gramDet (snocCol M u) ≤ gramDet M * (u ⬝ᵥ u) := by
  rcases (gramDet_nonneg M).lt_or_eq with hM | hM
  · obtain ⟨c, hc⟩ := exists_orth_residual M hM u
    rw [← gramDet_snocCol_sub M u c, gramDet_snocCol_of_orth M _ hc]
    refine mul_le_mul_of_nonneg_left ?_ (gramDet_nonneg M)
    -- `|u|² = |u - M c|² + |M c|²`
    have hcross : (u - M *ᵥ c) ⬝ᵥ (M *ᵥ c) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hc, zero_dotProduct]
    have hu : u = (u - M *ᵥ c) + M *ᵥ c := by abel
    have hpos := dotProduct_self_nonneg' (M *ᵥ c)
    conv_rhs => rw [hu]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hcross,
      dotProduct_comm (M *ᵥ c) (u - M *ᵥ c), hcross]
    linarith
  · rw [← hM, gramDet_snocCol_eq_zero M u hM.symm, zero_mul]

/-! ### Lemma 11.6: the upper bound (11.4) -/

/-- **Estimate (11.4), linear-algebra core.**  `M` is a frame of `P₊ + K₀` (the bounded volume
wedge `p₀`, `d₀ - 1` columns) and `w = w_𝓑` the projected input, decomposed as
`w = e + z + 𝒫 S^{[j]} θ + u z_*` with `e + z = M c ∈ P₊ + K₀`, `σ = 𝒫 S^{[j]} θ` and `z_*` a unit
kernel vector.  Then the transported wedge `T(p₀ ∧ w)` has norm at most `G (ρ + v)`, where
`G² ≥ vol(T M)²` (the degree `d₀ - 1` bound), `ρ ≥ |T σ|` and `v ≥ |u|`.

Paper: "For any bounded volume wedge `p₀` of `P₊ + K₀`, wedging and using the identity on the
kernel now gives `‖(∧^{d₀} T_R)(p₀ ∧ w_𝓑)‖_J ≪ e^{(Λ_n + ε) R} (e^{-(λ_n - ε) R} + v)`."

Hypotheses:
* `hw` (D): the decomposition ("`w_𝓑 = e + z + 𝒫 S^{[j]} θ + u z_*`, `e ∈ P₊`, `z ∈ K₀`").
* `hTz` (G): transport is the identity on the kernel ("using the identity on the kernel").
* `hz` (D): "`z_*` is a unit kernel vector".
* `hG` (Lemma 5.5): "We need only the tangent degree `d₀ - 1` upper bound of Lemma 5.5",
  `G = e^{(Λ_n + ε) R}` up to the bounded size of `p₀`.
* `hσ` ((5.x) `eq:prefix` + G): "`‖T_R S^{[j]}‖_J ≤ e^{-(λ_n - ε) R}` … Removing the actual `y`
  coordinate by the projection `𝒫` to `𝓑` commutes with transport between fibers and does not
  increase the `J` norm", with `‖θ‖ ≪ 1`: `ρ = e^{-(λ_n - ε) R} ‖θ‖`.
* `hu` (D): "`|u| ≤ v`" (the kernel component agrees with `Γ_j w` modulo `S`, and
  `|ξ Γ_j w| ≤ v`).

The norm is the Euclidean (Gram) norm of the transported frame `T [M | w]`. -/
theorem rel_wedge_upper (T : Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin i) ℝ)
    (w σ z : Fin d → ℝ) (c : Fin i → ℝ) (u : ℝ) (hw : w = M *ᵥ c + σ + u • z)
    (hTz : T *ᵥ z = z) (hz : eucl z ≤ 1) {G ρ v : ℝ} (hG0 : 0 ≤ G)
    (hG : gramDet (T * M) ≤ G ^ 2) (hσ : eucl (T *ᵥ σ) ≤ ρ) (hu : |u| ≤ v) :
    Real.sqrt (gramDet (T * snocCol M w)) ≤ G * (ρ + v) := by
  set x := T *ᵥ σ + u • z with hx
  have hTw : T *ᵥ w = x + (T * M) *ᵥ c := by
    rw [hw, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, hTz, hx,
      ← Matrix.mulVec_mulVec]
    abel
  have hgram : gramDet (T * snocCol M w) = gramDet (snocCol (T * M) x) := by
    rw [mul_snocCol, hTw, ← gramDet_snocCol_sub (T * M) (x + (T * M) *ᵥ c) c, add_sub_cancel_right]
  have hxlen : eucl x ≤ ρ + v := by
    calc eucl x ≤ eucl (T *ᵥ σ) + eucl (u • z) := eucl_add_le _ _
      _ = eucl (T *ᵥ σ) + |u| * eucl z := by rw [eucl_smul]
      _ ≤ ρ + v * 1 := by
          have hv : 0 ≤ v := le_trans (abs_nonneg u) hu
          have := mul_le_mul hu hz (eucl_nonneg z) hv
          linarith
      _ = ρ + v := by ring
  have hρv : 0 ≤ ρ + v := le_trans (eucl_nonneg x) hxlen
  have hbound : gramDet (snocCol (T * M) x) ≤ (G * (ρ + v)) ^ 2 := by
    calc gramDet (snocCol (T * M) x) ≤ gramDet (T * M) * (x ⬝ᵥ x) := gramDet_snocCol_le _ _
      _ = gramDet (T * M) * eucl x ^ 2 := by rw [eucl_sq]
      _ ≤ G ^ 2 * (ρ + v) ^ 2 := by
          gcongr
          · exact eucl_nonneg x
      _ = (G * (ρ + v)) ^ 2 := by ring
  rw [hgram]
  calc Real.sqrt (gramDet (snocCol (T * M) x)) ≤ Real.sqrt ((G * (ρ + v)) ^ 2) :=
        Real.sqrt_le_sqrt hbound
    _ = G * (ρ + v) := Real.sqrt_sq (mul_nonneg hG0 hρv)

/-- **The retained rows fall in the strict test (11.3), for large `m`.**  With `R = L m`,
`L λ_n > D_loss + 2`, `ζ = e^{-(D_loss + 2) m}` and `2 ε L < 1`, the upper bound (11.4) with
`v = ζ`, `C₁ e^{(Λ_n + ε) R} (e^{-(λ_n - ε) R} + ζ)`, is below the test threshold
`e^{Λ_n R - D_loss m}` multiplied by the pencil normalization `c₀ e^{-m}`, for all large `m`.

Paper: "The wedge `p₀ ∧ (𝖡_a(x + t y))_𝓑` has pencil normalization at least a compact multiple of
`e^{-m}` … Hence (11.4) places every such retained row in the strict test at the chosen center,
for large `m`; use `2 ε L < 1/2`."  (Only `2 ε L < 1` is needed.) -/
theorem rel_retained_in_test {Λ lam ε D C₁ c₀ : ℝ} {L : ℕ} (hc₀ : 0 < c₀) (hC₁ : 0 ≤ C₁)
    (hL : D + 2 < L * lam) (hε : 0 ≤ ε) (hεL : 2 * ε * L < 1) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      C₁ * Real.exp ((Λ + ε) * (L * m)) *
          (Real.exp (-(lam - ε) * (L * m)) + Real.exp (-(D + 2) * m)) <
        c₀ * Real.exp (-(m : ℝ)) * Real.exp (Λ * (L * m) - D * m) := by
  set a := 1 - 2 * ε * L with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (Real.log ((2 * C₁ + 1) / c₀) / a)
  refine ⟨m₀, fun m hm => ?_⟩
  have hm : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  -- `2 C₁ < c₀ e^{a m}`
  have hkey : 2 * C₁ < c₀ * Real.exp (a * m) := by
    have h1 : Real.log ((2 * C₁ + 1) / c₀) < a * m := by
      have := (div_lt_iff₀ ha0).1 (lt_of_lt_of_le hm₀ hm)
      linarith
    have h2 : (2 * C₁ + 1) / c₀ < Real.exp (a * m) := by
      have hpos : 0 < (2 * C₁ + 1) / c₀ := by positivity
      rw [← Real.exp_log hpos]
      exact Real.exp_lt_exp.2 h1
    have := (div_lt_iff₀ hc₀).1 h2
    linarith
  -- the first error term is dominated by the second
  have hlam : Real.exp (-(lam - ε) * (L * m)) ≤ Real.exp (-(D + 2) * m + ε * (L * m)) := by
    refine Real.exp_le_exp.2 ?_
    have : (D + 2) * m ≤ (L * lam) * m := mul_le_mul_of_nonneg_right hL.le hm0
    nlinarith
  have hsec : Real.exp (-(D + 2) * m) ≤ Real.exp (-(D + 2) * m + ε * (L * m)) := by
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ ε * (L * m) := by positivity
    linarith
  have hsum : Real.exp (-(lam - ε) * (L * m)) + Real.exp (-(D + 2) * m) ≤
      2 * Real.exp (-(D + 2) * m + ε * (L * m)) := by linarith
  calc C₁ * Real.exp ((Λ + ε) * (L * m)) *
        (Real.exp (-(lam - ε) * (L * m)) + Real.exp (-(D + 2) * m))
      ≤ C₁ * Real.exp ((Λ + ε) * (L * m)) * (2 * Real.exp (-(D + 2) * m + ε * (L * m))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 * C₁) * Real.exp (Λ * (L * m) - (D + 1) * m - a * m) := by
        rw [mul_comm 2 (Real.exp _), ← mul_assoc, mul_assoc C₁, ← Real.exp_add, ha]
        ring_nf
    _ < (c₀ * Real.exp (a * m)) * Real.exp (Λ * (L * m) - (D + 1) * m - a * m) :=
        mul_lt_mul_of_pos_right hkey (Real.exp_pos _)
    _ = c₀ * Real.exp (-(m : ℝ)) * Real.exp (Λ * (L * m) - D * m) := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        ring_nf

/-! ### Lemma 11.5: the changed first-interval estimate -/

/-- **The additional volume ratio on adjoining one direction** ("On adjoining one direction to
`P₊ + K₀` the additional volume ratio is at least `‖(A')⁻¹‖_J⁻¹`, by the distance formula"), in
squared form: if `|x| ≤ κ |T x|` for all `x` (`κ = ‖T⁻¹‖`), then
`vol(T M)² vol([M | u])² ≤ κ² vol(T [M | u])² vol(M)²`. -/
theorem gramDet_snocCol_ratio_ge (T : Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin i) ℝ)
    (u : Fin d → ℝ) {κ : ℝ} (hT : ∀ x, eucl x ≤ κ * eucl (T *ᵥ x)) :
    gramDet (T * M) * gramDet (snocCol M u) ≤
      κ ^ 2 * gramDet (T * snocCol M u) * gramDet M := by
  rcases (gramDet_nonneg (T * M)).lt_or_eq with hTM | hTM
  · obtain ⟨c, hc⟩ := exists_orth_residual (T * M) hTM (T *ᵥ u)
    set r := u - M *ᵥ c with hr
    have hTr : T *ᵥ r = T *ᵥ u - (T * M) *ᵥ c := by
      rw [hr, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    have e1 : gramDet (T * snocCol M u) = gramDet (T * M) * ((T *ᵥ r) ⬝ᵥ (T *ᵥ r)) := by
      rw [mul_snocCol, ← gramDet_snocCol_sub (T * M) (T *ᵥ u) c, ← hTr,
        gramDet_snocCol_of_orth _ _ (by rw [hTr]; exact hc)]
    have e2 : gramDet (snocCol M u) ≤ gramDet M * (r ⬝ᵥ r) := by
      rw [← gramDet_snocCol_sub M u c]
      exact gramDet_snocCol_le M r
    have e3 : r ⬝ᵥ r ≤ κ ^ 2 * ((T *ᵥ r) ⬝ᵥ (T *ᵥ r)) := by
      rw [← eucl_sq, ← eucl_sq]
      have h := hT r
      have h0 := eucl_nonneg r
      calc eucl r ^ 2 ≤ (κ * eucl (T *ᵥ r)) ^ 2 := pow_le_pow_left₀ h0 h 2
        _ = κ ^ 2 * eucl (T *ᵥ r) ^ 2 := by ring
    have hM0 := gramDet_nonneg M
    calc gramDet (T * M) * gramDet (snocCol M u)
        ≤ gramDet (T * M) * (gramDet M * (r ⬝ᵥ r)) := mul_le_mul_of_nonneg_left e2 hTM.le
      _ ≤ gramDet (T * M) * (gramDet M * (κ ^ 2 * ((T *ᵥ r) ⬝ᵥ (T *ᵥ r)))) := by gcongr
      _ = κ ^ 2 * gramDet (T * snocCol M u) * gramDet M := by rw [e1]; ring
  · rw [← hTM, zero_mul]
    have := gramDet_nonneg (T * snocCol M u)
    have := gramDet_nonneg M
    positivity

/-- **The first-interval loss exponent is `1`** (Lemma 11.5): with
`Jac(A'|_{P₊ + K₀}) ≥ c₁ e^{(Λ_n - 2ε) m}` and `‖(A')⁻¹‖_J ≤ C e^{(1 + ε) m}`, every frame obtained
by adjoining one direction to `P₊ + K₀` grows in volume at least by
`(c₁ / C) e^{(Λ_n - 1 - 3ε) m}` (stated for squared volumes).  "Thus the first-interval loss
exponent is `1` in place of `γ`, with arbitrarily small slack."

Hypotheses: `hjac` (Section 6 absolute bound with the lift estimate of Proposition 5.3 and the
component with all `n` absolute slots, (G) for the `J` norm), `hinv` (G, the explicit bound (5.x)
`eq:shear` at the two endpoints and the systole moment there). -/
theorem first_interval_loss_one (T : Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin i) ℝ)
    (u : Fin d → ℝ) {Λ ε c₁ C κ m : ℝ} (hM : 0 < gramDet M) (hC : 0 < C)
    (hjac : c₁ * Real.exp (2 * ((Λ - 2 * ε) * m)) * gramDet M ≤ gramDet (T * M))
    (hT : ∀ x, eucl x ≤ κ * eucl (T *ᵥ x)) (hκ0 : 0 ≤ κ)
    (hinv : κ ≤ C * Real.exp ((1 + ε) * m)) :
    c₁ / C ^ 2 * Real.exp (2 * ((Λ - 1 - 3 * ε) * m)) * gramDet (snocCol M u) ≤
      gramDet (T * snocCol M u) := by
  have h := gramDet_snocCol_ratio_ge T M u hT
  have hS := gramDet_nonneg (snocCol M u)
  have hTS := gramDet_nonneg (T * snocCol M u)
  have hκ2 : κ ^ 2 ≤ C ^ 2 * Real.exp (2 * ((1 + ε) * m)) := by
    have := pow_le_pow_left₀ hκ0 hinv 2
    calc κ ^ 2 ≤ (C * Real.exp ((1 + ε) * m)) ^ 2 := this
      _ = C ^ 2 * Real.exp (2 * ((1 + ε) * m)) := by
          rw [mul_pow, ← Real.exp_natCast_mul]
          push_cast
          ring_nf
  -- `c₁ e^{2(Λ - 2ε)m} vol([M|u])² ≤ κ² vol(T[M|u])²`
  have h1 : c₁ * Real.exp (2 * ((Λ - 2 * ε) * m)) * gramDet (snocCol M u) ≤
      κ ^ 2 * gramDet (T * snocCol M u) := by
    have h2 : c₁ * Real.exp (2 * ((Λ - 2 * ε) * m)) * gramDet M * gramDet (snocCol M u) ≤
        κ ^ 2 * gramDet (T * snocCol M u) * gramDet M :=
      le_trans (mul_le_mul_of_nonneg_right hjac hS) h
    have h3 : (c₁ * Real.exp (2 * ((Λ - 2 * ε) * m)) * gramDet (snocCol M u)) * gramDet M ≤
        (κ ^ 2 * gramDet (T * snocCol M u)) * gramDet M := by linarith
    exact le_of_mul_le_mul_right h3 hM
  have h4 : c₁ * Real.exp (2 * ((Λ - 2 * ε) * m)) * gramDet (snocCol M u) ≤
      C ^ 2 * Real.exp (2 * ((1 + ε) * m)) * gramDet (T * snocCol M u) :=
    h1.trans (mul_le_mul_of_nonneg_right hκ2 hTS)
  have hC2 : 0 < C ^ 2 * Real.exp (2 * ((1 + ε) * m)) := by positivity
  have e : c₁ / C ^ 2 * Real.exp (2 * ((Λ - 1 - 3 * ε) * m)) * gramDet (snocCol M u) =
      (c₁ * Real.exp (2 * ((Λ - 2 * ε) * m)) * gramDet (snocCol M u)) /
        (C ^ 2 * Real.exp (2 * ((1 + ε) * m))) := by
    have hexp : Real.exp (2 * ((Λ - 2 * ε) * m)) =
        Real.exp (2 * ((Λ - 1 - 3 * ε) * m)) * Real.exp (2 * ((1 + ε) * m)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hexp]
    field_simp
  rw [e, div_le_iff₀ hC2]
  linarith

end RelDirections

end RationalBilliards
