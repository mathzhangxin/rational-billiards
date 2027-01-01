/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.PythagorasAndDisplacement

/-!
# Lemma 8.3 of the paper in the case `S ≠ K`

Lemma 8.3 for `S ≠ K`, where `k = 2n - ℓ`, `ℓ < n`: for unit inputs `b_j ‖P_Y T‖ ≪ 1` (`rel_PYT`),
and the operator `b_j T` modulo `T D` has image in the terminal lifted next line up to `o(1)`, with
zero limiting `Q` component (`rel_lifted_line`), at a fixed time and with explicit constants.
-/

open Matrix Filter Topology

namespace RationalBilliards

open MixedCase

variable {d i : ℕ}

/-- **The induced operator modulo the lifted plane** (proof of Lemma 8.3, `S ≠ K`).
`F` is an orthonormal frame of `Ê_{ℓ+1}` (`i = ℓ + 1` columns) contained in `W = π⁻¹B`.  If
`‖∧^{i+1}(T|_W)‖ ≤ N` (`hwedge`) and `Jac(T|_{Ê_{ℓ+1}}) ≥ J > 0` (`hjac`), then every `b ∈ W`
splits as `T b = T (F a) + r` with `J ‖r‖ ≤ N ‖b‖`.
Paper: "The induced operator on the preimage of `B` modulo `Ê_{ℓ+1}` has norm bounded by
`‖∧^{ℓ+2}T|_{∧^{ℓ+2}π⁻¹B}‖ / Jac(T|_{Ê_{ℓ+1}})`.  Indeed, wedge a unit perpendicular with a unit
volume basis of the lifted plane". -/
theorem exists_residual_le (T : Matrix (Fin d) (Fin d) ℝ) (F : Matrix (Fin d) (Fin i) ℝ)
    (hF : F.transpose * F = 1) (W : Submodule ℝ (Fin d → ℝ)) (hFW : ∀ a, F *ᵥ a ∈ W)
    {N J : ℝ} (hN : 0 ≤ N) (hJ : 0 < J)
    (hwedge : ∀ G : Matrix (Fin d) (Fin (i + 1)) ℝ, (∀ a, G *ᵥ a ∈ W) →
      gramDet (T * G) ≤ N ^ 2 * gramDet G)
    (hjac : J ^ 2 ≤ gramDet (T * F)) :
    ∀ b ∈ W, ∃ a : Fin i → ℝ, J * eucl (T *ᵥ b - T *ᵥ (F *ᵥ a)) ≤ N * eucl b := by
  intro b hb
  obtain ⟨h0, hle⟩ := orth_split hF b
  set b' := b - F *ᵥ (F.transpose *ᵥ b) with hb'
  have hb'W : b' ∈ W := W.sub_mem hb (hFW _)
  have hGW : ∀ a, snocCol F b' *ᵥ a ∈ W := by
    intro a
    have : snocCol F b' *ᵥ a = F *ᵥ (fun k => a k.castSucc) + a (Fin.last i) • b' := by
      ext x
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm]
    rw [this]
    exact W.add_mem (hFW _) (W.smul_mem _ hb'W)
  have hFdet : gramDet F = 1 := by simp [gramDet, hF]
  have hG := hwedge _ hGW
  rw [gramDet_snocCol_of_orth F b' h0, hFdet, one_mul, mul_snocCol] at hG
  have hMpos : 0 < gramDet (T * F) := lt_of_lt_of_le (pow_pos hJ 2) hjac
  obtain ⟨c', hc'⟩ := exists_orth_residual (T * F) hMpos (T *ᵥ b')
  set r := T *ᵥ b' - (T * F) *ᵥ c' with hr
  rw [← gramDet_snocCol_sub (T * F) (T *ᵥ b') c', gramDet_snocCol_of_orth _ _ hc'] at hG
  refine ⟨F.transpose *ᵥ b + c', ?_⟩
  have hres : T *ᵥ b - T *ᵥ (F *ᵥ (F.transpose *ᵥ b + c')) = r := by
    rw [hr, hb', Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_add,
      ← Matrix.mulVec_mulVec c' T F]
    abel
  rw [hres]
  have hr0 := dotProduct_self_nonneg' r
  have h2 : J ^ 2 * (r ⬝ᵥ r) ≤ N ^ 2 * (b ⬝ᵥ b) :=
    (mul_le_mul_of_nonneg_right hjac hr0).trans
      (hG.trans (mul_le_mul_of_nonneg_left hle (sq_nonneg N)))
  have hsq : (J * eucl r) ^ 2 ≤ (N * eucl b) ^ 2 := by
    rw [mul_pow, mul_pow, eucl_sq, eucl_sq]
    exact h2
  exact (pow_le_pow_iff_left₀ (mul_nonneg hJ.le (eucl_nonneg _))
    (mul_nonneg hN (eucl_nonneg _)) two_ne_zero).1 hsq

/-- the form is additive and homogeneous in the first slot: differences -/
private lemma form_sub_left (Jm : Matrix (Fin d) (Fin d) ℝ) (u u' v : Fin d → ℝ) :
    form Jm (u - u') v = form Jm u v - form Jm u' v := by
  simp [form, sub_dotProduct]

/-- The common decomposition used by `rel_PYT` and `rel_lifted_line`: for `b ∈ W`,
`T b = T e + t T p̂ + r` with `e ∈ Ê_ℓ`, `J ‖r‖ ≤ N ‖b‖` and `|t| ≤ C_g ‖b‖ + C_f ‖r‖`. -/
private lemma decomp (T Jm : Matrix (Fin d) (Fin d) ℝ) (hT : T.transpose * Jm * T = Jm)
    (Eh W : Submodule ℝ (Fin d → ℝ)) (ph g : Fin d → ℝ)
    (hgE : ∀ v ∈ Eh, form Jm v g = 0) (hgp : form Jm ph g = 1)
    (F : Matrix (Fin d) (Fin i) ℝ) (hF : F.transpose * F = 1)
    (hFE : ∀ a, ∃ e ∈ Eh, ∃ t : ℝ, F *ᵥ a = e + t • ph) (hFW : ∀ a, F *ᵥ a ∈ W)
    {Cg Cf N J : ℝ} (hN : 0 ≤ N) (hJ : 0 < J)
    (hg : ∀ v, |form Jm v g| ≤ Cg * eucl v) (hf : ∀ v, |form Jm v (T *ᵥ g)| ≤ Cf * eucl v)
    (hwedge : ∀ G : Matrix (Fin d) (Fin (i + 1)) ℝ, (∀ a, G *ᵥ a ∈ W) →
      gramDet (T * G) ≤ N ^ 2 * gramDet G)
    (hjac : J ^ 2 ≤ gramDet (T * F)) (b : Fin d → ℝ) (hb : b ∈ W) :
    ∃ e ∈ Eh, ∃ t : ℝ, ∃ r : Fin d → ℝ,
      T *ᵥ b = T *ᵥ e + t • (T *ᵥ ph) + r ∧ J * eucl r ≤ N * eucl b ∧
        |t| ≤ Cg * eucl b + Cf * eucl r := by
  obtain ⟨a, ha⟩ := exists_residual_le T F hF W hFW hN hJ hwedge hjac b hb
  obtain ⟨e, he, t, hFa⟩ := hFE a
  set r := T *ᵥ b - T *ᵥ (F *ᵥ a) with hr
  refine ⟨e, he, t, r, ?_, ha, ?_⟩
  · rw [hr, hFa, Matrix.mulVec_add, Matrix.mulVec_smul]
    abel
  · -- the coefficient is a pairing: `t = Ω(F a, g) = Ω(T F a, T g) = Ω(b, g) - Ω(r, T g)`
    have ht : t = form Jm b g - form Jm r (T *ᵥ g) := by
      have h1 : form Jm (F *ᵥ a) g = t := by
        rw [hFa, form_add_left, form_smul_left, hgE e he, hgp]
        ring
      have h2 : form Jm (T *ᵥ (F *ᵥ a)) (T *ᵥ g) = form Jm (F *ᵥ a) g := form_mulVec Jm T hT _ _
      have h3 : T *ᵥ (F *ᵥ a) = T *ᵥ b - r := by rw [hr]; abel
      rw [← h1, ← h2, h3, form_sub_left, form_mulVec Jm T hT]
    rw [ht]
    refine (abs_sub _ _).trans (add_le_add (hg b) (hf r))

/-- **Lemma 8.3, case `S ≠ K`, at fixed time** (the estimate `b_j ‖P_Y T‖ ≪ 1`).

`V = ℝ^d`, `Ω(u, v) = u ⬝ J v`, transport `T`, projection `P = P_Y`; `D` the source plane
`span(x, y, Ê_ℓ, S)`, `Eh = Ê_ℓ`, `W = π⁻¹B`, `F` an orthonormal frame of `Ê_{ℓ+1}`, `p̂` the
source vector whose transport is the bounded terminal generator `ê_Y = T p̂` of the lifted next
line `Ê_{ℓ+1,Y}/Ê_{ℓ,Y}`, `g = T⁻¹ f_Y` the pullback of the terminal representative `f_Y` of
`F_Y/G_Y`, and `bj = b_j`.

Hypotheses:
* `hT` (G): the transport preserves `Ω` (Section 2, the cocycle).
* `hEh`, `hx`, `hy` (D): `D = span(x, y, Ê_ℓ, S)` (`eq:WDP`) contains the rows and `Ê_ℓ`.
* `hPker` (D): "Choose a projection `P_Y` on `V` with kernel `T D`".
* `hP` (G): "The projection is uniformly bounded, by transversality on the retained patches."
* `hgE` (D): `Ê_ℓ` pairs trivially with `F ∋ g` (`E_ℓ = F^⊥` for `F = F_{2n-ℓ}`).
* `hgp` (D + G): normalization of the pairing of the two quotient lines, `Ω(ê_Y, f_Y) = 1`
  ("the dual line of `F/G` is `E_{ℓ+1}/E_ℓ`, by symplecticity"; "The pairing on the two quotient
  lines is perfect", `eq:quotient`).
* `hF`, `hFE`, `hFW` (D): `F` orthonormal frame of `Ê_{ℓ+1} = Ê_ℓ + ℝ p̂`, inside `π⁻¹B`.
* `hph` (G): "a bounded terminal representative": `‖T p̂‖ = ‖ê_Y‖ ≤ C_e` on compact flags.
* `hf` (G): the terminal representative `f_Y = T g` is bounded ("bounded terminal representative
  of `F_Y/G_Y`"), in pairing form `|Ω(v, T g)| ≤ C_f ‖v‖`.
* `hg` ((5.8) of Cor. 5.9): `|Ω(v, g)| ≤ C_g ‖v‖`, where `b_j C_g ≪ 1` is
  "`b_j ‖Ta⁻¹|_{F_Y}‖ ≪ 1`"; the conclusion keeps the product `bj * Cg` explicit.
* `hsplit` (G): splitting off the tautological components, `w = s x + t y + b`, `b ∈ π⁻¹B`,
  with bounded norm ("Remove the tautological components, which are killed").
* `hwedge`, `hjac` (D): `‖∧^{ℓ+2}(T|_{π⁻¹B})‖ ≤ N`, `Jac(T|_{Ê_{ℓ+1}}) ≥ J`.

Conclusion: `b_j ‖P_Y T w‖ ≤ C_P C_s (C_e (b_j C_g) + (C_e C_f + 1) (b_j N / J)) ‖w‖`. -/
theorem rel_PYT (T Jm P : Matrix (Fin d) (Fin d) ℝ) (hT : T.transpose * Jm * T = Jm)
    (D Eh W : Submodule ℝ (Fin d → ℝ)) (x y ph g : Fin d → ℝ)
    (hEh : Eh ≤ D) (hx : x ∈ D) (hy : y ∈ D)
    (hPker : ∀ v ∈ D, P *ᵥ (T *ᵥ v) = 0)
    (hgE : ∀ v ∈ Eh, form Jm v g = 0) (hgp : form Jm ph g = 1)
    (F : Matrix (Fin d) (Fin i) ℝ) (hF : F.transpose * F = 1)
    (hFE : ∀ a, ∃ e ∈ Eh, ∃ t : ℝ, F *ᵥ a = e + t • ph) (hFW : ∀ a, F *ᵥ a ∈ W)
    {CP Cg Cf Ce Cs N J bj : ℝ} (hCP : 0 ≤ CP) (hCg : 0 ≤ Cg) (hCf : 0 ≤ Cf) (hCe : 0 ≤ Ce)
    (hN : 0 ≤ N) (hJ : 0 < J) (hbj : 0 ≤ bj)
    (hP : ∀ v, eucl (P *ᵥ v) ≤ CP * eucl v) (hph : eucl (T *ᵥ ph) ≤ Ce)
    (hg : ∀ v, |form Jm v g| ≤ Cg * eucl v) (hf : ∀ v, |form Jm v (T *ᵥ g)| ≤ Cf * eucl v)
    (hsplit : ∀ w, ∃ s t : ℝ, ∃ b ∈ W, w = s • x + t • y + b ∧ eucl b ≤ Cs * eucl w)
    (hwedge : ∀ G : Matrix (Fin d) (Fin (i + 1)) ℝ, (∀ a, G *ᵥ a ∈ W) →
      gramDet (T * G) ≤ N ^ 2 * gramDet G)
    (hjac : J ^ 2 ≤ gramDet (T * F)) (w : Fin d → ℝ) :
    bj * eucl (P *ᵥ (T *ᵥ w)) ≤
      CP * Cs * (Ce * (bj * Cg) + (Ce * Cf + 1) * (bj * N / J)) * eucl w := by
  obtain ⟨s, t', b, hb, hw, hbw⟩ := hsplit w
  obtain ⟨e, he, t, r, hTb, hr, ht⟩ :=
    decomp T Jm hT Eh W ph g hgE hgp F hF hFE hFW hN hJ hg hf hwedge hjac b hb
  -- `P_Y T w = t P_Y ê_Y + P_Y r`
  have hPw : P *ᵥ (T *ᵥ w) = t • (P *ᵥ (T *ᵥ ph)) + P *ᵥ r := by
    have h1 : T *ᵥ w = T *ᵥ (s • x + t' • y + e) + t • (T *ᵥ ph) + r := by
      rw [hw, Matrix.mulVec_add, hTb]
      simp only [Matrix.mulVec_add]
      abel
    have h2 : s • x + t' • y + e ∈ D :=
      D.add_mem (D.add_mem (D.smul_mem _ hx) (D.smul_mem _ hy)) (hEh he)
    rw [h1, Matrix.mulVec_add, Matrix.mulVec_add, hPker _ h2, Matrix.mulVec_smul, zero_add]
  have hbound : eucl (P *ᵥ (T *ᵥ w)) ≤ CP * (Ce * |t| + eucl r) := by
    rw [hPw]
    refine (eucl_add_le _ _).trans ?_
    rw [eucl_smul]
    have h1 := hP (T *ᵥ ph)
    have h2 := hP r
    have h3 : |t| * eucl (P *ᵥ (T *ᵥ ph)) ≤ |t| * (CP * Ce) :=
      mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hph hCP)) (abs_nonneg t)
    nlinarith
  -- `J ‖r‖ ≤ N ‖b‖` and `‖b‖ ≤ C_s ‖w‖`
  have hr' : eucl r ≤ N / J * eucl b := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hJ]
    linarith
  have hb0 := eucl_nonneg b
  have hr0 := eucl_nonneg r
  have hw0 := eucl_nonneg w
  have hNJ : 0 ≤ N / J := div_nonneg hN hJ.le
  -- `b_j |t| ≤ (b_j C_g + C_f b_j N/J) ‖b‖`, `b_j ‖r‖ ≤ (b_j N / J) ‖b‖`
  have hX : bj * (Ce * |t| + eucl r) ≤
      (Ce * (bj * Cg) + (Ce * Cf + 1) * (bj * N / J)) * eucl b := by
    have h1 : bj * |t| ≤ bj * Cg * eucl b + Cf * (bj * N / J) * eucl b := by
      have := mul_le_mul_of_nonneg_left ht hbj
      have h4 : bj * (Cf * eucl r) ≤ bj * (Cf * (N / J * eucl b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr' hCf) hbj
      have h5 : bj * (Cf * (N / J * eucl b)) = Cf * (bj * N / J) * eucl b := by ring
      nlinarith
    have h2 : bj * eucl r ≤ bj * N / J * eucl b := by
      have := mul_le_mul_of_nonneg_left hr' hbj
      calc bj * eucl r ≤ bj * (N / J * eucl b) := this
        _ = bj * N / J * eucl b := by ring
    have h3 := mul_le_mul_of_nonneg_left h1 hCe
    nlinarith
  have hK : 0 ≤ Ce * (bj * Cg) + (Ce * Cf + 1) * (bj * N / J) := by
    have := mul_nonneg hbj hCg
    have := mul_nonneg hCe hCf
    positivity
  calc bj * eucl (P *ᵥ (T *ᵥ w)) ≤ bj * (CP * (Ce * |t| + eucl r)) :=
        mul_le_mul_of_nonneg_left hbound hbj
    _ = CP * (bj * (Ce * |t| + eucl r)) := by ring
    _ ≤ CP * ((Ce * (bj * Cg) + (Ce * Cf + 1) * (bj * N / J)) * eucl b) :=
        mul_le_mul_of_nonneg_left hX hCP
    _ ≤ CP * ((Ce * (bj * Cg) + (Ce * Cf + 1) * (bj * N / J)) * (Cs * eucl w)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbw hK) hCP
    _ = CP * Cs * (Ce * (bj * Cg) + (Ce * Cf + 1) * (bj * N / J)) * eucl w := by ring

/-- **Lemma 8.3, the "Moreover" clause (case `S ≠ K`), at fixed time.**  The operator `b_j T`
modulo `T D` has image in the terminal lifted next line `ℝ ê_Y`, `ê_Y = T p̂`, up to an error
`ρ` with `J ‖ρ‖ ≤ b_j N C_s ‖w‖`; the coefficient `c` on the line has
`J |c| ≤ (J (b_j C_g) + C_f b_j N) C_s ‖w‖` (bounded by (5.8)).
Paper: "Moreover, when `S ≠ K`, the operator `b_j T` modulo `T D` has image in the terminal lifted
next line up to `o(1)`".  Hypotheses as in `rel_PYT` (the projection is not needed). -/
theorem rel_lifted_line (T Jm : Matrix (Fin d) (Fin d) ℝ) (hT : T.transpose * Jm * T = Jm)
    (D Eh W : Submodule ℝ (Fin d → ℝ)) (x y ph g : Fin d → ℝ)
    (hEh : Eh ≤ D) (hx : x ∈ D) (hy : y ∈ D)
    (hgE : ∀ v ∈ Eh, form Jm v g = 0) (hgp : form Jm ph g = 1)
    (F : Matrix (Fin d) (Fin i) ℝ) (hF : F.transpose * F = 1)
    (hFE : ∀ a, ∃ e ∈ Eh, ∃ t : ℝ, F *ᵥ a = e + t • ph) (hFW : ∀ a, F *ᵥ a ∈ W)
    {Cg Cf Cs N J bj : ℝ} (hCg : 0 ≤ Cg) (hCf : 0 ≤ Cf) (hN : 0 ≤ N) (hJ : 0 < J)
    (hbj : 0 ≤ bj)
    (hg : ∀ v, |form Jm v g| ≤ Cg * eucl v) (hf : ∀ v, |form Jm v (T *ᵥ g)| ≤ Cf * eucl v)
    (hsplit : ∀ w, ∃ s t : ℝ, ∃ b ∈ W, w = s • x + t • y + b ∧ eucl b ≤ Cs * eucl w)
    (hwedge : ∀ G : Matrix (Fin d) (Fin (i + 1)) ℝ, (∀ a, G *ᵥ a ∈ W) →
      gramDet (T * G) ≤ N ^ 2 * gramDet G)
    (hjac : J ^ 2 ≤ gramDet (T * F)) (w : Fin d → ℝ) :
    ∃ u ∈ D, ∃ c : ℝ,
      J * eucl (bj • (T *ᵥ w) - c • (T *ᵥ ph) - T *ᵥ u) ≤ bj * N * Cs * eucl w ∧
        J * |c| ≤ (J * (bj * Cg) + Cf * (bj * N)) * Cs * eucl w := by
  obtain ⟨s, t', b, hb, hw, hbw⟩ := hsplit w
  obtain ⟨e, he, t, r, hTb, hr, ht⟩ :=
    decomp T Jm hT Eh W ph g hgE hgp F hF hFE hFW hN hJ hg hf hwedge hjac b hb
  have hu : bj • (s • x + t' • y + e) ∈ D :=
    D.smul_mem _ (D.add_mem (D.add_mem (D.smul_mem _ hx) (D.smul_mem _ hy)) (hEh he))
  refine ⟨_, hu, bj * t, ?_, ?_⟩
  · have hres : bj • (T *ᵥ w) - (bj * t) • (T *ᵥ ph) - T *ᵥ (bj • (s • x + t' • y + e)) =
        bj • r := by
      rw [hw, Matrix.mulVec_add, hTb]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_smul]
      module
    rw [hres, eucl_smul, abs_of_nonneg hbj]
    have h1 : J * (bj * eucl r) = bj * (J * eucl r) := by ring
    rw [h1]
    calc bj * (J * eucl r) ≤ bj * (N * eucl b) := mul_le_mul_of_nonneg_left hr hbj
      _ ≤ bj * (N * (Cs * eucl w)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbw hN) hbj
      _ = bj * N * Cs * eucl w := by ring
  · rw [abs_mul, abs_of_nonneg hbj]
    have hb0 := eucl_nonneg b
    have hr0 := eucl_nonneg r
    have h1 : J * (bj * |t|) ≤ bj * (J * Cg * eucl b + Cf * (J * eucl r)) := by
      have := mul_le_mul_of_nonneg_left ht (mul_nonneg hJ.le hbj)
      nlinarith
    have h2 : bj * (J * Cg * eucl b + Cf * (J * eucl r)) ≤
        (J * (bj * Cg) + Cf * (bj * N)) * eucl b := by
      have := mul_le_mul_of_nonneg_left hr (mul_nonneg hbj hCf)
      nlinarith
    have hK : 0 ≤ J * (bj * Cg) + Cf * (bj * N) := by
      have := mul_nonneg hJ.le (mul_nonneg hbj hCg)
      have := mul_nonneg hCf (mul_nonneg hbj hN)
      linarith
    calc J * (bj * |t|) ≤ (J * (bj * Cg) + Cf * (bj * N)) * eucl b := h1.trans h2
      _ ≤ (J * (bj * Cg) + Cf * (bj * N)) * (Cs * eucl w) :=
          mul_le_mul_of_nonneg_left hbw hK
      _ = (J * (bj * Cg) + Cf * (bj * N)) * Cs * eucl w := by ring

end RationalBilliards
