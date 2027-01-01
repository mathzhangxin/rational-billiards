/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec10_Lemma101
import RationalBilliards.Sec10_Mixed.BackwardEstimate

/-!
# The displacement (10.3) for the points of a stratum

`Setting.eq_10_3` (tex 4250–4267): the correction `v₀ = R_T h₀ π_D (x + v₀)` of Section 10.3 exists,
is `o(1)`, puts `x + v₀` in the partner plane, and `d⁻¹ T v₀ = -z₀ Ω(H₀ x, q_j) + Δ₀ x + o(1)`,
with an exponential rate outside an event of exponentially small mass.  Lemma 10.1 and the backward
estimate are inserted.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle MixedCase
open FlatGr StageRelV7 Pencils115 StageMixedV6

section Coord

variable {d r : ℕ}

/-- (D) the coordinates of `V` at a center: `𝓑 = B ⊕ K`, then the coefficients of the two rows
`x`, `y` -/
abbrev VC (d r : ℕ) := En (d + r + 2)

/-- (D) the `𝓑`-part of a vector of `V` -/
def bPart : VC d r →ₗ[ℝ] (Fin (d + r) → ℝ) where
  toFun v := fun i => v (Fin.castAdd 2 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- (D) the coefficients `(s, t)` of `x`, `y` in a vector `s x + t y + b` of `V` -/
def tPart : VC d r →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := fun i => v (Fin.natAdd (d + r) i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- (D) the vector `s₀ x + s₁ y + b` of `V` -/
def mkV : ((Fin (d + r) → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] VC d r where
  toFun p := WithLp.toLp 2 (Fin.append p.1 p.2)
  map_add' p q := by
    ext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp
  map_smul' c p := by
    ext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp

@[simp] lemma bPart_mkV (p : (Fin (d + r) → ℝ) × (Fin 2 → ℝ)) : bPart (mkV p) = p.1 := by
  funext i; exact Fin.append_left p.1 p.2 i

@[simp] lemma tPart_mkV (p : (Fin (d + r) → ℝ) × (Fin 2 → ℝ)) : tPart (mkV p) = p.2 := by
  funext i; exact Fin.append_right p.1 p.2 i

lemma mkV_parts (v : VC d r) : mkV (bPart v, tPart v) = v := by
  ext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · exact Fin.append_left (bPart v) (tPart v) a
  · exact Fin.append_right (bPart v) (tPart v) a

lemma norm_mkV_sq (p : (Fin (d + r) → ℝ) × (Fin 2 → ℝ)) :
    ‖mkV p‖ ^ 2 = eucl p.1 ^ 2 + eucl p.2 ^ 2 := by
  have h : ‖mkV p‖ = eucl (Fin.append p.1 p.2) := (eucl_eq_norm _).symm
  rw [h, eucl_sq, eucl_sq, eucl_sq]
  simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma norm_mkV_zero (b : Fin (d + r) → ℝ) : ‖mkV (b, 0)‖ = eucl b := by
  have h := norm_mkV_sq (b, (0 : Fin 2 → ℝ))
  have h0 : eucl (0 : Fin 2 → ℝ) = 0 := by simp [eucl]
  simp only [h0] at h
  rw [zero_pow two_ne_zero, add_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (eucl_nonneg _)).1 h

lemma eucl_bPart_le (v : VC d r) : eucl (bPart v) ≤ ‖v‖ := by
  have h := norm_mkV_sq (bPart v, tPart v)
  rw [mkV_parts] at h
  refine le_of_sq_le_sq ?_ (norm_nonneg v)
  rw [h]; exact le_add_of_nonneg_right (sq_nonneg _)

/-- (D) the transport `T` on `V`: the matrix `X` on `𝓑`, and `x ↦ s X`, `y ↦ s⁻¹ Y₂` on the rows
(`s = d = e^{-j}` for `T = A(a_j, Z)`: `T x = d X`, `T y = d⁻¹ Y₂`) -/
noncomputable def trV (X : Matrix (Fin (d + r)) (Fin (d + r)) ℝ) (s : ℝ) : VC d r →L[ℝ] VC d r :=
  LinearMap.toContinuousLinearMap (mkV ∘ₗ (LinearMap.prod (X.mulVecLin ∘ₗ bPart)
    ((Matrix.diagonal ![s, s⁻¹]).mulVecLin ∘ₗ tPart)))

lemma trV_apply (X : Matrix (Fin (d + r)) (Fin (d + r)) ℝ) (s : ℝ) (v : VC d r) :
    trV X s v = mkV (X *ᵥ bPart v, Matrix.diagonal ![s, s⁻¹] *ᵥ tPart v) := rfl

lemma trV_trV {X Y : Matrix (Fin (d + r)) (Fin (d + r)) ℝ} (h : X * Y = 1) {s : ℝ} (hs : s ≠ 0)
    (v : VC d r) : trV X s (trV Y s⁻¹ v) = v := by
  rw [trV_apply, trV_apply, bPart_mkV, tPart_mkV, Matrix.mulVec_mulVec, h, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, Matrix.diagonal_mul_diagonal]
  have e : (fun i => (![s, s⁻¹] : Fin 2 → ℝ) i * (![s⁻¹, s⁻¹⁻¹] : Fin 2 → ℝ) i) = fun _ => 1 := by
    funext i; fin_cases i <;> simp [hs]
  rw [e, Matrix.diagonal_one, Matrix.one_mulVec, mkV_parts]

/-- (D) the intersection form of `V`: the form `J` of `B` on the parts in `B`, `Ω(x, y) = 1`, and
`K` is the radical -/
noncomputable def omV (J : Matrix (Fin d) (Fin d) ℝ) : VC d r →L[ℝ] VC d r →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap : (VC d r →ₗ[ℝ] ℝ) ≃ₗ[ℝ]
    (VC d r →L[ℝ] ℝ)).toLinearMap ∘ₗ LinearMap.mk₂ ℝ
      (fun v w : VC d r => Sat9Rel.bP (bPart v) ⬝ᵥ (J *ᵥ Sat9Rel.bP (bPart w)) +
        (tPart v 0 * tPart w 1 - tPart v 1 * tPart w 0))
      (fun a b c => by simp only [map_add, add_dotProduct, Pi.add_apply]; ring)
      (fun t a b => by
        simp only [map_smul, smul_dotProduct, Pi.smul_apply, smul_eq_mul]; ring)
      (fun a b c => by
        simp only [map_add, Matrix.mulVec_add, dotProduct_add, Pi.add_apply]; ring)
      (fun t a b => by
        simp only [map_smul, Matrix.mulVec_smul, dotProduct_smul, Pi.smul_apply, smul_eq_mul]
        ring))

lemma omV_apply (J : Matrix (Fin d) (Fin d) ℝ) (v w : VC d r) :
    omV J v w = Sat9Rel.bP (bPart v) ⬝ᵥ (J *ᵥ Sat9Rel.bP (bPart w)) +
      (tPart v 0 * tPart w 1 - tPart v 1 * tPart w 0) := rfl

end Coord

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- (D) the coordinates of `V` at a center -/
abbrev Vc := VC (S.I.G.V.N - 2) S.I.G.V.r

/-- (D) `T = A(a_j, Z)` on `V`: the relative cocycle on `𝓑`, and `T x = d X`, `T y = d⁻¹ Y₂`,
`d = e^{-j}` -/
noncomputable def Tj (j : ℕ) (Z : unitAreaLocus S.P.A) : S.Vc →L[ℝ] S.Vc :=
  trV (S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) Z) (Real.exp (-(j : ℝ)))

/-- (D) `T⁻¹ = A(a_{-j}, Y)` on `V` -/
noncomputable def Tinv (j : ℕ) (Y : unitAreaLocus S.P.A) : S.Vc →L[ℝ] S.Vc :=
  trV (S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Y) (Real.exp (-(j : ℝ)))⁻¹

/-- (D) the intersection form on `V` -/
noncomputable abbrev Om : S.Vc →L[ℝ] S.Vc →L[ℝ] ℝ := omV S.I.G.V.Jb

/-- (D) the second row `y` (or `Y₂`) in the coordinates of `V` -/
noncomputable def rowY : S.Vc := mkV (0, ![0, 1])

/-- (D) **the data of Section 10.3 at one row** (tex 4189–4262), at the terminal point `Y` and the
earlier point `Z = a_{-j} Y`, with all bounds given by `M`.

* `Dt` is the enlarged plane `D̃ = span(x, y, Ê_ℓ, S, v̂ + z₀)`: it contains the rows, `Ê_ℓ(Z)` and
  `α p̂ + z₀`; `z₀ ∈ K`;
* `P = P_Y` is a projection with kernel `T D̃`, with image in `Y₂^⊥`, that fixes `z₀` and the values
  of `Δ₀`, which are in `K` (in `Q'`);
* `πD` is the projection to `D̃` along the complement `Nc`; the graph map `h₀ = H + Δ`,
  `H = d α H₀`, `Δ = d Δ₀`, maps `D̃` to `Nc`;
* `p̂ ∈ Ê_{ℓ+1}(Z)`, `α T p̂ = v̂` modulo `Ê_ℓ(Y)`; `u ∈ F_Y \ G_Y`; `q = q_j` is the pulled-back
  representative of `F/G`, `T_a q ∈ ℝ u`, normalized by `Ω(p, q_j) = 1`;
* the bounds of the truncations, as in `lemma_10_1`. -/
structure CorrData (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) (l : ℕ) (M : ℝ) (j : ℕ)
    (Y : unitAreaLocus S.P.A) (P πD H₀ Δ₀ : S.Vc →L[ℝ] S.Vc) (Dt Nc : Submodule ℝ S.Vc)
    (z₀ : Fin (S.I.G.V.N - 2 + S.I.G.V.r) → ℝ) (q : Fin (S.I.G.V.N - 2) → ℝ) (α : ℝ) : Prop where
  rows : ∀ s : Fin 2 → ℝ, mkV (0, s) ∈ Dt
  flag : ∀ v ∈ colSpan (S.Hk Fl l (SL2.aSL (-(j : ℝ)) • Y)), mkV (v, 0) ∈ Dt
  hz : z₀ ∈ RelPins.Kspace (S.I.G.V.N - 2) S.I.G.V.r
  hα : α ≠ 0
  proj : ∀ v, P (P v) = P v
  ker : ∀ v, P (S.Tj j (SL2.aSL (-(j : ℝ)) • Y) v) = 0 ↔ v ∈ Dt
  perp : ∀ v, S.Om (P v) S.rowY = 0
  fixz : P (mkV (z₀, 0)) = mkV (z₀, 0)
  dval : ∀ v, ∃ k ∈ RelPins.Kspace (S.I.G.V.N - 2) S.I.G.V.r, Δ₀ v = mkV (k, 0) ∧ P (Δ₀ v) = Δ₀ v
  projD : ∀ v ∈ Dt, ∀ n ∈ Nc, πD (v + n) = v
  memD : ∀ v, πD v ∈ Dt
  graph : ∀ v ∈ Dt, graphMap H₀ Δ₀ α (Real.exp (-(j : ℝ))) v ∈ Nc
  vec : ∃ (ph vh : Fin (S.I.G.V.N - 2 + S.I.G.V.r) → ℝ) (u : Fin (S.I.G.V.N - 2) → ℝ),
    ph ∈ colSpan (S.Hk Fl (l + 1) (SL2.aSL (-(j : ℝ)) • Y)) ∧ mkV (α • ph + z₀, 0) ∈ Dt ∧
    α • (S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) (SL2.aSL (-(j : ℝ)) • Y) *ᵥ ph) - vh ∈
      colSpan (S.Hk Fl l Y) ∧
    (∀ v ∈ colSpan (S.Pk Fl l Y), v ⬝ᵥ (S.I.G.V.Jb *ᵥ u) = 0) ∧
    Sat9Rel.bP vh ⬝ᵥ (S.I.G.V.Jb *ᵥ u) ≠ 0 ∧
    (∃ t : ℝ, t ≠ 0 ∧
      S.I.G.relCocycle.A (SL2.aSL (j : ℝ)) (SL2.aSL (-(j : ℝ)) • Y) *ᵥ q = t • u) ∧
    Sat9Rel.bP ph ⬝ᵥ (S.I.G.V.Jb *ᵥ q) = 1 ∧ eucl (Sat9Rel.bP vh) ≤ M ∧
    (∀ w, |w ⬝ᵥ (S.I.G.V.Jb *ᵥ u)| ≤ M * |Sat9Rel.bP vh ⬝ᵥ (S.I.G.V.Jb *ᵥ u)| * eucl w) ∧
    ∀ v ∈ colSpan (S.Pk Fl l (SL2.aSL (-(j : ℝ)) • Y)), 1 ≤ M * eucl (Sat9Rel.bP ph - v)
  bP : ‖P‖ ≤ M
  bπ : ‖πD‖ ≤ M
  bH : ‖H₀‖ ≤ M
  bΔ : ‖Δ₀‖ ≤ M
  bz : eucl z₀ ≤ M
  bq : eucl q ≤ M

/-- `q_j ∈ B_Z` as a vector of `V` -/
noncomputable def qV (q : Fin (S.I.G.V.N - 2) → ℝ) : S.Vc := mkV (Fin.append q 0, 0)

lemma Om_qV (v : S.Vc) (q : Fin (S.I.G.V.N - 2) → ℝ) :
    S.Om v (S.qV q) = Sat9Rel.bP (bPart v) ⬝ᵥ (S.I.G.V.Jb *ᵥ q) := by
  rw [Om, omV_apply, qV, bPart_mkV, tPart_mkV, Sat9Rel.bP_append]
  simp

theorem Tinv_Tj (j : ℕ) (Y : unitAreaLocus S.P.A) (v : S.Vc) :
    S.Tinv j Y (S.Tj j (SL2.aSL (-(j : ℝ)) • Y) v) = v := by
  have h : S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Y *
      S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) (SL2.aSL (-(j : ℝ)) • Y) = 1 := by
    refine mul_eq_one_comm.1 ?_
    rw [← S.I.G.relCocycle.M_mul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero]
    exact S.I.G.relCocycle.M_one _
  have h2 := trV_trV h (inv_ne_zero (Real.exp_pos (-(j : ℝ))).ne') v
  rwa [inv_inv] at h2

theorem Tj_Tinv (j : ℕ) (Y : unitAreaLocus S.P.A) (v : S.Vc) :
    S.Tj j (SL2.aSL (-(j : ℝ)) • Y) (S.Tinv j Y v) = v := by
  have h : S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) (SL2.aSL (-(j : ℝ)) • Y) *
      S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Y = 1 := by
    rw [← S.I.G.relCocycle.M_mul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero]
    exact S.I.G.relCocycle.M_one _
  exact trV_trV h (Real.exp_pos (-(j : ℝ))).ne' v

/-- the backward estimate `d ‖T⁻¹|_{Y₂^⊥}‖ ≤ e^{-δj}` (tex 4250) from the bound on `𝓑` -/
theorem back_of_ext {j : ℕ} {Y : unitAreaLocus S.P.A} {δ : ℝ} (hδ : δ ≤ 1)
    (h : extNormSq 1 (S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Y) ≤
      Real.exp ((1 - δ) * j) ^ 2) {v : S.Vc} (hv : S.Om v S.rowY = 0) :
    Real.exp (-(j : ℝ)) * ‖S.Tinv j Y v‖ ≤ Real.exp (-(δ * j)) * ‖v‖ := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hv0 : tPart v 0 = 0 := by
    rw [Om, omV_apply, rowY, bPart_mkV, tPart_mkV] at hv
    simpa using hv
  set b := bPart v
  set t := tPart v
  have h1 : eucl (S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Y *ᵥ b) ^ 2 ≤
      Real.exp ((1 - δ) * j) ^ 2 * eucl b ^ 2 := by
    have h2 := (gramDet_mul_le_extNormSq (l := 1)
      (S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Y) (Matrix.of fun a _ => b a)).trans
      (mul_le_mul_of_nonneg_right h (gramDet_nonneg _))
    have e : ∀ (n : ℕ) (X : Matrix (Fin n) (Fin 1) ℝ), gramDet X = eucl (fun a => X a 0) ^ 2 := by
      intro n X
      rw [gramDet, Matrix.det_fin_one, eucl_sq, Matrix.mul_apply]; rfl
    rw [e, e] at h2
    exact h2
  have h3 : ‖S.Tinv j Y v‖ ^ 2 ≤ (Real.exp ((1 - δ) * j) * ‖v‖) ^ 2 := by
    have hvn : ‖v‖ ^ 2 = eucl b ^ 2 + eucl t ^ 2 := by
      rw [← norm_mkV_sq (b, t), mkV_parts]
    rw [Tinv, trV_apply, norm_mkV_sq, mul_pow, hvn, mul_add]
    refine add_le_add h1 ?_
    have e1 : eucl (Matrix.diagonal ![(Real.exp (-(j : ℝ)))⁻¹,
        (Real.exp (-(j : ℝ)))⁻¹⁻¹] *ᵥ t) ^ 2 =
        Real.exp (-(j : ℝ)) ^ 2 * eucl t ^ 2 := by
      rw [eucl_sq, eucl_sq]
      simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, hv0, inv_inv,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    change eucl (Matrix.diagonal ![(Real.exp (-(j : ℝ)))⁻¹, (Real.exp (-(j : ℝ)))⁻¹⁻¹] *ᵥ t) ^ 2 ≤ _
    rw [e1]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.2 ?_) 2) (sq_nonneg _)
    nlinarith
  have h4 := le_of_sq_le_sq h3 (by positivity)
  calc _ ≤ Real.exp (-(j : ℝ)) * (Real.exp ((1 - δ) * j) * ‖v‖) := by gcongr
    _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

set_option maxHeartbeats 1600000 in
/-- **The displacement (10.3)** (tex 4250–4267): "Put `R_T = T⁻¹ P_Y T` […] the compact backward
estimate […] and (10.2) give `‖R_T h₀‖ = o(1)`.  Solve `v₀ = R_T h₀ π_D (x + v₀)` […].  It gives
`v₀ = o(1)`, `v₀ ∈ y^⊥`, and `x + v₀` in the partner plane […].  The developed terminal displacement
before the radial adjustment is `d⁻¹ T v₀ = -z₀ Ω(H₀ x, q_j) + Δ₀ x + o(1)`."

`ν` is a measure with the hypotheses of Theorem 1.10 and `F_•` a canonical flag of all
`(a_{-j})_* ν`; `0 ≤ ℓ < n`.  There are `δ, c > 0` and `C`, and for every bound `M` of
the truncations `K` and `j₀`, such that for every `j ≥ j₀`, outside an event of `ν`-mass
`C e^{-cj}`, for **all** data of Section 10.3 at `Y` within the bound `M` (`CorrData`): there is a
continuous linear map `x ↦ x + v₀ = Mc x` with
1. `v₀ = T⁻¹ P_Y T h₀ π_D (x + v₀)`;
2. `x + v₀ = π_D (x + v₀) + h₀ π_D (x + v₀)` for `x ∈ D̃`: it is in the partner plane, the graph of
   `h₀` over `D̃`;
3. `v₀ ∈ y^⊥`;
4. `‖v₀‖ ≤ K e^{-δj} ‖x‖`;
5. (10.3) for `x ∈ D̃` with error at most `K e^{-δj} ‖x‖`. -/
theorem eq_10_3 {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k}
    (hFl : ∀ j : ℕ, S.I.IsCanonFlag S.FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl) {l : ℕ}
    (hl : l < S.dimB / 2) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ M : ℝ, ∃ (K : ℝ) (j₀ : ℕ), ∀ j : ℕ, j₀ ≤ j →
      ν {Y | ¬ ∀ P πD H₀ Δ₀ Dt Nc z₀ q α, S.CorrData Fl l M j Y P πD H₀ Δ₀ Dt Nc z₀ q α →
        ∃ Mc : S.Vc →L[ℝ] S.Vc,
          (∀ x, Mc x - x = S.Tinv j Y (P (S.Tj j (SL2.aSL (-(j : ℝ)) • Y)
            (graphMap H₀ Δ₀ α (Real.exp (-(j : ℝ))) (πD (Mc x)))))) ∧
          (∀ x ∈ Dt, Mc x = πD (Mc x) + graphMap H₀ Δ₀ α (Real.exp (-(j : ℝ))) (πD (Mc x))) ∧
          (∀ x, S.Om (Mc x - x) S.rowY = 0) ∧
          (∀ x, ‖Mc x - x‖ ≤ K * Real.exp (-(δ * j)) * ‖x‖) ∧
          ∀ x ∈ Dt, ‖(Real.exp (-(j : ℝ)))⁻¹ • S.Tj j (SL2.aSL (-(j : ℝ)) • Y) (Mc x - x) -
              (-(S.Om (H₀ x) (S.qV q)) • mkV (z₀, 0) + Δ₀ x)‖ ≤
            K * Real.exp (-(δ * j)) * ‖x‖} ≤ ENNReal.ofReal (C * Real.exp (-c * j)) := by
  have := S.isProb
  have := S.coverFacts
  have := h.prob
  have hd : S.dimB = S.I.G.V.N - 2 := rfl
  obtain ⟨hgap, H10⟩ := S.lemma_10_1 h hFl hl
  set gp := S.lam (l + 1) - max (S.lam (l + 1 + 1)) 0
  set δ₀ := gp / 2 with hδ₀
  have hδ₀0 : 0 < δ₀ := by positivity
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := H10 δ₀ hδ₀0
  obtain ⟨δ₁, C₂, c₂, hδ₁, hc₂, h₂⟩ := Sat10Mix.back_mass S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic
    S.hμ.support S.hdich S.huniq (Sat6.hlen S.P.𝔐) S.I S.FI S.osel ν h.uInv h.sys h.height h.ae_good
    (by omega)
  set δ₂ := min δ₁ 1 with hδ₂
  have hδ₂0 : 0 < δ₂ := lt_min hδ₁ one_pos
  refine ⟨min δ₀ δ₂, |C₁| + |C₂| + |0| + |0|, min (min c₁ c₂) (min 1 1), lt_min hδ₀0 hδ₂0,
    lt_min (lt_min hc₁ hc₂) (lt_min one_pos one_pos), fun M => ?_⟩
  obtain ⟨K₁, hK₁⟩ := h₁ M
  rcases lt_or_ge M 0 with hM | hM
  · refine ⟨0, 0, fun j _ => ?_⟩
    refine (measure_mono_null (fun Y hY => ?_) measure_empty).le.trans zero_le
    exact hY fun P πD H₀ Δ₀ Dt Nc z₀ q α hC => absurd ((norm_nonneg P).trans hC.bP) (not_le.2 hM)
  set B := (‖S.Om‖ * M * M + |K₁|) * M + M with hB
  have hB0 : 0 ≤ B := by positivity
  -- late visits
  have hev : ∀ᶠ j : ℕ in atTop, Real.exp (-(δ₂ * j)) * (B * M) ≤ 1 / 2 := by
    have t0 : Tendsto (fun j : ℕ => Real.exp (-(δ₂ * j))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.2 hδ₂0)
      exact this.congr fun j => by ring
    have t1 := t0.mul_const (B * M)
    rw [zero_mul] at t1
    exact t1.eventually (Iic_mem_nhds (by norm_num))
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hev
  refine ⟨|K₁| * M + 2 * (B * M) ^ 2 + 2 * (B * M), j₀, fun j hj => ?_⟩
  have hsm := hj₀ j hj
  refine le_trans ?_ (Sat15Mix.exp_add4 j)
  refine le_trans ?_ (add_le_add (hK₁ j) (add_le_add (h₂ j) zero_le))
  rw [add_zero]
  refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
  filter_upwards [h.ae_Hk_transport hFl (k := l) (by omega) j] with Y ht hbad
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨g1, g2⟩ := hcon
  replace g1 := not_not.1 g1
  replace g2 := not_not.1 g2
  refine hbad fun P πD H₀ Δ₀ Dt Nc z₀ q α hC => ?_
  obtain ⟨cH, hcH, hHt⟩ := ht
  obtain ⟨ph, vh, u, hph, hphD, hv, huE, hvu, hq, hpq, hM3, hM4, hdist⟩ := hC.vec
  set Z : unitAreaLocus S.P.A := SL2.aSL (-(j : ℝ)) • Y with hZ
  set X := S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) Z with hX
  set d := Real.exp (-(j : ℝ)) with hdd
  have hd0 : 0 < d := Real.exp_pos _
  have hj' : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hXX : X * S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Y = 1 := by
    rw [hX, ← S.I.G.relCocycle.M_mul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero]
    exact S.I.G.relCocycle.M_one _
  have hTb : ∀ b, S.Tj j Z (mkV (b, 0)) = mkV (X *ᵥ b, 0) := fun b => by
    rw [Tj, trV_apply, bPart_mkV, tPart_mkV, Matrix.mulVec_zero]
  -- `P_Y` kills `Ê_ℓ(Y)`
  have hPE : ∀ v ∈ colSpan (S.Hk Fl l Y), P (mkV (v, 0)) = 0 := by
    intro v hv'
    rw [colSpan_eq_range] at hv'
    obtain ⟨a, rfl⟩ := hv'
    have e1 : (S.Hk Fl l Y).mulVecLin a = X *ᵥ (S.Hk Fl l Z *ᵥ (cH⁻¹ *ᵥ a)) := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hHt,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hXX, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hcH, Matrix.mul_one]
    rw [e1, ← hTb]
    exact (hC.ker _).2 (hC.flag _ (by rw [colSpan_eq_range]; exact ⟨_, rfl⟩))
  have hXz : X *ᵥ z₀ = z₀ := Sat8Rel.relM_mulVec_K _ _ hC.hz
  have hPv : P (mkV (vh + z₀, 0)) = 0 := by
    have e1 : (mkV (vh + z₀, 0) : S.Vc) = S.Tj j Z (mkV (α • ph + z₀, 0)) -
        mkV (α • (X *ᵥ ph) - vh, 0) := by
      rw [hTb, ← map_sub]
      congr 1
      refine Prod.ext ?_ (by simp)
      simp only [Prod.mk_sub_mk, Matrix.mulVec_add, Matrix.mulVec_smul, hXz]
      abel
    rw [e1, map_sub, (hC.ker _).2 hphD, hPE _ hv, sub_zero]
  -- Lemma 10.1 at `Y`
  let L : (Fin (S.I.G.V.N - 2 + S.I.G.V.r) → ℝ) →ₗ[ℝ] (Fin (S.I.G.V.N - 2 + S.I.G.V.r + 2) → ℝ) :=
    (WithLp.linearEquiv 2 ℝ _).toLinearMap ∘ₗ P.toLinearMap ∘ₗ mkV ∘ₗ LinearMap.inl ℝ _ _
  have hPy : ∀ v, LinearMap.toMatrix' L *ᵥ v = WithLp.ofLp (P (mkV (v, 0))) := fun v => by
    rw [LinearMap.toMatrix'_mulVec]; rfl
  have hnrm : ∀ v : S.Vc, eucl (WithLp.ofLp v) = ‖v‖ := fun v => eucl_eq_norm _
  set ε₁ := |K₁| * Real.exp (-(δ₀ * j)) with hε₁
  have hε₁0 : 0 ≤ ε₁ := by positivity
  have hzn : ‖(mkV (z₀, 0) : S.Vc)‖ ≤ M := by rw [norm_mkV_zero]; exact hC.bz
  have hPYT : ∀ w : S.Vc, ‖α • P (S.Tj j Z w) + S.Om w (S.qV q) • mkV (z₀, 0)‖ ≤ ε₁ * ‖w‖ := by
    intro w
    have h5 := g1 _ (LinearMap.toMatrix' L) vh z₀ ph u q α
      (fun v hv' => by rw [hPy, hPE v hv']; rfl) (by rw [hPy, hPv]; rfl) huE hvu hC.hα hph hv hq
      (fun v => by
        rw [hPy, hnrm]
        refine (P.le_opNorm _).trans ?_
        rw [norm_mkV_zero]
        exact mul_le_mul_of_nonneg_right hC.bP (eucl_nonneg v))
      (by rw [hPy, hC.fixz, hnrm]; exact hzn) hM3 hM4 hdist (bPart w)
    rw [hpq, div_one, hPy, hPy, hC.fixz] at h5
    have e1 : S.Tj j Z w = mkV (X *ᵥ bPart w, 0) +
        S.Tj j Z (mkV (0, tPart w)) := by
      rw [Tj, trV_apply, trV_apply, bPart_mkV, tPart_mkV, Matrix.mulVec_zero, ← map_add,
        Prod.mk_add_mk, add_zero, zero_add]
    have e2 : P (S.Tj j Z w) = P (mkV (X *ᵥ bPart w, 0)) := by
      rw [e1, map_add, (hC.ker _).2 (hC.rows _), add_zero]
    rw [e2, Om_qV, ← hnrm]
    refine h5.trans ?_
    have e3 : gp - δ₀ = δ₀ := by rw [hδ₀]; ring
    rw [e3]
    calc _ ≤ |K₁| * Real.exp (-(δ₀ * j)) * eucl (bPart w) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
            (Real.exp_pos _).le) (eucl_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (eucl_bPart_le w) hε₁0
  -- the bound of `d⁻¹ P_Y T h₀`
  have hqn : ‖S.qV q‖ ≤ M := by
    rw [qV, norm_mkV_zero]
    refine (RelPrefix58.eucl_append_le _ _).trans ?_
    have h0 : eucl (0 : Fin S.I.G.V.r → ℝ) = 0 := by simp [eucl]
    rw [h0, add_zero]; exact hC.bq
  have hε₁1 : ε₁ ≤ |K₁| := mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.2 (by nlinarith))
  have hdB : dispBound S.Om (S.qV q) (mkV (z₀, 0)) H₀ Δ₀ ε₁ ≤ B := by
    rw [dispBound, hB]
    have := hC.bH
    have := hC.bΔ
    gcongr
  have hdB0 : 0 ≤ dispBound S.Om (S.qV q) (mkV (z₀, 0)) H₀ Δ₀ ε₁ := by rw [dispBound]; positivity
  set β := Real.exp (-(δ₂ * j)) with hβ
  have hβ0 : 0 < β := Real.exp_pos _
  let R : S.Vc →L[ℝ] S.Vc := (S.Tinv j Y).comp (P.comp (S.Tj j Z))
  have hTR : ∀ v, S.Tj j Z (R v) = P (S.Tj j Z v) := fun v => S.Tj_Tinv j Y _
  have hbk : ∀ v, d * ‖R v‖ ≤ β * ‖P (S.Tj j Z v)‖ := fun v =>
    S.back_of_ext (min_le_right _ _) (g2.trans (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by linarith [min_le_left δ₁ 1]) hj')) 2)) (hC.perp _)
  have hTK : ∀ k ∈ RelPins.Kspace (S.I.G.V.N - 2) S.I.G.V.r,
      S.Tj j Z (mkV (k, 0)) = mkV (k, 0) := fun k hk => by
    rw [hTb, Sat8Rel.relM_mulVec_K _ _ hk]
  have hsmall : β * dispBound S.Om (S.qV q) (mkV (z₀, 0)) H₀ Δ₀ ε₁ * ‖πD‖ ≤ β * (B * M) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hβ0.le
    exact mul_le_mul hdB hC.bπ (norm_nonneg _) hB0
  have hε2 : β * (B * M) < 1 := lt_of_le_of_lt hsm (by norm_num)
  obtain ⟨Mc, a1, a2, -, a4, a5⟩ := mixed_correction (S.Tj j Z) P R πD H₀ Δ₀ S.Om (S.qV q)
    (mkV (z₀, 0)) Dt Nc hd0 hε₁0 hβ0.le hPYT
    (fun v => by
      obtain ⟨k, hk, hk1, hk2⟩ := hC.dval v
      rw [hk1, hTK k hk, ← hk1, hk2]) hTR hC.projD hC.memD hC.graph
    (fun v => (hC.ker _).1 (by rw [map_sub, map_sub, hTR, hC.proj, sub_self])) hbk hsmall hε2
  set t := β * (B * M) with ht0
  have ht : 0 ≤ t := by positivity
  have ht2 : t / (1 - t) ≤ 2 * t := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hmin1 : β ≤ Real.exp (-(min δ₀ δ₂ * j)) := by
    rw [hβ]
    exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right (min_le_right δ₀ δ₂) hj'])
  have hmin2 : Real.exp (-(δ₀ * j)) ≤ Real.exp (-(min δ₀ δ₂ * j)) :=
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right (min_le_left δ₀ δ₂) hj'])
  set E := Real.exp (-(min δ₀ δ₂ * j)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hBM : 0 ≤ B * M := mul_nonneg hB0 hM
  refine ⟨Mc, fun x => ?_, a2, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · have := a1 x
    rwa [add_sub_cancel] at this
  · have e1 := a1 x
    rw [e1]
    set p := P (S.Tj j Z (graphMap H₀ Δ₀ α d (πD (x + (Mc x - x))))) with hp
    change S.Om (S.Tinv j Y p) S.rowY = 0
    have hp0 : S.Om p S.rowY = 0 := hC.perp _
    rw [Om, omV_apply, rowY, bPart_mkV, tPart_mkV] at hp0 ⊢
    rw [Tinv, trV_apply, tPart_mkV]
    simp only [map_zero, Matrix.mulVec_zero, dotProduct_zero, zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, sub_zero, Matrix.mulVec_diagonal] at hp0 ⊢
    rw [hp0, mul_zero]
  · refine (a4 x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
    calc t / (1 - t) ≤ 2 * t := ht2
      _ = 2 * (B * M) * β := by rw [ht0]; ring
      _ ≤ 2 * (B * M) * E := mul_le_mul_of_nonneg_left hmin1 (by positivity)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hE0.le
          have : 0 ≤ |K₁| * M + 2 * (B * M) ^ 2 := by positivity
          linarith
  · refine (a5 x hx).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
    have b1 : ε₁ * ‖H₀‖ ≤ |K₁| * M * E := by
      calc ε₁ * ‖H₀‖ ≤ (|K₁| * E) * M := by
            rw [hε₁]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hmin2 (abs_nonneg _)) hC.bH
              (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have b2 : dispBound S.Om (S.qV q) (mkV (z₀, 0)) H₀ Δ₀ ε₁ * ‖πD‖ * (t / (1 - t)) ≤
        2 * (B * M) ^ 2 * E := by
      calc _ ≤ (B * M) * (2 * t) := by
            refine mul_le_mul (mul_le_mul hdB hC.bπ (norm_nonneg _) hB0) ht2 ?_ hBM
            exact div_nonneg ht (by linarith)
        _ = 2 * (B * M) ^ 2 * β := by rw [ht0]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmin1 (by positivity)
    have b3 : 0 ≤ 2 * (B * M) * E := by positivity
    calc _ ≤ |K₁| * M * E + 2 * (B * M) ^ 2 * E := add_le_add b1 b2
      _ ≤ _ := by linarith [b3, (by ring : (|K₁| * M + 2 * (B * M) ^ 2 + 2 * (B * M)) * E =
          |K₁| * M * E + 2 * (B * M) ^ 2 * E + 2 * (B * M) * E)]

end Setting

end Sat21
end RationalBilliards
