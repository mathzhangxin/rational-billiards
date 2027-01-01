/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal

/-!
# Lambert series with general weights

For weights `g, c : ℕ → ℂ` with `‖g d‖ ≤ 1` and `‖c w‖ ≤ w^k`, and `‖z‖ < 1`,
```
∑_{n ≥ 1} (∑_{d w = n} g(d) c(w)) z^n = ∑_{d ≥ 1} g(d) Ψ_c(z^d),   Ψ_c(y) = ∑_{w ≥ 1} c(w) y^w
```
(`Lambert.tsum_conv`), and a sum over `d ≥ 1` splits into the residue classes modulo `k`
(`Lambert.tsum_residues`).  These are used for Lemma 15.7 of the paper.
-/

open Filter Topology

namespace RationalBilliards

namespace Lambert

/-- `Ψ_c(y) = ∑_{w ≥ 1} c(w) y^w`. -/
noncomputable def psi (c : ℕ → ℂ) (y : ℂ) : ℂ := ∑' w : ℕ, c (w + 1) * y ^ (w + 1)

/-- The Dirichlet convolution `∑_{d w = n} g(d) c(w)`. -/
noncomputable def conv (g c : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ x ∈ n.divisorsAntidiagonal, g x.1 * c x.2

@[simp] lemma conv_zero (g c : ℕ → ℂ) : conv g c 0 = 0 := by simp [conv]

variable {g c : ℕ → ℂ} {k : ℕ} {z : ℂ}

/-- The family `g(d) c(w) z^{d w}` over pairs of positive integers is summable. -/
lemma summable_pair (hg : ∀ d, ‖g d‖ ≤ 1) (hc : ∀ w, ‖c w‖ ≤ (w : ℝ) ^ k) (hz : ‖z‖ < 1) :
    Summable fun p : ℕ+ × ℕ+ => g p.1 * c p.2 * z ^ (p.1 * p.2 : ℕ) := by
  have h0 : Summable fun p : ℕ+ × ℕ+ => ((p.2 : ℕ) : ℂ) ^ k * z ^ (p.1 * p.2 : ℕ) :=
    summable_prod_mul_pow k hz
  refine Summable.of_norm_bounded (summable_norm_iff.2 h0) fun p => ?_
  simp only [norm_mul, norm_pow, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc ‖g p.1‖ * ‖c p.2‖ ≤ 1 * ((p.2 : ℕ) : ℝ) ^ k :=
        mul_le_mul (hg _) (hc _) (norm_nonneg _) zero_le_one
    _ = ((p.2 : ℕ) : ℝ) ^ k := one_mul _

/-- The inner sum over `w` of the pair family. -/
lemma tsum_inner (d : ℕ) :
    ∑' w : ℕ+, g d * c w * z ^ (d * w : ℕ) = g d * psi c (z ^ d) := by
  rw [tsum_pnat_eq_tsum_succ (f := fun w : ℕ => g d * c w * z ^ (d * w)), psi, ← tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [pow_mul]
  ring

/-- **Lambert series**: `∑_n (g ⋆ c)(n) z^n = ∑_{d ≥ 1} g(d) Ψ_c(z^d)`, with both sides
summable. -/
theorem tsum_conv (hg : ∀ d, ‖g d‖ ≤ 1) (hc : ∀ w, ‖c w‖ ≤ (w : ℝ) ^ k) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => conv g c n * z ^ n) ∧
      Summable (fun d : ℕ => g (d + 1) * psi c (z ^ (d + 1))) ∧
      ∑' n : ℕ, conv g c n * z ^ n = ∑' d : ℕ, g (d + 1) * psi c (z ^ (d + 1)) := by
  have hF := summable_pair hg hc hz
  -- the side grouped by `d`
  have hd : Summable fun d : ℕ+ => g d * psi c (z ^ (d : ℕ)) := by
    have := hF.prod
    refine this.congr fun d => ?_
    exact tsum_inner d
  have hsumd : ∑' p : ℕ+ × ℕ+, g p.1 * c p.2 * z ^ (p.1 * p.2 : ℕ) =
      ∑' d : ℕ+, g d * psi c (z ^ (d : ℕ)) := by
    rw [hF.tsum_prod]
    exact tsum_congr fun d => tsum_inner d
  -- the side grouped by `n = d w`
  have hσ : Summable fun x : (Σ n : ℕ+, Nat.divisorsAntidiagonal n) =>
      g x.2.1.1 * c x.2.1.2 * z ^ (x.2.1.1 * x.2.1.2) := by
    have := (sigmaAntidiagonalEquivProd.summable_iff).2 hF
    refine this.congr fun x => ?_
    simp [sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors]
  have hinner : ∀ n : ℕ+, ∑' x : Nat.divisorsAntidiagonal n,
      g x.1.1 * c x.1.2 * z ^ (x.1.1 * x.1.2) = conv g c n * z ^ (n : ℕ) := by
    intro n
    rw [tsum_fintype, Finset.univ_eq_attach,
      Finset.sum_attach (n : ℕ).divisorsAntidiagonal
        (fun x : ℕ × ℕ => g x.1 * c x.2 * z ^ (x.1 * x.2)), conv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Nat.mem_divisorsAntidiagonal.1 hx).1]
  have hn : Summable fun n : ℕ+ => conv g c n * z ^ (n : ℕ) := by
    have := hσ.sigma
    exact this.congr hinner
  have hsumn : ∑' p : ℕ+ × ℕ+, g p.1 * c p.2 * z ^ (p.1 * p.2 : ℕ) =
      ∑' n : ℕ+, conv g c n * z ^ (n : ℕ) := by
    rw [← sigmaAntidiagonalEquivProd.tsum_eq]
    have h1 : ∑' x : (Σ n : ℕ+, Nat.divisorsAntidiagonal n),
        (fun p : ℕ+ × ℕ+ => g p.1 * c p.2 * z ^ (p.1 * p.2 : ℕ)) (sigmaAntidiagonalEquivProd x) =
        ∑' x : (Σ n : ℕ+, Nat.divisorsAntidiagonal n),
          g x.2.1.1 * c x.2.1.2 * z ^ (x.2.1.1 * x.2.1.2) := by
      refine tsum_congr fun x => ?_
      simp [sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors]
    rw [h1, hσ.tsum_sigma]
    exact tsum_congr hinner
  -- back to sums over `ℕ`
  have hn' : Summable fun n : ℕ => conv g c (n + 1) * z ^ (n + 1) :=
    (summable_pnat_iff_summable_succ (f := fun n : ℕ => conv g c n * z ^ n)).1 hn
  have hn'' : Summable fun n : ℕ => conv g c n * z ^ n := (summable_nat_add_iff 1).1 hn'
  have hd' : Summable fun d : ℕ => g (d + 1) * psi c (z ^ (d + 1)) :=
    (summable_pnat_iff_summable_succ (f := fun d : ℕ => g d * psi c (z ^ d))).1 hd
  refine ⟨hn'', hd', ?_⟩
  rw [hn''.tsum_eq_zero_add, conv_zero, zero_mul, zero_add,
    ← tsum_pnat_eq_tsum_succ (f := fun n : ℕ => conv g c n * z ^ n), ← hsumn, hsumd,
    tsum_pnat_eq_tsum_succ (f := fun d : ℕ => g d * psi c (z ^ d))]

/-- A sum over `d ≥ 1` splits into the residue classes modulo `k`. -/
theorem tsum_residues {H : ℕ → ℂ} {k : ℕ} (hk : 0 < k) (hH : Summable fun d : ℕ => H (d + 1)) :
    (∀ r, Summable fun j : ℕ => H (j * k + r + 1)) ∧
      ∑' d : ℕ, H (d + 1) = ∑ r ∈ Finset.range k, ∑' j : ℕ, H (j * k + r + 1) := by
  have : NeZero k := ⟨hk.ne'⟩
  have hsub : ∀ r, Summable fun j : ℕ => H (j * k + r + 1) := by
    intro r
    have hinj : Function.Injective fun j : ℕ => j * k + r := by
      intro a b hab
      have : a * k = b * k := by simpa using hab
      exact Nat.eq_of_mul_eq_mul_right hk this
    exact hH.comp_injective hinj
  refine ⟨hsub, ?_⟩
  have he : Summable fun p : ℕ × Fin k => H (p.1 * k + (p.2 : ℕ) + 1) :=
    ((Nat.divModEquiv k).symm.summable_iff (f := fun d : ℕ => H (d + 1))).2 hH
  have h1 : ∑' d : ℕ, H (d + 1) = ∑' p : ℕ × Fin k, H (p.1 * k + (p.2 : ℕ) + 1) :=
    ((Nat.divModEquiv k).symm.tsum_eq (fun d : ℕ => H (d + 1))).symm
  have he' : Summable fun p : Fin k × ℕ => H (p.2 * k + (p.1 : ℕ) + 1) :=
    ((Equiv.prodComm (Fin k) ℕ).summable_iff
      (f := fun p : ℕ × Fin k => H (p.1 * k + (p.2 : ℕ) + 1))).2 he
  have h2 : ∑' p : ℕ × Fin k, H (p.1 * k + (p.2 : ℕ) + 1) =
      ∑' p : Fin k × ℕ, H (p.2 * k + (p.1 : ℕ) + 1) :=
    ((Equiv.prodComm (Fin k) ℕ).tsum_eq
      (fun p : ℕ × Fin k => H (p.1 * k + (p.2 : ℕ) + 1))).symm
  rw [h1, h2, he'.tsum_prod, tsum_fintype]
  exact Fin.sum_univ_eq_sum_range (fun r => ∑' j : ℕ, H (j * k + r + 1)) k

end Lambert

end RationalBilliards
