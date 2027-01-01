/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.AugmentedCount

/-!
# Lemma 15.4: the deformation and the determinants

The parts of the proof of Lemma 15.4 (birth of cylinders, tex 5738–5752) that are computations with
the sizes of the reduced integer models `(w, p, h, k)`:

* the deformation with velocity `u ∈ ℝ⁴` ("Temporarily allow bottom width `w`, top width `p`, bottom
  height `h` and added height `k`"): `pathF`, with `tendsto_pathF`;
* the holonomy of a homology class in the basis of the core curves of widths `w`, `p` and heights
  `h`, `h + k`: `hol`; the determinant of a pair of loops along the deformation: `detF`;
* the numbers of cylinders and pairs are those of the augmented count (`augY_eq_nat`).
-/

open Set Function Equiv Real Filter Topology Asymptotics

namespace RationalBilliards
namespace Sq

/-! ## Numbers of cylinders and pairs -/

section Numbers

variable {n : ℕ} {O : data.Orb} (Y₀ : {Y // Y ∈ orb n O}) (s : ℝ)

/-- the counting function `Nop` as a natural number -/
noncomputable def NopN (c : Cusp n O) (R : ℝ) : ℕ :=
  {v : ℤ × ℤ | Prm v ∧ cuspOf Y₀ (surfV Y₀.1 v) = c ∧ (v.1 ≠ 0 ∧ v.2 ≠ 0) ∧ lenD s v < R}.ncard

/-- (D) the number of nonaxial cylinders of length `< L` of the model -/
noncomputable def numCyl (L : ℝ) : ℕ :=
  ∑ c : Cusp n O, ∑ i, NopN Y₀ s c (√n * L / (lens c.rep).wd i)

/-- (D) the number of pairs of loops of combined length `< L`, off the axes -/
noncomputable def numPair (L : ℝ) : ℕ :=
  ∑ c : Cusp n O, ∑ j, NopN Y₀ s c (√n * L / (lens c.rep).ps j)

/-- **Definition 15.3** -/
lemma augY_eq_nat (L : ℝ) : augY Y₀ s L = numCyl Y₀ s L + (numPair Y₀ s L : ℝ) / 2 := by
  have h : ∀ c R, Nop Y₀ s c R = (NopN Y₀ s c R : ℝ) := fun _ _ => rfl
  unfold augY numCyl numPair
  simp only [h]
  push_cast
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end Numbers

/-! ## The deformation -/

/-- (D) the holonomy, in tile units, of the class with the coordinates `C` in the basis of the core
curves of horizontal widths `w`, `p` and vertical heights `h`, `h + k`, for the sizes `x = (w, p, h,
k)` -/
def hol (C : Fin 4 → ℤ) (x : Fin 4 → ℝ) : ℝ × ℝ :=
  (C 0 * x 0 + C 1 * x 1, C 2 * x 2 + C 3 * (x 2 + x 3))

/-- the sizes of the model -/
def size4 (w p h k : ℕ) : Fin 4 → ℝ := ![(w : ℝ), p, h, k]

/-- (D) the parameters of the table with the sizes `x + t u` -/
noncomputable def pathF (x u : Fin 4 → ℝ) (t : ℝ) : ℝ × ℝ :=
  ((x 1 + t * u 1) / (x 0 + t * u 0), (x 2 + t * u 2) / (x 2 + t * u 2 + (x 3 + t * u 3)))

/-- (D) the determinant of the holonomies of two classes along the deformation -/
def detF (U V : Fin 4 → ℤ) (x u : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  (hol U fun i => x i + t * u i).1 * (hol V fun i => x i + t * u i).2 -
    (hol U fun i => x i + t * u i).2 * (hol V fun i => x i + t * u i).1

/-- (D) the functional `det(z, ·)` of the period derivatives on the class `C` -/
def ell (z : ℤ × ℤ) (C : Fin 4 → ℤ) : Module.Dual ℝ (Fin 4 → ℝ) where
  toFun u := z.1 * (C 2 * u 2 + C 3 * (u 2 + u 3)) - z.2 * (C 0 * u 0 + C 1 * u 1)
  map_add' u u' := by simp only [Pi.add_apply]; ring
  map_smul' r u := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- **"for a nonaxial vector `z`, taking `det(z, ·)` on period derivatives realizes every real
linear functional on homology"**: the functional of a class that is not zero is not zero -/
lemma ell_ne {z : ℤ × ℤ} (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0) {C : Fin 4 → ℤ} (hC : C ≠ 0) :
    ell z C ≠ 0 := by
  intro h
  have e : ∀ u, ell z C u = 0 := fun u => by rw [h]; rfl
  have z1 : (z.1 : ℝ) ≠ 0 := by exact_mod_cast h1
  have z2 : (z.2 : ℝ) ≠ 0 := by exact_mod_cast h2
  have e0 := e ![1, 0, 0, 0]
  have e1 := e ![0, 1, 0, 0]
  have e2 := e ![0, 0, 1, 0]
  have e3 := e ![0, 0, 0, 1]
  simp only [ell, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub, neg_eq_zero,
    mul_eq_zero, z1, z2, false_or] at e0 e1 e2 e3
  apply hC
  funext i
  have c0 : C 0 = 0 := by exact_mod_cast e0
  have c1 : C 1 = 0 := by exact_mod_cast e1
  have c3 : C 3 = 0 := by exact_mod_cast e3
  have c2 : C 2 = 0 := by
    rw [c3] at e2; simpa using e2
  fin_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3

/-- the determinant is `t` times the functional on `u₀[V] - v₀[U]`, up to `t²` -/
lemma detF_eq {U V : Fin 4 → ℤ} {x : Fin 4 → ℝ} {z : ℤ × ℤ} {a b : ℤ}
    (hU : hol U x = ((a : ℝ) * z.1, (a : ℝ) * z.2)) (hV : hol V x = ((b : ℝ) * z.1, (b : ℝ) * z.2))
    (u : Fin 4 → ℝ) (t : ℝ) : detF U V x u t =
      t * ell z (fun i => a * V i - b * U i) u +
        t ^ 2 * ((hol U u).1 * (hol V u).2 - (hol U u).2 * (hol V u).1) := by
  obtain ⟨a1, a2⟩ := Prod.mk.inj hU
  obtain ⟨b1, b2⟩ := Prod.mk.inj hV
  have h1 : (hol U fun i => x i + t * u i) =
      ((a : ℝ) * z.1 + t * (hol U u).1, (a : ℝ) * z.2 + t * (hol U u).2) := by
    rw [← a1, ← a2]; unfold hol; ext <;> dsimp only <;> ring
  have h2 : (hol V fun i => x i + t * u i) =
      ((b : ℝ) * z.1 + t * (hol V u).1, (b : ℝ) * z.2 + t * (hol V u).2) := by
    rw [← b1, ← b2]; unfold hol; ext <;> dsimp only <;> ring
  unfold detF
  rw [h1, h2]
  simp only [ell, LinearMap.coe_mk, AddHom.coe_mk, hol]
  push_cast
  ring

lemma tendsto_pathF {w p h k : ℕ} (v : Valid w p h k) (u : Fin 4 → ℝ) :
    Tendsto (pathF (size4 w p h k) u) (𝓝[>] 0) (𝓝 ((p : ℝ) / w, (h : ℝ) / (h + k))) := by
  have w0 : (w : ℝ) ≠ 0 := by exact_mod_cast (v.hp.trans v.hpw).ne'
  have h0 : (0 : ℝ) < h := by exact_mod_cast v.hh
  have hk : (h : ℝ) + k ≠ 0 := by positivity
  have lin : ∀ a b : ℝ, Tendsto (fun t : ℝ => a + t * b) (𝓝[>] 0) (𝓝 a) := fun a b => by
    have : Tendsto (fun t : ℝ => a + t * b) (𝓝 0) (𝓝 (a + 0 * b)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    rw [zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ((lin p (u 1)).div (lin w (u 0)) w0).prodMk_nhds
    ((lin h (u 2)).div ((lin h (u 2)).add (lin k (u 3))) hk)

end Sq
end RationalBilliards
