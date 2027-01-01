/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.IntegerLSurfaces
import RationalBilliards.Sec15_LShape.McMullenClassification

/-!
# McMullen's classification for odd `n ≥ 5`, the whole sentence of the paper

* **`exists_two_orbits`**: "For odd `n ≥ 5` there are two primitive orbits, distinguished by one or
  three integral Weierstrass points including the zero" (paper v14, tex 5967–5969), for the
  square-tiled surfaces constructed as pairs of permutations.  The two orbits are those of the
  integer L-shaped surfaces with `(w, p, h, k) = (n - 2, 2, 1, 1)` and `(3, 1, 1, n - 3)`.
-/

namespace RationalBilliards
namespace Sq

/-- **"For odd `n ≥ 5` there are two primitive orbits, distinguished by one or three integral
Weierstrass points including the zero"** (tex 5967–5969) -/
theorem exists_two_orbits {n : ℕ} (h5 : 5 ≤ n) (hn : Odd n) : ∃ O₁ O₃ : data.Orb,
    wp O₁ = 1 ∧ wp O₃ = 3 ∧ ∀ O, data.IsPrimOrbit n O ↔ O = O₁ ∨ O = O₃ := by
  have hodd : n % 2 = 1 := Nat.odd_iff.1 hn
  let M := lModels
  have w1 : wp (data.orbit (M.model (n - 2) 2 1 1)) = 1 := by
    rw [M.model_wp _ _ _ _ two_pos (by omega) one_pos one_pos, L1510.evenCount_first (by decide)
      (by exact_mod_cast Nat.odd_iff.2 (show (n - 2) % 2 = 1 by omega)) (by decide) (by decide)]
  have w3 : wp (data.orbit (M.model 3 1 1 (n - 3))) = 3 := by
    rw [M.model_wp _ _ _ _ one_pos (by norm_num) one_pos (by omega),
      L1510.evenCount_second (by decide)
      (by decide) (by decide)
      (by exact_mod_cast Nat.even_iff.2 (show (n - 3) % 2 = 0 by omega))]
  have p1 : data.IsPrimOrbit n (data.orbit (M.model (n - 2) 2 1 1)) := by
    refine ⟨_, ?_, rfl, M.model_prim _ _ _ _ two_pos (by omega) one_pos one_pos
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)).symm (Nat.coprime_one_left _)⟩
    have := M.model_mem (n - 2) 2 1 1 two_pos (by omega) one_pos one_pos
    rwa [show 1 * (n - 2) + 1 * 2 = n by omega] at this
  have p3 : data.IsPrimOrbit n (data.orbit (M.model 3 1 1 (n - 3))) := by
    refine ⟨_, ?_, rfl, M.model_prim _ _ _ _ one_pos (by norm_num) one_pos (by omega)
      (Nat.coprime_one_right _) (Nat.coprime_one_left _)⟩
    have := M.model_mem 3 1 1 (n - 3) one_pos (by norm_num) one_pos (by omega)
    rwa [show 1 * 3 + (n - 3) * 1 = n by omega] at this
  refine ⟨_, _, w1, w3, fun O => ⟨fun hO => ?_, ?_⟩⟩
  · rcases mcMullenWP n h5 hn O hO with h | h
    · exact Or.inl (mcMullenDistinct n h5 hn _ _ hO p1 (h.trans w1.symm))
    · exact Or.inr (mcMullenDistinct n h5 hn _ _ hO p3 (h.trans w3.symm))
  · rintro (rfl | rfl)
    · exact p1
    · exact p3

end Sq
end RationalBilliards
