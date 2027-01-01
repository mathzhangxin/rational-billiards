/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.SurfacesInStrata
import RationalBilliards.Sec15_LShape.CyclicCoversOfSurfaces

/-!
# Lemma 15.14 (cyclic covers), (15.10)

Paper v14, tex 6116–6178, for every translation surface, with the classes in `H¹(Z; 𝔽_p)` as
homomorphisms `π₁(Z) → ℤ/p`: `Paper.lemma_15_14`.  (For a surface given by convex polygons, with the
classes as functions on the sides, see `Paper.lemma_15_14_polygons` in `Statements/Sec15.lean`.)

The proof follows the paper but for two steps.  The covers `Z_χ` and `H¹(Z; 𝔽_p) ≅ 𝔽_p^{2h}`
(tex 6134) come from a square-tiled structure on the same surface
(`Sec15_LShape/ClassesAreHomomorphisms.lean`).  "A closed curve crossing it once shows that its
class is nonzero in `H₁(Z; 𝔽_p)`" (tex 6132–6134) is proved by approximation with square-tiled
surfaces (`Sec15_LShape/CoreCurveOfSurface.lean`).

No `sorry`, no axiom.
-/

open Set Filter Topology Dynamics

namespace RationalBilliards
namespace Paper

open Sat22

/-- **Lemma 15.14, cyclic covers, and (15.10)** (tex 6116–6128): "Let `Z` be a translation surface
of genus `h ≥ 2` marked only at its zeros, and let `p` be a prime.  For a nonzero class
`χ ∈ H¹(Z; 𝔽_p)` let `Z_χ → Z` be the associated connected unbranched cyclic cover of degree
`p`, with the pulled-back translation structure and marked at its zeros.  If `χ` is chosen uniformly
among the nonzero classes, then
`𝔼_χ Φ_{Z_χ}(R) = p β Φ_Z(R) + ((1-β)/p²) Φ_Z(R/p)`, `β = (p^{2h-1}-1)/(p^{2h}-1)`.
Consequently, for `r` as in Lemma 15.12, if `Φ_{Z_χ}` converges at rate `r` for every `χ`, then
`Φ_Z` converges at rate `r`."

How it is read:

* `Z : TranslationSurface` is a compact connected translation surface of any area with finitely many
  marked points, all zeros among them; `Z.κ i` is the order of the zero at the marked point `i`, `0`
  at a regular point.  The surface of the paper is the case `∀ i, 1 ≤ Z.κ i`; the statement does not
  need this.  `IsAdmissibleAbelianStratum h Z.κ` says that the orders have the sum `2h - 2`, with
  `h ≥ 1` and at least one marked point: this is genus `h`.  The first clause confirms it: `Z` has
  `p^{2h}` classes in `H¹(Z; 𝔽_p)`;
* a class `χ ∈ H¹(Z; 𝔽_p) = Hom(π₁(Z), 𝔽_p)` is a homomorphism `Hm x₀ p` from the fundamental group
  at a base point `x₀` (any one) to the additive group `ℤ/p`, written multiplicatively; the zero
  class is `1`;
* `IsCoverOfClass χ W f`: `f : W → Z` is the cover of `χ`: a covering map that is the quotient by an
  action of `ℤ/p` on `W`, such that the lift of a loop `γ` at `x₀` ends at the translate by `χ(γ)`
  of its start; the marked points of `W` are the points over those of `Z`, and the form of `W` is
  the pull-back of that of `Z`.  `W` is connected (part of `TranslationSurface`); the degree is `p`
  (`IsCoverOfClass.covering`);
* the second clause: every nonzero class has such a cover, and its marked points have the orders of
  their images, so it is marked at its zeros if `Z` is.  The rest holds for every choice `Zχ` of
  these covers;
* `Φ_Z(R) = N_Z(R)/R²` (tex 6069–6071), `N_Z(R) = Z.N R` the number of cylinders of circumference at
  most `R`; `majorant ρ` is the `r` of Lemma 15.12.

Added: the counts are finite.  No hypothesis besides those of the paper. -/
theorem lemma_15_14 (Z : TranslationSurface) {h : ℕ} (hh : 2 ≤ h)
    (hg : IsAdmissibleAbelianStratum h Z.κ) {p : ℕ} [Fact p.Prime] (x₀ : Z.T₀) :
    Nat.card (Hm x₀ p) = p ^ (2 * h) ∧
    (∀ χ : Hm x₀ p, χ ≠ 1 → ∃ (W : TranslationSurface) (f : W.T₀ → Z.T₀),
      IsCoverOfClass χ W f ∧ ∀ i j, f (W.q₀ i) = Z.q₀ j → W.κ i = Z.κ j) ∧
    ∀ [Fintype {χ : Hm x₀ p // χ ≠ 1}] (Zχ : {χ : Hm x₀ p // χ ≠ 1} → TranslationSurface)
      (f : ∀ χ, (Zχ χ).T₀ → Z.T₀), (∀ χ, IsCoverOfClass χ.1 (Zχ χ) (f χ)) →
      let Φ : TranslationSurface → ℝ → ℝ := fun Y R => ((Y.N R).toNat : ℝ) / R ^ 2
      ((∀ L, Z.N L < ⊤) ∧ ∀ χ L, (Zχ χ).N L < ⊤) ∧
      (∀ (β : ℝ), β = ((p : ℝ) ^ (2 * h - 1) - 1) / ((p : ℝ) ^ (2 * h) - 1) → ∀ R : ℝ, 0 < R →
        (∑ χ, Φ (Zχ χ) R) / Fintype.card {χ : Hm x₀ p // χ ≠ 1} =
          p * β * Φ Z R + (1 - β) / p ^ 2 * Φ Z (R / p)) ∧
      ∀ ρ : ℝ → ℝ, (∀ t, 1 ≤ t → 0 < ρ t ∧ ρ t ≤ 1) → Tendsto ρ atTop (𝓝 0) →
        (∀ χ, ConvergesAtRate (Φ (Zχ χ)) (majorant ρ)) →
        ConvergesAtRate (Φ Z) (majorant ρ) := by
  refine ⟨card_classes hg x₀, fun χ hχ => exists_coverOfClass hg.2.1 χ hχ, ?_⟩
  intro _ Zχ f hW Φ
  have := pathConnected_surface Z.T₀
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hm : Nonempty (Fin Z.m) := ⟨⟨0, hg.2.1⟩⟩
  have hfin : ∀ L, Z.N L < ⊤ := fun L => Sat18Cnt.cylCount_lt_top' Z.inj Z.β L
  have hfinχ : ∀ χ L, (Zχ χ).N L < ⊤ := fun χ L => by
    obtain ⟨𝓛, h𝓛⟩ := Sat13.exists_natural Z.β
    exact (count_coverOfClass hg.2.1 h𝓛 (fun c => Classical.choice (exists_core h𝓛 c)) (hW χ) L).1
  have hM : (0 : ℝ) < Fintype.card {χ : Hm x₀ p // χ ≠ 1} := by
    rw [card_nonzero hg]
    have : (1 : ℝ) < (p : ℝ) ^ (2 * h) := one_lt_pow₀ hp1 (by omega)
    linarith
  have hid : ∀ R, 0 < R → (∑ χ, Φ (Zχ χ) R) / Fintype.card {χ : Hm x₀ p // χ ≠ 1} =
      p * (((p : ℝ) ^ (2 * h - 1) - 1) / ((p : ℝ) ^ (2 * h) - 1)) * Φ Z R +
        (1 - ((p : ℝ) ^ (2 * h - 1) - 1) / ((p : ℝ) ^ (2 * h) - 1)) / (p : ℝ) ^ 2 *
          Φ Z (R / p) := fun R hR => by
    simp only [Φ]
    rw [← Finset.sum_div, average_covers hg hW R]
    field_simp
  refine ⟨⟨hfin, hfinχ⟩, fun β hβ R hR => by rw [hβ]; exact hid R hR, fun ρ hρ _ hc => ?_⟩
  have : Nonempty {χ : Hm x₀ p // χ ≠ 1} := Fintype.card_pos_iff.1 (by exact_mod_cast hM)
  refine convergesAtRate_of_cyclic_average hρ (Φχ := fun χ => Φ (Zχ χ)) hp.two_le hh hid hc
    fun a b ha => ⟨(Z.N b).toNat / a ^ 2, fun R hR => ?_⟩
  have hR0 : 0 < R := ha.trans_le hR.1
  have h1 : (Z.N R).toNat ≤ (Z.N b).toNat := by
    refine ENat.toNat_le_toNat ?_ (hfin b).ne
    exact encard_le_encard fun c hc => (show _ ≤ R from hc).trans hR.2
  simp only [Φ]
  rw [abs_of_nonneg (by positivity)]
  gcongr
  exact hR.1

/-- the hypotheses can be satisfied, also with the zeros as the only marked points: the L-shaped
surface of genus two -/
theorem lemma_15_14_not_empty : ∃ Z : TranslationSurface,
    IsAdmissibleAbelianStratum 2 Z.κ ∧ ∀ i, 1 ≤ Z.κ i :=
  let D : PolySystem.Dims := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
  ⟨(Sat19.LSurf.lSurf D).toTranslationSurface, isAdmissibleAbelianStratum_genusTwo,
    (Sat19.LSurf.ordinary D).2⟩

end Paper
end RationalBilliards
