/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C33_TilingGivesSurface
import RationalBilliards.Strata.C31_SquareTiledCount
import RationalBilliards.Strata.C29_LatticeCount
import RationalBilliards.Strata.C25_Components

/-!
# Construction of a stratum, 34: the volume is finite

`HasTiles p₀ κ`: every structure with Gaussian integral relative periods has a tiling by unit
squares.

* **`count_gauss`**: at most `K N ^ (s + 1)` points of the space `Sp` are structures with Gaussian
  integral periods and area at most `N`, `s = Σ (κ_i + 1)`: such a structure is a square-tiled
  surface with at most `N` squares, given up to isomorphism by one of `K N ^ (s + 1)` codes
  (`Strata/C31_SquareTiledCount.lean`), and at most `3 ^ (d²)` points of `Sp` have isomorphic
  surfaces (level three);
* **`finiteVolume_cp`**: so a component has finite volume, if `s + 1 ≤ d` (equality holds);
* **`mvInput`**: the Masur–Veech measure exists: the field `exists_masurVeechMeasure` of the class.

The count of square-tiled surfaces instead of the original proofs of H. Masur and W. A. Veech: see
A. Zorich, Square tiled surfaces and Teichmüller volumes of the moduli spaces of abelian
differentials (2002), for the relation of the volume to this count.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat20

open Sec13 Sat12Com Sat13 Sat19

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {d : ℕ} {γ : Fin d → ℝ → S₀} {θ : Fin d → FF S₀}

/-- (D) structures with Gaussian integral periods are square-tiled -/
def HasTiles (p₀ : Fin m → S₀) (κ : Fin m → ℕ) : Prop :=
  ∀ a : TranslationStructure S₀ p₀ κ, Gauss a → ∀ 𝓛 : FlatLoc S₀ (range p₀), IsNatural a 𝓛 →
    Nonempty (Tile a 𝓛)

/-- **the number of the square-tiled surfaces in the space** -/
theorem count_gauss (C : Coord p₀ γ θ) (hT : HasTiles p₀ κ) : ∃ K : ℕ, ∀ N : ℕ, 0 < N →
    ∀ T : Finset (Sp p₀ κ), (∀ y ∈ T, (∃ b, mkS b = y ∧ Gauss b) ∧ ar y ≤ N) →
      T.card ≤ K * N ^ (∑ k, (κ k + 1) + 1) := by
  classical
  have hE : Nonempty (Σ k : Fin m, Fin (κ k + 1)) := ⟨⟨⟨0, C.hm⟩, 0⟩⟩
  obtain ⟨K, hK⟩ := Ori.exists_code (Σ k : Fin m, Fin (κ k + 1))
  refine ⟨K * Fintype.card (Fin d → Fin d → ZMod 3), fun N hN T h => ?_⟩
  obtain ⟨𝒞, _, φ, hc, hφ⟩ := hK N hN
  choose b hb hG using fun y : T => (h y y.2).1
  choose 𝓛 h𝓛 using fun y : T => exists_natural (b y)
  have τ : ∀ y : T, Tile (b y) (𝓛 y) := fun y => (hT _ (hG y) _ (h𝓛 y)).some
  let O : ∀ y : T, Ori (Σ k : Fin m, Fin (κ k + 1)) := fun y => (τ y).ori C.inj
  have hO : ∀ y, Fintype.card (O y).I ≤ N := fun y => by
    have h1 := (τ y).card_le (h𝓛 y)
    have h2 := (h y y.2).2
    rw [← hb y, ar_mk] at h2
    have h3 : flatArea (b y) ≤ N := by
      rw [← ENNReal.ofReal_toReal (flatArea_lt_top (b y)).ne, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal h2
    have h4 : (Fintype.card (τ y).I : ℝ≥0∞) ≤ N := h1.trans h3
    exact_mod_cast h4
  let ψ : T → 𝒞 := fun y => φ (O y)
  have hr : ∀ y : T, ∃ z : T, ψ z = ψ y := fun y => ⟨y, rfl⟩
  -- a representative for each code
  let ρ : 𝒞 → Option T := fun c => if h : ∃ z, ψ z = c then some h.choose else none
  have hρ : ∀ y : T, ∃ z : T, ρ (ψ y) = some z ∧ ψ z = ψ y := fun y => by
    have h1 : ∃ z, ψ z = ψ y := ⟨y, rfl⟩
    exact ⟨h1.choose, dite_eq_left h1, h1.choose_spec⟩
  choose z hz hzψ using hρ
  have hzz : ∀ x y, ψ x = ψ y → z x = z y := fun x y hxy =>
    Option.some_injective _ (by rw [← hz, ← hz, hxy])
  choose f hf using fun y : T => Tile.aff_of_iso (τ := τ y) (τ' := τ (z y)) C.inj (h𝓛 y) (h𝓛 (z y))
    (hφ _ _ (hO y) (hO (z y)) (hzψ y).symm)
  let M : T → 𝒞 × (Fin d → Fin d → ZMod 3) :=
    fun y => (ψ y, fun i j => ((Mt γ θ (f y) i j : ℤ) : ZMod 3))
  have hM : Function.Injective M := by
    intro x y hxy
    have h0 : ψ x = ψ y := congrArg Prod.fst hxy
    have h3 : (fun i j => ((Mt γ θ (f x) i j : ℤ) : ZMod 3)) =
        fun i j => ((Mt γ θ (f y) i j : ℤ) : ZMod 3) := congrArg Prod.snd hxy
    have hy := hf y
    rw [← hzz x y h0] at hy
    have h1 := aff_trans (hf x) (aff_symm hy)
    have h2 := C.dv_mt (hf x) hy fun i j => by
      rw [Matrix.sub_apply]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 (congrFun (congrFun h3 i) j).symm
    apply Subtype.ext
    rw [← hb x, ← hb y]
    exact mkS_eq.2 ⟨_, h1, C.lev_of_mt h1 h2⟩
  have h5 := Fintype.card_le_of_injective M hM
  rw [Fintype.card_coe, Fintype.card_prod] at h5
  have h6 : Fintype.card (Σ k : Fin m, Fin (κ k + 1)) = ∑ k, (κ k + 1) := by simp
  rw [h6] at hc
  calc T.card ≤ _ := h5
    _ ≤ (K * N ^ (∑ k, (κ k + 1) + 1)) * Fintype.card (Fin d → Fin d → ZMod 3) :=
        Nat.mul_le_mul_right _ hc
    _ = _ := by ring

/-- a lattice point of scale `1 / n`, multiplied by `n`, is a structure with Gaussian integral
periods -/
lemma gauss_of_lat (C : Coord p₀ γ θ) (x₀ : Sp p₀ κ) {n : ℕ} (hn : 0 < (n : ℝ)) {x : Cp C x₀}
    (hx : IsLat d n x) : ∃ b, mkS b = rsm C.inj ⟨n, hn⟩ x.1 ∧ Gauss b := by
  obtain ⟨_, ⟨e, he, rfl⟩, hxe, hL⟩ := hx
  rw [cch_source] at hxe
  obtain ⟨a, ε, ρ, B, hB, hρ, hρε, hs, hp⟩ := he
  obtain ⟨v, hv, hvx⟩ := hs ▸ hxe
  have hvx : mkS (B v) = x.1 := hvx
  refine ⟨scl C.inj ⟨n, hn⟩ (B v), by rw [← hvx, rsm_mk], fun δ hδ => ?_⟩
  have h1 : ∀ j, ∃ k l : ℤ, (n : ℂ) * fP (cv (B v)) (γ j) = k + l * Complex.I := fun j => by
    obtain ⟨k, hk⟩ := hL (Sum.inl j)
    obtain ⟨l, hl⟩ := hL (Sum.inr j)
    have hk' : (n : ℝ) * (e x.1 j).re = k := hk
    have hl' : (n : ℝ) * (e x.1 j).im = l := hl
    have h2 : e x.1 j = fP (cv (B v)) (γ j) := by rw [← hvx, hp v hv]; rfl
    rw [h2] at hk' hl'
    refine ⟨k, l, Complex.ext ?_ ?_⟩
    · simpa using hk'
    · simpa using hl'
  choose k l hkl using h1
  obtain ⟨h3, h4⟩ := C.expand hδ
  choose u hu using h3
  refine ⟨∑ j, u j * k j, ∑ j, u j * l j, ?_⟩
  rw [cv_scl, fP_smul, h4 _ (isCl_cv _), Finset.mul_sum]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h5 := hkl j
  rw [hu]
  linear_combination (u j : ℂ) * h5

/-- **the volume of a component is finite** -/
theorem finiteVolume_cp (C : Coord p₀ γ θ) (x₀ : Sp p₀ κ) (hT : HasTiles p₀ κ)
    (hd : ∑ k, (κ k + 1) + 1 ≤ d) : FiniteVolume d (cpAr C x₀) := by
  classical
  obtain ⟨K, hK⟩ := count_gauss C hT
  refine finiteVolume_of_count (C := K) fun n hn T h => ?_
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let r : {r : ℝ // 0 < r} := ⟨n, hn'⟩
  have hinj : Function.Injective fun x : Cp C x₀ => rsm C.inj r x.1 := fun x y hxy => by
    let _ := rsAct (κ := κ) C.inj
    exact Subtype.ext (MulAction.injective r hxy)
  rw [← Finset.card_image_of_injective T hinj]
  refine (hK (n ^ 2) (by positivity) _ fun y hy => ?_).trans ?_
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨h1, h2⟩ := h x hx
    refine ⟨gauss_of_lat C x₀ hn' h2, ?_⟩
    have h3 : ar x.1 < 1 := h1
    rw [ar_rsm]
    push_cast
    have : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    change (n : ℝ) ^ 2 * ar x.1 ≤ (n : ℝ) ^ 2
    nlinarith
  · rw [← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) (by omega))

/-- the dimension of the stratum is the number of the marked corners plus one -/
lemma corners_eq {g m : ℕ} {κ : Fin m → ℕ} (hadm : IsAdmissibleAbelianStratum g κ) :
    ∑ k, (κ k + 1) + 1 = abelianPeriodDim g m := by
  obtain ⟨h1, h2, h3⟩ := hadm
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    abelianPeriodDim]
  omega

/-- **the Masur–Veech measure of a component**: the one field of the class of strata that was an
input -/
theorem mvInput {g : ℕ} {γ : Fin (abelianPeriodDim g m) → ℝ → S₀}
    {θ : Fin (abelianPeriodDim g m) → FF S₀} (hadm : IsAdmissibleAbelianStratum g κ)
    (C : Coord p₀ γ θ) (x₀ : Sp p₀ κ) (hT : HasTiles p₀ κ) : MVInput C x₀ := by
  have hne : Nonempty (Cp C x₀) := ⟨⟨x₀, mem_connectedComponent⟩⟩
  exact exists_masurVeechMeasure (by rw [← corners_eq hadm]; omega)
    (finiteVolume_cp C x₀ hT (corners_eq hadm).le)

end Sat20
end RationalBilliards
