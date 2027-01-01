/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec05_Flags.RelativeCocycleOnStratum
import RationalBilliards.MarkedCover.CoverData

/-!
# The relative cocycle with the full relative kernel

Section 5.1 (tex 1645-1652) splits the entire relative bundle `H¹(S, Σ)` over `𝒱_a` with the full
relative kernel `K_all`: a class is `(v, z)`, `z ∈ K_all` its difference from the harmonic
representative, and the transport is `(v, z) ↦ (A v, z + C v)`.  `Cover.relCocycle` has the kernel
coordinate in the tangent kernel `K` (the `J` coordinates of Section 5.3).  Here is the cocycle with
the kernel coordinate in `K_all`, on the preimage of `B` (consequence (3) of Lemma 5.5, tex
1849-1852):

* `hAll`: the harmonic representative in a coordinate `pA` of `H¹(S, Σ)`, for example one that is
  injective on `K_all`;
* `relAll`: the cocycle `[[A, 0], [C, 1]]` with `C(h, x) = pA (harm(s x) - harm(h s x))`;
* `shear_all`: Lemma 5.2, estimate (5.2), for this shear; `stepTails_all`: the exponential tails.

No `sorry`, no axiom.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace FullKernel

open Dynamics Moduli Thm18 Sat11Top

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {R : ℕ}

private lemma gram_dot' {n k : ℕ} (Y : Matrix (Fin n) (Fin k) ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin k → ℝ) : c ⬝ᵥ ((Yᵀ * H * Y) *ᵥ c) = (Y *ᵥ c) ⬝ᵥ (H *ᵥ (Y *ᵥ c)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- (D) the coordinate `pA` of the relative class of the harmonic representative at `p`, as a
matrix; `L p a` is the harmonic representative of the absolute class `a` at `p` -/
noncomputable def hAll (pA : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin R → ℝ))
    (L : G.Mt → (Fin G.V.N → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)) (p : G.Mt) :
    Matrix (Fin R) (Fin G.V.N) ℝ := LinearMap.toMatrix' (pA ∘ₗ L p)

lemma hAll_mulVec (pA : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin R → ℝ))
    (L : G.Mt → (Fin G.V.N → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)) (p : G.Mt)
    (a : Fin G.V.N → ℝ) : hAll pA L p *ᵥ a = pA (L p a) := by
  rw [hAll, LinearMap.toMatrix'_mulVec]; rfl

open Classical in
/-- (D) the shear on the preimage of `B`, with the kernel coordinate `pA` -/
noncomputable def shearAll (pA : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin R → ℝ))
    (L : G.Mt → (Fin G.V.N → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)) (h : SL(2, ℝ))
    (x : unitAreaLocus A) : Matrix (Fin R) (Fin (G.V.N - 2)) ℝ :=
  if x ∈ G.good then (hAll pA L (G.sec x) - hAll pA L (h • G.sec x)) * G.bframe (G.sec x) else 0

variable {𝔐 : SurfaceModel g κ A} (P : HarmPeriods 𝔐 G)
  (pA : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin R → ℝ))
  (L : G.Mt → (Fin G.V.N → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ))
  (hLP : ∀ p a, L p a = P.harm p a)

section Deck

variable (hD : P.DeckMarking G.ρ)

include hLP hD in
/-- the difference of the harmonic representatives at two points does not depend on the marking -/
theorem hAll_deck_sub (γ : G.Γ) (p q : G.Mt) :
    (hAll pA L (γ • p) - hAll pA L (γ • q)) * G.ρabs γ = hAll pA L p - hAll pA L q := by
  have key : ∀ (p : G.Mt) (a : Fin G.V.N → ℝ), P.harm (γ • p) (G.ρabs γ *ᵥ a) =
      P.inc (G.ρ γ (G.V.vec a 0)) + (P.harm p a - P.inc (G.V.vec a 0)) := by
    intro p a
    obtain ⟨T, hT, hK, h, -⟩ := HarmData.harm_deck hD G.pr_deck γ p a 0
    obtain ⟨f, hf⟩ := ((P.harm_spec p a _).1 rfl).1
    rw [G.absP_ρ, G.V.absP_vec] at h
    rw [← h, hf]
    have e : P.harm p a = P.inc (G.V.vec a 0) + P.kap f := by rw [← hf]; abel
    rw [e, map_add, hT, hK]
  have hv : ∀ a, ((hAll pA L (γ • p) - hAll pA L (γ • q)) * G.ρabs γ) *ᵥ a =
      (hAll pA L p - hAll pA L q) *ᵥ a := by
    intro a
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, hAll_mulVec, hAll_mulVec,
      hAll_mulVec, hAll_mulVec, ← map_sub, ← map_sub, hLP, hLP, hLP, hLP, key p a, key q a]
    congr 1
    abel
  ext i j
  have := congrFun (hv (Pi.single j 1)) i
  simpa using this

include hLP hD in
theorem shearAll_mul (g' h : SL(2, ℝ)) (x : unitAreaLocus A) :
    shearAll pA L (g' * h) x =
      shearAll pA L g' (h • x) * G.balCocycle h x + shearAll pA L h x := by
  by_cases hx : x ∈ G.good
  · have hx2 : h • x ∈ G.good := (G.smul_mem_good_iff h x).2 hx
    simp only [shearAll, hx, hx2, ite_true]
    rw [Matrix.mul_assoc, G.bframe_mul_balCocycle h hx, G.sec_smul_eq h hx,
      ← G.deck_comm (G.deckElt h x)⁻¹ g' (h • G.sec x), ← Matrix.mul_assoc,
      hAll_deck_sub P pA L hLP hD, mul_smul, ← Matrix.add_mul]
    congr 1
    abel
  · have hx2 : h • x ∉ G.good := fun h' => hx ((G.smul_mem_good_iff h x).1 h')
    simp only [shearAll, hx, hx2, ite_false, Matrix.zero_mul, add_zero]

variable (hLc : ∀ a, Continuous fun p => L p a)

include hLc in
theorem measurable_shearAll (h : SL(2, ℝ)) : Measurable (shearAll pA L h) := by
  classical
  have hh : Continuous (hAll pA L) := by
    refine continuous_matrix fun i j => ?_
    have h1 : Continuous fun p => pA (L p (Pi.single j 1)) :=
      pA.continuous_of_finiteDimensional.comp (hLc _)
    exact ((continuous_apply i).comp h1).congr fun p => by
      simp [hAll, LinearMap.toMatrix'_apply]
  have hc : Continuous fun p : G.Mt => hAll pA L p - hAll pA L (h • p) :=
    hh.sub (hh.comp (G.continuous_smul_const h))
  have hM : Measurable fun x : unitAreaLocus A =>
      (hAll pA L (G.sec x) - hAll pA L (h • G.sec x)) * G.bframe (G.sec x) :=
    measurable_matrix_mul (hc.measurable.comp G.sec_meas) (G.bframe_meas.comp G.sec_meas)
  have e : shearAll pA L h = Set.piecewise G.good (fun x : unitAreaLocus A =>
      (hAll pA L (G.sec x) - hAll pA L (h • G.sec x)) * G.bframe (G.sec x)) (fun _ => 0) := by
    funext x
    by_cases hx : x ∈ G.good
    · simp [shearAll, hx, Set.piecewise]
    · simp [shearAll, hx, Set.piecewise]
  rw [e]
  exact hM.piecewise G.measurableSet_good measurable_const

/-- (D) **the relative cocycle on the preimage of `B` in the entire relative bundle**, with the
kernel coordinate `pA` (tex 1645-1652, 1849-1852) -/
noncomputable def relAll : RelCocycle (unitAreaLocus A) (G.V.N - 2) R where
  A := G.balCocycle
  A_mul := G.balCocycle_mul
  A_one := G.balCocycle_one
  A_meas := G.measurable_balCocycle
  J := G.V.Jb
  J_orth := G.V.Jb_orth
  A_symp := G.balCocycle_symp
  Cu := G.relCocycle.Cu
  A_bdd_a := G.relCocycle.A_bdd_a
  C := shearAll pA L
  C_mul := shearAll_mul P pA L hLP hD
  C_meas := measurable_shearAll pA L hLc

end Deck

include hLP in
/-- **Lemma 5.2, estimate (5.2)** (tex 1654-1658) for the shear in the entire relative bundle -/
theorem shear_all : ∃ Cs : ℝ, ∀ (h : SL(2, ℝ)) (p : G.Mt) (a : Fin G.V.N → ℝ),
    ((hAll pA L p - hAll pA L (h • p)) *ᵥ a) ⬝ᵥ ((hAll pA L p - hAll pA L (h • p)) *ᵥ a) *
        (rsys 𝔐 (G.pr p) * rsys 𝔐 (G.pr (h • p)) ^ 2) ^ 2 ≤
      (Cs * entrySum h.val * (rsys 𝔐 (G.pr p) + rsys 𝔐 (G.pr (h • p)))) ^ 2 *
        (a ⬝ᵥ (G.hodgeG p *ᵥ a)) := by
  classical
  obtain ⟨C₁, hC₁, h₁⟩ := P.harm_le
  obtain ⟨C₂, hC₂, h₂⟩ := HarmPeriods.joins 𝔐 μ
  let T : (Fin m → ℝ) →ₗ[ℝ] (Fin R → ℝ) := pA ∘ₗ P.kap
  let M : ℝ := ∑ k, ∑ j, |T (Pi.single j 1) k|
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨((R : ℝ) + 1) * M * (C₁ * C₂), fun h p a => ?_⟩
  set r₁ := rsys 𝔐 (G.pr p) with hr₁
  set r₂ := rsys 𝔐 (G.pr (h • p)) with hr₂
  set q := a ⬝ᵥ (G.hodgeG p *ᵥ a) with hq
  have hq0 : 0 ≤ q := by
    have := G.quad_hodgeG_nonneg p (G.V.incl a)
    rwa [G.quad_incl] at this
  rcases (HarmPeriods.rsys_nonneg 𝔐 (G.pr p)).eq_or_lt with h0 | hp
  · rw [← hr₁] at h0
    rw [← h0]
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  rcases (HarmPeriods.rsys_nonneg 𝔐 (G.pr (h • p))).eq_or_lt with h0 | hp'
  · rw [← hr₂] at h0
    rw [← h0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  set s := RelFlat.sz h
  have hs : 0 ≤ s := zero_le_one.trans (RelFlat.one_le_sz h)
  set B := C₁ * C₂ * s * √q * ((r₁⁻¹ + r₂⁻¹) * r₂⁻¹) with hB
  have hB0 : 0 ≤ B := by positivity
  -- the difference of the representatives is the coboundary of `f`, and its values are at most `B`
  obtain ⟨f, hf⟩ := P.exists_diff p (h • p) a
  have hz : (hAll pA L p - hAll pA L (h • p)) *ᵥ a = T f := by
    rw [Matrix.sub_mulVec, hAll_mulVec, hAll_mulVec, hLP, hLP, ← map_sub, hf]; rfl
  have hval : ∀ i j, |f j - f i| ≤ B := by
    intro i j
    obtain ⟨γ, hγ, L, hL, hlen, hLr⟩ := h₂ (G.pr (h • p)) (G.pr_mem _) i j
    have e : |f j - f i| ≤ (C₁ * s * √q * (r₁⁻¹ + r₂⁻¹)) * L := by
      refine Sat12Com.chain_le _ 𝔐.spec.1 (by positivity) (fun k l γ' hγ' L' hL' hlen' => ?_) hγ hL
        hlen
      have e' := P.eval_le hC₁ h₁ h p a hγ' hL' hlen' hp hp'
      rw [hf, P.ev_kap _ k l γ' hγ'] at e'
      exact e'.trans (le_of_eq (by ring))
    refine (e.trans (le_of_eq (by ring :
      _ = C₁ * L * s * √q * (r₁⁻¹ + r₂⁻¹)))).trans ?_
    have hL' : L ≤ C₂ * r₂⁻¹ := by rwa [← div_eq_mul_inv, le_div_iff₀ hp']
    calc C₁ * L * s * √q * (r₁⁻¹ + r₂⁻¹) ≤ C₁ * (C₂ * r₂⁻¹) * s * √q * (r₁⁻¹ + r₂⁻¹) := by gcongr
      _ = B := by rw [hB]; ring
  -- the kernel coordinate
  have hk : ∀ k, |T f k| ≤ M * B := by
    intro k
    rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨i₀⟩⟩
    · rw [Subsingleton.elim f 0, map_zero, Pi.zero_apply, abs_zero]
      positivity
    have e1 : T f = T fun j => f j - f i₀ := by
      show pA (P.kap f) = pA (P.kap _)
      rw [P.kap_sub_const p]
    have e2 : (fun j => f j - f i₀) = ∑ j, (f j - f i₀) • (Pi.single j (1 : ℝ) : Fin m → ℝ) := by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e1, e2, map_sum, Finset.sum_apply]
    calc |∑ j, T ((f j - f i₀) • (Pi.single j (1 : ℝ) : Fin m → ℝ)) k|
        ≤ ∑ j, |T ((f j - f i₀) • (Pi.single j (1 : ℝ) : Fin m → ℝ)) k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |T (Pi.single j 1) k| * B := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (hval i₀ j) (abs_nonneg _)
      _ = (∑ j, |T (Pi.single j 1) k|) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ M * B := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun k => ∑ j, |T (Pi.single j 1) k|)
            (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ k)) hB0
  have hdot : T f ⬝ᵥ T f ≤ (R : ℝ) * (M * B) ^ 2 := by
    calc T f ⬝ᵥ T f ≤ ∑ _k : Fin R, (M * B) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hk k) 2
      _ = _ := by simp
  rw [hz]
  have hr : (R : ℝ) ≤ ((R : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith
  have hBr : B * (r₁ * r₂ ^ 2) = C₁ * C₂ * s * √q * (r₁ + r₂) := by
    have n₁ : r₁ ≠ 0 := hp.ne'
    have n₂ : r₂ ≠ 0 := hp'.ne'
    rw [hB]; field_simp; ring
  calc T f ⬝ᵥ T f * (r₁ * r₂ ^ 2) ^ 2
      ≤ (((R : ℝ) + 1) ^ 2 * (M * B) ^ 2) * (r₁ * r₂ ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (hdot.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _))) (sq_nonneg _)
    _ = (((R : ℝ) + 1) * M * (B * (r₁ * r₂ ^ 2))) ^ 2 := by ring
    _ = (((R : ℝ) + 1) * M * (C₁ * C₂) * s * (r₁ + r₂)) ^ 2 * √q ^ 2 := by rw [hBr]; ring
    _ = (((R : ℝ) + 1) * M * (C₁ * C₂) * s * (r₁ + r₂)) ^ 2 * q := by rw [Real.sq_sqrt hq0]
    _ ≤ _ := by
        have := HarmPeriods.sz_le_entrySum h
        gcongr


include hLP in
/-- the one-step logarithmic norm of the shear in terms of the systole radii (Lemma 5.2) -/
theorem log_shear_all_le :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ (x : unitAreaLocus A) (u : ℝ), Real.exp (-u) ≤ rsys 𝔐 x →
      Real.exp (-u) ≤ rsys 𝔐 (SL2.aSL (-1) • x) →
      Real.log (1 + entrySum (shearAll pA L (SL2.aSL (-1)) x)) ≤ c₀ + 3 * u := by
  obtain ⟨Cs, hCs⟩ := shear_all P pA L hLP
  set E := entrySum (SL2.aSL (-1)).val
  set K0 := |Cs| * E
  have hE : 0 ≤ E := entrySum_nonneg _
  have hK0 : 0 ≤ K0 := mul_nonneg (abs_nonneg _) hE
  set K1 : ℝ := 1 + (R : ℝ) * (G.V.N - 2 : ℕ) * K0
  have hK1 : 1 ≤ K1 := by
    have : 0 ≤ (R : ℝ) * (G.V.N - 2 : ℕ) * K0 := by positivity
    simp only [K1]
    linarith
  refine ⟨Real.log K1, Real.log_nonneg hK1, fun x u hux huy => ?_⟩
  have hu : 0 < u := by
    have h1 := hux.trans (rsys_le 𝔐 x)
    by_contra hu
    have : 1 ≤ Real.exp (-u) := Real.one_le_exp_iff.2 (by linarith)
    linarith
  by_cases hx : x ∈ G.good
  swap
  · simp only [shearAll, hx, ite_false]
    have h0 : entrySum (0 : Matrix (Fin R) (Fin (G.V.N - 2)) ℝ) = 0 := by
      simp [entrySum]
    rw [h0, add_zero, Real.log_one]
    linarith [Real.log_nonneg hK1]
  set p := G.sec x
  have hpx : G.pr p = x := G.pr_sec x hx.2
  have hpy : G.pr (SL2.aSL (-1) • p) = SL2.aSL (-1) • x := by rw [G.pr_smul, hpx]
  set rx := rsys 𝔐 x
  set ry := rsys 𝔐 (SL2.aSL (-1) • x)
  have hrx : 0 < rx := (Real.exp_pos _).trans_le hux
  have hry : 0 < ry := (Real.exp_pos _).trans_le huy
  have hrx1 : rx ≤ 1 / 100 := rsys_le 𝔐 x
  have hry1 : ry ≤ 1 / 100 := rsys_le 𝔐 _
  set t := rx * ry ^ 2
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    have : ry ^ 2 ≤ 1 := by nlinarith
    calc t ≤ 1 * 1 := mul_le_mul (by linarith) this (by positivity) zero_le_one
      _ = 1 := one_mul 1
  set Cm := shearAll pA L (SL2.aSL (-1)) x
  have hCm : Cm = (hAll pA L p - hAll pA L (SL2.aSL (-1) • p)) * G.bframe p := by
    simp only [Cm, shearAll, hx, ite_true, p]
  have hentry : ∀ i j, |Cm i j| * t ≤ K0 := by
    intro i j
    have h := hCs (SL2.aSL (-1)) p (G.bframe p *ᵥ Pi.single j 1)
    rw [hpx, hpy] at h
    have h1 : (G.bframe p *ᵥ Pi.single j 1) ⬝ᵥ
        (G.hodgeG p *ᵥ (G.bframe p *ᵥ Pi.single j 1)) = 1 := by
      rw [← gram_dot', G.bframe_orth, Matrix.one_mulVec]
      simp
    rw [h1, mul_one, Matrix.mulVec_mulVec, ← hCm] at h
    have hcol : (Cm i j) ^ 2 ≤ (Cm *ᵥ Pi.single j 1) ⬝ᵥ (Cm *ᵥ Pi.single j 1) := by
      rw [Matrix.mulVec_single_one, dotProduct, sq]
      exact Finset.single_le_sum (f := fun i' => Cmᵀ j i' * Cmᵀ j i')
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    have hsum : (Cs * E * (rx + ry)) ^ 2 ≤ K0 ^ 2 := by
      rw [mul_pow, mul_pow, ← sq_abs Cs]
      have : (rx + ry) ^ 2 ≤ 1 := by nlinarith
      calc |Cs| ^ 2 * E ^ 2 * (rx + ry) ^ 2 ≤ |Cs| ^ 2 * E ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = K0 ^ 2 := by simp only [K0]; ring
    have h2 : (|Cm i j| * t) ^ 2 ≤ K0 ^ 2 := by
      rw [mul_pow, sq_abs]
      calc Cm i j ^ 2 * t ^ 2 ≤ (Cm *ᵥ Pi.single j 1) ⬝ᵥ (Cm *ᵥ Pi.single j 1) * t ^ 2 :=
            mul_le_mul_of_nonneg_right hcol (sq_nonneg _)
        _ ≤ _ := h.trans hsum
    exact (pow_le_pow_iff_left₀ (by positivity) hK0 two_ne_zero).1 h2
  have hES : entrySum Cm * t ≤ (R : ℝ) * (G.V.N - 2 : ℕ) * K0 := by
    unfold entrySum
    rw [Finset.sum_mul]
    calc ∑ i, (∑ j, |Cm i j|) * t ≤ ∑ _i : Fin R, ∑ _j : Fin (G.V.N - 2), K0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ => hentry i j
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hlt : (1 + entrySum Cm) * t ≤ K1 := by
    have := entrySum_nonneg Cm
    nlinarith
  have hpos : 0 < 1 + entrySum Cm := by linarith [entrySum_nonneg Cm]
  have hlog : Real.log (1 + entrySum Cm) + Real.log t ≤ Real.log K1 := by
    rw [← Real.log_mul hpos.ne' ht.ne']
    exact Real.log_le_log (mul_pos hpos ht) hlt
  have hlt' : -(3 * u) ≤ Real.log t := by
    have hx' : -u ≤ Real.log rx := by
      rw [← Real.log_exp (-u)]; exact Real.log_le_log (Real.exp_pos _) hux
    have hy' : -u ≤ Real.log ry := by
      rw [← Real.log_exp (-u)]; exact Real.log_le_log (Real.exp_pos _) huy
    have : Real.log t = Real.log rx + 2 * Real.log ry := by
      simp only [t]
      rw [Real.log_mul hrx.ne' (by positivity), Real.log_pow]
      push_cast
      ring
    rw [this]
    linarith
  linarith


variable (hD : P.DeckMarking G.ρ) (hLc : ∀ a, Continuous fun p => L p a)

/-- **Lemma 5.2, last assertion**, for the shear in the entire relative bundle: exponential tails of
the one-step logarithmic norms -/
theorem stepTails_all (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (Good : Measure (unitAreaLocus A) → Prop)
    (hGood_prob : ∀ ρ, Good ρ → IsProbabilityMeasure ρ)
    (hGood_map : ∀ ρ, Good ρ → Good (ρ.map fun x => SL2.aSL (-1) • x))
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hmom : ∀ ρ, Good ρ → ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂ρ ≤ M) :
    (relAll P pA L hLP hD hLc).StepTails Good := by
  obtain ⟨c₀, -, hc₀⟩ := log_shear_all_le P pA L hLP
  refine ⟨2 * (1000 * (M.toReal + 1)) * Real.exp (c₀ / 2), 1 / 2, by norm_num,
    fun ρ hρ t _ => ?_⟩
  have := hGood_prob ρ hρ
  set u := (t - c₀) / 3
  have hf : Measurable fun x : unitAreaLocus A => SL2.aSL (-1) • x :=
    (continuous_const_smul _).measurable
  have hsub : {x | t < Real.log (1 + entrySum ((relAll P pA L hLP hD hLc).C (SL2.aSL (-1)) x))} ⊆
      {x | rsys 𝔐 x < Real.exp (-u)} ∪
        (fun x => SL2.aSL (-1) • x) ⁻¹' {y | rsys 𝔐 y < Real.exp (-u)} := by
    intro x hx
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, mem_preimage, not_or, not_lt] at hn
    have h := hc₀ x u hn.1 hn.2
    have hx' : t < Real.log (1 + entrySum (shearAll pA L (SL2.aSL (-1)) x)) := hx
    simp only [u] at h
    linarith
  have hmap := hGood_prob _ (hGood_map ρ hρ)
  have hT1 := measureReal_rsys_lt_le hg hκ 𝔐 ρ hM (hmom ρ hρ) u
  have hT2 := measureReal_rsys_lt_le hg hκ 𝔐 _ hM (hmom _ (hGood_map ρ hρ)) u
  have hpre : ρ.real ((fun x => SL2.aSL (-1) • x) ⁻¹' {y | rsys 𝔐 y < Real.exp (-u)}) ≤
      (ρ.map fun x => SL2.aSL (-1) • x).real {y | rsys 𝔐 y < Real.exp (-u)} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hf.aemeasurable _)
  calc _ ≤ ρ.real ({x | rsys 𝔐 x < Real.exp (-u)} ∪
        (fun x => SL2.aSL (-1) • x) ⁻¹' {y | rsys 𝔐 y < Real.exp (-u)}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ 2 * (1000 * (M.toReal + 1)) * Real.exp (-(3 / 2) * u) := by linarith
    _ = _ := by
        have e : Real.exp (-(3 / 2) * u) = Real.exp (c₀ / 2) * Real.exp (-(1 / 2) * t) := by
          rw [← Real.exp_add]
          congr 1
          simp only [u]
          ring
        rw [e]
        ring


end FullKernel
end RationalBilliards
