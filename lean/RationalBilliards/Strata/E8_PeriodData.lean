/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.E7_AreaNearSquareTiled

/-!
# Every surface, 8: period data on every square-tiled surface

* `SqSys.expand`: a complex cocycle in a symplectic basis; `SqSys.area_alg`: the sum over the
  squares of `Tile.area_eq` is the Riemann bilinear form;
* `Tile.exists_loop`: loops at a marked point with the integrals `cup (cc ξ) ψ`;
* **`Tile.exists_coord`**: period data `Coord p₀ γ θ` with `2 g + m - 1` paths, whose dual forms are
  forms of integral cocycles; the first `2 g` paths are loops dual to a symplectic basis.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold ComplexConjugate

namespace RationalBilliards
namespace Sat20

open Sec13 Sat12Com Sat13 Sat18 Sat19

set_option linter.unusedSectionVars false

/-! ### Complex cocycles -/

namespace SqSys

variable {I V : Type} (S : SqSys I V) [Fintype I]

/-- (D) an integral cochain as a complex one -/
def cst (φ : (I → ℤ) × (I → ℤ)) : (I → ℂ) × (I → ℂ) :=
  (fun i => (φ.1 i : ℂ), fun i => (φ.2 i : ℂ))

lemma cst_mem {φ : (I → ℤ) × (I → ℤ)} (h : φ ∈ S.Zc ℤ) : cst φ ∈ S.Zc ℂ := fun i => by
  have := h i
  simp only [cst]; exact_mod_cast this

lemma cup_cst (φ ψ : (I → ℤ) × (I → ℤ)) : S.cup (cst φ) (cst ψ) = (S.cup φ ψ : ℤ) := by
  simp only [cup, cst]; push_cast; rfl

lemma cst_cob (h : V → ℤ) : cst (S.cob h) = S.cob fun v => (h v : ℂ) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [cst, cob]

/-- (D) the cup product on the right as a linear map -/
def cupR (φ : (I → ℂ) × (I → ℂ)) : ((I → ℂ) × (I → ℂ)) →ₗ[ℂ] ℂ where
  toFun := S.cup φ
  map_add' := S.cup_add_right φ
  map_smul' c ψ := S.cup_smul_right c φ ψ

/-- (D) the cup product on the left as a linear map -/
def cupL (ψ : (I → ℂ) × (I → ℂ)) : ((I → ℂ) × (I → ℂ)) →ₗ[ℂ] ℂ where
  toFun φ := S.cup φ ψ
  map_add' φ φ' := S.cup_add_left φ φ' ψ
  map_smul' c φ := S.cup_smul_left c φ ψ

/-- the cup product is alternating on complex cocycles -/
lemma cup_selfC {φ : (I → ℂ) × (I → ℂ)} (h : φ ∈ S.Zc ℂ) : S.cup φ φ = 0 := by
  have e1 : ∑ i, φ.1 (S.u i) ^ 2 = ∑ i, φ.1 i ^ 2 := Equiv.sum_comp S.u fun i => φ.1 i ^ 2
  have e2 : ∑ i, φ.2 (S.r i) ^ 2 = ∑ i, φ.2 i ^ 2 := Equiv.sum_comp S.r fun i => φ.2 i ^ 2
  have h1 : 2 * S.cup φ φ =
      ∑ i, (φ.1 (S.u i) ^ 2 - φ.1 i ^ 2) - ∑ i, (φ.2 (S.r i) ^ 2 - φ.2 i ^ 2) := by
    rw [cup, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := h i
    have h3 : φ.1 (S.u i) = φ.1 i + φ.2 (S.r i) - φ.2 i := by linear_combination -h2
    rw [h3]; ring
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, e1, e2] at h1
  simpa using h1

lemma cup_anti {φ ψ : (I → ℂ) × (I → ℂ)} (h : φ ∈ S.Zc ℂ) (h' : ψ ∈ S.Zc ℂ) :
    S.cup φ ψ = -S.cup ψ φ := by
  have h1 := S.cup_selfC ((S.Zc ℂ).add_mem h h')
  rw [cup_add_left, cup_add_right, cup_add_right, S.cup_selfC h, S.cup_selfC h'] at h1
  linear_combination h1

lemma cob_cup {ψ : (I → ℂ) × (I → ℂ)} (h : ψ ∈ S.Zc ℂ) (f : V → ℂ) : S.cup (S.cob f) ψ = 0 := by
  rw [S.cup_anti (S.cob_mem f) h, S.cup_cob h, neg_zero]

variable {g : ℕ} {A B : Fin g → S.Zc ℤ}

/-- **a complex cocycle in a symplectic basis** -/
theorem expand (hs : ∀ φ : S.Zc ℤ, ∃ h : V → ℤ, φ.1 =
      ∑ k, (S.cup φ.1 (B k).1 • (A k).1 - S.cup φ.1 (A k).1 • (B k).1) + S.cob h)
    {φ : (I → ℂ) × (I → ℂ)} (hφ : φ ∈ S.Zc ℂ) : ∃ h : V → ℂ, φ =
      ∑ k, (S.cup φ (cst (B k).1) • cst (A k).1 - S.cup φ (cst (A k).1) • cst (B k).1) +
        S.cob h := by
  classical
  let T : ((I → ℂ) × (I → ℂ)) →ₗ[ℂ] ((I → ℂ) × (I → ℂ)) :=
    ∑ k, ((S.cupL (cst (B k).1)).smulRight (cst (A k).1) -
      (S.cupL (cst (A k).1)).smulRight (cst (B k).1))
  have hT : ∀ φ, T φ =
      ∑ k, (S.cup φ (cst (B k).1) • cst (A k).1 - S.cup φ (cst (A k).1) • cst (B k).1) :=
    fun φ => by simp only [T, LinearMap.sum_apply]; rfl
  let X : Set ℂ := range φ.1 ∪ range φ.2
  obtain ⟨r, e, L, hL⟩ := exists_coordinates (F := X) ((finite_range _).union (finite_range _))
  have h1 : ∀ i, φ.1 i ∈ AddSubgroup.closure X := fun i =>
    AddSubgroup.subset_closure (Or.inl (mem_range_self i))
  have h2 : ∀ i, φ.2 i ∈ AddSubgroup.closure X := fun i =>
    AddSubgroup.subset_closure (Or.inr (mem_range_self i))
  choose n hn using fun k i => (hL _ (h1 i)).1 k
  choose n' hn' using fun k i => (hL _ (h2 i)).1 k
  have hmem : ∀ k, ((n k, n' k) : (I → ℤ) × (I → ℤ)) ∈ S.Zc ℤ := fun k i => by
    have h3 := congrArg (L k) (hφ i)
    rw [map_add, map_add, hn, hn', hn', hn] at h3
    exact_mod_cast h3
  have hφe : φ = ∑ k, e k • cst (n k, n' k) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · rw [Prod.fst_sum, Finset.sum_apply, (hL _ (h1 i)).2]
      exact Finset.sum_congr rfl fun k _ => by rw [hn]; rfl
    · rw [Prod.snd_sum, Finset.sum_apply, (hL _ (h2 i)).2]
      exact Finset.sum_congr rfl fun k _ => by rw [hn']; rfl
  choose h hh using fun k => hs ⟨_, hmem k⟩
  have hk : ∀ k, cst (n k, n' k) = T (cst (n k, n' k)) + S.cob fun v => (h k v : ℂ) := fun k => by
    have h3 := congrArg cst (hh k)
    have hadd : ∀ x y : (I → ℤ) × (I → ℤ), cst (x + y) = cst x + cst y := fun x y => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [cst]
    have hsub : ∀ x y : (I → ℤ) × (I → ℤ), cst (x - y) = cst x - cst y := fun x y => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [cst]
    have hsmul : ∀ (c : ℤ) (x : (I → ℤ) × (I → ℤ)), cst (c • x) = (c : ℂ) • cst x := fun c x => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [cst]
    have hsum : ∀ f : Fin g → (I → ℤ) × (I → ℤ), cst (∑ k, f k) = ∑ k, cst (f k) := fun f =>
      map_sum (AddMonoidHom.mk' cst hadd) f _
    rw [hadd, hsum, cst_cob] at h3
    rw [hT]
    refine h3.trans ?_
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hsub, hsmul, hsmul, cup_cst, cup_cst]
  refine ⟨fun v => ∑ k, e k * h k v, ?_⟩
  rw [← hT]
  conv_lhs => rw [hφe]
  conv_rhs => rw [hφe]
  rw [map_sum]
  have h4 : S.cob (fun v => ∑ k, e k * (h k v : ℂ)) = ∑ k, e k • S.cob fun v => (h k v : ℂ) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · rw [Prod.fst_sum, Finset.sum_apply]
      simp only [cob, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp; ring
    · rw [Prod.snd_sum, Finset.sum_apply]
      simp only [cob, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp; ring
  rw [h4, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, ← smul_add, ← hk]

/-- a cocycle with zero products with the basis is a coboundary -/
lemma eq_cob (hs : ∀ φ : S.Zc ℤ, ∃ h : V → ℤ, φ.1 =
      ∑ k, (S.cup φ.1 (B k).1 • (A k).1 - S.cup φ.1 (A k).1 • (B k).1) + S.cob h)
    {φ : (I → ℂ) × (I → ℂ)} (hφ : φ ∈ S.Zc ℂ) (hA : ∀ k, S.cup φ (cst (A k).1) = 0)
    (hB : ∀ k, S.cup φ (cst (B k).1) = 0) : ∃ h : V → ℂ, φ = S.cob h := by
  obtain ⟨h, hh⟩ := S.expand hs hφ
  refine ⟨h, hh.trans ?_⟩
  simp [hA, hB]

/-- **the sum over the squares is the Riemann bilinear form** -/
theorem area_alg (hs : ∀ φ : S.Zc ℤ, ∃ h : V → ℤ, φ.1 =
      ∑ k, (S.cup φ.1 (B k).1 • (A k).1 - S.cup φ.1 (A k).1 • (B k).1) + S.cob h)
    {φ : (I → ℂ) × (I → ℂ)} (hφ : φ ∈ S.Zc ℂ) :
    ∑ i, (conj (φ.1 i + (φ.2 (S.r i) - φ.2 i) / 2) * (φ.2 i + (φ.2 (S.r i) - φ.2 i) / 2)).im =
      ∑ k, (conj (S.cup φ (cst (B k).1)) * -S.cup φ (cst (A k).1)).im := by
  let ψ : (I → ℂ) × (I → ℂ) := (fun i => conj (φ.1 i), fun i => conj (φ.2 i))
  have hψ : ψ ∈ S.Zc ℂ := fun i => by
    have := congrArg conj (hφ i)
    simpa [ψ] using this
  have hc : ∀ x : (I → ℤ) × (I → ℤ), S.cup ψ (cst x) = conj (S.cup φ (cst x)) := fun x => by
    simp [cup, cst, ψ, map_sum]
  have h1 : ∑ i, (conj (φ.1 i + (φ.2 (S.r i) - φ.2 i) / 2) *
      (φ.2 i + (φ.2 (S.r i) - φ.2 i) / 2)).im = (S.cup ψ φ).im / 2 := by
    rw [cup, Complex.im_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := hφ i
    have h3 : φ.1 (S.u i) = φ.1 i + φ.2 (S.r i) - φ.2 i := by linear_combination -h2
    rw [h3]
    simp [ψ, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq]
    ring
  obtain ⟨h, hh⟩ := S.expand hs hφ
  have h2 : S.cup ψ φ = ∑ k, (S.cup φ (cst (B k).1) * conj (S.cup φ (cst (A k).1)) -
      S.cup φ (cst (A k).1) * conj (S.cup φ (cst (B k).1))) := by
    have h3 := congrArg (S.cupR ψ) hh
    have h4 : S.cupR ψ (S.cob h) = 0 := S.cup_cob hψ h
    rw [map_add, h4, add_zero, map_sum] at h3
    refine Eq.trans h3 (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_sub, map_smul, map_smul, ← hc, ← hc]
    rfl
  rw [h1, h2, Complex.im_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Complex.mul_im]
  ring

end SqSys

/-! ### Loops -/

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a : TranslationStructure S₀ p₀ κ}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-- the constant loop -/
lemma loop_zero (a : TranslationStructure S₀ p₀ κ) (x : S₀) :
    ∃ γ, IsC1Path x x γ ∧ ∀ ξ : FF S₀, IsCl ξ → fP ξ γ = 0 := by
  obtain ⟨γ, hγ⟩ := exists_path a x x
  obtain ⟨δ, hδ, h⟩ := exists_concat_fP hγ (rev_path hγ)
  exact ⟨δ, hδ, fun ξ hξ => by rw [h ξ hξ, fP_rev hξ hγ.smooth, add_neg_cancel]⟩

/-- multiples of a loop -/
lemma loop_zsmul (a : TranslationStructure S₀ p₀ κ) {x : S₀} {γ : ℝ → S₀} (hγ : IsC1Path x x γ)
    (n : ℤ) : ∃ δ, IsC1Path x x δ ∧ ∀ ξ : FF S₀, IsCl ξ → fP ξ δ = n * fP ξ γ := by
  have key : ∀ γ, IsC1Path x x γ → ∀ n : ℕ,
      ∃ δ, IsC1Path x x δ ∧ ∀ ξ : FF S₀, IsCl ξ → fP ξ δ = n * fP ξ γ := fun γ hγ n => by
    induction n with
    | zero =>
      obtain ⟨δ, hδ, h⟩ := loop_zero a x
      exact ⟨δ, hδ, fun ξ hξ => by rw [h ξ hξ]; simp⟩
    | succ n ih =>
      obtain ⟨δ, hδ, h⟩ := ih
      obtain ⟨δ', hδ', h'⟩ := exists_concat_fP hδ hγ
      exact ⟨δ', hδ', fun ξ hξ => by rw [h' ξ hξ, h ξ hξ]; push_cast; ring⟩
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · obtain ⟨δ, hδ, h⟩ := key γ hγ n
    exact ⟨δ, hδ, fun ξ hξ => by rw [h ξ hξ]; push_cast; rfl⟩
  · obtain ⟨δ, hδ, h⟩ := key _ (rev_path hγ) n
    exact ⟨δ, hδ, fun ξ hξ => by rw [h ξ hξ, fP_rev hξ hγ.smooth]; push_cast; ring⟩

/-- **integral combinations of loops are loops** -/
lemma loop_sum (a : TranslationStructure S₀ p₀ κ) {x : S₀} {ι : Type} (s : Finset ι)
    {γ : ι → ℝ → S₀} (hγ : ∀ i, IsC1Path x x (γ i)) (n : ι → ℤ) :
    ∃ δ, IsC1Path x x δ ∧ ∀ ξ : FF S₀, IsCl ξ → fP ξ δ = ∑ i ∈ s, n i * fP ξ (γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using loop_zero a x
  | insert i s hi ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    obtain ⟨δ', hδ', h'⟩ := loop_zsmul a (hγ i) (n i)
    obtain ⟨δ'', hδ'', h''⟩ := exists_concat_fP hδ' hδ
    exact ⟨δ'', hδ'', fun ξ hξ => by rw [h'' ξ hξ, h' ξ hξ, h ξ hξ, Finset.sum_insert hi]⟩

namespace Tile

variable (Q : Tile a 𝓛)

/-- **a loop for every integral cocycle** -/
theorem exists_loop (hm : 0 < m) (hinj : Function.Injective p₀) (h𝓛 : IsNatural a 𝓛) (x : S₀)
    {ψ : (Q.I → ℤ) × (Q.I → ℤ)} (hψ : ψ ∈ Q.S.Zc ℤ) :
    ∃ γ, IsC1Path x x γ ∧ ∀ ξ : FF S₀, IsCl ξ → fP ξ γ = Q.S.cup (Q.cc ξ) (SqSys.cst ψ) := by
  choose P hP using fun v => exists_path a x (Q.vx v)
  choose b hb hbf using fun i => Q.exists_edge hm hinj h𝓛 i false false true false
  choose l hl hlf using fun i => Q.exists_edge hm hinj h𝓛 i false false false true
  have key : ∀ (v w : Q.V) (β : ℝ → S₀), IsC1Path (Q.vx v) (Q.vx w) β → ∃ δ, IsC1Path x x δ ∧
      ∀ ξ : FF S₀, IsCl ξ → fP ξ δ = fP ξ β - (fP ξ (P w) - fP ξ (P v)) := fun v w β hβ => by
    obtain ⟨δ, hδ, h⟩ := exists_concat_fP (hP v) hβ
    obtain ⟨δ', hδ', h'⟩ := exists_concat_fP hδ (rev_path (hP w))
    exact ⟨δ', hδ', fun ξ hξ => by
      rw [h' ξ hξ, h ξ hξ, fP_rev hξ (hP w).smooth]; ring⟩
  choose b' hb' hbf' using fun i => key _ _ _ (hb i)
  choose l' hl' hlf' using fun i => key _ _ _ (hl i)
  obtain ⟨γ₁, hγ₁, h1⟩ := loop_sum a Finset.univ hb' fun i => ψ.2 (Q.S.r i)
  obtain ⟨γ₂, hγ₂, h2⟩ := loop_sum a Finset.univ hl' fun i => -ψ.1 (Q.S.u i)
  obtain ⟨γ, hγ, h3⟩ := exists_concat_fP hγ₁ hγ₂
  refine ⟨γ, hγ, fun ξ hξ => ?_⟩
  have h4 := Q.S.cob_cup (Q.S.cst_mem hψ) fun v => fP ξ (P v)
  have h5 : Q.S.cup (Q.cc ξ) (SqSys.cst ψ) =
      Q.S.cup (Q.cc ξ) (SqSys.cst ψ) - Q.S.cup (Q.S.cob fun v => fP ξ (P v)) (SqSys.cst ψ) := by
    rw [h4, sub_zero]
  rw [h5, h3 ξ hξ, h1 ξ hξ, h2 ξ hξ, ← Finset.sum_add_distrib, SqSys.cup, SqSys.cup,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbf' i ξ hξ, hlf' i ξ hξ, hbf i ξ hξ, hlf i ξ hξ]
  simp only [cc, SqSys.cob, SqSys.cst, SqSys.cr, SqSys.bs]
  push_cast
  ring

/-- generators from dual forms with integral periods -/
lemma gens_of' {d : ℕ} {γ : Fin d → ℝ → S₀} {θ : Fin d → FF S₀}
    (hγ : ∀ j, Adm p₀ (γ j)) (hθ : Dual p₀ γ θ) (hi : ∀ j δ, Adm p₀ δ → ∃ n : ℤ, fP (θ j) δ = n)
    (hz : ∀ ζ : FF S₀, IsCl ζ → (∀ j, fP ζ (γ j) = 0) → ∀ δ, Adm p₀ δ → fP ζ δ = 0) :
    Gens p₀ γ where
  adm := hγ
  gen δ hδ := by
    choose n hn using fun j => hi j δ hδ
    refine ⟨n, fun ξ hξ => ?_⟩
    have hl : ∀ i, IsCl (θ i) := fun i => (hθ.1 i).1
    have hL := (lin_mem hθ.1 fun j => fP ξ (γ j)).1
    have h2 := hz (ξ + (-1 : ℂ) • lin θ fun j => fP ξ (γ j)) (hξ.add (hL.smul _)) (fun j => by
      rw [fP_add hξ (hL.smul _) (hγ j).1, fP_smul, fP_lin hl _ (hγ j).1]
      simp [hθ.2]) δ hδ
    rw [fP_add hξ (hL.smul _) hδ.1, fP_smul, fP_lin hl _ hδ.1] at h2
    have h3 : ∑ j, (n j : ℂ) * fP ξ (γ j) = ∑ j, fP ξ (γ j) * fP (θ j) δ :=
      Finset.sum_congr rfl fun j _ => by rw [hn, mul_comm]
    rw [h3]
    linear_combination h2

/-- (D) the index set of the period data: the two halves of a symplectic basis, and the arcs to the
other marked points -/
abbrev Ix (g m : ℕ) : Type := (Fin g ⊕ Fin g) ⊕ Fin (m - 1)

lemma exists_ix (g : ℕ) (hm : 0 < m) : ∃ e : Ix g m ≃ Fin (abelianPeriodDim g m),
    (∀ k : Fin g, (e (Sum.inl (Sum.inl k)) : ℕ) = k) ∧
      ∀ k : Fin g, (e (Sum.inl (Sum.inr k)) : ℕ) = g + k := by
  have h : g + g + (m - 1) = abelianPeriodDim g m := by rw [abelianPeriodDim_def]; omega
  refine ⟨((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans (finCongr h),
    fun k => ?_, fun k => ?_⟩
  · simp
  · simp [add_comm]

/-- **period data on a square-tiled surface** -/
theorem exists_coord (hm : 0 < m) (hinj : Function.Injective p₀) (h𝓛 : IsNatural a 𝓛) {g : ℕ}
    {A B : Fin g → Q.S.Zc ℤ} (hAB : ∀ i j, Q.S.cup (A i).1 (B j).1 = if i = j then 1 else 0)
    (hAA : ∀ i j, Q.S.cup (A i).1 (A j).1 = 0) (hBB : ∀ i j, Q.S.cup (B i).1 (B j).1 = 0)
    (hs : ∀ φ : Q.S.Zc ℤ, ∃ h : Q.V → ℤ, φ.1 =
      ∑ k, (Q.S.cup φ.1 (B k).1 • (A k).1 - Q.S.cup φ.1 (A k).1 • (B k).1) + Q.S.cob h) :
    ∃ (γ : Fin (abelianPeriodDim g m) → ℝ → S₀) (θ : Fin (abelianPeriodDim g m) → FF S₀)
      (φ : Fin (abelianPeriodDim g m) → (Q.I → ℤ) × (Q.I → ℤ)), Coord p₀ γ θ ∧
      (∀ k i, ∀ z ∈ Em, Q.pr (θ k) i z = Q.qf (φ k) i z - Q.qf (φ k) i ctr) ∧
      (∀ k, Q.cc (θ k) = SqSys.cst (φ k)) ∧
      ∀ (k : Fin g) (j j' : Fin (abelianPeriodDim g m)), (j : ℕ) = k → (j' : ℕ) = g + k →
        ∀ ξ : FF S₀, IsCl ξ → fP ξ (γ j) = Q.S.cup (Q.cc ξ) (SqSys.cst (B k).1) ∧
          fP ξ (γ j') = -Q.S.cup (Q.cc ξ) (SqSys.cst (A k).1) := by
  classical
  let x : S₀ := p₀ ⟨0, hm⟩
  -- the cocycles of the loops
  let ψ : Fin g ⊕ Fin g → Q.S.Zc ℤ := Sum.elim B fun k => -A k
  let α : Fin g ⊕ Fin g → Q.S.Zc ℤ := Sum.elim A B
  have hanti : ∀ φ φ' : Q.S.Zc ℤ, Q.S.cup φ.1 φ'.1 = -Q.S.cup φ'.1 φ.1 := fun φ φ' => by
    have := Q.S.cup_anti (Q.S.cst_mem φ.2) (Q.S.cst_mem φ'.2)
    rw [SqSys.cup_cst, SqSys.cup_cst] at this
    exact_mod_cast this
  have hneg : ∀ φ φ' : Q.S.Zc ℤ, Q.S.cup φ.1 (-φ').1 = -Q.S.cup φ.1 φ'.1 := fun φ φ' => by
    have := Q.S.cup_smul_right (-1) φ.1 φ'.1
    rw [Submodule.coe_neg, ← neg_one_smul ℤ φ'.1, this]; ring
  have hαψ : ∀ i j, Q.S.cup (α i).1 (ψ j).1 = if i = j then 1 else 0 := by
    rintro (i | i) (j | j)
    · simpa [α, ψ] using hAB i j
    · simp only [α, ψ, Sum.elim_inl, Sum.elim_inr]
      rw [hneg, hAA]; simp
    · simpa [α, ψ] using hBB i j
    · simp only [α, ψ, Sum.elim_inr]
      rw [hneg, hanti, hAB, neg_neg]; simp [eq_comm]
  choose γl hγl hγlf using fun j => Q.exists_loop hm hinj h𝓛 x (ψ j).2
  choose θl hθl hθlp hθlc using fun j => Q.exists_form hm hinj h𝓛 (α j).2
  -- the arcs
  let mk : Fin (m - 1) → Fin m := fun k => ⟨k + 1, by have := k.2; omega⟩
  have hmk : Function.Injective mk := fun k l h => by
    have := congrArg Fin.val h
    simp only [mk] at this
    exact Fin.ext (by omega)
  have hmk0 : ∀ k, mk k ≠ ⟨0, hm⟩ := fun k h => by
    have := congrArg Fin.val h
    simp [mk] at this
  choose vm hvm using Q.marked
  have hvmi : Function.Injective vm := fun k l h => hinj (by rw [← hvm, ← hvm, h])
  let η : Fin (m - 1) → Q.V → ℤ := fun k v => if v = vm (mk k) then 1 else 0
  choose θa hθa hθap hθac using fun k => Q.exists_form hm hinj h𝓛 (Q.S.cob_mem (η k))
  choose P hP using fun k => exists_path a x (p₀ (mk k))
  have hPA : ∀ k, Adm p₀ (P k) := fun k =>
    ⟨(hP k).smooth, ⟨_, (hP k).left.symm⟩, ⟨_, (hP k).right.symm⟩⟩
  choose n hn using fun k j => (hθl j).2 _ (hPA k)
  choose δ hδ hδf using fun k => loop_sum a Finset.univ hγl fun j => -n k j
  choose γa hγa hγaf using fun k => exists_concat_fP (hδ k) (hP k)
  have hll : ∀ i j, fP (θl i) (γl j) = if i = j then 1 else 0 := fun i j => by
    rw [hγlf j _ (hθl i).1.1, hθlc i]
    have := SqSys.cup_cst Q.S (α i).1 (ψ j).1
    rw [hαψ] at this
    refine this.trans ?_
    split_ifs <;> simp
  have hla : ∀ i k, fP (θl i) (γa k) = 0 := fun i k => by
    rw [hγaf k _ (hθl i).1.1, hδf k _ (hθl i).1.1, hn]
    simp [hll]
  have hal : ∀ k j, fP (θa k) (γl j) = 0 := fun k j => by
    rw [hγlf j _ (hθa k).1.1, hθac k]
    have h1 := Q.S.cob_cup (Q.S.cst_mem (ψ j).2) fun v => (η k v : ℂ)
    rwa [← SqSys.cst_cob] at h1
  have haa : ∀ k l, fP (θa k) (γa l) = if k = l then 1 else 0 := fun k l => by
    obtain ⟨f, hf, hfv⟩ := Q.exists_prim hm hinj h𝓛 (hθa k).1.1 (h := fun v => (η k v : ℂ))
      ((hθac k).trans (Q.S.cst_cob (η k)))
    rw [fP_of_prim (hθa k).1.1 (hγa l).smooth fun t _ => hf _, (hγa l).left, (hγa l).right,
      show x = p₀ ⟨0, hm⟩ from rfl, ← hvm, ← hvm, hfv, hfv]
    have e1 : (vm ⟨0, hm⟩ = vm (mk k)) ↔ False :=
      iff_false_intro fun h => hmk0 k (hvmi h).symm
    have e2 : (vm (mk l) = vm (mk k)) ↔ k = l :=
      ⟨fun h => (hmk (hvmi h)).symm, fun h => by rw [h]⟩
    simp only [η]
    rw [ite_congr e2.eq (fun _ => rfl) (fun _ => rfl),
      ite_congr e1.eq (fun _ => rfl) (fun _ => rfl)]
    by_cases h : k = l <;> simp [h]
  -- all together
  obtain ⟨e, he1, he2⟩ := exists_ix g hm
  let γ' : Ix g m → ℝ → S₀ := Sum.elim γl γa
  let θ' : Ix g m → FF S₀ := Sum.elim θl θa
  let φ' : Ix g m → (Q.I → ℤ) × (Q.I → ℤ) := Sum.elim (fun j => (α j).1) fun k => Q.S.cob (η k)
  have hθ' : ∀ j, Intg p₀ (θ' j) := by
    rintro (j | k)
    exacts [hθl j, hθa k]
  have hγ' : ∀ j, Adm p₀ (γ' j) := by
    rintro (j | k)
    · exact ⟨(hγl j).smooth, ⟨_, (hγl j).left.symm⟩, ⟨_, (hγl j).right.symm⟩⟩
    · exact ⟨(hγa k).smooth, ⟨_, (hγa k).left.symm⟩, ⟨_, (hγa k).right.symm⟩⟩
  have hdual : ∀ i j, fP (θ' i) (γ' j) = if i = j then 1 else 0 := by
    rintro (i | i) (j | j)
    · simpa [θ', γ'] using hll i j
    · simpa [θ', γ'] using hla i j
    · simpa [θ', γ'] using hal i j
    · simpa [θ', γ'] using haa i j
  have hD : Dual p₀ (fun j => γ' (e.symm j)) fun j => θ' (e.symm j) :=
    ⟨fun j => (hθ' _).1, fun i j => by rw [hdual]; simp⟩
  have hper : ∀ (k : Fin g) (ξ : FF S₀), IsCl ξ →
      fP ξ (γ' (Sum.inl (Sum.inl k))) = Q.S.cup (Q.cc ξ) (SqSys.cst (B k).1) ∧
        fP ξ (γ' (Sum.inl (Sum.inr k))) = -Q.S.cup (Q.cc ξ) (SqSys.cst (A k).1) :=
    fun k ξ hξ => by
    refine ⟨hγlf (Sum.inl k) ξ hξ, (hγlf (Sum.inr k) ξ hξ).trans ?_⟩
    have h1 : SqSys.cst (ψ (Sum.inr k)).1 = (-1 : ℂ) • SqSys.cst (A k).1 := by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [SqSys.cst, ψ]
    rw [h1, SqSys.cup_smul_right]; ring
  have hp1 : ∀ j i, ∀ z ∈ Em, Q.pr (θ' j) i z = Q.qf (φ' j) i z - Q.qf (φ' j) i ctr := by
    rintro (j | k)
    exacts [hθlp j, hθap k]
  have hp2 : ∀ j, Q.cc (θ' j) = SqSys.cst (φ' j) := by
    rintro (j | k)
    exacts [hθlc j, hθac k]
  refine ⟨fun j => γ' (e.symm j), fun j => θ' (e.symm j), fun j => φ' (e.symm j),
    ⟨hm, hinj, ?_, hD⟩, fun j => ?_, fun j => ?_, fun k j j' hj hj' ξ hξ => ?_⟩
  · refine gens_of' (fun j => hγ' _) hD (fun j => (hθ' _).2) fun ζ hζ h0 δ hδ => ?_
    have h0' : ∀ j, fP ζ (γ' j) = 0 := fun j => by simpa using h0 (e j)
    obtain ⟨h, hh⟩ := Q.S.eq_cob hs (Q.cc_mem hm hinj h𝓛 hζ)
      (fun k => by
        have := (hper k ζ hζ).2
        rw [h0'] at this
        exact neg_eq_zero.1 this.symm)
      fun k => by rw [← (hper k ζ hζ).1]; exact h0' _
    obtain ⟨f, hf, hfv⟩ := Q.exists_prim hm hinj h𝓛 hζ hh
    have hc : ∀ k, f (p₀ k) = f x := fun k => by
      by_cases hk : k = ⟨0, hm⟩
      · rw [hk]
      · obtain ⟨l, rfl⟩ : ∃ l, mk l = k := by
          have h1 : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
          have h2 := k.2
          exact ⟨⟨k - 1, by omega⟩, Fin.ext (by simp only [mk]; omega)⟩
        have h1 : fP ζ (γa l) = 0 := h0' (Sum.inr l)
        rw [fP_of_prim hζ (hγa l).smooth fun t _ => hf _, (hγa l).left, (hγa l).right] at h1
        exact sub_eq_zero.1 h1
    rw [fP_of_prim hζ hδ.1 fun t _ => hf _]
    obtain ⟨-, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hδ
    rw [← hi, ← hj]
    linear_combination hc j - hc i
  · exact hp1 _
  · exact hp2 _
  · have h1 : e.symm j = Sum.inl (Sum.inl k) := by
      rw [Equiv.symm_apply_eq]; exact Fin.ext (by rw [he1, hj])
    have h2 : e.symm j' = Sum.inl (Sum.inr k) := by
      rw [Equiv.symm_apply_eq]; exact Fin.ext (by rw [he2, hj'])
    simp only [h1, h2]
    exact hper k ξ hξ

end Tile

end Sat20
end RationalBilliards
