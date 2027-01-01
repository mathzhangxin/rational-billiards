/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.ReturnMatrixContinuation

/-!
# The number of first matrices

Paper, tex 3943–3947: "At a first visit of index `l`, send the initial cells outright and
subdivide the two terminal rows at scale `O(e^{-2l})` to specify the first matrix by continuation.
This costs the same linear rate, plus a fixed parameter cost once."

`exists_card_first`: for a compact set `L₁` of marked points at time zero and a compact set `L₂` of
regular marked points there is a constant `C` such that the sources with their marked point at time
zero in `L₁` and at time `-l` in `L₂` have at most `C e^{2 (dim V) l}` transports from `-l` to `0`.
The proof is that of the text: finitely many source sheets over `L₁`, the terminal second row
subdivided at the scale `s e^{-2l}`, and the equality of the transports of
`Sec09_Counting/TransportContinuation.lean`
(`deck_eq_of_close`: Convention 7.1).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat13Rel

open Dynamics Moduli Thm18 Sat9Box StageCodingV3 StratumCharts StageChartsV2 Sat11Com ChartRestStage
    GeomAtlas

/-- if `g` determines `f` on `T`, then `f` has at most as many values on `T` as `g` -/
lemma card_image_le_of_factor {X α β : Type*} [DecidableEq α] [DecidableEq β] (T : Finset X)
    (f : X → α) (g : X → β) (h : ∀ x ∈ T, ∀ y ∈ T, g x = g y → f x = f y) :
    (T.image f).card ≤ (T.image g).card := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, h₀⟩
  · simp
  let φ : β → α := fun b => if hb : ∃ x ∈ T, g x = b then f hb.choose else f x₀
  have h1 : T.image f ⊆ (T.image g).image φ := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    have hb : ∃ y ∈ T, g y = g x := ⟨x, hx, rfl⟩
    refine Finset.mem_image.2 ⟨g x, Finset.mem_image_of_mem _ hx, ?_⟩
    simp only [φ, dite_eq_left hb]
    exact h _ hb.choose_spec.1 _ hx hb.choose_spec.2
  exact (Finset.card_le_card h1).trans Finset.card_image_le

/-- the number of cells of side `s` that meet `[-B, B]` -/
lemma card_cells_le {B s : ℝ} (hB : 0 ≤ B) (hs : 0 < s) :
    ((Finset.Icc ⌊-B / s⌋ ⌊B / s⌋).card : ℝ) ≤ 2 * (B / s) + 3 := by
  rw [Int.card_Icc]
  have h3 : (⌊-B / s⌋ : ℝ) > -B / s - 1 := Int.sub_one_lt_floor _
  have h4 : (⌊B / s⌋ : ℝ) ≤ B / s := Int.floor_le _
  have h5 : -B / s ≤ B / s := div_le_div_of_nonneg_right (by linarith) hs.le
  have h6 : ((⌊B / s⌋ + 1 - ⌊-B / s⌋).toNat : ℝ) = (⌊B / s⌋ : ℝ) + 1 - ⌊-B / s⌋ := by
    have : ((⌊B / s⌋ + 1 - ⌊-B / s⌋).toNat : ℤ) = ⌊B / s⌋ + 1 - ⌊-B / s⌋ :=
      Int.toNat_of_nonneg (by linarith [Int.floor_le_floor h5])
    exact_mod_cast this
  rw [h6]
  have h9 : -B / s = -(B / s) := by ring
  rw [h9] at h3 ⊢
  linarith

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

open Classical in
/-- **The number of first matrices** (tex 3943–3947), see the module docstring -/
theorem exists_card_first (hlb : SysLB 𝔐 μ) (G : Cover (g := g) (κ := κ) μ)
    (hshr : ShearBound 𝔐 G) {L₁ L₂ : Set G.Mt}
    (hL₁ : IsCompact L₁) (hL₂ : IsCompact L₂) (hLf : L₂ ⊆ interior (fdom G)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℕ) (T : Finset (unitAreaLocus A)),
      (∀ ω ∈ T, ω ∈ G.good ∧ G.sec ω ∈ L₁ ∧ G.sec (SL2.aSL (-(l : ℝ)) • ω) ∈ L₂) →
      ((T.image fun ω => flatOf G (γret G l ω)⁻¹).card : ℝ) ≤
        C * Real.exp (2 * G.V.dV * l) := by
  obtain ⟨C, hC, hT⟩ := exists_transport hlb G hshr (hL₁.union hL₂)
  have hT' : TransBd G (L₁ ∪ L₂) C :=
    ⟨hC, fun t ht z hz γ hγ v => hT t ht z hz γ (Or.inl hγ) v⟩
  set Ct := C + 1 with hCt
  have hCt1 : 1 ≤ Ct := by linarith
  obtain ⟨ρ, hρ, hp⟩ := exists_patches G hL₁
  obtain ⟨r, hr, a, ha, -, hdk⟩ := deck_eq_of_close hL₁ hL₂ hLf hρ hCt1
  obtain ⟨n, W, -, hLW, hWs⟩ := hp r hr
  obtain ⟨M₀, hM₀⟩ := hL₁.exists_bound_of_continuousOn G.dev_cont.continuousOn
  set B := max 0 M₀ with hB
  have hB0 : 0 ≤ B := le_max_left _ _
  set c := 2 * (B * Ct / a) + 3 with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨(n + 1) * c ^ G.V.dV, by positivity, fun l T hT₁ => ?_⟩
  have h0 : ∀ ω : unitAreaLocus A, SL2.aSL (-((0 : ℕ) : ℝ)) • ω = ω := fun ω => by
    rw [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul]
  set s := a / Ct * Real.exp (-(2 * l : ℝ)) with hs
  have hs0 : 0 < s := by positivity
  let ix : unitAreaLocus A → Option (Fin n) := fun ω =>
    if h : ∃ i, G.sec ω ∈ W i then some h.choose else none
  let gm : unitAreaLocus A → Option (Fin n) × (Fin G.V.dV → ℤ) := fun ω =>
    (ix ω, cellZ s (G.dev (G.sec ω)).2)
  have hdet : ∀ ω ∈ T, ∀ ω' ∈ T, gm ω = gm ω' →
      flatOf G (γret G l ω)⁻¹ = flatOf G (γret G l ω')⁻¹ := by
    intro ω hω ω' hω' he
    obtain ⟨hg, h1, h2⟩ := hT₁ ω hω
    obtain ⟨hg', h1', h2'⟩ := hT₁ ω' hω'
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
    have hi : ∃ i, G.sec ω ∈ W i := mem_iUnion.1 (hLW h1)
    have hi' : ∃ i, G.sec ω' ∈ W i := mem_iUnion.1 (hLW h1')
    have e3 : hi.choose = hi'.choose := by
      have e4 : ix ω = ix ω' := e1
      simp only [ix, dite_eq_left hi, dite_eq_left hi'] at e4
      exact Option.some_injective _ e4
    have hsh : SameSheet G ρ r (G.sec ω) (G.sec ω') :=
      hWs _ _ hi.choose_spec _ (e3 ▸ hi'.choose_spec)
    have key : ∀ ω ∈ T, γret G l ω • SL2.aSL (-(l : ℝ)) • G.sec ω ∈ L₂ ∧
        (∀ v, Real.exp (-(l : ℝ)) * ‖G.ρ (γret G l ω) v‖ ≤ Ct * ‖v‖) ∧
        ∀ v, ‖v‖ ≤ Ct * (Real.exp l * ‖G.ρ (γret G l ω) v‖) := by
      intro ω hω
      obtain ⟨hg, h1, h2⟩ := hT₁ ω hω
      have e5 := gint_smul (G := G) (j := 0) (l := l) hg
      rw [Nat.zero_add, γint_zero, h0] at e5
      have b := fun v => gint_bound (G := G) hT' (j := 0) (l := l) hg
        (by rw [h0]; exact Or.inl h1) (by rw [Nat.zero_add]; exact Or.inr h2) v
      simp only [Nat.zero_add, γint_zero] at b
      exact ⟨by rw [e5]; exact h2, fun v => (b v).1, fun v => (b v).2⟩
    obtain ⟨k1, k2, k3⟩ := key ω hω
    obtain ⟨k1', k2', k3'⟩ := key ω' hω'
    have hy : ‖(G.dev (G.sec ω)).2 - (G.dev (G.sec ω')).2‖ ≤ s := by
      refine (pi_norm_le_iff_of_nonneg hs0.le).2 fun k => ?_
      have e6 : ⌊(G.dev (G.sec ω)).2 k / s⌋ = ⌊(G.dev (G.sec ω')).2 k / s⌋ := congrFun e2 k
      have e7 := Int.abs_sub_lt_one_of_floor_eq_floor e6
      rw [← sub_div, abs_div, abs_of_pos hs0, div_lt_one hs0] at e7
      exact e7.le
    have e8 := hdk l _ _ _ _ h1 h1' hsh k1 k1' k2 k2' k3 k3' (G.dev (G.sec ω)).2
      (by rw [sub_self, map_zero, norm_zero, mul_zero]; exact ha.le) (by
        have e9 := k2' ((G.dev (G.sec ω)).2 - (G.dev (G.sec ω')).2)
        have e10 : Real.exp (l : ℝ) = Real.exp (2 * l : ℝ) * Real.exp (-(l : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        have e11 : Real.exp (2 * l : ℝ) * Real.exp (-(2 * l : ℝ)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc _ = Real.exp (2 * l : ℝ) * (Real.exp (-(l : ℝ)) *
              ‖G.ρ (γret G l ω') ((G.dev (G.sec ω)).2 - (G.dev (G.sec ω')).2)‖) := by
              rw [e10]; ring
          _ ≤ Real.exp (2 * l : ℝ) * (Ct * s) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              exact e9.trans (mul_le_mul_of_nonneg_left hy (by positivity))
          _ = a * (Real.exp (2 * l : ℝ) * Real.exp (-(2 * l : ℝ))) := by
              rw [hs]; field_simp
          _ = a := by rw [e11, mul_one])
    rw [e8]
  have h1 := card_image_le_of_factor T (fun ω => flatOf G (γret G l ω)⁻¹) gm hdet
  have h2 : (T.image gm).card ≤ ((Finset.univ : Finset (Option (Fin n))) ×ˢ
      Fintype.piFinset fun _ : Fin G.V.dV => Finset.Icc ⌊-B / s⌋ ⌊B / s⌋).card := by
    refine Finset.card_le_card fun q hq => ?_
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hq
    refine Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun k => ?_⟩
    have h3 : |(G.dev (G.sec ω)).2 k| ≤ B := by
      have h4 := norm_le_pi_norm (G.dev (G.sec ω)).2 k
      rw [Real.norm_eq_abs] at h4
      exact h4.trans ((norm_snd_le _).trans ((hM₀ _ (hT₁ ω hω).2.1).trans (le_max_right _ _)))
    have h4 := abs_le.1 h3
    exact Finset.mem_Icc.2 ⟨Int.floor_le_floor (div_le_div_of_nonneg_right h4.1 hs0.le),
      Int.floor_le_floor (div_le_div_of_nonneg_right h4.2 hs0.le)⟩
  rw [Finset.card_product, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
    Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
  have h3 : ((Finset.Icc ⌊-B / s⌋ ⌊B / s⌋).card : ℝ) ≤ c * Real.exp (2 * l : ℝ) := by
    refine (card_cells_le hB0 hs0).trans ?_
    have e1 : B / s = B * Ct / a * Real.exp (2 * l : ℝ) := by
      rw [hs, Real.exp_neg]; field_simp
    have e2 : (1 : ℝ) ≤ Real.exp (2 * l : ℝ) := Real.one_le_exp (by positivity)
    rw [e1, hc, add_mul]
    linarith
  calc ((T.image fun ω => flatOf G (γret G l ω)⁻¹).card : ℝ)
      ≤ (n + 1) * ((Finset.Icc ⌊-B / s⌋ ⌊B / s⌋).card : ℝ) ^ G.V.dV := by
        exact_mod_cast h1.trans h2
    _ ≤ (n + 1) * (c * Real.exp (2 * l : ℝ)) ^ G.V.dV := by gcongr
    _ = _ := by
        rw [mul_pow, ← Real.exp_natCast_mul]
        rw [show (G.V.dV : ℝ) * (2 * l) = 2 * G.V.dV * l by ring]; ring

end Sat13Rel
end RationalBilliards
