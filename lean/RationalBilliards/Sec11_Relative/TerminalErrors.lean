/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.L716_Boxes
import RationalBilliards.Sec05_Flags.MarkedFrame
import RationalBilliards.Sec11_Relative.PencilAtVisit

/-!
# The errors at the terminal points

Paper, tex 4787–4808: the correction `v_C + v_Q` that carries `x` to the partner plane is
`O(cd)`, `v_Q = Γ_j(Hx) + O((cd)²)`, `d⁻¹ T v_C = o(1)`, `T v_Q = v_Q`, and `d T y' = Ω(x, y') Y₂ +
o(1)` "from subunit balanced growth with its relative shears".

* `exists_frV_bound`: over a compact set of the cover the marked frames are uniformly bounded ("On
  compact sets all comparisons between flat and Hodge norms are uniform", tex 812);
* `transport_split_le`: `‖ρ_γ v_C‖ ≤ C_Q e^{a j} ‖θ‖` for `v_C = 𝒫 S^{[j]} θ` at the centre, if the
  terminal point is in `Sat9Rel.PrefixGood`;
* `transport_grow_le`: `‖ρ_γ r‖ ≤ C_Q e^{(1-δ) j} ‖r‖` for `r ∈ 𝓑`, if the terminal point is in
  `Sat9Rel.GrowGood`;
* `match_bounds`: the flat estimates of the matched point, for **the** correction `w ∈ C_j ⊕ Q` with
  `x + w ∈ D'` (tex 4787–4799).
-/

open MeasureTheory Set Filter Matrix
open scoped MatrixGroups Topology

namespace RationalBilliards
namespace Sat10Rel

/-- **The matched point** (tex 4787–4799): `x ∈ D`, `x + w = u + H u` with `u ∈ D`, and `w` is the
sum of its parts `S w ∈ C_j`, `Γ w ∈ Q`; both operators kill `D` -/
theorem match_bounds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {D : Submodule ℝ V}
    {Sp Γ : V →ₗ[ℝ] V} {H : V →L[ℝ] V} (hSD : ∀ v ∈ D, Sp v = 0) (hΓD : ∀ v ∈ D, Γ v = 0)
    {CS CΓ β : ℝ} (hCS : 0 ≤ CS) (hCΓ : 0 ≤ CΓ) (hβ0 : 0 ≤ β) (hS : ∀ v, ‖Sp v‖ ≤ CS * ‖v‖)
    (hΓ : ∀ v, ‖Γ v‖ ≤ CΓ * ‖v‖) (hβ : ∀ v ∈ D, ‖H v‖ ≤ β * ‖v‖)
    (hs : (CS + CΓ + 1) * β ≤ 1 / 2) {x u w : V} (hx : x ∈ D) (hu : u ∈ D)
    (hw : w = Sp w + Γ w) (h : x + w = u + H u) :
    Sp w = Sp (H u) ∧ ‖H u‖ ≤ 2 * β * ‖x‖ ∧ ‖w‖ ≤ 2 * (CS + CΓ) * β * ‖x‖ ∧
      ‖Γ w - Γ (H x)‖ ≤ 2 * CΓ * (CS + CΓ + 1) * β ^ 2 * ‖x‖ := by
  have hwe : w = u - x + H u := by rw [sub_add_eq_add_sub, ← h]; abel
  have hux : u - x ∈ D := D.sub_mem hu hx
  have h1 : Sp w = Sp (H u) := by
    conv_lhs => rw [hwe]
    rw [map_add, hSD _ hux, zero_add]
  have h2 : Γ w = Γ (H u) := by
    conv_lhs => rw [hwe]
    rw [map_add, hΓD _ hux, zero_add]
  have hHu := hβ u hu
  have hwn : ‖w‖ ≤ (CS + CΓ) * (β * ‖u‖) := by
    rw [hw]
    refine (norm_add_le _ _).trans ?_
    rw [h1, h2, add_mul]
    exact add_le_add ((hS _).trans (mul_le_mul_of_nonneg_left hHu hCS))
      ((hΓ _).trans (mul_le_mul_of_nonneg_left hHu hCΓ))
  have hdiff : ‖u - x‖ ≤ (CS + CΓ + 1) * β * ‖u‖ := by
    have e : u - x = w - H u := by rw [hwe]; abel
    rw [e]
    calc ‖w - H u‖ ≤ (CS + CΓ) * (β * ‖u‖) + β * ‖u‖ := (norm_sub_le _ _).trans (add_le_add hwn hHu)
      _ = _ := by ring
  have hun : ‖u‖ ≤ 2 * ‖x‖ := by
    have e : ‖u‖ ≤ ‖x‖ + ‖u - x‖ := by
      calc ‖u‖ = ‖x + (u - x)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    have := hdiff.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg u))
    linarith
  refine ⟨h1, ?_, ?_, ?_⟩
  · calc ‖H u‖ ≤ β * ‖u‖ := hHu
      _ ≤ β * (2 * ‖x‖) := mul_le_mul_of_nonneg_left hun hβ0
      _ = _ := by ring
  · calc ‖w‖ ≤ (CS + CΓ) * (β * ‖u‖) := hwn
      _ ≤ (CS + CΓ) * (β * (2 * ‖x‖)) := by gcongr
      _ = _ := by ring
  · rw [h2, ← map_sub, ← map_sub]
    calc ‖Γ (H (u - x))‖ ≤ CΓ * (β * ((CS + CΓ + 1) * β * (2 * ‖x‖))) := by
          refine (hΓ _).trans (mul_le_mul_of_nonneg_left ((hβ _ hux).trans
            (mul_le_mul_of_nonneg_left (hdiff.trans ?_) hβ0)) hCΓ)
          exact mul_le_mul_of_nonneg_left hun (by positivity)
      _ = _ := by ring

open Dynamics Moduli Thm18 RelPins StageCodingV3 StageIncV3 StageGraphObjs Pencils115 CocyclePinS
  RelPrefix58 Sat9Rel StageRelV7 RelFlat

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {G : Cover (g := g) (κ := κ) μ}

/-- the harmonic norm at `p` of a vector of the marked frame -/
theorem harmQ_frV {p : G.Mt} (hp : G.pr p ∈ G.good) (u : Fin (G.V.N - 2 + G.V.r) → ℝ) :
    G.harmQ p (frV G p u) = u ⬝ᵥ u := by
  have hu : u = Fin.append (fun i => u (Fin.castAdd G.V.r i))
      (fun i => u (Fin.natAdd (G.V.N - 2) i)) := (Fin.append_castAdd_natAdd (f := u)).symm
  set α := fun i => u (Fin.castAdd G.V.r i)
  set z := fun i => u (Fin.natAdd (G.V.N - 2) i)
  have h1 : u ⬝ᵥ u = α ⬝ᵥ α + z ⬝ᵥ z := by simp [dotProduct, Fin.sum_univ_add, α, z]
  rw [h1, hu, Cover.harmQ, quad_frV hp, frV_append hp, Cover.adapt_vec, VModel.absP_vec,
    add_sub_cancel_left]

/-- **the marked frames are uniformly bounded over compact sets** (tex 812) -/
theorem exists_frV_bound {Q₀ : Set G.Mt} (hQ₀ : IsCompact Q₀) :
    ∃ CQ : ℝ, 0 ≤ CQ ∧ (∀ p ∈ Q₀, ‖(G.dev p).1‖ ≤ CQ) ∧
      ∀ p ∈ Q₀, G.pr p ∈ G.good → ∀ u, ‖frV G p u‖ ≤ CQ * eucl u := by
  obtain ⟨C, hC, h⟩ := G.harmQ_comparable_on_compact Q₀ hQ₀
  obtain ⟨C', hC'⟩ := (hQ₀.image (continuous_fst.comp G.dev_cont)).isBounded.exists_norm_le
  refine ⟨max C' (Real.sqrt C), (Real.sqrt_nonneg _).trans (le_max_right _ _),
    fun p hp => (hC' _ ⟨p, hp, rfl⟩).trans (le_max_left _ _), fun p hp hpg u => ?_⟩
  have h1 := (h p hp (frV G p u)).1
  rw [harmQ_frV hpg] at h1
  have h2 : ‖frV G p u‖ ≤ Real.sqrt C * eucl u := by
    rw [eucl, ← Real.sqrt_mul hC.le]
    exact Real.le_sqrt_of_sq_le h1
  exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

/-- **`d⁻¹ T v_C = o(1)`, before the factor `d⁻¹`** (tex 4532, 4796): the vector `𝒫 S^{[j]} θ` at
the centre, read at the terminal point, is at most `C_Q e^{a j} ‖θ‖` -/
theorem transport_split_le {RW : RelWalk G} {BL : BaseLaw RW} {Λ Dl η' : ℝ} {L m' d i n : ℕ}
    {E : Exc115InS RW BL Λ Dl η' L m' d i}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin n) ℝ} {Mt : ℝ} (Pn : PinS E PS Mt)
    {z : E.C.B.Z} (hF : FlagAt G PS E.Jv (E.pz z)) {Q₀ : Set G.Mt} {CQ : ℝ} (hCQ0 : 0 ≤ CQ)
    (hCQ : ∀ p ∈ Q₀, G.pr p ∈ G.good → ∀ u, ‖frV G p u‖ ≤ CQ * eucl u) {p : G.Mt}
    (hp : G.pr p = E.pz z) (hpg : G.pr p ∈ G.good) {γ : G.Γ}
    (hγ : γ • SL2.aSL (E.Jv : ℝ) • p ∈ Q₀) {a : ℝ}
    (hY : SL2.aSL (E.Jv : ℝ) • G.pr p ∈ PrefixGood G PS Pn.Hc Pn.Kc a E.Jv)
    (θ : Fin E.C.qS → ℝ) :
    ‖G.ρ γ (frV G p (sigZ Pn z θ))‖ ≤ CQ * (Real.exp (a * E.Jv) * eucl θ) := by
  have hg' : G.pr (SL2.aSL (E.Jv : ℝ) • p) ∈ G.good := by
    rw [G.pr_smul]; exact (G.smul_mem_good_iff _ _).2 hpg
  have hY' : termY E z = SL2.aSL (E.Jv : ℝ) • G.pr p := by rw [termY, hp]
  set b := bθ G PS E.Jv (termY E z) fun k => θ (Pn.eθ.symm k) with hb
  set τ := termV G PS (Pn.Hc (termY E z)) (Pn.Kc (termY E z)) (termY E z) b with hτ
  have h1 : frV G p (sigZ Pn z θ) = frV G (SL2.aSL (E.Jv : ℝ) • p) τ := by
    have h2 := frV_smul hg' (SL2.aSL (-(E.Jv : ℝ))) τ
    rw [smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul, G.pr_smul] at h2
    rw [← h2, ← hY']
    rfl
  rw [h1, ← frV_deck hg']
  refine (hCQ _ hγ (by rw [G.pr_deck]; exact hg') τ).trans (mul_le_mul_of_nonneg_left ?_ hCQ0)
  have h3 := hY b
  rw [← hY'] at h3
  have h4 : NY G PS Pn.Hc Pn.Kc 0 (termY E z) b = eucl τ := by
    rw [NY, Nat.cast_zero, neg_zero, SL2.aSL_zero, RelCocycle.M_one, Matrix.one_mulVec]
  have h5 : qY G PS E.Jv (termY E z) b = eucl θ := by
    rw [qY, hb, bθ, qf_onz (GYpos hF)]
    exact eucl_reindex Pn.eθ.symm θ
  rwa [h4, h5] at h3

/-- **subunit growth on `𝓑` with its relative shears** (tex 4807) -/
theorem transport_grow_le {Q₀ : Set G.Mt} {CQ : ℝ} (hCQ0 : 0 ≤ CQ)
    (hCQ : ∀ p ∈ Q₀, G.pr p ∈ G.good → ∀ u, ‖frV G p u‖ ≤ CQ * eucl u) {p : G.Mt}
    (hpg : G.pr p ∈ G.good) {γ : G.Γ} {j : ℕ} (hγ : γ • SL2.aSL (j : ℝ) • p ∈ Q₀) {δ : ℝ}
    (hY : SL2.aSL (j : ℝ) • G.pr p ∈ GrowGood G δ j) (u : Fin (G.V.N - 2 + G.V.r) → ℝ) :
    ‖G.ρ γ (frV G p u)‖ ≤ CQ * (Real.exp ((1 - δ) * j) * eucl u) := by
  have hg' : G.pr (SL2.aSL (j : ℝ) • p) ∈ G.good := by
    rw [G.pr_smul]; exact (G.smul_mem_good_iff _ _).2 hpg
  rw [← frV_smul hpg (SL2.aSL (j : ℝ)) u, ← frV_deck hg']
  refine (hCQ _ hγ (by rw [G.pr_deck]; exact hg') _).trans (mul_le_mul_of_nonneg_left ?_ hCQ0)
  refine (Sat8Rel.eucl_mulVec_le_ext _ _).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have h := hY
  simp only [GrowGood, mem_ofPred_eq] at h
  rwa [smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul] at h

end Sat10Rel
end RationalBilliards
