/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.SaddlesTransport
import RationalBilliards.Strata.SystoleSemicontinuous

/-!
# The number of saddle connections and the number of their holonomies

Paper, tex 5419–5421: "If one counts holonomies without multiplicity, the number of segments with
one vector is bounded by the number of outgoing prongs in its direction."

* `Saddle.exists_prong`: the initial marked point of a saddle connection and its outgoing direction,
  a root of the holonomy in the natural coordinate; they determine the segment
  (`eqOn_of_prong`);
* **`sadCount_le`**: `N^sc_α(L) ≤ C · #(V(α) ∩ B̄(0, L))` with `C = m (Σ κ_i + 1)`, for every marked
  translation surface;
* `nonempty_saddle`: every surface of a stratum has a saddle connection.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open Moduli Sat11Top Sat12Com Sat13

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-- (D) the path `γ` leaves the marked point `y` in the direction `C` of the natural coordinate -/
def Prong (𝓛 : FlatLoc S₀ (range p₀)) (y : S₀) (C : ℂ) (γ : ℝ → S₀) : Prop :=
  ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
    γ t = (𝓛.c y).symm (C * ((t ^ (((𝓛.k y + 1 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ))

/-- **a saddle connection starts at a marked point in the direction of a root of its holonomy** -/
theorem exists_prong (h𝓛 : IsNatural α 𝓛) {γ : ℝ → S₀} {c : ℂ} (h : IsSaddleConnection α γ c) :
    ∃ (i : Fin m) (C : ℂ), C ^ (𝓛.k (p₀ i) + 1) = c ∧ Prong 𝓛 (p₀ i) C γ := by
  obtain ⟨i, hi⟩ := h.left
  have h0 : ContinuousWithinAt γ (Ioi 0) 0 := by
    refine (h.continuousOn 0 (left_mem_Icc.2 zero_le_one)).mono_of_mem_nhdsWithin ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with s hs using ⟨hs.1.le, hs.2.le⟩
  obtain ⟨C, ε, hε, hC⟩ := Usc.Sys.saddle_start h0 h.left (fun t ht => h.sol h𝓛 ht)
  rw [← hi] at hC
  refine ⟨i, C, ?_, ε, hε, hC⟩
  set y := p₀ i with hy
  set K := 𝓛.k y + 1 with hK
  have hK0 : K ≠ 0 := Nat.succ_ne_zero _
  -- a time at which the point is in the natural chart
  let u : ℝ → ℂ := fun t => C * ((t ^ ((K : ℝ)⁻¹) : ℝ) : ℂ)
  have huK : ∀ t : ℝ, 0 < t → u t ^ K = (t : ℂ) * C ^ K := fun t ht => by
    simp only [u]
    rw [mul_pow, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow ht.le hK0, mul_comm]
  have hK' : (0 : ℝ) < (K : ℝ)⁻¹ := by positivity
  have hu0 : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous u := continuous_const.mul
      (Complex.continuous_ofReal.comp (Real.continuous_rpow_const hK'.le))
    have h2 := h1.tendsto 0
    simp only [u, Real.zero_rpow hK'.ne', Complex.ofReal_zero, mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hI : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) (min ε 1) := Ioo_mem_nhdsGT (lt_min hε one_pos)
  obtain ⟨t, ht, htb⟩ := (hI.and (hu0.eventually (ball_mem_nhds _ (𝓛.δ_pos y)))).exists
  have ht0 : 0 < t := ht.1
  have htε : t ∈ Ioo (0 : ℝ) ε := ⟨ht0, ht.2.trans_le (min_le_left _ _)⟩
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, ht.2.trans_le (min_le_right _ _)⟩
  have hut : u t ≠ 0 := fun hz => by
    refine h.interior t ht1 ?_
    rw [hC t htε]
    change (𝓛.c y).symm (u t) ∈ _
    rw [hz, 𝓛.symm_zero]; exact ⟨i, rfl⟩
  have huc : ContinuousAt u t := continuousAt_const.mul
    (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const _ _
      (Or.inl ht0.ne')))
  have h1 := huc.tendsto.eventually (𝓛.trans y (u t) htb hut)
  have h2 : ∀ᶠ s : ℝ in 𝓝 t, ((s : ℂ) - t) * (C ^ K - c) = 0 := by
    filter_upwards [h1, (h.sol h𝓛 ht1).dev, Ioo_mem_nhds htε.1 htε.2] with s a1 a2 a3
    have b1 : γ t = (𝓛.c y).symm (u t) := hC t htε
    have b2 : γ s = (𝓛.c y).symm (u s) := hC s a3
    rw [← b1, ← b2, a2, huK t ht0, huK s a3.1] at a1
    linear_combination -a1
  have h4 : ∀ᶠ s : ℝ in 𝓝[≠] t, s ≠ t := self_mem_nhdsWithin
  obtain ⟨s, hs, hst⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and h4).exists
  have h3 : (s : ℂ) - t ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hst)
  exact sub_eq_zero.1 ((mul_eq_zero.1 hs).resolve_left h3)

/-- **the initial direction and the holonomy determine the saddle connection** -/
theorem eqOn_of_prong {γ γ' : ℝ → S₀} {c C : ℂ} {y : S₀} (h : IsSaddleConnection α γ c)
    (h' : IsSaddleConnection α γ' c) (hC : Prong 𝓛 y C γ) (hC' : Prong 𝓛 y C γ') :
    EqOn γ γ' (Ioo 0 1) := by
  obtain ⟨ε, hε, h1⟩ := hC
  obtain ⟨ε', hε', h2⟩ := hC'
  obtain ⟨t, ht⟩ := exists_between (lt_min (lt_min hε hε') one_pos)
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have ht2 : t < min ε ε' := ht.2.trans_le (min_le_left _ _)
  exact (h.eqOn_of_eq h' ht1 ht1 ((h1 t ⟨ht.1, ht2.trans_le (min_le_left _ _)⟩).trans
    (h2 t ⟨ht.1, ht2.trans_le (min_le_right _ _)⟩).symm)).2

/-- **the number of saddle connections is bounded by the number of their holonomies** (tex
5419–5421): on every marked translation surface there are at most `m (Σ κ_i + 1)` saddle connections
with one holonomy. -/
theorem sadCount_le (hp : Function.Injective p₀) (α : TranslationStructure S₀ p₀ κ) (L : ℝ) :
    sadCount α L ≤ (saddleHol α ∩ closedBall 0 L).encard * ((m * (∑ i, κ i + 1) : ℕ) : ℕ∞) := by
  classical
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  set K := ∑ i, κ i + 1 with hK
  have hk : ∀ i, 𝓛.k (p₀ i) + 1 ≤ K := fun i => by
    rw [h𝓛.1, ordFun_marked hp]
    have := Finset.single_le_sum (f := κ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  choose γ hγ hseg using fun c : Saddle α => c.exists_param
  choose i C hC hpr using fun c : Saddle α => exists_prong h𝓛 (hγ c)
  choose f hf using fun (i : Fin m) (a : ℂ) => exists_label (𝓛.k (p₀ i)) K (hk i) a
  let F : Saddle α → ℂ × (Fin m × Fin K) := fun c => (c.vec, i c, f (i c) c.vec (C c))
  have hmap : MapsTo F {c : Saddle α | ‖c.vec‖ ≤ L}
      ((saddleHol α ∩ closedBall 0 L) ×ˢ (univ : Set (Fin m × Fin K))) := fun c hc =>
    ⟨⟨c.vec_mem, by rw [mem_closedBall_zero_iff]; exact hc⟩, mem_univ _⟩
  have hinj : InjOn F {c : Saddle α | ‖c.vec‖ ≤ L} := by
    intro c _ c' _ h
    simp only [F, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hC' := hC c'
    have hp' := hpr c'
    have hγ' := hγ c'
    rw [← h2, ← h1] at h3
    rw [← h2, ← h1] at hC'
    rw [← h2, ← hf _ _ (hC c) hC' h3] at hp'
    rw [← h1] at hγ'
    refine Saddle.ext h1 ?_
    rw [hseg c, hseg c']
    exact image_congr (eqOn_of_prong (hγ c) hγ' (hpr c) hp')
  have h1 := encard_le_encard_of_injOn hmap hinj
  rw [encard_prod, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h1
  exact h1

section Stratum

variable {g : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)

/-- **every surface of a stratum has a saddle connection**, regular marked points allowed -/
theorem nonempty_saddle (x : X) : Nonempty (Saddle (𝔐.α x)) :=
  nonempty_saddle_of_lengths (Usc.Sys.saddleLengths_nonempty 𝔐 x)

/-- the saddle connections of `g' Y` are the images of those of `Y` (tex 5433) -/
lemma smul_saddles (z : unitAreaLocus A) (g' : SL(2, ℝ)) :
    ∃ e : Saddle (𝔐.α ((g' • z : unitAreaLocus A) : X)) ≃ Saddle (𝔐.α (z : X)), ∀ i,
      i.vec = matAct g' (e i).vec ∨ i.vec = -matAct g' (e i).vec := by
  obtain ⟨f, hf⟩ := 𝔐.spec.2.2.1 g' (z : X)
  obtain ⟨e, he⟩ := Saddle.exists_equiv (g := g') (f := f) hf
  exact ⟨e, fun i => (he i).2⟩

end Stratum

end Sat18Cnt
end RationalBilliards
