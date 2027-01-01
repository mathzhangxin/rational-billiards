/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.PrimitiveVectors

/-!
# The count of an invariant set of primitive vectors has a limit

`Δ ⊆ SL(2, ℤ)` is a subgroup of finite index and `P` a `Δ`-invariant set of primitive integer
vectors.  **`exists_limit`**: there is a number `L`, *the same for all* `g ∈ SL(2, ℝ)`, with
`#{p ∈ P : |g p| ≤ R} / R² → L`.

Proof.  Near `g₀` the counts at `g` and at `g₀` differ by a factor close to one in the radius
(`near`).  The average of the number of the `p ∈ P` with `a_t r_θ g p` in the triangle over the
rotations and over the `g` near `g₀` is, on the one hand, `ang t` times the count in the ball of
radius `e^t`, up to such factors (`le_circle`, `circle_le`), and on the other hand it converges, by
the mixing of `a_t` on `SL(2, ℝ)/Δ`, to the mean over the space times the size of the neighbourhood
(`window`).  The quotient by the same statement for all primitive vectors, whose count is known
(`tendsto_prim`), gives the limit.
-/

open Set Filter Topology MeasureTheory Function Matrix Dynamics
open scoped ENNReal MatrixGroups Real

namespace RationalBilliards
namespace Sat20

/-! ## Matrices near `g₀` -/

/-- the matrices that change the lengths by at most the factor `c`, compared with `g₀` -/
def near (c : ℝ) (g₀ : SL(2, ℝ)) : Set SL(2, ℝ) :=
  {g | ∀ v, √(nq (ap g v)) ≤ c * √(nq (ap g₀ v)) ∧ √(nq (ap g₀ v)) ≤ c * √(nq (ap g v))}

lemma eventually_nq {c : ℝ} (hc : 1 < c) :
    ∀ᶠ h in 𝓝 (1 : SL(2, ℝ)), ∀ v, nq (ap h v) ≤ c ^ 2 * nq v := by
  have h0 : ∀ i j, Continuous fun g : SL(2, ℝ) => g.val i j := fun i j =>
    (continuous_apply_apply i j).comp continuous_subtypeVal
  have h1 := h0 0 0
  have h2 := h0 0 1
  have h3 := h0 1 0
  have h4 := h0 1 1
  have hB : Continuous fun g : SL(2, ℝ) =>
      |g.val 0 0 * g.val 0 1 + g.val 1 0 * g.val 1 1| := by fun_prop
  have hA : Continuous fun g : SL(2, ℝ) => g.val 0 0 ^ 2 + g.val 1 0 ^ 2 +
      |g.val 0 0 * g.val 0 1 + g.val 1 0 * g.val 1 1| := by fun_prop
  have hD : Continuous fun g : SL(2, ℝ) => g.val 0 1 ^ 2 + g.val 1 1 ^ 2 +
      |g.val 0 0 * g.val 0 1 + g.val 1 0 * g.val 1 1| := by fun_prop
  have hc2 : 1 < c ^ 2 := by nlinarith
  have e1 := (hA.tendsto 1).eventually_lt_const (u := c ^ 2) (lt_of_eq_of_lt (by simp) hc2)
  have e2 := (hD.tendsto 1).eventually_lt_const (u := c ^ 2) (lt_of_eq_of_lt (by simp) hc2)
  filter_upwards [e1, e2] with g h5 h6 v
  set B := g.val 0 0 * g.val 0 1 + g.val 1 0 * g.val 1 1
  have h7 : 2 * (B * (v.1 * v.2)) ≤ |B| * (v.1 ^ 2 + v.2 ^ 2) := by
    have h8 : B * (v.1 * v.2) ≤ |B| * |v.1 * v.2| := by rw [← abs_mul]; exact le_abs_self _
    have h9 : 2 * |v.1 * v.2| ≤ v.1 ^ 2 + v.2 ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|v.1| - |v.2|), sq_abs v.1, sq_abs v.2]
    nlinarith [abs_nonneg B]
  have h10 : nq (ap g v) = (g.val 0 0 ^ 2 + g.val 1 0 ^ 2) * v.1 ^ 2 +
      (g.val 0 1 ^ 2 + g.val 1 1 ^ 2) * v.2 ^ 2 + 2 * (B * (v.1 * v.2)) := by
    unfold nq ap; ring
  rw [h10, nq]
  nlinarith [sq_nonneg v.1, sq_nonneg v.2]

lemma near_mem {c : ℝ} (hc : 1 < c) (g₀ : SL(2, ℝ)) : near c g₀ ∈ 𝓝 g₀ := by
  have h1 : Tendsto (fun g : SL(2, ℝ) => g * g₀⁻¹) (𝓝 g₀) (𝓝 1) := by
    have h : Continuous fun g : SL(2, ℝ) => g * g₀⁻¹ := continuous_id.mul continuous_const
    have := h.tendsto g₀
    rwa [mul_inv_cancel] at this
  have h2 : Tendsto (fun g : SL(2, ℝ) => (g * g₀⁻¹)⁻¹) (𝓝 g₀) (𝓝 1) := by
    have := (continuous_inv.tendsto (1 : SL(2, ℝ))).comp h1
    rwa [inv_one] at this
  have hc0 : 0 ≤ c := by linarith
  filter_upwards [h1.eventually (eventually_nq hc), h2.eventually (eventually_nq hc)] with g h3 h4 v
  have key : ∀ a b : ℝ, a ≤ c ^ 2 * b → √a ≤ c * √b := fun a b h => by
    refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc0]
  constructor
  · refine key _ _ ?_
    have := h3 (ap g₀ v)
    rwa [← ap_mul, inv_mul_cancel_right] at this
  · refine key _ _ ?_
    have := h4 (ap g v)
    rwa [← ap_mul, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right] at this

lemma near_r (c : ℝ) (g₀ g : SL(2, ℝ)) (θ : ℝ) : SL2.rSL θ * g ∈ near c g₀ ↔ g ∈ near c g₀ := by
  simp only [near, mem_ofPred_eq, ap_mul, nq_r]

/-! ## Invariant sets of vectors -/

/-- (D) `P` is invariant under `Δ`, a group of integer matrices -/
def IsInv (Δ : Subgroup SL(2, ℝ)) (P : Set (ℤ × ℤ)) : Prop :=
  ∀ δ ∈ Δ, ∃ e : ℤ × ℤ ≃ ℤ × ℤ, (∀ p, ap δ (iv p) = iv (e p)) ∧ ∀ p, e p ∈ P ↔ p ∈ P

variable {Δ : Subgroup SL(2, ℝ)} {P : Set (ℤ × ℤ)}

lemma IsInv.Th_mul (h : IsInv Δ P) (g : SL(2, ℝ)) {δ : SL(2, ℝ)} (hδ : δ ∈ Δ) :
    Th P (g * δ) = Th P g := by
  classical
  obtain ⟨e, h1, h2⟩ := h δ hδ
  unfold Th
  rw [← e.tsum_eq fun p : ℤ × ℤ => if p ∈ P ∧ ap g (iv p) ∈ tri then (1 : ℝ≥0∞) else 0]
  refine tsum_congr fun p => ?_
  rw [ap_mul, h1]; simp only [h2]

/-- (D) the count in the triangle as a function on `SL(2, ℝ)/Δ` -/
noncomputable def lft (h : IsInv Δ P) (y : SL(2, ℝ) ⧸ Δ) : ℝ≥0∞ :=
  Quotient.liftOn' y (Th P) fun a b hab => by
    have h1 := h.Th_mul a (QuotientGroup.leftRel_apply.1 hab)
    rw [mul_inv_cancel_left] at h1
    exact h1.symm

lemma lft_mk (h : IsInv Δ P) (g : SL(2, ℝ)) : lft h (g : SL(2, ℝ) ⧸ Δ) = Th P g := rfl

lemma measurable_lft (h : IsInv Δ P) : Measurable (lft h) :=
  QuotientGroup.measurable_from_quotient.2 (measurable_Th P)

lemma lft_le (h : IsInv Δ P) (hP : P ⊆ PrimP) (y : SL(2, ℝ) ⧸ Δ) : lft h y ≤ ENNReal.ofReal 72 := by
  induction y using QuotientGroup.induction_on with
  | H g => exact Th_le hP g

section Window

variable [BorelSpace (SL(2, ℝ) ⧸ Δ)] {ν : Measure (SL(2, ℝ) ⧸ Δ)}
  [IsProbabilityMeasure ν] (hinv : ∀ g : SL(2, ℝ), MeasurePreserving (g • ·) ν ν)
  (hpos : ∀ U : Set (SL(2, ℝ) ⧸ Δ), IsOpen U → U.Nonempty → ν U ≠ 0)
  (hmix : ∀ φ ψ : SL(2, ℝ) ⧸ Δ → ℝ, MemLp φ 2 ν → MemLp ψ 2 ν →
        Tendsto (fun t : ℝ => ∫ x, φ (SL2.aSL t • x) * ψ x ∂ν) atTop
          (𝓝 ((∫ x, φ x ∂ν) * ∫ x, ψ x ∂ν)))

include hinv hpos hmix in
/-- **the count near `g₀` and the mean over the space** -/
theorem window (g₀ : SL(2, ℝ)) {c : ℝ} (hc : 1 < c) :
    ∃ w : ℝ, 0 < w ∧ ∀ (P : Set (ℤ × ℤ)) (_ : P ⊆ PrimP) (hI : IsInv Δ P), ∃ x : ℝ → ℝ,
      Tendsto x atTop (𝓝 ((∫ z, (lft hI z).toReal ∂ν) * w)) ∧
      ∀ᶠ t in atTop, (ang t).toReal * w * Nr P g₀ (Real.exp t / c) ≤ 2 * π * x t ∧
        2 * π * x t ≤ (ang t).toReal * w * Nr P g₀ (c ^ 2 * Real.exp t) := by
  have hc0 : 0 < c := by linarith
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set O : Set SL(2, ℝ) := interior (near c g₀) with hO
  have hOr : ∀ θ g, SL2.rSL θ * g ∈ O ↔ g ∈ O := fun θ g => by
    have h1 := (Homeomorph.mulLeft (SL2.rSL θ)).preimage_interior (near c g₀)
    have h2 : (Homeomorph.mulLeft (SL2.rSL θ)) ⁻¹' (near c g₀) = near c g₀ := by
      ext g; exact near_r c g₀ g θ
    rw [h2] at h1
    exact Set.ext_iff.1 h1 g
  set W : Set (SL(2, ℝ) ⧸ Δ) := (QuotientGroup.mk : SL(2, ℝ) → SL(2, ℝ) ⧸ Δ) '' O with hW
  have hWo : IsOpen W := QuotientGroup.isOpenMap_coe _ isOpen_interior
  have hWm : MeasurableSet W := hWo.measurableSet
  have hWne : W.Nonempty := ⟨_, g₀, mem_interior_iff_mem_nhds.2 (near_mem hc g₀), rfl⟩
  have hWr : ∀ θ, (SL2.rSL θ • ·) ⁻¹' W = W := fun θ => by
    ext z
    constructor
    · rintro ⟨o, ho, h1⟩
      refine ⟨(SL2.rSL θ)⁻¹ * o, (hOr θ _).1 (by rwa [mul_inv_cancel_left]), ?_⟩
      have h2 : z = (SL2.rSL θ)⁻¹ • ((o : SL(2, ℝ)) : SL(2, ℝ) ⧸ Δ) := by
        rw [h1]; exact (inv_smul_smul _ _).symm
      rw [h2]; rfl
    · rintro ⟨o, ho, rfl⟩
      exact ⟨SL2.rSL θ * o, (hOr θ _).2 ho, rfl⟩
  have hw0 : ν W ≠ 0 := hpos W hWo hWne
  refine ⟨(ν W).toReal, ENNReal.toReal_pos hw0 (measure_ne_top _ _), fun P hP hI => ?_⟩
  have hφm := measurable_lft hI
  have ham : ∀ t : ℝ, Measurable fun z : SL(2, ℝ) ⧸ Δ => lft hI (SL2.aSL t • z) := fun t =>
    hφm.comp (hinv _).measurable
  have hfin : ∀ z, lft hI z ≠ ∞ := fun z =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lft_le hI hP z)
  refine ⟨fun t => (∫⁻ z in W, lft hI (SL2.aSL t • z) ∂ν).toReal, ?_, ?_⟩
  · have h1 := hmix (fun z => (lft hI z).toReal) (W.indicator fun _ => 1)
      (MemLp.of_bound hφm.ennreal_toReal.aestronglyMeasurable 72 (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (lft_le hI hP z)))
      (MemLp.of_bound ((measurable_const.indicator hWm).aestronglyMeasurable) 1
        (ae_of_all _ fun z => by
          by_cases hz : z ∈ W
          · rw [indicator_of_mem hz, norm_one]
          · rw [indicator_of_notMem hz, norm_zero]; exact zero_le_one))
    have h2 : ∫ z, W.indicator (fun _ => (1 : ℝ)) z ∂ν = (ν W).toReal := by
      rw [integral_indicator hWm]; simp [Measure.real]
    rw [h2] at h1
    refine h1.congr fun t => ?_
    have h3 : ∀ z, (lft hI (SL2.aSL t • z)).toReal * W.indicator (fun _ => (1 : ℝ)) z =
        W.indicator (fun z => (lft hI (SL2.aSL t • z)).toReal) z := fun z => by
      by_cases hz : z ∈ W
      · rw [indicator_of_mem hz, indicator_of_mem hz, mul_one]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
    simp_rw [h3]
    rw [integral_indicator hWm, integral_toReal (ham t).aemeasurable
      (ae_of_all _ fun z => (hfin _).lt_top)]
  · have hroot : ∀ᶠ t in atTop, √(1 + Real.exp (-(4 * t))) ≤ c := by
      have h1 : Tendsto (fun t : ℝ => √(1 + Real.exp (-(4 * t)))) atTop (𝓝 √(1 + 0)) := by
        refine ((tendsto_const_nhds (x := (1 : ℝ))).add ?_).sqrt
        exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
      rw [add_zero, Real.sqrt_one] at h1
      exact (h1.eventually_lt_const hc).mono fun _ h => h.le
    filter_upwards [hroot] with t ht
    have het := Real.exp_pos t
    set J : ℝ≥0∞ := ∫⁻ z in W, lft hI (SL2.aSL t • z) ∂ν with hJ
    have hJfin : J ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal 72 * ν W)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) ?_
      rw [← setLIntegral_const]
      exact lintegral_mono fun z => lft_le hI hP _
    have hswap : ENNReal.ofReal (2 * π) * J =
        ∫⁻ z in W, (∫⁻ θ in Ioc 0 (2 * π), lft hI (SL2.aSL t • SL2.rSL θ • z)) ∂ν := by
      have h1 : ∀ θ : ℝ, J = ∫⁻ z in W, lft hI (SL2.aSL t • SL2.rSL θ • z) ∂ν := fun θ => by
        have h2 := (hinv (SL2.rSL θ)).setLIntegral_comp_preimage hWm (ham t)
        rw [hWr θ] at h2
        exact h2.symm
      rw [lintegral_lintegral_swap]
      · rw [← lintegral_congr fun θ => h1 θ, setLIntegral_const, Real.volume_Ioc, sub_zero,
          mul_comm]
      · refine (hφm.comp ?_).aemeasurable
        have h2 : Continuous fun q : (SL(2, ℝ) ⧸ Δ) × ℝ => SL2.rSL q.2 • q.1 :=
          Continuous.smul (f := fun q : (SL(2, ℝ) ⧸ Δ) × ℝ => SL2.rSL q.2) (g := fun q => q.1)
            (SL2.continuous_rSL.comp continuous_snd) continuous_fst
        exact (h2.const_smul (SL2.aSL t)).measurable
    have hin : ∀ z ∈ W, ang t * ENNReal.ofReal (Nr P g₀ (Real.exp t / c)) ≤
        ∫⁻ θ in Ioc 0 (2 * π), lft hI (SL2.aSL t • SL2.rSL θ • z) ∧
        ∫⁻ θ in Ioc 0 (2 * π), lft hI (SL2.aSL t • SL2.rSL θ • z) ≤
          ang t * ENNReal.ofReal (Nr P g₀ (c ^ 2 * Real.exp t)) := by
      rintro _ ⟨g, hg, rfl⟩
      have hg' : g ∈ near c g₀ := interior_subset hg
      have h1 : ∀ θ : ℝ, lft hI (SL2.aSL t • SL2.rSL θ • ((g : SL(2, ℝ)) : SL(2, ℝ) ⧸ Δ)) =
          Th P (SL2.aSL t * SL2.rSL θ * g) := fun θ => by
        rw [mul_assoc]; rfl
      simp_rw [h1]
      have h0 : (0 : ℤ × ℤ) ∉ P := fun h => zero_notMem_prim (hP h)
      constructor
      · refine le_trans ?_ (le_circle h0 g t)
        rw [Nn_eq_ofReal hP]
        gcongr
        refine Nr_le_of hP fun p _ hp => ?_
        rw [le_div_iff₀ hc0, mul_comm] at hp
        exact (hg' (iv p)).1.trans hp
      · refine (circle_le h0 g t).trans ?_
        rw [Nn_eq_ofReal hP]
        gcongr
        refine Nr_le_of hP fun p _ hp => ?_
        calc √(nq (ap g₀ (iv p))) ≤ c * √(nq (ap g (iv p))) := (hg' (iv p)).2
          _ ≤ c * (Real.exp t * √(1 + Real.exp (-(4 * t)))) := by gcongr
          _ ≤ c * (Real.exp t * c) := by gcongr
          _ = _ := by ring
    have hreal : (ENNReal.ofReal (2 * π) * J).toReal = 2 * π * J.toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h2π.le]
    have hconst : ∀ N : ℝ, 0 ≤ N → (ang t * ENNReal.ofReal N * ν W).toReal =
        (ang t).toReal * (ν W).toReal * N := fun N hN => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hN]; ring
    have hcfin : ∀ N : ℝ, ang t * ENNReal.ofReal N * ν W ≠ ∞ := fun N =>
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ang_ne_top t) ENNReal.ofReal_ne_top)
        (measure_ne_top _ _)
    constructor
    · rw [← hreal, ← hconst _ (Nr_nonneg _ _ _)]
      refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJfin) ?_
      rw [hswap, ← setLIntegral_const]
      exact setLIntegral_mono' hWm fun z hz => (hin z hz).1
    · rw [← hreal, ← hconst _ (Nr_nonneg _ _ _)]
      refine ENNReal.toReal_mono (hcfin _) ?_
      rw [hswap, ← setLIntegral_const]
      exact setLIntegral_mono' hWm fun z hz => (hin z hz).2

end Window

/-! ## The limit -/

lemma mean_pos [BorelSpace (SL(2, ℝ) ⧸ Δ)] {ν : Measure (SL(2, ℝ) ⧸ Δ)}
    [IsProbabilityMeasure ν] (hpos : ∀ U : Set (SL(2, ℝ) ⧸ Δ), IsOpen U → U.Nonempty → ν U ≠ 0)
    (hI : IsInv Δ PrimP) : 0 < ∫ z, (lft hI z).toReal ∂ν := by
  classical
  set U : Set SL(2, ℝ) := {g | 0 < (ap g (0, 1)).2 ∧ (ap g (0, 1)).2 < 1 ∧
    |(ap g (0, 1)).1| < (ap g (0, 1)).2} with hU
  have hc : Continuous fun g : SL(2, ℝ) => ap g (0, 1) :=
    continuous_ap.comp (continuous_id.prodMk continuous_const)
  have hUo : IsOpen U := by
    have h1 := isOpen_lt (f := fun _ : SL(2, ℝ) => (0 : ℝ)) continuous_const hc.snd
    have h2 := isOpen_lt (g := fun _ : SL(2, ℝ) => (1 : ℝ)) hc.snd continuous_const
    exact h1.inter (h2.inter (isOpen_lt hc.fst.abs hc.snd))
  have hUne : U.Nonempty := by
    refine ⟨SL2.aSL 1, ?_⟩
    simp only [hU, mem_ofPred_eq, ap_a, mul_zero, mul_one, abs_zero]
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by norm_num), Real.exp_pos _⟩
  set V : Set (SL(2, ℝ) ⧸ Δ) := (QuotientGroup.mk : SL(2, ℝ) → SL(2, ℝ) ⧸ Δ) '' U
  have hVo : IsOpen V := QuotientGroup.isOpenMap_coe _ hUo
  have hV : ν V ≠ 0 := hpos V hVo (hUne.image _)
  have h1 : ∀ z ∈ V, 1 ≤ lft hI z := by
    rintro _ ⟨g, ⟨h2, h3, h4⟩, rfl⟩
    rw [lft_mk]
    have h5 : ((0, 1) : ℤ × ℤ) ∈ PrimP ∧ ap g (iv (0, 1)) ∈ tri := by
      have h6 : iv (0, 1) = (0, 1) := by simp [iv]
      rw [h6]
      exact ⟨by simp [PrimP], h2, h3.le, h4.le⟩
    refine le_trans ?_ (le_tsum _ ((0, 1) : ℤ × ℤ))
    rw [ite_eq_left h5]
  rw [integral_toReal (measurable_lft hI).aemeasurable (ae_of_all _ fun z =>
    (lft_le hI subset_rfl z).trans_lt ENNReal.ofReal_lt_top)]
  refine ENNReal.toReal_pos ?_ ?_
  · have h2 : ν V ≤ ∫⁻ z, lft hI z ∂ν := by
      rw [← lintegral_indicator_one hVo.measurableSet]
      refine lintegral_mono fun z => ?_
      by_cases hz : z ∈ V
      · rw [indicator_of_mem hz]; exact h1 z hz
      · rw [indicator_of_notMem hz]; exact zero_le
    exact fun h => hV (le_antisymm (h2.trans h.le) zero_le)
  · refine ne_top_of_le_ne_top (b := ENNReal.ofReal 72) ENNReal.ofReal_ne_top ?_
    refine (lintegral_mono fun z => lft_le hI subset_rfl z).trans ?_
    rw [lintegral_const, measure_univ, mul_one]

/-- the comparison of two counts with known limits of their averages -/
lemma limit_of_windows {f q : ℝ → ℝ} {a b Q : ℝ} (hb : 0 < b) (hf : ∀ R, 0 ≤ f R)
    (hq : ∀ R, 0 ≤ q R) (hQ : Tendsto (fun R => q R / R ^ 2) atTop (𝓝 Q))
    (h : ∀ c : ℝ, 1 < c → ∃ (w : ℝ) (A x y : ℝ → ℝ), 0 < w ∧ (∀ t, 0 < A t) ∧
      Tendsto x atTop (𝓝 (a * w)) ∧ Tendsto y atTop (𝓝 (b * w)) ∧
      ∀ᶠ t in atTop, (A t * f (Real.exp t / c) ≤ x t ∧ x t ≤ A t * f (c ^ 2 * Real.exp t)) ∧
        (A t * q (Real.exp t / c) ≤ y t ∧ y t ≤ A t * q (c ^ 2 * Real.exp t))) :
    Tendsto (fun R => f R / R ^ 2) atTop (𝓝 (a / b * Q)) := by
  have hup : ∀ c : ℝ, 1 < c → ∀ u, a / b * (c ^ 6 * Q) < u → ∀ᶠ R in atTop, f R / R ^ 2 < u := by
    intro c hc u hu
    have hc0 : 0 < c := by linarith
    obtain ⟨w, A, x, y, hw, hA, hx, hy, hev⟩ := h c hc
    have hlog : Tendsto (fun R : ℝ => Real.log (c * R)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hc0)
    have h1 : Tendsto (fun R => x (Real.log (c * R)) / y (Real.log (c * R)) *
        (c ^ 6 * (q (c ^ 3 * R) / (c ^ 3 * R) ^ 2))) atTop (𝓝 (a / b * (c ^ 6 * Q))) := by
      have h2 := (hx.comp hlog).div (hy.comp hlog) (by positivity : b * w ≠ 0)
      rw [mul_div_mul_right _ _ hw.ne'] at h2
      exact h2.mul ((hQ.comp (tendsto_id.const_mul_atTop (by positivity : 0 < c ^ 3))).const_mul _)
    filter_upwards [h1.eventually_lt_const hu, hlog.eventually hev, eventually_gt_atTop 0,
      (hy.comp hlog).eventually_const_lt (show 0 < b * w by positivity)] with R h2 h3 hR h4
    refine lt_of_le_of_lt ?_ h2
    rw [Real.exp_log (by positivity)] at h3
    obtain ⟨⟨h5, -⟩, -, h6⟩ := h3
    rw [mul_div_cancel_left₀ _ hc0.ne'] at h5
    rw [show c ^ 2 * (c * R) = c ^ 3 * R by ring] at h6
    set s := Real.log (c * R)
    have h7 : f R * y s ≤ x s * q (c ^ 3 * R) := by
      have h8 : A s * (f R * y s) ≤ A s * (x s * q (c ^ 3 * R)) := by
        calc A s * (f R * y s) = (A s * f R) * y s := by ring
          _ ≤ x s * (A s * q (c ^ 3 * R)) := by
              refine mul_le_mul h5 h6 h4.le ((mul_nonneg (hA s).le (hf R)).trans h5)
          _ = _ := by ring
      exact le_of_mul_le_mul_left h8 (hA s)
    have h9 : x s / y s * (c ^ 6 * (q (c ^ 3 * R) / (c ^ 3 * R) ^ 2)) =
        (x s * q (c ^ 3 * R)) / y s / R ^ 2 := by
      have : y s ≠ 0 := (show 0 < y s from h4).ne'
      field_simp
    rw [h9]
    gcongr
    exact (le_div_iff₀ (show 0 < y s from h4)).2 h7
  have hlo : ∀ c : ℝ, 1 < c → ∀ u, u < a / b * ((c ^ 6)⁻¹ * Q) →
      ∀ᶠ R in atTop, u < f R / R ^ 2 := by
    intro c hc u hu
    have hc0 : 0 < c := by linarith
    obtain ⟨w, A, x, y, hw, hA, hx, hy, hev⟩ := h c hc
    have hlog : Tendsto (fun R : ℝ => Real.log ((c ^ 2)⁻¹ * R)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
    have h1 : Tendsto (fun R => x (Real.log ((c ^ 2)⁻¹ * R)) / y (Real.log ((c ^ 2)⁻¹ * R)) *
        ((c ^ 6)⁻¹ * (q ((c ^ 3)⁻¹ * R) / ((c ^ 3)⁻¹ * R) ^ 2))) atTop
        (𝓝 (a / b * ((c ^ 6)⁻¹ * Q))) := by
      have h2 := (hx.comp hlog).div (hy.comp hlog) (by positivity : b * w ≠ 0)
      rw [mul_div_mul_right _ _ hw.ne'] at h2
      exact h2.mul ((hQ.comp (tendsto_id.const_mul_atTop
        (by positivity : 0 < (c ^ 3)⁻¹))).const_mul _)
    filter_upwards [h1.eventually_const_lt hu, hlog.eventually hev, eventually_gt_atTop 0,
      (hy.comp hlog).eventually_const_lt (show 0 < b * w by positivity)] with R h2 h3 hR h4
    refine lt_of_lt_of_le h2 ?_
    rw [Real.exp_log (by positivity)] at h3
    obtain ⟨⟨-, h5⟩, h6, -⟩ := h3
    rw [show c ^ 2 * ((c ^ 2)⁻¹ * R) = R by field_simp] at h5
    rw [show (c ^ 2)⁻¹ * R / c = (c ^ 3)⁻¹ * R by field_simp] at h6
    set s := Real.log ((c ^ 2)⁻¹ * R)
    have h7 : x s * q ((c ^ 3)⁻¹ * R) ≤ f R * y s := by
      have h8 : A s * (x s * q ((c ^ 3)⁻¹ * R)) ≤ A s * (f R * y s) := by
        calc A s * (x s * q ((c ^ 3)⁻¹ * R)) = x s * (A s * q ((c ^ 3)⁻¹ * R)) := by ring
          _ ≤ (A s * f R) * y s :=
              mul_le_mul h5 h6 (mul_nonneg (hA s).le (hq _)) (mul_nonneg (hA s).le (hf R))
          _ = _ := by ring
      exact le_of_mul_le_mul_left h8 (hA s)
    have h9 : x s / y s * ((c ^ 6)⁻¹ * (q ((c ^ 3)⁻¹ * R) / ((c ^ 3)⁻¹ * R) ^ 2)) =
        (x s * q ((c ^ 3)⁻¹ * R)) / y s / R ^ 2 := by
      have : y s ≠ 0 := (show 0 < y s from h4).ne'
      field_simp
    rw [h9]
    gcongr
    exact (div_le_iff₀ (show 0 < y s from h4)).2 h7
  rw [tendsto_order]
  constructor
  · intro u hu
    have h1 : Tendsto (fun c : ℝ => a / b * ((c ^ 6)⁻¹ * Q)) (𝓝[>] 1)
        (𝓝 (a / b * (((1 : ℝ) ^ 6)⁻¹ * Q))) :=
      (tendsto_const_nhds.mul ((((continuous_pow 6).tendsto (1 : ℝ)).inv₀ (by norm_num)).mul
        tendsto_const_nhds)).mono_left nhdsWithin_le_nhds
    rw [one_pow, inv_one, one_mul] at h1
    obtain ⟨c, h2, h3⟩ := ((h1.eventually_const_lt hu).and self_mem_nhdsWithin).exists
    exact hlo c h3 u h2
  · intro u hu
    have h1 : Tendsto (fun c : ℝ => a / b * (c ^ 6 * Q)) (𝓝[>] 1) (𝓝 (a / b * ((1 : ℝ) ^ 6 * Q))) :=
      (tendsto_const_nhds.mul (((continuous_pow 6).tendsto (1 : ℝ)).mul
        tendsto_const_nhds)).mono_left nhdsWithin_le_nhds
    rw [one_pow, one_mul] at h1
    obtain ⟨c, h2, h3⟩ := ((h1.eventually_lt_const hu).and self_mem_nhdsWithin).exists
    exact hup c h3 u h2

/-- **the count of a `Δ`-invariant set of primitive vectors has a limit, the same for all `g`** -/
theorem exists_limit (hΔ : Δ ≤ specialLinearIntSubgroup 2) {κ : Type*} [Finite κ]
    (r : κ → SL(2, ℝ)) (hr : ∀ γ ∈ specialLinearIntSubgroup 2, ∃ i, γ * r i ∈ Δ)
    (hP : P ⊆ PrimP) (hI : IsInv Δ P) (hI' : IsInv Δ PrimP) :
    ∃ L : ℝ, ∀ g : SL(2, ℝ), Tendsto (fun R => Nr P g R / R ^ 2) atTop (𝓝 L) := by
  obtain ⟨ν, hν, hT, hB, hinv, hpos, hmix⟩ := exists_mixing Δ hΔ r hr
  refine ⟨(∫ z, (lft hI z).toReal ∂ν) / (∫ z, (lft hI' z).toReal ∂ν) * (6 / π), fun g₀ => ?_⟩
  refine limit_of_windows (mean_pos hpos hI') (Nr_nonneg P g₀) (Nr_nonneg PrimP g₀)
    (tendsto_prim g₀) fun c hc => ?_
  obtain ⟨w, hw, hw'⟩ := window hinv hpos hmix g₀ hc
  obtain ⟨x, hx, hx'⟩ := hw' P hP hI
  obtain ⟨y, hy, hy'⟩ := hw' PrimP subset_rfl hI'
  have h2π : (0 : ℝ) < 2 * π := by positivity
  refine ⟨w, fun t => (ang t).toReal * w / (2 * π), x, y, hw, fun t => ?_, hx, hy, ?_⟩
  · have := ENNReal.toReal_pos (ang_ne_zero t) (ang_ne_top t)
    positivity
  · have key : ∀ t N z : ℝ, (ang t).toReal * w * N ≤ 2 * π * z →
        (ang t).toReal * w / (2 * π) * N ≤ z := fun t N z h => by
      rw [div_mul_eq_mul_div, div_le_iff₀ h2π]; linarith
    have key' : ∀ t N z : ℝ, 2 * π * z ≤ (ang t).toReal * w * N →
        z ≤ (ang t).toReal * w / (2 * π) * N := fun t N z h => by
      rw [div_mul_eq_mul_div, le_div_iff₀ h2π]; linarith
    filter_upwards [hx', hy'] with t h1 h2
    exact ⟨⟨key _ _ _ h1.1, key' _ _ _ h1.2⟩, key _ _ _ h2.1, key' _ _ _ h2.2⟩

end Sat20
end RationalBilliards
