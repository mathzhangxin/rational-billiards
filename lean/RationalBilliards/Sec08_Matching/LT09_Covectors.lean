/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.LT07_BothCases
import RationalBilliards.Sec10_Mixed.StageTestObjects

/-!
# The length test of Lemmas 8.8 and 10.2, IX: the covectors in coordinates, and the mixed field

* `covCoord f E`: the coordinates, in the flat frame `E` of `F`, of the covector `f|_F`;
  `covCoord_dot`: its value on the coordinate vector of a flat vector `E q` is `f (E q)`. So the
  residual `|c(q_j)| ≤ ζ` of `discrete_volTest`, `mixed_ops` is the paper's: with `f = Ω(H₀πx, ·) -
  a₀ Ω(x,y) ω` (tex 3511–3516, "the absolute scalar residual is at most `ζ`", 3524) resp. `f =
  Ω(H₀x + ap, ·)` (tex 4362).
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Thm18.Sat9Len

open Sat9Orth MixedCase MixedForecast Dynamics Moduli FlatGr Cor59Alg Thm18.Cover
  Thm18.Cover.FlatBundle Sat8HH StageMixedV6

/-- the coordinates of the restriction of `f` to the plane with frame `E` -/
noncomputable def covCoord {n k : ℕ} (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (E : Matrix (Fin n) (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i => f (E *ᵥ Pi.single i 1)

lemma covCoord_dot {n k : ℕ} (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (E : Matrix (Fin n) (Fin k) ℝ)
    (q : Fin k → ℝ) : (covCoord f E).ofLp ⬝ᵥ q = f (E *ᵥ q) := by
  have h : q = ∑ i, q i • (Pi.single i 1 : Fin k → ℝ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h]
  rw [Matrix.mulVec_sum, map_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

lemma covCoord_add {n k : ℕ} (f f' : (Fin n → ℝ) →ₗ[ℝ] ℝ) (E : Matrix (Fin n) (Fin k) ℝ) :
    covCoord (f + f') E = covCoord f E + covCoord f' E := rfl

lemma covCoord_smul {n k : ℕ} (c : ℝ) (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (E : Matrix (Fin n) (Fin k) ℝ) :
    covCoord (c • f) E = c • covCoord f E := rfl

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {𝔐 : SurfaceModel g κ A} (SI : StratumInputs 𝔐 μ) (FI : FlatInputs SI.G)

/-- the absolute covector `v ↦ Ω(z, ι v)` of a vector `z` (`ι` the placement of the absolute
coordinates) -/
noncomputable def absCov {N n : ℕ} (Ω : En n →L[ℝ] En n →L[ℝ] ℝ) (ι : (Fin N → ℝ) →ₗ[ℝ] En n)
    (z : En n) : (Fin N → ℝ) →ₗ[ℝ] ℝ := (Ω z).toLinearMap ∘ₗ ι

lemma cubeRow_line {n p : ℕ} (x₀ : En n) (wd : Fin (p + 1) → En n) (y : Fin (p + 1) → ℝ) (s : ℝ) :
    cubeRow x₀ wd (y + s • Pi.single 0 1) = cubeRow x₀ wd y + s • wd 0 := by
  have h : ∑ i, (s • (Pi.single 0 1 : Fin (p + 1) → ℝ)) i • wd i = s • wd 0 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  simp only [cubeRow, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  rw [h, add_assoc]

/-- **The length test on the chords of one alternative, mixed case** (tex 4377–4404). `As` the
rows of one alternative `a z₀ + z'`. For each row `t ∈ As`: `om t` the point `Y`, `row t` the chart
datum of the row, `Ef t` the flat frame of `F(x(t))`, `qr t` the normal of the row. Hypotheses, in
order:
* the rows are good (`exists_goodRow_stage`: outside mass `C e^{-cu}`);
* (D) `row t` is a lift in the compact chart, with the frame `Ef t` from the compact set;
* (D) the normal is the representative `q_j` of the row, up to the radical of `Ω` and up to the
  factor `lq = Ω(p, q_j)`, `|lq| ≤ C_q` ("we normalize `q_j` by dividing by `Ω(p,q_j)` … This
  factor and its reciprocal are bounded on the retained patches", tex 4210–4213);
* (G) along a chord the frame is constant ("Along each chord parallel to `y`, both `F(x)` and
  `G(x)` are fixed", tex 4394) and the rows are the horocycle ("exactly on that chord", tex 4398);
* (compactness) the covectors are bounded by `C_c`. -/
def ChordTest {𝒴 : Type*} [PseudoMetricSpace 𝒴] {l : ℕ} (K : Set 𝒴) (Ψ : 𝒴 → SI.G.Mt)
    (KE : Set (Fin SI.G.V.N → Fin (l + 2) → ℝ)) (Cc Cq cκ D₁ ε : ℝ) (L : ℕ) (cθ : ℝ)
    (u : ℕ) (ζ : ℝ) : Prop :=
  ∀ {Fg : FlatBundle FI 0 → bSub FI (l + 1)} {Fk : FlatBundle FI 0 → bSub FI (l + 1 + 1)}
    {w : FlatBundle FI 0 → Fin (SI.G.V.N - 2) → ℝ} {j : ℕ} {δ : ℝ} {n p : ℕ}
    (H₀ : En n →L[ℝ] En n) (Ω : En n →L[ℝ] En n →L[ℝ] ℝ) (pv : En n) (a : ℝ)
    (ι : (Fin SI.G.V.N → ℝ) →ₗ[ℝ] En n) (x₀ : En n) (wd : Fin (p + 1) → En n)
    (As : Set (Fin (p + 1) → ℝ)) (Ef : (Fin (p + 1) → ℝ) → Fin SI.G.V.N → Fin (l + 2) → ℝ)
    (row : (Fin (p + 1) → ℝ) → 𝒴) (om : (Fin (p + 1) → ℝ) → FlatBundle FI 0)
    (qr : (Fin (p + 1) → ℝ) → En n) (hl : ℝ), 0 < hl →
    (∀ t ∈ As, GoodRow SI FI Fg Fk w j ((L * u : ℕ) : ℝ) (D₁ * u) ε δ (om t)) →
    (∀ t ∈ As, row t ∈ K ∧ IsRowLift SI FI Fk j (om t) (Ψ (row t)) (Matrix.of (Ef t))) →
    (∀ t ∈ As, Ef t ∈ KE) →
    (∀ t ∈ As, ∀ q', IsRepCoord SI FI Fg w j (om t) (Ψ (row t)) (Matrix.of (Ef t)) q' →
      ∃ lq : ℝ, |lq| ≤ Cq ∧ ∀ v, Ω v (ι (Matrix.of (Ef t) *ᵥ q')) = lq * Ω v (qr t)) →
    (∀ t ∈ As, ∀ s ∈ Icc (-hl) hl, t + s • Pi.single 0 1 ∈ As →
      Ef (t + s • Pi.single 0 1) = Ef t ∧
        Ψ (row (t + s • Pi.single 0 1)) = SL2.uSL (s / hl) • Ψ (row t)) →
    (∀ t ∈ As, eucl (covCoord (absCov Ω ι (H₀ (cubeRow x₀ wd t) + a • pv))
      (Matrix.of (Ef t))).ofLp ≤ Cc) →
    ∀ y ∈ As, ∃ (Tt : ℝ → EuclideanSpace ℝ (Fin (l + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (l + 2)))
      (B₁ : EuclideanSpace ℝ (Fin (l + 2))),
      (∀ σ x, ‖Tt σ x‖ ^ 2 = Real.exp (-(SI.Λ (l + 1) * ((L * u : ℕ) : ℝ))) ^ 2 *
        hypVolSq (fwd SI.G ((L * u : ℕ) : ℝ) (Matrix.of (Ef y)) (Ψ (row y)) σ) x.ofLp) ∧
      (∀ v v' : EuclideanSpace ℝ (Fin (l + 2)), ‖v‖ + ‖v'‖ = 1 →
        volume {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧
          ‖Tt σ' (v + σ' • v')‖ < cθ * Real.exp (-(D₁ * u))} ≤ ENNReal.ofReal δ) ∧
      ∀ s ∈ Icc (-hl) hl, y + s • Pi.single 0 1 ∈ As →
        |Ω (H₀ (cubeRow x₀ wd (y + s • Pi.single 0 1)) + a • pv)
          (qr (y + s • Pi.single 0 1))| ≤ ζ →
        ‖Tt (s / hl) (covCoord (absCov Ω ι (H₀ (cubeRow x₀ wd y) + a • pv))
          (Matrix.of (Ef y)) + (s / hl) • B₁)‖ ≤
          cκ * Real.exp (-(u : ℝ)) * (cθ * Real.exp (-(D₁ * u))) / 2

/-- **The length test of the mixed graph tests** (tex 4377–4404); constants as in `mixed_ops`:
`c_θ`, then `u` large, then any `ζ` with `C_q ζ ≤ e^{-(D₁+2)u}`; no mesh and no transport (tex
4399–4401). -/
theorem mixed_htest {𝒴 : Type*} [PseudoMetricSpace 𝒴] {l : ℕ} (hlN : l + 2 ≤ SI.G.V.N - 2)
    {K : Set 𝒴} (hK : IsCompact K) {Ψ : 𝒴 → SI.G.Mt} (hΨ : ContinuousOn Ψ K)
    {KE : Set (Fin SI.G.V.N → Fin (l + 2) → ℝ)} (hKE : IsCompact KE)
    (hinj : ∀ E ∈ KE, Function.Injective (Matrix.of E).mulVec) {Cc Cq cκ : ℝ} (hCc : 0 ≤ Cc)
    (hCq : 0 ≤ Cq) (hcκ : 0 < cκ) {D₁ ε : ℝ} {L : ℕ} (hD : 0 < D₁)
    (hLg : D₁ + 2 < L * ((SI.Λ (l + 1) - SI.Λ l) - (SI.Λ (l + 2) - SI.Λ (l + 1))))
    (hεL : 2 * ε * L < 1 / 2) :
    ∃ cθ : ℝ, 0 < cθ ∧ ∀ᶠ u : ℕ in atTop, ∀ ζ : ℝ, 0 ≤ ζ →
      Cq * ζ ≤ Real.exp (-((D₁ + 2) * u)) → ChordTest SI FI K Ψ KE Cc Cq cκ D₁ ε L cθ u ζ := by
  obtain ⟨cθ, hcθ, h⟩ := mixed_ops SI FI hlN hK hΨ hKE hinj hCc hcκ hD hLg hεL
  refine ⟨cθ, hcθ, ?_⟩
  filter_upwards [h] with u hu ζ hζ0 hζ
  intro Fg Fk w j δ n p H₀ Ω pv a ι x₀ wd As Ef row om qr hl hl0 hgood hrow hEf hqr hch hcb y hy
  set pen : (Fin (p + 1) → ℝ) → EuclideanSpace ℝ (Fin (l + 2)) := fun t =>
    covCoord (absCov Ω ι (H₀ (cubeRow x₀ wd t) + a • pv)) (Matrix.of (Ef t)) with hpen
  set B₁ : EuclideanSpace ℝ (Fin (l + 2)) :=
    hl • covCoord (absCov Ω ι (H₀ (wd 0))) (Matrix.of (Ef y)) with hB₁
  -- the pencil along the chord
  have hline : ∀ s ∈ Icc (-hl) hl, y + s • Pi.single 0 1 ∈ As →
      pen (y + s • Pi.single 0 1) = pen y + (s / hl) • B₁ := by
    intro s hs hsA
    simp only [hpen, (hch y hy s hs hsA).1]
    rw [cubeRow_line, hB₁, smul_smul, div_mul_cancel₀ _ hl0.ne', ← covCoord_smul, ← covCoord_add]
    congr 1
    refine LinearMap.ext fun v => ?_
    simp only [absCov, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add,
      map_smul, ContinuousLinearMap.coe_coe, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hmem : ∀ σ ∈ Icc (-1 : ℝ) 1, σ * hl ∈ Icc (-hl) hl := fun σ hσ => by
    constructor <;> nlinarith [hσ.1, hσ.2]
  obtain ⟨Tt, h1, h2, h3⟩ := hu (Cq * ζ) (mul_nonneg hCq hζ0) hζ (om y) (row y) (Ef y)
    (hgood y hy) (hrow y hy).1 (hEf y hy)
    (hrow y hy).2 (pen y) B₁ (fun σ => y + (σ * hl) • Pi.single 0 1 ∈ As ∧
      |Ω (H₀ (cubeRow x₀ wd (y + (σ * hl) • Pi.single 0 1)) + a • pv)
        (qr (y + (σ * hl) • Pi.single 0 1))| ≤ ζ) (by
      rintro σ hσ ⟨hA, hres⟩
      have e1 := hline _ (hmem σ hσ) hA
      rw [mul_div_cancel_right₀ _ hl0.ne'] at e1
      obtain ⟨e2, e3⟩ := hch y hy _ (hmem σ hσ) hA
      rw [mul_div_cancel_right₀ _ hl0.ne'] at e3
      obtain ⟨hK', hlift⟩ := hrow _ hA
      rw [e2] at hlift
      refine ⟨by rw [← e1]; exact hcb _ hA, om _, hgood _ hA, row _, hK', e3, hlift,
        fun q' hq' => ?_⟩
      rw [← e1]
      simp only [hpen, e2]
      rw [covCoord_dot]
      obtain ⟨lq, hlq, h4⟩ := hqr _ hA q' (by rw [e2]; exact hq')
      have h5 := h4 (H₀ (cubeRow x₀ wd (y + (σ * hl) • Pi.single 0 1)) + a • pv)
      rw [e2] at h5
      change |Ω _ (ι _)| ≤ _
      rw [h5, abs_mul]
      exact mul_le_mul hlq hres (abs_nonneg _) hCq)
  refine ⟨Tt, B₁, h1, h2, fun s hs hsA hres => ?_⟩
  have hσ : s / hl ∈ Icc (-1 : ℝ) 1 := by
    constructor
    · rw [le_div_iff₀ hl0]; linarith [hs.1]
    · rw [div_le_iff₀ hl0]; linarith [hs.2]
  have e4 : s / hl * hl = s := div_mul_cancel₀ _ hl0.ne'
  exact h3 (s / hl) hσ (by simp only [e4]; exact ⟨hsA, hres⟩)

end Thm18.Sat9Len
end RationalBilliards
