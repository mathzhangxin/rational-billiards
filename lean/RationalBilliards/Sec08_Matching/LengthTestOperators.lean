/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.TwoIntervalAsLengthTest
import RationalBilliards.Sec08_Matching.JointTests

/-!
# The operators of the length test from exterior volumes

Proposition 6.1 bounds exterior volumes of planes and covectors, while the length test of Lemma 8.8
(tex 3495–3562) uses operators on wedges. The passage: `length_opL` from the space of the
contracted wedge to the test space, with the numbers of the strip count (`VolPar`) and the test at
one point (`VolTest`).
-/

open MeasureTheory Set Matrix
open scoped ENNReal

noncomputable section

namespace RationalBilliards
namespace Sat8HH

open Sat8OrigTwoInt

/-- the test space: contracted wedges, and the space of the second graph test -/
abbrev TestSpace (k n : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))

/-- the second summand, isometrically (`TestsInRE.ιΔ`) -/
def ιΔ (k n : ℕ) : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] TestSpace k n where
  toFun x := WithLp.toLp 2 (0, x)
  map_add' x y := WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
  map_smul' c x := WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
  norm_map' x := by
    show ‖(WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), x) : TestSpace k n)‖ = ‖x‖
    rw [WithLp.prod_norm_eq_of_L2]
    simp [Real.sqrt_sq]

/-- length of the set where an affine pencil of vectors is small, uniformly in the normalized
pencil -/
theorem volume_pencil_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : ℝ}
    (hθ1 : θ ≤ 1 / 2) (a b : E) (hab : ‖a‖ + ‖b‖ = 1) :
    volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ ‖a + s • b‖ < θ} ≤ ENNReal.ofReal (16 * θ) := by
  rcases Set.eq_empty_or_nonempty {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ ‖a + s • b‖ < θ} with h0 | h0
  · rw [h0, measure_empty]; exact zero_le
  obtain ⟨s₀, hs₀, hs₀'⟩ := h0
  have hθ : 0 < θ := (norm_nonneg _).trans_lt hs₀'
  have hb : 1 / 4 ≤ ‖b‖ := by
    have h1 : ‖a‖ ≤ ‖a + s₀ • b‖ + ‖s₀ • b‖ := by
      have := norm_sub_le (a + s₀ • b) (s₀ • b)
      rwa [add_sub_cancel_right] at this
    have h2 : ‖s₀ • b‖ ≤ ‖b‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 hs₀)
    linarith
  refine (measure_mono (t := Icc (s₀ - 8 * θ) (s₀ + 8 * θ)) ?_).trans ?_
  · rintro s ⟨_, hs⟩
    have h1 : |s - s₀| * ‖b‖ < 2 * θ := by
      have h3 : (s - s₀) • b = (a + s • b) - (a + s₀ • b) := by
        rw [sub_smul]; abel
      have h4 := norm_sub_le (a + s • b) (a + s₀ • b)
      rw [← h3, norm_smul, Real.norm_eq_abs] at h4
      linarith
    have h2 : |s - s₀| ≤ 8 * θ := by nlinarith [abs_nonneg (s - s₀)]
    rw [abs_le] at h2
    exact ⟨by linarith, by linarith⟩
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- the operator `T ⊕ id` of the test space -/
def opL {k : ℕ} (n : ℕ) (T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    TestSpace k n →L[ℝ] TestSpace k n :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin k))
      (EuclideanSpace ℝ (Fin n))).symm : _ →L[ℝ] TestSpace k n) ∘L
    (T.prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) ∘L
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin k))
      (EuclideanSpace ℝ (Fin n))) : TestSpace k n →L[ℝ] _)

lemma opL_fst {k n : ℕ} (T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : TestSpace k n) : (opL n T x).fst = T x.fst := rfl

lemma opL_snd {k n : ℕ} (T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : TestSpace k n) : (opL n T x).snd = x.snd := rfl

/-- a pencil, one of whose normalized parts is at least `1/2`, rescaled -/
private lemma pencil_half {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ℝ → E →L[ℝ] F) {θ : ℝ} {m : ℝ≥0∞}
    (h : ∀ v u : E, ‖v‖ + ‖u‖ = 1 →
      volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ ‖T s (v + s • u)‖ < 2 * θ} ≤ m)
    (hθ : 0 ≤ θ) (v u : E) (hvu : 1 / 2 ≤ ‖v‖ + ‖u‖) :
    volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ ‖T s (v + s • u)‖ < θ} ≤ m := by
  have hr0 : 0 < ‖v‖ + ‖u‖ := by linarith
  set r := (‖v‖ + ‖u‖)⁻¹ with hr
  have hrp : 0 < r := inv_pos.2 hr0
  have hr2 : r ≤ 2 := by
    rw [hr]; exact inv_le_of_inv_le₀ two_pos (by linarith)
  refine (measure_mono ?_).trans (h (r • v) (r • u) ?_)
  · rintro s ⟨hs, hs'⟩
    refine ⟨hs, ?_⟩
    have h1 : r • v + s • r • u = r • (v + s • u) := by rw [smul_add, smul_comm]
    rw [h1, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hrp]
    nlinarith [norm_nonneg (T s (v + s • u))]
  · rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hrp, ← mul_add]
    exact inv_mul_cancel₀ hr0.ne'

/-- **the length test on the test space** from the one on the space of the contracted wedges -/
theorem length_opL {k : ℕ} (n : ℕ)
    (T : ℝ → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) {θ δ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 4) (hδ : 0 ≤ δ)
    (h : ∀ v u : EuclideanSpace ℝ (Fin k), ‖v‖ + ‖u‖ = 1 →
      volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ ‖T s (v + s • u)‖ < 2 * θ} ≤ ENNReal.ofReal δ)
    (v u : TestSpace k n) (hvu : ‖v‖ + ‖u‖ = 1) :
    volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ ‖opL n (T s) (v + s • u)‖ < θ} ≤
      ENNReal.ofReal (δ + 32 * θ) := by
  have hle1 : ∀ x : TestSpace k n, ‖x.fst‖ ≤ ‖x‖ := fun x => by
    rw [WithLp.prod_norm_eq_of_L2]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x.snd‖])
  have hle2 : ∀ x : TestSpace k n, ‖x.snd‖ ≤ ‖x‖ := fun x => by
    rw [WithLp.prod_norm_eq_of_L2]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x.fst‖])
  have hsum : ∀ x : TestSpace k n, ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ := fun x => by
    rw [WithLp.prod_norm_eq_of_L2]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by
      nlinarith [mul_nonneg (norm_nonneg x.fst) (norm_nonneg x.snd)]⟩
  have hv := hsum v
  have hu := hsum u
  rcases le_or_gt (1 / 2) (‖v.fst‖ + ‖u.fst‖) with h1 | h1
  · refine (measure_mono ?_).trans ((pencil_half T h hθ v.fst u.fst h1).trans
      (ENNReal.ofReal_le_ofReal (by linarith)))
    rintro s ⟨hs, hs'⟩
    have e : (opL n (T s) (v + s • u)).fst = T s (v.fst + s • u.fst) := by
      rw [opL_fst, WithLp.add_fst, WithLp.smul_fst]
    refine ⟨hs, ?_⟩
    rw [← e]
    exact (hle1 _).trans_lt hs'
  · have h2 : 1 / 2 ≤ ‖v.snd‖ + ‖u.snd‖ := by linarith
    refine (measure_mono ?_).trans ((pencil_half
      (fun _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      (fun a b hab => volume_pencil_lt (θ := 2 * θ) (by linarith) a b hab) hθ
      v.snd u.snd h2).trans (ENNReal.ofReal_le_ofReal (by linarith)))
    rintro s ⟨hs, hs'⟩
    have e : (opL n (T s) (v + s • u)).snd =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) (v.snd + s • u.snd) := by
      rw [opL_snd, WithLp.add_snd, WithLp.smul_snd]; rfl
    refine ⟨hs, ?_⟩
    rw [← e]
    exact (hle2 _).trans_lt hs'

/-- the first summand -/
def inlL (k n : ℕ) : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] TestSpace k n where
  toFun x := WithLp.toLp 2 (x, 0)
  map_add' x y := WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
  map_smul' c x := WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))

lemma norm_inlL {k n : ℕ} (x : EuclideanSpace ℝ (Fin k)) : ‖inlL k n x‖ = ‖x‖ := by
  show ‖(WithLp.toLp 2 (x, (0 : EuclideanSpace ℝ (Fin n))) : TestSpace k n)‖ = ‖x‖
  rw [WithLp.prod_norm_eq_of_L2]
  simp [Real.sqrt_sq]

lemma norm_opL_inlL {k n : ℕ} (T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin k)) : ‖opL n T (inlL k n x)‖ = ‖T x‖ := by
  rw [← norm_inlL (n := n) (T x)]
  congr 1

lemma affineCube_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : ℕ} (L : E →ₗ[ℝ] F) (a : E) (b : Fin D → E)
    (x : Fin D → ℝ) :
    affineCube (L a) (fun i => L (b i)) x = L (affineCube a b x) := by
  simp [affineCube, map_sum]

/-- **The operators of `TestsInRE.hH` from exterior volumes.**  Let `𝖡` be the contracted wedge
map in the coordinates of the `k'`-dimensional plane, and `M_s` the forward matrices at one
remaining point `x`.  If the simultaneous length test for the volumes holds at `x` with threshold
`a` and length `δ` (Proposition 6.1, transported to `x`; `hlen`) and the volumes of `𝖡` along
the chord are at most `(η/c)²` at the remaining points (`hup`, tex 3518–3537), then the operators
asked by the field exist, with length bound `δ + 32 θ`. -/
theorem hH_of_hypVol {d k n K D : ℕ} [NeZero D] (B : (Fin K → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin k))
    (c₀ : Fin K → ℝ) (cw : Fin D → Fin K → ℝ) (Rem : Set (Fin D → ℝ)) (x : Fin D → ℝ)
    (M : ℝ → Matrix (Fin d) (Fin k) ℝ) {a c θ δ η h : ℝ} (hc : 0 < c) (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / 4) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hθa : (k : ℝ) * (2 * θ) ^ 2 ≤ c ^ 2 * a)
    (hlen : ∀ v w : Fin k → ℝ, ‖v‖ + ‖w‖ = 1 →
      (volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ hypVolSq (M s) (v + s • w) < a}).toReal ≤ δ)
    (hup : ∀ s ∈ Icc (-h) h, x + s • Pi.single 0 1 ∈ Rem →
      c ^ 2 * hypVolSq (M (s / h))
        (affineCube (B c₀) (fun i => B (cw i)) (x + s • Pi.single 0 1)).ofLp ≤ η ^ 2) :
    ∃ Tq : ℝ → TestSpace k n →L[ℝ] TestSpace k n,
      (∀ v u : TestSpace k n, ‖v‖ + ‖u‖ = 1 →
        volume {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧ ‖Tq σ' (v + σ' • u)‖ < θ} ≤
          ENNReal.ofReal (δ + 32 * θ)) ∧
      ∀ s ∈ Icc (-h) h, x + s • Pi.single 0 1 ∈ Rem →
        ‖Tq (s / h) (affineCube ((inlL k n ∘ₗ B) c₀) (fun i => (inlL k n ∘ₗ B) (cw i))
          (x + s • Pi.single 0 1))‖ ≤ η := by
  obtain ⟨T, hT, hT'⟩ := exists_Tq_of_hypVol M hc hθa hlen
  refine ⟨fun s => opL n (T s), length_opL n T hθ hθ1 hδ hT', fun s hs hx => ?_⟩
  have h1 := affineCube_map (inlL k n) (B c₀) (fun i => B (cw i)) (x + s • Pi.single 0 1)
  simp only [LinearMap.comp_apply]
  rw [h1, norm_opL_inlL]
  refine le_of_sq_le_sq ?_ hη
  rw [hT]
  exact hup s hs hx

lemma remSet_inlL {k n q N : ℕ} (A : Finset (Fin q → Fin N)) (b₀ : EuclideanSpace ℝ (Fin k))
    (b : Fin q → EuclideanSpace ℝ (Fin k)) (κ : ℝ) :
    remSet A (inlL k n b₀) (fun i => inlL k n (b i)) κ = remSet A b₀ b κ := by
  unfold remSet
  simp only [affineCube_map, norm_inlL]

/-- **The numbers of the strip count of Lemma 8.8** ((D), chosen by the prover for each `u`, `ζ`,
`N₀`): `k'` the rank of the plane bundle whose hyperplane volumes are tested (the coordinates of
the contracted wedge `𝖡x`), `σ` the lower bound `σ_τ` of the maps, `κ_g` the width of the removed
strip (`e^{-u}`), `θ_g` and `δ_v` threshold and length of the length test, `η_g` the upper bound
along the chord, `h_g`, `m_g` the length and number of the pieces of a chord, `s_R` the share of the
row test, `N₀` the first level. -/
structure VolPar where
  k' : ℕ
  hk' : 0 < k'
  σ : ℝ
  κg : ℝ
  θg : ℝ
  δv : ℝ
  ηg : ℝ
  hg : ℝ
  mg : ℕ
  hσ : 0 < σ
  hκg : 0 < κg
  hhg : 0 < hg
  hmg : 1 ≤ mg * hg
  hηg : ηg < κg * θg
  hη0 : 0 ≤ ηg
  hθ1 : θg ≤ 1 / 4
  hδv : 0 ≤ δv
  sR : ℝ
  N₀ : ℕ

lemma VolPar.hθ (V : VolPar) : 0 ≤ V.θg := by
  by_contra h
  push Not at h
  have h1 := mul_neg_of_pos_of_neg V.hκg h
  linarith [V.hηg, V.hη0]

/-- the strip parameters on the test space `ℝ^{k'} ⊕ ℝ^n`, with length bound `δ_v + 32 θ_g` -/
def VolPar.toFc (V : VolPar) (n : ℕ) : StageTestsV4.FcPar where
  Λ := TestSpace V.k' n
  σ := V.σ
  κg := V.κg
  θg := V.θg
  δg := V.δv + 32 * V.θg
  ηg := V.ηg
  hg := V.hg
  mg := V.mg
  hσ := V.hσ
  hκg := V.hκg
  hhg := V.hhg
  hmg := V.hmg
  hηg := V.hηg
  sR := V.sR
  N₀ := V.N₀
  ntΛ := by
    have : NeZero V.k' := ⟨V.hk'.ne'⟩
    refine ⟨⟨inlL V.k' n (EuclideanSpace.single 0 1), 0, fun h => ?_⟩⟩
    have h1 := congrArg norm h
    rw [norm_inlL, norm_zero] at h1
    simp at h1

/-- **The volume form of the length test at one remaining point `x`** of a chord with the pencil
`t ↦ b₀ + ∑ t_i b_i` of contracted wedges.

This is the conclusion of tex 3550–3562; for the rows of a discrete stage it is proved in
`Sec08_Matching/LT03_Chord.lean`. Meant are: matrices `M_s` of the forward operator along the
horocycle through
`x` on the plane of the row, a normalization `c` (`e^{-Λ_{k-1}R}`), a threshold `a`; the length
test of Proposition 6.1 at a good centre of the cell of `x`, transported to `x` with the threshold
halved (tex 3539–3548); the prefix bound and the exterior bounds in degrees `k-1`, `k-2` (tex
3518–3537). But `M_s, a, c` are tied to nothing: in rank `k' ≥ 2` the statement is equivalent, up
to constants, to the bound `δ_v` for the length of the remaining points of the chord ("Their length
is `O(e^{-cu})`", tex 3560). -/
def VolTest {q : ℕ} [NeZero q] (V : VolPar) (b₀ : EuclideanSpace ℝ (Fin V.k'))
    (b : Fin q → EuclideanSpace ℝ (Fin V.k')) (Rem : Set (Fin q → ℝ)) (x : Fin q → ℝ) : Prop :=
  ∃ (d : ℕ) (M : ℝ → Matrix (Fin d) (Fin V.k') ℝ) (a c : ℝ), 0 < c ∧
    (V.k' : ℝ) * (2 * V.θg) ^ 2 ≤ c ^ 2 * a ∧
    (∀ v w : Fin V.k' → ℝ, ‖v‖ + ‖w‖ = 1 →
      (volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ hypVolSq (M s) (v + s • w) < a}).toReal ≤ V.δv) ∧
    ∀ s ∈ Icc (-V.hg) V.hg, x + s • Pi.single 0 1 ∈ Rem →
      c ^ 2 * hypVolSq (M (s / V.hg)) (affineCube b₀ b (x + s • Pi.single 0 1)).ofLp ≤ V.ηg ^ 2

/-- the operators on the test space from the volume form (`hH_of_hypVol`) -/
theorem VolTest.exists_op {q K : ℕ} [NeZero q] {V : VolPar} (n : ℕ)
    {B : (Fin K → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin V.k')} {c₀ : Fin K → ℝ}
    {cw : Fin q → Fin K → ℝ} {Rem : Set (Fin q → ℝ)} {x : Fin q → ℝ}
    (h : VolTest V (B c₀) (fun i => B (cw i)) Rem x) :
    ∃ Tq : ℝ → TestSpace V.k' n →L[ℝ] TestSpace V.k' n,
      (∀ v u : TestSpace V.k' n, ‖v‖ + ‖u‖ = 1 →
        volume {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧ ‖Tq σ' (v + σ' • u)‖ < V.θg} ≤
          ENNReal.ofReal (V.δv + 32 * V.θg)) ∧
      ∀ s ∈ Icc (-V.hg) V.hg, x + s • Pi.single 0 1 ∈ Rem →
        ‖Tq (s / V.hg) (affineCube ((inlL V.k' n ∘ₗ B) c₀) (fun i => (inlL V.k' n ∘ₗ B) (cw i))
          (x + s • Pi.single 0 1))‖ ≤ V.ηg := by
  obtain ⟨d, M, a, c, hc, hθa, hlen, hup⟩ := h
  exact hH_of_hypVol B c₀ cw Rem x M hc V.hθ V.hθ1 V.hδv V.hη0 hθa hlen hup

end Sat8HH
end RationalBilliards
