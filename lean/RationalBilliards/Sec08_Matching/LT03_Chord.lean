/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.LengthTestOperators
import RationalBilliards.Sec08_Matching.StripFacts
import RationalBilliards.Sec08_Matching.LT02_NeighbouringRows

/-!
# The length test of Lemmas 8.8 and 10.2, III: the chord

The upper bound of tex 3528–3533 at a row with a witness, for the matrix of the Kontsevich–Zorich
cocycle on `B`; the numbers of the test (`exists_numbers`, tex 3495–3501, 3553–3562, with
`R = L u`); from a good row the test of the discrete case (`volTest_of_good`) and of the mixed case
(`ops_of_good`).
-/

open Matrix Set MeasureTheory Topology
open scoped MatrixGroups ENNReal

namespace RationalBilliards
namespace Thm18.Sat9Len

open MixedCase Dynamics Moduli Sat8HH

/-- **The numbers** (tex 3495–3501, 3528–3534, 3553–3562): with `R = L u`, `L g > D₁ + 2`, `2 ε L <
1/2` (`g = λ_{k-1} - λ_k`), the threshold `a = c_F e^{2(Λ₁ R - D₁ u)}` of the test at a good centre
(`c_F` a compact comparison of frames), the upper bound `b = (C₂ e^{Λ₁ R}(ζ e^{εR} +
e^{-(g-2ε)R}))²` at a witness, `c = e^{-Λ₁ R}`, the width `κ = e^{-u}` of the removed strip and `θ
= c_θ e^{-D₁ u}`, `η = c_κ κ θ / 2` (`c_κ` a compact comparison of norms, `1` in the discrete
case): for large `u` and every `ζ ≤ e^{-(D₁+2)u}` there is a tolerance `e > 0` of the continuity
step (chosen after `u`, `ζ`) for which the conditions of `volTest_of_good` hold; without the
continuity step they hold with `e = 0`. -/
theorem exists_numbers {D₁ L ε g C₂ cF cκ : ℝ} (hD : 0 < D₁) (hLg : D₁ + 2 < L * g)
    (hεL : 2 * ε * L < 1 / 2) (hC₂ : 0 ≤ C₂) (hcF : 0 < cF) (hcκ : 0 < cκ) {k : ℕ}
    (hk : 0 < k) :
    ∃ cθ : ℝ, 0 < cθ ∧ ∀ᶠ u : ℕ in Filter.atTop, ∀ ζ : ℝ, 0 ≤ ζ →
      ζ ≤ Real.exp (-((D₁ + 2) * u)) → ∀ Λ₁ : ℝ, ∃ e : ℝ, 0 < e ∧
      (k : ℝ) * (2 * (cθ * Real.exp (-(D₁ * u)))) ^ 2 ≤ Real.exp (-(Λ₁ * (L * u))) ^ 2 *
        (cF * Real.exp (2 * (Λ₁ * (L * u) - D₁ * u)) - e) ∧
      Real.exp (-(Λ₁ * (L * u))) ^ 2 * ((C₂ * Real.exp (Λ₁ * (L * u)) *
        (ζ * Real.exp (ε * (L * u)) + Real.exp (-((g - 2 * ε) * (L * u))))) ^ 2 + e) ≤
        (cκ * Real.exp (-(u : ℝ)) * (cθ * Real.exp (-(D₁ * u))) / 2) ^ 2 ∧
      cθ * Real.exp (-(D₁ * u)) ≤ 1 / 4 := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  obtain ⟨cθ, hcθ, hcθ2⟩ : ∃ cθ : ℝ, 0 < cθ ∧ 8 * k * cθ ^ 2 = cF :=
    ⟨Real.sqrt (cF / (8 * k)), Real.sqrt_pos.2 (by positivity), by
      rw [Real.sq_sqrt (by positivity)]; field_simp⟩
  refine ⟨cθ, hcθ, ?_⟩
  have hlim : Filter.Tendsto (fun u : ℕ => cθ * Real.exp (-(D₁ * u))) Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun u : ℕ => -(D₁ * (u : ℝ))) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hD)
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul cθ
    rw [mul_zero] at h2
    exact h2
  filter_upwards [Sat8OrigStrip.margin_eventually (C₂ := C₂ / (2 * (cθ * cκ))) hLg hεL,
    hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with u hu hu4 ζ hζ0 hζ Λ₁
  have hm := hu ζ hζ0 hζ
  set Y := ζ * Real.exp (ε * (L * u)) + Real.exp (-((g - 2 * ε) * (L * u))) with hY
  have hY0 : 0 ≤ Y := by positivity
  set θ := cθ * Real.exp (-(D₁ * u)) with hθ
  have hθ0 : 0 < θ := by positivity
  set c := Real.exp (-(Λ₁ * (L * u))) with hc
  have hc0 : 0 < c := Real.exp_pos _
  set a := cF * Real.exp (2 * (Λ₁ * (L * u) - D₁ * u)) with ha
  have ha0 : 0 < a := by positivity
  set η := cκ * Real.exp (-(u : ℝ)) * θ / 2 with hη
  have hη0 : 0 < η := by positivity
  have hcX : c * Real.exp (Λ₁ * (L * u)) = 1 := by
    rw [hc, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hca : c ^ 2 * a = cF * Real.exp (-(D₁ * u)) ^ 2 := by
    rw [hc, ha, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, mul_left_comm, ← Real.exp_add]
    congr 2
    push_cast
    ring
  -- the upper bound at a witness
  have hXη : C₂ * Y ≤ η / 2 := by
    have e1 : Real.exp (-((D₁ + 1) * (u : ℝ))) = Real.exp (-(u : ℝ)) * Real.exp (-(D₁ * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1] at hm
    have e2 : 2 * (C₂ / (2 * (cθ * cκ))) * Y = C₂ * Y / (cθ * cκ) := by field_simp
    rw [e2, div_le_iff₀ (mul_pos hcθ hcκ)] at hm
    calc C₂ * Y ≤ _ := hm
      _ = η / 2 := by rw [hη, hθ]; ring
  have hcb : c ^ 2 * (C₂ * Real.exp (Λ₁ * (L * u)) * Y) ^ 2 ≤ η ^ 2 / 4 := by
    calc c ^ 2 * (C₂ * Real.exp (Λ₁ * (L * u)) * Y) ^ 2
        = (c * Real.exp (Λ₁ * (L * u))) ^ 2 * (C₂ * Y) ^ 2 := by ring
      _ = (C₂ * Y) ^ 2 := by rw [hcX, one_pow, one_mul]
      _ ≤ (η / 2) ^ 2 := pow_le_pow_left₀ (mul_nonneg hC₂ hY0) hXη 2
      _ = η ^ 2 / 4 := by ring
  refine ⟨min (η ^ 2 / (2 * c ^ 2)) (a / 2), by positivity, ?_, ?_, hu4⟩
  · have h1 : a / 2 ≤ a - min (η ^ 2 / (2 * c ^ 2)) (a / 2) := by
      linarith [min_le_right (η ^ 2 / (2 * c ^ 2)) (a / 2)]
    calc (k : ℝ) * (2 * θ) ^ 2 = (8 * k * cθ ^ 2) * Real.exp (-(D₁ * u)) ^ 2 / 2 := by
          rw [hθ]; ring
      _ = c ^ 2 * (a / 2) := by rw [hcθ2, ← hca]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
  · have h2 : c ^ 2 * min (η ^ 2 / (2 * c ^ 2)) (a / 2) ≤ η ^ 2 / 2 := by
      calc _ ≤ c ^ 2 * (η ^ 2 / (2 * c ^ 2)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg c)
        _ = η ^ 2 / 2 := by field_simp
    rw [mul_add]
    nlinarith [sq_nonneg η]

section Rows

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-- **The upper bound at a row with a witness** (tex 3526–3533, and with the same words in the
mixed case, tex 4362–4364, 4398). `p` the row in the marked cover, `E = Ψ_B(p) E_B` a flat frame of
`F ⊂ B`, `c` the covector in this frame, `ω` the covector of the frame annihilating `G` with
`ω(v_*) = 1`, `E q = q_j` the representative (`q_j ≡ ± v_*` modulo `G`), `T = trB (a_R) p` the
matrix of the cocycle. Hypotheses: the residual `|c(q_j)| ≤ ζ`; the prefix bound for `q_j`
(Corollary 5.9, tex 2067–2072); the exterior bounds in degrees `k-1`, `k-2` (Lemma 4.2); the frame
constants `Ce, W, Cω, Cc` (`exists_frame_bounds`). -/
theorem upper_at_witness {l : ℕ} {R : ℝ} {p : G.Mt} {E : Matrix (Fin G.V.N) (Fin (l + 2)) ℝ}
    {EB : Matrix (Fin (G.V.N - 2)) (Fin (l + 2)) ℝ} (hEB : E = G.bframe p * EB)
    (q ω c : Fin (l + 2) → ℝ) (hωq : |ω ⬝ᵥ q| = 1)
    {Ce W Cω Cc Cq ζ ε Λ₁ Λ₂ lam₁ lam : ℝ}
    (hE : ∀ H : Matrix (Fin (l + 2)) (Fin l) ℝ, H.transpose * H = 1 → gramDet (EB * H) ≤ Ce)
    (hW : Real.sqrt (hypVolSq EB ω) ≤ W) (hCω : eucl ω ≤ Cω) (hCc : eucl c ≤ Cc)
    (hζ : |c ⬝ᵥ q| ≤ ζ) (hζ1 : ζ ≤ 1) (hΛ : Λ₁ = Λ₂ + lam₁) (hCq : 0 ≤ Cq)
    (hq : eucl (G.trB (SL2.aSL R) p *ᵥ (EB *ᵥ q)) ≤ Cq * Real.exp ((lam + ε) * R))
    (h1 : extNormSq (l + 1) (G.trB (SL2.aSL R) p) ≤ Real.exp ((Λ₁ + ε) * R) ^ 2)
    (h2 : extNormSq l (G.trB (SL2.aSL R) p) ≤ Real.exp ((Λ₂ + ε) * R) ^ 2) :
    Real.sqrt (hypVolSq (fwd G R E p 0) c) ≤
      (W + (Cc + Cω) * Cω * (Real.sqrt Ce * Cq)) * Real.exp (Λ₁ * R) *
        (ζ * Real.exp (ε * R) + Real.exp (-((lam₁ - lam - 2 * ε) * R))) := by
  have e : hypVolSq (fwd G R E p 0) c = hypVolSq (G.trB (SL2.aSL R) p * EB) c := by
    rw [hypVolSq_eq_volG, hypVolSq_eq_volG, hEB, fwd_gram_trB, SL2.uSL_zero, mul_one]
  rw [e]
  exact upper_of_bounds _ EB q ω c hωq hE hW hCω hCc hζ hζ1 hΛ hCq hq h1 h2

/-- **the frame constants are uniform on compact chart data** (tex 813: "On compact sets all
comparisons between flat and Hodge norms are uniform"): for `E = Ψ_B(p) E_B`, the volumes of `E_B`
on orthonormal families and the volume of the covector `ω` -/
theorem exists_frame_bounds {𝒴 : Type*} [PseudoMetricSpace 𝒴] {k : ℕ} {K : Set 𝒴}
    (hK : IsCompact K) {Ψ : 𝒴 → G.Mt} (hΨ : ContinuousOn Ψ K)
    {KE : Set (Fin G.V.N → Fin k → ℝ)} (hKE : IsCompact KE) (l : ℕ) (Cω : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ E ∈ KE, ∀ EB : Matrix (Fin (G.V.N - 2)) (Fin k) ℝ,
      Matrix.of E = G.bframe (Ψ x) * EB →
      (∀ H : Matrix (Fin k) (Fin l) ℝ, H.transpose * H = 1 → gramDet (EB * H) ≤ C) ∧
      ∀ ω : Fin k → ℝ, eucl ω ≤ Cω → Real.sqrt (hypVolSq EB ω) ≤ C := by
  -- the Gram matrix of the frame in the Hodge norm at the row
  have hS : ContinuousOn (fun q : 𝒴 × (Fin G.V.N → Fin k → ℝ) =>
      (Matrix.of q.2).transpose * G.hodgeG (Ψ q.1) * Matrix.of q.2) (K ×ˢ KE) := by
    have h3 : ContinuousOn (fun q : 𝒴 × (Fin G.V.N → Fin k → ℝ) => G.hodgeG (Ψ q.1)) (K ×ˢ KE) :=
      Continuous.comp_continuousOn (g := G.hodgeG)
        (f := fun q : 𝒴 × (Fin G.V.N → Fin k → ℝ) => Ψ q.1) G.hodgeG_cont
        (ContinuousOn.comp (g := Ψ) (f := fun q : 𝒴 × (Fin G.V.N → Fin k → ℝ) => q.1) hΨ
          continuous_fst.continuousOn fun q hq => hq.1)
    exact Continuous.comp_continuousOn
      (g := fun q : (Fin G.V.N → Fin k → ℝ) × Matrix (Fin G.V.N) (Fin G.V.N) ℝ =>
        (Matrix.of q.1).transpose * q.2 * Matrix.of q.1)
      (f := fun q : 𝒴 × (Fin G.V.N → Fin k → ℝ) => (q.2, G.hodgeG (Ψ q.1)))
      continuous_gram (continuous_snd.continuousOn.prodMk h3)
  have hcpt := (hK.prod hKE).image_of_continuousOn hS
  -- the two continuous functions
  have hKH : IsCompact (Metric.closedBall (0 : Fin k → Fin l → ℝ) 1) := isCompact_closedBall _ _
  have hf1 : Continuous fun q : Matrix (Fin k) (Fin k) ℝ × (Fin k → Fin l → ℝ) =>
      ((Matrix.of q.2).transpose * q.1 * Matrix.of q.2 : Matrix (Fin l) (Fin l) ℝ).det := by
    have hc : Continuous fun q : Matrix (Fin k) (Fin k) ℝ × (Fin k → Fin l → ℝ) =>
        (Matrix.of q.2 : Matrix (Fin k) (Fin l) ℝ) := continuous_snd
    exact ((hc.matrix_transpose.matrix_mul continuous_fst).matrix_mul hc).matrix_det
  obtain ⟨C₁, hC₁⟩ := (hcpt.prod hKH).exists_bound_of_continuousOn hf1.continuousOn
  obtain ⟨C₂, hC₂⟩ := (hcpt.prod (isCompact_closedBall (0 : Fin k → ℝ) (max Cω 0)))
    |>.exists_bound_of_continuousOn continuous_volG.continuousOn
  refine ⟨max (max C₁ C₂) 1, by positivity, fun x hx E hE EB hEB => ?_⟩
  have hmem : (Matrix.of E).transpose * G.hodgeG (Ψ x) * Matrix.of E ∈
      (fun q : 𝒴 × (Fin G.V.N → Fin k → ℝ) =>
        (Matrix.of q.2).transpose * G.hodgeG (Ψ q.1) * Matrix.of q.2) '' (K ×ˢ KE) :=
    ⟨(x, E), ⟨hx, hE⟩, rfl⟩
  have hgr : EB.transpose * EB = (Matrix.of E).transpose * G.hodgeG (Ψ x) * Matrix.of E := by
    rw [hEB, Matrix.transpose_mul]
    calc EB.transpose * EB = EB.transpose * ((G.bframe (Ψ x)).transpose * G.hodgeG (Ψ x) *
          G.bframe (Ψ x)) * EB := by rw [G.bframe_orth, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  refine ⟨fun H hH => ?_, fun ω hω => ?_⟩
  · have hHn : (fun i j => H i j : Fin k → Fin l → ℝ) ∈ Metric.closedBall 0 1 := by
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
      have h := congrFun (congrFun hH j) j
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
      have h' : H i j * H i j ≤ 1 := by
        rw [← h]
        exact Finset.single_le_sum (f := fun a => H.transpose j a * H a j)
          (fun a _ => mul_self_nonneg (H a j)) (Finset.mem_univ i)
      rw [Real.norm_eq_abs]
      exact abs_le_one_iff_mul_self_le_one.2 h'
    have h := hC₁ (_, fun i j => H i j) ⟨hmem, hHn⟩
    have e : gramDet (EB * H) = (H.transpose * ((Matrix.of E).transpose * G.hodgeG (Ψ x) *
        Matrix.of E) * H).det := by
      rw [gramDet, Matrix.transpose_mul, ← hgr]; simp only [Matrix.mul_assoc]
    rw [e]
    exact (le_abs_self _).trans (h.trans ((le_max_left _ _).trans (le_max_left _ _)))
  · have hωn : ω ∈ Metric.closedBall (0 : Fin k → ℝ) (max Cω 0) := by
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => ?_
      have h1 : ω i ^ 2 ≤ eucl ω ^ 2 := by
        rw [eucl_sq, sq]
        exact Finset.single_le_sum (f := fun a => ω a * ω a) (fun a _ => mul_self_nonneg _)
          (Finset.mem_univ i)
      rw [Real.norm_eq_abs]
      exact ((abs_le_of_sq_le_sq h1 (eucl_nonneg _)).trans hω).trans (le_max_left _ _)
    have h := hC₂ (_, ω) ⟨hmem, hωn⟩
    have e : hypVolSq EB ω = volG ((Matrix.of E).transpose * G.hodgeG (Ψ x) * Matrix.of E) ω := by
      rw [hypVolSq_eq_volG, hgr]
    have h' : hypVolSq EB ω ≤ max (max C₁ C₂) 1 := by
      rw [e]
      exact (le_abs_self _).trans (h.trans ((le_max_right _ _).trans (le_max_left _ _)))
    refine Real.sqrt_le_iff.2 ⟨by positivity, h'.trans ?_⟩
    have h1 : (1 : ℝ) ≤ max (max C₁ C₂) 1 := le_max_right _ _
    nlinarith

/-- the mesh condition: the conclusion of `exists_mesh` at the mesh `ρ` -/
def MeshOK {𝒴 : Type*} [PseudoMetricSpace 𝒴] (k : ℕ) (K : Set 𝒴) (Ψ : 𝒴 → G.Mt)
    (KE : Set (Fin G.V.N → Fin k → ℝ)) (R β ε ρ : ℝ) : Prop :=
  ∀ x ∈ K, ∀ x' ∈ K, dist x x' < ρ → ∀ E ∈ KE, ∀ s ∈ Icc (-1 : ℝ) 1,
    ∀ φ φ' : Fin k → ℝ, ‖φ‖ ≤ β → ‖φ'‖ ≤ β → dist φ φ' < ρ →
    |hypVolSq (fwd G R (Matrix.of E) (Ψ x) s) φ -
      hypVolSq (fwd G R (Matrix.of E) (Ψ x') s) φ'| < ε

/-- **The volume form of the length test of the discrete case with the paper's operators** (tex
3526–3562). At a remaining point `x` of the cube of an alternative:
* `y t` is the chart datum of the row with cube coordinates `t`, `Ψ` the chart into the marked
  cover, `E` the flat frame of `F`, fixed on the old section (tex 3542–3543) (D);
* `hchord` (G, flat): the rows of the chord parallel to `y` are the horocycle through `x`, run at a
  speed `0 < sp ≤ 1` (the length of the cube along `y` varies with the label), at the price
  `δ_r / sp ≤ δ_v` ("Flat
  identification on the chord is exactly the initial shear", tex 3561);
* `x₀` is a good centre in the cell of `x`, `hgood` the test there (Proposition 6.1);
* `hwit`: in the cell of each remaining point there is a witness (row `w`, value `φ` of the
  covector there) with the upper bound `b` (`upper_at_witness`);
* `hmesh`: the meshes, after `R` (`exists_mesh`);
* `hc`, `hθa`, `hη`: the numbers (`exists_numbers`). -/
theorem volTest_of_good {𝒴 : Type*} [PseudoMetricSpace 𝒴] {q : ℕ} [NeZero q] {V : VolPar}
    {K : Set 𝒴} {Ψ : 𝒴 → G.Mt} {KE : Set (Fin G.V.N → Fin V.k' → ℝ)} {R β ε ρ a b c sp δr : ℝ}
    (hsp : 0 < sp) (hsp1 : sp ≤ 1) (hδr : δr / sp ≤ V.δv)
    (hmesh : MeshOK G V.k' K Ψ KE R β ε ρ) (hβ : 1 ≤ β) (hρ : 0 < ρ)
    {E : Fin G.V.N → Fin V.k' → ℝ} (hE : E ∈ KE) (y : (Fin q → ℝ) → 𝒴)
    (b₀ : EuclideanSpace ℝ (Fin V.k')) (bi : Fin q → EuclideanSpace ℝ (Fin V.k'))
    (Rem : Set (Fin q → ℝ)) {x : Fin q → ℝ} (hy : ∀ t ∈ Rem, y t ∈ K)
    (hφ : ∀ t ∈ Rem, ‖(affineCube b₀ bi t).ofLp‖ ≤ β) (hx : x ∈ Rem)
    (hchord : ∀ s ∈ Icc (-V.hg) V.hg, x + s • Pi.single 0 1 ∈ Rem →
      Ψ (y (x + s • Pi.single 0 1)) = SL2.uSL (sp * (s / V.hg)) • Ψ (y x))
    {x₀ : 𝒴} (hx₀ : x₀ ∈ K) (hd : dist (y x) x₀ < ρ)
    (hgood : LenTest (fwd G R (Matrix.of E) (Ψ x₀)) a δr)
    (hwit : ∀ t ∈ Rem, ∃ w ∈ K, dist (y t) w < ρ ∧ ∃ φ : Fin V.k' → ℝ, ‖φ‖ ≤ β ∧
      dist (affineCube b₀ bi t).ofLp φ < ρ ∧
      hypVolSq (fwd G R (Matrix.of E) (Ψ w) 0) φ ≤ b)
    (hc : 0 < c) (hθa : (V.k' : ℝ) * (2 * V.θg) ^ 2 ≤ c ^ 2 * (a - ε))
    (hη : c ^ 2 * (b + ε) ≤ V.ηg ^ 2) : VolTest V b₀ bi Rem x := by
  refine ⟨G.V.N, fun s => fwd G R (Matrix.of E) (Ψ (y x)) (sp * s), a - ε, c, hc, hθa,
    fun v w hvw => (LenTest.speed (hgood.of_imp fun v w hvw s hs hlt => ?_) hsp hsp1 v w
      hvw).trans hδr, fun s hs hsR => ?_⟩
  · have hn : ‖v + s • w‖ ≤ 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have : |s| * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (abs_le.2 hs) (norm_nonneg _)
      linarith
    have h1 := (abs_lt.1 (hmesh _ (hy x hx) _ hx₀ hd E hE s hs _ _ (hn.trans hβ) (hn.trans hβ)
      (by rwa [dist_self]))).1
    linarith
  · obtain ⟨w, hw, hdw, φ, hφβ, hdφ, hub⟩ := hwit _ hsR
    have h1 := (abs_lt.1 (hmesh _ (hy _ hsR) w hw hdw E hE 0 ⟨by norm_num, by norm_num⟩ _ φ
      (hφ _ hsR) hφβ hdφ)).2
    rw [hchord s hs hsR, fwd_uSL] at h1
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)) hη
    linarith

/-- **The operators of the length test of the mixed case** (tex 4394–4402): at a row `p` (in the
marked cover) of a chord, from the test at this row itself (Proposition 6.1; no transport) and, at
the rows `u_σ p` of the chord with `P σ` (remaining rows, with the residual `≤ ζ` for the normal of
**that** row), the upper bound `b` at that row (`upper_at_witness`), the operators `T_σ`,
`‖T_σ v‖² = c² ‖𝒯_R(u_σ p) v‖²`, with the test at the threshold `θ` and the bound `η` along the
chord. -/
theorem ops_of_good {k : ℕ} {R a b c θ δ η : ℝ} {E : Matrix (Fin G.V.N) (Fin k) ℝ} {p : G.Mt}
    (hgood : LenTest (fwd G R E p) a δ) (v w : EuclideanSpace ℝ (Fin k)) (P : ℝ → Prop)
    (hup : ∀ σ ∈ Icc (-1 : ℝ) 1, P σ →
      hypVolSq (fwd G R E (SL2.uSL σ • p) 0) (v + σ • w).ofLp ≤ b)
    (hc : 0 < c) (hθa : (k : ℝ) * θ ^ 2 ≤ c ^ 2 * a) (hη0 : 0 ≤ η) (hη : c ^ 2 * b ≤ η ^ 2) :
    ∃ Tt : ℝ → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k),
      (∀ σ x, ‖Tt σ x‖ ^ 2 = c ^ 2 * hypVolSq (fwd G R E p σ) x.ofLp) ∧
      (∀ v u : EuclideanSpace ℝ (Fin k), ‖v‖ + ‖u‖ = 1 →
        volume {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧ ‖Tt σ' (v + σ' • u)‖ < θ} ≤ ENNReal.ofReal δ) ∧
      ∀ σ ∈ Icc (-1 : ℝ) 1, P σ → ‖Tt σ (v + σ • w)‖ ≤ η := by
  obtain ⟨Tt, h1, h2⟩ := Sat8OrigTwoInt.exists_Tq_of_hypVol (fwd G R E p) hc hθa hgood
  refine ⟨Tt, h1, h2, fun σ hσ hPσ => le_of_sq_le_sq ?_ hη0⟩
  have h3 := hup σ hσ hPσ
  rw [fwd_uSL] at h3
  rw [h1]
  exact (mul_le_mul_of_nonneg_left h3 (sq_nonneg c)).trans hη

end Rows

end Thm18.Sat9Len
end RationalBilliards
