/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.LT01_Volumes
import RationalBilliards.Sec04_Walks.FrameMapOnStratum

/-!
# The length test of Lemmas 8.8 and 10.2, II: neighbouring rows

Paper, tex 3534–3551: "For fixed `u` the operator evaluation is continuous in the row and the
input, on compact local bundles", and "For fixed `R` the finite transport norm at `a_R u_s` is
uniformly continuous for `|s| ≤ 1` on the compact chart data and on normalized pairs of inputs. …
Consequently, at every point of a sufficiently small cell containing a good center, the length
estimate holds with the threshold `e^{Λ_{k-1}R-D_1 u}/2`. … This argument needs no estimate on the
growth of the modulus with `R`."

* `fwd G R E p s`: the forward operator `𝒯_R` of the paper at the point `u_s p` of the marked cover
 : the matrix, in a Hodge-orthonormal frame at `a_R u_s p`, of flat transport on the plane
  spanned by the flat frame `E` (columns, coordinates of `𝒱_a`). `hypVolSq (fwd …) φ` is the
  squared Hodge norm at `a_R u_s p` of the `(k-1)`-vector dual to `φ`; it depends only on the
  pulled-back Hodge form (`hypVolSq_fwd`), so not on the frame at the end point.
* `exists_mesh`: the uniform continuity on compact chart data. It is **proved**, from the
  continuity of the Hodge norm `Cover.hodgeG_cont` (tex 813) and of the action; nothing is added.
* `LenTest`: the statement of Proposition 6.1 at one point; `LenTest.transport`: the test at a
  neighbouring row, with half the threshold (`a/4` for the squares), simultaneously in the pencil.
* `fwd_gram_trB`, `upper_at_witness`: the upper bound tex 3526–3533 at a row with the actual
  Kontsevich–Zorich matrix `trB (a_R) p` on `B`.
-/

open Matrix Set MeasureTheory Topology
open scoped MatrixGroups ENNReal

namespace RationalBilliards
namespace Thm18.Sat9Len

open MixedCase Dynamics Moduli

/-- **The statement of Proposition 6.1 at one point** (tex 2112–2116): for every affine pencil with
`‖v‖ + ‖w‖ = 1`, simultaneously, the set of `|s| ≤ 1` where the squared volume is `< a` has length
`≤ δ` -/
def LenTest {d k : ℕ} (M : ℝ → Matrix (Fin d) (Fin k) ℝ) (a δ : ℝ) : Prop :=
  ∀ v w : Fin k → ℝ, ‖v‖ + ‖w‖ = 1 →
    (volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ hypVolSq (M s) (v + s • w) < a}).toReal ≤ δ

lemma vol_Icc_ne_top (p : ℝ → Prop) : volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ p s} ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (measure_mono (t := Icc (-1 : ℝ) 1)
    (fun s (hs : s ∈ Icc (-1 : ℝ) 1 ∧ p s) => hs.1))

/-- the test passes to a family with larger volumes off a smaller threshold -/
lemma LenTest.of_imp {d d' k : ℕ} {M : ℝ → Matrix (Fin d) (Fin k) ℝ}
    {M' : ℝ → Matrix (Fin d') (Fin k) ℝ} {a a' δ : ℝ} (h : LenTest M a δ)
    (himp : ∀ v w : Fin k → ℝ, ‖v‖ + ‖w‖ = 1 → ∀ s ∈ Icc (-1 : ℝ) 1,
      hypVolSq (M' s) (v + s • w) < a' → hypVolSq (M s) (v + s • w) < a) : LenTest M' a' δ := by
  intro v w hvw
  refine (ENNReal.toReal_mono (vol_Icc_ne_top _) (measure_mono ?_)).trans (h v w hvw)
  rintro s ⟨hs, hs'⟩
  exact ⟨hs, himp v w hvw s hs hs'⟩

/-- **The chord run at speed `c ≤ 1`** (tex 3551: "chords parallel to `y`, subdividing into
boundedly many intervals of horocycle length at most one"): the test for `s ↦ M (c s)` with the
length `δ / c`. -/
theorem LenTest.speed {d k : ℕ} {M : ℝ → Matrix (Fin d) (Fin k) ℝ} {a δ c : ℝ}
    (h : LenTest M a δ) (hc : 0 < c) (hc1 : c ≤ 1) : LenTest (fun s => M (c * s)) a (δ / c) := by
  intro v w hvw
  set r := ‖v‖ + ‖c⁻¹ • w‖ with hr
  have hr1 : 1 ≤ r := by
    rw [← hvw, hr, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
    have := one_le_inv_iff₀.2 ⟨hc, hc1⟩
    nlinarith [norm_nonneg w]
  have hr0 : 0 < r := by linarith
  have hn : ‖r⁻¹ • v‖ + ‖r⁻¹ • c⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_smul r⁻¹ (c⁻¹ • w), ← mul_add, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hr0), ← hr, inv_mul_cancel₀ hr0.ne']
  set T := {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧
    hypVolSq (M s) (r⁻¹ • v + s • r⁻¹ • c⁻¹ • w) < a} with hT
  have hsub : {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ hypVolSq (M (c * s)) (v + s • w) < a} ⊆
      (fun s => c * s) ⁻¹' T := by
    rintro s ⟨hs, hlt⟩
    refine ⟨⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩, ?_⟩
    have e : r⁻¹ • v + (c * s) • r⁻¹ • c⁻¹ • w = r⁻¹ • (v + s • w) := by
      rw [smul_add, smul_smul, smul_smul, smul_smul]
      congr 2; field_simp
    show hypVolSq (M (c * s)) _ < a
    rw [e, hypVolSq_smul]
    have h0 := hypVolSq_nonneg (M (c * s)) (v + s • w)
    have h1 : r⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr1)
    nlinarith
  have hfin : volume T ≠ ⊤ := vol_Icc_ne_top _
  have hv : volume ((fun s => c * s) ⁻¹' T) = ENNReal.ofReal |c⁻¹| * volume T :=
    Real.volume_preimage_mul_left hc.ne' T
  refine (ENNReal.toReal_mono (by rw [hv]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (measure_mono hsub)).trans ?_
  rw [hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.2 hc),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (h _ _ hn) (inv_pos.2 hc).le

/-- **Change of the frame of the plane** ("compact norm comparisons"): if `M'_s` is `M_s g` up to
an isometry of the target, the test for `M` at the threshold `a` gives the test for `M'` at the
threshold `a det(g)² / C²`, `C` a bound of `gᵀ` for the sup norm. -/
theorem LenTest.change_frame {d d' k : ℕ} {M : ℝ → Matrix (Fin d) (Fin k) ℝ}
    {M' : ℝ → Matrix (Fin d') (Fin k) ℝ} {a δ C : ℝ} (h : LenTest M a δ)
    (g : Matrix (Fin k) (Fin k) ℝ) (hg : g.det ≠ 0) (hC : 0 < C)
    (hgC : ∀ ψ : Fin k → ℝ, ‖g.transpose *ᵥ ψ‖ ≤ C * ‖ψ‖)
    (hM : ∀ s ∈ Icc (-1 : ℝ) 1, (M' s).transpose * M' s =
      g.transpose * ((M s).transpose * M s) * g) :
    LenTest M' (a * (g.det ^ 2 / C ^ 2)) δ := by
  intro v w hvw
  have hu : IsUnit g.transpose.det := by rw [Matrix.det_transpose]; exact hg.isUnit
  set v' := g.transpose⁻¹ *ᵥ v with hv'
  set w' := g.transpose⁻¹ *ᵥ w with hw'
  have ev : g.transpose *ᵥ v' = v := by
    rw [hv', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have ew : g.transpose *ᵥ w' = w := by
    rw [hw', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  set r := ‖v'‖ + ‖w'‖ with hr
  have hr1 : 1 ≤ C * r := by
    have h1 := hgC v'
    have h2 := hgC w'
    rw [ev] at h1; rw [ew] at h2
    rw [← hvw, hr, mul_add]; exact add_le_add h1 h2
  have hr0 : 0 < r := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hn : ‖r⁻¹ • v'‖ + ‖r⁻¹ • w'‖ = 1 := by
    rw [norm_smul, norm_smul, ← mul_add, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr0), ← hr,
      inv_mul_cancel₀ hr0.ne']
  refine (ENNReal.toReal_mono (vol_Icc_ne_top _) (measure_mono ?_)).trans (h _ _ hn)
  rintro s ⟨hs, hlt⟩
  refine ⟨hs, ?_⟩
  have e1 : v + s • w = g.transpose *ᵥ (v' + s • w') := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, ev, ew]
  have e2 : r⁻¹ • v' + s • r⁻¹ • w' = r⁻¹ • (v' + s • w') := by
    rw [smul_add, smul_comm]
  have e3 : hypVolSq (M' s) (v + s • w) = g.det ^ 2 * hypVolSq (M s) (v' + s • w') := by
    rw [hypVolSq_eq_volG, hM s hs, e1, volG_conj]; rfl
  have hd2 : 0 < g.det ^ 2 := by positivity
  rw [e3] at hlt
  have hX := hypVolSq_nonneg (M s) (v' + s • w')
  rw [e2, hypVolSq_smul, inv_pow, inv_mul_lt_iff₀ (by positivity)]
  have h3 : hypVolSq (M s) (v' + s • w') < a / C ^ 2 := by
    have : g.det ^ 2 * hypVolSq (M s) (v' + s • w') < g.det ^ 2 * (a / C ^ 2) := by
      calc _ < _ := hlt
        _ = _ := by ring
    exact lt_of_mul_lt_mul_left this hd2.le
  have ha : 0 < a / C ^ 2 := hX.trans_lt h3
  calc _ < a / C ^ 2 := h3
    _ ≤ (C * r) ^ 2 * (a / C ^ 2) := le_mul_of_one_le_left ha.le (one_le_pow₀ hr1)
    _ = r ^ 2 * a := by field_simp

/-- uniform continuity of the volumes for a family of Gram matrices continuous on compact data -/
theorem exists_mesh_abs {𝒴 𝒲 : Type*} [PseudoMetricSpace 𝒴] [PseudoMetricSpace 𝒲] {k : ℕ}
    {K : Set 𝒴} (hK : IsCompact K) {C : Set 𝒲} (hC : IsCompact C)
    {S : 𝒴 → 𝒲 → Matrix (Fin k) (Fin k) ℝ}
    (hS : ContinuousOn (fun q : 𝒴 × 𝒲 => S q.1 q.2) (K ×ˢ C)) (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, ∀ x' ∈ K, dist x x' < ρ → ∀ w ∈ C,
      ∀ φ φ' : Fin k → ℝ, ‖φ‖ ≤ β → ‖φ'‖ ≤ β → dist φ φ' < ρ →
      |volG (S x w) φ - volG (S x' w) φ'| < ε := by
  have hcf : ContinuousOn (fun q : (𝒴 × 𝒲) × (Fin k → ℝ) => volG (S q.1.1 q.1.2) q.2)
      ((K ×ˢ C) ×ˢ Metric.closedBall 0 β) := by
    have h1 : ContinuousOn (fun q : (𝒴 × 𝒲) × (Fin k → ℝ) => S q.1.1 q.1.2)
        ((K ×ˢ C) ×ˢ Metric.closedBall 0 β) :=
      ContinuousOn.comp (g := fun q : 𝒴 × 𝒲 => S q.1 q.2)
        (f := fun q : (𝒴 × 𝒲) × (Fin k → ℝ) => q.1) hS continuous_fst.continuousOn
        fun q hq => hq.1
    exact Continuous.comp_continuousOn
      (g := fun p : Matrix (Fin k) (Fin k) ℝ × (Fin k → ℝ) => volG p.1 p.2)
      (f := fun q : (𝒴 × 𝒲) × (Fin k → ℝ) => (S q.1.1 q.1.2, q.2))
      continuous_volG (h1.prodMk continuous_snd.continuousOn)
  obtain ⟨ρ, hρ, h⟩ := Metric.uniformContinuousOn_iff.1
    (((hK.prod hC).prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous hcf) ε hε
  refine ⟨ρ, hρ, fun x hx x' hx' hd w hw φ φ' hφ hφ' hdφ => ?_⟩
  have h5 := h ((x, w), φ) ⟨⟨hx, hw⟩, by simpa using hφ⟩ ((x', w), φ')
    ⟨⟨hx', hw⟩, by simpa using hφ'⟩ (by
      simp only [Prod.dist_eq, dist_self]
      exact max_lt (max_lt hd hρ) hdφ)
  rw [← Real.dist_eq]
  exact h5

lemma continuous_gram {n k : ℕ} :
    Continuous fun q : (Fin n → Fin k → ℝ) × Matrix (Fin n) (Fin n) ℝ =>
      (Matrix.of q.1).transpose * q.2 * Matrix.of q.1 := by
  have hcE : Continuous fun q : (Fin n → Fin k → ℝ) × Matrix (Fin n) (Fin n) ℝ =>
      (Matrix.of q.1 : Matrix (Fin n) (Fin k) ℝ) := continuous_fst
  exact (hcE.matrix_transpose.matrix_mul continuous_snd).matrix_mul hcE

section Forward

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-- **The forward operator of time `R` at `u_s p`** on the plane with flat frame `E` (D; tex
2098–2101, 3526): the coordinates of the flat vectors `E v` in a Hodge-orthonormal frame at `a_R
u_s p` -/
noncomputable def fwd {k : ℕ} (R : ℝ) (E : Matrix (Fin G.V.N) (Fin k) ℝ) (p : G.Mt) (s : ℝ) :
    Matrix (Fin G.V.N) (Fin k) ℝ :=
  G.hL ((SL2.aSL R * SL2.uSL s) • p) * E

lemma fwd_gram {k : ℕ} (R : ℝ) (E : Matrix (Fin G.V.N) (Fin k) ℝ) (p : G.Mt) (s : ℝ) :
    (fwd G R E p s).transpose * fwd G R E p s =
      E.transpose * G.hodgeG ((SL2.aSL R * SL2.uSL s) • p) * E := by
  rw [fwd, G.hodgeG_eq, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

lemma hypVolSq_fwd {k : ℕ} (R : ℝ) (E : Matrix (Fin G.V.N) (Fin k) ℝ) (p : G.Mt) (s : ℝ)
    (φ : Fin k → ℝ) : hypVolSq (fwd G R E p s) φ =
      volG (E.transpose * G.hodgeG ((SL2.aSL R * SL2.uSL s) • p) * E) φ := by
  rw [hypVolSq_eq_volG, fwd_gram]

/-- **the operator at a point of a chord is the operator of the starting point after the shear**
("Flat identification on the chord is exactly the initial shear in that test", tex 3561) -/
lemma fwd_uSL {k : ℕ} (R : ℝ) (E : Matrix (Fin G.V.N) (Fin k) ℝ) (p : G.Mt) (s : ℝ) :
    fwd G R E (SL2.uSL s • p) 0 = fwd G R E p s := by
  rw [fwd, fwd, SL2.uSL_zero, mul_one, mul_smul]

/-- **Uniform continuity on compact chart data** (tex 3534–3536, 3543–3546), proved from the
continuity of the Hodge norm. `Ψ` is a chart (or finitely many: `𝒴` any metric space of chart data)
into the marked cover, continuous on the compact set `K`; `KE` a compact set of flat frames. The
modulus `ρ` depends on `R`, `β`, `ε`, not on the visit. -/
theorem exists_mesh {𝒴 : Type*} [PseudoMetricSpace 𝒴] {k : ℕ} {K : Set 𝒴} (hK : IsCompact K)
    {Ψ : 𝒴 → G.Mt} (hΨ : ContinuousOn Ψ K) {KE : Set (Fin G.V.N → Fin k → ℝ)}
    (hKE : IsCompact KE) (R β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, ∀ x' ∈ K, dist x x' < ρ → ∀ E ∈ KE, ∀ s ∈ Icc (-1 : ℝ) 1,
      ∀ φ φ' : Fin k → ℝ, ‖φ‖ ≤ β → ‖φ'‖ ≤ β → dist φ φ' < ρ →
      |hypVolSq (fwd G R (Matrix.of E) (Ψ x) s) φ -
        hypVolSq (fwd G R (Matrix.of E) (Ψ x') s) φ'| < ε := by
  have h1 : ContinuousOn (fun q : 𝒴 × (Fin G.V.N → Fin k → ℝ) × ℝ =>
      G.hodgeG ((SL2.aSL R * SL2.uSL q.2.2) • Ψ q.1)) (K ×ˢ (KE ×ˢ Icc (-1 : ℝ) 1)) := by
    have h2 : ContinuousOn (fun q : 𝒴 × (Fin G.V.N → Fin k → ℝ) × ℝ => SL2.aSL R * SL2.uSL q.2.2)
        (K ×ˢ (KE ×ˢ Icc (-1 : ℝ) 1)) :=
      (continuous_const.mul (SL2.continuous_uSL.comp
        (continuous_snd.comp continuous_snd))).continuousOn
    have h3 : ContinuousOn (fun q : 𝒴 × (Fin G.V.N → Fin k → ℝ) × ℝ => Ψ q.1)
        (K ×ˢ (KE ×ˢ Icc (-1 : ℝ) 1)) :=
      ContinuousOn.comp (g := Ψ) (f := fun q : 𝒴 × (Fin G.V.N → Fin k → ℝ) × ℝ => q.1) hΨ
        continuous_fst.continuousOn fun q hq => hq.1
    exact Continuous.comp_continuousOn (g := fun q : SL(2, ℝ) × G.Mt => G.hodgeG (q.1 • q.2))
      (f := fun q : 𝒴 × (Fin G.V.N → Fin k → ℝ) × ℝ => (SL2.aSL R * SL2.uSL q.2.2, Ψ q.1))
      (G.hodgeG_cont.comp G.act_cont) (h2.prodMk h3)
  have h4 : ContinuousOn (fun q : 𝒴 × (Fin G.V.N → Fin k → ℝ) × ℝ =>
      (Matrix.of q.2.1).transpose * G.hodgeG ((SL2.aSL R * SL2.uSL q.2.2) • Ψ q.1) *
        Matrix.of q.2.1) (K ×ˢ (KE ×ˢ Icc (-1 : ℝ) 1)) :=
    Continuous.comp_continuousOn
      (g := fun q : (Fin G.V.N → Fin k → ℝ) × Matrix (Fin G.V.N) (Fin G.V.N) ℝ =>
        (Matrix.of q.1).transpose * q.2 * Matrix.of q.1)
      (f := fun q : 𝒴 × (Fin G.V.N → Fin k → ℝ) × ℝ =>
        (q.2.1, G.hodgeG ((SL2.aSL R * SL2.uSL q.2.2) • Ψ q.1)))
      continuous_gram ((continuous_fst.comp continuous_snd).continuousOn.prodMk h1)
  obtain ⟨ρ, hρ, h⟩ := exists_mesh_abs hK (hKE.prod isCompact_Icc)
    (S := fun x (w : (Fin G.V.N → Fin k → ℝ) × ℝ) => (Matrix.of w.1).transpose *
      G.hodgeG ((SL2.aSL R * SL2.uSL w.2) • Ψ x) * Matrix.of w.1) h4 β hε
  refine ⟨ρ, hρ, fun x hx x' hx' hd E hE s hs φ φ' hφ hφ' hdφ => ?_⟩
  rw [hypVolSq_fwd, hypVolSq_fwd]
  exact h x hx x' hx' hd (E, s) ⟨hE, hs⟩ φ φ' hφ hφ' hdφ

/-- the Gram matrix of the forward operator through the Kontsevich–Zorich matrix `trB h p` on `B`:
for a frame `E` of a plane inside `B_p`, `E = Ψ_B(p) E_B` with `E_B` its coordinates in the
Hodge-orthonormal frame of `B` at `p` -/
lemma fwd_gram_trB {k : ℕ} (R : ℝ) (p : G.Mt) (s : ℝ) (EB : Matrix (Fin (G.V.N - 2)) (Fin k) ℝ) :
    (fwd G R (G.bframe p * EB) p s).transpose * fwd G R (G.bframe p * EB) p s =
      (G.trB (SL2.aSL R * SL2.uSL s) p * EB).transpose *
        (G.trB (SL2.aSL R * SL2.uSL s) p * EB) := by
  rw [fwd_gram, Matrix.transpose_mul, Matrix.transpose_mul]
  calc EB.transpose * (G.bframe p).transpose * G.hodgeG ((SL2.aSL R * SL2.uSL s) • p) *
        (G.bframe p * EB)
      = EB.transpose * ((G.bframe p).transpose * G.hodgeG ((SL2.aSL R * SL2.uSL s) • p) *
          G.bframe p) * EB := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [G.bframe_gram_trB]; simp only [Matrix.mul_assoc]

end Forward

end Thm18.Sat9Len
end RationalBilliards
