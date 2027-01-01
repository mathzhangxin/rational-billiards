/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec05_Lemma58_Corollary59
import RationalBilliards.Sec08_Matching.LT04_TwoInterval

/-!
# Proposition 6.1 for the points of a stratum, with its last sentence

* `PencilTest`, `PencilTestB`: the conclusion of the proposition at one point and one plane, in the
  words of the paper (all affine inputs, Hodge norms, no choice of frames);
* `isClosed_pencilTest`: it is closed under convergence of the point and its plane;
* `Setting.prop_6_1` (tex 2108–2120): the estimate and the last sentence.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli FlatGr Thm18 Thm18.Cover Thm18.Cover.FlatBundle MixedCase Thm18.Sat9Len

section Test

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-- change of the frame by an arbitrary matrix: `volG (gᵀ S g) φ = volG S (adj(g)ᵀ φ)` -/
lemma volG_adj {k : ℕ} (S g : Matrix (Fin k) (Fin k) ℝ) (φ : Fin k → ℝ) :
    volG (g.transpose * S * g) φ = volG S (g.adjugate.transpose *ᵥ φ) := by
  unfold volG
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, ← Matrix.adjugate_transpose,
    Matrix.dotProduct_mulVec φ, Matrix.dotProduct_mulVec (_ *ᵥ φ), Matrix.vecMul_mulVec]
  simp only [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

/-- (D) the Hodge norm at the point `q` of the marked cover of the `(k-1)`-vector dual to `φ` in
the vectors `E` (the columns, `k` of them, in flat coordinates of `𝒱_a`):
`∑_i ± φ_i e_1 ∧ … ê_i … ∧ e_k` -/
noncomputable def extNorm {k : ℕ} (q : G.Mt) (E : Matrix (Fin G.V.N) (Fin k) ℝ) (φ : Fin k → ℝ) :
    ℝ := √(volG (E.transpose * G.hodgeG q * E) φ)

/-- (D) **the conclusion of Proposition 6.1 at one point `p` of the marked cover and one `k`-plane
`F` over it** (tex 2112–2116), with threshold `a` and length bound `δ`: for every affine input
`W(s) = v + s w` in `⋀^{k-1} F`, the set of `s ∈ [-1, 1]` with
`‖A(a_R u_s, Z) W(s)‖ < a (‖v‖ + ‖w‖)` has length at most `δ`.  The norms are Hodge norms, at the
points `p` and `a_R u_s p`; the vector `W(s)` does not move in flat coordinates.  Inputs are given
by vectors `E` of `F` and covectors `v`, `w`. -/
def PencilTest {k : ℕ} (R a : ℝ) (δ : ℝ≥0∞) (z : G.Mt × Gr G.V.N k) : Prop :=
  ∀ E : Matrix (Fin G.V.N) (Fin k) ℝ, z.2.1 * E = E → ∀ v w : Fin k → ℝ,
    volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧
      extNorm G ((SL2.aSL R * SL2.uSL s) • z.1) E (v + s • w) <
        a * (extNorm G z.1 E v + extNorm G z.1 E w)} ≤ δ

variable {G}

lemma continuous_extNorm {k : ℕ} {Y : Type*} [TopologicalSpace Y] {q : Y → G.Mt}
    {E : Y → Matrix (Fin G.V.N) (Fin k) ℝ} {φ : Y → Fin k → ℝ} (hq : Continuous q)
    (hE : Continuous E) (hφ : Continuous φ) : Continuous fun y => extNorm G (q y) (E y) (φ y) := by
  have hH : Continuous fun y => G.hodgeG (q y) := G.hodgeG_cont.comp hq
  have h1 : Continuous fun y => (E y).transpose * G.hodgeG (q y) * E y :=
    (hE.matrix_transpose.matrix_mul hH).matrix_mul hE
  have h2 : Continuous fun y => volG ((E y).transpose * G.hodgeG (q y) * E y) (φ y) := by
    unfold volG
    exact hφ.dotProduct (h1.matrix_adjugate.matrix_mulVec hφ)
  unfold extNorm
  exact h2.sqrt

omit hS in
lemma tendsto_uncurry {Y Z W : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] {F : Y → Z → W} (hF : Continuous fun y : Y × Z => F y.1 y.2)
    {q : ℕ → Y} {q₀ : Y} (hq : Tendsto q atTop (𝓝 q₀)) {E : ℕ → Z} {E₀ : Z}
    (hE : Tendsto E atTop (𝓝 E₀)) : Tendsto (fun n => F (q n) (E n)) atTop (𝓝 (F q₀ E₀)) :=
  (hF.tendsto (q₀, E₀)).comp (hq.prodMk_nhds hE)

lemma tendsto_extNorm {k : ℕ} {q : ℕ → G.Mt} {q₀ : G.Mt} (hq : Tendsto q atTop (𝓝 q₀))
    {E : ℕ → Matrix (Fin G.V.N) (Fin k) ℝ} {E₀ : Matrix (Fin G.V.N) (Fin k) ℝ}
    (hE : Tendsto E atTop (𝓝 E₀)) (h : SL(2, ℝ)) (φ : Fin k → ℝ) :
    Tendsto (fun n => extNorm G (h • q n) (E n) φ) atTop (𝓝 (extNorm G (h • q₀) E₀ φ)) := by
  have hc : Continuous fun y : G.Mt × Matrix (Fin G.V.N) (Fin k) ℝ => extNorm G (h • y.1) y.2 φ :=
    continuous_extNorm (continuous_fst.const_smul h) continuous_snd continuous_const
  exact tendsto_uncurry (F := fun (q : G.Mt) (E : Matrix (Fin G.V.N) (Fin k) ℝ) =>
    extNorm G (h • q) E φ) hc hq hE

omit hS in
/-- a weak upper bound for lengths passes to a pointwise limit -/
lemma volume_lt_le_of_tendsto {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ} {b : ℕ → ℝ} {b₀ : ℝ} {δ : ℝ≥0∞}
    (hf : ∀ s, Tendsto (fun n => f n s) atTop (𝓝 (f₀ s))) (hb : Tendsto b atTop (𝓝 b₀))
    (h : ∀ n, volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ f n s < b n} ≤ δ) :
    volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ f₀ s < b₀} ≤ δ := by
  set B : ℕ → Set ℝ := fun n => {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ f n s < b n}
  have hsub : {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ f₀ s < b₀} ⊆ ⋃ N, ⋂ n ≥ N, B n := by
    rintro s ⟨hs, hlt⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hf s).eventually_lt hb hlt)
    exact mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => ⟨hs, hN n hn⟩⟩
  refine (measure_mono hsub).trans ?_
  have hmono : Monotone fun N => ⋂ n ≥ N, B n := fun N N' hNN' =>
    subset_iInter₂ fun n hn => iInter₂_subset n (hNN'.trans hn)
  rw [hmono.measure_iUnion]
  exact iSup_le fun N => (measure_mono (iInter₂_subset N le_rfl)).trans (h N)

/-- **"closed under convergence of the starting point and its `k`-plane"** (tex 2118–2119), on the
marked cover -/
theorem isClosed_pencilTest {k : ℕ} (R a : ℝ) (δ : ℝ≥0∞) :
    IsClosed {z : G.Mt × Gr G.V.N k | PencilTest G R a δ z} := by
  refine IsSeqClosed.isClosed fun x z hx hz => ?_
  intro E hE v w
  -- the nearby inputs `E_n = P_n E`
  have hEn : ∀ n, (x n).2.1 * ((x n).2.1 * E) = (x n).2.1 * E := fun n => by
    rw [← Matrix.mul_assoc, (x n).2.2.1.idem]
  have h1 : Tendsto (fun n => (x n).1) atTop (𝓝 z.1) := (continuous_fst.tendsto z).comp hz
  have h2 : Tendsto (fun n => (x n).2.1) atTop (𝓝 z.2.1) :=
    ((continuous_subtypeVal.comp continuous_snd).tendsto z).comp hz
  have h3 : Tendsto (fun n => (x n).2.1 * E) atTop (𝓝 E) := by
    have hc : Continuous fun P : Matrix (Fin G.V.N) (Fin G.V.N) ℝ => P * E :=
      continuous_id.matrix_mul continuous_const
    have h4 := (hc.tendsto z.2.1).comp h2
    rw [hE] at h4
    exact h4
  have hlim1 : ∀ φ : Fin k → ℝ, Tendsto (fun n => extNorm G (x n).1 ((x n).2.1 * E) φ)
      atTop (𝓝 (extNorm G z.1 E φ)) := fun φ => by
    have h4 := tendsto_extNorm h1 h3 1 φ
    simp only [one_smul] at h4
    exact h4
  exact volume_lt_le_of_tendsto (fun s => tendsto_extNorm h1 h3 (SL2.aSL R * SL2.uSL s) (v + s • w))
    (((hlim1 v).add (hlim1 w)).const_mul a) fun n => hx n _ (hEn n) v w

/-- the test does not depend on the marking -/
lemma pencilTest_deck {k : ℕ} {R a : ℝ} {δ : ℝ≥0∞} (γ : G.Γ) {z : G.Mt × Gr G.V.N k}
    (h : PencilTest G R a δ z) : PencilTest G R a δ (γ • z) := by
  intro E hE v w
  have hρ := G.isUnit_ρabs γ
  set E' := (G.ρabs γ)⁻¹ * E with hE'def
  have hEE' : E = G.ρabs γ * E' := by
    rw [hE'def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hρ, Matrix.one_mul]
  have hE' : z.2.1 * E' = E' := by
    have h1 : push (G.ρabs γ) z.2.1 * E = E := hE
    have h2 : E' = z.2.1 * (pushX (G.ρabs γ) z.2.1 * E) := by
      rw [hE'def]
      conv_lhs => rw [← h1, push_eq]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hρ, Matrix.one_mul, Matrix.mul_assoc]
    rw [h2, ← Matrix.mul_assoc, z.2.2.1.idem]
  have hn : ∀ q φ, extNorm G (γ • q) E φ = extNorm G q E' φ := by
    intro q φ
    rw [extNorm, extNorm, G.hodgeG_deck γ q, hEE', Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have := h E' hE' v w
  have e : ∀ s : ℝ, (SL2.aSL R * SL2.uSL s) • (γ • z).1 = γ • ((SL2.aSL R * SL2.uSL s) • z.1) :=
    fun s => (G.deck_comm _ _ _).symm
  simp only [e, hn]
  change volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧
      extNorm G ((SL2.aSL R * SL2.uSL s) • z.1) E' (v + s • w) <
        a * (extNorm G (γ • z.1) E v + extNorm G (γ • z.1) E w)} ≤ δ
  simpa only [hn] using this

variable (I : FlatInputs G)

/-- (D) the test on the bundle of `k`-planes over `M̃ / Γ` -/
def PencilTestB {k : ℕ} (R a : ℝ) (δ : ℝ≥0∞) : FlatBundle I k → Prop :=
  Quotient.lift (PencilTest G R a δ) fun z z' hzz' => by
    obtain ⟨γ, hγ⟩ := hzz'
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · rw [← hγ] at h
      have := pencilTest_deck γ⁻¹ h
      rwa [inv_smul_smul] at this
    · rw [← hγ]; exact pencilTest_deck γ h

theorem isClosed_pencilTestB {k : ℕ} (R a : ℝ) (δ : ℝ≥0∞) :
    IsClosed {z : FlatBundle I k | PencilTestB I R a δ z} := by
  rw [← (isOpenQuotientMap_mk I k).isQuotientMap.isClosed_preimage]
  exact isClosed_pencilTest R a δ

/-- `|x| ≤ √k ‖x‖_∞` -/
lemma eucl_le_sqrt_mul_norm {k : ℕ} (x : Fin k → ℝ) : eucl x ≤ √k * ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (eucl_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [eucl_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), dotProduct]
  calc ∑ i, x i * x i ≤ ∑ _i : Fin k, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have h := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at h
        have := abs_mul_abs_self (x i)
        nlinarith [abs_nonneg (x i), norm_nonneg x]
    _ = k * ‖x‖ ^ 2 := by simp

/-- **from the length test in Hodge-orthonormal frames to the test in the words of the paper**: the
frames and the normalization `‖v‖_∞ + ‖w‖_∞ = 1` cost the factor `√k` in the threshold -/
theorem pencilTestB_of_lenTest {k : ℕ} (hk0 : 0 < k) (hk : k ≤ G.V.N - 2) (z : bSub I k)
    {R t δ : ℝ} (ht : 0 < t)
    (h : LenTest (fun s => cocB I (SL2.aSL R * SL2.uSL s) (piB I k z.1) *
      Sat9Orth.oFr (frS I k z.1)) (t ^ 2) δ) :
    PencilTestB I R (t / √k) (ENNReal.ofReal δ) z.1 := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨⟨p₀, P₀⟩, rfl⟩ := mk_surjective I k z
  have hB₀ := (mem_bSub_mk I k _).1 hz
  have hB := planeInB_canS I k hB₀
  set ω := toBase I p₀ with hω
  set p := secB I ω with hp
  set P := canS I k (p₀, P₀) with hP
  have hz' : mk I k (p, P) = mk I k (p₀, P₀) := mk_sec_canS I k (p₀, P₀)
  change PencilTestB I R (t / √k) (ENNReal.ofReal δ) (mk I k (p₀, P₀))
  rw [← hz']
  change PencilTest G R (t / √k) (ENNReal.ofReal δ) (p, P)
  have hπ : piB I k (mk I k (p₀, P₀)) = ω := rfl
  set F₀ := frS I k (mk I k (p₀, P₀)) with hF₀
  have hF₀e : F₀ = (G.bframe p).transpose * G.hodgeG p * colFrame k P.1 := rfl
  have hF₀pos : 0 < gramDet F₀ := (gramDet_pos_iff _).2 (frL_injective I k hB₀)
  simp only [hπ] at h
  obtain ⟨c, hc, hO⟩ := Sat9Orth.oFr_eq_mul hk hF₀pos
  set O := Sat9Orth.oFr F₀ with hOdef
  have hOO : O.transpose * O = 1 := Sat9Orth.oFr_orth hk F₀
  obtain ⟨M, hM⟩ := exists_colFrame_eq_mul k P.1
  have hproj := G.bframe_proj_mul (q := p) (Q := P.1) hB M
  rw [← hM] at hproj
  change G.bframe p * F₀ = colFrame k P.1 at hproj
  intro E hE v w
  -- `E = E₀ g`, `E₀ = Ψ_B O`
  obtain ⟨g, hg⟩ : ∃ g : Matrix (Fin k) (Fin k) ℝ, E = G.bframe p * O * g := by
    have h1 : ∀ j, ∃ y : Fin k → ℝ, colFrame k P.1 *ᵥ y = E *ᵥ Pi.single j 1 := fun j => by
      have h2 : E *ᵥ Pi.single j 1 ∈ LinearMap.range (colFrame k P.1).mulVecLin := by
        rw [range_colFrame]
        refine ⟨E *ᵥ Pi.single j 1, ?_⟩
        change P.1 *ᵥ (E *ᵥ Pi.single j 1) = _
        rw [Matrix.mulVec_mulVec]
        exact congrArg (· *ᵥ Pi.single j 1) hE
      exact h2
    choose y hy using h1
    have h3 : E = colFrame k P.1 * (Matrix.of fun i j => y j i) := by
      ext i j
      have := congrFun (hy j) i
      rw [Matrix.mulVec_single_one] at this
      exact this.symm
    refine ⟨c⁻¹ * Matrix.of fun i j => y j i, ?_⟩
    rw [h3, ← hproj, hO]
    have h4 : c * c⁻¹ = 1 := Matrix.mul_nonsing_inv _ hc
    calc G.bframe p * F₀ * (Matrix.of fun i j => y j i)
        = G.bframe p * F₀ * (c * c⁻¹) * (Matrix.of fun i j => y j i) := by
          rw [h4, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  -- the norms
  have hn : ∀ q φ, extNorm G q E φ =
      √(volG ((G.bframe p * O).transpose * G.hodgeG q * (G.bframe p * O))
        (g.adjugate.transpose *ᵥ φ)) := by
    intro q φ
    rw [extNorm, ← volG_adj, hg, Matrix.transpose_mul (G.bframe p * O) g]
    simp only [Matrix.mul_assoc]
  have hn0 : ∀ φ, extNorm G p E φ = eucl (g.adjugate.transpose *ᵥ φ) := by
    intro φ
    have e : (G.bframe p * O).transpose * G.hodgeG p * (G.bframe p * O) = 1 := by
      calc (G.bframe p * O).transpose * G.hodgeG p * (G.bframe p * O)
          = O.transpose * ((G.bframe p).transpose * G.hodgeG p * G.bframe p) * O := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [G.bframe_orth, Matrix.mul_one, hOO]
    rw [hn, e, volG, Matrix.adjugate_one, Matrix.one_mulVec, ← eucl_sq,
      Real.sqrt_sq (eucl_nonneg _)]
  have hnR : ∀ s φ, extNorm G ((SL2.aSL R * SL2.uSL s) • p) E φ =
      √(hypVolSq (cocB I (SL2.aSL R * SL2.uSL s) ω * O) (g.adjugate.transpose *ᵥ φ)) := by
    intro s φ
    have e : (G.bframe p * O).transpose * G.hodgeG ((SL2.aSL R * SL2.uSL s) • p) *
        (G.bframe p * O) = (cocB I (SL2.aSL R * SL2.uSL s) ω * O).transpose *
          (cocB I (SL2.aSL R * SL2.uSL s) ω * O) := by
      calc (G.bframe p * O).transpose * G.hodgeG ((SL2.aSL R * SL2.uSL s) • p) * (G.bframe p * O)
          = O.transpose * ((G.bframe p).transpose * G.hodgeG ((SL2.aSL R * SL2.uSL s) • p) *
              G.bframe p) * O := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = O.transpose * ((cocB I (SL2.aSL R * SL2.uSL s) ω).transpose *
              cocB I (SL2.aSL R * SL2.uSL s) ω) * O := by
            rw [G.bframe_gram_trB, cocB_gram]
        _ = _ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hn, e, hypVolSq_eq_volG]
  simp only [hn0, hnR, Matrix.mulVec_add, Matrix.mulVec_smul]
  set v' := g.adjugate.transpose *ᵥ v
  set w' := g.adjugate.transpose *ᵥ w
  set n := ‖v'‖ + ‖w'‖ with hndef
  have hn1 : t / √k * (eucl v' + eucl w') ≤ t * n := by
    have hk' : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk0)
    rw [div_mul_eq_mul_div, div_le_iff₀ hk']
    have := eucl_le_sqrt_mul_norm v'
    have := eucl_le_sqrt_mul_norm w'
    calc t * (eucl v' + eucl w') ≤ t * (√k * ‖v'‖ + √k * ‖w'‖) := by gcongr
      _ = t * n * √k := by rw [hndef]; ring
  rcases (add_nonneg (norm_nonneg v') (norm_nonneg w')).lt_or_eq with hn0' | hn0'
  swap
  · refine le_trans (le_of_eq ?_) zero_le
    refine measure_eq_zero_iff_ae_notMem.2 (ae_of_all _ fun s hs => ?_)
    have h2 := hs.2.trans_le hn1
    rw [hndef, ← hn0', mul_zero] at h2
    exact absurd h2 (not_lt.2 (Real.sqrt_nonneg _))
  have h1 := h (n⁻¹ • v') (n⁻¹ • w') (by
    rw [norm_smul, norm_smul, ← mul_add, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn0')]
    exact inv_mul_cancel₀ hn0'.ne')
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h1)
  rw [ENNReal.ofReal_toReal (vol_Icc_ne_top _)]
  refine measure_mono ?_
  rintro s ⟨hs, hlt⟩
  refine ⟨hs, ?_⟩
  have h2 := hlt.trans_le hn1
  rw [Real.sqrt_lt' (by positivity)] at h2
  rw [show n⁻¹ • v' + s • n⁻¹ • w' = n⁻¹ • (v' + s • w') by
    rw [smul_add, smul_comm s], hypVolSq_smul, inv_pow, inv_mul_lt_iff₀ (by positivity)]
  calc _ < (t * n) ^ 2 := h2
    _ = n ^ 2 * t ^ 2 := by ring

lemma pencilTestB_mono {k : ℕ} {R a a' : ℝ} {δ δ' : ℝ≥0∞} (ha : a' ≤ a) (hδ : δ ≤ δ')
    {z : FlatBundle I k} (h : PencilTestB I R a δ z) : PencilTestB I R a' δ' z := by
  obtain ⟨z, rfl⟩ := mk_surjective I k z
  intro E hE v w
  refine le_trans (measure_mono ?_) ((h E hE v w).trans hδ)
  rintro s ⟨hs, hlt⟩
  exact ⟨hs, hlt.trans_le (mul_le_mul_of_nonneg_right ha
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))⟩

/-- a length bound `δ ≥ 2` is no condition -/
lemma pencilTestB_of_two_le {k : ℕ} {R a : ℝ} {δ : ℝ} (hδ : 2 ≤ δ) (z : FlatBundle I k) :
    PencilTestB I R a (ENNReal.ofReal δ) z := by
  obtain ⟨z, rfl⟩ := mk_surjective I k z
  intro E hE v w
  refine (measure_mono (t := Icc (-1 : ℝ) 1) ?_).trans ?_
  · rintro s ⟨hs, -⟩
    exact hs
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Test

namespace Setting

open Sat19 Sec13

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- **Proposition 6.1 (Two-interval estimate)** (tex 2108–2120).  Let `2 ≤ k = l + 1 ≤ 2n`,
`γ = λ_1 - λ_k < D < 2` and `L ≥ 2`.  There are `C` and `c > 0`, depending on `L`, `D`, `k` and the
height bounds `Cb`, such that the following holds for all `m`, with `R = L m`, all `j ≥ R` and all
measures `ρ` of Section 4 with the bounds `Cb`.

1. Let `Z ∼ ρ_j` and let `F` be a `k`-plane of `B_Z` with `U`-invariant law `σ` of `(Z, F)`
   (the flagged distribution).  Except for `(Z, F)` in a set of mass `C e^{-cm}`, simultaneously for
   all affine inputs `W(s) = v + s w` in `⋀^l F`:
   `|{s ∈ [-1, 1] : ‖T_R^{[l]}(s) W(s)‖ < e^{Λ_l R - D m} (‖v‖ + ‖w‖)}| ≤ C e^{-cm}`
   (`PencilTestB`; the normalization `‖v‖ + ‖w‖ = 1` of the paper is written as a factor).
2. For fixed `m`, and any threshold and length bound, the conclusion is closed under convergence of
   the starting point and its `k`-plane: the set of the `(Z, F)` with this property is closed. -/
theorem prop_6_1 {l : ℕ} (hl : 1 ≤ l) (hk : l + 1 ≤ S.dimB) {D : ℝ}
    (hD : S.lam 1 - S.lam (l + 1) < D) (hD2 : D < 2) {L : ℕ} (hL : 2 ≤ L)
    (Cb : S.Loci → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) :
    (∃ C c : ℝ, 0 < c ∧ ∀ (m j : ℕ) (ρ : Measure S.Base), S.Law Cb ρ → L * m ≤ j →
      ∀ σ : Measure (S.Planes (l + 1)), IsProbabilityMeasure σ →
        (∀ t : ℝ, σ.map (fun z => SL2.uSL t • z) = σ) →
        σ.map S.base = ρ.map (fun x => SL2.aSL (-(j : ℝ)) • x) →
        ∃ Bd : Set (S.Planes (l + 1)), MeasurableSet Bd ∧ σ.real Bd ≤ C * Real.exp (-c * m) ∧
          ∀ z ∉ Bd, PencilTestB S.FI ((L * m : ℕ) : ℝ)
            (Real.exp (S.Λ l * (L * m : ℕ) - D * m)) (ENNReal.ofReal (C * Real.exp (-c * m)))
            z.1) ∧
    ∀ (m : ℕ) (a : ℝ) (δ : ℝ≥0∞),
      IsClosed {z : S.Planes (l + 1) | PencilTestB S.FI ((L * m : ℕ) : ℝ) a δ z.1} := by
  refine ⟨?_, fun m a δ => (isClosed_pencilTestB S.FI _ a δ).preimage continuous_subtypeVal⟩
  have := S.coverFacts
  have hd : S.dimB = S.I.G.V.N - 2 := rfl
  have hl1 : S.lam 1 = S.I.Λ 1 := by
    change S.I.Λ 1 - S.I.Λ 0 = _
    rw [S.I.Λ_zero, sub_zero]
  have hlk : S.lam (l + 1) = S.I.Λ (l + 1) - S.I.Λ l := rfl
  rw [hl1, hlk] at hD
  obtain ⟨D', hD', hD'D⟩ := exists_between hD
  obtain ⟨C, c, hc, H⟩ := prop61_stratum S.I S.FI S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic
    S.hμ.support S.hdec S.hdich S.huniq S.ht S.ht_reg S.loc₀ S.osel Cb hCb (r := l) hk hD'
    (hD'D.trans hD2) L hL
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, √((l + 1 : ℕ) : ℝ) ≤ Real.exp ((D - D') * m₀) := by
    have h1 : Tendsto (fun m : ℕ => Real.exp ((D - D') * m)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith))
    exact (h1.eventually_ge_atTop _).exists
  refine ⟨max C (2 * Real.exp (c * m₀)), c, hc, fun m j ρ hρ hj σ hσ hσU hσρ => ?_⟩
  have hle : C * Real.exp (-c * m) ≤ max C (2 * Real.exp (c * m₀)) * Real.exp (-c * m) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  rcases le_total m₀ m with hm | hm
  · obtain ⟨Bd, hBd, hσB, h⟩ := H m j ρ hρ.prob hρ.uInv hρ.height hj σ hσ hσU hσρ
    refine ⟨Bd, hBd, hσB.trans hle, fun z hz => ?_⟩
    have hz1 := h z hz
    have hexp : Real.exp (2 * (S.I.Λ l * (L * m : ℕ) - D' * m)) =
        Real.exp (S.I.Λ l * (L * m : ℕ) - D' * m) ^ 2 := by
      rw [← Real.exp_natCast_mul]; norm_num
    rw [hexp] at hz1
    refine pencilTestB_mono S.FI ?_ (ENNReal.ofReal_le_ofReal hle)
      (pencilTestB_of_lenTest S.FI (Nat.succ_pos l) hk z (Real.exp_pos _) hz1)
    have hs : 0 < √((l + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    rw [le_div_iff₀ hs]
    calc Real.exp (S.Λ l * (L * m : ℕ) - D * m) * √((l + 1 : ℕ) : ℝ)
        ≤ Real.exp (S.Λ l * (L * m : ℕ) - D * m) * Real.exp ((D - D') * m) := by
          refine mul_le_mul_of_nonneg_left (hm₀.trans (Real.exp_le_exp.2 ?_)) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by linarith)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · refine ⟨∅, MeasurableSet.empty, ?_, fun z _ => pencilTestB_of_two_le S.FI ?_ z.1⟩
    · rw [measureReal_empty]
      exact mul_nonneg (le_trans (by positivity) (le_max_right _ _)) (Real.exp_pos _).le
    · calc (2 : ℝ) ≤ 2 * Real.exp (c * m₀) * Real.exp (-c * m) := by
            rw [mul_assoc, ← Real.exp_add]
            have : (m : ℝ) ≤ m₀ := by exact_mod_cast hm
            have := Real.one_le_exp (x := c * m₀ + -c * m) (by nlinarith)
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end Setting

end Sat21
end RationalBilliards
