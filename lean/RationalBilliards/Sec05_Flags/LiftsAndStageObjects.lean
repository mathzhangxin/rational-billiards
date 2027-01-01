/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.DecayingLiftProb
import RationalBilliards.Sec05_Flags.FlagOnStratum
import RationalBilliards.Sec07_Leaves.StagesOnStratum

/-!
# The lifts of Section 5 and the stage objects of Section 7 on the stratum

Proposition 5.3 (iii) on the stratum (tex 1708–1710, 1735–1756; `decaying_lift_of_rates`), the
canonical frames read on `M` (`canonFrames`), and the stage subspaces at the start of the positive
and of the negative stages (`stage_spec`).
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal MatrixGroups

namespace RationalBilliards

namespace StageLift

variable {m n : ℕ}

/-- the sup norm of `X w` is at most the sum of the entries of `X` times the sup norm of `w` -/
lemma norm_mulVec_le_entrySum' (X : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ) :
    ‖X *ᵥ w‖ ≤ entrySum X * ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (entrySum_nonneg X) (norm_nonneg w))).2
    fun i => ?_
  rw [Real.norm_eq_abs]
  calc |(X *ᵥ w) i| = |∑ j, X i j * w j| := rfl
    _ ≤ ∑ j, |X i j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |X i j| * ‖w‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm w j
    _ = (∑ j, |X i j|) * ‖w‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ entrySum X * ‖w‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, |X i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
        (norm_nonneg w)

lemma norm_le_sqrt_dot (w : Fin n → ℝ) : ‖w‖ ≤ √(w ⬝ᵥ w) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [dotProduct, sq]
  exact Finset.single_le_sum (f := fun i => w i * w i) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

lemma sqrt_dot_le (w : Fin n → ℝ) : √(w ⬝ᵥ w) ≤ √(n : ℝ) * ‖w‖ := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), dotProduct]
  calc ∑ i, w i * w i ≤ ∑ _i : Fin n, ‖w‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have h : |w i| ≤ ‖w‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm w i
        rw [← sq]
        exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    _ = (n : ℝ) * ‖w‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- a constant is absorbed by an exponential -/
lemma eventually_le_exp (K : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ L : ℕ in atTop, K ≤ Real.exp (a * L) :=
  (Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha)).eventually_ge_atTop K

end StageLift

open StageLift

section Core

variable {d r n : ℕ} (As : ℕ → Matrix (Fin d) (Fin d) ℝ) (Cs : ℕ → Matrix (Fin r) (Fin d) ℝ)
  (P : Matrix (Fin d) (Fin n) ℝ)

/-- **Proposition 5.3 (iii), pointwise form with Euclidean contraction and subexponential
shears** (tex 1735–1756).  If the backward transport contracts the plane `P` at every rate below
`lam > 0` eventually (in the Euclidean norm, relative to `|P v|`), and the one-step shears grow
subexponentially (`‖C(a_{-1}, Z_l)‖₁ ≤ e^{β l}` eventually, for every `β > 0`), then the series
lift `κ = kerLift` ((5.3), `eq:liftseries`) is the unique decaying lift, and its kernel
coordinate decays at every rate below `lam`.  ("For `0<β<λ_n/2` … the shear and absolute flag
estimates give `‖C(a_{-1},Z_{j+l})‖ ≤ e^{βl}`, `‖A(a_{-l},Z_j)|_{E_n}‖ ≤ e^{-(λ_n-β)l}` … The
operator tail of the series … is therefore `O(e^{-(λ_n-2β)L})`.") -/
theorem decaying_lift_of_rates {lam : ℝ} (hlam : 0 < lam)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ l : ℕ in atTop, ∀ v : Fin n → ℝ,
      (segProd As 0 l *ᵥ (P *ᵥ v)) ⬝ᵥ (segProd As 0 l *ᵥ (P *ᵥ v)) ≤
        Real.exp (2 * l * (-lam + ε)) * ((P *ᵥ v) ⬝ᵥ (P *ᵥ v)))
    (hs : ∀ β : ℝ, 0 < β → ∀ᶠ l : ℕ in atTop, entrySum (Cs l) ≤ Real.exp (β * l)) :
    (∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop, ∀ v : Fin n → ℝ,
      ‖kerCoord As Cs P L v (kerLift As Cs P *ᵥ v)‖ ≤ Real.exp (-(lam - η) * L) * ‖v‖) ∧
    (∀ v : Fin n → ℝ,
      Tendsto (fun L : ℕ => kerCoord As Cs P L v (kerLift As Cs P *ᵥ v)) atTop (𝓝 0)) ∧
    (∀ (v : Fin n → ℝ) (z : Fin r → ℝ),
      Tendsto (fun L : ℕ => kerCoord As Cs P L v z) atTop (𝓝 0) → z = kerLift As Cs P *ᵥ v) := by
  -- the summable bound, for a slack `δ ≤ lam / 4`
  have key : ∀ δ : ℝ, 0 < δ → 4 * δ ≤ lam → ∃ (b : ℕ → ℝ) (L₀ : ℕ), Summable b ∧
      (∀ (l : ℕ) (v : Fin n → ℝ),
        ‖Cs l *ᵥ (segProd As 0 l *ᵥ (P *ᵥ v))‖ ≤ b l * ‖v‖) ∧
      ∀ L : ℕ, L₀ ≤ L → ∑' l : ℕ, b (l + L) =
        √(d : ℝ) * entrySum P * Real.exp (-(lam - 2 * δ)) ^ L *
          (1 - Real.exp (-(lam - 2 * δ)))⁻¹ := by
    intro δ hδ hδl
    set q := Real.exp (-(lam - 2 * δ)) with hq
    set K := √(d : ℝ) * entrySum P with hK
    have hK0 : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) (entrySum_nonneg _)
    have hq0 : 0 ≤ q := (Real.exp_pos _).le
    have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ((hc δ hδ).and (hs δ hδ))
    set b : ℕ → ℝ := fun l => if l < L₀ then
      entrySum (Cs l) * entrySum (segProd As 0 l) * entrySum P else K * q ^ l with hb
    have hshift : ∀ L : ℕ, L₀ ≤ L → ∀ l : ℕ, b (l + L) = K * q ^ (l + L) := fun L hL l => by
      have hlt : ¬ l + L < L₀ := by omega
      simp only [hb, hlt, ↓reduceIte]
    have hgeo : ∀ L : ℕ, HasSum (fun l : ℕ => K * q ^ (l + L)) (K * q ^ L * (1 - q)⁻¹) := by
      intro L
      have h' := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (K * q ^ L)
      have e : (fun l : ℕ => K * q ^ (l + L)) = fun l : ℕ => K * q ^ L * q ^ l := by
        funext l
        rw [pow_add]
        ring
      rw [e]
      exact h'
    refine ⟨b, L₀, ?_, fun l v => ?_, fun L hL => ?_⟩
    · refine (summable_nat_add_iff L₀).1 ?_
      simp only [hshift L₀ le_rfl]
      exact (hgeo L₀).summable
    · by_cases hl : l < L₀
      · simp only [hb, hl, ↓reduceIte]
        calc ‖Cs l *ᵥ (segProd As 0 l *ᵥ (P *ᵥ v))‖
            ≤ entrySum (Cs l) * ‖segProd As 0 l *ᵥ (P *ᵥ v)‖ := norm_mulVec_le_entrySum' _ _
          _ ≤ entrySum (Cs l) * (entrySum (segProd As 0 l) * (entrySum P * ‖v‖)) :=
              mul_le_mul_of_nonneg_left ((norm_mulVec_le_entrySum' _ _).trans
                (mul_le_mul_of_nonneg_left (norm_mulVec_le_entrySum' _ _)
                  (entrySum_nonneg _))) (entrySum_nonneg _)
          _ = _ := by ring
      · simp only [hb, hl, ↓reduceIte]
        obtain ⟨h1, h2⟩ := hL₀ l (not_lt.1 hl)
        have hu : ‖segProd As 0 l *ᵥ (P *ᵥ v)‖ ≤
            Real.exp (l * (-lam + δ)) * (K * ‖v‖) := by
          have e2 : Real.exp (2 * l * (-lam + δ)) = Real.exp (l * (-lam + δ)) ^ 2 := by
            rw [← Real.exp_natCast_mul]
            congr 1
            push_cast
            ring
          have hsq : √((segProd As 0 l *ᵥ (P *ᵥ v)) ⬝ᵥ (segProd As 0 l *ᵥ (P *ᵥ v))) ≤
              Real.exp (l * (-lam + δ)) * √((P *ᵥ v) ⬝ᵥ (P *ᵥ v)) := by
            have := Real.sqrt_le_sqrt (h1 v)
            rwa [e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le] at this
          calc ‖segProd As 0 l *ᵥ (P *ᵥ v)‖
              ≤ √((segProd As 0 l *ᵥ (P *ᵥ v)) ⬝ᵥ (segProd As 0 l *ᵥ (P *ᵥ v))) :=
                norm_le_sqrt_dot _
            _ ≤ Real.exp (l * (-lam + δ)) * √((P *ᵥ v) ⬝ᵥ (P *ᵥ v)) := hsq
            _ ≤ Real.exp (l * (-lam + δ)) * (√(d : ℝ) * ‖P *ᵥ v‖) :=
                mul_le_mul_of_nonneg_left (sqrt_dot_le _) (Real.exp_pos _).le
            _ ≤ Real.exp (l * (-lam + δ)) * (√(d : ℝ) * (entrySum P * ‖v‖)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (norm_mulVec_le_entrySum' _ _) (Real.sqrt_nonneg _)) (Real.exp_pos _).le
            _ = Real.exp (l * (-lam + δ)) * (K * ‖v‖) := by rw [hK]; ring
        calc ‖Cs l *ᵥ (segProd As 0 l *ᵥ (P *ᵥ v))‖
            ≤ entrySum (Cs l) * ‖segProd As 0 l *ᵥ (P *ᵥ v)‖ := norm_mulVec_le_entrySum' _ _
          _ ≤ Real.exp (δ * l) * (Real.exp (l * (-lam + δ)) * (K * ‖v‖)) :=
              mul_le_mul h2 hu (norm_nonneg _) (Real.exp_pos _).le
          _ = K * (Real.exp (δ * l) * Real.exp (l * (-lam + δ))) * ‖v‖ := by ring
          _ = K * q ^ l * ‖v‖ := by
              rw [← Real.exp_add, hq, ← Real.exp_natCast_mul]
              congr 3
              ring
    · rw [tsum_congr (hshift L hL), (hgeo L).tsum_eq]
  -- the decay at every rate below `lam`
  have hdecay : ∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop, ∀ v : Fin n → ℝ,
      ‖kerCoord As Cs P L v (kerLift As Cs P *ᵥ v)‖ ≤ Real.exp (-(lam - η) * L) * ‖v‖ := by
    intro η hη
    set δ := min η lam / 4 with hδdef
    have hm0 : 0 < min η lam := lt_min hη hlam
    have hδ : 0 < δ := by positivity
    have hδl : 4 * δ ≤ lam := by rw [hδdef]; linarith [min_le_right η lam]
    have hδη : 4 * δ ≤ η := by rw [hδdef]; linarith [min_le_left η lam]
    obtain ⟨b, L₀, hbs, hbb, htail⟩ := key δ hδ hδl
    set q := Real.exp (-(lam - 2 * δ)) with hq
    have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hev := eventually_le_exp (√(d : ℝ) * entrySum P * (1 - q)⁻¹) (a := 2 * δ) (by linarith)
    filter_upwards [hev, eventually_ge_atTop L₀] with L hL hL₀ v
    refine (norm_kerCoord_kerLift_le As Cs P hbs hbb L v).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    rw [htail L hL₀]
    have e : q ^ L = Real.exp (-(lam - 2 * δ) * L) := by
      rw [hq, ← Real.exp_natCast_mul]
      ring_nf
    calc √(d : ℝ) * entrySum P * q ^ L * (1 - q)⁻¹
        = √(d : ℝ) * entrySum P * (1 - q)⁻¹ * Real.exp (-(lam - 2 * δ) * L) := by rw [e]; ring
      _ ≤ Real.exp (2 * δ * L) * Real.exp (-(lam - 2 * δ) * L) :=
          mul_le_mul_of_nonneg_right hL (Real.exp_pos _).le
      _ = Real.exp (-(lam - 4 * δ) * L) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(lam - η) * L) := Real.exp_le_exp.2 (by
          have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
          nlinarith)
  have htend : ∀ v : Fin n → ℝ,
      Tendsto (fun L : ℕ => kerCoord As Cs P L v (kerLift As Cs P *ᵥ v)) atTop (𝓝 0) := by
    intro v
    obtain ⟨b, -, hbs, hbb, -⟩ := key (lam / 4) (by positivity) (by linarith)
    exact tendsto_kerCoord_kerLift As Cs P hbs hbb v
  exact ⟨hdecay, htend, fun v z hz => eq_mulVec_of_tendsto_kerCoord As Cs P _ v (htend v) z hz⟩

/-- the kernel coordinate of a frame `P c` is that of `P` at the vector `c v` -/
lemma kerCoord_mul {k : ℕ} (c : Matrix (Fin n) (Fin k) ℝ) (L : ℕ) (v : Fin k → ℝ)
    (z : Fin r → ℝ) : kerCoord As Cs (P * c) L v z = kerCoord As Cs P L (c *ᵥ v) z := by
  simp only [kerCoord, Matrix.mulVec_mulVec]

/-- **Nestedness of decaying lifts**: if `P' = P c` and both lifts decay, with uniqueness for
`P`, then `κ(P') = κ(P) c` (the lift over a subplane is the restriction of the lift). -/
lemma kerLift_mul_of_unique {k : ℕ} (c : Matrix (Fin n) (Fin k) ℝ)
    (huniq : ∀ (v : Fin n → ℝ) (z : Fin r → ℝ),
      Tendsto (fun L : ℕ => kerCoord As Cs P L v z) atTop (𝓝 0) → z = kerLift As Cs P *ᵥ v)
    (hdec : ∀ v : Fin k → ℝ,
      Tendsto (fun L : ℕ => kerCoord As Cs (P * c) L v (kerLift As Cs (P * c) *ᵥ v))
        atTop (𝓝 0)) :
    kerLift As Cs (P * c) = kerLift As Cs P * c := by
  refine FlatGr.mat_ext_mulVec fun v => ?_
  rw [← Matrix.mulVec_mulVec]
  refine huniq (c *ᵥ v) _ ?_
  have h := hdec v
  simp only [kerCoord_mul] at h
  exact h

end Core

/-- the products of the one-step transports are the backward transports -/
lemma RelCocycle.segProd_stepA' {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {d r : ℕ}
    (R : RelCocycle Ω d r) (x : Ω) (l : ℕ) :
    segProd (R.stepA x) 0 l = R.A (SL2.aSL (-(l : ℝ))) x := by
  induction l with
  | zero => simp [SL2.aSL_zero, R.A_one]
  | succ l ih =>
    rw [segProd_succ, ih, zero_add, RelCocycle.stepA, ← R.A_mul, SL2.aSL_mul]
    congr 2
    push_cast
    ring

/-- an orthogonal change of coordinates preserves the Euclidean norm -/
lemma dot_transpose_mulVec_of_orth {n : ℕ} {O : Matrix (Fin n) (Fin n) ℝ}
    (hO : O * O.transpose = 1) (u : Fin n → ℝ) :
    (O.transpose *ᵥ u) ⬝ᵥ (O.transpose *ᵥ u) = u ⬝ᵥ u := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hO,
    Matrix.one_mulVec, dotProduct_comm]

/-- **Strict concavity and symmetry of the partial sums give positive exponents on the bottom
half**: if `Λ_{j-1} + Λ_{j+1} < 2Λ_j` for `0 < j < D` ("`λ_j > λ_{j+1}`", Theorem 3.1) and
`Λ_{D-l} = Λ_l` (symplecticity), then `λ_k = Λ_k - Λ_{k-1} > 0` for `0 < k`, `2k ≤ D`
("For `n > 0` … `E_n` is Lagrangian", the positive half of the spectrum on `B`, tex 1708–1710). -/
theorem lam_pos_of_concave {Λ : ℕ → ℝ} {D : ℕ}
    (hconc : ∀ j, 0 < j → j < D → Λ (j - 1) + Λ (j + 1) < 2 * Λ j)
    (hsym : ∀ l ≤ D, Λ (D - l) = Λ l) {k : ℕ} (hk : 0 < k) (hkD : 2 * k ≤ D) :
    Λ (k - 1) < Λ k := by
  -- the increments `λ_j = Λ_j - Λ_{j-1}` decrease strictly on `1 ≤ j ≤ D`
  have hdec : ∀ m j : ℕ, 1 ≤ j → j + m + 1 ≤ D →
      Λ (j + m + 1) - Λ (j + m) < Λ j - Λ (j - 1) := by
    intro m
    induction m with
    | zero =>
      intro j hj hjD
      have h := hconc j hj (by omega)
      simp only [add_zero]
      linarith
    | succ m ih =>
      intro j hj hjD
      have h1 := ih j hj (by omega)
      have h2 := hconc (j + m + 1) (by omega) (by omega)
      have e1 : j + m + 1 - 1 = j + m := by omega
      have e2 : j + (m + 1) = j + m + 1 := by omega
      rw [e1] at h2
      rw [e2]
      linarith
  have h := hdec (D - 2 * k) k hk (by omega)
  have e1 : k + (D - 2 * k) + 1 = D - (k - 1) := by omega
  have e2 : k + (D - 2 * k) = D - k := by omega
  rw [e1, e2, hsym (k - 1) (by omega), hsym k (by omega)] at h
  linarith

namespace Thm18

open Dynamics Moduli FlatGr

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

namespace FlatBundle

variable (I : FlatInputs G) (k : ℕ)

/-- **The frame of a plane field of `B`, read on `M`**: for a field `Fk` of `k`-planes of `B`
over `M̃/Γ` (frames read in `bframe (σ ω)`), the frame at `x ∈ M` in the Hodge frame
`bframe (s x)` of the fundamental-domain point, i.e. the coordinates in which `balCocycle`
(the absolute part of `Cover.relCocycle`) acts: `P(x) = O(x)ᵀ F(τ x)`, `O = orthB`. -/
noncomputable def relFrame (Fk : FlatBundle I 0 → bSub I k) (x : unitAreaLocus A) :
    Matrix (Fin (G.V.N - 2)) (Fin k) ℝ :=
  (orthB I x).transpose * frS I k (Fk (τB I x)).1

lemma orthB_mul_transpose (x : unitAreaLocus A) : orthB I x * (orthB I x).transpose = 1 :=
  mul_eq_one_comm.1 (orthB_orth I x)

/-- **`balCocycle` transports the frame `P(x)` as `cocB` transports `F(τ x)`**, up to the
orthogonal change of frame at the end point (on the good locus, `cocB_mul_orthB`). -/
theorem balCocycle_mul_relFrame (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ G.good)
    (Fk : FlatBundle I 0 → bSub I k) :
    G.balCocycle h x * relFrame I k Fk x =
      (orthB I (h • x)).transpose * (cocB I h (τB I x) * frS I k (Fk (τB I x)).1) := by
  have e : G.balCocycle h x =
      (orthB I (h • x)).transpose * cocB I h (τB I x) * orthB I x := by
    rw [Matrix.mul_assoc, cocB_mul_orthB I h hx, ← Matrix.mul_assoc, orthB_orth I (h • x),
      Matrix.one_mul]
  rw [e, relFrame]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (orthB I x), orthB_mul_transpose, Matrix.one_mul]

/-- **The lift of `ρ` to `M̃/Γ` by the fundamental domain** (`τB`) is a `U`-invariant probability
measure with the same height bounds (4.4), when `ρ` is `U`-invariant and carried by the
single-branch locus (proof of `normRates_relCocycle`). -/
theorem tauLift_props {ι : Type*} (F : ι → unitAreaLocus A → ℝ≥0∞)
    (hFm : ∀ a, Measurable (F a)) (Cb : ι → ℝ≥0∞)
    (ρ : Measure (unitAreaLocus A)) [IsProbabilityMeasure ρ]
    (hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) (hgood : ∀ᵐ x ∂ρ, x ∈ G.good)
    (hH : ∀ (s : ℕ) (a : ι), ∫⁻ x, F a x ∂(ρ.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a) :
    IsProbabilityMeasure (ρ.map (τB I)) ∧
      (∀ t : ℝ, (ρ.map (τB I)).map (fun x => SL2.uSL t • x) = ρ.map (τB I)) ∧
      ∀ (s : ℕ) (a : ι), ∫⁻ x, F a (proj I 0 x)
        ∂((ρ.map (τB I)).map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a := by
  have hτ := measurable_τB I
  have hact : ∀ g : SL(2, ℝ), Measurable fun x : unitAreaLocus A => g • x :=
    fun g => (continuous_const_smul g).measurable
  have hactB : ∀ g : SL(2, ℝ), Measurable fun ω : FlatBundle I 0 => g • ω :=
    fun g => (continuous_const_smul g).measurable
  have hcomm : ∀ g : SL(2, ℝ), (fun x => g • τB I x) =ᵐ[ρ] fun x => τB I (g • x) :=
    fun g => hgood.mono fun x hx => (τB_smul I g hx).symm
  refine ⟨(Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).2 inferInstance,
    fun t => ?_, fun s a => ?_⟩
  · rw [Measure.map_map (hactB _) hτ]
    change ρ.map (fun x => SL2.uSL t • τB I x) = _
    rw [Measure.map_congr (hcomm _), show (fun x => τB I (SL2.uSL t • x)) =
      τB I ∘ (fun x => SL2.uSL t • x) from rfl, ← Measure.map_map hτ (hact _), hU]
  · have hFp : Measurable fun ω : FlatBundle I 0 => F a (proj I 0 ω) :=
      (hFm a).comp (continuous_proj I 0).measurable
    have h := hH s a
    rw [lintegral_map (hFm a) (hact _)] at h
    rw [Measure.map_map (hactB _) hτ, lintegral_map hFp ((hactB _).comp hτ)]
    refine le_of_eq_of_le (lintegral_congr_ae ?_) h
    filter_upwards [hgood] with x hx
    change F a (proj I 0 (SL2.aSL (-(s : ℝ)) • τB I x)) = F a (SL2.aSL (-(s : ℝ)) • x)
    rw [← τB_smul I _ hx, proj_τB I ((G.smul_mem_good_iff _ x).2 hx)]

/-- the plane bundle and the measure on planes used for one field `Fk` -/
private lemma graph_prob (ρ' : Measure (FlatBundle I 0)) [IsProbabilityMeasure ρ']
    {Fk : FlatBundle I 0 → bSub I k} (hFk : Measurable Fk) :
    IsProbabilityMeasure (ρ'.map Fk) :=
  (Measure.isProbabilityMeasure_map_iff hFk.aemeasurable).2 inferInstance

private lemma graph_map_pi (ρ' : Measure (FlatBundle I 0)) {Fk : FlatBundle I 0 → bSub I k}
    (hFk : Measurable Fk) (hπFk : ∀ ω, piB I k (Fk ω).1 = ω) :
    (ρ'.map Fk).map (fun z => piB I k z.1) = ρ' := by
  have hm : Measurable fun z : bSub I k => piB I k z.1 :=
    (continuous_piB I k).measurable.comp measurable_subtypeVal
  rw [Measure.map_map hm hFk]
  have e : (fun z : bSub I k => piB I k z.1) ∘ Fk = id := funext hπFk
  rw [e, Measure.map_id]

/-- **Proposition 5.3 (ii) read on `M`: the backward contraction of the frame `P(x)`**
(tex 1700–1703, 1729–1730: "the backward operator norm on `F_i` is at most `exp(-jλ_i+o(j))`").
For `ρ`-almost every `x` (in the good locus), `|A_B(a_{-l}, x) P(x) v|² ≤ e^{2l(-λ_k+ε)} |P(x) v|²`
for all large `l`, every `ε > 0`.  `PlaneBundle.ae_backward_opNorm` for `stratumPlaneBundle`
(rates from `hrate_all_of_oseledets` and `ae_tendsto_backward_norm_of_oseledets` in degree
`2n - k + 1`, with `Λ_{2n-k+1} = Λ_{k-1}` by `StratumInputs.Λ_symm`), transported to `M` by the
orthogonal frame change `orthB` (`balCocycle_mul_relFrame`).  Hypotheses as in
`ae_relLift_stratum`. -/
theorem ae_relFrame_contraction {𝔐 : SurfaceModel g κ A} [𝔐.CoverFacts]
    (SI : StratumInputs 𝔐 μ) (FI : FlatInputs SI.G) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
    (hF : ∀ a, IsRegularHeight a.1 (F a)) (a₀ : 𝔐.excludedLoci x₀)
    (O : ∀ b, 2 * b ≤ SI.G.V.N - 2 → OseledetsInput SI b)
    (ρ : Measure (unitAreaLocus A)) [IsProbabilityMeasure ρ]
    (hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) (hgood : ∀ᵐ x ∂ρ, x ∈ SI.G.good)
    (Cb : 𝔐.excludedLoci x₀ → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞)
    (hH : ∀ (j : ℕ) (a : 𝔐.excludedLoci x₀),
      ∫⁻ x, F a x ∂(ρ.map fun x => SL2.aSL (-(j : ℝ)) • x) ≤ Cb a)
    (k : ℕ) (hk : 0 < k) (hkN : k ≤ SI.G.V.N - 2)
    {Fk : FlatBundle FI 0 → bSub FI k} (hFk : Measurable Fk)
    (hπFk : ∀ ω, piB FI k (Fk ω).1 = ω)
    (hFU : ∀ t : ℝ, ((ρ.map (τB FI)).map Fk).map (fun z => SL2.uSL t • z) =
      (ρ.map (τB FI)).map Fk) :
    ∀ᵐ x ∂ρ, x ∈ SI.G.good ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ l : ℕ in atTop, ∀ v : Fin k → ℝ,
      (segProd (SI.G.relCocycle.stepA x) 0 l *ᵥ (relFrame FI k Fk x *ᵥ v)) ⬝ᵥ
          (segProd (SI.G.relCocycle.stepA x) 0 l *ᵥ (relFrame FI k Fk x *ᵥ v)) ≤
        Real.exp (2 * l * (-(SI.Λ k - SI.Λ (k - 1)) + ε)) *
          ((relFrame FI k Fk x *ᵥ v) ⬝ᵥ (relFrame FI k Fk x *ᵥ v)) := by
  have : IsProbabilityMeasure μ := hμ.2.1
  obtain ⟨hρ'p, hρ'U, hρ'H⟩ := tauLift_props FI F (fun a => (hF a).lsc.measurable) Cb ρ hU
    hgood hH
  set ρ' := ρ.map (τB FI) with hρ'
  have hνp := graph_prob FI k ρ' hFk
  have hνπ := graph_map_pi FI k ρ' hFk hπFk
  -- the backward operator norm on `F_k`, on `M̃/Γ`
  have hnorm := ae_tendsto_backward_norm_of_oseledets SI FI hg hκ x₀ hμ herg hsupp hdec hdich
    huniq F hF a₀ O Cb hCb ρ' hρ'U hρ'H
  have hΛ : SI.Λ (SI.G.V.N - 2 - k + 1) = SI.Λ (k - 1) := by
    have e : SI.G.V.N - 2 - k + 1 = SI.G.V.N - 2 - (k - 1) := by omega
    rw [e, SI.Λ_symm (by omega)]
  have hnorm' : ∀ᵐ ω ∂ρ', Tendsto (fun N : ℕ => Real.log (extNormSq (SI.G.V.N - 2 - k + 1)
      (cocB FI (SL2.aSL (-(N : ℝ))) ω)) / (2 * N)) atTop (𝓝 (SI.Λ (k - 1))) := by
    filter_upwards [hnorm] with ω hω
    rw [← hΛ]
    exact hω _ (by omega)
  have hop := (stratumPlaneBundle FI k (fun a => a.1) F hF a₀ hkN).ae_backward_opNorm hk hkN
    (SI.Λ k) (SI.Λ (k - 1))
    (hrate_all_of_oseledets SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ O k hkN)
    Cb hCb ρ' hρ'H hnorm' (ρ'.map Fk) hFU hνπ
  have hop' := ae_of_ae_map ((measurable_τB FI).aemeasurable)
    (ae_of_ae_map hFk.aemeasurable hop)
  filter_upwards [hop', hgood] with x hx1 hxg
  refine ⟨hxg, fun ε hε => ?_⟩
  filter_upwards [hx1 ε hε] with l hl v
  have hπ : piB FI k (Fk (τB FI x)).1 = τB FI x := hπFk _
  have h := hl v
  change (cocB FI (SL2.aSL (-(l : ℝ))) (piB FI k (Fk (τB FI x)).1) *ᵥ
      (frS FI k (Fk (τB FI x)).1 *ᵥ v)) ⬝ᵥ (cocB FI (SL2.aSL (-(l : ℝ)))
        (piB FI k (Fk (τB FI x)).1) *ᵥ (frS FI k (Fk (τB FI x)).1 *ᵥ v)) ≤
      Real.exp (2 * l * (SI.Λ (k - 1) - SI.Λ k + ε)) *
        ((frS FI k (Fk (τB FI x)).1 *ᵥ v) ⬝ᵥ (frS FI k (Fk (τB FI x)).1 *ᵥ v)) at h
  rw [hπ] at h
  have e2 : relFrame FI k Fk x *ᵥ v =
      (orthB FI x).transpose *ᵥ (frS FI k (Fk (τB FI x)).1 *ᵥ v) := by
    rw [relFrame, Matrix.mulVec_mulVec]
  rw [RelCocycle.segProd_stepA', relCocycle_A, Matrix.mulVec_mulVec,
    balCocycle_mul_relFrame FI k _ hxg, ← Matrix.mulVec_mulVec,
    dot_transpose_mulVec_of_orth (orthB_mul_transpose FI _), e2,
    dot_transpose_mulVec_of_orth (orthB_mul_transpose FI _)]
  rw [Matrix.mulVec_mulVec] at h
  refine h.trans_eq ?_
  congr 2
  ring

/-- **Proposition 5.3 (iii) on the stratum: the relative lift over a contracted plane field**
(tex 1708–1710, 1735–1756).  Let `ρ` be a `U`-invariant probability measure on `M` carried by
the single-branch locus, with the height bounds (4.4) and the systole moments (2.2) for its
backward push-forwards, and let `F_k` be a measurable field of `k`-planes of `B` over `M̃/Γ`
whose graph measure over the lift `ρ.map τB` is `U`-invariant (e.g. the canonical `F_k` of
Proposition 5.3 (i), `canonical_plane_of_oseledets`).  If `λ_k = Λ_k - Λ_{k-1} > 0`, then for
`ρ`-almost every `x`, with `P(x)` the frame of `F_k` read at `x` (`relFrame`) and
`κ_x = Cover.relCocycle.lift x P(x)` the series (5.3) (`eq:liftseries`):
* the kernel coordinate of `(P v, κ_x v)` along the backward orbit decays at every rate below
  `λ_k` (in particular it tends to zero: "every `v ∈ E_n` has a lift … that decays in backward
  time");
* `κ_x v` is the only kernel coordinate whose backward orbit tends to zero ("a unique lift").

Proof: the backward operator norm on `F_k` is at most `e^{-j λ_k + o(j)}` almost surely
(`PlaneBundle.ae_backward_opNorm` for `stratumPlaneBundle`, with the rates of
`hrate_all_of_oseledets` and `ae_tendsto_backward_norm_of_oseledets` in degree `2n - k + 1`,
whose rate is `Λ_{k-1}` by symplectic symmetry), transported to `M` by the orthogonal change of
frames `orthB` (`balCocycle_mul_relFrame`); the one-step shears grow subexponentially almost
surely (`RelCocycle.ae_stepC_le`, from the exponential tails `stepTails_backwardClass` of
Lemma 5.2); then the deterministic `decaying_lift_of_rates`.

Hypotheses:
* `hg, hκ, x₀, hμ, herg, hsupp, hdec, hdich, huniq, F, hF, a₀, O` (the setting of Theorem 1.10, the
  inputs of Lemma 2.3, Lemma 2.1, the Oseledets input in frame form), exactly as in
  `canonical_plane_of_oseledets`;
* `ρ`, `hU` (D: "`ρ` a `U`-invariant probability measure", tex 1306); `hgood` (the multiple-branch
  set is null, tex 1008–1012, proved for the measures of Theorem 1.10 as `ae_good_of_heights`);
  `Cb, hCb, hH` ((4.4), tex 1308–1311); `hmom` ((2.2), `eq:sysmoment`, proved as
  `BackwardMoments.sysmoment`);
* `hk`, `hkN` (D); `hlam` (E: `λ_k > 0`, Theorem 3.1 for `k ≤ n`; derived from the gap and the
  symmetry by `lam_pos_of_concave`);
* `Fk, hFk, hπFk, hFU` (Proposition 5.3 (i), conclusions of `canonical_plane_of_oseledets` for
  `ρ.map τB`). -/
theorem ae_relLift_stratum {𝔐 : SurfaceModel g κ A} [𝔐.CoverFacts]
    (SI : StratumInputs 𝔐 μ) (FI : FlatInputs SI.G) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
    (hF : ∀ a, IsRegularHeight a.1 (F a)) (a₀ : 𝔐.excludedLoci x₀)
    (O : ∀ b, 2 * b ≤ SI.G.V.N - 2 → OseledetsInput SI b)
    (ρ : Measure (unitAreaLocus A)) [IsProbabilityMeasure ρ]
    (hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) (hgood : ∀ᵐ x ∂ρ, x ∈ SI.G.good)
    (Cb : 𝔐.excludedLoci x₀ → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞)
    (hH : ∀ (j : ℕ) (a : 𝔐.excludedLoci x₀),
      ∫⁻ x, F a x ∂(ρ.map fun x => SL2.aSL (-(j : ℝ)) • x) ≤ Cb a)
    (hmom : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s : ℝ, 0 ≤ s →
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ρ.map fun y => SL2.aSL (-s) • y) ≤ C)
    (k : ℕ) (hk : 0 < k) (hkN : k ≤ SI.G.V.N - 2) (hlam : SI.Λ (k - 1) < SI.Λ k)
    {Fk : FlatBundle FI 0 → bSub FI k} (hFk : Measurable Fk)
    (hπFk : ∀ ω, piB FI k (Fk ω).1 = ω)
    (hFU : ∀ t : ℝ, ((ρ.map (τB FI)).map Fk).map (fun z => SL2.uSL t • z) =
      (ρ.map (τB FI)).map Fk) :
    ∀ᵐ x ∂ρ,
      (∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop, ∀ v : Fin k → ℝ,
        ‖kerCoord (SI.G.relCocycle.stepA x) (SI.G.relCocycle.stepC x) (relFrame FI k Fk x) L v
          (SI.G.relCocycle.lift x (relFrame FI k Fk x) *ᵥ v)‖ ≤
          Real.exp (-(SI.Λ k - SI.Λ (k - 1) - η) * L) * ‖v‖) ∧
      (∀ v : Fin k → ℝ, Tendsto (fun L : ℕ =>
        kerCoord (SI.G.relCocycle.stepA x) (SI.G.relCocycle.stepC x) (relFrame FI k Fk x) L v
          (SI.G.relCocycle.lift x (relFrame FI k Fk x) *ᵥ v)) atTop (𝓝 0)) ∧
      (∀ (v : Fin k → ℝ) (z : Fin SI.G.V.r → ℝ), Tendsto (fun L : ℕ =>
        kerCoord (SI.G.relCocycle.stepA x) (SI.G.relCocycle.stepC x) (relFrame FI k Fk x) L v z)
          atTop (𝓝 0) → z = SI.G.relCocycle.lift x (relFrame FI k Fk x) *ᵥ v) := by
  have hc := ae_relFrame_contraction SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ O ρ
    hU hgood Cb hCb hH k hk hkN hFk hπFk hFU
  have hsh := RelCocycle.ae_stepC_le SI.G.relCocycle measurable_smul_unitArea (backwardClass ρ)
    (fun ρ'' h => backwardClass_prob measurable_smul_unitArea ρ h)
    (fun ρ'' h s => backwardClass_map measurable_smul_unitArea h (Nat.cast_nonneg s))
    (SI.stepTails_backwardClass hg hκ ρ hmom) ρ
    ⟨0, le_rfl, by simp [SL2.aSL_zero]⟩
  filter_upwards [hc, hsh] with x hx1 hx2
  exact decaying_lift_of_rates _ _ _ (sub_pos.2 hlam) hx1.2 hx2

/-- **Proposition 5.3 (iii) on the stratum, the whole lifted flag** (tex 1708–1710: "Put
`E_i = F_i` for `i ≤ n` … every `v ∈ E_n` has a unique lift to `V` that decays in backward time.
These lifts form … planes `Ê_i ⊂ V` over `E_i`"). With the canonical flag `F_k` of Proposition 5.3
(i) over the lift `ρ.map τB` (`canonical_plane_of_oseledets`, nested by `ae_nested_stratum`), for
`ρ`-almost every `x`:
* for every `0 < k ≤ n` the lift `κ_k(x) = relCocycle.lift x P_k(x)` of the frame `P_k(x)` of `F_k`
  read at `x` is the unique backward-decaying lift, with kernel coordinate decaying at every rate
  below `λ_k = Λ_k - Λ_{k-1}`, which is positive (`lam_pos_of_concave`: derived from the gap and
  the symplectic symmetry, not assumed);
* the lifted planes are nested: `P_k = P_{k+1} c` and `κ_k = κ_{k+1} c` (`Ê_k ⊂ Ê_{k+1}`), for
  `k + 1 ≤ n`. The fields `Fl` are the canonical ones: every `U`-invariant lift of `ρ.map τB` to
  `k`-planes of `B` is the graph of `Fl k`, and `Fl k` is almost surely `U`-equivariant (this gives
  the `U`-equivariance of the lifted planes).

Hypotheses: as in `ae_relLift_stratum`, with the canonical fields constructed here instead of
assumed; `hgap` (Theorem 3.1/1.11, "`λ_i > λ_{i+1}`", tex 1717–1718) in the concavity form. -/
theorem ae_relFlag_stratum {𝔐 : SurfaceModel g κ A} [𝔐.CoverFacts]
    (SI : StratumInputs 𝔐 μ) (FI : FlatInputs SI.G) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
    (hF : ∀ a, IsRegularHeight a.1 (F a)) (a₀ : 𝔐.excludedLoci x₀)
    (O : ∀ b, 2 * b ≤ SI.G.V.N - 2 → OseledetsInput SI b)
    (hgap : ∀ k, 0 < k → k < SI.G.V.N - 2 →
      SI.Λ (SI.G.V.N - 2 - k - 1) + SI.Λ (SI.G.V.N - 2 - k + 1) < 2 * SI.Λ (SI.G.V.N - 2 - k))
    (ρ : Measure (unitAreaLocus A)) [IsProbabilityMeasure ρ]
    (hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) (hgood : ∀ᵐ x ∂ρ, x ∈ SI.G.good)
    (Cb : 𝔐.excludedLoci x₀ → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞)
    (hH : ∀ (j : ℕ) (a : 𝔐.excludedLoci x₀),
      ∫⁻ x, F a x ∂(ρ.map fun x => SL2.aSL (-(j : ℝ)) • x) ≤ Cb a)
    (hmom : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ s : ℝ, 0 ≤ s →
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ρ.map fun y => SL2.aSL (-s) • y) ≤ C) :
    ∃ Fl : ∀ k, k ≤ SI.G.V.N - 2 → FlatBundle FI 0 → bSub FI k,
      (∀ k hk, Measurable (Fl k hk)) ∧ (∀ k hk ω, piB FI k (Fl k hk ω).1 = ω) ∧
      (∀ k hk, ∀ t : ℝ, ((ρ.map (τB FI)).map (Fl k hk)).map (fun z => SL2.uSL t • z) =
        (ρ.map (τB FI)).map (Fl k hk)) ∧
      (∀ k hk, ∀ t : ℝ, ∀ᵐ ω ∂(ρ.map (τB FI)), Fl k hk (SL2.uSL t • ω) = SL2.uSL t • Fl k hk ω) ∧
      (∀ k hk, ∀ ν : Measure (bSub FI k), IsProbabilityMeasure ν →
        (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) →
        ν.map (fun z => piB FI k z.1) = ρ.map (τB FI) → ν = (ρ.map (τB FI)).map (Fl k hk)) ∧
      ∀ᵐ x ∂ρ,
        (∀ k (hk : 0 < k) (h2k : 2 * k ≤ SI.G.V.N - 2),
          SI.Λ (k - 1) < SI.Λ k ∧
          (∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop, ∀ v : Fin k → ℝ,
            ‖kerCoord (SI.G.relCocycle.stepA x) (SI.G.relCocycle.stepC x)
              (relFrame FI k (Fl k (by omega)) x) L v
              (SI.G.relCocycle.lift x (relFrame FI k (Fl k (by omega)) x) *ᵥ v)‖ ≤
              Real.exp (-(SI.Λ k - SI.Λ (k - 1) - η) * L) * ‖v‖) ∧
          (∀ (v : Fin k → ℝ) (z : Fin SI.G.V.r → ℝ), Tendsto (fun L : ℕ =>
            kerCoord (SI.G.relCocycle.stepA x) (SI.G.relCocycle.stepC x)
              (relFrame FI k (Fl k (by omega)) x) L v z) atTop (𝓝 0) →
            z = SI.G.relCocycle.lift x (relFrame FI k (Fl k (by omega)) x) *ᵥ v)) ∧
        (∀ k (h2k : 2 * (k + 1) ≤ SI.G.V.N - 2), ∃ c : Matrix (Fin (k + 1)) (Fin k) ℝ,
          relFrame FI k (Fl k (by omega)) x = relFrame FI (k + 1) (Fl (k + 1) (by omega)) x * c ∧
          SI.G.relCocycle.lift x (relFrame FI k (Fl k (by omega)) x) =
            SI.G.relCocycle.lift x (relFrame FI (k + 1) (Fl (k + 1) (by omega)) x) * c) := by
  have : IsProbabilityMeasure μ := hμ.2.1
  obtain ⟨hρ'p, hρ'U, hρ'H⟩ := tauLift_props FI F (fun a => (hF a).lsc.measurable) Cb ρ hU
    hgood hH
  choose Fl hm hπ hFU hrate hequiv hun using fun k (hk : k ≤ SI.G.V.N - 2) =>
    canonical_plane_of_oseledets SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ O k hk
      (hgap k) Cb hCb (ρ.map (τB FI)) hρ'U hρ'H
  refine ⟨Fl, hm, hπ, hFU, hequiv, hun, ?_⟩
  -- the positive exponents of the bottom half
  have hlam : ∀ k, 0 < k → 2 * k ≤ SI.G.V.N - 2 → SI.Λ (k - 1) < SI.Λ k := by
    intro k hk h2k
    refine lam_pos_of_concave (D := SI.G.V.N - 2) (fun j hj hjD => ?_)
      (fun l hl => SI.Λ_symm hl) hk h2k
    have h := hgap (SI.G.V.N - 2 - j) (by omega) (by omega)
    have e : SI.G.V.N - 2 - (SI.G.V.N - 2 - j) = j := by omega
    rw [e] at h
    linarith
  have hlift : ∀ k : ℕ, ∀ᵐ x ∂ρ, ∀ (hk : 0 < k) (h2k : 2 * k ≤ SI.G.V.N - 2),
      SI.Λ (k - 1) < SI.Λ k ∧
      (∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop, ∀ v : Fin k → ℝ,
        ‖kerCoord (SI.G.relCocycle.stepA x) (SI.G.relCocycle.stepC x)
          (relFrame FI k (Fl k (by omega)) x) L v
          (SI.G.relCocycle.lift x (relFrame FI k (Fl k (by omega)) x) *ᵥ v)‖ ≤
          Real.exp (-(SI.Λ k - SI.Λ (k - 1) - η) * L) * ‖v‖) ∧
      (∀ v : Fin k → ℝ, Tendsto (fun L : ℕ =>
        kerCoord (SI.G.relCocycle.stepA x) (SI.G.relCocycle.stepC x)
          (relFrame FI k (Fl k (by omega)) x) L v
          (SI.G.relCocycle.lift x (relFrame FI k (Fl k (by omega)) x) *ᵥ v)) atTop (𝓝 0)) ∧
      (∀ (v : Fin k → ℝ) (z : Fin SI.G.V.r → ℝ), Tendsto (fun L : ℕ =>
        kerCoord (SI.G.relCocycle.stepA x) (SI.G.relCocycle.stepC x)
          (relFrame FI k (Fl k (by omega)) x) L v z) atTop (𝓝 0) →
        z = SI.G.relCocycle.lift x (relFrame FI k (Fl k (by omega)) x) *ᵥ v) := by
    intro k
    by_cases hk : 0 < k ∧ 2 * k ≤ SI.G.V.N - 2
    · filter_upwards [ae_relLift_stratum SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀
        O ρ hU hgood Cb hCb hH hmom k hk.1 (by omega) (hlam k hk.1 hk.2) (hm k (by omega))
        (hπ k (by omega)) (hFU k (by omega))] with x hx _ _
      exact ⟨hlam k hk.1 hk.2, hx⟩
    · exact ae_of_all _ fun x h1 h2 => absurd ⟨h1, h2⟩ hk
  have hnest : ∀ k : ℕ, ∀ᵐ x ∂ρ, ∀ (h2k : 2 * (k + 1) ≤ SI.G.V.N - 2),
      ∃ c : Matrix (Fin (k + 1)) (Fin k) ℝ, frS FI k (Fl k (by omega) (τB FI x)).1 =
        frS FI (k + 1) (Fl (k + 1) (by omega) (τB FI x)).1 * c := by
    intro k
    by_cases h2k : 2 * (k + 1) ≤ SI.G.V.N - 2
    · have h := ae_nested_stratum FI k (fun a => a.1) F hF a₀ (by omega) Cb hCb
        (ρ.map (τB FI)) hρ'U hρ'H (hm k (by omega)) (hπ k (by omega)) (hun k (by omega))
        (hm (k + 1) (by omega)) (hπ (k + 1) (by omega)) (hun (k + 1) (by omega))
      filter_upwards [ae_of_ae_map (measurable_τB FI).aemeasurable h] with x hx _
      exact hx
    · exact ae_of_all _ fun x h => absurd h h2k
  filter_upwards [ae_all_iff.2 hlift, ae_all_iff.2 hnest] with x hx1 hx2
  refine ⟨fun k hk h2k => ⟨(hx1 k hk h2k).1, (hx1 k hk h2k).2.1, (hx1 k hk h2k).2.2.2⟩,
    fun k h2k => ?_⟩
  obtain ⟨c, hc⟩ := hx2 k h2k
  have hPc : relFrame FI k (Fl k (by omega)) x =
      relFrame FI (k + 1) (Fl (k + 1) (by omega)) x * c := by
    rw [relFrame, relFrame, hc, Matrix.mul_assoc]
  refine ⟨c, hPc, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · ext i j
    exact Fin.elim0 j
  · have hu := (hx1 (k + 1) (by omega) h2k).2.2.2
    have hd := (hx1 k hk0 (by omega)).2.2.1
    rw [hPc] at hd ⊢
    exact kerLift_mul_of_unique _ _ _ c hu hd

/-! ### Lemma 5.7: the canonical planes read in flat coordinates at points of `M̃` -/

/-- **The frame of a plane of `B` at a point `p` of `M̃`, in flat coordinates of `𝒱_a`**: a frame
`M` read in `bframe (σ ω)` at the section point `σ ω = δ(p) p` of `ω = [p]` (`frS`), carried to
`p` by the deck matrix of `δ(p)⁻¹` ("flat transport is the identity in the marked cover",
tex 2202–2203). -/
noncomputable def flatFrame {i : ℕ} (p : G.Mt) (M : Matrix (Fin (G.V.N - 2)) (Fin i) ℝ) :
    Matrix (Fin G.V.N) (Fin i) ℝ :=
  G.ρabs (dkB I p)⁻¹ * G.bframe (secB I (toBase I p)) * M

/-- **Hodge volumes of the flat frame are volumes of `cocB`**: for every `h`, the Hodge volume at
`h p` of the flat frame at `p` equals the volume of `cocB(h, [p]) M` (deck invariance of the Hodge
norm, `hodgeG_deck`, and the Gram matrix of `cocB`, `cocB_gram`). -/
theorem gram_flatFrame {i : ℕ} (h : SL(2, ℝ)) (p : G.Mt)
    (M : Matrix (Fin (G.V.N - 2)) (Fin i) ℝ) :
    gramDet (G.hL (h • p) * flatFrame I p M) = gramDet (cocB I h (toBase I p) * M) := by
  set γ := dkB I p
  have hq : γ • p = secB I (toBase I p) := dkB_spec I p
  have hd := G.hodgeG_deck γ (h • p)
  rw [G.deck_comm, hq] at hd
  have hinv : G.ρabs γ * G.ρabs γ⁻¹ = 1 := by rw [← G.ρabs_mul, mul_inv_cancel, G.ρabs_one]
  have hinvT : (G.ρabs γ⁻¹).transpose * (G.ρabs γ).transpose = 1 := by
    rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
  have e1 : ∀ {d' : ℕ} (T : Matrix (Fin d') (Fin d') ℝ) (F : Matrix (Fin d') (Fin i) ℝ),
      gramDet (T * F) = (F.transpose * (T.transpose * T) * F).det := fun T F => by
    rw [gramDet, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [e1, e1, ← G.hodgeG_eq, cocB_gram I h (toBase I p), ← G.bframe_gram_trB h, hd, flatFrame]
  congr 1
  calc (G.ρabs γ⁻¹ * G.bframe (secB I (toBase I p)) * M).transpose *
        ((G.ρabs γ).transpose * G.hodgeG (h • secB I (toBase I p)) * G.ρabs γ) *
        (G.ρabs γ⁻¹ * G.bframe (secB I (toBase I p)) * M)
      = M.transpose * (G.bframe (secB I (toBase I p))).transpose *
          ((G.ρabs γ⁻¹).transpose * (G.ρabs γ).transpose) *
          G.hodgeG (h • secB I (toBase I p)) * (G.ρabs γ * G.ρabs γ⁻¹) *
          G.bframe (secB I (toBase I p)) * M := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by
        rw [hinvT, hinv]
        simp only [Matrix.mul_assoc, Matrix.one_mul]

/-- the almost sure volume rate of a field of `i`-planes of `B` over `M̃/Γ` (the conclusion of
Proposition 5.3 (ii), `canonical_plane_of_oseledets`, for the canonical `F_i`), stated with the
logarithmic Jacobian of `cocB` -/
def VolRate {i : ℕ} (Fi : FlatBundle I 0 → bSub I i) (Λ : ℝ) (ω : FlatBundle I 0) : Prop :=
  Tendsto (fun N : ℕ => logJac (cocB I (SL2.aSL (-(N : ℝ))) ω) (frS I i (Fi ω).1) / N) atTop
    (𝓝 (-Λ))

/-- the rate conclusion of `canonical_plane_of_oseledets` is `VolRate` almost surely (the
growth cocycle of `stratumPlaneBundle` is the logarithmic Jacobian of `cocB`, field `c_eq`) -/
theorem ae_volRate {ι : Type*} (Nset : ι → Set (unitAreaLocus A))
    (F : ι → unitAreaLocus A → ℝ≥0∞) (hF : ∀ a, IsRegularHeight (Nset a) (F a)) (a₀ : ι)
    {i : ℕ} (hi : i ≤ G.V.N - 2) (ρ' : Measure (FlatBundle I 0)) {Fi : FlatBundle I 0 → bSub I i}
    (hπFi : ∀ ω, piB I i (Fi ω).1 = ω) {Λ : ℝ}
    (hrate : ∀ᵐ ω ∂ρ', Tendsto (fun N : ℕ =>
      (bGrowthSetup I i Nset F hF a₀).c (SL2.aSL (-(N : ℝ))) (Fi ω) / N) atTop (𝓝 (-Λ))) :
    ∀ᵐ ω ∂ρ', VolRate I Fi Λ ω := by
  filter_upwards [hrate] with ω hω
  refine hω.congr fun N => ?_
  have e := (stratumPlaneBundle I i Nset F hF a₀ hi).c_eq (SL2.aSL (-(N : ℝ))) (Fi ω)
  change (bGrowthSetup I i Nset F hF a₀).c (SL2.aSL (-(N : ℝ))) (Fi ω) =
    logJac (cocB I (SL2.aSL (-(N : ℝ))) (piB I i (Fi ω).1)) (frS I i (Fi ω).1) at e
  rw [e, hπFi]

/-- **Proposition 5.3 (ii) read at a point `p` of `M̃` in flat coordinates**: if the field `F_i`
has the backward volume rate `-Λ` at `ω` (`VolRate`), then at every `p` over `ω` the Hodge volume
of its flat frame decays: `vol(a_{-N} p; F_i) ≤ e^{2N(-Λ+ε)} vol(p; F_i)` for all large `N`
(squared volumes). So Lemma 5.7 applies at every time. -/
theorem flatFrame_vol_le {i : ℕ} {Fi : FlatBundle I 0 → bSub I i} {Λ : ℝ} {p : G.Mt}
    (hω : VolRate I Fi Λ (toBase I p)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      gramDet (G.hL (SL2.aSL (-(N : ℝ)) • p) * flatFrame I p (frS I i (Fi (toBase I p)).1)) ≤
        Real.exp (2 * (-Λ + ε) * N) *
          gramDet (G.hL p * flatFrame I p (frS I i (Fi (toBase I p)).1)) := by
  set M := frS I i (Fi (toBase I p)).1
  have hM : 0 < gramDet M := frS_pos I i _
  have h0 : gramDet (G.hL p * flatFrame I p M) = gramDet M := by
    have := gram_flatFrame I 1 p M
    rwa [one_smul, cocB_one, Matrix.one_mul] at this
  filter_upwards [(tendsto_order.1 hω).2 _ (by linarith : -Λ < -Λ + ε),
    eventually_ge_atTop 1] with N hN hN1
  rw [gram_flatFrame, h0]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set g := gramDet (cocB I (SL2.aSL (-(N : ℝ))) (toBase I p) * M)
  rcases (gramDet_nonneg (cocB I (SL2.aSL (-(N : ℝ))) (toBase I p) * M)).lt_or_eq with hg | hg
  · have h1 : logJac (cocB I (SL2.aSL (-(N : ℝ))) (toBase I p)) M < (-Λ + ε) * N := by
      have := (div_lt_iff₀ hNpos).1 hN
      linarith
    rw [logJac] at h1
    have h2 : Real.log g < Real.log (gramDet M) + 2 * (-Λ + ε) * N := by linarith
    have h3 := Real.exp_lt_exp.2 h2
    rw [Real.exp_log hg, Real.exp_add, Real.exp_log hM] at h3
    linarith
  · rw [show g = 0 from hg.symm]
    positivity

end FlatBundle

end Cover

/-! ### The stage objects of Section 7 on the stratum -/

section Stages

/-- the subspace recursion of a stage: `U = (U ∩ ker φ) + ℝ e` when `e ∈ U` with `φ e ≠ 0`, or
`φ = 0` on `U` and `e = 0` -/
theorem eq_inf_ker_sup_span {E : Type*} [AddCommGroup E] [Module ℝ E] (U : Submodule ℝ E)
    (φ : E →ₗ[ℝ] ℝ) (e : E)
    (he : (∃ w ∈ U, φ w ≠ 0) → e ∈ U ∧ φ e ≠ 0) (he0 : (¬ ∃ w ∈ U, φ w ≠ 0) → e = 0) :
    U = (U ⊓ LinearMap.ker φ) ⊔ Submodule.span ℝ {e} := by
  refine le_antisymm (fun u hu => ?_) (sup_le inf_le_left ?_)
  · by_cases hex : ∃ w ∈ U, φ w ≠ 0
    · obtain ⟨heU, hφe⟩ := he hex
      refine Submodule.mem_sup.2 ⟨u - (φ u / φ e) • e, ⟨U.sub_mem hu (U.smul_mem _ heU), ?_⟩,
        (φ u / φ e) • e, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e), ?_⟩
      · change φ (u - (φ u / φ e) • e) = 0
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hφe, sub_self]
      · abel
    · push Not at hex
      exact Submodule.mem_sup_left ⟨hu, hex u hu⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    by_cases hex : ∃ w ∈ U, φ w ≠ 0
    · exact (he hex).1
    · rw [he0 hex]
      exact U.zero_mem

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

namespace StratumInputs

open Classical in
/-- the deck element carrying the fundamental-domain point `s(x_b)` to the base point `Φ_b(0)` of
a component (`1` if there is none) -/
noncomputable def cmpDeck (b : I.G.Cmp) : I.G.Γ :=
  if h : ∃ γ : I.G.Γ, γ • I.G.sec (I.G.pr (I.G.Φ b 0)) = I.G.Φ b 0 then h.choose else 1

/-- the vector of `V` with harmonic coordinates `(Ψ_B α, z)` at the fundamental-domain point
`s(x)` (the coordinates in which `Cover.relCocycle` is the transport, `transport_harmonic`) -/
noncomputable def harmVec (x : unitAreaLocus A) (α : Fin (I.G.V.N - 2) → ℝ)
    (z : Fin I.G.V.r → ℝ) : Fin I.G.V.dV → ℝ :=
  I.G.V.vec (I.G.bframe (I.G.sec x) *ᵥ α)
    (I.G.hs (I.G.sec x) *ᵥ (I.G.bframe (I.G.sec x) *ᵥ α) + z)

open Classical in
/-- a coefficient vector `u` with `P_k u ∉ span P_{k-1}`: the new direction of the flag at
dimension `k` (`0` if there is none) -/
noncomputable def newDir (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ)
    (k : ℕ) (x : unitAreaLocus A) : Fin k → ℝ :=
  if h : ∃ u : Fin k → ℝ, Pf k x *ᵥ u ∉ LinearMap.range (Pf (k - 1) x).mulVecLin then
    h.choose else 0

/-- **The positive scalar directions** (tex 2466–2482: "`W = span(y, Ê_ℓ, S)` … `W^+ = W + ℝe`
with `e` the positive lift of `Ê_{ℓ+1}/Ê_ℓ`"): the decaying lift of the new flag direction of
`F_{ℓ+1}` at the base point of the component `b` (harmonic coordinates `(P u, κ u)` at `s(x_b)`,
`κ = Cover.relCocycle.lift`), carried to `Φ_b(0)` by the deck matrix and read in the section
coordinates of `b`.  The stage is read at the base point of the component: the planes are
constant on components (Lemma 5.7, tex 2470–2471). -/
noncomputable def stageEpos
    (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ) (ℓ : ℕ)
    (_η : Measure (unitAreaLocus A)) (b : I.G.Cmp) : Fin (I.G.V.dV - 1) → ℝ :=
  I.G.secCoord b (I.G.ρ (I.cmpDeck b) (I.harmVec (I.G.pr (I.G.Φ b 0))
    (Pf (ℓ + 1) (I.G.pr (I.G.Φ b 0)) *ᵥ I.newDir Pf (ℓ + 1) (I.G.pr (I.G.Φ b 0)))
    (I.G.relCocycle.lift (I.G.pr (I.G.Φ b 0)) (Pf (ℓ + 1) (I.G.pr (I.G.Φ b 0))) *ᵥ
      I.newDir Pf (ℓ + 1) (I.G.pr (I.G.Φ b 0)))))

/-- **The positive stage subspaces** `W_ℓ = span(y, Ê_ℓ, S(η))` in section coordinates
(tex 2457–2482): `W_0 = span(y, S(η))` (`Cover.W0`) and `W_{ℓ+1} = W_ℓ + ℝ e_ℓ`. -/
noncomputable def stageWpos (e : ℕ → Measure (unitAreaLocus A) → I.G.Cmp →
      Fin (I.G.V.dV - 1) → ℝ) :
    ℕ → Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)
  | 0, η, b => I.G.W0 (I.relStab η) b
  | ℓ + 1, η, b => stageWpos e ℓ η b ⊔ Submodule.span ℝ {e ℓ η b}

/-- the absolute flag vector of dimension `k` at the base point of the component `b`, carried to
`Φ_b(0)` -/
noncomputable def flagVec
    (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ) (k : ℕ)
    (b : I.G.Cmp) : Fin I.G.V.dV → ℝ :=
  I.G.ρ (I.cmpDeck b) (I.G.V.incl (I.G.bframe (I.G.sec (I.G.pr (I.G.Φ b 0))) *ᵥ
    (Pf k (I.G.pr (I.G.Φ b 0)) *ᵥ I.newDir Pf k (I.G.pr (I.G.Φ b 0)))))

/-- the functional `w ↦ Ω(ι_b w, f_k)` on section coordinates -/
noncomputable def flagForm
    (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ) (k : ℕ)
    (b : I.G.Cmp) : (Fin (I.G.V.dV - 1) → ℝ) →ₗ[ℝ] ℝ :=
  (I.G.V.Ωf.flip (I.flagVec Pf k b)) ∘ₗ I.G.secι b

/-- **The negative stage subspaces** `π⁻¹F_k^⊥ ∩ y^⊥` in section coordinates (tex 2492–2499):
`W_0 = y^⊥` (all of the section coordinates) and `W_{k+1} = W_k ∩ {Ω(·, f_{k+1}) = 0}`, with `f_i`
the flag vectors (`F_k = span(f_1, …, f_k)`). -/
noncomputable def stageWneg
    (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ) :
    ℕ → Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)
  | 0, _, _ => ⊤
  | k + 1, η, b => stageWneg Pf k η b ⊓ LinearMap.ker (I.flagForm Pf (k + 1) b)

open Classical in
/-- **The negative scalar directions** (tex 2492–2499: "`W^+ = W + ℝe`"): a vector of the
previous (larger) negative stage on which `Ω(·, f_k)` does not vanish, if any. -/
noncomputable def stageEneg
    (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ) (k : ℕ)
    (η : Measure (unitAreaLocus A)) (b : I.G.Cmp) : Fin (I.G.V.dV - 1) → ℝ :=
  if h : ∃ w ∈ I.stageWneg Pf (k - 1) η b, I.flagForm Pf k b w ≠ 0 then h.choose else 0

/-- **The rules `W_0`, `W_ℓ ⊂ W_{ℓ+1}` of the stage subspaces** hold for the stage objects built
from any family of frames (the subspace recursions of Section 7.4, tex 2457–2499). -/
theorem stage_spec (Pf : ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ) :
    (∀ η b, I.stageWpos (I.stageEpos Pf) 0 η b = I.G.W0 (I.relStab η) b) ∧
    (∀ ℓ η b, I.stageWpos (I.stageEpos Pf) (ℓ + 1) η b =
      I.stageWpos (I.stageEpos Pf) ℓ η b ⊔ Submodule.span ℝ {I.stageEpos Pf ℓ η b}) ∧
    (∀ η b, I.stageWneg Pf 0 η b = ⊤) ∧
    (∀ k, 1 ≤ k → ∀ η b, I.stageWneg Pf (k - 1) η b =
      I.stageWneg Pf k η b ⊔ Submodule.span ℝ {I.stageEneg Pf k η b}) := by
  refine ⟨fun η b => rfl, fun ℓ η b => rfl, fun η b => rfl, fun k hk η b => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : j + 1 - 1 = j := by omega
  change I.stageWneg Pf (j + 1 - 1) η b = I.stageWneg Pf j η b ⊓
    LinearMap.ker (I.flagForm Pf (j + 1) b) ⊔ Submodule.span ℝ {I.stageEneg Pf (j + 1) η b}
  rw [e]
  refine eq_inf_ker_sup_span _ _ _ (fun hex => ?_) (fun hex => ?_)
  · have hex' : ∃ w ∈ I.stageWneg Pf (j + 1 - 1) η b, I.flagForm Pf (j + 1) b w ≠ 0 := by
      rw [e]; exact hex
    simp only [stageEneg, hex', ↓reduceDIte]
    exact hex'.choose_spec
  · have hex' : ¬ ∃ w ∈ I.stageWneg Pf (j + 1 - 1) η b, I.flagForm Pf (j + 1) b w ≠ 0 := by
      rw [e]; exact hex
    simp only [stageEneg, hex', ↓reduceDIte]

/-- **The canonical frames on `M`** (`relFrame` of the canonical fields `Fl k`, `0` above the
dimension of `B`): the family `Pf` from which the stage objects are built
(`ae_relFlag_stratum`). -/
noncomputable def canonFrames (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k) :
    ∀ k : ℕ, unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin k) ℝ :=
  fun k x => if hk : k ≤ I.G.V.N - 2 then Cover.FlatBundle.relFrame FI k (Fl k hk) x else 0

end StratumInputs

end Stages

end Thm18

end RationalBilliards
