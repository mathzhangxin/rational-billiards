/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.LT05_GoodRows
import RationalBilliards.Sec08_Matching.LT03_Chord

/-!
# The length test of Lemmas 8.8 and 10.2, VI: a good row read on compact chart data

Paper, tex 3501–3535. `GoodRow`: the row `Z = a_{-j} Y` is outside the exceptional set of tex
3501–3505. `exists_goodRow`: the loss `C e^{-cu}`, uniform in `j ≥ R = L u`. `GoodRow.mark`: at
every lift `p = Ψ x` of the row in compact chart data, for every flat frame `E` of its plane `F`
from a compact set of independent frames,
* the length test for the forward operators `fwd G R E p` with the threshold `c_F e^{2(Λ_{k-1}R - D
  u)}`;
* the upper bound of tex 3528–3533 for every covector `c` of the frame with `|c(q_j)| ≤ ζ`. The
  constants `c_F`, `C₂` depend on the compact sets only. The hypotheses are Proposition 6.1, Lemma
  4.2 and Corollary 5.9 as the project proves them; the comparisons of norms are proved from
  `Cover.hodgeG_cont`.
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Thm18.Sat9Len

open Sat9Orth MixedCase Dynamics Moduli FlatGr Cor59Alg Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-! ### Flat frames of the plane of a row -/

section Frames

variable {G : Cover (g := g) (κ := κ) μ} (I : FlatInputs G)

/-- **A flat frame of the plane of a row, in the Hodge frames** (algebra): if the columns of `E`
are a basis of the plane `P ⊂ B_p`, then `E = Ψ_B(p) E_B` and, with the orthonormal frame `Φ` of
the point `[p, P]` of the flat bundle, `O(p) E_B = Φ γ`, `γ` invertible. -/
theorem exists_frame_link {k : ℕ} (hk : k ≤ G.V.N - 2) {p : G.Mt} {P : Gr G.V.N k}
    (hB : G.planeInB (p, P)) {E : Matrix (Fin G.V.N) (Fin k) ℝ}
    (hE : Function.Injective E.mulVec) (hEP : ∀ v, E *ᵥ v ∈ LinearMap.range P.1.mulVecLin) :
    ∃ (EB : Matrix (Fin (G.V.N - 2)) (Fin k) ℝ) (γ : Matrix (Fin k) (Fin k) ℝ),
      E = G.bframe p * EB ∧ γ.det ≠ 0 ∧ orthP I p * EB = oFr (frL I k (p, P)) * γ := by
  -- the frame in the Hodge frame at `p`
  set EB := (G.bframe p).transpose * G.hodgeG p * E with hEB
  have h1 : E = G.bframe p * EB := by
    refine mat_ext_mulVec fun v => ?_
    have hin : G.inB p (E *ᵥ v) := by
      obtain ⟨y, hy⟩ := hEP v
      rw [← hy]; exact hB y
    have h := G.bframe_proj hin
    rw [hEB, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact h.symm
  -- the chosen frame of `P` and `E`
  obtain ⟨c₁, hc₁, e₁⟩ := exists_eq_mul_of_mem (LinearMap.range P.1.mulVecLin)
    (finrank_range_of_isOrthProj P.2.1 P.2.2) (colFrame_injective P.2.1 P.2.2) hE
    (fun v => colFrame_mem P.1 v) hEP
  obtain ⟨c₂, hc₂, e₂⟩ := colFrame_push (G.isUnit_ρabs (dkB I p)) P.2.1 P.2.2
  have hfr : frL I k (p, P) * c₂⁻¹ * c₁ = orthP I p * EB := by
    have e3 : colFrame k (canS I k (p, P)).1 = G.ρabs (dkB I p) * colFrame k P.1 * c₂ := e₂
    have e4 : orthP I p * EB = (G.bframe (secB I (toBase I p))).transpose *
        G.hodgeG (secB I (toBase I p)) * (G.ρabs (dkB I p) * E) := by
      rw [orthP, Matrix.mul_assoc _ (G.bframe p) EB, ← h1]; simp only [Matrix.mul_assoc]
    rw [e4, e₁, frL, e3]
    calc _ = (G.bframe (secB I (toBase I p))).transpose * G.hodgeG (secB I (toBase I p)) *
          (G.ρabs (dkB I p) * colFrame k P.1 * (c₂ * c₂⁻¹)) * c₁ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_nonsing_inv _ hc₂, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  obtain ⟨c₃, hc₃, e₃⟩ := oFr_eq_mul hk ((gramDet_pos_iff _).2 (frL_injective I k hB))
  refine ⟨EB, c₃⁻¹ * (c₂⁻¹ * c₁), h1, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul]
    exact ((isUnit_inv_det hc₃).mul ((isUnit_inv_det hc₂).mul hc₁)).ne_zero
  · rw [← hfr, e₃]
    calc _ = frL I k (p, P) * (c₂⁻¹ * c₁) := by simp only [Matrix.mul_assoc]
      _ = frL I k (p, P) * (c₃ * c₃⁻¹) * (c₂⁻¹ * c₁) := by
          rw [Matrix.mul_nonsing_inv _ hc₃, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- **the constants of the initial normalization on compact chart data** (tex 3545–3546, 813): the
entries of the Hodge form of the flat frames are bounded, its determinant is bounded below -/
theorem exists_threshold (G : Cover (g := g) (κ := κ) μ) {𝒴 : Type*} [PseudoMetricSpace 𝒴] {k : ℕ}
    {K : Set 𝒴} (hK : IsCompact K) {Ψ : 𝒴 → G.Mt} (hΨ : ContinuousOn Ψ K)
    {KE : Set (Fin G.V.N → Fin k → ℝ)} (hKE : IsCompact KE)
    (hinj : ∀ E ∈ KE, Function.Injective (Matrix.of E).mulVec) :
    ∃ cF M : ℝ, 0 < cF ∧ 1 ≤ M ∧ ∀ x ∈ K, ∀ E ∈ KE,
      (∀ γ : Matrix (Fin k) (Fin k) ℝ,
        γ.transpose * γ = (Matrix.of E).transpose * G.hodgeG (Ψ x) * Matrix.of E →
        ∃ C : ℝ, 0 < C ∧ (∀ ψ : Fin k → ℝ, ‖γ.transpose *ᵥ ψ‖ ≤ C * ‖ψ‖) ∧
          cF ≤ γ.det ^ 2 / C ^ 2) ∧
      ∀ i j, |((Matrix.of E).transpose * G.hodgeG (Ψ x) * Matrix.of E) i j| ≤ M := by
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
  have hcpt := hK.prod hKE
  rcases (K ×ˢ KE).eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, 1, one_pos, le_rfl, fun x hx E hE => ?_⟩
    have h1 : (x, E) ∈ K ×ˢ KE := Set.mk_mem_prod hx hE
    rw [h0] at h1
    exact absurd h1 (notMem_empty _)
  -- the determinant is bounded below
  have hdet : ContinuousOn (fun q : 𝒴 × (Fin G.V.N → Fin k → ℝ) =>
      ((Matrix.of q.2).transpose * G.hodgeG (Ψ q.1) * Matrix.of q.2).det) (K ×ˢ KE) :=
    Continuous.comp_continuousOn (g := fun S : Matrix (Fin k) (Fin k) ℝ => S.det)
      continuous_id.matrix_det hS
  have hpos : ∀ q ∈ K ×ˢ KE,
      0 < ((Matrix.of q.2).transpose * G.hodgeG (Ψ q.1) * Matrix.of q.2).det := by
    rintro ⟨x, E⟩ ⟨-, hE⟩
    have h1 : 0 < gramDet (G.hL (Ψ x) * Matrix.of E) :=
      gramDet_mul_left_pos (G.isUnit_hL _) (hinj E hE)
    rwa [gramDet, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (G.hL (Ψ x)),
      ← G.hodgeG_eq, ← Matrix.mul_assoc] at h1
  obtain ⟨q₀, hq₀, hmin⟩ := hcpt.exists_isMinOn hne hdet
  set d₀ := ((Matrix.of q₀.2).transpose * G.hodgeG (Ψ q₀.1) * Matrix.of q₀.2).det with hd₀
  have hd₀0 : 0 < d₀ := hpos q₀ hq₀
  -- the entries are bounded
  have hent : ∀ i j : Fin k, ∃ M, ∀ q ∈ K ×ˢ KE,
      ‖((Matrix.of q.2).transpose * G.hodgeG (Ψ q.1) * Matrix.of q.2) i j‖ ≤ M := fun i j =>
    hcpt.exists_bound_of_continuousOn (Continuous.comp_continuousOn
      (g := fun S : Matrix (Fin k) (Fin k) ℝ => S i j)
      ((continuous_apply j).comp (continuous_apply i)) hS)
  choose Mb hMb using hent
  set M := 1 + ∑ i, ∑ j, |Mb i j| with hM
  have hM1 : 1 ≤ M := by
    rw [hM]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      abs_nonneg _)
  have hMe : ∀ x ∈ K, ∀ E ∈ KE, ∀ i j,
      |((Matrix.of E).transpose * G.hodgeG (Ψ x) * Matrix.of E) i j| ≤ M := by
    intro x hx E hE i j
    have h1 := hMb i j (x, E) ⟨hx, hE⟩
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ((le_abs_self _).trans ?_)
    have h2 : |Mb i j| ≤ ∑ j, |Mb i j| :=
      Finset.single_le_sum (f := fun j => |Mb i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h3 : ∑ j, |Mb i j| ≤ ∑ i, ∑ j, |Mb i j| :=
      Finset.single_le_sum (f := fun i => ∑ j, |Mb i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    rw [hM]; linarith
  set C := (k : ℝ) * M + 1 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨d₀ / C ^ 2, M, by positivity, hM1, fun x hx E hE =>
    ⟨fun γ hγ => ⟨C, hC0, fun ψ => ?_, ?_⟩, hMe x hx E hE⟩⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have hγe : ∀ i, |γ i j| ≤ M := fun i => by
      have h1 : γ i j * γ i j ≤ M := by
        have h2 := (le_abs_self _).trans (hMe x hx E hE j j)
        rw [← hγ, Matrix.mul_apply] at h2
        refine le_trans ?_ h2
        exact Finset.single_le_sum (f := fun a => γ.transpose j a * γ a j)
          (fun a _ => mul_self_nonneg (γ a j)) (Finset.mem_univ i)
      refine abs_le_of_sq_le_sq ?_ (by linarith)
      nlinarith
    rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    calc |∑ i, γ.transpose j i * ψ i| ≤ ∑ i, |γ.transpose j i * ψ i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, M * ‖ψ‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hγe i) (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm ψ i)
            (abs_nonneg _) (by linarith)
      _ = (k : ℝ) * M * ‖ψ‖ := by simp [mul_assoc]
      _ ≤ C * ‖ψ‖ := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (norm_nonneg _)
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : d₀ ≤ ((Matrix.of E).transpose * G.hodgeG (Ψ x) * Matrix.of E).det :=
      isMinOn_iff.1 hmin (x, E) (Set.mk_mem_prod hx hE)
    rw [← hγ, Matrix.det_mul, Matrix.det_transpose] at h1
    rw [sq]; exact h1

/-- **The upper bound without the auxiliary covector `ω`**: the representative `q_j` has quotient
length one, so Hodge length `≥ 1`; on compact frames this bounds its coordinates below, and the
covector `q/|q|²` serves as `ω` in `upper_at_witness`. -/
theorem upper_at_row (G : Cover (g := g) (κ := κ) μ) {l : ℕ} {R : ℝ} {p : G.Mt}
    {E : Matrix (Fin G.V.N) (Fin (l + 2)) ℝ}
    {EB : Matrix (Fin (G.V.N - 2)) (Fin (l + 2)) ℝ} (hEB : E = G.bframe p * EB)
    (q c : Fin (l + 2) → ℝ) (hq1 : 1 ≤ eucl (EB *ᵥ q))
    {M Cf Cc ζ ε Λ₁ Λ₂ lam₁ lam : ℝ} (hM : 1 ≤ M)
    (hent : ∀ i j, |(E.transpose * G.hodgeG p * E) i j| ≤ M)
    (hE : ∀ H : Matrix (Fin (l + 2)) (Fin l) ℝ, H.transpose * H = 1 → gramDet (EB * H) ≤ Cf)
    (hW : ∀ ω : Fin (l + 2) → ℝ, eucl ω ≤ ((l + 2 : ℕ) : ℝ) * M →
      Real.sqrt (hypVolSq EB ω) ≤ Cf) (hCc : eucl c ≤ Cc)
    (hζ : |c ⬝ᵥ q| ≤ ζ) (hζ1 : ζ ≤ 1) (hΛ : Λ₁ = Λ₂ + lam₁)
    (hq : eucl (G.trB (SL2.aSL R) p *ᵥ (EB *ᵥ q)) ≤ Real.exp ((lam + ε) * R))
    (h1 : extNormSq (l + 1) (G.trB (SL2.aSL R) p) ≤ Real.exp ((Λ₁ + ε) * R) ^ 2)
    (h2 : extNormSq l (G.trB (SL2.aSL R) p) ≤ Real.exp ((Λ₂ + ε) * R) ^ 2) :
    Real.sqrt (hypVolSq (fwd G R E p 0) c) ≤
      (Cf + (Cc + ((l + 2 : ℕ) : ℝ) * M) * (((l + 2 : ℕ) : ℝ) * M) * (Real.sqrt Cf * 1)) *
        Real.exp (Λ₁ * R) *
        (ζ * Real.exp (ε * R) + Real.exp (-((lam₁ - lam - 2 * ε) * R))) := by
  set n : ℝ := ((l + 2 : ℕ) : ℝ) with hn
  have hn1 : 1 ≤ n := by rw [hn]; push_cast; have : (0 : ℝ) ≤ l := Nat.cast_nonneg _; linarith
  -- `|E_B q|² ≤ n² M |q|²`
  have hgr : EB.transpose * EB = E.transpose * G.hodgeG p * E := by
    rw [hEB, Matrix.transpose_mul]
    calc EB.transpose * EB = EB.transpose * ((G.bframe p).transpose * G.hodgeG p *
          G.bframe p) * EB := by rw [G.bframe_orth, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hqe : ∀ i, |q i| ≤ eucl q := fun i => by
    refine abs_le_of_sq_le_sq ?_ (eucl_nonneg _)
    rw [eucl_sq, sq]
    exact Finset.single_le_sum (f := fun a => q a * q a) (fun a _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have hq0 := eucl_nonneg q
  have hb : (EB *ᵥ q) ⬝ᵥ (EB *ᵥ q) ≤ n * n * M * eucl q ^ 2 := by
    rw [← FlatGr.dot_mulVec_gram, hgr, dotProduct]
    calc ∑ i, q i * ((E.transpose * G.hodgeG p * E) *ᵥ q) i
        ≤ ∑ _i : Fin (l + 2), eucl q * (n * (M * eucl q)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h3 : |((E.transpose * G.hodgeG p * E) *ᵥ q) i| ≤ n * (M * eucl q) := by
            rw [Matrix.mulVec, dotProduct]
            calc _ ≤ ∑ j, |(E.transpose * G.hodgeG p * E) i j * q j| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j : Fin (l + 2), M * eucl q := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [abs_mul]
                  exact mul_le_mul (hent i j) (hqe j) (abs_nonneg _) (by linarith)
              _ = n * (M * eucl q) := by rw [hn]; simp
          calc _ ≤ |q i * ((E.transpose * G.hodgeG p * E) *ᵥ q) i| := le_abs_self _
            _ = |q i| * |((E.transpose * G.hodgeG p * E) *ᵥ q) i| := abs_mul _ _
            _ ≤ _ := mul_le_mul (hqe i) h3 (abs_nonneg _) hq0
      _ = n * n * M * eucl q ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hn]; ring
  have hqn : 1 ≤ (n * M) * eucl q := by
    have h4 : (1 : ℝ) ≤ (EB *ᵥ q) ⬝ᵥ (EB *ᵥ q) := by
      rw [← eucl_sq]; nlinarith [eucl_nonneg (EB *ᵥ q)]
    have h5 : (1 : ℝ) ≤ (n * M * eucl q) ^ 2 := by
      refine h4.trans (hb.trans ?_)
      have : n * n * M * eucl q ^ 2 ≤ n * n * M * M * eucl q ^ 2 := by
        have h6 : 0 ≤ n * n * M * eucl q ^ 2 := by positivity
        nlinarith
      calc _ ≤ _ := this
        _ = _ := by ring
    by_contra hcon
    push Not at hcon
    have h7 : 0 ≤ n * M * eucl q := by positivity
    nlinarith
  have hq00 : 0 < eucl q := by
    rcases hq0.eq_or_lt with h | h
    · rw [← h, mul_zero] at hqn; linarith
    · exact h
  -- the covector `ω = q / |q|²`
  set ω : Fin (l + 2) → ℝ := (eucl q ^ 2)⁻¹ • q with hω
  have hωq : |ω ⬝ᵥ q| = 1 := by
    rw [hω, smul_dotProduct, ← eucl_sq, smul_eq_mul, inv_mul_cancel₀ (by positivity), abs_one]
  have hωn : eucl ω ≤ n * M := by
    rw [hω, eucl_smul, abs_of_pos (by positivity)]
    have : (eucl q ^ 2)⁻¹ * eucl q = (eucl q)⁻¹ := by field_simp
    rw [this, inv_le_iff_one_le_mul₀ hq00]
    exact hqn
  exact upper_at_witness G hEB q ω c hωq hE (hW ω hωn) hωn hCc hζ hζ1 hΛ zero_le_one
    (by rw [one_mul]; exact hq) h1 h2

end Frames

/-! ### Good rows -/

section Good

variable {𝔐 : SurfaceModel g κ A} (SI : StratumInputs 𝔐 μ) (FI : FlatInputs SI.G)

/-- **A good centre** (tex 3501–3505): the row `Z = a_{-j} Y`, `Y = ω`, with the plane `a_{-j}
F_k(Y)` and the representative `q_j` (`qRep`), at time `R`, `k = r + 1`: the length test with
threshold `e^{2(Λ_{k-1}R - v)}` and length `δ` for all pencils, the exterior bounds in degrees
`k-1`, `k-2`, the prefix bound; and the two facts `|q_j| ≥ 1` (quotient length one) and `q_j ∈ F`.
-/
structure GoodRow {r : ℕ} (Fg : FlatBundle FI 0 → bSub FI r)
    (Fk : FlatBundle FI 0 → bSub FI (r + 1)) (w : FlatBundle FI 0 → Fin (SI.G.V.N - 2) → ℝ)
    (j : ℕ) (R v ε δ : ℝ) (ω : FlatBundle FI 0) : Prop where
  test : LenTest (fun s => cocB FI (SL2.aSL R * SL2.uSL s) (SL2.aSL (-(j : ℝ)) • ω) *
    oFr (frS FI (r + 1) (SL2.aSL (-(j : ℝ)) • (Fk ω).1))) (Real.exp (2 * (SI.Λ r * R - v))) δ
  ext1 : extNormSq r (cocB FI (SL2.aSL R) (SL2.aSL (-(j : ℝ)) • ω)) ≤
    Real.exp ((SI.Λ r + ε) * R) ^ 2
  ext2 : extNormSq (r - 1) (cocB FI (SL2.aSL R) (SL2.aSL (-(j : ℝ)) • ω)) ≤
    Real.exp ((SI.Λ (r - 1) + ε) * R) ^ 2
  pre : eucl (cocB FI (SL2.aSL R) (SL2.aSL (-(j : ℝ)) • ω) *ᵥ qRep SI FI Fg w j ω) ≤
    Real.exp ((SI.Λ (r + 1) - SI.Λ r + ε) * R)
  one_le : 1 ≤ eucl (qRep SI FI Fg w j ω)
  mem : ∃ t, frS FI (r + 1) (SL2.aSL (-(j : ℝ)) • (Fk ω).1) *ᵥ t = qRep SI FI Fg w j ω

/-- **The good centres have co-mass `O(e^{-cu})`, uniformly in `j ≥ R = L u`** (tex 3503–3505);
`exists_good_row` with the two facts on `q_j`, which hold almost surely -/
theorem exists_goodRow [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
    (hF : ∀ a, IsRegularHeight a.1 (F a)) (a₀ : 𝔐.excludedLoci x₀)
    (O : ∀ b, 2 * b ≤ SI.G.V.N - 2 → OseledetsInput SI b)
    (Cb : 𝔐.excludedLoci x₀ → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) (ρ : Measure (FlatBundle FI 0))
    [IsProbabilityMeasure ρ] (hρ : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ)
    (hH : ∀ (s : ℕ) (a : 𝔐.excludedLoci x₀),
      ∫⁻ x, F a (proj FI 0 x) ∂(ρ.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a)
    {r : ℕ} (hr : 0 < r) (hr1 : r + 1 ≤ SI.G.V.N - 2)
    (hgap : SI.Λ (r - 1) + SI.Λ (r + 1) < 2 * SI.Λ r)
    {Fg : FlatBundle FI 0 → bSub FI r} (hFg : Measurable Fg) (hπFg : ∀ ω, piB FI r (Fg ω).1 = ω)
    (hFgU : ∀ t : ℝ, (ρ.map Fg).map (fun z => SL2.uSL t • z) = ρ.map Fg)
    {Fk : FlatBundle FI 0 → bSub FI (r + 1)} (hFk : Measurable Fk)
    (hπFk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω)
    (hFkU : ∀ t : ℝ, (ρ.map Fk).map (fun z => SL2.uSL t • z) = ρ.map Fk)
    {w : FlatBundle FI 0 → Fin (SI.G.V.N - 2) → ℝ} (hwm : Measurable w)
    (hw0 : ∀ ω, (frS FI r (Fg ω).1).transpose *ᵥ w ω = 0)
    (hwF : ∀ᵐ ω ∂ρ, ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (frS FI r (Fg ω).1) (w ω) = frS FI (r + 1) (Fk ω).1 * E)
    {Dl : ℝ} (hD1 : SI.Λ 1 - (SI.Λ (r + 1) - SI.Λ r) < Dl) (hD2 : Dl < 2) (L : ℕ) (hL : 2 ≤ L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ u j : ℕ, L * u ≤ j →
      ∃ Bad : Set (FlatBundle FI 0), ρ Bad ≤ ENNReal.ofReal (C * Real.exp (-c * u)) ∧
        ∀ ω, ω ∉ Bad → GoodRow SI FI Fg Fk w j ((L * u : ℕ) : ℝ) (Dl * u) ε
          (C * Real.exp (-c * u)) ω := by
  obtain ⟨C, c, hc, H⟩ := exists_good_row SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ O
    Cb hCb ρ hρ hH hr hr1 hgap hFg hπFg hFgU hFk hπFk hFkU hwm hw0 hwF hD1 hD2 L hL hε
  refine ⟨C, c, hc, fun u j hj => ?_⟩
  obtain ⟨Bad, hB, hgood⟩ := H u j hj
  set N := {ω : FlatBundle FI 0 | ¬ ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
      snocCol (frS FI r (Fg ω).1) (w ω) = frS FI (r + 1) (Fk ω).1 * E} with hN
  have hN0 : ρ N = 0 := hwF
  refine ⟨Bad ∪ N, ?_, fun ω hω => ?_⟩
  · refine (measure_union_le _ _).trans ?_
    rw [hN0, add_zero]; exact hB
  · rw [mem_union, not_or] at hω
    obtain ⟨h1, h2, h3, h4⟩ := hgood ω hω.1
    have hωF : ∃ E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, IsUnit E.det ∧
        snocCol (frS FI r (Fg ω).1) (w ω) = frS FI (r + 1) (Fk ω).1 * E := by
      by_contra hcon; exact hω.2 hcon
    have hD := DqΩ_pos FI hωF j
    refine ⟨h1, h2, h3, h4, ?_, ?_⟩
    · rw [qRep, eucl_smul, abs_of_pos (inv_pos.2 hD), inv_mul_eq_div, one_le_div hD]
      obtain ⟨E, hE, he⟩ := hωF
      have hpos : 0 < gramDet (Abw FI j ω * frS FI r (Fg ω).1) := gramDet_Abw_pos FI j ω (Fg ω)
      exact Dq_le_eucl (A := fun m => Abw FI m ω) (P := frS FI r (Fg ω).1) (w := w ω) hpos
    · obtain ⟨E, hE, he⟩ := hωF
      obtain ⟨c', hc', e'⟩ := frS_smul_bSub FI (SL2.aSL (-(j : ℝ))) (Fk ω)
      have e1 : w ω = frS FI (r + 1) (Fk ω).1 *ᵥ (fun i => E i (Fin.last r)) := by
        funext i
        have h := congrFun (congrFun he i) (Fin.last r)
        rw [snocCol_last, Matrix.mul_apply] at h
        exact h
      have e2 : frS FI (r + 1) (SL2.aSL (-(j : ℝ)) • (Fk ω).1) =
          Abw FI j ω * frS FI (r + 1) (Fk ω).1 * c' := by
        have h := e'
        rw [hπFk] at h
        exact h
      refine ⟨(DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w j ω)⁻¹ •
        (c'⁻¹ *ᵥ (fun i => E i (Fin.last r))), ?_⟩
      rw [Matrix.mulVec_smul, qRep, e2]
      congr 1
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc _ c', Matrix.mul_nonsing_inv _ hc',
        Matrix.mul_one, ← Matrix.mulVec_mulVec, ← e1]

/-- **A good row on compact chart data** (tex 3501–3535). `Ψ` a chart, continuous on the compact
set `K`; `KE` a compact set of independent flat frames. There are constants `c_F > 0`, `C₂ ≥ 0`,
depending on these sets and on the bound `C_c` of the covectors only, such that for a good row `ω`
(any `j, R, v, ε, δ`), any lift `p = Ψ x` of the row, any flat frame `E ∈ KE` of its plane: (i) the
length test for `fwd G R E p` holds with the threshold `c_F e^{2(Λ_{k-1}R - v)}`; (ii) with `q` the
coordinates of `q_j` in `E` (`ρ(γ_p) E q = Ψ_B(σ) q_j`), for every covector `c` with `|c| ≤ C_c`
and residual `|c(q_j)| ≤ ζ ≤ 1`, the upper bound of tex 3528–3533, `k = l + 2`. -/
theorem GoodRow.mark {𝒴 : Type*} [PseudoMetricSpace 𝒴] {l : ℕ} (hl : l + 2 ≤ SI.G.V.N - 2)
    {K : Set 𝒴} (hK : IsCompact K) {Ψ : 𝒴 → SI.G.Mt} (hΨ : ContinuousOn Ψ K)
    {KE : Set (Fin SI.G.V.N → Fin (l + 2) → ℝ)} (hKE : IsCompact KE)
    (hinj : ∀ E ∈ KE, Function.Injective (Matrix.of E).mulVec) {Cc : ℝ} (hCc : 0 ≤ Cc) :
    ∃ cF C₂ : ℝ, 0 < cF ∧ 0 ≤ C₂ ∧ ∀ {Fg : FlatBundle FI 0 → bSub FI (l + 1)}
      {Fk : FlatBundle FI 0 → bSub FI (l + 1 + 1)} {w : FlatBundle FI 0 → Fin (SI.G.V.N - 2) → ℝ}
      {j : ℕ} {R v ε δ : ℝ} {ω : FlatBundle FI 0}, GoodRow SI FI Fg Fk w j R v ε δ ω →
      ∀ x ∈ K, ∀ E ∈ KE, ∀ P : Gr SI.G.V.N (l + 2), SI.G.planeInB (Ψ x, P) →
      Cover.FlatBundle.mk FI (l + 2) (Ψ x, P) = SL2.aSL (-(j : ℝ)) • (Fk ω).1 → toBase FI (Ψ x) =
        SL2.aSL (-(j : ℝ)) • ω →
      (∀ t, (Matrix.of E : Matrix (Fin SI.G.V.N) (Fin (l + 2)) ℝ) *ᵥ t ∈
        LinearMap.range P.1.mulVecLin) →
      LenTest (fwd SI.G R (Matrix.of E) (Ψ x)) (cF * Real.exp (2 * (SI.Λ (l + 1) * R - v))) δ ∧
      ∃ q : Fin (l + 2) → ℝ,
        SI.G.ρabs (dkB FI (Ψ x)) *ᵥ (Matrix.of E *ᵥ q) =
          SI.G.bframe (secB FI (toBase FI (Ψ x))) *ᵥ qRep SI FI Fg w j ω ∧
        ∀ (c : Fin (l + 2) → ℝ) (ζ : ℝ), eucl c ≤ Cc → |c ⬝ᵥ q| ≤ ζ → ζ ≤ 1 →
          Real.sqrt (hypVolSq (fwd SI.G R (Matrix.of E) (Ψ x) 0) c) ≤
            C₂ * Real.exp (SI.Λ (l + 1) * R) * (ζ * Real.exp (ε * R) +
              Real.exp (-(((SI.Λ (l + 1) - SI.Λ l) - (SI.Λ (l + 2) - SI.Λ (l + 1)) - 2 * ε) *
                R))) := by
  obtain ⟨cF, M, hcF, hM, hthr⟩ := exists_threshold SI.G hK hΨ hKE hinj
  obtain ⟨Cf, hCf, hfb⟩ := exists_frame_bounds SI.G hK hΨ hKE l (((l + 2 : ℕ) : ℝ) * M)
  refine ⟨cF, Cf + (Cc + ((l + 2 : ℕ) : ℝ) * M) * (((l + 2 : ℕ) : ℝ) * M) * (Real.sqrt Cf * 1),
    hcF, by positivity, ?_⟩
  intro Fg Fk w j R v ε δ ω H x hx E hE P hB hmk hbase hEP
  obtain ⟨EB, γ, hEB, hγdet, hγ⟩ := exists_frame_link FI hl hB (hinj E hE) hEP
  set Φ := oFr (frL FI (l + 2) (Ψ x, P)) with hΦ
  have hΦ1 : Φ.transpose * Φ = 1 := oFr_orth hl _
  have hfrS : frS FI (l + 2) (SL2.aSL (-(j : ℝ)) • (Fk ω).1) = frL FI (l + 2) (Ψ x, P) := by
    rw [← hmk]; rfl
  obtain ⟨hγC, hent⟩ := hthr x hx E hE
  obtain ⟨C, hC0, hC, hcF'⟩ := hγC γ (gram_of_orthP FI hEB hγ hΦ1)
  constructor
  · have htest := H.test
    rw [hfrS, ← hbase] at htest
    refine (lenTest_fwd FI hEB hγ hγdet hC0 hC htest).of_imp fun v' w' _ s _ hlt => ?_
    refine hlt.trans_le ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hcF' (Real.exp_pos _).le
  · -- the coordinates of `q_j`
    obtain ⟨t, ht⟩ := H.mem
    rw [hfrS] at ht
    have hfpos : 0 < gramDet (frL FI (l + 2) (Ψ x, P)) :=
      (gramDet_pos_iff _).2 (frL_injective FI (l + 2) hB)
    obtain ⟨c₃, hc₃, e₃⟩ := oFr_eq_mul hl hfpos
    have hγu : IsUnit γ.det := hγdet.isUnit
    set q : Fin (l + 2) → ℝ := γ⁻¹ *ᵥ (c₃⁻¹ *ᵥ t) with hq
    have hOq : orthP FI (Ψ x) *ᵥ (EB *ᵥ q) = qRep SI FI Fg w j ω := by
      rw [← ht, Matrix.mulVec_mulVec, hγ, hq, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hγu, Matrix.mul_one, Matrix.mulVec_mulVec, hΦ, e₃,
        Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hc₃, Matrix.mul_one]
    refine ⟨q, ?_, fun c ζ hc hζ hζ1 => ?_⟩
    · rw [← hOq, Matrix.mulVec_mulVec (M := SI.G.bframe (secB FI (toBase FI (Ψ x)))),
        bframe_mul_orthP, ← Matrix.mulVec_mulVec, hEB, Matrix.mulVec_mulVec (N := EB)]
    · obtain ⟨hf1, hf2⟩ := hfb x hx E hE EB hEB
      have hq1 : 1 ≤ eucl (EB *ᵥ q) := by
        have h1 := H.one_le
        rw [← hOq] at h1
        have e4 : eucl (orthP FI (Ψ x) *ᵥ (EB *ᵥ q)) = eucl (EB *ᵥ q) := by
          unfold eucl
          rw [← FlatGr.dot_mulVec_gram (orthP FI (Ψ x)), orthP_orth, Matrix.one_mulVec]
        rwa [e4] at h1
      refine upper_at_row SI.G (Λ₂ := SI.Λ l) (lam₁ := SI.Λ (l + 1) - SI.Λ l)
        (lam := SI.Λ (l + 2) - SI.Λ (l + 1)) hEB q c hq1 hM hent hf1 hf2 hc hζ hζ1 (by ring)
        ?_ ?_ ?_
      · rw [eucl_trB FI, hOq, hbase]; exact H.pre
      · rw [extNormSq_trB FI, hbase]; exact H.ext1
      · rw [extNormSq_trB FI, hbase]; exact H.ext2

end Good

end Thm18.Sat9Len
end RationalBilliards
