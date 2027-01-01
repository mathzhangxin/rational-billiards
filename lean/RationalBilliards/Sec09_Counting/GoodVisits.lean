/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.StageGoodBlocks
import RationalBilliards.Sec08_Matching.JointTests

/-!
# The good visits of a stage and Lemma 9.6 through success

Lemma 9.6 with its hypotheses taken from the graph tests of a successful partner (`NearTestsG`, tex
3835–3860), the good visits of a stage (`Gb7`), and their full measure (`stageMeas_goodAt_compl`).
-/
open MeasureTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace StageDiscV7

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3

section Core

variable {d k : ℕ}

/-- the graph matrix `H = G (FᵀF)⁻¹ Fᵀ` of an increment `G` given in the frame `F` -/
noncomputable def graphMat (F Gi : Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Gi * ((F.transpose * F)⁻¹ * F.transpose)

lemma graphMat_mulVec {F : Matrix (Fin d) (Fin k) ℝ} (Gi : Matrix (Fin d) (Fin k) ℝ)
    (hF : IsUnit (F.transpose * F).det) (c : Fin k → ℝ) :
    graphMat F Gi *ᵥ (F *ᵥ c) = Gi *ᵥ c := by
  rw [graphMat, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hF, Matrix.mul_one]

lemma eucl_le_of_nsq {u v : Fin d → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : nsq u ≤ c ^ 2 * nsq v) :
    eucl u ≤ c * eucl v := by
  have h1 : eucl u = Real.sqrt (nsq u) := rfl
  have h2 : eucl v = Real.sqrt (nsq v) := rfl
  rw [h1, h2, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact Real.sqrt_le_sqrt h

lemma eucl_smul7 (c : ℝ) (v : Fin d → ℝ) : eucl (c • v) = |c| * eucl v := by
  rw [eucl_eq_norm, eucl_eq_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

end Core

section Generic

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- **The inputs of Lemma 9.6 through the graph tests** (generic skeleton form).  Parameters: the
frame `Fr` of the source plane `E_ω` (`x = Fr c`), the graph increment `Gi` of a partner plane
over `E_ω` in this frame, the coordinates `cx` of the source first row, the pairing matrix `J`
(`Ω(u, v) = u ⬝ J v`) and the test scale `ρs = c D_j + c_r e^{-j}` of the source.  Fields (all at
retained candidates and their successful partners):
* `Lz, hLz, hz, hlip` (G/D, as in `NearPinned`): smooth coordinates and the message records the
  cell of the next plane;
* `hJ` (G): "the symplectic pairing preserved on the absolute projection" (tex 3837);
* `c₁, hnext` (G): "the next row bounded" (tex 3838);
* `Cx, hx` (G): "Current row membership gives the radius bound in the whole patch" (tex 3795);
* `CH, hH` (G): `‖H_*‖ ≪ r_*` ("suppose that `‖H_*‖ ≪ r_*`", tex 3841; (eq:h0): "`‖Δ‖ ≪ c_r d +
  cD_j`");
* `Cm, hmain` (G): the main term for the transported increment at the source row: "By the
  inverse dual action on `G^⊥/P`, `dist(A w, A P) ≪ cD_j/a` … Thus the main term is
  `O(cD_{j+h})`" and "As `A` fixes `K`, the full gap is `O(e^{-h} t_*)`" (tex 3875–3894);
* `Cnx, hnx` (G): "the next width is at least a compact constant times `e^{-2h}` times the old
  one, so the error fits" (tex 3882–3883);
* `hlate` (D): "Take `e^{2h} r_*` sufficiently small, by using late visits" (tex 3845–3846);
* `hRn` (D): the radius of the successor cells, fixed by the compact constants. -/
structure NearTestsG (S : Skeleton K p₀) {h : ℕ} (G : ChartGrid S h) (Rn : ℝ)
    (Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)) (Ppl : S.Pt → Submodule ℝ (Fin K.d → ℝ))
    (zc : Submodule ℝ (Fin K.d → ℝ) → Fin G.n → ℝ) (Sc : ℕ → ℕ → S.X → Set S.Pt) {k : ℕ}
    (Fr : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin k) ℝ)
    (Gi : ℕ → ℕ → S.X → S.Pt → Matrix (Fin K.d) (Fin k) ℝ)
    (cx : ℕ → ℕ → S.X → Fin k → ℝ) (J : Matrix (Fin K.d) (Fin K.d) ℝ)
    (ρs : ℕ → ℕ → S.X → ℝ) where
  Lz : ℝ
  hLz : 0 ≤ Lz
  hz : ∀ N j ω, ω ∈ S.Ret N j ∩ S.Ret N (j + h) → ∀ i,
    |G.z (S.msgOf (S.out N j (j + h) ω)) i -
      zc ((Epl N j ω).map (S.A (S.out N j (j + h) ω)).mulVecLin) i| ≤
        G.r (G.key (S.msgOf (S.out N j (j + h) ω)))
  hJ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
    (S.A (S.out N j (j + h) ω)).transpose * J * S.A (S.out N j (j + h) ω) = J
  c₁ : ℝ
  hc₁ : 0 ≤ c₁
  hnext : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ v₁ : Fin K.d → ℝ,
    |v₁ ⬝ᵥ J *ᵥ (Real.exp h • (S.A (S.out N j (j + h) ω) *ᵥ S.y N j ω))| ≤ c₁ * eucl v₁
  Cx : ℝ
  hCx : 0 ≤ Cx
  hx : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → eucl (Fr N j ω *ᵥ cx N j ω) ≤ Cx
  CH : ℝ
  hCH : 0 ≤ CH
  hH : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω, ∀ c,
    eucl (Gi N j ω a *ᵥ c) ≤ CH * ρs N j ω * eucl (Fr N j ω *ᵥ c)
  Cm : ℝ
  hmain : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω,
    Real.exp (-(h : ℝ)) * c₁ * distTo ((Epl N j ω).map (S.A (S.out N j (j + h) ω)).mulVecLin)
      (S.A (S.out N j (j + h) ω) *ᵥ (Gi N j ω a *ᵥ cx N j ω)) ≤
      Cm * G.r (G.key (S.msgOf (S.out N j (j + h) ω)))
  Cnx : ℝ
  hCnx : 0 ≤ Cnx
  hnx : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
    ρs N j ω ≤ Cnx * Real.exp (2 * h) * G.r (G.key (S.msgOf (S.out N j (j + h) ω)))
  hlip : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω, ∀ δ' : ℝ,
    (∀ x ∈ (Ppl a).map (S.A (S.out N j (j + h) ω)).mulVecLin,
      distTo ((Epl N j ω).map (S.A (S.out N j (j + h) ω)).mulVecLin) x ≤ δ' * eucl x) →
    ∀ i, |zc ((Epl N j ω).map (S.A (S.out N j (j + h) ω)).mulVecLin) i -
      zc ((Ppl a).map (S.A (S.out N j (j + h) ω)).mulVecLin) i| ≤ Lz * δ'
  hlate : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
    K.C ^ 2 * Real.exp (2 * h) * CH * ρs N j ω ≤ 1 / 2
  hRn : Lz * (2 * (Cm + c₁ * K.C * Cx * Cnx + K.C ^ 2 * Cnx)) ≤ Rn

/-- the forward chart norm `‖A‖ ≤ C e^h` from the grid (`hup`) -/
lemma grid_eucl_A_le {S : Skeleton K p₀} {h : ℕ} (G : ChartGrid S h) {N j : ℕ} {ω : S.X}
    (hω : ω ∈ S.Ret N j ∩ S.Ret N (j + h)) (v : Fin K.d → ℝ) :
    eucl (S.A (S.out N j (j + h) ω) *ᵥ v) ≤ K.C * Real.exp h * eucl v := by
  have h1 := eucl_le_of_nsq (mul_nonneg K.hC (Real.exp_pos _).le) (G.hup N j ω hω v)
  rw [Matrix.smul_mulVec, eucl_smul7, abs_of_pos (Real.exp_pos _)] at h1
  have e2 : K.C * Real.exp (2 * h) = Real.exp h * (K.C * Real.exp h) := by
    rw [show (2 : ℝ) * h = h + h by ring, Real.exp_add]; ring
  rw [e2, mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 (Real.exp_pos _)

/-- the inverse chart norm `‖A⁻¹‖ ≤ C e^h` from the grid (`hinv` with `l = h`) -/
lemma grid_eucl_le_A {S : Skeleton K p₀} {h : ℕ} (G : ChartGrid S h) {N j : ℕ} {ω : S.X}
    (hω : ω ∈ S.Ret N j ∩ S.Ret N (j + h)) (v : Fin K.d → ℝ) :
    eucl v ≤ K.C * Real.exp h * eucl (S.A (S.out N j (j + h) ω) *ᵥ v) := by
  have h1 := eucl_le_of_nsq K.hC (G.hinv N j h ω le_rfl hω v)
  rw [Matrix.smul_mulVec, eucl_smul7, abs_of_pos (Real.exp_pos _)] at h1
  linarith

/-- **Lemma 9.6 through success, derived** (`h96` of `NearPinned` from the graph tests): at a
retained candidate `ω` and a partner `a` of the success set, the test conclusion `htest` (the
increment is within `τ ρ_s` of the rank-one map `v ↦ Ω(v, y) w`) and the source identity
`Ω(x, y) = 1` (`hsec`) give the hypotheses of `dist_transport_le` with `δ = τ ρ_s`, the graph map
`graphMat`, the chart norms `C e^h` of the grid, and the scale relation from the pinned tolerance
`τ ≤ e^{-10h}` ("`η_* ≪ e^{-10h}`", tex 3874) and the inputs of `NearTestsG`.  Hypotheses of the
conversion (proved on the stratum): `hE` (D: `E_ω` is spanned by the frame), `hFi` (the frame is
injective), `hP` (the partner plane is the graph of `Gi` over `E_ω`), `htest`, `hsec`, `hτ`,
`hρ`. -/
noncomputable def NearTestsG.toNearPinned {S : Skeleton K p₀} {h : ℕ} {G : ChartGrid S h} {Rn : ℝ}
    {Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)} {Ppl : S.Pt → Submodule ℝ (Fin K.d → ℝ)}
    {zc : Submodule ℝ (Fin K.d → ℝ) → Fin G.n → ℝ} {Sc : ℕ → ℕ → S.X → Set S.Pt} {k : ℕ}
    {Fr : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin k) ℝ}
    {Gi : ℕ → ℕ → S.X → S.Pt → Matrix (Fin K.d) (Fin k) ℝ}
    {cx : ℕ → ℕ → S.X → Fin k → ℝ} {J : Matrix (Fin K.d) (Fin K.d) ℝ} {ρs : ℕ → ℕ → S.X → ℝ}
    (Nt : NearTestsG S G Rn Epl Ppl zc Sc Fr Gi cx J ρs) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ Real.exp (-(10 * (h : ℝ))))
    (hρ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → 0 ≤ ρs N j ω)
    (hE : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
      ∀ v, v ∈ Epl N j ω ↔ ∃ c, v = Fr N j ω *ᵥ c)
    (hFi : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
      IsUnit ((Fr N j ω).transpose * Fr N j ω).det)
    (hP : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω,
      ∀ x ∈ Ppl a, ∃ c, x = Fr N j ω *ᵥ c + Gi N j ω a *ᵥ c)
    (htest : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω,
      ∃ w : Fin K.d → ℝ, ∀ c, eucl (Gi N j ω a *ᵥ c -
        ((Fr N j ω *ᵥ c) ⬝ᵥ J *ᵥ S.y N j ω) • w) ≤ τ * ρs N j ω * eucl (Fr N j ω *ᵥ c))
    (hsec : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
      (Fr N j ω *ᵥ cx N j ω) ⬝ᵥ J *ᵥ S.y N j ω = 1) :
    NearPinned S G Rn Epl Ppl zc Sc where
  Lz := Nt.Lz
  hz := Nt.hz
  h96 := by
    intro N ζ j m
    refine Filter.Eventually.of_forall fun a ω hω ha => ?_
    have h1 : ω ∈ S.Ret N j := hω.1.1.2
    have h2 : ω ∈ S.Ret N (j + h) := hω.1.2
    have h12 : ω ∈ S.Ret N j ∩ S.Ret N (j + h) := ⟨h1, h2⟩
    obtain ⟨w, hw⟩ := htest N j ω h1 h2 a ha
    set A := S.A (S.out N j (j + h) ω) with hAdef
    set F := Fr N j ω with hFdef
    set Gm := Gi N j ω a with hGdef
    set ρ := ρs N j ω with hρdef
    set r := G.r (G.key (S.msgOf (S.out N j (j + h) ω))) with hrdef
    have hr : 0 < r := G.hr _
    have hρ0 : 0 ≤ ρ := hρ N j ω h1 h2
    have hC := K.hC
    have he : 0 < Real.exp (h : ℝ) := Real.exp_pos _
    set aa := K.C * Real.exp (h : ℝ) with haa
    have haa0 : 0 ≤ aa := mul_nonneg hC he.le
    have hA : ∀ v : Fin K.d → ℝ, eucl (A *ᵥ v) ≤ aa * eucl v := fun v => grid_eucl_A_le G h12 v
    have hAi : ∀ v : Fin K.d → ℝ, eucl v ≤ aa * eucl (A *ᵥ v) := fun v => grid_eucl_le_A G h12 v
    have haa2 : aa * aa = K.C ^ 2 * Real.exp (2 * h) := by
      rw [haa, show (2 : ℝ) * h = h + h by ring, Real.exp_add]; ring
    have hFi' := hFi N j ω h1 h2
    have hδ0 : 0 ≤ τ * ρ := mul_nonneg hτ0 hρ0
    refine ⟨graphMat F Gm, J, S.y N j ω, w, aa, aa, Nt.c₁, τ * ρ, haa0, haa0, Nt.hc₁, hδ0,
      hA, hAi, Nt.hJ N j ω h1 h2, Nt.hnext N j ω h1 h2, ?_, ?_, ?_, Nt.hlip N j ω h1 h2 a ha,
      ?_⟩
    · -- the graph map modulo `E_ω`
      intro v hv
      obtain ⟨c, rfl⟩ := (hE N j ω h1 h2 v).1 hv
      rw [graphMat_mulVec Gm hFi' c]
      exact (distTo_le_eucl _ _).trans (hw c)
    · -- the perturbation is small
      intro v hv
      obtain ⟨c, rfl⟩ := (hE N j ω h1 h2 v).1 hv
      rw [graphMat_mulVec Gm hFi' c]
      have hH := Nt.hH N j ω h1 h2 a ha c
      have hl := Nt.hlate N j ω h1 h2
      have hCHρ : 0 ≤ Nt.CH * ρ := mul_nonneg Nt.hCH hρ0
      calc eucl (A *ᵥ (Gm *ᵥ c)) ≤ aa * eucl (Gm *ᵥ c) := hA _
        _ ≤ aa * (Nt.CH * ρ * eucl (F *ᵥ c)) := mul_le_mul_of_nonneg_left hH haa0
        _ ≤ aa * (Nt.CH * ρ * (aa * eucl (A *ᵥ (F *ᵥ c)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hAi _) hCHρ) haa0
        _ = (K.C ^ 2 * Real.exp (2 * h) * Nt.CH * ρ) * eucl (A *ᵥ (F *ᵥ c)) := by
            rw [← haa2]; ring
        _ ≤ 1 / 2 * eucl (A *ᵥ (F *ᵥ c)) :=
            mul_le_mul_of_nonneg_right hl (eucl_nonneg _)
        _ = eucl (A *ᵥ (F *ᵥ c)) / 2 := by ring
    · -- the partner plane is the graph over `E_ω`
      intro x hx
      obtain ⟨c, rfl⟩ := hP N j ω h1 h2 a ha x hx
      exact ⟨F *ᵥ c, (hE N j ω h1 h2 _).2 ⟨c, rfl⟩, by rw [graphMat_mulVec Gm hFi' c]⟩
    · -- the scale relation
      set Dm := distTo ((Epl N j ω).map A.mulVecLin) (A *ᵥ (Gm *ᵥ cx N j ω)) with hDm
      have hw0 : eucl (w - Gm *ᵥ cx N j ω) ≤ τ * ρ * Nt.Cx := by
        have := hw (cx N j ω)
        rw [hsec N j ω h1 h2, one_smul] at this
        rw [← eucl_neg, neg_sub]
        exact this.trans (mul_le_mul_of_nonneg_left (Nt.hx N j ω h1 h2) hδ0)
      have hdw : distTo ((Epl N j ω).map A.mulVecLin) (A *ᵥ w) ≤ Dm + aa * (τ * ρ * Nt.Cx) := by
        have e : A *ᵥ w = A *ᵥ (Gm *ᵥ cx N j ω) + A *ᵥ (w - Gm *ᵥ cx N j ω) := by
          rw [← Matrix.mulVec_add, add_sub_cancel]
        rw [e]
        refine (distTo_add_le _ _ _).trans (add_le_add le_rfl ?_)
        exact (distTo_le_eucl _ _).trans ((hA _).trans (mul_le_mul_of_nonneg_left hw0 haa0))
      have hmain := Nt.hmain N j ω h1 h2 a ha
      have hnx := Nt.hnx N j ω h1 h2
      -- the pinned tolerance
      have hδ1 : τ * ρ * Real.exp (2 * h) ≤ Nt.Cnx * r := by
        have hk : Real.exp (-(10 * (h : ℝ))) * Real.exp (2 * h) * Real.exp (2 * h) ≤ 1 := by
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
          have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
          linarith
        have hCr : 0 ≤ Nt.Cnx * r := mul_nonneg Nt.hCnx hr.le
        calc τ * ρ * Real.exp (2 * h) ≤ Real.exp (-(10 * (h : ℝ))) * ρ * Real.exp (2 * h) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ hρ0) (Real.exp_pos _).le
          _ ≤ Real.exp (-(10 * (h : ℝ))) * (Nt.Cnx * Real.exp (2 * h) * r) *
                Real.exp (2 * h) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnx (Real.exp_pos _).le)
                (Real.exp_pos _).le
          _ = (Real.exp (-(10 * (h : ℝ))) * Real.exp (2 * h) * Real.exp (2 * h)) *
                (Nt.Cnx * r) := by ring
          _ ≤ 1 * (Nt.Cnx * r) := mul_le_mul_of_nonneg_right hk hCr
          _ = Nt.Cnx * r := one_mul _
      have hδ2 : τ * ρ ≤ Nt.Cnx * r := by
        have h1e : 1 ≤ Real.exp (2 * h) := Real.one_le_exp (by positivity)
        nlinarith
      have hehaa : Real.exp (-(h : ℝ)) * aa = K.C := by
        rw [haa, ← mul_assoc, mul_comm (Real.exp _) K.C, mul_assoc, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, mul_one]
      have hc₁ := Nt.hc₁
      have hCx := Nt.hCx
      have hterm1 : Real.exp (-(h : ℝ)) * Nt.c₁ *
          distTo ((Epl N j ω).map A.mulVecLin) (A *ᵥ w) ≤
          Nt.Cm * r + Nt.c₁ * K.C * Nt.Cx * (Nt.Cnx * r) := by
        have hec : 0 ≤ Real.exp (-(h : ℝ)) * Nt.c₁ := mul_nonneg (Real.exp_pos _).le hc₁
        calc Real.exp (-(h : ℝ)) * Nt.c₁ * distTo ((Epl N j ω).map A.mulVecLin) (A *ᵥ w)
            ≤ Real.exp (-(h : ℝ)) * Nt.c₁ * (Dm + aa * (τ * ρ * Nt.Cx)) :=
              mul_le_mul_of_nonneg_left hdw hec
          _ = Real.exp (-(h : ℝ)) * Nt.c₁ * Dm +
                Nt.c₁ * (Real.exp (-(h : ℝ)) * aa) * Nt.Cx * (τ * ρ) := by ring
          _ = Real.exp (-(h : ℝ)) * Nt.c₁ * Dm + Nt.c₁ * K.C * Nt.Cx * (τ * ρ) := by
              rw [hehaa]
          _ ≤ Nt.Cm * r + Nt.c₁ * K.C * Nt.Cx * (Nt.Cnx * r) :=
              add_le_add hmain (mul_le_mul_of_nonneg_left hδ2
                (mul_nonneg (mul_nonneg hc₁ hC) hCx))
      have hterm2 : aa * aa * (τ * ρ) ≤ K.C ^ 2 * (Nt.Cnx * r) := by
        rw [haa2]
        calc K.C ^ 2 * Real.exp (2 * h) * (τ * ρ) = K.C ^ 2 * (τ * ρ * Real.exp (2 * h)) := by
              ring
          _ ≤ K.C ^ 2 * (Nt.Cnx * r) := mul_le_mul_of_nonneg_left hδ1 (sq_nonneg _)
      have hsum : 2 * (Real.exp (-(h : ℝ)) * Nt.c₁ *
          distTo ((Epl N j ω).map A.mulVecLin) (A *ᵥ w) + aa * aa * (τ * ρ)) ≤
          2 * (Nt.Cm + Nt.c₁ * K.C * Nt.Cx * Nt.Cnx + K.C ^ 2 * Nt.Cnx) * r := by
        nlinarith
      calc Nt.Lz * (2 * (Real.exp (-(h : ℝ)) * Nt.c₁ *
            distTo ((Epl N j ω).map A.mulVecLin) (A *ᵥ w) + aa * aa * (τ * ρ)))
          ≤ Nt.Lz * (2 * (Nt.Cm + Nt.c₁ * K.C * Nt.Cx * Nt.Cnx + K.C ^ 2 * Nt.Cnx) * r) :=
            mul_le_mul_of_nonneg_left hsum Nt.hLz
        _ = (Nt.Lz * (2 * (Nt.Cm + Nt.c₁ * K.C * Nt.Cx * Nt.Cnx + K.C ^ 2 * Nt.Cnx))) * r := by
            ring
        _ ≤ Rn * r := mul_le_mul_of_nonneg_right Nt.hRn hr.le

end Generic

/-! ## The actual test objects in the coordinates `Fin K.d` -/

section Cast

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageTestsV4 StageGoodBlocks

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p) {K : DiscreteConstants} (hd : K.d = G.V.dV)

/-- **The intersection form `Ω` in the coordinates `Fin K.d`** (D: the matrix of `Ω`, so that
`Ω(u, v) = u ⬝ J v`, `omK_apply`) -/
noncomputable def omK : Matrix (Fin K.d) (Fin K.d) ℝ :=
  (LinearMap.toMatrix₂' ℝ G.V.Ωf).submatrix (finCongr hd) (finCongr hd)

lemma rowCast_eq_comp (v : Fin G.V.dV → ℝ) : rowCast G hd v = v ∘ finCongr hd := rfl

lemma omK_apply (u v : Fin G.V.dV → ℝ) :
    rowCast G hd u ⬝ᵥ omK G hd *ᵥ rowCast G hd v = G.V.Ωf u v := by
  rw [omK, rowCast_eq_comp, rowCast_eq_comp, Matrix.submatrix_mulVec_equiv,
    Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
    comp_equiv_dotProduct_comp_equiv, ← Matrix.toLinearMap₂'_apply',
    Matrix.toLinearMap₂'_toMatrix']

lemma eucl_rowCast7 (v : Fin G.V.dV → ℝ) : eucl (rowCast G hd v) = eucl v := by
  rw [eucl, eucl, rowCast_eq_comp, comp_equiv_dotProduct_comp_equiv]

lemma rowCast_sub7 (u v : Fin G.V.dV → ℝ) :
    rowCast G hd (u - v) = rowCast G hd u - rowCast G hd v := rfl

lemma rowCast_add7 (u v : Fin G.V.dV → ℝ) :
    rowCast G hd (u + v) = rowCast G hd u + rowCast G hd v := rfl

lemma rowCast_smul7 (t : ℝ) (v : Fin G.V.dV → ℝ) :
    rowCast G hd (t • v) = t • rowCast G hd v := rfl

/-- the graph increment `gInc` of the partner plane over the source plane, in `Fin K.d` -/
noncomputable def gIncK (a a' : ℕ × P.𝒜) : Matrix (Fin K.d) (Fin (p + 1)) ℝ :=
  (gInc G P a a').submatrix (finCongr hd) id

lemma submatrix_id_mulVec7 {k : ℕ} (M : Matrix (Fin G.V.dV) (Fin k) ℝ) (c : Fin k → ℝ) :
    M.submatrix (finCongr hd) id *ᵥ c = rowCast G hd (M *ᵥ c) := by
  ext i; simp [Matrix.mulVec, dotProduct, rowCast]

lemma gIncK_mulVec (a a' : ℕ × P.𝒜) (c : Fin (p + 1) → ℝ) :
    gIncK G P hd a a' *ᵥ c = rowCast G hd (gInc G P a a' *ᵥ c) :=
  submatrix_id_mulVec7 G hd _ c

lemma coneMatK_mulVec7 (a : ℕ × P.𝒜) (c : Fin (p + 1) → ℝ) :
    coneMatK G P hd a *ᵥ c = rowCast G hd (coneV G P a.2 (WithLp.toLp 2 c)) := by
  rw [coneMatK, submatrix_id_mulVec7 G hd, coneMat_mulVec]

lemma coneMatK_eq_labFrame {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) (c : Fin (p + 1) → ℝ) :
    coneMatK G P hd a *ᵥ c = rowCast G hd (labFrame G P a *ᵥ c) := by
  rw [coneMatK_mulVec7, labFrame_mulVec G P ha]

lemma mem_planeOf_iff (a : ℕ × P.𝒜) (v : Fin K.d → ℝ) :
    v ∈ planeOf G P hd a ↔ ∃ c, v = coneMatK G P hd a *ᵥ c := by
  constructor
  · rintro ⟨x, ⟨e, rfl⟩, rfl⟩
    refine ⟨WithLp.ofLp e, ?_⟩
    rw [coneMatK_mulVec7]
    rfl
  · rintro ⟨c, rfl⟩
    rw [coneMatK_mulVec7]
    exact ⟨_, LinearMap.mem_range_self _ _, rfl⟩

lemma isUnit_gram_coneMatK {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) :
    IsUnit ((coneMatK G P hd a).transpose * coneMatK G P hd a).det := by
  have h := gramDet_coneMat_pos G P ha
  rw [← gramDet_coneMatK G P hd a, gramDet] at h
  exact isUnit_iff_ne_zero.2 h.ne'

lemma coneMat_eq_labFrame7 {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) :
    coneMat G P a.2 = labFrame G P a := by
  refine Matrix.toLin'.injective (LinearMap.ext fun c => ?_)
  rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    coneMat_mulVec, labFrame_mulVec G P ha]

/-- **The partner plane is the graph of `gInc` over the source plane** (both directions of
`gInc_graph`): with transversality `det(FᵀF') ≠ 0` (G) and a complete source component. -/
lemma planeOf_graph {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC)
    (htr : IsUnit ((labFrame G P a).transpose * labFrame G P a').det) :
    ∀ x ∈ planeOf G P hd a', ∃ c, x = coneMatK G P hd a *ᵥ c + gIncK G P hd a a' *ᵥ c := by
  intro x hx
  obtain ⟨c', rfl⟩ := (mem_planeOf_iff G P hd a' x).1 hx
  by_cases ha' : P.cmp a'.2 ∈ G.completeC
  · set F := labFrame G P a
    set F' := labFrame G P a'
    have hFF : IsUnit (F.transpose * F).det := by
      have h := isUnit_gram_coneMatK G P hd ha
      have e : (coneMatK G P hd a).transpose * coneMatK G P hd a = F.transpose * F := by
        ext i j
        simp only [coneMatK, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id]
        rw [coneMat_eq_labFrame7 G P ha]
        exact Equiv.sum_comp (finCongr hd) (fun r => F r i * F r j)
      rwa [e] at h
    refine ⟨((F.transpose * F)⁻¹ * (F.transpose * F')) *ᵥ c', ?_⟩
    rw [coneMatK_eq_labFrame G P hd ha, gIncK_mulVec, coneMatK_eq_labFrame G P hd ha',
      ← rowCast_add7]
    congr 1
    rw [gInc, Matrix.sub_mulVec, add_sub_cancel, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc (F.transpose * F), Matrix.mul_nonsing_inv _ hFF,
      Matrix.one_mul, Matrix.nonsing_inv_mul _ htr, Matrix.mul_one]
  · have h0 : coneMatK G P hd a' *ᵥ c' = 0 := by
      rw [coneMatK_mulVec7, coneV_eq_zero G P ha']; rfl
    exact ⟨0, by rw [h0, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]⟩

end Cast

/-! ## Merging the good blocks of `StageGoodBlocks` -/

section GoodBlocks7

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageGoodBlocks StratumDisc2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p) {K : DiscreteConstants} (hd : K.d = G.V.dV)

/-- **The good visits of the merged builder**: the good visits `GbS` of `StageGoodBlocks` (good
block with threshold rate `λ_B`, good return) at points of the good locus `goodAt` (which is
conull for every stage measure, `stageMeas_goodAt_compl`). -/
def Gb7 (KJ lam γ lamI εI C₁ : ℝ) (h jl j : ℕ) : Set (unitAreaLocus A) :=
  GbS G P hd KJ lam γ lamI εI C₁ h jl j ∩ goodAt G j

lemma mGb7 (KJ lam γ lamI εI C₁ : ℝ) (h jl : ℕ) :
    ∀ j, MeasurableSet (Gb7 G P hd KJ lam γ lamI εI C₁ h jl j) :=
  fun j => (measurableSet_GbS G P hd KJ lam γ lamI εI C₁ h jl j).inter
    (measurableSet_goodAt G j)

include P in
/-- **The good locus is conull for the stage measure at every visit** (the hits are almost
sure, `PlaqueAtlasT.earlyPt_mem_ae`, and a hit is a point of `goodAt`, `earlyPt_mem_iff`) -/
lemma stageMeas_goodAt_compl (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    (j : ℕ) : stageMeas ν lab S (goodAt G j)ᶜ = 0 := by
  have h := PlaqueAtlasT.earlyPt_mem_ae P (stageMeas ν lab S) (stageMeas_ac ν hνM)
    (ae_stageMeas_of_ae ν hνC) j
  refine measure_mono_null (fun ω hω => ?_) h
  intro hh
  exact hω ((P.earlyPt_mem_iff j ω).1 ((PlaqueAtlasT.earlyPt_mem_iff P j ω).1 hh))

end GoodBlocks7

end StageDiscV7

end RationalBilliards
