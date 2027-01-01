/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.LT04_TwoInterval

/-!
# The length test of Lemmas 8.8 and 10.2, V: good rows, on the bundle and in the marked cover

`exists_good_row` (tex 3501–3505): for `j ≥ R = L u`, outside mass `C e^{-cu}`, the row `a_{-j} Y`
has the length test for all pencils of its plane `F` (Proposition 6.1) and the exterior bounds. The
cocycle matrix at a marked point is that of the flat bundle (`cocB_mul_orthP`), so the test holds
at a lift of a good row in a flat frame of the plane (`lenTest_fwd`).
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

section Bundle

variable {𝔐 : SurfaceModel g κ A} (SI : StratumInputs 𝔐 μ) (FI : FlatInputs SI.G) (hg : 2 ≤ g)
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

/-- the representative `q_j` at `a_{-j} Y` (tex 1961–1966): the pull-back of the terminal
representative `w`, normalized to have quotient length one, in the Hodge frame of `B` -/
noncomputable def qRep {r : ℕ} (Fg : FlatBundle FI 0 → bSub FI r)
    (w : FlatBundle FI 0 → Fin (SI.G.V.N - 2) → ℝ) (j : ℕ) (ω : FlatBundle FI 0) :
    Fin (SI.G.V.N - 2) → ℝ :=
  (DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w j ω)⁻¹ • (Abw FI j ω *ᵥ w ω)

include hg hκ hμ herg hsupp hdec hdich huniq hF a₀ O hCb hρ hH

/-- **Good centres** (tex 3501–3505, "For `j ≥ R` their additional joint mass loss is `O(e^{-cu})`
at original scale"). `k = r + 1 ≥ 2`; `Fk`, `Fg` the plane fields `F_k`, `F_{k-1}` at `Y`, `w` the
terminal representative (hypotheses as in `prefix_tail_stratum`). For `R = L u ≤ j`, outside
`ρ`-mass `C e^{-cu}`, at the row `Z = a_{-j} Y`, simultaneously: (i) the length test for every
normalized pencil on `F_Z`, for the matrices `cocB (a_R u_s) Z`; (ii), (iii) `‖Λ^{k-1} cocB (a_R)
Z‖ ≤ e^{(Λ_{k-1}+ε)R}`, `‖Λ^{k-2} cocB (a_R) Z‖ ≤ e^{(Λ_{k-2}+ε)R}`; (iv) the prefix bound `‖T_R
q_j‖ ≤ e^{(λ_k+ε)R}`. The constants do not depend on `u`, `j`. -/
theorem exists_good_row [𝔐.CoverFacts] {r : ℕ} (hr : 0 < r) (hr1 : r + 1 ≤ SI.G.V.N - 2)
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
        ∀ ω, ω ∉ Bad →
          LenTest (fun s => cocB FI (SL2.aSL ((L * u : ℕ) : ℝ) * SL2.uSL s)
              (SL2.aSL (-(j : ℝ)) • ω) *
                oFr (frS FI (r + 1) (SL2.aSL (-(j : ℝ)) • (Fk ω).1)))
            (Real.exp (2 * (SI.Λ r * (L * u : ℕ) - Dl * u))) (C * Real.exp (-c * u)) ∧
          extNormSq r (cocB FI (SL2.aSL ((L * u : ℕ) : ℝ)) (SL2.aSL (-(j : ℝ)) • ω)) ≤
            Real.exp ((SI.Λ r + ε) * (L * u : ℕ)) ^ 2 ∧
          extNormSq (r - 1) (cocB FI (SL2.aSL ((L * u : ℕ) : ℝ)) (SL2.aSL (-(j : ℝ)) • ω)) ≤
            Real.exp ((SI.Λ (r - 1) + ε) * (L * u : ℕ)) ^ 2 ∧
          eucl (cocB FI (SL2.aSL ((L * u : ℕ) : ℝ)) (SL2.aSL (-(j : ℝ)) • ω) *ᵥ
              qRep SI FI Fg w j ω) ≤
            Real.exp ((SI.Λ (r + 1) - SI.Λ r + ε) * (L * u : ℕ)) := by
  obtain ⟨C₁, c₁, hc₁, H₁⟩ := prop61_stratum SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀
    O Cb hCb hr1 hD1 hD2 L hL
  obtain ⟨C₂, c₂, hc₂, H₂⟩ := ext_upper_stratum SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF
    a₀ O Cb hCb (b := r) (by omega) hε
  obtain ⟨C₃, c₃, hc₃, H₃⟩ := ext_upper_stratum SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF
    a₀ O Cb hCb (b := r - 1) (by omega) hε
  obtain ⟨C₄, c₄, hc₄, H₄⟩ := prefix_tail_stratum SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F
    hF a₀ O Cb hCb ρ hρ hH hr hr1 hgap hFg hπFg hFgU hFk hπFk hFkU hwm hw0 hwF hε
  set C := max C₁ 0 + max C₂ 0 + max C₃ 0 + max C₄ 0 with hC
  have m1 : 0 ≤ max C₁ 0 := le_max_right _ _
  have m2 : 0 ≤ max C₂ 0 := le_max_right _ _
  have m3 : 0 ≤ max C₃ 0 := le_max_right _ _
  have m4 : 0 ≤ max C₄ 0 := le_max_right _ _
  set c := min (min c₁ c₂) (min c₃ c₄) with hc
  have hc0 : 0 < c := lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄)
  have k1 : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : c ≤ c₃ := (min_le_right _ _).trans (min_le_left _ _)
  have k4 : c ≤ c₄ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨C, c, hc0, fun u j hj => ?_⟩
  -- the law of the plane at the source
  set h := SL2.aSL (-(j : ℝ)) with hh
  have hf : Measurable fun ω => h • Fk ω := (BackwardMoments.measurable_smul_const h).comp hFk
  set ν := ρ.map fun ω => h • Fk ω with hν
  have hνdef : ν = (ρ.map Fk).map (fun z => h • z) := by
    rw [Measure.map_map (BackwardMoments.measurable_smul_const h) hFk]; rfl
  have hνU : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν := by
    rw [hνdef]; exact fun t => BackwardMoments.map_uSL_bwd (ρ.map Fk) hFkU j t
  have hνprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hpi : ∀ ω, piB FI (r + 1) (h • Fk ω).1 = h • ω := fun ω => by
    change piB FI (r + 1) (h • (Fk ω).1) = h • ω
    rw [piB_smul, hπFk]
  have hνπ : ν.map (fun z => piB FI (r + 1) z.1) = ρ.map (fun x => h • x) := by
    have hmπ : Measurable fun z : bSub FI (r + 1) => piB FI (r + 1) z.1 :=
      (continuous_piB FI (r + 1)).measurable.comp measurable_subtypeVal
    rw [Measure.map_map hmπ hf]
    congr 1
    funext ω
    exact hpi ω
  obtain ⟨Bd, -, hBd, hgood⟩ := H₁ u j ρ inferInstance hρ hH hj ν hνprob hνU hνπ
  set S₁ : Set (FlatBundle FI 0) := (fun ω => h • Fk ω) ⁻¹' Bd with hS₁
  set S₂ : Set (FlatBundle FI 0) := {ω | Real.exp ((SI.Λ r + ε) * (L * u : ℕ)) ^ 2 <
    extNormSq r (cocB FI (SL2.aSL ((L * u : ℕ) : ℝ)) (h • ω))} with hS₂
  set S₃ : Set (FlatBundle FI 0) := {ω | Real.exp ((SI.Λ (r - 1) + ε) * (L * u : ℕ)) ^ 2 <
    extNormSq (r - 1) (cocB FI (SL2.aSL ((L * u : ℕ) : ℝ)) (h • ω))} with hS₃
  set S₄ : Set (FlatBundle FI 0) := {ω | Real.exp ((SI.Λ (r + 1) - SI.Λ r + ε) * (L * u : ℕ)) <
    eucl (Abw FI (j - L * u) ω *ᵥ w ω) / DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w j ω}
    with hS₄
  have hexp : ∀ {c' : ℝ}, c ≤ c' → ∀ n : ℕ, u ≤ n → Real.exp (-c' * n) ≤ Real.exp (-c * u) := by
    intro c' hcc n hn
    have hn' : (u : ℝ) ≤ n := Nat.cast_le.2 hn
    have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    exact Real.exp_le_exp.2 (by nlinarith)
  have huR : u ≤ L * u := Nat.le_mul_of_pos_left u (by omega)
  have hE0 : 0 < Real.exp (-c * u) := Real.exp_pos _
  have term : ∀ {C' c' : ℝ}, c ≤ c' → ∀ n : ℕ, u ≤ n →
      C' * Real.exp (-c' * n) ≤ max C' 0 * Real.exp (-c * u) := fun hcc n hn =>
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (hexp hcc n hn) (le_max_right _ _))
  have hS₁le : ρ S₁ ≤ ENNReal.ofReal (max C₁ 0 * Real.exp (-c * u)) := by
    calc ρ S₁ ≤ ν Bd := Measure.le_map_apply hf.aemeasurable Bd
      _ = ENNReal.ofReal (ν.real Bd) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hBd.trans (term k1 u le_rfl))
  have hS₂le : ρ S₂ ≤ ENNReal.ofReal (max C₂ 0 * Real.exp (-c * u)) :=
    (H₂ (L * u) j ρ inferInstance hρ hH hj).trans (ENNReal.ofReal_le_ofReal (term k2 _ huR))
  have hS₃le : ρ S₃ ≤ ENNReal.ofReal (max C₃ 0 * Real.exp (-c * u)) :=
    (H₃ (L * u) j ρ inferInstance hρ hH hj).trans (ENNReal.ofReal_le_ofReal (term k3 _ huR))
  have hS₄le : ρ S₄ ≤ ENNReal.ofReal (max C₄ 0 * Real.exp (-c * u)) :=
    (H₄ j (L * u) hj).trans (ENNReal.ofReal_le_ofReal (term k4 _ huR))
  refine ⟨S₁ ∪ S₂ ∪ S₃ ∪ S₄, ?_, fun ω hω => ?_⟩
  · have e : C * Real.exp (-c * u) = max C₁ 0 * Real.exp (-c * u) + max C₂ 0 * Real.exp (-c * u) +
        max C₃ 0 * Real.exp (-c * u) + max C₄ 0 * Real.exp (-c * u) := by rw [hC]; ring
    rw [e, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (measure_union_le _ _).trans (add_le_add ?_ hS₄le)
    refine (measure_union_le _ _).trans (add_le_add ?_ hS₃le)
    exact (measure_union_le _ _).trans (add_le_add hS₁le hS₂le)
  · simp only [mem_union, not_or] at hω
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hω
    refine ⟨?_, not_lt.1 h2, not_lt.1 h3, ?_⟩
    · have h5 := hgood (h • Fk ω) h1
      rw [hpi ω] at h5
      refine fun v w hvw => (h5 v w hvw).trans ?_
      refine (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (Real.exp_pos _).le).trans ?_
      exact mul_le_mul (by rw [hC]; linarith) (hexp k1 u le_rfl) (Real.exp_pos _).le
        (by positivity)
    · have h5 : eucl (Abw FI (j - L * u) ω *ᵥ w ω) /
          DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) w j ω ≤
          Real.exp ((SI.Λ (r + 1) - SI.Λ r + ε) * (L * u : ℕ)) := by
        by_contra hcon
        exact h4 (not_le.1 hcon)
      have e1 : cocB FI (SL2.aSL ((L * u : ℕ) : ℝ)) (h • ω) *ᵥ (Abw FI j ω *ᵥ w ω) =
          Abw FI (j - L * u) ω *ᵥ w ω := by
        rw [Matrix.mulVec_mulVec, Abw, Abw, ← cocB_mul, hh, SL2.aSL_mul]
        congr 4
        push_cast [Nat.cast_sub hj]
        ring
      rw [qRep, Matrix.mulVec_smul, e1, eucl_smul, abs_of_nonneg
        (inv_nonneg.2 (DqΩ_nonneg j ω)), mul_comm, ← div_eq_mul_inv]
      exact h5

end Bundle

section Marked

variable {G : Cover (g := g) (κ := κ) μ} (I : FlatInputs G)

lemma gram_orth_mul {n k : ℕ} {O : Matrix (Fin n) (Fin n) ℝ} (hO : O.transpose * O = 1)
    (T : Matrix (Fin n) (Fin k) ℝ) : (O * T).transpose * (O * T) = T.transpose * T := by
  calc (O * T).transpose * (O * T) = T.transpose * (O.transpose * O) * T := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hO, Matrix.mul_one]

/-- the orthogonal change of Hodge frames of `B` between a point `p` of the marked cover and the
section point over `[p]` (`p` arbitrary; for section points this is `orthB`) -/
noncomputable def orthP (p : G.Mt) : Matrix (Fin (G.V.N - 2)) (Fin (G.V.N - 2)) ℝ :=
  (G.bframe (secB I (toBase I p))).transpose * G.hodgeG (secB I (toBase I p)) *
    G.ρabs (dkB I p) * G.bframe p

lemma bframe_mul_orthP (p : G.Mt) :
    G.bframe (secB I (toBase I p)) * orthP I p = G.ρabs (dkB I p) * G.bframe p := by
  refine mat_ext_mulVec fun c => ?_
  have hin : G.inB (secB I (toBase I p)) (G.ρabs (dkB I p) *ᵥ (G.bframe p *ᵥ c)) := by
    rw [← dkB_spec I p, G.inB_deck_iff]
    exact G.bframe_perp _ c
  have hp := G.bframe_proj hin
  simp only [Matrix.mulVec_mulVec] at hp
  rw [orthP]
  refine Eq.trans ?_ hp
  simp only [Matrix.mul_assoc]

lemma orthP_orth (p : G.Mt) : (orthP I p).transpose * orthP I p = 1 := by
  set q := secB I (toBase I p)
  set d := dkB I p
  have hd := G.hodgeG_deck d p
  have hq : d • p = q := dkB_spec I p
  rw [hq] at hd
  calc (orthP I p).transpose * orthP I p
      = (orthP I p).transpose * ((G.bframe q).transpose * G.hodgeG q * G.bframe q) *
          orthP I p := by rw [G.bframe_orth, Matrix.mul_one]
    _ = (G.bframe q * orthP I p).transpose * G.hodgeG q * (G.bframe q * orthP I p) := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (G.bframe p).transpose * ((G.ρabs d).transpose * G.hodgeG q * G.ρabs d) *
          G.bframe p := by
        rw [bframe_mul_orthP, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]; rfl
    _ = 1 := by rw [← hd, G.bframe_orth]

/-- **the cocycle matrix at a marked point is the one of the flat bundle**, up to orthogonal
changes of frame at the two ends: `cocB h [p] O(p) = O(h p) trB h p` -/
theorem cocB_mul_orthP (h : SL(2, ℝ)) (p : G.Mt) :
    cocB I h (toBase I p) * orthP I p = orthP I (h • p) * G.trB h p := by
  set q' := secB I (toBase I (h • p))
  have hq' : q' = secB I (h • toBase I p) := rfl
  have left : ∀ M : Matrix (Fin (G.V.N - 2)) (Fin (G.V.N - 2)) ℝ,
      M = ((G.bframe q').transpose * G.hodgeG q') * (G.bframe q' * M) := by
    intro M; rw [← Matrix.mul_assoc, G.bframe_orth, Matrix.one_mul]
  rw [left (cocB I h (toBase I p) * orthP I p), left (orthP I (h • p) * G.trB h p)]
  congr 1
  have e1 : G.bframe q' * (cocB I h (toBase I p) * orthP I p) =
      G.ρabs (deckB I h (toBase I p))⁻¹ * (G.ρabs (dkB I p) * G.bframe p) := by
    rw [← Matrix.mul_assoc, hq', bframe_mul_cocB, Matrix.mul_assoc, bframe_mul_orthP]
  have e2 : G.bframe q' * (orthP I (h • p) * G.trB h p) =
      G.ρabs (dkB I (h • p)) * G.bframe p := by
    rw [← Matrix.mul_assoc, bframe_mul_orthP, Matrix.mul_assoc, G.bframe_mul_trB]
  rw [e1, e2, ← Matrix.mul_assoc, ← G.ρabs_mul, dkB_smul]

lemma trB_eq (h : SL(2, ℝ)) (p : G.Mt) :
    G.trB h p = (orthP I (h • p)).transpose * cocB I h (toBase I p) * orthP I p := by
  rw [Matrix.mul_assoc, cocB_mul_orthP, ← Matrix.mul_assoc, orthP_orth, Matrix.one_mul]

/-- exterior norms at a marked point -/
theorem extNormSq_trB (l : ℕ) (h : SL(2, ℝ)) (p : G.Mt) :
    extNormSq l (G.trB h p) = extNormSq l (cocB I h (toBase I p)) := by
  rw [trB_eq I h p, extNormSq_orth_mul (orthP_orth I p) (by
    rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.1 (orthP_orth I (h • p)))]

/-- lengths of transported vectors at a marked point: `v` in the frame at `p`, `O(p) v` in the
frame of the flat bundle -/
theorem eucl_trB (h : SL(2, ℝ)) (p : G.Mt) (v : Fin (G.V.N - 2) → ℝ) :
    eucl (G.trB h p *ᵥ v) = eucl (cocB I h (toBase I p) *ᵥ (orthP I p *ᵥ v)) := by
  rw [Matrix.mulVec_mulVec, cocB_mul_orthP, ← Matrix.mulVec_mulVec]
  unfold eucl
  congr 1
  exact (by rw [← FlatGr.dot_mulVec_gram (orthP I (h • p)), orthP_orth, Matrix.one_mulVec] :
    (orthP I (h • p) *ᵥ (G.trB h p *ᵥ v)) ⬝ᵥ (orthP I (h • p) *ᵥ (G.trB h p *ᵥ v)) =
      (G.trB h p *ᵥ v) ⬝ᵥ (G.trB h p *ᵥ v)).symm

/-- **The length test at a lift of a good row, in a flat frame of the plane.** `p` a point of the
marked cover, `E = Ψ_B(p) E_B` a flat frame, whose span is the plane of the row: `O(p) E_B = Φ γ`
with `Φ` the orthonormal frame of the plane in the flat bundle. Then the Hodge form of `E` at `p`
is `γᵀ γ`, and the test for the matrices of the cocycle on `Φ` gives the test for `fwd` with the
threshold `a det(γ)² / C²` ("the same holds for the initial normalization", tex 3545–3546). -/
theorem lenTest_fwd {k : ℕ} {R a δ C : ℝ} {p : G.Mt} {E : Matrix (Fin G.V.N) (Fin k) ℝ}
    {EB Φ : Matrix (Fin (G.V.N - 2)) (Fin k) ℝ} (hE : E = G.bframe p * EB)
    {γ : Matrix (Fin k) (Fin k) ℝ} (hγ : orthP I p * EB = Φ * γ) (hdet : γ.det ≠ 0) (hC : 0 < C)
    (hγC : ∀ ψ : Fin k → ℝ, ‖γ.transpose *ᵥ ψ‖ ≤ C * ‖ψ‖)
    (h : LenTest (fun s => cocB I (SL2.aSL R * SL2.uSL s) (toBase I p) * Φ) a δ) :
    LenTest (fwd G R E p) (a * (γ.det ^ 2 / C ^ 2)) δ := by
  refine h.change_frame γ hdet hC hγC fun s _ => ?_
  rw [hE, fwd_gram_trB]
  have e : (orthP I ((SL2.aSL R * SL2.uSL s) • p)) *
      (G.trB (SL2.aSL R * SL2.uSL s) p * EB) =
      cocB I (SL2.aSL R * SL2.uSL s) (toBase I p) * Φ * γ := by
    rw [← Matrix.mul_assoc, ← cocB_mul_orthP, Matrix.mul_assoc, hγ, ← Matrix.mul_assoc]
  rw [← gram_orth_mul (orthP_orth I ((SL2.aSL R * SL2.uSL s) • p)), e,
    Matrix.transpose_mul _ γ]
  simp only [Matrix.mul_assoc]

/-- the Hodge form of the flat frame at the row is `γᵀ γ` -/
lemma gram_of_orthP {k : ℕ} {p : G.Mt} {E : Matrix (Fin G.V.N) (Fin k) ℝ}
    {EB Φ : Matrix (Fin (G.V.N - 2)) (Fin k) ℝ} (hE : E = G.bframe p * EB)
    {γ : Matrix (Fin k) (Fin k) ℝ} (hγ : orthP I p * EB = Φ * γ)
    (hΦ : Φ.transpose * Φ = 1) :
    γ.transpose * γ = E.transpose * G.hodgeG p * E := by
  calc γ.transpose * γ = γ.transpose * (Φ.transpose * Φ) * γ := by rw [hΦ, Matrix.mul_one]
    _ = (Φ * γ).transpose * (Φ * γ) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = EB.transpose * ((orthP I p).transpose * orthP I p) * EB := by
        rw [← hγ, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = EB.transpose * ((G.bframe p).transpose * G.hodgeG p * G.bframe p) * EB := by
        rw [orthP_orth, G.bframe_orth]
    _ = _ := by rw [hE, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

end Marked

end Thm18.Sat9Len
end RationalBilliards
