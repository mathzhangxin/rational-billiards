/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.AbsoluteFlagBound
import RationalBilliards.Sec10_Mixed.DualFlagAtSource
import RationalBilliards.Sec10_Mixed.PairingWithQuotient
import RationalBilliards.Sec10_Mixed.ChartContinuation
import RationalBilliards.Sec10_Mixed.LengthTestNormalization
import RationalBilliards.Sec08_Matching.LT08_StageMeasures

/-!
# The length test of the mixed case, read from the sources

Tex 4193–4221 and 4377–4404. `mixSpec` lists the relations of the rows of a source and its partner
with the objects of the stratum; `mixSpec_sound` gives their consequences for the forecast.
`norm_sub_proj_le_covCoord`: the distance to `D + K` is controlled by the absolute covector on `F`;
`depth_id`: the pairing with the mixed vector is that of the paper's normalization (tex 2066–2067,
4222–4226).
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat10Mix

open Thm18 Thm18.Sat9Len Sat9Orth MixedCase MixedForecast Dynamics Moduli FlatGr Cor59Alg
  Thm18.Cover
  Thm18.Cover.FlatBundle Sat8HH StageMixedV6 StageCodingV3 StageIncV3 StageDiscV7 Sat9Mix
  DiscreteAssembly StageMixRelV9 Sat8Depth

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-! ## 1. The absolute coordinates in `Fin K.d` -/

section Abs

variable (G : Cover (g := g) (κ := κ) μ) {K : DiscreteConstants} (hd : K.d = G.V.dV)

/-- the placement of the absolute coordinates (a section of `π`) -/
noncomputable def absIn : (Fin G.V.N → ℝ) →ₗ[ℝ] En K.d := (toEn G hd).toLinearMap ∘ₗ G.V.incl

/-- the absolute part `π v` -/
noncomputable def absOut (v : En K.d) : Fin G.V.N → ℝ := G.V.absP ((toEn G hd).symm v)

/-- the pairing with a flat vector depends on the absolute part only -/
lemma form_absIn (z : En K.d) (v : Fin G.V.N → ℝ) :
    omCLM (omK G hd) z (absIn G hd v) = absOut G hd z ⬝ᵥ (G.V.J *ᵥ v) := by
  have h := form_toEn G hd ((toEn G hd).symm z) (G.V.incl v)
  rw [LinearEquiv.apply_symm_apply, VModel.Ωf_apply, VModel.absP_incl] at h
  exact h

/-- the absolute part as a linear map -/
noncomputable def absL : En K.d →ₗ[ℝ] (Fin G.V.N → ℝ) := G.V.absP ∘ₗ (toEn G hd).symm.toLinearMap

lemma absL_apply (v : En K.d) : absL G hd v = absOut G hd v := rfl

/-- the form is the pairing of the absolute parts -/
lemma form_abs (u v : En K.d) :
    omCLM (omK G hd) u v = absL G hd u ⬝ᵥ (G.V.J *ᵥ absL G hd v) := by
  obtain ⟨u', rfl⟩ := (toEn G hd).surjective u
  obtain ⟨v', rfl⟩ := (toEn G hd).surjective v
  rw [form_toEn, VModel.Ωf_apply]
  simp [absL]

/-- a vector with absolute part zero is in the radical -/
lemma form_of_absL_eq_zero {u : En K.d} (h : absL G hd u = 0) (v : En K.d) :
    omCLM (omK G hd) u v = 0 := by
  rw [form_abs, h, zero_dotProduct]

lemma absOut_absIn (v : Fin G.V.N → ℝ) : absOut G hd (absIn G hd v) = v := by
  change G.V.absP ((toEn G hd).symm (toEn G hd (G.V.incl v))) = v
  rw [LinearEquiv.symm_apply_apply, VModel.absP_incl]

lemma absOut_sub (u v : En K.d) : absOut G hd (u - v) = absOut G hd u - absOut G hd v := by
  simp [absOut, map_sub]

/-- **The distance to `D + K` is controlled by the absolute covector on `F`** (tex 4390–4392): if a
subspace `S` contains every vector that pairs to zero with the flat frame `E` of `F` (`P_ℓ(x) + K`
is the annihilator of `F(x) = P_ℓ(x)^⊥`), then `dist(z, S) ≤ C ‖Ω(z, ·)|_F‖`, uniformly for the
frames of a compact set. -/
theorem norm_sub_proj_le_covCoord {k : ℕ} {KE : Set (Fin G.V.N → Fin k → ℝ)} (hKE : IsCompact KE)
    (hinj : ∀ E ∈ KE, Function.Injective (Matrix.of E).mulVec) :
    ∃ C : ℝ, 0 < C ∧ ∀ E ∈ KE, ∀ S : Submodule ℝ (En K.d),
      (∀ v, (∀ t, omCLM (omK G hd) v (absIn G hd (Matrix.of E *ᵥ t)) = 0) → v ∈ S) → ∀ z,
        ‖z - S.starProjection z‖ ≤
          C * ‖covCoord (absCov (omCLM (omK G hd)) (absIn G hd) z) (Matrix.of E)‖ := by
  obtain ⟨C, hC, h⟩ := exists_dist_le_covCoord G.V.J_orth hKE hinj
  -- the norm of the section
  let L : En G.V.N →L[ℝ] En K.d := LinearMap.toContinuousLinearMap
    (absIn G hd ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin G.V.N → ℝ)).toLinearMap)
  have hL : ∀ v : Fin G.V.N → ℝ, ‖absIn G hd v‖ ≤ (‖L‖ + 1) * eucl v := fun v => by
    have h1 := L.le_opNorm (WithLp.toLp 2 v)
    rw [eucl_eq_norm]
    refine h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hL0 : 0 < ‖L‖ + 1 := by positivity
  refine ⟨(‖L‖ + 1) * C, mul_pos hL0 hC, fun E hE S hS z => ?_⟩
  have h2 : ‖z - S.starProjection z‖ / (‖L‖ + 1) ≤
      distPerp G.V.J (Matrix.of E) (absOut G hd z) := by
    refine le_csInf ⟨_, 0, by simp, rfl⟩ ?_
    rintro r ⟨v, hv, rfl⟩
    set z' := z - absIn G hd (absOut G hd z - v) with hz'
    have h3 : z' ∈ S := hS _ fun t => by
      rw [form_absIn, hz', absOut_sub, absOut_absIn, sub_sub_cancel]
      exact hv t
    have h4 : ‖z - S.starProjection z‖ ≤ ‖z - z'‖ := by
      have h5 : z - S.starProjection z = (z - z') - S.starProjection (z - z') := by
        rw [map_sub, Submodule.starProjection_eq_self_iff.2 h3]; abel
      rw [h5, ← Submodule.starProjection_orthogonal_val]
      exact Submodule.norm_starProjection_apply_le _ _
    rw [div_le_iff₀ hL0, mul_comm]
    refine h4.trans ?_
    rw [hz', sub_sub_cancel]
    exact hL _
  have h6 := h E hE (absCov (omCLM (omK G hd)) (absIn G hd) z) (absOut G hd z)
    fun v => form_absIn G hd z v
  rw [div_le_iff₀ hL0] at h2
  calc _ ≤ _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_right h6 hL0.le
    _ = _ := by ring

end Abs

/-! ## 2. The compact data and the constants of the length test -/

section Rows

variable (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {l : ℕ} (hl : l + 2 ≤ I.G.V.N - 2)
  {K : DiscreteConstants} (hd : K.d = I.G.V.dV)

/-- **The compact data of the length test** (C, "fix the compact bounds", tex 4402): a chart `Ψ` of
lifts on a compact set, a compact set of independent flat frames of `F` (of rank `k = l + 2`), the
bounds `C_c` of the covectors and `C_q` of the factor `Ω(p̂, q_j)` ("This factor and its reciprocal
are bounded on the retained patches", tex 4210–4213), and a compact set `L_c` of end lifts ("on
compact endpoint restrictions", tex 1810–1812). -/
structure LenChart (l : ℕ) where
  𝒴 : Type
  [pm : PseudoMetricSpace 𝒴]
  Kc : Set 𝒴
  hKc : IsCompact Kc
  Ψ : 𝒴 → I.G.Mt
  hΨ : ContinuousOn Ψ Kc
  KE : Set (Fin I.G.V.N → Fin (l + 2) → ℝ)
  hKE : IsCompact KE
  hinj : ∀ E ∈ KE, Function.Injective (Matrix.of E).mulVec
  Cc : ℝ
  hCc : 0 ≤ Cc
  Cq : ℝ
  hCq : 0 < Cq
  Lc : Set I.G.Mt
  hLc : IsCompact Lc

attribute [instance] LenChart.pm

/-- **The constants of the length test for given compact data** (tex 3495–3505, 4394–4404), a
derived record (`exists_lenConst`), not an input: `D₁, ε, L`; the rate `c` and the constant `C` of
the loss and of the length; the threshold `c_θ`; the comparison `C_s` of tex 4390–4392; `u₁` the
first test length.
* `good`: for `u ≥ u₁` and every visit `j ≥ L u` the rows are good off `ν`-mass `C e^{-cu}`;
* `chord`: for `u ≥ u₁` and `C_q ζ ≤ e^{-(D₁+2)u}` the length test holds on chords;
* `C_l, cmp`: the comparison of the `J` norms with the Euclidean ones on `L_c` (tex 1810–1812);
* `D_a, acmp`: the same for the Hodge norms and the absolute part. -/
structure LenConst (ν : Measure (unitAreaLocus A)) (Ch : LenChart I l) where
  D₁ : ℝ
  ε : ℝ
  L : ℕ
  C : ℝ
  c : ℝ
  cθ : ℝ
  Cs : ℝ
  u₁ : ℕ
  hc : 0 < c
  hcθ : 0 < cθ
  hCs : 0 < Cs
  good : ∀ u : ℕ, u₁ ≤ u → ∀ j : ℕ, L * u ≤ j → ∃ Bad : Set (unitAreaLocus A),
    MeasurableSet Bad ∧ ν Bad ≤ ENNReal.ofReal (C * Real.exp (-c * u)) ∧
    ∀ x, x ∉ Bad → GoodRow I FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl)
      (I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl)) j ((L * u : ℕ) : ℝ)
      (D₁ * u) ε (C * Real.exp (-c * u)) (τB FI x)
  chord : ∀ u : ℕ, u₁ ≤ u → ∀ ζ : ℝ, 0 ≤ ζ → Ch.Cq * ζ ≤ Real.exp (-((D₁ + 2) * u)) →
    ChordTest I FI Ch.Kc Ch.Ψ Ch.KE Ch.Cc Ch.Cq 1 D₁ ε L cθ u ζ
  dist : ∀ E ∈ Ch.KE, ∀ S : Submodule ℝ (En K.d),
    (∀ v, (∀ t, omCLM (omK I.G hd) v (absIn I.G hd (Matrix.of E *ᵥ t)) = 0) → v ∈ S) → ∀ z,
      ‖z - S.starProjection z‖ ≤
        Cs * ‖covCoord (absCov (omCLM (omK I.G hd)) (absIn I.G hd) z) (Matrix.of E)‖
  Cl : ℝ
  cmp : CmpOn I.G hd Ch.Lc Cl
  Da : ℝ
  acmp : AbsCmp I.G hd Ch.Lc Da

/-- **The constants exist** for every compact data, from the hypotheses of the top theorem
(`Sat9Len.length_test_stage`: tex 3494–3562, 4377–4404) -/
theorem exists_lenConst (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hFl : I.IsCanonFlag FI ν Fl) (Ch : LenChart I l) :
    Nonempty (LenConst I FI Fl hl hd ν Ch) := by
  obtain ⟨D₁, ε, L, C, c, cθ, _, _, -, -, -, -, hc, hcθ, hev⟩ := length_test_stage I FI hg hκ x₀ hμ
    herg hsupp hdich huniq O hmb ν hνM hU hheight Fl hFl hl Ch.hKc Ch.hΨ Ch.hKE Ch.hinj Ch.hCc
    Ch.hCq.le one_pos
  obtain ⟨u₁, hu₁⟩ := eventually_atTop.1 hev
  obtain ⟨Cs, hCs, hdist⟩ := norm_sub_proj_le_covCoord I.G hd Ch.hKE Ch.hinj
  obtain ⟨Cl, hCl⟩ := exists_cmpOn I.G hd Ch.hLc
  obtain ⟨Da, hDa⟩ := exists_absCmp I.G hd Ch.hLc
  refine ⟨{
    D₁ := D₁
    ε := ε
    L := L
    C := C
    c := c
    cθ := cθ
    Cs := Cs
    u₁ := u₁
    hc := hc
    hcθ := hcθ
    hCs := hCs
    good := fun u hu j hj => ?_
    chord := fun u hu ζ h0 h1 => ?_
    dist := hdist
    Cl := Cl
    cmp := hCl
    Da := Da
    acmp := hDa }⟩
  · obtain ⟨-, h1, -⟩ := hu₁ u hu
    exact h1 j hj
  · obtain ⟨_, _, h2⟩ := hu₁ u hu
    exact (h2 ζ h0).2 h1

/-! ## 3. The record of the rows of the stage -/

/-- the earlier lift of the source `ω` at the visit `j`: the point `s(a_{-j} ω)` of the marked
cover, whose developed rows are `StageCodingV3.rows I.G j ω` -/
noncomputable def earlierLift (j : ℕ) (ω : unitAreaLocus A) : I.G.Mt :=
  I.G.sec (SL2.aSL (-(j : ℝ)) • ω)

/-- **`z` is the paper's `q_j` at the source `ω`** (D, tex 1961–1966, 2066–2067, 4198–4203), a flat
absolute vector in the coordinates of the earlier lift; `F = F_{l+2}`, `G = F_{l+1}`, as `θ_j`
(`StratumInputs.qnPin`) -/
def IsQj (j : ℕ) (ω : unitAreaLocus A) (z : Fin I.G.V.N → ℝ) : Prop :=
  I.G.ρabs (dkB FI (earlierLift I j ω)) *ᵥ z =
    I.G.bframe (secB FI (toBase FI (earlierLift I j ω))) *ᵥ
      qRep I FI (Fl (l + 1) (Nat.le_of_succ_le hl))
        (I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl)) j (τB FI ω)

/-- `q_j` exists and is unique: `IsQj` defines a vector -/
theorem existsUnique_isQj (j : ℕ) (ω : unitAreaLocus A) : ∃! z, IsQj I FI Fl hl j ω z := by
  have hu := I.G.isUnit_ρabs (dkB FI (earlierLift I j ω))
  refine ⟨(I.G.ρabs (dkB FI (earlierLift I j ω)))⁻¹ *ᵥ
    (I.G.bframe (secB FI (toBase FI (earlierLift I j ω))) *ᵥ
      qRep I FI (Fl (l + 1) (Nat.le_of_succ_le hl))
        (I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl)) j (τB FI ω)),
    ?_, fun z hz => ?_⟩
  · change IsQj I FI Fl hl j ω _
    rw [IsQj, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  · change IsQj I FI Fl hl j ω z at hz
    rw [IsQj] at hz
    rw [← hz, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

/-- **`q_j ∈ B_Z`**: `q_j` is orthogonal to the two rows of the source (tex 4221–4223) -/
theorem IsQj.inB {j : ℕ} {ω : unitAreaLocus A} {z : Fin I.G.V.N → ℝ} (h : IsQj I FI Fl hl j ω z) :
    I.G.inB (earlierLift I j ω) z := by
  set q := earlierLift I j ω with hq
  have h1 : I.G.inB (dkB FI q • q) (I.G.ρabs (dkB FI q) *ᵥ z) := by
    rw [IsQj] at h
    rw [h, dkB_spec]
    exact I.G.bframe_perp _ _
  have h2 := I.G.inB_deck h1
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (I.G.isUnit_ρabs _), Matrix.one_mulVec] at h2

/-- the terminal representative `w` of `F/G` at the source, a flat absolute vector in the
coordinates of the terminal lift `s(ω)` ("Take a terminal right inverse", tex 2003, 2066) -/
noncomputable def termQ (ω : unitAreaLocus A) : Fin I.G.V.N → ℝ :=
  (I.G.ρabs (dkB FI (I.G.sec ω)))⁻¹ *ᵥ (I.G.bframe (secB FI (τB FI ω)) *ᵥ
    I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl) (τB FI ω))

/-- the quotient length `D_j` of the pulled-back representative (tex 1961–1966): `b_j = D_j⁻¹` -/
noncomputable def depQ (j : ℕ) (ω : unitAreaLocus A) : ℝ :=
  DqΩ (Abw FI) (fun ω => frS FI (l + 1) (Fl (l + 1) (Nat.le_of_succ_le hl) ω).1)
    (I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl)) j (τB FI ω)

/-- **`T_a q_j = D_j⁻¹ w`** (tex 2066–2067, 4222–4226): the transport to time zero of the normalized
pulled-back representative is the terminal representative divided by the quotient length -/
theorem IsQj.transport {j : ℕ} {ω : unitAreaLocus A} (hω : ω ∈ I.G.good) {z : Fin I.G.V.N → ℝ}
    (h : IsQj I FI Fl hl j ω z) :
    I.G.ρabs (γint I.G j 0 ω) *ᵥ z = (depQ I FI Fl hl j ω)⁻¹ • termQ I FI Fl hl ω := by
  set q := earlierLift I j ω with hq
  set wt := I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl) (τB FI ω) with hwt
  have hb : toBase FI q = SL2.aSL (-(j : ℝ)) • τB FI ω := τB_smul FI _ hω
  have hγ : γint I.G j 0 ω = I.G.deckElt (SL2.aSL (-(j : ℝ))) ω := by
    have e0 : SL2.aSL (-((0 : ℕ) : ℝ)) • ω = ω := by simp [SL2.aSL_zero]
    rw [γint, e0]; congr 2; simp
  -- the two ways from the earlier lift to the section point over the terminal point agree
  have hdk : dkB FI (I.G.sec ω) * γint I.G j 0 ω =
      deckB FI (SL2.aSL (-(j : ℝ))) (τB FI ω) * dkB FI q := by
    have h1 : (dkB FI (I.G.sec ω) * γint I.G j 0 ω) • q =
        (deckB FI (SL2.aSL (-(j : ℝ))) (τB FI ω) * dkB FI q) • q := by
      rw [mul_smul, mul_smul, dkB_spec, hb, deckB_spec, hγ]
      have h2 := I.G.deckElt_spec (SL2.aSL (-(j : ℝ))) hω
      change dkB FI (I.G.sec ω) • I.G.deckElt (SL2.aSL (-(j : ℝ))) ω •
        I.G.sec (SL2.aSL (-(j : ℝ)) • ω) = _
      rw [h2, I.G.deck_comm, dkB_spec]
      rfl
    have h2 : ((deckB FI (SL2.aSL (-(j : ℝ))) (τB FI ω) * dkB FI q)⁻¹ *
        (dkB FI (I.G.sec ω) * γint I.G j 0 ω)) • q = q := by
      rw [mul_smul, h1, inv_smul_smul]
    exact (inv_mul_eq_one.1 (I.G.deck_free _ _ h2)).symm
  have h3 : I.G.ρabs (dkB FI q) *ᵥ z = (depQ I FI Fl hl j ω)⁻¹ •
      ((I.G.ρabs (deckB FI (SL2.aSL (-(j : ℝ))) (τB FI ω)))⁻¹ *ᵥ
        (I.G.bframe (secB FI (τB FI ω)) *ᵥ wt)) := by
    rw [IsQj] at h
    rw [h, qRep, Matrix.mulVec_smul, ← I.G.ρabs_inv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← bframe_mul_cocB, ← hb]
    rfl
  have hu := I.G.isUnit_ρabs (dkB FI (I.G.sec ω))
  have hu2 := I.G.isUnit_ρabs (deckB FI (SL2.aSL (-(j : ℝ))) (τB FI ω))
  have h4 : I.G.ρabs (dkB FI (I.G.sec ω)) *ᵥ (I.G.ρabs (γint I.G j 0 ω) *ᵥ z) =
      (depQ I FI Fl hl j ω)⁻¹ • (I.G.bframe (secB FI (τB FI ω)) *ᵥ wt) := by
    rw [Matrix.mulVec_mulVec, ← I.G.ρabs_mul, hdk, I.G.ρabs_mul, ← Matrix.mulVec_mulVec, h3,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec _ (I.G.ρabs _) _, Matrix.mul_nonsing_inv _ hu2,
      Matrix.one_mulVec]
  calc I.G.ρabs (γint I.G j 0 ω) *ᵥ z = (I.G.ρabs (dkB FI (I.G.sec ω)))⁻¹ *ᵥ
        (I.G.ρabs (dkB FI (I.G.sec ω)) *ᵥ (I.G.ρabs (γint I.G j 0 ω) *ᵥ z)) := by
        rw [Matrix.mulVec_mulVec _ (I.G.ρabs _)⁻¹, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    _ = _ := by rw [h4, Matrix.mulVec_smul]; rfl

section TermCut

variable {dw dq dq' : ℕ} (lab : unitAreaLocus A → Measure (unitAreaLocus A))
  (Dl : Lbl I → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')

/-- **The truncations at the terminal label** (classes: `good` (C), `perp` (C), `low` (C), `up` (C):
they hold off small mass by a theorem, `Sat13Mix.exists_termCut_mass`; tex 4140–4142: "At terminal hits truncate `v̂_Y`
above, and its absolute quotient norm away from zero. These bounds lose arbitrarily little mass"):
a condition on the terminal point `ω` and its label; no visit enters.
* `up`: the terminal mixed vector `v̂_Y + z₀`, `|z₀| = 1`, is at most `C_v`;
* `low`: its pairing with the terminal representative `w` of `F_Y/G_Y` is at least `‖w‖/C_f`.  The
  pairing is the coordinate of `v̂_Y` in the last quotient ("By the nondegenerate pairing between
  `E_{ℓ+1}/E_ℓ` and `F/G`", tex 4142);
* `perp` (almost sure): `W = span(y, S, Ê_ℓ)` of the terminal label is orthogonal to `w` (`F ⊂ B`,
  `S ⊂ K`, `E_ℓ = F^⊥`, tex 4096). Constants with all three off arbitrarily small `ν`-mass exist:
  `Sat13Mix.exists_termCut_mass`. -/
structure TermCut (ω : unitAreaLocus A) (Cf Cv : ℝ) : Prop where
  good : ω ∈ I.G.good
  perp : ∀ u, omCLM (omK I.G hd) (toEn I.G hd (Sat12Mix.planeAt lab Dl (I.G.sec ω) *ᵥ u))
    (absIn I.G hd (termQ I FI Fl hl ω)) = 0
  low : ‖absIn I.G hd (termQ I FI Fl hl ω)‖ ≤ Cf * |omCLM (omK I.G hd)
    (toEn I.G hd (Sat12Mix.mixAt lab Dl Dq (I.G.sec ω))) (absIn I.G hd (termQ I FI Fl hl ω))|
  up : ‖toEn I.G hd (Sat12Mix.mixAt lab Dl Dq (I.G.sec ω))‖ ≤ Cv

end TermCut

variable {p : ℕ} {ν : Measure (unitAreaLocus A)} {Ch : LenChart I l}
  (Λ : LenConst I FI Fl hl hd ν Ch) {dw dq dq' : ℕ}
  (lab : unitAreaLocus A → Measure (unitAreaLocus A))
  (Dl : Lbl I → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')

/-- **The data of the length test on the rows `A₀` of one alternative** (tex 4377–4404), for the
visit `j`, the pair `G`, the section cube `x₀, w`, the sources `src` of the rows, the scalar `a`:
* `Ef, row` (D): the flat frame of `F(x(t)) = P_ℓ(x(t))^⊥` and the chart datum of the row;
* `hu, hhl, hw0, hmm, hδ` (D, order of choices): `u` is large; `h` is the half-length in the cube
  coordinate of a horocycle of parameter one ("working on intervals of horocycle length at most
  one", tex 4396–4397), `w₀ = h⁻¹ y`; the number of chords; `δ` is at least `m h C e^{-cu}`;
* `hκ, hres0, hres` (C, tex 4402–4404): the level `κ ≍ e^{-u}` of the strip, then the resolution;
* `hgood` (holds off `ν`-mass `C e^{-cu}`, `LenConst.good`): the source is a good row;
* `hrow` (D): the earlier lift is in the compact chart, with a frame of the plane `a_{-j} F(Y)`;
* `hch` (G): along a chord the frame is constant ("Along each chord parallel to `y`, both `F(x)`
  and `G(x)` are fixed", tex 4394) and the lifts are a horocycle ("exactly on that chord", tex
  4398);
* `hcb` (compactness): the covectors `Ω(H₀ x + a p̂, ·)|_F` are bounded. `F(x) = P_ℓ(x)^⊥`,
  `P_ℓ(x)` the plane of the **row**, is proved from the relation `IsE` of the sources
  (`mixSpec_dual`). -/
structure LenRows (u j : ℕ) (G : PairGeo K.d K.d) (Eh : Submodule ℝ (En K.d)) (x₀ : En K.d)
    (w : Fin (p + 1) → En K.d)
    (A₀ : Set (Fin (p + 1) → ℝ)) (src : (Fin (p + 1) → ℝ) → unitAreaLocus A)
    (a κ₀ δ ζ' : ℝ) where
  hu : Λ.u₁ ≤ u
  Ef : (Fin (p + 1) → ℝ) → Fin I.G.V.N → Fin (l + 2) → ℝ
  row : (Fin (p + 1) → ℝ) → Ch.𝒴
  h : ℝ
  mm : ℕ
  hh : 0 < h
  hw0 : w 0 = h⁻¹ • G.y
  hmm : 1 ≤ mm * h
  hδ : mm * (h * (Λ.C * Real.exp (-Λ.c * u))) ≤ δ
  hκ : ‖G.Br‖ * Λ.Cs * Real.exp (-(u : ℝ)) ≤ κ₀
  hres0 : 0 ≤ ζ'
  hres : Ch.Cq * ζ' ≤ Real.exp (-((Λ.D₁ + 2) * u))
  hgood : ∀ t ∈ A₀, GoodRow I FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl)
    (I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl)) j ((Λ.L * u : ℕ) : ℝ)
    (Λ.D₁ * u) Λ.ε (Λ.C * Real.exp (-Λ.c * u)) (τB FI (src t))
  hrow : ∀ t ∈ A₀, row t ∈ Ch.Kc ∧ Ch.Ψ (row t) = earlierLift I j (src t) ∧
    IsRowLift I FI (Fl (l + 1 + 1) hl) j (τB FI (src t)) (Ch.Ψ (row t)) (Matrix.of (Ef t))
  hEf : ∀ t ∈ A₀, Ef t ∈ Ch.KE
  hch : ∀ t ∈ A₀, ∀ s ∈ Icc (-h) h, t + s • Pi.single 0 1 ∈ A₀ →
    Ef (t + s • Pi.single 0 1) = Ef t ∧
      Ch.Ψ (row (t + s • Pi.single 0 1)) = SL2.uSL (s / h) • Ch.Ψ (row t)
  hcb : ∀ t ∈ A₀, eucl (covCoord (absCov (omCLM (omK I.G hd)) (absIn I.G hd)
    (G.H₀ (cubeRow x₀ w t) + a • G.pv)) (Matrix.of (Ef t))).ofLp ≤ Ch.Cc

/-- **`Eh = Ê_ℓ` at the source `ω`** (D, tex 4096, 4123–4124, 4285; `F_ℓ` with `ℓ = 2n - (l + 2)`):
* the absolute part of `Eh` is the plane `a_{-j} F_ℓ(ω)` at the earlier lift;
* `F_{l+2}^{⊥_B} = F_ℓ` and `F_{l+1} ⊂ F_{l+2}` at `ω`: they hold almost surely. -/
def IsEh (j : ℕ) (ω : unitAreaLocus A) (Eh : Submodule ℝ (En K.d)) : Prop :=
  FlatPlaneAt FI (SL2.aSL (-(j : ℝ)) • (Fl (I.G.V.N - 2 - (l + 1 + 1)) (Nat.sub_le _ _)
      (τB FI ω)).1)
    (earlierLift I j ω) (Eh.map (absL I.G hd)) ∧
  perpB FI (l + 1 + 1) (Fl (l + 1 + 1) hl (τB FI ω)) =
    Fl (I.G.V.N - 2 - (l + 1 + 1)) (Nat.sub_le _ _) (τB FI ω) ∧
  ∃ c, frS FI (l + 1) (Fl (l + 1) (Nat.le_of_succ_le hl) (τB FI ω)).1 =
    frS FI (l + 1 + 1) (Fl (l + 1 + 1) hl (τB FI ω)).1 * c

variable {I FI Fl hl hd}

/-- the frames of `F_ℓ` and `F_{2n-ℓ}` at the source are orthogonal -/
lemma IsEh.frames {j : ℕ} {ω : unitAreaLocus A} {Eh : Submodule ℝ (En K.d)}
    (H : IsEh I FI Fl hl hd j ω Eh) :
    piB FI _ (Fl (I.G.V.N - 2 - (l + 1 + 1)) (Nat.sub_le _ _) (τB FI ω)).1 =
      piB FI _ (Fl (l + 1 + 1) hl (τB FI ω)).1 ∧
    (frS FI _ (Fl (I.G.V.N - 2 - (l + 1 + 1)) (Nat.sub_le _ _) (τB FI ω)).1)ᵀ * I.G.V.Jb *
      frS FI _ (Fl (l + 1 + 1) hl (τB FI ω)).1 = 0 := by
  rw [← H.2.1]
  exact ⟨piB_ofFrame FI _ _ _ _, perpB_orth FI _ hl _⟩

/-- **`F(x) ⊥ E_ℓ`** at the earlier lift -/
theorem IsEh.perpF {j : ℕ} {ω : unitAreaLocus A} {Eh : Submodule ℝ (En K.d)}
    (H : IsEh I FI Fl hl hd j ω Eh) {p : I.G.Mt} (hp : p = earlierLift I j ω)
    {E : Matrix (Fin I.G.V.N) (Fin (l + 2)) ℝ}
    (hE : IsRowLift I FI (Fl (l + 1 + 1) hl) j (τB FI ω) p E) {e : En K.d} (he : e ∈ Eh)
    (c : Fin (l + 2) → ℝ) : absL I.G hd e ⬝ᵥ (I.G.V.J *ᵥ (E *ᵥ c)) = 0 := by
  subst hp
  obtain ⟨Q, hQ, hr⟩ := H.1
  obtain ⟨-, P, -, hP, h2⟩ := hE
  obtain ⟨v, hv⟩ : absL I.G hd e ∈ LinearMap.range Q.1.mulVecLin := hr ▸ ⟨e, he, rfl⟩
  obtain ⟨v', hv'⟩ := h2 c
  have h3 := flat_perp FI (SL2.aSL (-(j : ℝ))) H.frames.1 H.frames.2 hQ hP v v'
  rw [← hv, ← hv']
  exact h3

/-- **`Ω(Ê_ℓ, q_j) = 0`** ("both terms kill `Ê_ℓ`", tex 4218) -/
theorem IsEh.perpQ {j : ℕ} {ω : unitAreaLocus A} {Eh : Submodule ℝ (En K.d)}
    (H : IsEh I FI Fl hl hd j ω Eh) (hπ : piB FI _ (Fl (l + 1 + 1) hl (τB FI ω)).1 = τB FI ω)
    {z : Fin I.G.V.N → ℝ} (hz : IsQj I FI Fl hl j ω z) {e : En K.d} (he : e ∈ Eh) :
    absL I.G hd e ⬝ᵥ (I.G.V.J *ᵥ z) = 0 := by
  obtain ⟨Q, hQ, hr⟩ := H.1
  obtain ⟨v, hv⟩ : absL I.G hd e ∈ LinearMap.range Q.1.mulVecLin := hr ▸ ⟨e, he, rfl⟩
  have hv' : Q.1 *ᵥ v = absL I.G hd e := hv
  have hB : I.G.planeInB (earlierLift I j ω, Q) := (mem_bSub_mk FI _ _).1 (by
    rw [hQ]; exact (SL2.aSL (-(j : ℝ)) • Fl (I.G.V.N - 2 - (l + 1 + 1)) (Nat.sub_le _ _)
        (τB FI ω)).2)
  obtain ⟨w, hw⟩ := plane_repr FI hB v
  rw [← hv', pair_frame FI hw hz, hQ]
  -- the terminal representative is in the frame of `F`
  obtain ⟨c, hc⟩ := H.2.2
  obtain ⟨E, -, hE⟩ := termRep_frame (frS_pos FI _ (Fl (l + 1) (Nat.le_of_succ_le hl) (τB FI ω)))
    (frS_pos FI (l + 1 + 1) (Fl (l + 1 + 1) hl (τB FI ω))) hc
  have h1 : I.wCan FI (Fl (l + 1) (Nat.le_of_succ_le hl)) (Fl (l + 1 + 1) hl) (τB FI ω) =
      frS FI (l + 1 + 1) (Fl (l + 1 + 1) hl (τB FI ω)).1 *ᵥ (E *ᵥ Pi.single (Fin.last _) 1) := by
    rw [mulVec_mulVec, ← hE]
    ext a
    simp [mulVec, dotProduct, Pi.single_apply, StratumInputs.wCan]
  have h2 := frS_perp_smul FI (SL2.aSL (-(j : ℝ))) H.frames.1 H.frames.2
  rw [hπ] at h2
  have h3 := dot_zero_of_mat h2 w (E *ᵥ Pi.single (Fin.last _) 1)
  rw [qRep, Matrix.mulVec_smul, dotProduct_smul, h1, Abw]
  rw [← Matrix.mulVec_mulVec] at h3
  exact smul_eq_zero.2 (Or.inr h3)

/-- **`F(x) = P_ℓ(x)^⊥`** (tex 4385–4391): every vector that pairs to zero with the frame of `F(x)`
is in `D(x) + K`, `D(x) = span(x, y) + Ê_ℓ + S` the plane of the row.  Dimension count. -/
theorem mixSpec_dual {j : ℕ} {ω : unitAreaLocus A} {Eh : Submodule ℝ (En K.d)}
    (H : IsEh I FI Fl hl hd j ω Eh) {G : PairGeo K.d K.d} (hΩ : G.Ω = omCLM (omK I.G hd))
    {x : En K.d} (hR : x = toEn I.G hd (rows I.G j ω).1 ∧ G.y = toEn I.G hd (rows I.G j ω).2)
    (hPl : RowPl G Eh x) {p : I.G.Mt} (hp : p = earlierLift I j ω)
    {E : Matrix (Fin I.G.V.N) (Fin (l + 2)) ℝ} (hEi : Function.Injective E.mulVec)
    (hE : IsRowLift I FI (Fl (l + 1 + 1) hl) j (τB FI ω) p E) {v : En K.d}
    (hv : ∀ c, omCLM (omK I.G hd) v (absIn I.G hd (E *ᵥ c)) = 0) : v ∈ G.PK Eh x := by
  have hN := I.G.V.J_orth
  have hsk : ∀ a b, a ⬝ᵥ (I.G.V.J *ᵥ b) = -(b ⬝ᵥ (I.G.V.J *ᵥ a)) := fun a b => by
    have h1 := form_abs I.G hd (absIn I.G hd a) (absIn I.G hd b)
    have h2 := form_abs I.G hd (absIn I.G hd b) (absIn I.G hd a)
    simp only [absL_apply, absOut_absIn] at h1 h2
    have h3 := antisymm (Ω := omCLM (omK I.G hd)) (fun v => by
      obtain ⟨v', rfl⟩ := (toEn I.G hd).surjective v
      rw [form_toEn, I.G.V.Ωf_self]) (absIn I.G hd a) (absIn I.G hd b)
    rw [h1, h2] at h3
    exact h3
  have hxabs : absL I.G hd x = I.G.V.absP (rows I.G j ω).1 := by rw [hR.1]; simp [absL]
  have hyabs : absL I.G hd G.y = I.G.V.absP (rows I.G j ω).2 := by rw [hR.2]; simp [absL]
  -- the frame is in `B_p`
  have hB : ∀ c, I.G.inB (earlierLift I j ω) (E *ᵥ c) := fun c => by
    subst hp
    obtain ⟨-, P, hP, -, h2⟩ := hE
    obtain ⟨w, hw⟩ := h2 c
    have hw' : P.1 *ᵥ w = E *ᵥ c := hw
    rw [← hw']; exact hP w
  obtain ⟨Q, hQ, hr⟩ := H.1
  have hdE : Module.finrank ℝ (Eh.map (absL I.G hd)) = I.G.V.N - 2 - (l + 1 + 1) := by
    rw [hr, finrank_range_of_isOrthProj Q.2.1 Q.2.2]
  have hdF : Module.finrank ℝ (LinearMap.range E.mulVecLin) = l + 2 := by
    rw [LinearMap.finrank_range_of_inj (f := E.mulVecLin) hEi, Module.finrank_fin_fun]
  obtain ⟨a, b, _, ⟨e, he, rfl⟩, h⟩ := mem_of_annih hN hsk (x := absL I.G hd x)
    (y := absL I.G hd G.y) (by rw [← form_abs, ← hΩ, hPl.xy])
    (E := Eh.map (absL I.G hd)) (F := LinearMap.range E.mulVecLin)
    (by rintro _ ⟨e, he, rfl⟩; rw [← form_abs, ← hΩ]; exact hPl.ex e he)
    (by rintro _ ⟨e, he, rfl⟩; rw [← form_abs, ← hΩ]; exact hPl.ey e he)
    (by rintro _ ⟨c, rfl⟩; rw [hxabs]; exact (hB c).1)
    (by rintro _ ⟨c, rfl⟩; rw [hyabs]; exact (hB c).2)
    (by rintro _ ⟨e, he, rfl⟩ _ ⟨c, rfl⟩; exact H.perpF hp hE he c)
    (by rw [hdE, hdF]; omega) (v := absL I.G hd v) (by
      rintro _ ⟨c, rfl⟩
      have := hv c
      rwa [form_absIn] at this)
  -- the rest is in the kernel of the absolute part
  set k := v - (a • x + b • G.y + e) with hk
  have hkK : k ∈ G.rad := PairGeo.mem_rad.2 fun w => by
    rw [hΩ]
    refine form_of_absL_eq_zero I.G hd ?_ w
    rw [hk, map_sub, map_add, map_add, map_smul, map_smul, h, sub_self]
  obtain ⟨s, hs, q, hq, hsq⟩ := Submodule.mem_sup.1 (hPl.K hkK)
  obtain ⟨z, hz, q', hq', rfl⟩ := Submodule.mem_sup.1 hq
  have h5 : v = ((a • x + b • G.y + e + s) + q') + z := by
    rw [show v = k + (a • x + b • G.y + e) by rw [hk]; abel, ← hsq]; abel
  rw [h5]
  refine Submodule.add_mem_sup (Submodule.add_mem_sup (Submodule.add_mem_sup
    (Submodule.add_mem_sup ?_ he) hs) hq') hz
  exact Submodule.mem_span_pair.2 ⟨a, b, rfl⟩

variable (I FI Fl hl hd)

/-- **The record of the rows of the mixed stage at the test length `u`** (tex 4193–4221, 4377–4404)
-/
noncomputable def mixSpec (p u : ℕ) : RowSpec (unitAreaLocus A) K.d K.d p where
  IsR j ω x y := x = toEn I.G hd (rows I.G j ω).1 ∧ y = toEn I.G hd (rows I.G j ω).2
  IsT j ω T := ∀ v, T (toEn I.G hd v) = toEn I.G hd (I.G.ρ (γint I.G j 0 ω) v)
  IsN j ω G q := ∀ z, IsQj I FI Fl hl j ω z → ∃ lq : ℝ, Ch.Cq⁻¹ ≤ |lq| ∧ |lq| ≤ Ch.Cq ∧
    ∀ v, G.Ω v (absIn I.G hd z) = lq * G.Ω v q
  IsW j ω k C R := ω ∈ I.G.good ∧ I.G.sec ω ∈ Ch.Lc ∧ earlierLift I j ω ∈ Ch.Lc ∧
    extNormSq k (I.G.relCocycle.M (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • ω)) ≤ Real.exp R ^ 2 ∧
    Λ.Cl ^ k * Λ.Cl ^ k ≤ C
  IsJ j ω k F c R := ∃ hk : k + (l + 1) = I.G.V.N - 2,
    JacGood FI hd Ch.Lc Λ.Da j ω (Fl k (hk ▸ Nat.le_add_right _ _) (τB FI ω)).1 F c R
  IsB j ω d β := ω ∈ I.G.good ∧ d = Real.exp (-(j : ℝ)) ∧ I.G.sec ω ∈ Ch.Lc ∧
    earlierLift I j ω ∈ Ch.Lc ∧ ∃ R : ℝ,
      extNormSq 1 (I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) ω) ≤ Real.exp R ^ 2 ∧
      d * (Λ.Cl * (Real.exp R * (Λ.Cl * (1 + ‖omCLM (omK I.G hd)‖ * Λ.Cl * Λ.Cl))) +
        ‖omCLM (omK I.G hd)‖ * Λ.Cl * (d * Λ.Cl)) ≤ β
  IsM j ω V := Sat12Mix.TermVec lab Dl Dq j ω ∧ ∃ u, V = toEn I.G hd
    (Sat12Mix.mixAt lab Dl Dq (Sat10Inc.secAtJ I.G j ω) +
      Sat12Mix.planeAt lab Dl (Sat10Inc.secAtJ I.G j ω) *ᵥ u)
  IsA ω Cf Cv := TermCut I FI Fl hl hd lab Dl Dq ω Cf Cv
  IsD j ω Cd R := ω ∈ I.G.good ∧ Ch.Cq * |depQ I FI Fl hl j ω|⁻¹ *
    (‖omCLM (omK I.G hd)‖ * ‖absIn I.G hd (termQ I FI Fl hl ω)‖) ≤ Cd * Real.exp R
  IsE j ω Eh := IsEh I FI Fl hl hd j ω Eh ∧ piB FI _ (Fl (l + 1 + 1) hl (τB FI ω)).1 = τB FI ω
  IsX j ω d X := ω ∈ I.G.good ∧ d = Real.exp (-(j : ℝ)) ∧ X = toEn I.G hd (rows I.G 0 ω).1
  IsC j ω ω' θ := Sat16Mix.SrcCont I.G j ω ω' θ
  Ln j G Eh x₀ w A₀ src a κ₀ δ ζ' := Nonempty (LenRows I FI Fl hl hd Λ (p := p) u j G Eh x₀ w A₀ src
    a κ₀ δ ζ')

/-- **`lq Ω(v, T q) = D_j⁻¹ Ω(v, w)`** (tex 2066–2067, 4222–4226): the pairing with `T q`, `q` the
normal of a row, `w` the terminal representative, `lq` the bounded factor of the normalization -/
theorem depth_id {u j : ℕ} {G : PairGeo K.d K.d} (hΩ : G.Ω = omCLM (omK I.G hd))
    {ω : unitAreaLocus A} {T : En K.d ≃L[ℝ] En K.d} {q : En K.d}
    (hT : (mixSpec I FI Fl hl hd Λ lab Dl Dq p u).IsT j ω T)
    (hN : (mixSpec I FI Fl hl hd Λ lab Dl Dq p u).IsN j ω G q)
    (hg : ω ∈ I.G.good) :
    ∃ lq : ℝ, Ch.Cq⁻¹ ≤ |lq| ∧ ∀ v, lq * G.Ω v (T q) =
      (depQ I FI Fl hl j ω)⁻¹ * G.Ω v (absIn I.G hd (termQ I FI Fl hl ω)) := by
  obtain ⟨z, hz, -⟩ := existsUnique_isQj I FI Fl hl j ω
  obtain ⟨lq, h0, -, h1⟩ := hN z hz
  have hform : ∀ u v, G.Ω (T u) (T v) = G.Ω u v := fun u v => by
    obtain ⟨u', rfl⟩ := (toEn I.G hd).surjective u
    obtain ⟨v', rfl⟩ := (toEn I.G hd).surjective v
    rw [hT, hT, hΩ, form_toEn, form_toEn, I.G.ρ_symp]
  refine ⟨lq, h0, fun v => ?_⟩
  have e1 : G.Ω v (T q) = G.Ω (T.symm v) q := by
    rw [← hform (T.symm v) q, T.apply_symm_apply]
  have e2 : G.Ω (T.symm v) (absIn I.G hd z) = G.Ω v (T (absIn I.G hd z)) := by
    rw [← hform (T.symm v), T.apply_symm_apply]
  have e3 : G.Ω v (T (absIn I.G hd z)) =
      absOut I.G hd v ⬝ᵥ (I.G.V.J *ᵥ (I.G.ρabs (γint I.G j 0 ω) *ᵥ z)) := by
    obtain ⟨v', rfl⟩ := (toEn I.G hd).surjective v
    change G.Ω _ (T (toEn I.G hd (I.G.V.incl z))) = _
    rw [hT, hΩ, form_toEn, VModel.Ωf_apply, I.G.absP_ρ, VModel.absP_incl, absOut,
      LinearEquiv.symm_apply_apply]
  rw [e1, ← h1, e2, e3, hz.transport I FI Fl hl hg, hΩ, form_absIn, Matrix.mulVec_smul,
    dotProduct_smul, smul_eq_mul]

/-- **The forecast consequences of the record** (tex 4394–4404), proved: the transport preserves the
form and fixes its radical, and the rows of one alternative off the strip have volume at most `δ`.
`hΩ` (D): the form of the pair is the intersection form (`Sat9Mix.mixGeo`, by definition). -/
theorem mixSpec_sound (u j : ℕ) (G : PairGeo K.d K.d) (hΩ : G.Ω = omCLM (omK I.G hd)) :
    (mixSpec I FI Fl hl hd Λ lab Dl Dq p u).Sound j G where
  form := fun ω T hT u v => by
    obtain ⟨u', rfl⟩ := (toEn I.G hd).surjective u
    obtain ⟨v', rfl⟩ := (toEn I.G hd).surjective v
    rw [hT, hT, hΩ, form_toEn, form_toEn, I.G.ρ_symp]
  fix := fun ω T hT q hq => by
    obtain ⟨q', rfl⟩ := (toEn I.G hd).surjective q
    have hK : q' ∈ I.G.V.K := (I.G.V.mem_K_iff q').2 fun v => by
      rw [← form_toEn I.G hd, ← hΩ]; exact hq _
    rw [hT, I.G.ρ_K _ _ hK]
  perp := by
    rintro ω x q ⟨hx, hy⟩ hN
    obtain ⟨z, hz, -⟩ := existsUnique_isQj I FI Fl hl j ω
    have hB := IsQj.inB I FI Fl hl hz
    obtain ⟨lq, h0', -, h1⟩ := hN z hz
    have h0 : lq ≠ 0 := abs_pos.1 ((inv_pos.2 Ch.hCq).trans_le h0')
    have key : ∀ v : Fin I.G.V.dV → ℝ, I.G.V.absP v ⬝ᵥ (I.G.V.J *ᵥ z) = 0 →
        G.Ω (toEn I.G hd v) q = 0 := fun v hv => by
      have h2 := h1 (toEn I.G hd v)
      rw [hΩ, form_absIn, absOut, LinearEquiv.symm_apply_apply, hv, ← hΩ] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left h0
    rw [hx, hy]
    exact ⟨key _ hB.1, key _ hB.2⟩
  wedge := by
    rintro ω T x k C R hT ⟨hx, hy⟩ ⟨hg, h0, hj, hE, hC⟩ W hWx
    rw [hx, hy, hΩ] at hWx
    exact (wedgeGood_of_lifts Λ.cmp hg h0 hj hE hC).wedge I.G hd hT W hWx
  depth := by
    rintro ω T q V Cf Cv hT hN ⟨hTV, hV⟩ hA v
    obtain ⟨lq, h0, h1⟩ := depth_id I FI Fl hl hd Λ lab Dl Dq hΩ hT hN hA.good
    have hlq : 0 < |lq| := (inv_pos.2 Ch.hCq).trans_le h0
    -- the pairing of `V` with `q` is that of `T V` with `T q`
    have hform : G.Ω V q = G.Ω (T V) (T q) := by
      obtain ⟨u', rfl⟩ := (toEn I.G hd).surjective V
      obtain ⟨v', rfl⟩ := (toEn I.G hd).surjective q
      rw [hT, hT, hΩ, form_toEn, form_toEn, I.G.ρ_symp]
    have hlow := hA.low
    rw [← Sat12Mix.pair_of_termVec hd hTV hT hV hA.perp, ← hΩ] at hlow
    rw [hform]
    refine le_of_mul_le_mul_left ?_ hlq
    set D := |(depQ I FI Fl hl j ω)⁻¹| with hD
    have h2 : ∀ v, |lq| * |G.Ω v (T q)| =
        D * |G.Ω v (absIn I.G hd (termQ I FI Fl hl ω))| := fun v => by
      rw [← abs_mul, h1, abs_mul]
    have h3 := G.Ω.le_opNorm₂ v (absIn I.G hd (termQ I FI Fl hl ω))
    rw [Real.norm_eq_abs] at h3
    calc |lq| * |G.Ω v (T q)| = D * |G.Ω v (absIn I.G hd (termQ I FI Fl hl ω))| := h2 v
      _ ≤ D * (‖G.Ω‖ * ‖v‖ * (Cf * |G.Ω (T V) (absIn I.G hd (termQ I FI Fl hl ω))|)) := by
          have := h3.trans (mul_le_mul_of_nonneg_left hlow (by positivity))
          gcongr
      _ = ‖G.Ω‖ * ‖v‖ * Cf * (D * |G.Ω (T V) (absIn I.G hd (termQ I FI Fl hl ω))|) := by ring
      _ = _ := by rw [← h2 (T V)]; ring
  depthU := by
    rintro ω T q V Cf Cv Cd R hT hN ⟨hTV, hV⟩ hA ⟨hg, hDd⟩
    obtain ⟨lq, h0, h1⟩ := depth_id I FI Fl hl hd Λ lab Dl Dq hΩ hT hN hg
    have hlq : 0 < |lq| := (inv_pos.2 Ch.hCq).trans_le h0
    have hform : G.Ω V q = G.Ω (T V) (T q) := by
      obtain ⟨u', rfl⟩ := (toEn I.G hd).surjective V
      obtain ⟨v', rfl⟩ := (toEn I.G hd).surjective q
      rw [hT, hT, hΩ, form_toEn, form_toEn, I.G.ρ_symp]
    have hp := Sat12Mix.pair_of_termVec hd hTV hT hV hA.perp
    set w := absIn I.G hd (termQ I FI Fl hl ω) with hw
    have h3 := (omCLM (omK I.G hd)).le_opNorm₂
      (toEn I.G hd (Sat12Mix.mixAt lab Dl Dq (I.G.sec ω))) w
    rw [Real.norm_eq_abs, ← hp] at h3
    have h4 : |G.Ω (T V) w| ≤ ‖omCLM (omK I.G hd)‖ * Cv * ‖w‖ := by
      rw [hΩ]
      refine h3.trans ?_
      have := hA.up
      gcongr
    have h5 : |lq| * |G.Ω (T V) (T q)| ≤ |depQ I FI Fl hl j ω|⁻¹ *
        (‖omCLM (omK I.G hd)‖ * Cv * ‖w‖) := by
      rw [← abs_mul, h1, abs_mul, abs_inv]
      exact mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 (abs_nonneg _))
    have h6 : 1 ≤ Ch.Cq * |lq| := by
      have := mul_le_mul_of_nonneg_left h0 Ch.hCq.le
      rwa [mul_inv_cancel₀ Ch.hCq.ne'] at this
    have hCv : 0 ≤ Cv := (norm_nonneg _).trans hA.up
    rw [hform]
    calc |G.Ω (T V) (T q)| = 1 * |G.Ω (T V) (T q)| := (one_mul _).symm
      _ ≤ Ch.Cq * |lq| * |G.Ω (T V) (T q)| := mul_le_mul_of_nonneg_right h6 (abs_nonneg _)
      _ = Ch.Cq * (|lq| * |G.Ω (T V) (T q)|) := by ring
      _ ≤ Ch.Cq * (|depQ I FI Fl hl j ω|⁻¹ * (‖omCLM (omK I.G hd)‖ * Cv * ‖w‖)) :=
          mul_le_mul_of_nonneg_left h5 Ch.hCq.le
      _ = Ch.Cq * |depQ I FI Fl hl j ω|⁻¹ * (‖omCLM (omK I.G hd)‖ * ‖w‖) * Cv := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hDd hCv
  eperp := by
    rintro ω q Eh ⟨hE, hπ⟩ hN v hv
    obtain ⟨z, hz, -⟩ := existsUnique_isQj I FI Fl hl j ω
    obtain ⟨lq, h0', -, h1⟩ := hN z hz
    have h0 : lq ≠ 0 := abs_pos.1 ((inv_pos.2 Ch.hCq).trans_le h0')
    have h2 := h1 v
    rw [hΩ, form_absIn, ← absL_apply, hE.perpQ hπ hz hv, ← hΩ] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left h0
  pair := by
    rintro ω x y ⟨hx, hy⟩
    rw [hx, hy, hΩ, form_toEn]
    exact I.G.dev_area _
  cont := by
    rintro ω ω' T x y y' v c d X X' θ hC hT ⟨hx, hy⟩ ⟨hx', hy'⟩ ⟨hg, hd', -⟩ ⟨hg', -, -⟩ hc hyy hv z
    obtain ⟨v, rfl⟩ := (toEn I.G hd).surjective v
    have hn : ∀ u : Fin I.G.V.dV → ℝ, ‖u‖ ≤ ‖toEn I.G hd u‖ := fun u => by
      rw [norm_toEn]; exact Thm18.Sat9Len.norm_le_eucl u
    have e := hC.γint_eq hg hg' (v := v) (c := c) (by
        apply (toEn I.G hd).injective
        rw [← hx', hx, map_smul, map_add]) hc
      (by rw [hy, hy', ← map_sub] at hyy; exact (hn _).trans hyy)
      (by
        rw [hT, ← map_smul, hd', ← Real.exp_neg, neg_neg] at hv
        have h1 := (hn _).trans hv
        rwa [norm_smul, Real.norm_eq_abs, Real.abs_exp] at h1)
    rw [hT, e]
  term := by
    rintro ω T x y d X hT ⟨hx, -⟩ ⟨hg, hd', hX⟩
    rw [hx, hT, hX, hd', (rows_transport I.G j 0 hg).2, ← map_smul, smul_smul, ← Real.exp_add]
    simp
  jac := by
    rintro ω T k F c R hT ⟨hk, hJ⟩
    exact hJ.jac FI Λ.acmp hT
  back := by
    rintro ω T x d β hT ⟨-, hy⟩ ⟨hg, hdj, h0, hj, R, hE, hβ⟩ v hv
    rw [hy, hΩ] at hv
    exact (backGood_of_lifts Λ.cmp hg hdj h0 hj hE hβ).back I.G hd hT hv
  len := by
    rintro Eh x₀ w A₀ src a κ₀ δ ζ' qr hAc hN hIR hIE hPl ⟨R⟩ Rem hsub hRm hrem
    have hθ : 0 < Λ.cθ * Real.exp (-(Λ.D₁ * u)) := mul_pos Λ.hcθ (Real.exp_pos _)
    -- the pencil is bounded below at the remaining rows
    have hpen : ∀ t ∈ Rem, Real.exp (-(u : ℝ)) / 2 <
        ‖covCoord (absCov (omCLM (omK I.G hd)) (absIn I.G hd)
          (G.H₀ (cubeRow x₀ w t) + a • G.pv)) (Matrix.of (R.Ef t))‖ := by
      intro t ht
      set z := G.H₀ (cubeRow x₀ w t) + a • G.pv with hz
      have h1 := (hrem t ht).1
      have h2 := Λ.dist _ (R.hEf t (hsub ht)) (G.PK Eh (cubeRow x₀ w t)) (fun v hv =>
        mixSpec_dual (hIE t (hsub ht)).1 hΩ (hIR t (hsub ht)) (hPl t (hsub ht))
          (R.hrow t (hsub ht)).2.1 (Ch.hinj _ (R.hEf t (hsub ht))) (R.hrow t (hsub ht)).2.2 hv) z
      change G.dist' Eh (cubeRow x₀ w t) z ≤ _ at h2
      set P := ‖covCoord (absCov (omCLM (omK I.G hd)) (absIn I.G hd) z) (Matrix.of (R.Ef t))‖
        with hP
      have hB : 0 < ‖G.Br‖ := by
        rcases (norm_nonneg G.Br).eq_or_lt with h0 | h0
        · exfalso
          have h3 := R.hκ
          rw [← h0] at h1 h3
          simp only [zero_mul, mul_zero] at h1 h3
          linarith
        · exact h0
      have h3 : κ₀ < 2 * (‖G.Br‖ * (Λ.Cs * P)) :=
        h1.trans_le (by have := mul_le_mul_of_nonneg_left h2 hB.le; linarith)
      have h4 : ‖G.Br‖ * Λ.Cs * Real.exp (-(u : ℝ)) < ‖G.Br‖ * Λ.Cs * (2 * P) := by
        calc _ ≤ κ₀ := R.hκ
          _ < _ := h3
          _ = _ := by ring
      have h5 := lt_of_mul_lt_mul_left h4 (mul_pos hB Λ.hCs).le
      linarith
    refine (volume_le_of_chords Rem hRm (hsub.trans hAc) R.hh R.mm R.hmm
      (δ := R.h * (Λ.C * Real.exp (-Λ.c * u))) fun y hy => ?_).trans ?_
    · obtain ⟨Tt, B₁, -, h2, h3⟩ := Λ.chord u R.hu ζ' R.hres0 R.hres G.H₀ (omCLM (omK I.G hd)) G.pv
        a (absIn I.G hd) x₀ w A₀ R.Ef R.row (fun t => τB FI (src t)) qr R.h R.hh R.hgood
        (fun t ht => ⟨(R.hrow t ht).1, (R.hrow t ht).2.2⟩) R.hEf
        (fun t ht q' hq' => by
          obtain ⟨lq, -, h4, h5⟩ := hN t ht (Matrix.of (R.Ef t) *ᵥ q') (by
            have h6 := (R.hrow t ht).2.1
            rw [IsRepCoord, h6] at hq'
            exact hq')
          rw [hΩ] at h5
          exact ⟨lq, h4, h5⟩) R.hch R.hcb y (hsub hy)
      have hB0 : 0 < ‖covCoord (absCov (omCLM (omK I.G hd)) (absIn I.G hd)
          (G.H₀ (cubeRow x₀ w y) + a • G.pv)) (Matrix.of (R.Ef y))‖ :=
        (by positivity : (0 : ℝ) < Real.exp (-(u : ℝ)) / 2).trans (hpen y hy)
      refine chord_window_le Tt R.hh hB0 (η := 1 * Real.exp (-(u : ℝ)) *
        (Λ.cθ * Real.exp (-(Λ.D₁ * u))) / 2) ?_ h2 _ B₁ le_rfl
        {s | y + s • Pi.single 0 1 ∈ Rem} fun s hs hsI => ?_
      · have := mul_lt_mul_of_pos_right (hpen y hy) hθ
        linarith
      · refine h3 s hsI (hsub hs) ?_
        have := (hrem _ hs).2
        rwa [hΩ] at this
    · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal R.hδ

end Rows

end Sat10Mix
end RationalBilliards
