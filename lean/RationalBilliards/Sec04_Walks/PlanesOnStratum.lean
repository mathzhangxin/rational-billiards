/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.BackwardGeneric
import RationalBilliards.Sec04_Walks.FlatBundle
import RationalBilliards.Sec04_Walks.HullOrbit

/-!
# Section 4 on the stratum: the bundle of planes of `B`, Lemma 4.2 and Proposition 4.4

The Kontsevich–Zorich cocycle on `B_p = span(π x, π y)^⊥` in Hodge frames along the Borel
fundamental domain is a symplectic cocycle (`Cover.balCocycle`, `balCocycle_mul`). The flat bundle
of planes `(M̃ × Gr)/Γ` over the stratum with the setting of Section 4; Lemma 4.2, Proposition 4.4
and Corollary 4.5 along real times (`FlatBundle.ae_tendsto_backward_averages_real`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Manifold Matrix

namespace RationalBilliards

/-! ### Restriction of a `GrowthSetup` to a closed invariant subset -/

section Restrict

variable {Z ι : Type*} [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction SL(2, ℝ) Z]

/-- **Restriction of the growth setup to a closed invariant subset** (e.g. the planes of the
balanced space `B` inside the planes of `𝒱_a`): every field restricts; compactness of sublevel
sets because the subset is closed. -/
noncomputable def GrowthSetup.restrict (G : GrowthSetup Z ι) (p : SubMulAction SL(2, ℝ) Z)
    (hp : IsClosed (p : Set Z)) : GrowthSetup p ι where
  act_cont h := ((G.act_cont h).comp continuous_subtypeVal).subtype_mk _
  act_cont_u := (G.act_cont_u.comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  c h z := G.c h z.1
  c_mul h h' z := G.c_mul h h' z.1
  c_cont h := (G.c_cont h).comp continuous_subtypeVal
  c_cont_u := G.c_cont_u.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  Cc := G.Cc
  c_bdd_u s hs z := G.c_bdd_u s hs z.1
  c_bdd_a z := G.c_bdd_a z.1
  f a z := G.f a z.1
  f_lsc a L := (G.f_lsc a L).preimage continuous_subtypeVal
  a₀ := G.a₀
  f_proper L hL := hp.isClosedEmbedding_subtypeVal.isCompact_preimage (G.f_proper L hL)
  drift a := by
    obtain ⟨m, hm, B, hB, h⟩ := G.drift a
    exact ⟨m, hm, B, hB, fun z => h z.1⟩

end Restrict

/-! ### Averaging over one unit of backward diagonal time -/

section AvgBack

variable {Z : Type*} [MeasurableSpace Z] [MulAction SL(2, ℝ) Z]

/-- the average `∫₀¹ (a_{-t})_* ν dt` -/
noncomputable def avgBack (ν : Measure Z) : Measure Z :=
  ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod ν).map (fun p : ℝ × Z => SL2.aSL (-p.1) • p.2)

lemma isProbabilityMeasure_Ioc01 : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  ⟨by simp⟩

lemma avgBack_apply (hact : Measurable fun p : ℝ × Z => SL2.aSL (-p.1) • p.2)
    (ν : Measure Z) [SFinite ν] {B : Set Z} (hB : MeasurableSet B) :
    avgBack ν B = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ν ((fun z => SL2.aSL (-t) • z) ⁻¹' B) := by
  rw [avgBack, Measure.map_apply hact hB, Measure.prod_apply (hact hB)]
  rfl

lemma isProbabilityMeasure_avgBack (ν : Measure Z) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (avgBack ν) := by
  have := isProbabilityMeasure_Ioc01
  unfold avgBack
  infer_instance

lemma avgBack_map_u (hact : Measurable fun p : ℝ × Z => SL2.aSL (-p.1) • p.2)
    (hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z) (ν : Measure Z) [SFinite ν]
    (hν_u : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) (s : ℝ) :
    (avgBack ν).map (fun z => SL2.uSL s • z) = avgBack ν := by
  ext B hB
  rw [Measure.map_apply (hmeas _) hB, avgBack_apply hact ν (hmeas _ hB), avgBack_apply hact ν hB]
  refine lintegral_congr fun t => ?_
  have h : (fun z : Z => SL2.aSL (-t) • z) ⁻¹' ((fun z => SL2.uSL s • z) ⁻¹' B) =
      (fun z : Z => SL2.uSL (Real.exp (-2 * -t) * s) • z) ⁻¹'
        ((fun z => SL2.aSL (-t) • z) ⁻¹' B) := by
    ext z
    simp only [Set.mem_preimage, ← mul_smul, SL2.uSL_mul_aSL]
  rw [h, ← Measure.map_apply (hmeas _) (hmeas _ hB), hν_u]

lemma avgBack_map_a (hact : Measurable fun p : ℝ × Z => SL2.aSL (-p.1) • p.2)
    (hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z) (ν : Measure Z) [SFinite ν]
    (hν_a : ν.map (fun z => SL2.aSL 1 • z) = ν) (τ : ℝ) :
    (avgBack ν).map (fun z => SL2.aSL τ • z) = avgBack ν := by
  have hν_a' : ν.map (fun z => SL2.aSL (-1) • z) = ν := by
    conv_lhs => rw [← hν_a]
    rw [Measure.map_map (hmeas _) (hmeas _)]
    have e : ((fun z : Z => SL2.aSL (-1) • z) ∘ fun z => SL2.aSL 1 • z) = id := by
      funext z
      simp only [Function.comp_apply, ← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero,
        one_smul, id]
    rw [e, Measure.map_id]
  ext B hB
  rw [Measure.map_apply (hmeas _) hB, avgBack_apply hact ν (hmeas _ hB), avgBack_apply hact ν hB]
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ≥0∞, φ = fun t => ν ((fun z => SL2.aSL (-t) • z) ⁻¹' B) :=
    ⟨_, rfl⟩
  have hφm : Measurable φ := by
    rw [hφ]
    exact measurable_measure_prodMk_left (hact hB)
  have hper : Function.Periodic φ 1 := by
    intro t
    have h : (fun z : Z => SL2.aSL (-(t + 1)) • z) ⁻¹' B =
        (fun z : Z => SL2.aSL (-1) • z) ⁻¹' ((fun z => SL2.aSL (-t) • z) ⁻¹' B) := by
      ext z
      simp only [Set.mem_preimage, ← mul_smul, SL2.aSL_mul]
      ring_nf
    rw [hφ]
    change ν ((fun z : Z => SL2.aSL (-(t + 1)) • z) ⁻¹' B) = ν ((fun z => SL2.aSL (-t) • z) ⁻¹' B)
    rw [h, ← Measure.map_apply (hmeas _) (hmeas _ hB), hν_a']
  have h1 : ∀ t : ℝ, ν ((fun z : Z => SL2.aSL (-t) • z) ⁻¹' ((fun z => SL2.aSL τ • z) ⁻¹' B)) =
      φ (t + -τ) := by
    intro t
    rw [hφ]
    change _ = ν ((fun z : Z => SL2.aSL (-(t + -τ)) • z) ⁻¹' B)
    congr 1
    ext z
    simp only [Set.mem_preimage, ← mul_smul, SL2.aSL_mul]
    ring_nf
  have h2 : ∫⁻ t in Set.Ioc (0 : ℝ) 1, φ (t + -τ) = ∫⁻ t in Set.Ioc (-τ) (-τ + 1), φ t := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) (-τ)).setLIntegral_comp_preimage
      (measurableSet_Ioc (a := -τ) (b := -τ + 1)) hφm
    simpa [Set.preimage_add_const_Ioc] using h
  have h3 := (isAddFundamentalDomain_Ioc one_pos (-τ)).setLIntegral_eq
    (isAddFundamentalDomain_Ioc one_pos 0) φ (by
      rintro ⟨g, n, rfl⟩ x
      change φ (n • (1 : ℝ) + x) = φ x
      rw [add_comm]
      exact hper.zsmul n x)
  simp only [h1, h2, ← hφ]
  simpa using h3

end AvgBack

namespace Thm18

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-- The balanced space `B_p = span(π x, π y)^⊥` (symplectic complement) at `p`, in absolute
coordinates. -/
def inB (p : G.Mt) (v : Fin G.V.N → ℝ) : Prop :=
  G.V.absP (G.dev p).1 ⬝ᵥ (G.V.J *ᵥ v) = 0 ∧ G.V.absP (G.dev p).2 ⬝ᵥ (G.V.J *ᵥ v) = 0

lemma inB_smul {h : SL(2, ℝ)} {p : G.Mt} {v : Fin G.V.N → ℝ} (hv : G.inB p v) :
    G.inB (h • p) v := by
  obtain ⟨h1, h2⟩ := hv
  rw [inB, G.dev_smul]
  simp only [prodMatTwoRealAct_apply, map_add, map_smul, add_dotProduct, smul_dotProduct, h1, h2,
    smul_zero, add_zero, and_self]

lemma inB_deck {γ : G.Γ} {p : G.Mt} {v : Fin G.V.N → ℝ} (hv : G.inB (γ • p) v) :
    G.inB p ((G.ρabs γ)⁻¹ *ᵥ v) := by
  obtain ⟨h1, h2⟩ := hv
  have hu := G.isUnit_ρabs γ
  have key : ∀ a : Fin G.V.N → ℝ, a ⬝ᵥ (G.V.J *ᵥ ((G.ρabs γ)⁻¹ *ᵥ v)) =
      (G.ρabs γ *ᵥ a) ⬝ᵥ (G.V.J *ᵥ v) := by
    intro a
    have hs := G.ρabs_symp γ
    have e : G.V.J * (G.ρabs γ)⁻¹ = (G.ρabs γ).transpose * G.V.J := by
      calc G.V.J * (G.ρabs γ)⁻¹ = (G.ρabs γ).transpose * G.V.J * G.ρabs γ * (G.ρabs γ)⁻¹ := by
            rw [hs]
        _ = (G.ρabs γ).transpose * G.V.J := by
            rw [Matrix.mul_assoc _ (G.ρabs γ), Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  simp only [G.dev_deck, G.absP_ρ] at h1 h2
  exact ⟨(key _).trans h1, (key _).trans h2⟩

/-- The two pairings cutting out `B_p`. -/
def bPair (p : G.Mt) : (Fin G.V.N → ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun v := (G.V.absP (G.dev p).1 ⬝ᵥ (G.V.J *ᵥ v), G.V.absP (G.dev p).2 ⬝ᵥ (G.V.J *ᵥ v))
  map_add' v w := by simp [Matrix.mulVec_add, dotProduct_add]
  map_smul' c v := by simp [Matrix.mulVec_smul, dotProduct_smul]

lemma mem_ker_bPair (p : G.Mt) (v : Fin G.V.N → ℝ) : v ∈ LinearMap.ker (G.bPair p) ↔ G.inB p v := by
  simp [bPair, inB, Prod.ext_iff]

private lemma absJ_eq (v w : Fin G.V.dV → ℝ) :
    G.V.absP v ⬝ᵥ (G.V.J *ᵥ G.V.absP w) = G.V.Ωf v w := rfl

private lemma Ωf_anti (v w : Fin G.V.dV → ℝ) : G.V.Ωf w v = -G.V.Ωf v w := by
  have h := G.V.Ωf_self (v + w)
  simp only [map_add, LinearMap.add_apply, G.V.Ωf_self, zero_add, add_zero] at h
  linarith

lemma range_bPair (p : G.Mt) : LinearMap.range (G.bPair p) = ⊤ := by
  refine LinearMap.range_eq_top.2 fun st => ⟨st.1 • G.V.absP (G.dev p).2 -
    st.2 • G.V.absP (G.dev p).1, ?_⟩
  have h1 := G.dev_area p
  have h2 := G.Ωf_anti (G.dev p).1 (G.dev p).2
  have h3 := G.V.Ωf_self (G.dev p).1
  have h4 := G.V.Ωf_self (G.dev p).2
  simp only [bPair, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_sub, Matrix.mulVec_smul,
    dotProduct_sub, dotProduct_smul, absJ_eq, h1, h2, h3, h4, smul_eq_mul]
  ext <;> simp

lemma finrank_ker_bPair (p : G.Mt) :
    Module.finrank ℝ (LinearMap.ker (G.bPair p)) + 2 = G.V.N := by
  have h := LinearMap.finrank_range_add_finrank_ker (G.bPair p)
  rw [G.range_bPair, finrank_top, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fin_fun] at h
  omega

lemma bframe_injective (p : G.Mt) : Function.Injective (G.bframe p).mulVec := by
  intro c c' hc
  have h := congrArg (((G.bframe p).transpose * G.hodgeG p) *ᵥ ·) hc
  simpa only [Matrix.mulVec_mulVec, G.bframe_orth, Matrix.one_mulVec] using h

/-- The Hodge-orthonormal frame `bframe p` spans `B_p` (dimension count). -/
lemma range_bframe (p : G.Mt) :
    LinearMap.range (G.bframe p).mulVecLin = LinearMap.ker (G.bPair p) := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨c, rfl⟩
    rw [G.mem_ker_bPair]
    exact G.bframe_perp p c
  · rw [LinearMap.finrank_range_of_inj (G.bframe_injective p), Module.finrank_fin_fun]
    have := G.finrank_ker_bPair p
    omega

/-- `Ψ_B Ψ_Bᵀ H` is the identity on `B_p`. -/
lemma bframe_proj {p : G.Mt} {v : Fin G.V.N → ℝ} (hv : G.inB p v) :
    G.bframe p *ᵥ (((G.bframe p).transpose * G.hodgeG p) *ᵥ v) = v := by
  rw [← G.mem_ker_bPair, ← G.range_bframe] at hv
  obtain ⟨c, rfl⟩ := hv
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, G.bframe_orth, Matrix.mul_one]

private lemma mat_ext' {n k : ℕ} {M M' : Matrix (Fin n) (Fin k) ℝ} (h : ∀ c, M *ᵥ c = M' *ᵥ c) :
    M = M' := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa using this

lemma ρabs_inv (γ : G.Γ) : G.ρabs γ⁻¹ = (G.ρabs γ)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← G.ρabs_mul, inv_mul_cancel, G.ρabs_one]

lemma ρabs_inv_symp (γ : G.Γ) : (G.ρabs γ⁻¹).transpose * G.V.J * G.ρabs γ⁻¹ = G.V.J :=
  G.ρabs_symp γ⁻¹

/-- The frame of `B` at the base point `s(x)` is carried by the deck matrix into `B` at
`s(h x)`. -/
lemma inB_transport (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ G.good)
    (c : Fin (G.V.N - 2) → ℝ) :
    G.inB (G.sec (h • x)) (G.ρabs (G.deckElt h x)⁻¹ *ᵥ (G.bframe (G.sec x) *ᵥ c)) := by
  have h1 : G.inB (h • G.sec x) (G.bframe (G.sec x) *ᵥ c) := G.inB_smul (G.bframe_perp _ c)
  rw [← G.deckElt_spec h hx] at h1
  rw [G.ρabs_inv]
  exact G.inB_deck h1

/-- `Ψ_B(s(h x)) A_B(h, x) = ρ_abs(γ(h, x))⁻¹ Ψ_B(s x)` on the good locus. -/
lemma bframe_mul_balCocycle (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ G.good) :
    G.bframe (G.sec (h • x)) * G.balCocycle h x =
      G.ρabs (G.deckElt h x)⁻¹ * G.bframe (G.sec x) := by
  refine mat_ext' fun c => ?_
  have hp := G.bframe_proj (G.inB_transport h hx c)
  simp only [Matrix.mulVec_mulVec] at hp
  simp only [balCocycle, hx, ite_true]
  rw [← hp]
  simp only [Matrix.mul_assoc]

lemma balCocycle_eq_of_bframe_mul {h : SL(2, ℝ)} {x : unitAreaLocus A}
    {M : Matrix (Fin (G.V.N - 2)) (Fin (G.V.N - 2)) ℝ}
    (hM : G.bframe (G.sec (h • x)) * M = G.bframe (G.sec (h • x)) * G.balCocycle h x) :
    M = G.balCocycle h x := by
  have e : ∀ M' : Matrix (Fin (G.V.N - 2)) (Fin (G.V.N - 2)) ℝ,
      M' = ((G.bframe (G.sec (h • x))).transpose * G.hodgeG (G.sec (h • x))) *
        (G.bframe (G.sec (h • x)) * M') := by
    intro M'
    rw [← Matrix.mul_assoc, G.bframe_orth, Matrix.one_mul]
  rw [e M, hM, ← e]

/-- **The cocycle identity of `balCocycle`** (field `A_mul` of `HullSetup`): uses the flat
invariance of `B` (`inB_smul`, `inB_deck`) and the dimension count `range_bframe`. -/
theorem balCocycle_mul (h₁ h₂ : SL(2, ℝ)) (x : unitAreaLocus A) :
    G.balCocycle (h₁ * h₂) x = G.balCocycle h₁ (h₂ • x) * G.balCocycle h₂ x := by
  by_cases hx : x ∈ G.good
  · have hx2 : h₂ • x ∈ G.good := (G.smul_mem_good_iff h₂ x).2 hx
    symm
    refine G.balCocycle_eq_of_bframe_mul ?_
    rw [G.bframe_mul_balCocycle _ hx, mul_smul, ← Matrix.mul_assoc,
      G.bframe_mul_balCocycle _ hx2, Matrix.mul_assoc, G.bframe_mul_balCocycle _ hx,
      ← Matrix.mul_assoc, ← G.ρabs_mul, ← mul_inv_rev, G.deckElt_mul h₁ h₂ hx]
  · have hx2 : h₂ • x ∉ G.good := fun h => hx ((G.smul_mem_good_iff h₂ x).1 h)
    simp only [balCocycle, hx, hx2, ite_false, Matrix.mul_one]

theorem balCocycle_one (x : unitAreaLocus A) : G.balCocycle 1 x = 1 := by
  by_cases hx : x ∈ G.good
  · simp only [balCocycle, hx, ite_true, G.deckElt_one, inv_one, G.ρabs_one, Matrix.mul_one,
      one_smul, G.bframe_orth]
  · simp only [balCocycle, hx, ite_false]

/-- The cocycle on `B` is symplectic for `Jb` (field `A_symp` of `HullSetup`). -/
theorem balCocycle_symp (h : SL(2, ℝ)) (x : unitAreaLocus A) :
    (G.balCocycle h x).transpose * G.V.Jb * G.balCocycle h x = G.V.Jb := by
  by_cases hx : x ∈ G.good
  · have e := G.bframe_mul_balCocycle h hx
    calc (G.balCocycle h x).transpose * G.V.Jb * G.balCocycle h x
        = (G.bframe (G.sec (h • x)) * G.balCocycle h x).transpose * G.V.J *
            (G.bframe (G.sec (h • x)) * G.balCocycle h x) := by
          rw [← G.bframe_symp (G.sec (h • x)), Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = (G.bframe (G.sec x)).transpose *
            ((G.ρabs (G.deckElt h x)⁻¹).transpose * G.V.J * G.ρabs (G.deckElt h x)⁻¹) *
            G.bframe (G.sec x) := by
          rw [e, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = G.V.Jb := by rw [G.ρabs_inv_symp, G.bframe_symp]
  · simp only [balCocycle, hx, ite_false, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

lemma measurableSet_good : MeasurableSet G.good :=
  G.measurableSet_Ωs.inter Measure.isClosed_support.measurableSet

private lemma measurable_uact :
    Measurable fun p : ℝ × unitAreaLocus A => SL2.uSL p.1 • p.2 :=
  ((SL2.continuous_uSL.comp continuous_fst).smul continuous_snd).measurable

/-- The deck element of `u_s` at `x` depends measurably on `(s, x)` (for the discrete
σ-algebra on the countable deck group). -/
lemma measurable_deckElt_u :
    Measurable[_, ⊤] fun p : ℝ × unitAreaLocus A => G.deckElt (SL2.uSL p.1) p.2 := by
  let _ : MeasurableSpace G.Γ := ⊤
  refine measurable_to_countable' fun γ => ?_
  have hf : Measurable fun p : ℝ × unitAreaLocus A => γ • G.sec (SL2.uSL p.1 • p.2) :=
    (G.deck_cont γ).measurable.comp (G.sec_meas.comp measurable_uact)
  have hg : Measurable fun p : ℝ × unitAreaLocus A => SL2.uSL p.1 • G.sec p.2 :=
    G.act_cont.measurable.comp
      ((SL2.continuous_uSL.comp continuous_fst).measurable.prodMk
        (G.sec_meas.comp measurable_snd))
  have hgood : MeasurableSet {p : ℝ × unitAreaLocus A | p.2 ∈ G.good} :=
    measurable_snd G.measurableSet_good
  have e : (fun p : ℝ × unitAreaLocus A => G.deckElt (SL2.uSL p.1) p.2) ⁻¹' {γ} =
      ({p | p.2 ∈ G.good} ∩ {p | γ • G.sec (SL2.uSL p.1 • p.2) = SL2.uSL p.1 • G.sec p.2}) ∪
        ({p | p.2 ∈ G.good}ᶜ ∩ {_p | γ = 1}) := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_compl_iff]
    by_cases hp : p.2 ∈ G.good
    · simp only [hp, true_and, not_true_eq_false, false_and, or_false]
      exact ⟨fun h => h ▸ G.deckElt_spec _ hp, fun h => G.deckElt_unique hp h⟩
    · simp only [hp, false_and, not_false_eq_true, true_and, false_or, deckElt, ↓reduceDIte]
      exact eq_comm
  rw [e]
  exact (hgood.inter (measurableSet_eq_fun hf hg)).union
    (hgood.compl.inter (MeasurableSet.const _))

/-- The cocycle on `B` along the unipotent flow is jointly measurable (field `A_meas_u`). -/
theorem measurable_balCocycle_u :
    Measurable fun p : ℝ × unitAreaLocus A => G.balCocycle (SL2.uSL p.1) p.2 := by
  classical
  have hρ : Measurable fun p : ℝ × unitAreaLocus A =>
      G.ρabs (G.deckElt (SL2.uSL p.1) p.2)⁻¹ :=
    (measurable_from_top (f := fun γ : G.Γ => G.ρabs γ⁻¹)).comp G.measurable_deckElt_u
  have hq : Measurable fun p : ℝ × unitAreaLocus A => G.sec (SL2.uSL p.1 • p.2) :=
    G.sec_meas.comp measurable_uact
  have hM : Measurable fun p : ℝ × unitAreaLocus A =>
      (G.bframe (G.sec (SL2.uSL p.1 • p.2))).transpose * G.hodgeG (G.sec (SL2.uSL p.1 • p.2)) *
        G.ρabs (G.deckElt (SL2.uSL p.1) p.2)⁻¹ * G.bframe (G.sec p.2) :=
    measurable_matrix_mul (measurable_matrix_mul (measurable_matrix_mul
      (measurable_matrix_transpose (G.bframe_meas.comp hq))
      (G.hodgeG_cont.measurable.comp hq)) hρ) (G.bframe_meas.comp (G.sec_meas.comp measurable_snd))
  have e : (fun p : ℝ × unitAreaLocus A => G.balCocycle (SL2.uSL p.1) p.2) =
      Set.piecewise {p | p.2 ∈ G.good} (fun p : ℝ × unitAreaLocus A =>
        (G.bframe (G.sec (SL2.uSL p.1 • p.2))).transpose *
          G.hodgeG (G.sec (SL2.uSL p.1 • p.2)) *
          G.ρabs (G.deckElt (SL2.uSL p.1) p.2)⁻¹ * G.bframe (G.sec p.2)) (fun _ => 1) := by
    funext p
    by_cases hp : p.2 ∈ G.good
    · simp [balCocycle, hp, Set.piecewise]
    · simp [balCocycle, hp, Set.piecewise]
  rw [e]
  exact hM.piecewise (measurable_snd G.measurableSet_good) measurable_const

/-- The deck matrices carry `B_p` onto `B_{γ p}`. -/
lemma inB_deck_iff (γ : G.Γ) (p : G.Mt) (w : Fin G.V.N → ℝ) :
    G.inB (γ • p) (G.ρabs γ *ᵥ w) ↔ G.inB p w := by
  have key : ∀ a : Fin G.V.N → ℝ,
      (G.ρabs γ *ᵥ a) ⬝ᵥ (G.V.J *ᵥ (G.ρabs γ *ᵥ w)) = a ⬝ᵥ (G.V.J *ᵥ w) := by
    intro a
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, G.ρabs_symp, dotProduct_comm]
  simp only [inB, G.dev_deck, G.absP_ρ, key]

/-- The plane `P` at `p` lies in `B_p`. -/
def planeInB {k : ℕ} (z : G.Mt × FlatGr.Gr G.V.N k) : Prop := ∀ v, G.inB z.1 (z.2.1 *ᵥ v)

lemma planeInB_deck {k : ℕ} (γ : G.Γ) (z : G.Mt × FlatGr.Gr G.V.N k) :
    G.planeInB (γ • z) ↔ G.planeInB z := by
  obtain ⟨p, P⟩ := z
  have hρ := G.isUnit_ρabs γ
  change (∀ v, G.inB (γ • p) (FlatGr.push (G.ρabs γ) P.1 *ᵥ v)) ↔ ∀ v, G.inB p (P.1 *ᵥ v)
  constructor
  · intro h v
    have h1 := h (G.ρabs γ *ᵥ (P.1 *ᵥ v))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      FlatGr.push_mul_self hρ P.2.1, ← Matrix.mulVec_mulVec] at h1
    exact (G.inB_deck_iff γ p _).1 h1
  · intro h v
    rw [FlatGr.push_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact (G.inB_deck_iff γ p _).2 (h _)

lemma planeInB_smul {k : ℕ} (h : SL(2, ℝ)) (p : G.Mt) (P : FlatGr.Gr G.V.N k) :
    G.planeInB (h • p, P) ↔ G.planeInB (p, P) := by
  refine ⟨fun H v => ?_, fun H v => G.inB_smul (H v)⟩
  have := G.inB_smul (h := h⁻¹) (H v)
  rwa [inv_smul_smul] at this

lemma isClosed_planeInB (k : ℕ) : IsClosed {z : G.Mt × FlatGr.Gr G.V.N k | G.planeInB z} := by
  have ha := G.V.absP.continuous_of_finiteDimensional
  have hP : ∀ v, Continuous fun z : G.Mt × FlatGr.Gr G.V.N k => G.V.J *ᵥ (z.2.1 *ᵥ v) :=
    fun v => continuous_const.matrix_mulVec
      ((continuous_subtypeVal.comp continuous_snd).matrix_mulVec continuous_const)
  have e : {z : G.Mt × FlatGr.Gr G.V.N k | G.planeInB z} = ⋂ v : Fin G.V.N → ℝ,
      ({z | G.V.absP (G.dev z.1).1 ⬝ᵥ (G.V.J *ᵥ (z.2.1 *ᵥ v)) = 0} ∩
        {z | G.V.absP (G.dev z.1).2 ⬝ᵥ (G.V.J *ᵥ (z.2.1 *ᵥ v)) = 0}) := by
    ext z
    simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq, planeInB, inB]
  rw [e]
  refine isClosed_iInter fun v => (isClosed_eq ?_ continuous_const).inter
    (isClosed_eq ?_ continuous_const)
  · exact (ha.comp (continuous_fst.comp (G.dev_cont.comp continuous_fst))).dotProduct (hP v)
  · exact (ha.comp (continuous_snd.comp (G.dev_cont.comp continuous_fst))).dotProduct (hP v)

namespace FlatBundle

variable {G} (I : FlatInputs G) (k : ℕ)

/-- **The sub-bundle of planes of the balanced space `B`** inside the flat bundle of planes of
`𝒱_a` (`B_p` is determined by the developed rows at `p`; it is invariant under `SL(2, ℝ)` and
carried by the deck matrices onto `B_{γ p}`). -/
noncomputable def bSub : SubMulAction SL(2, ℝ) (FlatBundle I k) where
  carrier := mk I k '' {z | G.planeInB z}
  smul_mem' h := by
    rintro _ ⟨⟨p, P⟩, hz, rfl⟩
    exact ⟨(h • p, P), (G.planeInB_smul h p P).2 hz, rfl⟩

lemma mem_bSub_mk (z : G.Mt × FlatGr.Gr G.V.N k) : mk I k z ∈ bSub I k ↔ G.planeInB z := by
  refine ⟨?_, fun hz => ⟨z, hz, rfl⟩⟩
  rintro ⟨z', hz', he⟩
  obtain ⟨γ, hγ⟩ := Quotient.exact he
  have hγ' : γ • z = z' := hγ
  rw [← hγ'] at hz'
  exact (G.planeInB_deck γ z).1 hz'

lemma isClosed_bSub : IsClosed (bSub I k : Set (FlatBundle I k)) := by
  rw [← (isOpenQuotientMap_mk I k).isQuotientMap.isClosed_preimage]
  have e : mk I k ⁻¹' (bSub I k : Set (FlatBundle I k)) = {z | G.planeInB z} := by
    ext z
    exact mem_bSub_mk I k z
  rw [e]
  exact G.isClosed_planeInB k

/-- **The `GrowthSetup` on the bundle of `k`-planes of `B`** (Lemma 4.2: "On the bundle of
`l`-planes", planes `F ⊂ B`). -/
noncomputable def bGrowthSetup {ι : Type*} (Nset : ι → Set (unitAreaLocus A))
    (F : ι → unitAreaLocus A → ℝ≥0∞) (hF : ∀ a, IsRegularHeight (Nset a) (F a)) (a₀ : ι) :
    GrowthSetup (bSub I k) ι :=
  (growthSetup I k Nset F hF a₀).restrict (bSub I k) (isClosed_bSub I k)

end FlatBundle

namespace FlatBundle

variable {G : Cover (g := g) (κ := κ) μ} (I : FlatInputs G) (k : ℕ)

/-- **The classification step (Lemma 2.3) on the flat bundle** (tex 1500–1503: "By the
classification, countability and the avoidance of proper loci, this average projects to `μ`"). A
probability measure on the bundle of planes, invariant under `U` and the diagonal group, giving no
mass to the sets where the pulled-back regularized heights of the loci of `𝒜_M` are infinite,
projects to `μ`. Proved from `BackwardMoments.classification` with the cited theorems [EMM15, Thm
1.3, Prop 2.16] (axioms of `Axioms/External.lean`); `hdec`, `hdich`, `huniq` are the hypotheses of
Lemma
2.3. -/
theorem map_proj_eq (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
    (hF : ∀ a, IsRegularHeight a.1 (F a))
    (ν : Measure (FlatBundle I k)) [IsProbabilityMeasure ν]
    (hU : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν)
    (hA : ∀ t : ℝ, ν.map (fun z => SL2.aSL t • z) = ν)
    (hN : ∀ a, ν {z | F a (proj I k z) = ∞} = 0) :
    ν.map (proj I k) = μ := by
  have hpm : Measurable (proj I k) := (continuous_proj I k).measurable
  have hact : ∀ h : SL(2, ℝ), Measurable fun z : FlatBundle I k => h • z := fun h =>
    (continuous_const_smul h).measurable
  have hact' : ∀ h : SL(2, ℝ), Measurable fun y : unitAreaLocus A => h • y := fun h =>
    (continuous_const_smul h).measurable
  have hmapsmul : ∀ h : SL(2, ℝ), ν.map (fun z => h • z) = ν →
      (ν.map (proj I k)).map (fun y => h • y) = ν.map (proj I k) := by
    intro h hh
    rw [Measure.map_map (hact' h) hpm]
    have e : ((fun y : unitAreaLocus A => h • y) ∘ proj I k) =
        proj I k ∘ fun z => h • z := funext fun z => (proj_smul I k h z).symm
    rw [e, ← Measure.map_map hpm (hact h), hh]
  have hprob : IsProbabilityMeasure (ν.map (proj I k)) := inferInstance
  refine (BackwardMoments.classification 𝔐 x₀ μ hμ herg SL2.upperTriangular (fun _ hp => hp)
    (BackwardMoments.emm15Thm13_upperTriangular hg hκ 𝔐) hdec
    (BackwardMoments.lociCountable hg hκ 𝔐) hdich huniq (ν.map (proj I k)) ?_
    (fun σ => hmapsmul _ (hU σ)) (fun t => hmapsmul _ (hA t)) ?_)
  · rw [Measure.map_apply hpm (isClosed_closure.measurableSet.compl)]
    have e : proj I k ⁻¹' (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = ∅ := by
      ext z
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not, ← hsupp]
      exact proj_mem_support I k z
    rw [e, measure_empty]
  · intro N hNmem
    have hFm : Measurable (F ⟨N, hNmem⟩) := (hF ⟨N, hNmem⟩).lsc.measurable
    have hsub : N ⊆ {y | F ⟨N, hNmem⟩ y = ∞} := fun y hy =>
      ((hF ⟨N, hNmem⟩).eq_top_iff y).2 hy
    refine le_antisymm ((measure_mono hsub).trans ?_) zero_le
    have hme : MeasurableSet {y | F ⟨N, hNmem⟩ y = ∞} := hFm (measurableSet_singleton ∞)
    rw [Measure.map_apply hpm hme]
    exact (hN ⟨N, hNmem⟩).le

/-- **The classification of the invariant measures** for the bundle of `k`-planes of `B` with the
regularized heights of the loci of `𝒜_M` (Lemma 2.1), projection `[p, P] ↦ pr p`, and the
`HullSetup` of the stratum: derived from Lemma 2.3's classification (`map_proj_eq`). -/
theorem hclass_bGrowthSetup (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
    (hF : ∀ a, IsRegularHeight a.1 (F a)) (a₀ : 𝔐.excludedLoci x₀) :
    ∀ ν' : Measure (bSub I k), IsProbabilityMeasure ν' →
      (∀ t : ℝ, ν'.map (fun z => SL2.uSL t • z) = ν') →
      (∀ t : ℝ, ν'.map (fun z => SL2.aSL t • z) = ν') →
      ν'.map (fun z => (-1 : SL(2, ℝ)) • z) = ν' →
      (∀ a, ν' {z | (bGrowthSetup I k (fun a => a.1) F hF a₀).f a z = ∞} = 0) →
      ν'.map (fun z => proj I k z.1) = μ := by
  intro ν' hν' hU hA _ hN
  have hval : Measurable (Subtype.val : bSub I k → FlatBundle I k) := measurable_subtypeVal
  have hmapsmul : ∀ h : SL(2, ℝ), ν'.map (fun z => h • z) = ν' →
      (ν'.map Subtype.val).map (fun z => h • z) = ν'.map Subtype.val := by
    intro h hh
    have hc : Continuous fun z : bSub I k => h • z := continuous_const_smul h
    rw [Measure.map_map (continuous_const_smul h).measurable hval]
    have e : ((fun z : FlatBundle I k => h • z) ∘ Subtype.val) =
        Subtype.val ∘ fun z : bSub I k => h • z := rfl
    rw [e, ← Measure.map_map hval hc.measurable, hh]
  have h := map_proj_eq I k hg hκ 𝔐 x₀ hμ herg hsupp hdec hdich huniq F hF (ν'.map Subtype.val)
    (fun t => hmapsmul _ (hU t)) (fun t => hmapsmul _ (hA t)) (fun a => ?_)
  · rw [Measure.map_map (continuous_proj I k).measurable hval] at h
    exact h
  · have hFm : Measurable fun z : FlatBundle I k => F a (proj I k z) :=
      (hF a).lsc.measurable.comp (continuous_proj I k).measurable
    have hme : MeasurableSet {z : FlatBundle I k | F a (proj I k z) = ∞} :=
      hFm (measurableSet_singleton ∞)
    rw [Measure.map_apply hval hme]
    exact hN a

end FlatBundle

end Cover
variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

lemma isUnit_det_Jb (V : VModel) : IsUnit V.Jb.det := by
  have h := congrArg Matrix.det V.Jb_orth
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact IsUnit.of_mul_eq_one _ h

/-- **`HullSetup` on the stratum**: the affine invariant measure `μ` on the unit-area locus, the
Kontsevich–Zorich cocycle on the balanced space `B` in the Hodge frames `bframe` along the Borel
fundamental domain (`Cover.balCocycle`, a strict cocycle by `balCocycle_mul`), symplectic for
`Jb`, with the hull property [EFW18, Thm 1.2(1)] (`StratumInputs.hull`). -/
noncomputable def StratumInputs.hullSetup {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) :
    HullSetup (unitAreaLocus A) (I.G.V.N - 2) where
  μ := μ
  prob := hμ.isProbabilityMeasure
  pres h := by
    have := hμ.smulInvariantMeasure_sl2
    exact measurePreserving_smul h μ
  meas_u := ((SL2.continuous_uSL.comp continuous_fst).smul continuous_snd).measurable
  J := I.G.V.Jb
  J_anti := I.G.V.Jb_anti
  J_det := isUnit_det_Jb I.G.V
  A := I.G.balCocycle
  A_one := I.G.balCocycle_one
  A_mul := I.G.balCocycle_mul
  A_symp := I.G.balCocycle_symp
  A_meas_u := I.G.measurable_balCocycle_u
  hull := I.hull

/-! ### The rate hypothesis of the growth lemma on the stratum -/

lemma negOne_eq_rSL_pi : (-1 : SL(2, ℝ)) = SL2.rSL Real.pi := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SL2.rSL, SL2.r]

/-- The loci of `𝒜_M` are invariant, so the sets where their heights are infinite are
invariant. -/
lemma excludedLoci_smul_iff {𝔐 : SurfaceModel g κ A} {x₀ : unitAreaLocus A}
    (a : 𝔐.excludedLoci x₀) (h : SL(2, ℝ)) (y : unitAreaLocus A) : h • y ∈ a.1 ↔ y ∈ a.1 := by
  rcases a.2 with ha | ⟨ha, -⟩
  · rw [ha]; simp
  · refine ⟨fun hy => ?_, fun hy => ha.smul_mem h hy⟩
    have := ha.smul_mem h⁻¹ hy
    rwa [inv_smul_smul] at this

namespace Cover.FlatBundle

variable (k : ℕ)

/-- **The mean of the time-averaged test function** (Corollary 4.5, tex 1610–1612: "For
continuous time use the test function `∫₀¹ h(a_t ·) dt`"; and tex 1500–1504).  For a probability
measure `ν` on the bundle invariant under `U` and `a_1` and avoiding the loci, the average
`∫₀¹ (a_{-t})_* ν dt` is invariant under `U` and the whole diagonal group and avoids the loci, so it
projects to `μ` by the classification (Lemma 2.3); hence the time-averaged base function
`h₁ = ∫₀¹ h(π(a_{-t} ·)) dt` has `ν`-mean `μ(h)`. -/
theorem integral_timeAvg_eq {G : Cover (g := g) (κ := κ) μ} (FI : FlatInputs G)
    (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
    (hF : ∀ a, IsRegularHeight a.1 (F a))
    (h₀ : unitAreaLocus A → ℝ) (hh₀ : Measurable h₀) {b : ℝ} (hb : ∀ y, |h₀ y| ≤ b)
    (ν : Measure (FlatBundle FI k)) [IsProbabilityMeasure ν]
    (hU : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν)
    (hA : ν.map (fun z => SL2.aSL 1 • z) = ν)
    (hN : ∀ a, ν {z | F a (proj FI k z) = ∞} = 0) :
    ∫ z, (∫ t in (0 : ℝ)..1, h₀ (proj FI k (SL2.aSL (-t) • z))) ∂ν = ∫ y, h₀ y ∂μ := by
  have hmeas : ∀ g : SL(2, ℝ), Measurable fun z : FlatBundle FI k => g • z := fun g =>
    (continuous_const_smul g).measurable
  have hactc : Continuous fun p : ℝ × FlatBundle FI k => SL2.aSL (-p.1) • p.2 :=
    (SL2.continuous_aSL.comp continuous_fst.neg).smul continuous_snd
  have hact := hactc.measurable
  have hpm : Measurable (proj FI k) := (continuous_proj FI k).measurable
  have hprob := isProbabilityMeasure_avgBack ν
  have hNb : ∀ a, avgBack ν {z | F a (proj FI k z) = ∞} = 0 := by
    intro a
    have hFm : Measurable fun z : FlatBundle FI k => F a (proj FI k z) :=
      (hF a).lsc.measurable.comp hpm
    have hme : MeasurableSet {z : FlatBundle FI k | F a (proj FI k z) = ∞} :=
      hFm (measurableSet_singleton ∞)
    rw [avgBack_apply hact ν hme]
    have e : ∀ t : ℝ, (fun z : FlatBundle FI k => SL2.aSL (-t) • z) ⁻¹'
        {z | F a (proj FI k z) = ∞} = {z | F a (proj FI k z) = ∞} := by
      intro t
      ext z
      simp only [mem_preimage, mem_ofPred_eq, proj_smul, (hF a).eq_top_iff]
      exact excludedLoci_smul_iff a _ _
    simp only [e, hN a, lintegral_zero]
  have hproj := map_proj_eq FI k hg hκ 𝔐 x₀ hμ herg hsupp hdec hdich huniq F hF (avgBack ν)
    (avgBack_map_u hact hmeas ν hU) (avgBack_map_a hact hmeas ν hA) hNb
  have := isProbabilityMeasure_Ioc01
  have hfm : Measurable fun p : ℝ × FlatBundle FI k => h₀ (proj FI k (SL2.aSL (-p.1) • p.2)) :=
    hh₀.comp (hpm.comp hact)
  have hint : Integrable (fun p : ℝ × FlatBundle FI k => h₀ (proj FI k (SL2.aSL (-p.1) • p.2)))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod ν) :=
    Integrable.of_bound hfm.aestronglyMeasurable b (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact hb _)
  have e1 : ∫ y, h₀ y ∂μ = ∫ y, h₀ y ∂((avgBack ν).map (proj FI k)) := by rw [hproj]
  rw [e1, integral_map hpm.aemeasurable hh₀.aestronglyMeasurable, avgBack,
    integral_map (f := fun x => h₀ (proj FI k x)) hact.aemeasurable
      (hh₀.comp hpm).aestronglyMeasurable,
    integral_prod_symm _ hint]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [intervalIntegral.integral_of_le zero_le_one]

/-- **Proposition 4.4 / Corollary 4.5 on the stratum, along real times**: for a `U`-invariant
probability measure `ν` on the bundle (`k = 0`: the walk on the base `M̃ / Γ`) whose push-backs
`(a_{-N})_* ν` satisfy the height bounds (4.4) (`hadm`), almost every point is backward generic for
the base test function `h₀`: `T⁻¹ ∫₀^T h₀(π(a_{-t} z)) dt → μ(h₀)`. The hypothesis `hdec` is the
ergodic decomposition of Lemma 2.3 (proved: `hasErgodicDecomposition_upperTriangular`); `hb`,
`hint`, `hh`, `hunif` are regularity of the test function (`h₀ ∈ C_c(M)` in the paper). -/
theorem ae_tendsto_backward_averages_real {G : Cover (g := g) (κ := κ) μ} (FI : FlatInputs G)
    (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
    (hF : ∀ a, IsRegularHeight a.1 (F a)) (a₀ : 𝔐.excludedLoci x₀)
    (h₀ : unitAreaLocus A → ℝ) (hh₀ : Measurable h₀) {b : ℝ} (hb : ∀ y, |h₀ y| ≤ b)
    (hint : ∀ (z : FlatBundle FI k) (a c : ℝ),
      IntervalIntegrable (fun t : ℝ => h₀ (proj FI k (SL2.aSL (-t) • z))) volume a c)
    (hh : Continuous fun z : FlatBundle FI k =>
      ∫ t in (0 : ℝ)..1, h₀ (proj FI k (SL2.aSL (-t) • z)))
    (hunif : ∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ z : FlatBundle FI k,
      |(∫ t in (0 : ℝ)..1, h₀ (proj FI k (SL2.aSL (-t) • SL2.uSL s • z))) -
        ∫ t in (0 : ℝ)..1, h₀ (proj FI k (SL2.aSL (-t) • z))| ≤ ε)
    (Cb : 𝔐.excludedLoci x₀ → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞)
    (ν : Measure (FlatBundle FI k)) [IsProbabilityMeasure ν]
    (hν : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν)
    (hadm : ∀ N : ℕ, (growthSetup FI k (fun a => a.1) F hF a₀).toWalkSetup.Admissible Cb N
      (ν.map fun z => SL2.aSL (-(N : ℝ)) • z)) :
    ∀ᵐ z ∂ν, Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, h₀ (proj FI k (SL2.aSL (-t) • z))) / T)
      atTop (𝓝 (∫ y, h₀ y ∂μ)) :=
  (growthSetup FI k (fun a => a.1) F hF a₀).ae_tendsto_backward_averages_real
    (fun z => h₀ (proj FI k z)) (fun z => hb _) hint hh hunif _
    (fun ν' hν' hU hA hN => by
      have := hν'
      exact integral_timeAvg_eq k FI hg hκ 𝔐 x₀ hμ herg hsupp hdec hdich huniq F hF h₀ hh₀ hb
        ν' hU hA hN) Cb hCb ν hν hadm

end Cover.FlatBundle

end Thm18
end RationalBilliards
