/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec05_Proposition53_Lemma56
import RationalBilliards.Sec05_Flags.DiagonalReturnCharts
import RationalBilliards.Sec12_Closing.StageStatements
import RationalBilliards.Sec12_Closing.BackwardCriterion

/-!
# Lemma 5.7 for the points of a stratum

The planes `P_i^a = ℝ πy + F_i` (`0 ≤ i ≤ 2n`) and `P_i^r = ℝ y + Ê_i` (`0 ≤ i ≤ n`) agree at every
two centres on a common component, also after a diagonal move (tex 1872-1889).

The relative planes are compared by the estimates of the paper.  For the absolute planes the paper
runs the same argument with `r' = 0`.  Here `P_i^a` for `i ≤ n` is the image of `P_i^r` in `𝒱_a`,
and `P_i^a` for `i > n` is the `Ω`-orthogonal of `P_{2n-i}^a`, by Proposition 5.3 (i).

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle MixedCase Top10

/-- two subspaces orthogonal for a nondegenerate alternating form and of complementary dimensions:
the second is the whole orthogonal of the first -/
theorem mem_iff_orth_of_dim {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ} (hJ : J.transpose = -J)
    (hJ1 : J.transpose * J = 1) (U W : Submodule ℝ (Fin N → ℝ))
    (h : ∀ u ∈ U, ∀ w ∈ W, u ⬝ᵥ (J *ᵥ w) = 0)
    (hd : Module.finrank ℝ U + Module.finrank ℝ W = N) (w : Fin N → ℝ) :
    w ∈ W ↔ ∀ u ∈ U, u ⬝ᵥ (J *ᵥ w) = 0 := by
  set B : LinearMap.BilinForm ℝ (Fin N → ℝ) := Matrix.toBilin' J with hB
  have hBa : ∀ u w, B u w = u ⬝ᵥ (J *ᵥ w) := fun u w => Matrix.toBilin'_apply' J u w
  have hdet : J.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hJ1
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have hnd : B.Nondegenerate :=
    Matrix.Nondegenerate.toBilin' (Matrix.Nondegenerate.of_det_ne_zero hdet)
  have hsw : ∀ u w, B u w = -B w u := by
    intro u w
    rw [hBa, hBa, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJ, Matrix.neg_mulVec,
      neg_dotProduct, dotProduct_comm]
  have hle : W ≤ B.orthogonal U := fun w hw u hu => by
    change B u w = 0
    rw [hBa]; exact h u hu w hw
  have hfr := LinearMap.BilinForm.finrank_orthogonal hnd U
  rw [Module.finrank_fin_fun] at hfr
  have he : W = B.orthogonal U := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  constructor
  · exact fun hw u hu => h u hu w hw
  · intro hw
    rw [he]
    intro u hu
    change B u w = 0
    rw [hBa]; exact hw u hu

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- (D) **the plane `F_i ⊂ B ⊂ 𝒱_a` at the point `Z` of the marked cover** (tex 1698): the canonical
flag at the image of `Z` in `M`, in the coordinates `ℝ^N` of the marked space `𝒱_a`.  The frame is
`ρ(γ) Ψ_B P_i` with `P_i` the frame of `F_i` in Hodge-orthonormal coordinates of `B` at the point
`s(x)` of the fundamental domain, and `γ s(x) = Z`. -/
noncomputable def frFa (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) (i : ℕ) (p : S.I.G.Mt) :
    Matrix (Fin S.I.G.V.N) (Fin i) ℝ :=
  S.I.G.ρabs (S.I.G.repElt p) * S.I.G.bframe (S.I.G.sec (S.I.G.pr p)) *
    S.I.canonFrames S.FI Fl i (S.I.G.pr p)

/-- (D) `P_i^a = ℝ πy + F_i` at `Z = (x, y)` (tex 1877) -/
noncomputable def planeA (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) (i : ℕ) (p : S.I.G.Mt) :
    Submodule ℝ (Fin S.I.G.V.N → ℝ) :=
  LinearMap.range (S.frFa Fl i p).mulVecLin ⊔ Submodule.span ℝ {S.I.G.V.absP (S.I.G.dev p).2}

/-- (D) `P_i^r = ℝ y + Ê_i` at `Z = (x, y)` (tex 1878), in the marked space `V`; `Ê_i` is the lift
of Proposition 5.3 (iii) (`ptLift`) -/
noncomputable def planeR (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) (i : ℕ) (p : S.I.G.Mt) :
    Submodule ℝ (Fin S.I.G.V.dV → ℝ) :=
  LinearMap.range (S.I.ptLift S.FI Fl i p).mulVecLin ⊔ Submodule.span ℝ {(S.I.G.dev p).2}

/-- the absolute part of the lift `Ê_i` is `F_i` -/
theorem absP_ptLift (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) (i : ℕ) (p : S.I.G.Mt)
    (u : Fin i → ℝ) :
    S.I.G.V.absP (S.I.ptLift S.FI Fl i p *ᵥ u) = S.frFa Fl i p *ᵥ u := by
  rw [S.I.ptLift_mulVec, S.I.G.absP_ρ, StratumInputs.harmVec, VModel.absP_vec, frFa,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- `P_i^a` is the image of `P_i^r` in `𝒱_a` -/
theorem planeA_eq_map (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) (i : ℕ) (p : S.I.G.Mt) :
    S.planeA Fl i p = (S.planeR Fl i p).map S.I.G.V.absP := by
  rw [planeA, planeR, Submodule.map_sup, Submodule.map_span, Set.image_singleton,
    ← LinearMap.range_comp]
  congr 2
  exact LinearMap.ext fun u => (S.absP_ptLift Fl i p u).symm

/-- `dim P_i^a = i + 1` -/
theorem finrank_planeA (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) {i : ℕ} (hi : i ≤ S.dimB)
    {p : S.I.G.Mt} (hp : S.I.G.pr p ∈ S.I.G.good) : Module.finrank ℝ (S.planeA Fl i p) = i + 1 := by
  have e : S.planeA Fl i p = LinearMap.range
      (snocCol (S.frFa Fl i p) (S.I.G.V.absP (S.I.G.dev p).2)).mulVecLin :=
    (CD2.range_snocCol _ _).symm
  rw [e, LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv' : S.frFa Fl i p *ᵥ (Fin.init v) + v (Fin.last i) • S.I.G.V.absP (S.I.G.dev p).2 = 0 := by
    have h1 := CD2.snocCol_mulVec (S.frFa Fl i p) (S.I.G.V.absP (S.I.G.dev p).2) v
    exact h1.symm.trans hv
  rw [← S.absP_ptLift] at hv'
  obtain ⟨h1, h2⟩ := S.I.absP_ptLift_indep S.FI Fl i hi hp _ _ hv'
  funext j
  refine Fin.lastCases h2 (fun j => ?_) j
  exact congrFun h1 j

/-- `P_i^a` and `P_{2n-i}^a` are orthogonal for `Ω` when `F_i^{⊥_B} = F_{2n-i}` -/
theorem planeA_orth (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k) {i : ℕ} (hi : i ≤ S.dimB)
    {p : S.I.G.Mt} (hp : S.I.G.pr p ∈ S.I.G.good)
    (hperp : perpB S.FI i (Fl i hi (τB S.FI (S.I.G.pr p))) =
      Fl (S.dimB - i) (Nat.sub_le _ _) (τB S.FI (S.I.G.pr p))) :
    ∀ u ∈ S.planeA Fl (S.dimB - i) p, ∀ w ∈ S.planeA Fl i p, u ⬝ᵥ (S.I.G.V.J *ᵥ w) = 0 := by
  set x := S.I.G.pr p with hx
  set q := S.I.G.sec x with hq
  set γ := S.I.G.repElt p with hγ
  have hγq : γ • q = p := S.I.G.repElt_spec hp
  set yq := S.I.G.V.absP (S.I.G.dev q).2 with hyq
  have hy : S.I.G.V.absP (S.I.G.dev p).2 = S.I.G.ρabs γ *ᵥ yq := by
    rw [hyq, ← S.I.G.absP_ρ, ← hγq, S.I.G.dev_deck]
  -- elements of the planes
  have hmem : ∀ (k : ℕ) (u : Fin S.I.G.V.N → ℝ), u ∈ S.planeA Fl k p → ∃ (a : Fin k → ℝ) (s : ℝ),
      u = S.I.G.ρabs γ *ᵥ (S.I.G.bframe q *ᵥ (S.I.canonFrames S.FI Fl k x *ᵥ a) + s • yq) := by
    intro k u hu
    obtain ⟨u₁, ⟨a, rfl⟩, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hu₂
    refine ⟨a, s, ?_⟩
    rw [hy, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
  have hskew : ∀ a b : Fin S.I.G.V.N → ℝ, a ⬝ᵥ (S.I.G.V.J *ᵥ b) = -(b ⬝ᵥ (S.I.G.V.J *ᵥ a)) := by
    intro a b
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, S.I.G.V.J_anti, Matrix.neg_mulVec,
      neg_dotProduct, dotProduct_comm]
  have hyy : yq ⬝ᵥ (S.I.G.V.J *ᵥ yq) = 0 := S.I.G.V.Ωf_self (S.I.G.dev q).2
  have hyB : ∀ c, yq ⬝ᵥ (S.I.G.V.J *ᵥ (S.I.G.bframe q *ᵥ c)) = 0 := fun c =>
    (S.I.G.bframe_perp q c).2
  -- the frames of `F_{2n-i}` and `F_i` are orthogonal
  have hPP : (S.I.canonFrames S.FI Fl (S.dimB - i) x)ᵀ * S.I.G.V.Jb * S.I.canonFrames S.FI Fl i x =
      0 := by
    have h1 := perpB_orth S.FI i hi (Fl i hi (τB S.FI x))
    rw [hperp] at h1
    have e : ∀ (k : ℕ) (hk : k ≤ S.dimB), S.I.canonFrames S.FI Fl k x =
        (orthB S.FI x)ᵀ * frS S.FI k (Fl k hk (τB S.FI x)).1 := by
      intro k hk
      have hk' : k ≤ S.I.G.V.N - 2 := hk
      simp only [StratumInputs.canonFrames, hk', ↓reduceDIte]
      rfl
    rw [e i hi, e _ (Nat.sub_le _ _), Matrix.transpose_mul, Matrix.transpose_transpose]
    calc _ = (frS S.FI (S.dimB - i) (Fl (S.dimB - i) (Nat.sub_le _ _) (τB S.FI x)).1)ᵀ *
          (orthB S.FI x * S.I.G.V.Jb * (orthB S.FI x)ᵀ) * frS S.FI i (Fl i hi (τB S.FI x)).1 := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [S.I.orthB_Jb S.FI x]; exact h1
  intro u hu w hw
  obtain ⟨a, s, rfl⟩ := hmem _ u hu
  obtain ⟨b, t, rfl⟩ := hmem _ w hw
  have hρ : ∀ a b : Fin S.I.G.V.N → ℝ, (S.I.G.ρabs γ *ᵥ a) ⬝ᵥ
      (S.I.G.V.J *ᵥ (S.I.G.ρabs γ *ᵥ b)) = a ⬝ᵥ (S.I.G.V.J *ᵥ b) := by
    intro a b
    conv_rhs => rw [← S.I.G.ρabs_symp γ]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec a,
      Matrix.vecMul_transpose]
  have hΨ : ∀ c d, (S.I.G.bframe q *ᵥ c) ⬝ᵥ (S.I.G.V.J *ᵥ (S.I.G.bframe q *ᵥ d)) =
      c ⬝ᵥ (S.I.G.V.Jb *ᵥ d) := by
    intro c d
    conv_rhs => rw [← S.I.G.bframe_symp q]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec c,
      Matrix.vecMul_transpose]
  have h0 : (S.I.canonFrames S.FI Fl (S.dimB - i) x *ᵥ a) ⬝ᵥ
      (S.I.G.V.Jb *ᵥ (S.I.canonFrames S.FI Fl i x *ᵥ b)) = 0 := by
    have h2 := congrArg (fun M => a ⬝ᵥ (M *ᵥ b)) hPP
    simp only [Matrix.zero_mulVec, dotProduct_zero] at h2
    rw [← h2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec a,
      Matrix.vecMul_transpose]
  rw [hρ, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hΨ, h0,
    Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hyB,
    hyy, hskew _ yq, hyB]
  simp

variable {S} in
/-- **Lemma 5.7** (tex 1883-1889): "There is a conull set on which the planes `P_i^a` and `P_i^r`
agree for every two centers on a common component.  More generally, they agree if a diagonal move
first brings the second center onto that component.  The comparison is by flat transport, with
arbitrary finite diagonal time."

`ν` satisfies the hypotheses of Theorem 1.10 and `F_•` is the canonical flag of `ν` and of all its
earlier laws `(a_{-s})_* ν`.  One set `X₀` of `M` has full measure for all these laws.  Centres are
points `p`, `p'` of the marked cover over `X₀`, a component (`comp`) is a connected component of a
fibre of the second row, and `t` is the diagonal time; `t = 0` is the first sentence of the lemma.
Flat transport is the identity of the marked spaces `V` and `𝒱_a`, so "agree" is equality of
subspaces.  `P_i^a` is `planeA`, `0 ≤ i ≤ 2n = dim B`, and `P_i^r` is `planeR`, `0 ≤ i ≤ n`. -/
theorem Initial.lemma_5_7 {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k}
    (hFl : ∀ s : ℕ, S.I.IsCanonFlag S.FI (S.lawAt ν s) Fl) :
    ∃ X₀ : Set (unitAreaLocus S.P.A), (∀ s : ℕ, ∀ᵐ x ∂(S.lawAt ν s), x ∈ X₀) ∧
      ∀ p p' : S.I.G.Mt, S.I.G.pr p ∈ X₀ → S.I.G.pr p' ∈ X₀ → ∀ t : ℝ,
        S.I.G.comp (SL2.aSL (-t) • p') = S.I.G.comp p →
        (∀ i ≤ S.dimB, S.planeA Fl i p' = S.planeA Fl i p) ∧
        ∀ i, 2 * i ≤ S.dimB → S.planeR Fl i p' = S.planeR Fl i p := by
  have := S.coverFacts
  have := S.isProb
  refine ⟨{x | S.I.Gd57 S.FI Kc (Γm S.I) (Γp S.I) Fl x ∧ ∀ (i : ℕ) (hi : i ≤ S.dimB),
    perpB S.FI i (Fl i hi (τB S.FI x)) = Fl (S.dimB - i) (Nat.sub_le _ _) (τB S.FI x)},
    fun s => ?_, ?_⟩
  · have hs := h.earlier s
    have := hs.prob
    have hrow : ∀ q : S.I.G.Mt, S.I.G.harmQ q (S.I.G.dev q).2 ≤ 1 := fun q =>
      (S.T.hRS.harm_y q).le
    have hy := S.I.ae_yperp_of_inputs S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support S.hdich
      S.huniq (Sat6.hlen S.P.𝔐) S.hmb S.FI S.osel hrow _ hs.carried hs.uInv hs.sys hs.height
    have hBG := S.I.ae_baseGood S.hg S.hκ S.x₀ S.FI _ hs.ae_good Fl (hFl s)
    have h57 := l57Inputs_of S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support S.hdich S.huniq
      S.I S.FI S.osel _ hs.uInv hs.ae_good hs.height Fl (hFl s) Kc (Kc_spec (g := g) (κ := κ)).1
      (Kc_spec (g := g) (κ := κ)).2 (L57R.l57Rest_of_inputs S.I S.hg S.hκ S.x₀ S.hμ.affine
        S.hμ.ergodic S.hμ.support S.hdich S.huniq (Sat6.hlen S.P.𝔐) S.T.hRS S.FI S.osel _ hs.uInv
        hs.sys hs.height hs.ae_good Fl (hFl s) Kc)
    have hG := S.I.ae_gd57 S.FI Fl Kc (Γm S.I) (Γp S.I) hrow _ hBG hy h57
    refine hG.and (ae_all_iff.2 fun i => ?_)
    by_cases hi : i ≤ S.dimB
    · obtain ⟨hm, hπ, hFU, -, hun, -⟩ := hFl s
      obtain ⟨Cb, hCb, hL⟩ := hs.exists_law
      have := hL.prob
      have h1 := ae_perpB_eq S.FI i (fun a : S.Loci => a.1) S.ht S.ht_reg S.loc₀ hi _ (hm i hi)
        (hπ i hi) (hFU i hi) (hm _ (Nat.sub_le _ _)) (hπ _ (Nat.sub_le _ _))
        (hun _ (Nat.sub_le _ _))
      exact (ae_of_ae_map (measurable_τB S.FI).aemeasurable h1).mono fun Y hY _ => hY
    · exact ae_of_all _ fun Y h => absurd h hi
  · rintro p p' ⟨hp, hpP⟩ ⟨hp', hpP'⟩ t hc
    have hg57 := hp p rfl
    have hg57' := hp' p' rfl
    have hgood : S.I.G.pr p ∈ S.I.G.good := hg57.1.1
    have hgood' : S.I.G.pr p' ∈ S.I.G.good := hg57'.1.1
    have hR : ∀ i, 2 * i ≤ S.dimB → S.planeR Fl i p' = S.planeR Fl i p := by
      intro i hi
      have h1 := FlagFlow.range_relPl_eq_of_diag S.I
        (Sat6.diagCharts S.I (Sat8.sec7Inputs S.T.C.G S.T.C₀.G.stdCmp) S.FI
          (Sat8.deckPermutes S.T.C.G) Fl Kc (Kc_spec (g := g) (κ := κ)).1
          (Kc_spec (g := g) (κ := κ)).2 (Γm S.I) (Γp S.I)) (gap_Γ S.I)
        (show i ≤ (S.I.G.V.N - 2) / 2 by have : 2 * i ≤ S.I.G.V.N - 2 := hi; omega) t hg57 hg57' hc
      rw [StratumInputs.relPl, StratumInputs.relPl, CD2.range_snocCol, CD2.range_snocCol] at h1
      exact h1
    have hA : ∀ i, 2 * i ≤ S.dimB → S.planeA Fl i p' = S.planeA Fl i p := fun i hi => by
      rw [S.planeA_eq_map, S.planeA_eq_map, hR i hi]
    refine ⟨fun i hi => ?_, hR⟩
    by_cases h2 : 2 * i ≤ S.dimB
    · exact hA i h2
    · have hN := S.I.two_le_N p
      have hdim : ∀ {q : S.I.G.Mt}, S.I.G.pr q ∈ S.I.G.good →
          Module.finrank ℝ (S.planeA Fl (S.dimB - i) q) + Module.finrank ℝ (S.planeA Fl i q) =
            S.I.G.V.N := by
        intro q hq
        rw [S.finrank_planeA Fl (Nat.sub_le _ _) hq, S.finrank_planeA Fl hi hq]
        have : S.dimB = S.I.G.V.N - 2 := rfl
        omega
      ext w
      rw [mem_iff_orth_of_dim S.I.G.V.J_anti S.I.G.V.J_orth _ _
          (S.planeA_orth Fl hi hgood' (hpP' i hi)) (hdim hgood') w,
        mem_iff_orth_of_dim S.I.G.V.J_anti S.I.G.V.J_orth _ _
          (S.planeA_orth Fl hi hgood (hpP i hi)) (hdim hgood) w,
        hA (S.dimB - i) (by omega)]

end Setting

end Sat21
end RationalBilliards
