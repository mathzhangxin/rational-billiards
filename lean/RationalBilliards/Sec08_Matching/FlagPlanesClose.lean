/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.DepthConfiguration
import RationalBilliards.Sec09_Counting.IncrementsOfMessageCode
import RationalBilliards.Sec11_Relative.RadicalsClose

/-!
# The flag planes of a matching cell are close

Paper, tex 2465, 2848, 2868–2870, 3180.  The plane `F` of a label is `P^⊥`, `P = πD` (field
`hPF` of `Sat8Depth.FlagLabelIn`), and `G = F ∩ ln^⊥`.  So the coordinates of `P` in the message
code are Lipschitz coordinates of `F`, and with a fine cell of the unit vector `ln` in the patch
index the planes `G` of one patch are close:

* `near_perp`: the complements of close planes are close;
* `near_G`: `F` close and `ln` close give `G` close;
* `exists_absP_near`: the entries of the projector of `P` control the vectors of `P` in the flat
  absolute coordinates;
* `nearF_of_prA`: the planes `F` of two labels.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat16Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas StratumCharts StageChartsV2
open StageTestsV4 StageCodingV3 Sat10Len Sat13Disc Sat15Disc DiscreteAssembly StageDiscV7
open StageIncV3 Disc38AbsTest Sat12Disc Sat11Depth
open Thm18.Cover Thm18.Cover.FlatBundle RelPrefix58

section Alg

variable {n : ℕ}

/-- `U'` contains a vector near every vector of `U`, up to the factor `ε` -/
def NearV (U U' : Submodule ℝ (Fin n → ℝ)) (ε : ℝ) : Prop :=
  ∀ u ∈ U, ∃ u' ∈ U', eucl (u - u') ≤ ε * eucl u

lemma NearV.mono {U U' : Submodule ℝ (Fin n → ℝ)} {ε ε' : ℝ} (h : NearV U U' ε) (he : ε ≤ ε') :
    NearV U U' ε' := fun u hu => by
  obtain ⟨u', h1, h2⟩ := h u hu
  exact ⟨u', h1, h2.trans (mul_le_mul_of_nonneg_right he (eucl_nonneg _))⟩

lemma NearV.toSE {U U' : Submodule ℝ (Fin n → ℝ)} {ε : ℝ} (h : NearV U U' ε) :
    SubspaceNear (SE U) (SE U') ε := by
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨u', h1, h2⟩ := h u hu
  refine ⟨_, mem_SE h1, ?_⟩
  rw [eucl_eq_norm, eucl_eq_norm] at h2
  exact h2

/-- the orthogonal projection in coordinates -/
lemma exists_orth (A : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    ∃ q ∈ A, ∀ a ∈ A, a ⬝ᵥ (x - q) = 0 := by
  obtain ⟨q, hq, he⟩ := (SE A).starProjection_apply_mem (WithLp.toLp 2 x : EN n)
  refine ⟨q, hq, fun a ha => ?_⟩
  have h := Submodule.starProjection_inner_eq_zero (K := SE A) (WithLp.toLp 2 x : EN n)
    (WithLp.toLp 2 a) (mem_SE ha)
  rw [← he] at h
  have h2 : inner ℝ (WithLp.toLp 2 (x - q) : EN n) (WithLp.toLp 2 a) = 0 := h
  rw [inner_toLp] at h2
  rw [dotProduct_comm]; exact h2

lemma eucl_orth {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.transpose * J = 1) (u : Fin n → ℝ) :
    eucl (J *ᵥ u) = eucl u := by
  have h : (J *ᵥ u) ⬝ᵥ (J *ᵥ u) = u ⬝ᵥ u := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hJ, one_mulVec]
  unfold eucl
  rw [h]

/-- **the complements of close planes are close** (tex 2465, 2848): `U = {u : ⟨a, J u⟩ = 0, a ∈ A}`
-/
theorem near_perp {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.transpose * J = 1)
    {A A' U U' : Submodule ℝ (Fin n → ℝ)} (hU : ∀ u ∈ U, ∀ a ∈ A, a ⬝ᵥ (J *ᵥ u) = 0)
    (hU' : ∀ u, (∀ a ∈ A', a ⬝ᵥ (J *ᵥ u) = 0) → u ∈ U') {ε : ℝ} (hε : 0 ≤ ε)
    (h : NearV A' A ε) : NearV U U' ε := by
  intro u hu
  obtain ⟨q, hq, hx⟩ := exists_orth A' (J *ᵥ u)
  have hJ' : J * J.transpose = 1 := mul_eq_one_comm.1 hJ
  refine ⟨u - J.transpose *ᵥ q, hU' _ fun a ha => ?_, ?_⟩
  · rw [mulVec_sub, mulVec_mulVec, hJ', one_mulVec]; exact hx a ha
  · rw [sub_sub_cancel, eucl_orth (by rw [transpose_transpose]; exact hJ')]
    obtain ⟨a, ha, h1⟩ := h q hq
    have h2 : eucl q ^ 2 = (q - a) ⬝ᵥ (J *ᵥ u) := by
      rw [eucl_sq, sub_dotProduct, hU u hu a ha, sub_zero]
      have := hx q hq
      rw [dotProduct_sub, sub_eq_zero] at this
      exact this.symm
    have h3 : eucl q ^ 2 ≤ ε * eucl q * eucl u := by
      rw [h2]
      refine (le_abs_self _).trans ((RelPrefix58.abs_dot_le _ _).trans ?_)
      rw [eucl_orth hJ]
      exact mul_le_mul_of_nonneg_right h1 (eucl_nonneg _)
    rcases (eucl_nonneg q).eq_or_lt with h0 | h0
    · rw [← h0]; exact mul_nonneg hε (eucl_nonneg _)
    · refine le_of_mul_le_mul_left ?_ h0
      calc eucl q * eucl q = eucl q ^ 2 := by ring
        _ ≤ _ := h3
        _ = _ := by ring

/-- **the planes `G = F ∩ l^⊥`** (tex 1946–1947, 3180) -/
theorem near_G {G G' : Submodule ℝ (Fin n → ℝ)} {l l' : Fin n → ℝ} (hl : ∀ u ∈ G, l ⬝ᵥ u = 0)
    (hl' : ∀ u ∈ G', l' ⬝ᵥ u = 0) (h1' : l' ⬝ᵥ l' = 1) {ε s : ℝ} (hs : eucl (l' - l) ≤ s)
    (h : NearV (G ⊔ Submodule.span ℝ {l}) (G' ⊔ Submodule.span ℝ {l'}) ε) :
    NearV G G' (2 * ε + s) := by
  intro v hv
  obtain ⟨w, hw, h1⟩ := h v (Submodule.mem_sup_left hv)
  obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have e1 : eucl l' = 1 := by
    have h2 : eucl l' ^ 2 = 1 := by rw [eucl_sq, h1']
    exact (pow_eq_one_iff_of_nonneg (eucl_nonneg _) two_ne_zero).1 h2
  have ht : t = l' ⬝ᵥ (u + t • l' - v) + (l' - l) ⬝ᵥ v := by
    rw [dotProduct_sub, dotProduct_add, hl' u hu, dotProduct_smul, h1', sub_dotProduct, hl v hv]
    simp
  have ha : |t| ≤ (ε + s) * eucl v := by
    rw [ht]
    refine (abs_add_le _ _).trans ?_
    have a1 := RelPrefix58.abs_dot_le l' (u + t • l' - v)
    have a2 := RelPrefix58.abs_dot_le (l' - l) v
    have a3 : eucl (u + t • l' - v) = eucl (v - (u + t • l')) := by
      rw [eucl_eq_norm, eucl_eq_norm, WithLp.toLp_sub, WithLp.toLp_sub, norm_sub_rev]
    rw [e1, one_mul, a3] at a1
    have a4 := mul_le_mul_of_nonneg_right hs (eucl_nonneg v)
    linarith
  refine ⟨u, hu, ?_⟩
  have e : v - u = (v - (u + t • l')) + t • l' := by abel
  have a5 : eucl (t • l') = |t| := by
    rw [eucl_eq_norm, WithLp.toLp_smul, norm_smul, ← eucl_eq_norm, e1, mul_one, Real.norm_eq_abs]
  rw [e]
  have a6 : eucl (v - (u + t • l') + t • l') ≤ eucl (v - (u + t • l')) + eucl (t • l') := by
    rw [eucl_eq_norm, eucl_eq_norm, eucl_eq_norm, WithLp.toLp_add]; exact norm_add_le _ _
  rw [a5] at a6
  linarith

end Alg

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

section Lab

variable (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p) {K : DiscreteConstants} (hd : K.d = G.V.dV)

/-- the absolute plane `P = πD` of a label in the flat absolute coordinates -/
noncomputable def absPl (a : ℕ × P.𝒜) : Submodule ℝ (Fin G.V.N → ℝ) :=
  LinearMap.range (G.V.absP ∘ₗ (labFrame G P a).mulVecLin)

/-- **close entries of the projector of `P` give close planes `P` in the flat absolute
coordinates** (tex 2848, 2877) -/
theorem exists_absP_near {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC)
    (ha' : P.cmp a'.2 ∈ G.completeC) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ i, |prA G P hd a i - prA G P hd a' i| ≤ s) :
    NearV (absPl G P a') (absPl G P a) (cAP G.V * cIn G.V * (Ldd K * s)) := by
  rintro _ ⟨c, rfl⟩
  have h1 := near_A G P hd ha ha' (δ := Ldd K * s) (distTo_le_of_projCoord h) c
  obtain ⟨_, ⟨c₁, rfl⟩, h2⟩ := Sat9Rel.exists_distTo
    (LinearMap.range (G.V.incl ∘ₗ G.V.absP ∘ₗ (labFrame G P a).mulVecLin))
    (G.V.incl (G.V.absP (labFrame G P a' *ᵥ c)))
  refine ⟨_, ⟨c₁, rfl⟩, ?_⟩
  set v := G.V.absP (labFrame G P a' *ᵥ c) with hv
  set w := G.V.absP (labFrame G P a *ᵥ c₁) with hw
  have h3 : eucl (G.V.incl v - G.V.incl w) ≤ Ldd K * s * eucl (G.V.incl v) := h2.trans h1
  have e : v - w = G.V.absP (G.V.incl v - G.V.incl w) := by
    rw [map_sub, G.V.absP_incl, G.V.absP_incl]
  show eucl (v - w) ≤ _ * eucl v
  have hA := cAP_nonneg G.V; have hL : 0 ≤ Ldd K * s := mul_nonneg (Ldd_nonneg K) hs
  calc eucl (v - w) ≤ cAP G.V * eucl (G.V.incl v - G.V.incl w) := by
        rw [e]; exact eucl_absP_le _ _
    _ ≤ cAP G.V * (Ldd K * s * (cIn G.V * eucl v)) :=
        mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left (eucl_incl_le _ _) hL)) hA
    _ = _ := by ring

/-- **the planes `F = P^⊥` of two labels with close coordinates of `P`** (fields `hFL`, tex 2848,
2868–2870) -/
theorem nearF_of_prA {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC)
    (ha' : P.cmp a'.2 ∈ G.completeC) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ i, |prA G P hd a i - prA G P hd a' i| ≤ s) {U U' : Submodule ℝ (Fin G.V.N → ℝ)}
    (hU : ∀ u, u ∈ U ↔ ∀ c, G.V.absP (labFrame G P a *ᵥ c) ⬝ᵥ (G.V.J *ᵥ u) = 0)
    (hU' : ∀ u, u ∈ U' ↔ ∀ c, G.V.absP (labFrame G P a' *ᵥ c) ⬝ᵥ (G.V.J *ᵥ u) = 0) :
    NearV U U' (cAP G.V * cIn G.V * (Ldd K * s)) :=
  near_perp G.V.J_orth (A := absPl G P a) (A' := absPl G P a')
    (fun u hu => by rintro _ ⟨c, rfl⟩; exact (hU u).1 hu c)
    (fun u hu => (hU' u).2 fun c => hu _ ⟨c, rfl⟩)
    (mul_nonneg (mul_nonneg (cAP_nonneg _) (cIn_nonneg _)) (mul_nonneg (Ldd_nonneg K) hs))
    (exists_absP_near G P hd ha ha' hs h)

end Lab

section Rec

variable {X' Pt : Type} [MeasurableSpace X'] [MeasurableSpace Pt] {n : ℕ}

/-- `F_j` of the line data in the Euclidean space -/
lemma GE_sup (L : Sat8Depth.FlatLineIn X' Pt n) (j : ℕ) (ω : X') :
    GE L j ω ⊔ Submodule.span ℝ {lE L j ω} =
      SE (L.Gp (L.lbl j ω) ⊔ Submodule.span ℝ {L.ln (L.lbl j ω)}) := by
  rw [SE, Submodule.map_sup, Submodule.map_span, Set.image_singleton]; rfl

end Rec

end Sat16Com
end RationalBilliards
