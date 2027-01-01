/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.GraphTestObjects

/-!
# The near tests of the relative stage from the graph forecast

"The prediction gives `w ∈ Q`, `‖w‖ ≪ cd`" and the return matrix fixes `Q`: at a successful partner
the graph forecast is a rank-one map with coefficient in `Q ⊂ K` (`relObj_rankOneQ`), and the block
matrix carries the second row to the next second row (`flatCast_next`), which gives the hypotheses
of Lemma 9.6 (Section 11.4). Paper: tex 4926–4942, 3832–3912, 4931–4934, 3910–3911.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat7Rel

open StageDiscV7 StageIncV3 MixedCase StratumDisc DiscreteAssembly ExperimentCore StageRelV6

section Proj

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **two planes of the same dimension**: the one-sided gap controls the difference of the
orthogonal projections (constant `4`) -/
theorem norm_starProjection_sub_le {E F : Submodule ℝ V}
    (hd : Module.finrank ℝ E = Module.finrank ℝ F) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x ∈ F, ‖x - E.starProjection x‖ ≤ δ * ‖x‖) (v : V) :
    ‖E.starProjection v - F.starProjection v‖ ≤ 4 * δ * ‖v‖ := by
  have hP : ∀ (W : Submodule ℝ V) (u : V), ‖W.starProjection u‖ ≤ ‖u‖ := fun W u =>
    W.norm_starProjection_apply_le u
  rcases le_or_gt (1 / 2) δ with h2 | h2
  · calc ‖E.starProjection v - F.starProjection v‖
        ≤ ‖E.starProjection v‖ + ‖F.starProjection v‖ := norm_sub_le _ _
      _ ≤ ‖v‖ + ‖v‖ := add_le_add (hP E v) (hP F v)
      _ ≤ 4 * δ * ‖v‖ := by nlinarith [norm_nonneg v]
  -- the projection `F → E` is bijective
  let T : F →ₗ[ℝ] E :=
    (E.starProjection.toLinearMap ∘ₗ F.subtype).codRestrict E fun x => E.starProjection_apply_mem x
  have hT : ∀ x : F, ((T x : E) : V) = E.starProjection (x : V) := fun x => rfl
  have hlow : ∀ x : F, ‖(x : V)‖ ≤ 2 * ‖E.starProjection (x : V)‖ := fun x => by
    have h1 := h x x.2
    have h3 : ‖(x : V)‖ ≤ ‖(x : V) - E.starProjection (x : V)‖ + ‖E.starProjection (x : V)‖ := by
      simpa using norm_add_le ((x : V) - E.starProjection (x : V)) (E.starProjection (x : V))
    nlinarith [norm_nonneg (x : V)]
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 := hlow x
    rw [← hT x, hx] at h1
    simp only [ZeroMemClass.coe_zero, norm_zero, mul_zero] at h1
    exact Subtype.ext (norm_le_zero_iff.1 h1)
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd.symm).1 hinj
  -- the other one-sided gap
  have hE : ∀ y ∈ E, ‖y - F.starProjection y‖ ≤ 2 * δ * ‖y‖ := fun y hy => by
    obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
    have e : E.starProjection (x : V) = y := by rw [← hT x, hx]
    have h1 : ‖y - F.starProjection y‖ ≤ ‖y - (x : V)‖ := by
      rw [Submodule.starProjection_minimal]
      exact ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩ x
    have h3 := h x x.2
    rw [e] at h3
    have h4 := hlow x
    rw [e] at h4
    calc _ ≤ ‖y - (x : V)‖ := h1
      _ = ‖(x : V) - y‖ := norm_sub_rev _ _
      _ ≤ δ * ‖(x : V)‖ := h3
      _ ≤ δ * (2 * ‖y‖) := mul_le_mul_of_nonneg_left h4 hδ
      _ = 2 * δ * ‖y‖ := by ring
  -- `P - Q = P (1 - Q) - (1 - P) Q`
  set q := F.starProjection v with hq
  set a := E.starProjection (v - q) with ha
  have h1 : E.starProjection v - q = a - (q - E.starProjection q) := by
    rw [ha, map_sub]; abel
  have hqF : q ∈ F := F.starProjection_apply_mem v
  have h3 : ‖q - E.starProjection q‖ ≤ δ * ‖v‖ :=
    (h q hqF).trans (mul_le_mul_of_nonneg_left (hP F v) hδ)
  have h4 : ‖a‖ ≤ 2 * δ * ‖v‖ := by
    have haE : a ∈ E := E.starProjection_apply_mem _
    have hvq : v - q ∈ Fᗮ := F.sub_starProjection_mem_orthogonal v
    have e1 : ⟪a, a⟫_ℝ = ⟪v - q, a⟫_ℝ := by
      have h5 : ⟪v - q - a, a⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal' _ _).1 (E.sub_starProjection_mem_orthogonal (v - q)) a haE
      rw [inner_sub_left] at h5
      linarith
    have e2 : ⟪v - q, a⟫_ℝ = ⟪v - q, a - F.starProjection a⟫_ℝ := by
      rw [inner_sub_right, (Submodule.mem_orthogonal' _ _).1 hvq _ (F.starProjection_apply_mem a),
        sub_zero]
    have h6 : ‖v - q‖ ≤ ‖v‖ := by
      rw [hq, ← Submodule.starProjection_orthogonal_val]; exact hP _ v
    have h7 : ‖a‖ * ‖a‖ ≤ ‖v‖ * (2 * δ * ‖a‖) := by
      rw [← real_inner_self_eq_norm_mul_norm, e1, e2]
      exact (real_inner_le_norm _ _).trans (mul_le_mul h6 (hE a haE) (norm_nonneg _) (norm_nonneg
          _))
    rcases (norm_nonneg a).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have : ‖a‖ * ‖a‖ ≤ (2 * δ * ‖v‖) * ‖a‖ := by linarith
      exact le_of_mul_le_mul_right this h0
  rw [h1]
  calc _ ≤ ‖a‖ + ‖q - E.starProjection q‖ := norm_sub_le _ _
    _ ≤ 2 * δ * ‖v‖ + δ * ‖v‖ := add_le_add h4 h3
    _ ≤ 4 * δ * ‖v‖ := by nlinarith [mul_nonneg hδ (norm_nonneg v)]

end Proj

section Coord

variable {dK : ℕ}

/-- the projection realizes the distance of `distTo` -/
theorem norm_sub_starProjection_le_distTo (E : Submodule ℝ (Fin dK → ℝ)) (x : Fin dK → ℝ) :
    ‖WithLp.toLp 2 x - (E.map (toE dK).toLinearMap).starProjection (WithLp.toLp 2 x)‖ ≤
      distTo E x := by
  refine le_distTo fun e he => ?_
  rw [Submodule.starProjection_minimal]
  refine (ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩
    (⟨WithLp.toLp 2 e, ⟨e, he, rfl⟩⟩ : E.map (toE dK).toLinearMap)).trans ?_
  rw [eucl_eq_norm]
  exact le_of_eq (by rw [WithLp.toLp_sub])

/-- **The coordinates of the planes are Lipschitz in the one-sided gap**, for planes of equal
positive dimension, with the constant `4` (tex 3910–3911) -/
theorem projCoord_lip {n : ℕ} (hn : n = dK * dK) {E F : Submodule ℝ (Fin dK → ℝ)}
    (hd : Module.finrank ℝ E = Module.finrank ℝ F) (hF : 0 < Module.finrank ℝ F) {δ : ℝ}
    (h : ∀ x ∈ F, distTo E x ≤ δ * eucl x) (i : Fin n) :
    |projCoord hn E i - projCoord hn F i| ≤ 4 * δ := by
  have hδ : 0 ≤ δ := by
    have : Nontrivial F := Module.nontrivial_of_finrank_pos hF
    obtain ⟨x, hx⟩ := exists_ne (0 : F)
    have h1 := (distTo_nonneg E (x : Fin dK → ℝ)).trans (h x x.2)
    have h2 : 0 < eucl (x : Fin dK → ℝ) := by
      rw [eucl_eq_norm, norm_pos_iff]
      intro h0
      exact hx (Subtype.ext (by simpa using congrArg WithLp.ofLp h0))
    exact nonneg_of_mul_nonneg_left h1 h2
  set c := (finProdFinEquiv.symm (Fin.cast hn i)).2 with hc
  set r := (finProdFinEquiv.symm (Fin.cast hn i)).1 with hr
  set v : EuclideanSpace ℝ (Fin dK) := EuclideanSpace.single c 1 with hv
  have key := norm_starProjection_sub_le (E := E.map (toE dK).toLinearMap)
    (F := F.map (toE dK).toLinearMap)
    (by rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]; exact hd) hδ
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hy
      refine (norm_sub_starProjection_le_distTo E x).trans ((h x hx).trans (le_of_eq ?_))
      rw [eucl_eq_norm]; rfl) v
  have hv1 : ‖v‖ = 1 := by simp [hv]
  rw [hv1, mul_one] at key
  refine le_trans ?_ key
  change |((E.map (toE dK).toLinearMap).starProjection v) r -
    ((F.map (toE dK).toLinearMap).starProjection v) r| ≤ _
  have := PiLp.norm_apply_le ((E.map (toE dK).toLinearMap).starProjection v -
    (F.map (toE dK).toLinearMap).starProjection v) r
  simpa [Real.norm_eq_abs] using this

end Coord

section Near

/-- Cauchy–Schwarz for the dot product -/
lemma abs_dot_le_eucl {d : ℕ} (u v : Fin d → ℝ) : |u ⬝ᵥ v| ≤ eucl u * eucl v := by
  have h : ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)), WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  rw [← h, eucl_eq_norm, eucl_eq_norm]
  exact abs_real_inner_le_norm _ _

/-- an injective map preserves the dimension of a subspace -/
lemma finrank_map_inj {d e : ℕ} {f : (Fin d → ℝ) →ₗ[ℝ] (Fin e → ℝ)} (hf : Function.Injective f)
    (E : Submodule ℝ (Fin d → ℝ)) : Module.finrank ℝ (E.map f) = Module.finrank ℝ E :=
  (Submodule.equivMapOfInjective f hf E).finrank_eq.symm

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- **The data of the retained sources for Lemma 9.6 in the relative case** (all at a retained
candidate `ω`; no partner occurs):
* `hz` (G/D): the message records the cell of the successor plane;
* `hx`, `hy` (G): the rows of the retained sources are bounded (at each retained visit; the bound of
  the next row, tex 3838, is this bound at the visit `j + h`);
* `hnx` (G/D): **the successor mesh is at least a constant times `cd e^{-h}`** ("the gap is
  `O(cd e^{-h})`.  In detail, the graph error in units of the successor mesh is at most a constant
  times `e^{2h} e^{-10h} cd / (cd e^{-h})`", tex 4933–4939);
* `hlate` (C): late visits (tex 3845–3846, 4904–4905); `hRn` (C): the radius of the successor cells.
The scale is `ρ_s = c e^{-j}`, `C_z` the constant of the graph test. -/
structure NearSrc (S : Skeleton K p₀) {h : ℕ} (G : ChartGrid S h) (Rn : ℝ)
    (Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ))
    (zc : Submodule ℝ (Fin K.d → ℝ) → Fin G.n → ℝ) {k : ℕ}
    (Fr : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin k) ℝ) (cx : ℕ → ℕ → S.X → Fin k → ℝ)
    (J : Matrix (Fin K.d) (Fin K.d) ℝ) (Cz : ℝ)
    (ρs : ℕ → ℕ → S.X → ℝ) where
  hz : ∀ N j ω, ω ∈ S.Ret N j ∩ S.Ret N (j + h) → ∀ i,
    |G.z (S.msgOf (S.out N j (j + h) ω)) i -
      zc ((Epl N j ω).map (S.A (S.out N j (j + h) ω)).mulVecLin) i| ≤
        G.r (G.key (S.msgOf (S.out N j (j + h) ω)))
  Cx : ℝ
  hCx : 0 ≤ Cx
  hx : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → eucl (Fr N j ω *ᵥ cx N j ω) ≤ Cx
  Cy : ℝ
  hCy : 0 ≤ Cy
  hy : ∀ N j ω, ω ∈ S.Ret N j → eucl (J *ᵥ S.y N j ω) ≤ Cy
  Cnx : ℝ
  hCnx : 0 ≤ Cnx
  hnx : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
    ρs N j ω ≤ Cnx * Real.exp h * G.r (G.key (S.msgOf (S.out N j (j + h) ω)))
  hlate : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
    K.C ^ 2 * Real.exp (2 * h) * (Cy * Cz + 1) * ρs N j ω ≤ 1 / 2
  hRn : 4 * (2 * (Cy * Cnx * (Cz + K.C * Cx) + Cy * K.C * Cx * Cnx + K.C ^ 2 * Cnx)) ≤ Rn

/-- **The bounds at the successful partners, from the rank-one test with coefficient in the
kernel**: `hH`, `hmain`, `hlip` of `NearTestsG` proved.  `htest`: the increment is within `τ ρ_s` of
`v ↦ Ω(v, y) w`, where `w = z - u`, `z ∈ K`, `|z| ≤ C_z ρ_s`, `u ∈ E_ω`, `|w| ≤ |z|`; `hdim`: source
and partner planes have the same positive dimension; `hJ`, `hAK`, `hnr`: the block matrix preserves
the pairing, fixes the kernel and carries the row to the next row (all three proved on the stratum:
`flatCast_symp`, `flatCast_fix`, `flatCast_next`). -/
def NearSrc.toNearTestsG {S : Skeleton K p₀} {h : ℕ} {G : ChartGrid S h} {Rn : ℝ}
    {Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)} (hn : G.n = K.d * K.d) {k : ℕ}
    {Fr : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin k) ℝ} {cx : ℕ → ℕ → S.X → Fin k → ℝ}
    {J : Matrix (Fin K.d) (Fin K.d) ℝ} {KK : Submodule ℝ (Fin K.d → ℝ)} {Cz : ℝ}
    {ρs : ℕ → ℕ → S.X → ℝ}
    (Ns : NearSrc S G Rn Epl (projCoord hn) Fr cx J Cz ρs)
    {Ppl : S.Pt → Submodule ℝ (Fin K.d → ℝ)} {Sc : ℕ → ℕ → S.X → Set S.Pt}
    {Gi : ℕ → ℕ → S.X → S.Pt → Matrix (Fin K.d) (Fin k) ℝ} {τ : ℝ} (hCz : 0 ≤ Cz)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ Real.exp (-(10 * (h : ℝ))))
    (hρ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → 0 ≤ ρs N j ω)
    (hJ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
      (S.A (S.out N j (j + h) ω)).transpose * J * S.A (S.out N j (j + h) ω) = J)
    (hAK : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ v ∈ KK,
      S.A (S.out N j (j + h) ω) *ᵥ v = v)
    (hnr : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
      Real.exp h • (S.A (S.out N j (j + h) ω) *ᵥ S.y N j ω) = S.y N (j + h) ω)
    (htest : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω,
      ∃ z ∈ KK, ∃ u ∈ Epl N j ω, eucl z ≤ Cz * ρs N j ω ∧ eucl (z - u) ≤ eucl z ∧
        ∀ c, eucl (Gi N j ω a *ᵥ c - ((Fr N j ω *ᵥ c) ⬝ᵥ J *ᵥ S.y N j ω) • (z - u)) ≤
          τ * ρs N j ω * eucl (Fr N j ω *ᵥ c))
    (hsec : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
      (Fr N j ω *ᵥ cx N j ω) ⬝ᵥ J *ᵥ S.y N j ω = 1)
    (hdim : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω,
      Module.finrank ℝ (Epl N j ω) = Module.finrank ℝ (Ppl a) ∧ 0 < Module.finrank ℝ (Ppl a)) :
    NearTestsG S G Rn Epl Ppl (projCoord hn) Sc Fr Gi cx J ρs where
  Lz := 4
  hLz := by norm_num
  hz := Ns.hz
  hJ := hJ
  c₁ := Ns.Cy
  hc₁ := Ns.hCy
  hnext := fun N j ω h1 h2 v₁ => by
    rw [hnr N j ω h1 h2, mul_comm]
    exact (abs_dot_le_eucl _ _).trans
      (mul_le_mul_of_nonneg_left (Ns.hy N (j + h) ω h2) (eucl_nonneg _))
  Cx := Ns.Cx
  hCx := Ns.hCx
  hx := Ns.hx
  CH := Ns.Cy * Cz + 1
  hCH := by have := mul_nonneg Ns.hCy hCz; linarith
  hH := by
    intro N j ω h1 h2 a ha c
    obtain ⟨z, -, u, -, hz1, hz2, ht⟩ := htest N j ω h1 h2 a ha
    have hρ0 := hρ N j ω h1 h2
    set w := z - u
    set f := Fr N j ω *ᵥ c
    have hτ1 : τ ≤ 1 := hτ.trans (Real.exp_le_one_iff.2 (by
      have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      linarith))
    have e1 : Gi N j ω a *ᵥ c = (Gi N j ω a *ᵥ c - (f ⬝ᵥ J *ᵥ S.y N j ω) • w) +
        (f ⬝ᵥ J *ᵥ S.y N j ω) • w := by abel
    have h3 : |f ⬝ᵥ J *ᵥ S.y N j ω| ≤ eucl f * Ns.Cy :=
      (abs_dot_le_eucl _ _).trans
        (mul_le_mul_of_nonneg_left (Ns.hy N j ω h1) (eucl_nonneg _))
    have h4 : eucl w ≤ Cz * ρs N j ω := hz2.trans hz1
    rw [e1]
    calc _ ≤ eucl (Gi N j ω a *ᵥ c - (f ⬝ᵥ J *ᵥ S.y N j ω) • w) +
          eucl ((f ⬝ᵥ J *ᵥ S.y N j ω) • w) := eucl_add_le _ _
      _ ≤ τ * ρs N j ω * eucl f + (eucl f * Ns.Cy) * (Cz * ρs N j ω) := by
          refine add_le_add (ht c) ?_
          rw [MixedCase.eucl_smul]
          exact mul_le_mul h3 h4 (eucl_nonneg _) (mul_nonneg (eucl_nonneg _) Ns.hCy)
      _ ≤ 1 * ρs N j ω * eucl f + (eucl f * Ns.Cy) * (Cz * ρs N j ω) := by
          gcongr; exact eucl_nonneg _
      _ = _ := by ring
  Cm := Ns.Cy * Ns.Cnx * (Cz + K.C * Ns.Cx)
  hmain := by
    intro N j ω h1 h2 a ha
    obtain ⟨z, hzK, u, huE, hz1, hz2, ht⟩ := htest N j ω h1 h2 a ha
    have hρ0 := hρ N j ω h1 h2
    set A := S.A (S.out N j (j + h) ω) with hA
    set r := G.r (G.key (S.msgOf (S.out N j (j + h) ω))) with hr
    have hr0 : 0 < r := G.hr _
    set er := Gi N j ω a *ᵥ cx N j ω - (z - u) with her
    have h3 : eucl er ≤ τ * ρs N j ω * Ns.Cx := by
      have := ht (cx N j ω)
      rw [hsec N j ω h1 h2, one_smul] at this
      exact this.trans (mul_le_mul_of_nonneg_left (Ns.hx N j ω h1 h2) (mul_nonneg hτ0 hρ0))
    have e1 : A *ᵥ (Gi N j ω a *ᵥ cx N j ω) = (z + A *ᵥ er) + A *ᵥ (-u) := by
      have : Gi N j ω a *ᵥ cx N j ω = z + er + -u := by rw [her]; abel
      rw [this, Matrix.mulVec_add, Matrix.mulVec_add, hAK N j ω h1 h2 z hzK]
    have h4 : distTo ((Epl N j ω).map A.mulVecLin) (A *ᵥ (Gi N j ω a *ᵥ cx N j ω)) ≤
        Cz * ρs N j ω + K.C * Real.exp h * (τ * ρs N j ω * Ns.Cx) := by
      rw [e1, distTo_add_mem _ _ (show A *ᵥ (-u) ∈ (Epl N j ω).map A.mulVecLin from
        ⟨-u, Submodule.neg_mem _ huE, rfl⟩)]
      refine (distTo_le_eucl _ _).trans ((eucl_add_le _ _).trans (add_le_add hz1 ?_))
      exact (grid_eucl_A_le G ⟨h1, h2⟩ er).trans
        (mul_le_mul_of_nonneg_left h3 (mul_nonneg K.hC (Real.exp_pos _).le))
    have hnx := Ns.hnx N j ω h1 h2
    have he : Real.exp (-(h : ℝ)) * Real.exp h = 1 := by rw [← Real.exp_add]; simp
    have hτh : τ * Real.exp h ≤ 1 := by
      calc τ * Real.exp h ≤ Real.exp (-(10 * (h : ℝ))) * Real.exp h :=
            mul_le_mul_of_nonneg_right hτ (Real.exp_pos _).le
        _ = Real.exp (-(9 * (h : ℝ))) := by rw [← Real.exp_add]; ring_nf
        _ ≤ 1 := Real.exp_le_one_iff.2 (by
            have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
            linarith)
    have hc₁ := Ns.hCy
    have hCx := Ns.hCx
    have hCnx := Ns.hCnx
    have hC := K.hC
    have hee : 0 < Real.exp (-(h : ℝ)) := Real.exp_pos _
    have h5 : Real.exp (-(h : ℝ)) * ρs N j ω ≤ Ns.Cnx * r := by
      calc _ ≤ Real.exp (-(h : ℝ)) * (Ns.Cnx * Real.exp h * r) :=
            mul_le_mul_of_nonneg_left hnx hee.le
        _ = (Real.exp (-(h : ℝ)) * Real.exp h) * (Ns.Cnx * r) := by ring
        _ = _ := by rw [he, one_mul]
    have h6 : τ * ρs N j ω ≤ Ns.Cnx * r := by
      calc τ * ρs N j ω ≤ τ * (Ns.Cnx * Real.exp h * r) := mul_le_mul_of_nonneg_left hnx hτ0
        _ = (τ * Real.exp h) * (Ns.Cnx * r) := by ring
        _ ≤ 1 * (Ns.Cnx * r) := mul_le_mul_of_nonneg_right hτh (mul_nonneg hCnx hr0.le)
        _ = _ := one_mul _
    calc Real.exp (-(h : ℝ)) * Ns.Cy *
          distTo ((Epl N j ω).map A.mulVecLin) (A *ᵥ (Gi N j ω a *ᵥ cx N j ω))
        ≤ Real.exp (-(h : ℝ)) * Ns.Cy *
          (Cz * ρs N j ω + K.C * Real.exp h * (τ * ρs N j ω * Ns.Cx)) :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg hee.le hc₁)
      _ = Ns.Cy * Cz * (Real.exp (-(h : ℝ)) * ρs N j ω) +
          Ns.Cy * K.C * Ns.Cx * (Real.exp (-(h : ℝ)) * Real.exp h) * (τ * ρs N j ω) := by ring
      _ ≤ Ns.Cy * Cz * (Ns.Cnx * r) + Ns.Cy * K.C * Ns.Cx * (Ns.Cnx * r) := by
          rw [he, mul_one]
          exact add_le_add (mul_le_mul_of_nonneg_left h5 (mul_nonneg hc₁ hCz))
            (mul_le_mul_of_nonneg_left h6 (mul_nonneg (mul_nonneg hc₁ hC) hCx))
      _ = _ := by ring
  Cnx := Ns.Cnx
  hCnx := Ns.hCnx
  hnx := fun N j ω h1 h2 => (Ns.hnx N j ω h1 h2).trans (by
    have hr0 := G.hr (G.key (S.msgOf (S.out N j (j + h) ω)))
    have : Real.exp (h : ℝ) ≤ Real.exp (2 * h) := Real.exp_le_exp.2 (by
      have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this Ns.hCnx) hr0.le)
  hlip := by
    intro N j ω h1 h2 a ha δ' hδ i
    obtain ⟨hd, hpos⟩ := hdim N j ω h1 h2 a ha
    have hinj : Function.Injective (S.A (S.out N j (j + h) ω)).mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have h4 := grid_eucl_le_A G ⟨h1, h2⟩ x
      rw [show S.A (S.out N j (j + h) ω) *ᵥ x = 0 from hx] at h4
      have h5 : eucl x ≤ 0 := by simpa [eucl_eq_norm] using h4
      rw [eucl_eq_norm] at h5
      simpa using congrArg WithLp.ofLp (norm_le_zero_iff.1 h5)
    refine projCoord_lip hn ?_ ?_ hδ i
    · rw [finrank_map_inj hinj, finrank_map_inj hinj]
      exact hd
    · rw [finrank_map_inj hinj]; exact hpos
  hlate := Ns.hlate
  hRn := Ns.hRn

end Near

section Stage

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageTestsV4 StageGoodBlocks
  StageMixedV7 StageGraphObjs LabelMeas StratumRel RelForecastTests

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the packing matrix of a deck element acts by the inverse deck element -/
theorem flatCast_rowCast (G : Cover (g := g) (κ := κ) μ) {K : DiscreteConstants}
    (hd : K.d = G.V.dV) (γ : G.Γ) (v : Fin G.V.dV → ℝ) :
    flatCast G hd (flatOf G γ) *ᵥ rowCast G hd v = rowCast G hd (G.ρ γ⁻¹ v) := by
  have h : (flatOf G γ).mat⁻¹ = flatHom G γ⁻¹ := by
    have := flatOf_inv_mat_inv G γ⁻¹
    rwa [inv_inv] at this
  rw [flatCast, reindex_mulVec_rowCast, h, flatHom_mulVec]

/-- **"Since `A_i` fixes `Q`"** (tex 4933): the packing matrices fix the kernel `K` (`Cover.ρ_K`) -/
theorem flatCast_fix (G : Cover (g := g) (κ := κ) μ) {K : DiscreteConstants} (hd : K.d = G.V.dV)
    (t : FlatT G) : ∀ v ∈ G.V.K.map (rowCastL G hd).toLinearMap, flatCast G hd t *ᵥ v = v := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨M, γ, rfl⟩ := t
  exact (flatCast_rowCast G hd γ v).trans (congrArg (rowCast G hd) (G.ρ_K γ⁻¹ v hv))

/-- **the pairing is preserved** (tex 3837): the packing matrices are symplectic (`Cover.ρ_symp`) -/
theorem flatCast_symp (G : Cover (g := g) (κ := κ) μ) {K : DiscreteConstants} (hd : K.d = G.V.dV)
    (t : FlatT G) :
    (flatCast G hd t).transpose * omK G hd * flatCast G hd t = omK G hd := by
  obtain ⟨M, γ, rfl⟩ := t
  have key : ∀ u v : Fin K.d → ℝ, u ⬝ᵥ ((flatCast G hd (flatOf G γ)).transpose * omK G hd *
      flatCast G hd (flatOf G γ)) *ᵥ v = u ⬝ᵥ omK G hd *ᵥ v := by
    intro u v
    obtain ⟨u, rfl⟩ := (rowCastL G hd).surjective u
    obtain ⟨v, rfl⟩ := (rowCastL G hd).surjective v
    change rowCast G hd u ⬝ᵥ _ *ᵥ rowCast G hd v = rowCast G hd u ⬝ᵥ _ *ᵥ rowCast G hd v
    rw [omK_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, flatCast_rowCast, flatCast_rowCast, omK_apply, G.ρ_symp]
  ext i k
  have h := key (Pi.single i 1) (Pi.single k 1)
  simp [Matrix.mulVec_single_one] at h
  exact h

/-- **the block matrix carries the second row to the next second row** (tex 3719–3720) -/
theorem flatCast_next (G : Cover (g := g) (κ := κ) μ) {K : DiscreteConstants} (hd : K.d = G.V.dV)
    (j h : ℕ) {ω : unitAreaLocus A} (hω : ω ∈ G.good) :
    Real.exp h • (flatCast G hd (flatOf G (γint G j (j + h) ω)⁻¹) *ᵥ
      rowCast G hd (rows G j ω).2) = rowCast G hd (rows G (j + h) ω).2 := by
  rw [flatCast_rowCast, inv_inv, (rows_transport G j (j + h) hω).1]
  funext i
  simp only [Pi.smul_apply, rowCast, smul_eq_mul]
  push_cast
  rw [add_sub_cancel_left]

/-- **The defined graph forecast at a successful partner, with its coefficient in the kernel**
(`StageGraphObjs.relObj_rankOne`, keeping `w ∈ Q ⊂ K`, `‖w‖ ≤ C_z c`: "there is `w ∈ Q` with
`‖w‖ ≪ cd`", tex 4819–4823) -/
theorem relObj_rankOneQ (G : Cover (g := g) (κ := κ) μ)
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p)
    {K : DiscreteConstants} (hd : K.d = G.V.dV) {ρ : Measure (unitAreaLocus A)}
    [IsFiniteMeasure ρ] (hρM : ρ (μ.support)ᶜ = 0)
    (hρC : ∀ᵐ x ∂ρ, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC)
    {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} (R : ChartRestV2 P ρ W Bst) (s : ℕ)
    (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c Cz : ℝ)
    {h j : ℕ} {w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜)} (hc : P.cmp w.1.2.2 ∈ G.completeC)
    (htr : IsUnit ((labFrame G P w.1.2).transpose * labFrame G P w.2).det)
    (hok : (relObj G P hd hρM hρC R s Rf c Cz).GOK h j w) :
    ∃ z ∈ G.V.K.map (rowCastL G hd).toLinearMap, ∃ u ∈ planeOf G P hd w.1.2,
      eucl z ≤ Cz * (c * Real.exp (-(j : ℝ))) ∧ eucl (z - u) ≤ eucl z ∧
      ∀ cc, eucl (gIncK G P hd w.1.2 w.2 *ᵥ cc -
        ((coneMatK G P hd w.1.2 *ᵥ cc) ⬝ᵥ omK G hd *ᵥ rowCast G hd (labRow G P w.1.2)) •
          (z - u)) ≤
        tauRel h * (c * Real.exp (-(j : ℝ))) * eucl (coneMatK G P hd w.1.2 *ᵥ cc) := by
  obtain ⟨z, hzQ, hzn, hz⟩ := (relObj_GOK_iff G P hd hρM hρC R s Rf c Cz h j w).1 hok
  set F := coneMatK G P hd w.1.2 with hF
  have hej : 0 ≤ (Real.exp (j : ℝ))⁻¹ := (inv_pos.2 (Real.exp_pos _)).le
  have hzK : WithLp.ofLp z ∈ G.V.K.map (rowCastL G hd).toLinearMap := by
    obtain ⟨y, hy, hyz⟩ := relQ_le G P hd s w.1.2 hzQ
    rw [← hyz]; exact hy
  have hPu : projM F *ᵥ WithLp.ofLp z ∈ planeOf G P hd w.1.2 := by
    rw [mem_planeOf_iff]
    exact ⟨((F.transpose * F)⁻¹ * F.transpose) *ᵥ WithLp.ofLp z, by
      rw [Matrix.mulVec_mulVec]; rfl⟩
  have hv : WithLp.ofLp (mCLM (1 - projM F) z) = WithLp.ofLp z - projM F *ᵥ WithLp.ofLp z := by
    rw [mCLM_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hle : ‖mCLM (1 - projM F) z‖ ≤ ‖z‖ := by
    rw [norm_perp_eq_infDist (coneMatK_dich G P hd w.1.2)]
    simpa using infDist_le_dist_of_mem (x := z) (Submodule.zero_mem (colSp F))
  refine ⟨(Real.exp (j : ℝ))⁻¹ • WithLp.ofLp z, Submodule.smul_mem _ _ hzK,
    (Real.exp (j : ℝ))⁻¹ • (projM F *ᵥ WithLp.ofLp z), Submodule.smul_mem _ _ hPu, ?_, ?_,
    fun cc => ?_⟩
  · rw [MixedCase.eucl_smul, abs_of_nonneg hej, eucl_eq_norm, Real.exp_neg]
    calc (Real.exp (j : ℝ))⁻¹ * ‖z‖ ≤ (Real.exp (j : ℝ))⁻¹ * (Cz * c) :=
          mul_le_mul_of_nonneg_left hzn hej
      _ = _ := by ring
  · rw [← smul_sub, MixedCase.eucl_smul, MixedCase.eucl_smul, ← hv, eucl_eq_norm, eucl_eq_norm]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  · rw [← smul_sub, ← hv]
    have := rankOne_of_graphTest (isUnit_gram_coneMatK G P hd hc)
      (coneMatK_transpose_gIncK G P hd hc htr) (omK G hd *ᵥ rowCast G hd (labRow G P w.1.2))
      (Real.exp_pos (j : ℝ)) (tauRel h * c) z hz cc
    rw [← Real.exp_neg] at this ⊢
    calc _ ≤ tauRel h * c * Real.exp (-(j : ℝ)) * eucl (coneMatK G P hd w.1.2 *ᵥ cc) := this
      _ = _ := by ring

end Stage

end Sat7Rel
end RationalBilliards
