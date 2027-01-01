/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.NearTests
import RationalBilliards.Sec09_Counting.AbsoluteGraphTest
import RationalBilliards.Sec09_Counting.PlanesOfMessageCell

/-!
# The near tests of the discrete stage

The estimates for Lemma 9.6: the increment of the partner plane is at most a constant times the
test scale (`IncLip.hH`, tex 3841, 3887–3888), the block matrix and its inverse are `O(e^h)` (tex
3721–3723), the pairing is preserved (tex 3837), and the next cells contain the images.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat12Disc

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3 StageDiscV7 NearTwoMesh Disc38AbsTest
  RelPrefix58 StageTestsV4 Sat7Rel MixedCase StageRelV6 ChartRestStage Sat10Len

section Generic

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- **Data for the test inputs of one group of coordinates** (`NearTwoMesh.NearTestsGrp`, classes
and quotes there); `Ca, c₁, Cx` are the bounds of the matrices, of the next second row and of the
first row of the source, `ρm` the bound of the test scale at the retained visits, all known -/
structure NearLow (S : Skeleton K p₀) {h : ℕ} (G : ChartGrid S h) (Rn : ℝ) {d' : ℕ}
    (Am : Matrix (Fin K.d) (Fin K.d) ℝ → Matrix (Fin d') (Fin d') ℝ)
    (Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin d' → ℝ)) (Ppl : S.Pt → Submodule ℝ (Fin d' → ℝ))
    (emb : Fin (d' * d') → Fin G.n)
    (ms : ℕ → G.α → ℝ) (Sc : ℕ → ℕ → S.X → Set S.Pt) {k : ℕ}
    (Fr : ℕ → ℕ → S.X → Matrix (Fin d') (Fin k) ℝ)
    (Gi : ℕ → ℕ → S.X → S.Pt → Matrix (Fin d') (Fin k) ℝ)
    (cx : ℕ → ℕ → S.X → Fin k → ℝ) (ρs : ℕ → ℕ → S.X → ℝ) (Ca c₁ Cx ρm CH : ℝ) where
  /-- (D) the mesh -/
  hms : ∀ j k, 0 < ms j k
  /-- (D) the next message records the cell of the coordinates of the next plane (tex 2877) -/
  hz : ∀ N j ω, ω ∈ S.Ret N j ∩ S.Ret N (j + h) → ∀ i,
    |G.z (S.msgOf (S.out N j (j + h) ω)) (emb i) *
        ms j (G.key (S.msgOf (S.out N j (j + h) ω))) -
      projCoord rfl ((Epl N j ω).map (Am (S.A (S.out N j (j + h) ω))).mulVecLin) i| ≤
        ms j (G.key (S.msgOf (S.out N j (j + h) ω))) *
          G.r (G.key (S.msgOf (S.out N j (j + h) ω)))
  Cm : ℝ
  /-- (G) the main term in units of the next mesh (tex 3881, 3894) -/
  hmain : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω,
    Real.exp (-(h : ℝ)) * c₁ *
      distTo ((Epl N j ω).map (Am (S.A (S.out N j (j + h) ω))).mulVecLin)
        (Am (S.A (S.out N j (j + h) ω)) *ᵥ (Gi N j ω a *ᵥ cx N j ω)) ≤
      Cm * (ms j (G.key (S.msgOf (S.out N j (j + h) ω))) *
        G.r (G.key (S.msgOf (S.out N j (j + h) ω))))
  Cnx : ℝ
  /-- (D) a number -/
  hCnx : 0 ≤ Cnx
  /-- (G) the next width (tex 3882–3883, 3887–3888) -/
  hnx : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
    ρs N j ω ≤ Cnx * Real.exp (2 * h) *
      (ms j (G.key (S.msgOf (S.out N j (j + h) ω))) *
        G.r (G.key (S.msgOf (S.out N j (j + h) ω))))
  /-- (D) the planes of source and partner have one positive dimension: the full planes are planes
  of
  plaques of complete components (`p + 1`); the absolute planes have the dimension `p + 1 - s`, the
  partner carrying the ergodic label of the source, whose relative stabilizer is `S` (tex 2461–2466,
  2868–2872).  With it the Lipschitz bound of the coordinates (tex 3910–3911) is a theorem
  (`Sat7Rel.projCoord_lip`) -/
  hdim : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω,
    Module.finrank ℝ (Epl N j ω) = Module.finrank ℝ (Ppl a) ∧ 0 < Module.finrank ℝ (Ppl a)
  /-- (C) "Take `e^{2h} r_*` sufficiently small, by using late visits" (tex 3845–3846) -/
  hlate : Ca ^ 2 * Real.exp (2 * h) * CH * ρm ≤ 1 / 2
  /-- (C) the radius of the successor cells -/
  hRn : 4 * (2 * (Cm + c₁ * Ca * Cx * Cnx + Ca ^ 2 * Cnx)) ≤ Rn

/-- **the test data of one group of coordinates** from the lower bounds `NearLow` and the bounds of
the skeleton -/
noncomputable def NearLow.toGrp {S : Skeleton K p₀} {h : ℕ} {G : ChartGrid S h} {Rn : ℝ} {d' : ℕ}
    {Am : Matrix (Fin K.d) (Fin K.d) ℝ → Matrix (Fin d') (Fin d') ℝ}
    {Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin d' → ℝ)} {Ppl : S.Pt → Submodule ℝ (Fin d' → ℝ)}
    {emb : Fin (d' * d') → Fin G.n}
    {ms : ℕ → G.α → ℝ} {Sc : ℕ → ℕ → S.X → Set S.Pt} {k : ℕ}
    {Fr : ℕ → ℕ → S.X → Matrix (Fin d') (Fin k) ℝ}
    {Gi : ℕ → ℕ → S.X → S.Pt → Matrix (Fin d') (Fin k) ℝ}
    {cx : ℕ → ℕ → S.X → Fin k → ℝ} {ρs : ℕ → ℕ → S.X → ℝ} {Ca c₁ Cx ρm CH : ℝ}
    (T : NearLow S G Rn Am Epl Ppl emb ms Sc Fr Gi cx ρs Ca c₁ Cx ρm CH)
    {J : Matrix (Fin d') (Fin d') ℝ} {yv : ℕ → ℕ → S.X → Fin d' → ℝ}
    (hCH : 0 ≤ CH)
    (hH : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω, ∀ c,
      eucl (Gi N j ω a *ᵥ c) ≤ CH * ρs N j ω * eucl (Fr N j ω *ᵥ c))
    (hCa : 0 ≤ Ca) (hc₁ : 0 ≤ c₁) (hCx : 0 ≤ Cx)
    (hA : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ v : Fin d' → ℝ,
      eucl (Am (S.A (S.out N j (j + h) ω)) *ᵥ v) ≤ Ca * Real.exp h * eucl v)
    (hAi : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ v : Fin d' → ℝ,
      eucl v ≤ Ca * Real.exp h * eucl (Am (S.A (S.out N j (j + h) ω)) *ᵥ v))
    (hJ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
      (Am (S.A (S.out N j (j + h) ω))).transpose * J * Am (S.A (S.out N j (j + h) ω)) = J)
    (hnext : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ v₁ : Fin d' → ℝ,
      |v₁ ⬝ᵥ J *ᵥ (Real.exp h • (Am (S.A (S.out N j (j + h) ω)) *ᵥ yv N j ω))| ≤ c₁ * eucl v₁)
    (hx : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → eucl (Fr N j ω *ᵥ cx N j ω) ≤ Cx)
    (hρ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ρs N j ω ≤ ρm) :
    NearTestsGrp S G Rn Am Epl Ppl (projCoord rfl) emb ms Sc Fr Gi cx J yv ρs where
  Lz := 4
  hLz := by norm_num
  hms := T.hms
  hz := T.hz
  Ca := Ca
  hCa := hCa
  hA := hA
  hAi := hAi
  hJ := hJ
  c₁ := c₁
  hc₁ := hc₁
  hnext := hnext
  Cx := Cx
  hCx := hCx
  hx := hx
  CH := CH
  hCH := hCH
  hH := hH
  Cm := T.Cm
  hmain := T.hmain
  Cnx := T.Cnx
  hCnx := T.hCnx
  hnx := T.hnx
  hlip := by
    intro N j ω h1 h2 a ha δ' hδ i
    obtain ⟨hd, hpos⟩ := T.hdim N j ω h1 h2 a ha
    have hinj : Function.Injective (Am (S.A (S.out N j (j + h) ω))).mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have h4 := hAi N j ω h1 h2 x
      rw [show Am (S.A (S.out N j (j + h) ω)) *ᵥ x = 0 from hx] at h4
      have h5 : eucl x ≤ 0 := by simpa [eucl_eq_norm] using h4
      rw [eucl_eq_norm] at h5
      simpa using congrArg WithLp.ofLp (norm_le_zero_iff.1 h5)
    refine projCoord_lip rfl ?_ ?_ hδ i
    · rw [finrank_map_inj hinj, finrank_map_inj hinj]
      exact hd
    · rw [finrank_map_inj hinj]; exact hpos
  hlate := fun N j ω h1 h2 => (mul_le_mul_of_nonneg_left (hρ N j ω h1 h2)
    (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hCH)).trans T.hlate
  hRn := T.hRn

/-- **Data for Lemma 9.6 with two groups** (`Disc38AbsTest.NearTwoP`) -/
structure NearTwoLow (S : Skeleton K p₀) {h : ℕ} (G : ChartGrid S h) (Rn : ℝ)
    (Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)) (Ppl : S.Pt → Submodule ℝ (Fin K.d → ℝ))
    (Sc : ℕ → ℕ → S.X → Set S.Pt) {k : ℕ}
    (Fr : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin k) ℝ)
    (Gi : ℕ → ℕ → S.X → S.Pt → Matrix (Fin K.d) (Fin k) ℝ)
    (cx : ℕ → ℕ → S.X → Fin k → ℝ) (ρs : ℕ → ℕ → S.X → ℝ) {d₂ : ℕ}
    (Am : Matrix (Fin K.d) (Fin K.d) ℝ → Matrix (Fin d₂) (Fin d₂) ℝ)
    (Epl₂ : ℕ → ℕ → S.X → Submodule ℝ (Fin d₂ → ℝ)) (Ppl₂ : S.Pt → Submodule ℝ (Fin d₂ → ℝ))
    {k₂ : ℕ} (Fr₂ : ℕ → ℕ → S.X → Matrix (Fin d₂) (Fin k₂) ℝ)
    (Gi₂ : ℕ → ℕ → S.X → S.Pt → Matrix (Fin d₂) (Fin k₂) ℝ)
    (cx₂ : ℕ → ℕ → S.X → Fin k₂ → ℝ) (ρs₂ : ℕ → ℕ → S.X → ℝ)
    (Ca c₁ Cx ρm CH Ca₂ c₂ Cx₂ ρm₂ CH₂ : ℝ) where
  /-- (D) the places of the coordinates (entries of the orthogonal projector) in the grid -/
  e₁ : Fin (K.d * K.d) → Fin G.n
  ms₁ : ℕ → G.α → ℝ
  /-- (G/D) the full plane -/
  T₁ : NearLow S G Rn (fun B => B) Epl Ppl e₁ ms₁ Sc Fr Gi cx ρs Ca c₁ Cx ρm CH
  e₂ : Fin (d₂ * d₂) → Fin G.n
  ms₂ : ℕ → G.α → ℝ
  /-- (G/D) the absolute plane -/
  T₂ : NearLow S G Rn Am Epl₂ Ppl₂ e₂ ms₂ Sc Fr₂ Gi₂ cx₂ ρs₂ Ca₂ c₂ Cx₂ ρm₂ CH₂
  /-- (D) every coordinate of the grid belongs to a group -/
  hcov : ∀ i : Fin G.n, (∃ i₁, e₁ i₁ = i) ∨ ∃ i₂, e₂ i₂ = i

/-- the test data of both groups of coordinates from the lower bounds -/
noncomputable def NearTwoLow.toP {S : Skeleton K p₀} {h : ℕ} {G : ChartGrid S h} {Rn : ℝ}
    {Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)} {Ppl : S.Pt → Submodule ℝ (Fin K.d → ℝ)}
    {Sc : ℕ → ℕ → S.X → Set S.Pt} {k : ℕ}
    {Fr : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin k) ℝ}
    {Gi : ℕ → ℕ → S.X → S.Pt → Matrix (Fin K.d) (Fin k) ℝ}
    {cx : ℕ → ℕ → S.X → Fin k → ℝ} {J : Matrix (Fin K.d) (Fin K.d) ℝ} {ρs : ℕ → ℕ → S.X → ℝ} {d₂ :
        ℕ}
    {Am : Matrix (Fin K.d) (Fin K.d) ℝ → Matrix (Fin d₂) (Fin d₂) ℝ}
    {Epl₂ : ℕ → ℕ → S.X → Submodule ℝ (Fin d₂ → ℝ)} {Ppl₂ : S.Pt → Submodule ℝ (Fin d₂ → ℝ)}
    {k₂ : ℕ} {Fr₂ : ℕ → ℕ → S.X → Matrix (Fin d₂) (Fin k₂) ℝ}
    {Gi₂ : ℕ → ℕ → S.X → S.Pt → Matrix (Fin d₂) (Fin k₂) ℝ}
    {cx₂ : ℕ → ℕ → S.X → Fin k₂ → ℝ} {J₂ : Matrix (Fin d₂) (Fin d₂) ℝ}
    {yv₂ : ℕ → ℕ → S.X → Fin d₂ → ℝ} {ρs₂ : ℕ → ℕ → S.X → ℝ}
    {Ca c₁ Cx ρm CH Ca₂ c₂ Cx₂ ρm₂ CH₂ : ℝ}
    (D : NearTwoLow S G Rn Epl Ppl Sc Fr Gi cx ρs Am Epl₂ Ppl₂ Fr₂ Gi₂ cx₂ ρs₂ Ca c₁ Cx ρm CH Ca₂
      c₂ Cx₂ ρm₂ CH₂)
    (g₁ : ∀ {ms : ℕ → G.α → ℝ}, NearLow S G Rn (fun B => B) Epl Ppl D.e₁ ms Sc Fr Gi cx ρs Ca c₁ Cx
        ρm CH →
      NearTestsGrp S G Rn (fun B => B) Epl Ppl (projCoord rfl) D.e₁ ms Sc Fr Gi cx J
        (fun N j ω => S.y N j ω) ρs)
    (g₂ : ∀ {ms : ℕ → G.α → ℝ}, NearLow S G Rn Am Epl₂ Ppl₂ D.e₂ ms Sc Fr₂ Gi₂ cx₂ ρs₂ Ca₂ c₂ Cx₂
        ρm₂ CH₂ →
      NearTestsGrp S G Rn Am Epl₂ Ppl₂ (projCoord rfl) D.e₂ ms Sc Fr₂ Gi₂ cx₂ J₂ yv₂ ρs₂) :
    NearTwoP S G Rn Epl Ppl Sc Fr Gi cx J ρs Am Epl₂ Ppl₂ Fr₂ Gi₂ cx₂ J₂ yv₂ ρs₂ :=
  ⟨_, _, D.e₁, D.ms₁, g₁ D.T₁, _, _, D.e₂, D.ms₂, g₂ D.T₂, D.hcov⟩

open DiscreteBuilder23 in
/-- the test scale at a visit `j ≥ j_l` with depth at least `W_l` -/
lemma testScaleD_le {Z : Type} {W : ℕ → Z → ℝ} {T : TestPar} (hc : 0 ≤ T.c) (hcr : 0 ≤ T.cr) {N j jl
    : ℕ}
    {ω : Z} {Wl : ℝ} (hj : jl ≤ j) (hW : Wl ≤ W j ω) :
    testScaleD W T N j ω ≤ T.c * Real.exp (-Wl) + T.cr * Real.exp (-(jl : ℝ)) :=
  add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hW)) hc)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (Nat.cast_le.2 hj))) hcr)

end Generic

section Linear

open Dynamics Moduli Thm18 StageCodingV3 StageGoodBlocks StageGraphObjs StageChartsV2 StratumCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ) {K : DiscreteConstants} (hd : K.d = G.V.dV)

/-- the bound of the pairing with a second row of size at most `Rb` -/
noncomputable def cRow (Rb : ℝ) : ℝ := entrySum (omK G hd) * Rb

/-- the bound of `Π B Π + (1 - Π)` -/
noncomputable def cAbs (C : ℝ) : ℝ := entrySum (absK G hd) ^ 2 * C + 1 + entrySum (absK G hd)

lemma absK_idem (v : Fin K.d → ℝ) : absK G hd *ᵥ (absK G hd *ᵥ v) = absK G hd *ᵥ v := by
  obtain ⟨v, rfl⟩ := exists_rowCast_eq G hd v
  have h : absProj G *ᵥ v - v ∈ G.V.K := by
    refine LinearMap.mem_ker.2 ?_
    rw [map_sub, absP_absProj_mulVec, sub_self]
  have h1 := absProj_mulVec_of_mem_K G h
  rw [Matrix.mulVec_sub, sub_eq_zero] at h1
  rw [absK_mulVec_rowCast, absK_mulVec_rowCast, h1]

/-- a block matrix fixes the vectors killed by the absolute projector (tex 4933, `Cover.ρ_K`) -/
lemma blockMat_fix (h j : ℕ) (ω : unitAreaLocus A) {v : Fin K.d → ℝ} (hv : absK G hd *ᵥ v = 0) :
    blockMat G hd h j ω *ᵥ v = v := by
  refine Sat7Rel.flatCast_fix G hd _ v ?_
  obtain ⟨v, rfl⟩ := exists_rowCast_eq G hd v
  refine ⟨v, LinearMap.mem_ker.2 ?_, rfl⟩
  rw [absK_mulVec_rowCast] at hv
  have h1 : absProj G *ᵥ v = 0 := by
    funext i
    have := congrFun hv ((finCongr hd).symm i)
    simpa [rowCast] using this
  rw [← absP_absProj_mulVec, h1, map_zero]

lemma amAbs_mulVec (B : Matrix (Fin K.d) (Fin K.d) ℝ) (v : Fin K.d → ℝ) :
    amAbs G hd B *ᵥ v = absK G hd *ᵥ (B *ᵥ (absK G hd *ᵥ v)) + (v - absK G hd *ᵥ v) := by
  rw [amAbs, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **the absolute map is `O(e^h)`** (tex 3721, 3872) -/
lemma eucl_amAbs_le {B : Matrix (Fin K.d) (Fin K.d) ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ℕ)
    (hB : ∀ v, eucl (B *ᵥ v) ≤ C * Real.exp h * eucl v) (v : Fin K.d → ℝ) :
    eucl (amAbs G hd B *ᵥ v) ≤ cAbs G hd C * Real.exp h * eucl v := by
  have hs := Sat11Row.entrySum_nonneg' (absK G hd)
  set s := entrySum (absK G hd)
  have hP : ∀ u, eucl (absK G hd *ᵥ u) ≤ s * eucl u := eucl_mulVec_le _
  have he : (1 : ℝ) ≤ Real.exp h := Real.one_le_exp (Nat.cast_nonneg h)
  have hv := eucl_nonneg v
  rw [amAbs_mulVec, sub_eq_add_neg]
  calc _ ≤ eucl (absK G hd *ᵥ (B *ᵥ (absK G hd *ᵥ v))) + eucl (v + -(absK G hd *ᵥ v)) :=
        eucl_add_le _ _
    _ ≤ s * (C * Real.exp h * (s * eucl v)) + (eucl v + s * eucl v) := by
        refine add_le_add ((hP _).trans (mul_le_mul_of_nonneg_left ((hB _).trans
          (mul_le_mul_of_nonneg_left (hP v) (by positivity))) hs)) ?_
        refine (eucl_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [show eucl (-(absK G hd *ᵥ v)) = eucl (absK G hd *ᵥ v) by
          rw [eucl_eq_norm, eucl_eq_norm, WithLp.toLp_neg, norm_neg]]
        exact hP v
    _ ≤ _ := by
        have h1 : 0 ≤ (1 + s) * eucl v * (Real.exp h - 1) := by
          have : 0 ≤ Real.exp h - 1 := by linarith
          positivity
        unfold cAbs
        nlinarith

/-- **and so is its inverse** -/
lemma eucl_le_amAbs {C : ℝ} (hC : 0 ≤ C) (h j : ℕ) (ω : unitAreaLocus A)
    (hB : ∀ v, eucl v ≤ C * Real.exp h * eucl (blockMat G hd h j ω *ᵥ v)) (v : Fin K.d → ℝ) :
    eucl v ≤ cAbs G hd C * Real.exp h * eucl (amAbs G hd (blockMat G hd h j ω) *ᵥ v) := by
  have hs := Sat11Row.entrySum_nonneg' (absK G hd)
  set s := entrySum (absK G hd)
  set B := blockMat G hd h j ω
  set Pr := absK G hd
  have hP : ∀ u, eucl (Pr *ᵥ u) ≤ s * eucl u := eucl_mulVec_le _
  have hid := absK_idem G hd
  have he : (1 : ℝ) ≤ Real.exp h := Real.one_le_exp (Nat.cast_nonneg h)
  set w := amAbs G hd B *ᵥ v with hw
  have hw' : w = Pr *ᵥ (B *ᵥ (Pr *ᵥ v)) + (v - Pr *ᵥ v) := amAbs_mulVec G hd B v
  have h1 : Pr *ᵥ w = Pr *ᵥ (B *ᵥ (Pr *ᵥ v)) := by
    rw [hw', Matrix.mulVec_add, Matrix.mulVec_sub, hid, hid, sub_self, add_zero]
  have h2 : v - Pr *ᵥ v = w - Pr *ᵥ w := by rw [h1, hw']; abel
  set u := B *ᵥ (Pr *ᵥ v) - Pr *ᵥ w with hu
  have hu0 : Pr *ᵥ u = 0 := by rw [hu, Matrix.mulVec_sub, hid, h1, sub_self]
  have h3 : B *ᵥ (Pr *ᵥ v - u) = Pr *ᵥ w := by
    rw [Matrix.mulVec_sub, blockMat_fix G hd h j ω hu0, hu]; abel
  have h4 : Pr *ᵥ (Pr *ᵥ v - u) = Pr *ᵥ v := by rw [Matrix.mulVec_sub, hid, hu0, sub_zero]
  have h5 : eucl (Pr *ᵥ v) ≤ s * (C * Real.exp h * (s * eucl w)) := by
    rw [← h4]
    refine (hP _).trans (mul_le_mul_of_nonneg_left ((hB _).trans ?_) hs)
    rw [h3]
    exact mul_le_mul_of_nonneg_left (hP w) (by positivity)
  have h6 : eucl (w - Pr *ᵥ w) ≤ eucl w + s * eucl w := by
    rw [sub_eq_add_neg]
    refine (eucl_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [show eucl (-(Pr *ᵥ w)) = eucl (Pr *ᵥ w) by
      rw [eucl_eq_norm, eucl_eq_norm, WithLp.toLp_neg, norm_neg]]
    exact hP w
  have hw0 := eucl_nonneg w
  have e : v = Pr *ᵥ v + (v - Pr *ᵥ v) := by abel
  calc eucl v = eucl (Pr *ᵥ v + (v - Pr *ᵥ v)) := by rw [← e]
    _ ≤ eucl (Pr *ᵥ v) + eucl (v - Pr *ᵥ v) := eucl_add_le _ _
    _ ≤ s * (C * Real.exp h * (s * eucl w)) + (eucl w + s * eucl w) :=
        add_le_add h5 (by rw [h2]; exact h6)
    _ ≤ _ := by
        have h1 : 0 ≤ (1 + s) * eucl w * (Real.exp h - 1) := by
          have : 0 ≤ Real.exp h - 1 := by linarith
          positivity
        unfold cAbs
        nlinarith

/-- the pairing does not see the difference between the absolute and the full block matrix -/
lemma omK_amAbs_mulVec (h j : ℕ) (ω : unitAreaLocus A) (v : Fin K.d → ℝ) :
    omK G hd *ᵥ (amAbs G hd (blockMat G hd h j ω) *ᵥ v) =
      omK G hd *ᵥ (blockMat G hd h j ω *ᵥ v) := by
  have hJ : ∀ u, omK G hd *ᵥ (absK G hd *ᵥ u) = omK G hd *ᵥ u := fun u => by
    rw [Matrix.mulVec_mulVec, omK_mul_absK]
  have h0 : absK G hd *ᵥ (v - absK G hd *ᵥ v) = 0 := by
    rw [Matrix.mulVec_sub, absK_idem, sub_self]
  have h1 := blockMat_fix G hd h j ω h0
  rw [amAbs_mulVec, Matrix.mulVec_add, hJ, Matrix.mulVec_sub, hJ, sub_self, add_zero]
  rw [Matrix.mulVec_sub] at h1
  have h2 : blockMat G hd h j ω *ᵥ (absK G hd *ᵥ v) =
      blockMat G hd h j ω *ᵥ v - (v - absK G hd *ᵥ v) := by rw [← h1]; abel
  rw [h2, Matrix.mulVec_sub, Matrix.mulVec_sub, hJ, sub_self, sub_zero]

lemma cRow_nonneg {Rb : ℝ} (hRb : 0 ≤ Rb) : 0 ≤ cRow G hd Rb :=
  mul_nonneg (Sat11Row.entrySum_nonneg' _) hRb

lemma cAbs_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ cAbs G hd C := by
  have hs := Sat11Row.entrySum_nonneg' (absK G hd)
  unfold cAbs; positivity

/-- **the next second row is bounded** (tex 3838) -/
lemma abs_next_le {h j : ℕ} {ω : unitAreaLocus A} (hω : ω ∈ G.good) {Rb : ℝ}
    (hy : eucl (rows G (j + h) ω).2 ≤ Rb) (v₁ : Fin K.d → ℝ) :
    |v₁ ⬝ᵥ omK G hd *ᵥ (Real.exp h • (blockMat G hd h j ω *ᵥ rowCast G hd (rows G j ω).2))| ≤
      cRow G hd Rb * eucl v₁ := by
  rw [show Real.exp h • (blockMat G hd h j ω *ᵥ rowCast G hd (rows G j ω).2) =
    rowCast G hd (rows G (j + h) ω).2 from Sat7Rel.flatCast_next G hd j h hω]
  refine (Sat7Rel.abs_dot_le_eucl _ _).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ((eucl_mulVec_le _ _).trans ?_) (eucl_nonneg _)
  rw [eucl_rowCast7]
  exact mul_le_mul_of_nonneg_left hy (Sat11Row.entrySum_nonneg' _)

/-- the same for the absolute map -/
lemma abs_next_le_abs {h j : ℕ} {ω : unitAreaLocus A} (hω : ω ∈ G.good) {Rb : ℝ}
    (hy : eucl (rows G (j + h) ω).2 ≤ Rb) (v₁ : Fin K.d → ℝ) :
    |v₁ ⬝ᵥ omK G hd *ᵥ (Real.exp h • (amAbs G hd (blockMat G hd h j ω) *ᵥ
      rowCast G hd (rows G j ω).2))| ≤ cRow G hd Rb * eucl v₁ := by
  have h1 := abs_next_le G hd hω hy v₁
  rwa [Matrix.mulVec_smul, omK_amAbs_mulVec, ← Matrix.mulVec_smul] 

/-- the test scale of the absolute plane at a depth at least `W_l` -/
lemma rhoAbs_le {W : ℕ → unitAreaLocus A → ℝ} {T : TestPar} (hc : 0 ≤ T.c) {κ₂ : ℝ}
    (hκ : 0 ≤ κ₂) {N j : ℕ} {ω : unitAreaLocus A} {Wl : ℝ} (hW : Wl ≤ W j ω) :
    ρsAbs W T κ₂ N j ω ≤ κ₂ * (T.c * Real.exp (-Wl)) :=
  mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hW)) hc) hκ

variable {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p)

/-- **the first row of the source is bounded**, in the frame of the full plane (tex 3795) -/
lemma eucl_src_le {j : ℕ} {ω : unitAreaLocus A} (hg : ω ∈ goodAt G j)
    (hc : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ G.completeC) {Rb : ℝ}
    (hx : eucl (rows G j ω).1 ≤ Rb) :
    eucl (coneMatK G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone G P j ω) ≤ Rb := by
  rw [coneMatK_eq_labFrame G P hd hc, (stratum_rows G P hg hc).1, eucl_rowCast7]
  exact hx

/-- **and in the frame of the absolute plane**: the vector there is `π x` -/
lemma eucl_srcAbs_le {j : ℕ} {ω : unitAreaLocus A} (hg : ω ∈ goodAt G j)
    (hc : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ G.completeC) {Rb : ℝ}
    (hx : eucl (rows G j ω).1 ≤ Rb) {k₂ : ℕ} (L : ℕ × P.𝒜 → Matrix (Fin (p + 1)) (Fin k₂) ℝ)
    (cx : Fin k₂ → ℝ)
    (hLF : labFrame G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ
      (srcCone G P j ω - L (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ cx) ∈ G.V.K) :
    eucl (frAbs G P hd L (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ cx) ≤ entrySum (absK G hd) * Rb := by
  have h1 := absProj_mulVec_of_mem_K G hLF
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sub_eq_zero, (stratum_rows G P hg hc).1] at h1
  rw [frAbs_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← h1, ← absK_mulVec_rowCast]
  refine (eucl_mulVec_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (Sat11Row.entrySum_nonneg' _))
  rw [eucl_rowCast7]; exact hx

/-- **The increments are Lipschitz in the coordinates of the message code** (tex 2848, 2877,
3063–3080),
for the retained sources and their partners; `Ret`, `Sc` as in `Sat7DiscAbs.AbsLow`; `κQ`: `0` if
`Q = 0`, when "all `Q` terms and meshes disappear" (tex 2880), else `1` -/
structure IncLip (h : ℕ) (C : CodeIn P) (Ret : ℕ → ℕ → Set (unitAreaLocus A))
    (Sc : ℕ → ℕ → unitAreaLocus A → Set (ℕ × P.𝒜)) (κ₂ κQ : ℝ) where
  CL : ℝ
  /-- (D) a number -/
  hCL : 0 ≤ CL
  /-- (C) the lower bound of `π` on the complement of `S` can be enlarged -/
  hκ₂ : 1 ≤ κ₂
  /-- (G) the full increment, along the cells of the plane `P` and of the graph over it into `Q` -/
  hfull : ∀ N j ω, ω ∈ Ret N j → ω ∈ Ret N (j + h) → ∀ a ∈ Sc N j ω, ∀ s s' : ℝ, 0 ≤ s → 0 ≤ s' →
    (∀ k, |C.pc a k - C.pc (PlaqueAtlasT.earlyPt P j ω).1 k| ≤ s) →
    (∀ k, |C.gc a k - C.gc (PlaqueAtlasT.earlyPt P j ω).1 k| ≤ s') → ∀ c,
    eucl (gIncLK G P hd (PlaqueAtlasT.earlyPt P j ω).1 a *ᵥ c) ≤
      CL * (s + κQ * s') * eucl (coneMatK G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c)
  /-- (G) the absolute increment `H`, which factors through `π` ("both maps kill `S`", tex
  3073–3075),
  along the cells of `P` only -/
  habs : ∀ N j ω, ω ∈ Ret N j → ω ∈ Ret N (j + h) → ∀ a ∈ Sc N j ω, ∀ s : ℝ, 0 ≤ s →
    (∀ k, |C.pc a k - C.pc (PlaqueAtlasT.earlyPt P j ω).1 k| ≤ s) → ∀ c,
    eucl (absK G hd *ᵥ (gIncLK G P hd (PlaqueAtlasT.earlyPt P j ω).1 a *ᵥ c)) ≤
      CL * s * eucl (absK G hd *ᵥ (coneMatK G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c))

variable {G P hd} {h : ℕ} {C : CodeIn P} {Tp : TestPar} {Ret : ℕ → ℕ → Set (unitAreaLocus A)}
  {Sc : ℕ → ℕ → unitAreaLocus A → Set (ℕ × P.𝒜)} {κ₂ κQ : ℝ} {W : ℕ → unitAreaLocus A → ℝ}

/-- the side of the plane cell of the message against the depth: `c e^{-m} ≤ e² c e^{-W_j}` -/
lemma side_le {c x : ℝ} (hc : 0 ≤ c) {m : ℤ} (hm : x - m < 2) :
    c * Real.exp (-(m : ℝ)) ≤ Real.exp 2 * (c * Real.exp (-x)) := by
  have h1 : Real.exp (-(m : ℝ)) ≤ Real.exp 2 * Real.exp (-x) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  calc _ ≤ c * (Real.exp 2 * Real.exp (-x)) := mul_le_mul_of_nonneg_left h1 hc
    _ = _ := by ring

/-- **`‖H_*‖ ≪ r_*` in the full plane** (tex 3841, 3887–3888), `r_* = c D_j + c_r e^{-j}`, for a
partner in the matching cell -/
theorem IncLip.hH (L : IncLip G hd P h C Ret Sc κ₂ κQ) (hκQ : 0 ≤ κQ) (hwc : C.c ≤ Tp.c)
    (hwcr : κQ * C.cr ≤ Tp.cr) {N j : ℕ} {ω : unitAreaLocus A}
    (h1 : ω ∈ Ret N j) (h2 : ω ∈ Ret N (j + h)) {a : ℕ × P.𝒜} (ha : a ∈ Sc N j ω) {m : ℤ}
    (hm : W j ω - m < 2)
    (hp : cellZ (C.c * Real.exp (-(m : ℝ))) (C.pc a) =
      cellZ (C.c * Real.exp (-(m : ℝ))) (C.pc (PlaqueAtlasT.earlyPt P j ω).1))
    (hg : cellZ (C.cr * Real.exp (-(j : ℝ))) (C.gc a) =
      cellZ (C.cr * Real.exp (-(j : ℝ))) (C.gc (PlaqueAtlasT.earlyPt P j ω).1))
    (c : Fin (p + 1) → ℝ) :
    eucl (gIncLK G P hd (PlaqueAtlasT.earlyPt P j ω).1 a *ᵥ c) ≤
      L.CL * Real.exp 2 * DiscreteBuilder23.testScaleD W Tp N j ω *
        eucl (coneMatK G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c) := by
  have hs := mul_pos C.hc (Real.exp_pos (-(m : ℝ)))
  have hs' := mul_pos C.hcr (Real.exp_pos (-(j : ℝ)))
  refine (L.hfull N j ω h1 h2 a ha _ _ hs.le hs'.le (abs_sub_le_of_cellZ hs hp)
    (abs_sub_le_of_cellZ hs' hg) c).trans (mul_le_mul_of_nonneg_right ?_ (eucl_nonneg _))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ L.hCL
  rw [DiscreteBuilder23.testScaleD, mul_add]
  refine add_le_add ((side_le C.hc.le hm).trans ?_) ?_
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwc (Real.exp_pos _).le)
      (Real.exp_pos _).le
  · have h3 : 0 ≤ Tp.cr * Real.exp (-(j : ℝ)) :=
      mul_nonneg ((mul_nonneg hκQ C.hcr.le).trans hwcr) (Real.exp_pos _).le
    calc _ = κQ * C.cr * Real.exp (-(j : ℝ)) := by ring
      _ ≤ Tp.cr * Real.exp (-(j : ℝ)) := mul_le_mul_of_nonneg_right hwcr (Real.exp_pos _).le
      _ ≤ _ := le_mul_of_one_le_left h3 (Real.one_le_exp (by norm_num))

/-- the absolute part of the increment is `O(c D_j)` (tex 3888: "The absolute increment costs
`O(cD_j)`
in the full graph") -/
theorem IncLip.hHu (L : IncLip G hd P h C Ret Sc κ₂ κQ) {N j : ℕ} {ω : unitAreaLocus A}
    (h1 : ω ∈ Ret N j) (h2 : ω ∈ Ret N (j + h)) {a : ℕ × P.𝒜} (ha : a ∈ Sc N j ω) {m : ℤ}
    (hm : W j ω - m < 2)
    (hp : cellZ (C.c * Real.exp (-(m : ℝ))) (C.pc a) =
      cellZ (C.c * Real.exp (-(m : ℝ))) (C.pc (PlaqueAtlasT.earlyPt P j ω).1))
    (c : Fin (p + 1) → ℝ) :
    eucl (absK G hd *ᵥ (gIncLK G P hd (PlaqueAtlasT.earlyPt P j ω).1 a *ᵥ c)) ≤
      L.CL * Real.exp 2 * (C.c * Real.exp (-W j ω)) *
        eucl (absK G hd *ᵥ (coneMatK G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c)) := by
  have hs := mul_pos C.hc (Real.exp_pos (-(m : ℝ)))
  refine (L.habs N j ω h1 h2 a ha _ hs.le (abs_sub_le_of_cellZ hs hp) _).trans
    (mul_le_mul_of_nonneg_right ?_ (eucl_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (side_le C.hc.le hm) L.hCL

/-- **`‖H_*‖ ≪ r_*` in the absolute plane** (tex 3872–3874), `r_* = κ₂ c D_j` -/
theorem IncLip.hHabs (L : IncLip G hd P h C Ret Sc κ₂ κQ) (hwc : C.c ≤ Tp.c) {N j : ℕ} {ω :
    unitAreaLocus A}
    (h1 : ω ∈ Ret N j) (h2 : ω ∈ Ret N (j + h)) {a : ℕ × P.𝒜} (ha : a ∈ Sc N j ω) {m : ℤ}
    (hm : W j ω - m < 2)
    (hp : cellZ (C.c * Real.exp (-(m : ℝ))) (C.pc a) =
      cellZ (C.c * Real.exp (-(m : ℝ))) (C.pc (PlaqueAtlasT.earlyPt P j ω).1))
    (hc : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ G.completeC)
    {k₂ : ℕ} (Lc : ℕ × P.𝒜 → Matrix (Fin (p + 1)) (Fin k₂) ℝ) (c : Fin k₂ → ℝ) :
    eucl (giAbs G P hd Lc (PlaqueAtlasT.earlyPt P j ω).1 a *ᵥ c) ≤
      L.CL * Real.exp 2 * ρsAbs W Tp κ₂ N j ω *
        eucl (frAbs G P hd Lc (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c) := by
  have hs := mul_pos C.hc (Real.exp_pos (-(m : ℝ)))
  have e1 : giAbs G P hd Lc (PlaqueAtlasT.earlyPt P j ω).1 a *ᵥ c =
      absK G hd *ᵥ (gIncLK G P hd (PlaqueAtlasT.earlyPt P j ω).1 a *ᵥ
        (Lc (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c)) := by
    rw [giAbs_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gIncLK_mulVec,
      absK_mulVec_rowCast]
  have e2 : frAbs G P hd Lc (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c =
      absK G hd *ᵥ (coneMatK G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ
        (Lc (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c)) := by
    rw [frAbs_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, coneMatK_eq_labFrame G P hd
        hc,
      absK_mulVec_rowCast]
  rw [e1, e2]
  refine (L.habs N j ω h1 h2 a ha _ hs.le (abs_sub_le_of_cellZ hs hp) _).trans
    (mul_le_mul_of_nonneg_right ?_ (eucl_nonneg _))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((side_le C.hc.le hm).trans ?_) L.hCL
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h3 : 0 ≤ Tp.c * Real.exp (-W j ω) := mul_nonneg (C.hc.le.trans hwc) (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_right hwc (Real.exp_pos _).le).trans
    (le_mul_of_one_le_left h3 L.hκ₂)

end Linear

end Sat12Disc
end RationalBilliards
