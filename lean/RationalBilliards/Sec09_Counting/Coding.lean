/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.ChartInterface

/-!
# The coding of Definition 9.1 on the marked cover

Definition 9.1 with its objects defined from the marked cover: the countable group of flat matrices
of the deck group (`flatHom`), the return matrix between two visits, the message and the partner
law; only the finite partition into cells is chosen. Paper: tex 2187, 1630–1636, 3615–3616,
3719–3720, 3597–3606.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace StageCodingV3

open Dynamics Moduli Thm18 StratumSkel StratumDisc StratumDisc2 StratumCharts ExperimentCore
  DiscreteAssembly StageChartsV2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-! ## Flat matrices and the actual transports -/

section Flat

variable (G : Cover (g := g) (κ := κ) μ)

/-- **The flat matrix of a deck element**: the matrix of `ρ γ` in the coordinates of `V`
("In the marked cover the row tangent space is the same vector space `V` throughout",
tex 2202–2203; "Deck matrices form a countable system", tex 2187). -/
noncomputable def flatHom : G.Γ →* Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ where
  toFun γ := LinearMap.toMatrix' (G.ρ γ).toLinearMap
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul, ← LinearMap.toMatrix'_comp]
    rfl

/-- **The countable group of flat matrices** (the field `𝒯` of the coding): the image of the deck
group.  Discrete σ-algebra. -/
def FlatT : Type := ↥(MonoidHom.mrange (flatHom G))

noncomputable instance : Monoid (FlatT G) :=
  inferInstanceAs (Monoid ↥(MonoidHom.mrange (flatHom G)))

/-- the flat matrix of a deck element, as an element of `FlatT` -/
noncomputable def flatOf : G.Γ →* FlatT G := (flatHom G).mrangeRestrict

instance : Countable (FlatT G) := (MonoidHom.mrangeRestrict_surjective (flatHom G)).countable

instance : MeasurableSpace (FlatT G) := ⊤

instance : MeasurableSingletonClass (FlatT G) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- the underlying matrix -/
def FlatT.mat (t : FlatT G) : Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ := t.1

lemma flatOf_mat (γ : G.Γ) : (flatOf G γ).mat = flatHom G γ := rfl

lemma flatHom_mulVec (γ : G.Γ) (v : Fin G.V.dV → ℝ) : flatHom G γ *ᵥ v = G.ρ γ v :=
  LinearMap.toMatrix'_mulVec _ v

lemma flatOf_inv_mat_inv (γ : G.Γ) : (flatOf G γ⁻¹).mat⁻¹ = flatHom G γ := by
  rw [flatOf_mat]
  refine Matrix.inv_eq_right_inv ?_
  rw [← map_mul, inv_mul_cancel, map_one]

lemma FlatT.mat_inv_inv (t : FlatT G) : t.mat⁻¹⁻¹ = t.mat := by
  obtain ⟨M, γ, rfl⟩ := t
  have h1 : (flatHom G γ)⁻¹ = flatHom G γ⁻¹ :=
    Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])
  have h2 : (flatHom G γ⁻¹)⁻¹ = flatHom G γ :=
    Matrix.inv_eq_right_inv (by rw [← map_mul, inv_mul_cancel, map_one])
  show (flatHom G γ)⁻¹⁻¹ = flatHom G γ
  rw [h1, h2]

lemma FlatT.ext_mat {t t' : FlatT G} (h : t.mat = t'.mat) : t = t' := Subtype.ext h

lemma deckElt_of_not_good {h : SL(2, ℝ)} {x : unitAreaLocus A} (hx : x ∉ G.good) :
    G.deckElt h x = 1 := by
  simp only [Cover.deckElt, hx, ↓reduceDIte]

/-- **The deck element of the actual transport from time `-j` to time zero**:
`a_j · sec(a_{-j} ω) = γ_j · sec ω` (`deckElt_spec`; `1` off the good locus).  The return matrix
`T = A(a_j, Z_j)` "read in two marked charts" (Convention 6.1, tex 1630–1636) is `ρ(γ_j)⁻¹`. -/
noncomputable def γret (j : ℕ) (ω : unitAreaLocus A) : G.Γ :=
  G.deckElt (SL2.aSL (j : ℝ)) (SL2.aSL (-(j : ℝ)) • ω)

/-- **The deck element of the actual transport between the times `-j'` and `-j`**:
`a_{j'-j} · sec(a_{-j'} ω) = δ · sec(a_{-j} ω)`. -/
noncomputable def γint (j j' : ℕ) (ω : unitAreaLocus A) : G.Γ :=
  G.deckElt (SL2.aSL ((j' : ℝ) - j)) (SL2.aSL (-(j' : ℝ)) • ω)

lemma smul_aSL_aSL (s t : ℝ) (ω : unitAreaLocus A) :
    SL2.aSL s • SL2.aSL t • ω = SL2.aSL (s + t) • ω := by
  rw [smul_smul, SL2.aSL_mul]

/-- **Composition of the actual transports** (deck cocycle identity `deckElt_mul`):
`γ_{j'} = δ_{j,j'} γ_j`, for every source (both sides are `1` off the good locus). -/
theorem γret_cocycle (j j' : ℕ) (ω : unitAreaLocus A) :
    γret G j' ω = γint G j j' ω * γret G j ω := by
  have hx : SL2.aSL ((j' : ℝ) - j) • SL2.aSL (-(j' : ℝ)) • ω = SL2.aSL (-(j : ℝ)) • ω := by
    rw [smul_aSL_aSL]; congr 2; ring
  by_cases hω : ω ∈ G.good
  · have hg : SL2.aSL (-(j' : ℝ)) • ω ∈ G.good := (G.smul_mem_good_iff _ _).2 hω
    have h := G.deckElt_mul (SL2.aSL (j : ℝ)) (SL2.aSL ((j' : ℝ) - j)) hg
    rw [SL2.aSL_mul, hx, show (j : ℝ) + ((j' : ℝ) - j) = j' by ring] at h
    exact h
  · have h1 : SL2.aSL (-(j' : ℝ)) • ω ∉ G.good := fun h => hω ((G.smul_mem_good_iff _ _).1 h)
    have h2 : SL2.aSL (-(j : ℝ)) • ω ∉ G.good := fun h => hω ((G.smul_mem_good_iff _ _).1 h)
    simp only [γret, γint, deckElt_of_not_good G h1, deckElt_of_not_good G h2, mul_one]

lemma γint_self (j : ℕ) (ω : unitAreaLocus A) : γint G j j ω = 1 := by
  simp only [γint, sub_self, SL2.aSL_zero, Cover.deckElt_one]

lemma γint_zero (j : ℕ) (ω : unitAreaLocus A) : γint G 0 j ω = γret G j ω := by
  simp only [γint, γret, Nat.cast_zero, sub_zero]

/-- **The rows of the actual marked earlier point** `sec(a_{-j} ω)` in the fixed frame of `V`. -/
noncomputable def rows (j : ℕ) (ω : unitAreaLocus A) : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) :=
  G.dev (G.sec (SL2.aSL (-(j : ℝ)) • ω))

/-- **The intervening flat matrix transports the actual rows**: with `A = ρ(δ_{j,j'})`, the rows
at time `-j'` are `(e^{-(j'-j)} A x, e^{j'-j} A y)` (tex 3719–3720), from `deckElt_spec`,
`dev_deck` and `dev_aSL`. -/
theorem rows_transport (j j' : ℕ) {ω : unitAreaLocus A} (hω : ω ∈ G.good) :
    (rows G j' ω).2 = Real.exp ((j' : ℝ) - j) • G.ρ (γint G j j' ω) (rows G j ω).2 ∧
    (rows G j' ω).1 = Real.exp (-((j' : ℝ) - j)) • G.ρ (γint G j j' ω) (rows G j ω).1 := by
  have hg : SL2.aSL (-(j' : ℝ)) • ω ∈ G.good := (G.smul_mem_good_iff _ _).2 hω
  have hx : SL2.aSL ((j' : ℝ) - j) • SL2.aSL (-(j' : ℝ)) • ω = SL2.aSL (-(j : ℝ)) • ω := by
    rw [smul_aSL_aSL]; congr 2; ring
  have h := congrArg G.dev (G.deckElt_spec (SL2.aSL ((j' : ℝ) - j)) hg)
  rw [hx, G.dev_deck, G.dev_aSL] at h
  simp only [rows, γint]
  rw [Prod.ext_iff] at h
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  constructor
  · rw [h2, smul_smul, ← Real.exp_add]; simp
  · rw [h1, smul_smul, ← Real.exp_add]; simp

end Flat

/-! ## The pinned coding -/

section Coding

variable (G : Cover (g := g) (κ := κ) μ) {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ]
  {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} (D : ChartsR ρ W Bst)
  {𝒞 : Type} [Countable 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
  (cell : ℕ → ℕ → ℤ → D.𝒜 × D.Xs → 𝒞)

/-- the coding maps built from deck elements are measurable (`Γ` is countable) -/
lemma measurable_flat_deck (h s : SL(2, ℝ)) (φ : G.Γ → FlatT G) :
    Measurable fun ω : unitAreaLocus A => φ (G.deckElt h (s • ω)) := by
  let _ : MeasurableSpace G.Γ := ⊤
  have h2 : Measurable fun ω : unitAreaLocus A => s • ω := (continuous_const_smul s).measurable
  exact measurable_from_top.comp ((G.measurable_deckElt h).comp h2)

/-- **The message of Definition 9.1(c)**: the scale index `m_j` of (8.mj) and the discrete cell
(patch, coarse first-row cell, plane and graph cells at the mesh fixed by `m_j`) of the actual
plaque datum `ι_j ω` ("A *message* at a visit consists of the following discrete indices: (1) the
chart and frame patches, including the choice among overlaps, and a coarse first-row cell …;
(2) the scale index, when present, and the plane and graph cells used by the matching kernel",
tex 3597–3606). -/
noncomputable def msgS (N j : ℕ) (ω : unitAreaLocus A) : ℤ × 𝒞 :=
  (D.mj N j ω, cell N j (D.mj N j ω) (D.ι j ω))

omit [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] [Countable 𝒞]
  [MeasurableSingletonClass 𝒞] in
lemma measurable_msgS (hcell : ∀ N j m, Measurable (cell N j m)) (N j : ℕ) :
    Measurable (msgS D cell N j) := by
  refine (D.measurable_mj N j).prodMk ?_
  have hf : Measurable fun q : ℤ × (D.𝒜 × D.Xs) => cell N j q.1 q.2 :=
    measurable_from_prod_countable_right (fun m => hcell N j m)
  exact hf.comp ((D.measurable_mj N j).prodMk (D.hι j))

variable {K : DiscreteConstants} (hd : K.d = G.V.dV)

/-- **The packing matrix of a flat matrix**: the outcome stores the transport `-j' → -j`
(forward in time, so that return matrices compose on the right); the packing matrix is its
inverse, the transport `-j → -j'` (the paper's `A_i`, tex 3719–3720), in the coordinates
`Fin K.d` of `V`. -/
noncomputable def flatCast (t : FlatT G) : Matrix (Fin K.d) (Fin K.d) ℝ :=
  Matrix.reindex (finCongr hd.symm) (finCongr hd.symm) t.mat⁻¹

/-- a row of `V` in the coordinates `Fin K.d` -/
def rowCast (v : Fin G.V.dV → ℝ) : Fin K.d → ℝ := fun i => v (finCongr hd i)

/-- **The coding of Definition 9.1 pinned to the marked cover** (`CodingR`).  Defined objects:
`𝒯 := FlatT G`; `retMat j :=` actual transport `-j → 0`; outcome `:=` (intervening flat matrix,
next message); `A := flatCast ∘ mat`; `y :=` actual second row; `msg := msgS`; `mOf := fst`.
Hypotheses:
* `cell`, `hcell` (D): the fixed countable Borel cell partitions of the plaque data at each
  time, index and scale (Def 9.1(c), tex 3597–3606; "These are countably many Borel histories",
  tex 4009);
* `binOf`, `hbin` (G/D): the matching bin `ψ_m` of a hit is a function of its message and of the
  side information ("The data defining `ψ_m` in (8.experiment) are determined by the message and
  the side information", tex 3687–3689);
* `hd` (D): `K.d = dim V`, the space of the rows (tex 2202, 3719).
All other fields of `CodingR` are proved (by definition or by measurability of the deck
elements). -/
noncomputable def codingOf (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (hcell : ∀ N j m, Measurable (cell N j m))
    (binOf : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒞 → D.𝒲)
    (hbin : ∀ N j (ζ : unitAreaLocus A), ∀ ω ∈ {w | lab w = lab ζ} ∩ D.Hs j,
      binOf N j ζ (msgS D cell N j ω) = D.ψ N j (D.mj N j ω) (D.ι j ω).1) :
    CodingR D K lab where
  Msg := ℤ × 𝒞
  O := FlatT G × (ℤ × 𝒞)
  𝒯 := FlatT G
  msg := msgS D cell
  out N j j' ω := (flatOf G (γint G j j' ω)⁻¹, msgS D cell N j' ω)
  init N j ω := (flatOf G (γret G j ω)⁻¹, msgS D cell N j ω)
  msgOf := Prod.snd
  mat := Prod.fst
  retMat j ω := flatOf G (γret G j ω)⁻¹
  hout N _ j' := (measurable_flat_deck G _ _ fun γ => flatOf G γ⁻¹).prodMk
    (measurable_msgS D cell hcell N j')
  hinit N j := (measurable_flat_deck G _ _ fun γ => flatOf G γ⁻¹).prodMk
    (measurable_msgS D cell hcell N j)
  hretm _ := measurable_flat_deck G _ _ fun γ => flatOf G γ⁻¹
  hmsg_out _ _ _ _ _ := rfl
  hmsg_init _ _ _ _ := rfl
  hret_init _ _ _ _ := rfl
  A o := flatCast G hd o.1
  y _ j ω := rowCast G hd (rows G j ω).2
  mOf _ _ μ := μ.1
  binOf := binOf
  hmsg_m _ _ _ _ _ := rfl
  hmsg_bin := hbin

end Coding

/-! ## Properties of the pinned coding -/

section Props

variable (G : Cover (g := g) (κ := κ) μ) {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ]
  {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} (D : ChartsR ρ W Bst)
  {𝒞 : Type} [Countable 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
  (cell : ℕ → ℕ → ℤ → D.𝒜 × D.Xs → 𝒞) {K : DiscreteConstants} (hd : K.d = G.V.dV)
  (lab : unitAreaLocus A → Measure (unitAreaLocus A))
  (hcell : ∀ N j m, Measurable (cell N j m))
  (binOf : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒞 → D.𝒲)
  (hbin : ∀ N j (ζ : unitAreaLocus A), ∀ ω ∈ {w | lab w = lab ζ} ∩ D.Hs j,
      binOf N j ζ (msgS D cell N j ω) = D.ψ N j (D.mj N j ω) (D.ι j ω).1)

/-- **Matrix composition fixes the last return matrix** (tex 4011–4012; the field `hret_out` of
`ChartGrid`, now proved for every source from the deck cocycle identity). -/
theorem codingOf_hret_out (N j j' : ℕ) (ω : unitAreaLocus A) :
    (codingOf G D cell hd lab hcell binOf hbin).retMat j' ω =
      (codingOf G D cell hd lab hcell binOf hbin).retMat j ω *
        (codingOf G D cell hd lab hcell binOf hbin).mat
          ((codingOf G D cell hd lab hcell binOf hbin).out N j j' ω) := by
  show flatOf G (γret G j' ω)⁻¹ = flatOf G (γret G j ω)⁻¹ * flatOf G (γint G j j' ω)⁻¹
  rw [← map_mul, ← _root_.mul_inv_rev, γret_cocycle G j j' ω]

lemma reindex_mulVec_rowCast (M : Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ) (v : Fin G.V.dV → ℝ) :
    Matrix.reindex (finCongr hd.symm) (finCongr hd.symm) M *ᵥ rowCast G hd v =
      rowCast G hd (M *ᵥ v) := by
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  funext i
  simp only [rowCast, Function.comp_apply]
  congr 1

/-- **The field `hout_code` of `ChartGrid` holds for the pinned coding**: an outcome is determined
by its packing matrix and its next message (Def 9.1(e): "the ordered pair of the exact
intervening flat matrix and the next message", tex 3615–3616). -/
theorem codingOf_hout_code (o o' : (codingOf G D cell hd lab hcell binOf hbin).O)
    (hA : (codingOf G D cell hd lab hcell binOf hbin).A o =
      (codingOf G D cell hd lab hcell binOf hbin).A o')
    (hm : (codingOf G D cell hd lab hcell binOf hbin).msgOf o =
      (codingOf G D cell hd lab hcell binOf hbin).msgOf o') : o = o' := by
  obtain ⟨t, μ₁⟩ := o
  obtain ⟨t', μ₂⟩ := o'
  have h1 : t.mat⁻¹ = t'.mat⁻¹ := (Matrix.reindex _ _).injective hA
  have h2 : t = t' := FlatT.ext_mat G (by rw [← FlatT.mat_inv_inv G t, h1, FlatT.mat_inv_inv])
  change μ₁ = μ₂ at hm
  rw [h2, hm]

/-- **The packing matrices transport the actual second rows**: `y_{j'} = e^{j'-j} A y_j` at
every good source ("their next rows are `(e^{-h}A_ix_i, e^hA_iy_i)`", tex 3719–3720). -/
theorem codingOf_y_out (N j j' : ℕ) {ω : unitAreaLocus A} (hω : ω ∈ G.good) :
    (codingOf G D cell hd lab hcell binOf hbin).y N j' ω =
      Real.exp ((j' : ℝ) - j) • ((codingOf G D cell hd lab hcell binOf hbin).A
        ((codingOf G D cell hd lab hcell binOf hbin).out N j j' ω) *ᵥ
          (codingOf G D cell hd lab hcell binOf hbin).y N j ω) := by
  show rowCast G hd (rows G j' ω).2 = Real.exp ((j' : ℝ) - j) •
    (Matrix.reindex (finCongr hd.symm) (finCongr hd.symm) (flatOf G (γint G j j' ω)⁻¹).mat⁻¹ *ᵥ
      rowCast G hd (rows G j ω).2)
  rw [flatOf_inv_mat_inv, reindex_mulVec_rowCast, flatHom_mulVec, (rows_transport G j j' hω).1]
  rfl

end Props

/-! ## The skeleton of the stage on the pinned coding; degeneracy test -/

section Skel

variable (G : Cover (g := g) (κ := κ) μ) {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
  {𝒞 : Type} [Countable 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
  {K : DiscreteConstants} (hd : K.d = G.V.dV)
  (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hL : LabelData ν lab)
  {S : Set (Measure (unitAreaLocus A))} (hS : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
  (D : ChartsR (stageMeas ν lab S) W Bst)
  (cell : ℕ → ℕ → ℤ → D.𝒜 × D.Xs → 𝒞) (hcell : ∀ N j m, Measurable (cell N j m))
  (binOf : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒞 → D.𝒲)
  (hbin : ∀ N j (ζ : unitAreaLocus A), ∀ ω ∈ {w | lab w = lab ζ} ∩ D.Hs j,
      binOf N j ζ (msgS D cell N j ω) = D.ψ N j (D.mj N j ω) (D.ι j ω).1)
  {E : Set (unitAreaLocus A)} (hE : MeasurableSet E)
  (SucT : ℕ → ℕ → Set (unitAreaLocus A × D.𝒜)) (hSucT : ∀ N j, MeasurableSet (SucT N j))
  {Kc : Set (D.𝒜 × D.Xs)} (hKc : MeasurableSet Kc) {Gs : Set (unitAreaLocus A)}
  (hGs : MeasurableSet Gs) {Bad : Set (D.𝒜 × D.Xs)} (hBad : MeasurableSet Bad)

/-- **The skeleton of the experiment on the pinned coding** (`ChartsR.toSkeleton` of
`CodingR.ofStage`). -/
noncomputable abbrev pinnedSkel : Skeleton K (stageMeas ν lab S E).toReal :=
  D.toSkeleton (CodingR.ofStage ν hL hS (codingOf G D cell hd lab hcell binOf hbin) hE)
    SucT hSucT hKc hGs hBad

/-- **The field `hret_out` of `ChartGrid` holds for the pinned skeleton**. -/
theorem pinnedSkel_hret_out : ∀ N j j', ∀ ω ∈ (pinnedSkel G hd ν hL hS D cell hcell binOf hbin
    hE SucT hSucT hKc hGs hBad).Ret N j ∩ (pinnedSkel G hd ν hL hS D cell hcell binOf hbin
    hE SucT hSucT hKc hGs hBad).Ret N j',
    (pinnedSkel G hd ν hL hS D cell hcell binOf hbin hE SucT hSucT hKc hGs hBad).retMat j' ω =
      (pinnedSkel G hd ν hL hS D cell hcell binOf hbin hE SucT hSucT hKc hGs hBad).retMat j ω *
        (pinnedSkel G hd ν hL hS D cell hcell binOf hbin hE SucT hSucT hKc hGs hBad).mat
          ((pinnedSkel G hd ν hL hS D cell hcell binOf hbin hE SucT hSucT hKc hGs hBad).out
            N j j' ω) :=
  fun N j j' ω _ => codingOf_hret_out G D cell hd lab hcell binOf hbin N j j' ω

end Skel

end StageCodingV3
end RationalBilliards
