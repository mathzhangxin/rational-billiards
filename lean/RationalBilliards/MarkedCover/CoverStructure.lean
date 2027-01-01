/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.SimplicityFromInputs
import RationalBilliards.Sec05_Flags.RelativeExtension
import RationalBilliards.Sec12_Closing.SectionToBoxDim

/-!
# The marked cover of an orbit closure with its data, and Theorem 1.10 from the leafwise conclusion

`Thm18.VModel`: the row tangent space `V` in adapted coordinates (tex 766–782).
`Thm18.StratumInputs`: the marked cover with its developing map, deck action, Hodge norm and growth
rates, on which Sections 4 to 12 are carried out; it is constructed for every orbit closure
(`Sat7.StratumCore.toStratumInputs`, `Sat19Com.exists_covDat`).
`Thm18.backward_moment_criterion_of_inputs`: Theorem 1.10 from the leafwise section conclusion of
Section 12.1.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Manifold Matrix

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli SectionToBox

private lemma mat_ext {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ} (h : ∀ v, M *ᵥ v = N *ᵥ v) :
    M = N := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa using this

private lemma entry_eq {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    P i j = Pi.single i 1 ⬝ᵥ (P *ᵥ Pi.single j 1) := by
  simp

private lemma mat_symp_of_form {n : ℕ} {M J : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ a b, (M *ᵥ a) ⬝ᵥ (J *ᵥ (M *ᵥ b)) = a ⬝ᵥ (J *ᵥ b)) : M.transpose * J * M = J := by
  ext i j
  rw [entry_eq (M.transpose * J * M) i j, entry_eq J i j, ← h, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- **The row tangent space `V` in adapted coordinates** (tex 766–782).  `V ≅ ℝ^N × ℝ^r` with
`K = ker π` the second factor and `Ω` given on the first by the matrix `J`. -/
structure VModel where
  /-- (D) `N = dim 𝒱_a = dim V / K`, the dimension of the absolute part (tex 770–772). -/
  N : ℕ
  /-- (D) `r = dim K` (tex 772: "`K = ker π`, `r = dim K`"). -/
  r : ℕ
  /-- (D) `dV = dim V`, the row tangent space of the marked cover (tex 2202). -/
  dV : ℕ
  /-- (D) Linear coordinates of `V` adapted to the relative kernel and to `Ω`: `V ≅ ℝ^N × ℝ^r`
  with `K` the second factor and `Ω` standard on the first.  Exist because "The intersection form
  `Ω` is symplectic on `𝒱_a` [AEM17], and we use the same letter for its pullback to `V`"
  (tex 774–775) and "The kernel `K` is fixed in the labelled frames" (tex 782). -/
  adapt : (Fin dV → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) × (Fin r → ℝ)
  /-- (D) The matrix of `Ω` on `𝒱_a` in symplectic coordinates. -/
  J : Matrix (Fin N) (Fin N) ℝ
  /-- (D) `Ω` is alternating. -/
  J_anti : J.transpose = -J
  /-- (D) symplectic coordinates: `Jᵀ J = 1` (as required by `PlaneBundle`, `RelCocycle`). -/
  J_orth : J.transpose * J = 1
  /-- (D) the standard symplectic matrix of the balanced space `B` (`dim B = N - 2`, tex 779). -/
  Jb : Matrix (Fin (N - 2)) (Fin (N - 2)) ℝ
  /-- (D) -/
  Jb_anti : Jb.transpose = -Jb
  /-- (D) -/
  Jb_orth : Jb.transpose * Jb = 1

namespace VModel

variable (V : VModel)

/-- The projection `π : V → 𝒱_a` in coordinates. -/
def absP : (Fin V.dV → ℝ) →ₗ[ℝ] (Fin V.N → ℝ) := LinearMap.fst ℝ _ _ ∘ₗ V.adapt.toLinearMap

/-- The vector of `V` with absolute coordinates `a` and kernel coordinates `z`. -/
def vec (a : Fin V.N → ℝ) (z : Fin V.r → ℝ) : Fin V.dV → ℝ := V.adapt.symm (a, z)

/-- The relative kernel `K = ker π`. -/
def K : Submodule ℝ (Fin V.dV → ℝ) := LinearMap.ker V.absP

/-- The intersection form `Ω` pulled back to `V` (tex 774–775). -/
noncomputable def Ωf : (Fin V.dV → ℝ) →ₗ[ℝ] (Fin V.dV → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => V.absP v ⬝ᵥ (V.J *ᵥ V.absP w))
    (fun v v' w => by simp [add_dotProduct])
    (fun c v w => by simp [smul_dotProduct])
    (fun v w w' => by simp [Matrix.mulVec_add, dotProduct_add])
    (fun c v w => by simp [Matrix.mulVec_smul, dotProduct_smul])

lemma Ωf_apply (v w : Fin V.dV → ℝ) : V.Ωf v w = V.absP v ⬝ᵥ (V.J *ᵥ V.absP w) := rfl

lemma absP_vec (a : Fin V.N → ℝ) (z : Fin V.r → ℝ) : V.absP (V.vec a z) = a := by
  simp [absP, vec]

/-- `Ω` is alternating. -/
lemma Ωf_self (v : Fin V.dV → ℝ) : V.Ωf v v = 0 := by
  rw [Ωf_apply]
  have h : V.absP v ⬝ᵥ (V.J *ᵥ V.absP v) = -(V.absP v ⬝ᵥ (V.J *ᵥ V.absP v)) := by
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, V.J_anti,
      Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- **`K` is the radical of `Ω` on `V`** (since `Ω` is symplectic on `𝒱_a`). -/
theorem mem_K_iff (v : Fin V.dV → ℝ) : v ∈ V.K ↔ ∀ w, V.Ωf v w = 0 := by
  constructor
  · intro hv w
    have : V.absP v = 0 := hv
    rw [Ωf_apply, this, zero_dotProduct]
  · intro h
    have hJJ : V.J * V.J.transpose = 1 := mul_eq_one_comm.1 V.J_orth
    have h1 := h (V.vec (V.J.transpose *ᵥ V.absP v) 0)
    rw [Ωf_apply, absP_vec, Matrix.mulVec_mulVec, hJJ, Matrix.one_mulVec] at h1
    exact (dotProduct_self_eq_zero).1 h1

/-- The quadratic form of a Gram matrix `G` on the absolute part. -/
def quad (G : Matrix (Fin V.N) (Fin V.N) ℝ) (v : Fin V.dV → ℝ) : ℝ := V.absP v ⬝ᵥ (G *ᵥ V.absP v)

/-- The inclusion of the absolute coordinates (kernel coordinate zero). -/
def incl : (Fin V.N → ℝ) →ₗ[ℝ] (Fin V.dV → ℝ) := V.adapt.symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _

lemma absP_incl (a : Fin V.N → ℝ) : V.absP (V.incl a) = a := by simp [absP, incl]

lemma sub_incl_mem_K (v : Fin V.dV → ℝ) : v - V.incl (V.absP v) ∈ V.K := by
  show V.absP _ = 0
  rw [map_sub, absP_incl, sub_self]

end VModel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

/-- (D) **A complete component** (tex 2203–2218), for a developing map `dev` and a component index
`comp`: the component is not empty, and the developing map is a bijection from it onto the plane
`{(x + w, y) : Ω(w, y) = 0}` through one of its points `(x, y)`.  This is the property of Lemma 7.2:
"an injective local homeomorphism `Φ : y^⊥ → {fiber of the second row through p}`, `Φ(0) = p`,
whose developed rows are exactly `(x + w, y)`, and whose image is the component of `p`" (tex
2207–2215); `Φ` is the inverse of the bijection, and it is a local homeomorphism because `dev` is
one (`Cover.dev_local`; continuity of `Φ` is proved in `Thm18.Sat8.continuous_Φ`). -/
def IsCompleteCmp (V : VModel) {Mt Cmp : Type}
    (dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)) (comp : Mt → Cmp) (b : Cmp) : Prop :=
  ∃ p, comp p = b ∧
    (∀ w, V.Ωf w (dev p).2 = 0 → ∃ q, comp q = b ∧ dev q = ((dev p).1 + w, (dev p).2)) ∧
    ∀ q q', comp q = b → comp q' = b → dev q = dev q' → q = q'

/-- **The marked cover of `M = supp μ` and its flat and Hodge structure** (groups A, B-data and
D-data of the design).  Every field is data or a fact of flat geometry, covering theory, period
coordinates or Hodge theory; each docstring gives the sentence of the paper and the
classification: (D) definition/data, (G) geometric input, (external) a cited theorem. -/
structure Cover [hS : IsAbelianStratum g κ A] (μ : Measure (unitAreaLocus A)) where
  /-- (D) The linear model of the row tangent space `V`, of `K` and of `Ω` (`VModel`). -/
  V : VModel
  /-- (G) The marked cover `M̃`: "for disintegration, a connected marked covering with globally
  defined period rows, for example a universal cover" (tex 2184–2186).  **The example is excluded
  here**: with the action `actMt` of `SL(2, ℝ)` itself, `M̃` is not simply connected (the closed
  path `θ ↦ r_θ p`, `0 ≤ θ ≤ 2π`, winds once in the tautological plane; checked in Lean when
  `V.N = 2`, read in general).  The cover meant is the one with trivial flat holonomy on
  `H¹(S, Σ; ℝ)`: marked surfaces of the finite cover, modulo change of marking acting trivially
  on `H¹(S, Σ)`.  There "a full rotation by `2π` returns the original marking" (tex 990), and the
  period rows are globally defined. -/
  Mt : Type
  /-- (D) -/
  [topMt : TopologicalSpace Mt]
  /-- (G) `M̃` is Hausdorff (used in the proof of Lemma 7.2, tex 2240: "by the Hausdorff
  property"). -/
  [t2Mt : T2Space Mt]
  /-- (G) `M̃` is second countable (countable atlas and countable deck group, tex 2184–2187). -/
  [scMt : SecondCountableTopology Mt]
  /-- (D) the Borel σ-algebra. -/
  [measMt : MeasurableSpace Mt]
  /-- (D) -/
  [borelMt : BorelSpace Mt]
  /-- (G) The lifted action of `SL(2, ℝ)` on `M̃`: "Paths in the group lift by continuation, and a
  full rotation by `2π` returns the original marking" (tex 989–990).  This is a condition on the
  cover: on a universal cover only the universal covering group of `SL(2, ℝ)` acts (see `Mt`). -/
  [actMt : MulAction SL(2, ℝ) Mt]
  /-- (G) the lifted action is jointly continuous. -/
  act_cont : Continuous fun q : SL(2, ℝ) × Mt => q.1 • q.2
  /-- (D) the covering projection `M̃ → M` (into the unit-area locus). -/
  pr : Mt → unitAreaLocus A
  /-- (D) -/
  pr_cont : Continuous pr
  /-- (D) `M̃` lies over `M = supp μ`. -/
  pr_mem : ∀ p, pr p ∈ μ.support
  /-- (D) `M̃` covers all of `M`. -/
  pr_surj : ∀ x ∈ μ.support, ∃ p, pr p = x
  /-- (G) the lifted action lifts the action downstairs (tex 989). -/
  pr_smul : ∀ (h : SL(2, ℝ)) (p : Mt), pr (h • p) = h • pr p
  /-- (D) the deck group: "Deck matrices form a countable system" (tex 2187). -/
  Γ : Type
  /-- (D) -/
  [grpΓ : Group Γ]
  /-- (G) countability of the deck group (tex 2187). -/
  [countΓ : Countable Γ]
  /-- (D) -/
  [actΓ : MulAction Γ Mt]
  /-- (D) deck transformations are homeomorphisms. -/
  deck_cont : ∀ γ : Γ, Continuous fun p : Mt => γ • p
  /-- (G) the deck group acts freely (torsion-free level structure with labelled zeros, tex 753,
  986). -/
  deck_free : ∀ (γ : Γ) (p : Mt), γ • p = p → γ = 1
  /-- (D) deck transformations preserve the projection. -/
  pr_deck : ∀ (γ : Γ) (p : Mt), pr (γ • p) = pr p
  /-- (G) deck transformations commute with the lifted action (both are induced by
  post-composition of charts, resp. change of marking). -/
  deck_comm : ∀ (γ : Γ) (h : SL(2, ℝ)) (p : Mt), γ • h • p = h • γ • p
  /-- (G)/(external) **Almost every point of `M` has a single branch, and the cover is normal**:
  the lifts of `μ`-almost every point form one deck orbit.  This contains two facts.  (i) Single
  branch: "Its multiple-branch set can be discarded on every limit considered here.  Indeed, this
  set is closed, invariant, and locally a finite union of proper intersections in the period
  charts" (tex 1008–1011); proper affine loci are `μ`-null [EMM15]. (ii) Over a single-branch point
  the deck group is transitive on the fibre, that is, `M̃` is a normal cover of the branch; the
  field fails for every proper subgroup of the deck group.  Tex 2184–2187 does not say this; tex
  753 and 985 take the finite level structure normal, and the cover meant here (see `Mt`), the
  kernel of the flat holonomy on `H¹(S, Σ)`, is normal with `Γ` its full deck group over the
  branch. The single-branch locus `Ωs` is *defined* below as the complement of the multiple-branch
  set (`Cover.multBranch`, `Cover.Ωs`); its measurability, its invariance and the statement on
  fibres are theorems (`Cover.measurableSet_Ωs`, `Cover.smul_Ωs`, `Cover.fiber`), and so is the
  closedness of the multiple-branch set in `M` (`Cover.isClosed_multBranch`, from the properness of
  `M̃ → M` modulo deck transformations). -/
  ae_single : ∀ᵐ x ∂μ, ∀ p p' : Mt, pr p = x → pr p' = x → ∃ γ : Γ, γ • p = p'
  /-- (D) A Borel fundamental domain (a Borel section of `pr` over `M`), used to read the cocycle
  on `M` ("cocycle via a Borel fundamental domain", design note).  Its existence is a measurable
  selection theorem (standard; could be proved). -/
  sec : unitAreaLocus A → Mt
  /-- (D) -/
  sec_meas : Measurable sec
  /-- (D) -/
  pr_sec : ∀ x ∈ μ.support, pr (sec x) = x
  /-- (G) The developed rows `(x, y) ∈ V × V` in the coordinates of `V`: "In the marked cover the
  row
  tangent space is the same vector space `V` throughout, by flatness" (tex 2202–2203). -/
  dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)
  /-- (G) -/
  dev_cont : Continuous dev
  /-- (D) "Unit area means `Ω(x, y) = 1`" (tex 777). -/
  dev_area : ∀ p, V.Ωf (dev p).1 (dev p).2 = 1
  /-- (G) period coordinates: `dev` is a local homeomorphism onto the area-one locus of `V × V`
  ("`M` is locally the set of pairs of rows in `V`", tex 768–769). -/
  dev_local : IsLocalHomeomorph fun p : Mt =>
    (⟨dev p, dev_area p⟩ : {q : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) // V.Ωf q.1 q.2 = 1})
  /-- (G) `G` acts on the rows by matrix multiplication: "`a_t(x, y) = (e^t x, e^{-t} y)` and
  `u_s(x, y) = (x + s y, y)`" (tex 763–764); in the marked cover transport is the identity of `V`.
-/
  dev_smul : ∀ (h : SL(2, ℝ)) (p : Mt), dev (h • p) = prodMatTwoRealAct (Fin V.dV → ℝ) h.val (dev p)
  /-- (G) the deck matrices (tex 2187), a representation of `Γ` on `V`. -/
  ρ : Γ →* ((Fin V.dV → ℝ) ≃ₗ[ℝ] (Fin V.dV → ℝ))
  /-- (G) developed rows of deck translates. -/
  dev_deck : ∀ (γ : Γ) (p : Mt), dev (γ • p) = (ρ γ (dev p).1, ρ γ (dev p).2)
  /-- (G) "The kernel `K` is fixed in the labelled frames" (tex 782; labelled zeros, tex 986). -/
  ρ_K : ∀ (γ : Γ) (v : Fin V.dV → ℝ), v ∈ V.K → ρ γ v = v
  /-- (G) "Pairing is preserved by flat transport" (proof of Lemma 7.11, tex 2554). -/
  ρ_symp : ∀ (γ : Γ) (v w : Fin V.dV → ℝ), V.Ωf (ρ γ v) (ρ γ w) = V.Ωf v w
  /-- (G) Tie with PaperLib's period charts: near `p`, the chart `e` reads the developed rows
  through an injective linear map `ι : V → H¹(S, Σ; ℝ)`, and `ι K` is the kernel of
  `H¹(S, Σ; ℝ) → H¹(S; ℝ)` inside `ι V` (`K = ker π`, tex 770–772; "Local charts below are
  restrictions of conical period charts", tex 2187–2188). -/
  chart : ∀ p : Mt, ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, ((pr p : X)) ∈ e.source →
    ∃ ι : (Fin V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ), Function.Injective ι ∧
      (∀ᶠ q in 𝓝 p, e (pr q : X) = (ι (dev q).1, ι (dev q).2)) ∧
      V.K.map ι = LinearMap.range ι ⊓ KZ.relDirections A e (pr p : X)
  /-- (G) The Hodge inner product on `𝒱_a = V / K` at `p` (Gram matrix in the absolute coordinates;
  "Unless a flat chart norm is specified, norms on absolute cohomology are Hodge norms",
  tex 799–800). -/
  hodgeG : Mt → Matrix (Fin V.N) (Fin V.N) ℝ
  /-- (G) the Hodge norm is continuous ("On compact sets all comparisons between flat and Hodge
  norms are uniform", tex 812). -/
  hodgeG_cont : Continuous hodgeG
  /-- (D) a measurable Hodge-orthonormal symplectic frame of `𝒱_a` (exists since the Hodge star
  preserves `𝒱_a` [Fi16a, Thm 1.3], tex 801–806, so the Hodge inner product is compatible with
  `Ω`; a measurable choice is symplectic Gram–Schmidt). -/
  hframe : Mt → Matrix (Fin V.N) (Fin V.N) ℝ
  /-- (D) -/
  hframe_meas : Measurable hframe
  /-- (D) -/
  hframe_orth : ∀ p, (hframe p).transpose * hodgeG p * hframe p = 1
  /-- (D) -/
  hframe_symp : ∀ p, (hframe p).transpose * V.J * hframe p = V.J
  /-- (D) a measurable Hodge-orthonormal symplectic frame of the balanced space
  `B_Z = span(πx, πy)^⊥` (tex 778–780; "The tautological plane and `B` are Hodge-orthogonal,
  symplectic, flat-invariant summands of `𝒱_a`", tex 800–801). -/
  bframe : Mt → Matrix (Fin V.N) (Fin (V.N - 2)) ℝ
  /-- (D) -/
  bframe_meas : Measurable bframe
  /-- (D) -/
  bframe_orth : ∀ p, (bframe p).transpose * hodgeG p * bframe p = 1
  /-- (D) -/
  bframe_symp : ∀ p, (bframe p).transpose * V.J * bframe p = V.Jb
  /-- (D) the columns lie in `B = span(πx, πy)^⊥` (symplectic complement). -/
  bframe_perp : ∀ p (c : Fin (V.N - 2) → ℝ),
    V.absP (dev p).1 ⬝ᵥ (V.J *ᵥ (bframe p *ᵥ c)) = 0 ∧
      V.absP (dev p).2 ⬝ᵥ (V.J *ᵥ (bframe p *ᵥ c)) = 0
  /-- (G) the Hodge norm is a function of the surface: it is invariant under change of marking. -/
  hodge_deck : ∀ (γ : Γ) (p : Mt) (v : Fin V.dV → ℝ),
    V.quad (hodgeG (γ • p)) (ρ γ v) = V.quad (hodgeG p) v
  /-- (G) [Fo02]: "`‖A_a(a_t, Z)|_B‖ ≤ e^{|t|}`" (tex 809–810), and on the tautological plane
  (Hodge-orthonormal in area one, tex 806–807); stated as the squared norm. -/
  forni : ∀ (t : ℝ) (p : Mt) (v : Fin V.dV → ℝ),
    V.quad (hodgeG (SL2.aSL t • p)) v ≤ Real.exp (2 * |t|) * V.quad (hodgeG p) v
  /-- (G) "the isometric action of rotations" (Section 3, fact (c), tex 1045–1047).  With
  `forni` this gives bounded distortion on compact subsets of `G` (fact (c)). -/
  hodge_rot : ∀ (θ : ℝ) (p : Mt) (v : Fin V.dV → ℝ),
    V.quad (hodgeG (SL2.rSL θ • p)) v = V.quad (hodgeG p) v
  /-- (G) The harmonic splitting at `p`: "We use the harmonic splitting obtained by integrating the
  harmonic representative over relative paths" (tex 1645–1646); the harmonic lift of the absolute
  class `a` is `vec a (hs p *ᵥ a)`.  The paper integrates over relative paths in the whole relative
  bundle; that the harmonic lift of a class of `𝒱_a` lies in `V` is not said there.  Where it does
  not, read `vec a (hs p *ᵥ a)` as its projection to `V` along a flat complement of `K` in the full
  kernel; the estimates used (`shear`) are upper bounds and pass to the projection. -/
  hs : Mt → Matrix (Fin V.r) (Fin V.N) ℝ
  /-- (G) -/
  hs_cont : Continuous hs
  /-- (G) the harmonic representative is natural: a deck image of a harmonic lift is a harmonic
  lift. -/
  hs_deck : ∀ (γ : Γ) (p : Mt) (a : Fin V.N → ℝ), ∃ a' : Fin V.N → ℝ,
    ρ γ (V.vec a (hs p *ᵥ a)) = V.vec a' (hs (γ • p) *ᵥ a')
  /-- (D) Component indices: "Recall that a *component* is a connected component of a fiber of the
  second row" (tex 2203–2204); "At a fixed second row, label a component by the first chart
  meeting it" (tex 2355–2356). -/
  Cmp : Type
  /-- (D) -/
  [measCmp : MeasurableSpace Cmp]
  /-- (D) the component of a point. -/
  comp : Mt → Cmp
  /-- (G) "Thus the component index is Borel, by countable unions over chains" (tex 2361–2362). -/
  measurable_comp : Measurable comp
  /-- (D) **The definition of a component**: "Recall that a *component* is a connected component of
  a fiber of the second row" (tex 2203–2204): two points have the same index exactly when they lie
  in one connected component of a fibre of the second row.  It says nothing about `μ` or about the
  image downstairs, so proper orbit closures and crossings of branches play no role.  Consequences
  (theorems): `comp_fiber`, `comp_u` below; that components are locally the plaques of the second
  row, that deck transformations permute them, that `Φ` and the relative translations are
  continuous, and the geometric half of Lemma 7.2 (`Sec07_Leaves/ComponentConsequences.lean`). -/
  comp_iff : ∀ p q : Mt, comp q = comp p ↔
    q ∈ connectedComponentIn {r | (dev r).2 = (dev p).2} p
  /-- Lemma 7.2: "The set of points with this property is a Borel union of entire components" (tex
  2215–2216); in Lean the set of complete indices `Cover.completeC` is Borel. -/
  measurableSet_isComplete : MeasurableSet {b | IsCompleteCmp V dev comp b}
  /-- (C) A parametrization of the components, meaningful on the complete ones (Lemma 7.2, tex
  2207–2215), with `y^⊥ ≅ ℝ^{dV-1}` by an injective linear map (`dev_isComplete`).  It is chosen
  once for each component; that the choice can be made Borel in the component is tex 2216 ("the
  evaluation map `(p, w) ↦ Φ_p(w)` on it is Borel"; the joint form is `GeomData.jointΦ`). -/
  Φ : Cmp → (Fin (V.dV - 1) → ℝ) → Mt
  /-- (C) `Φ b` is Borel (tex 2216). -/
  measurable_Φ : ∀ b, Measurable (Φ b)
  /-- (C) `Φ_b` takes its values in the component `b`, when `b` is complete. -/
  comp_isComplete : ∀ b, IsCompleteCmp V dev comp b → ∀ w, comp (Φ b w) = b
  /-- (C) `Φ_b` is the inverse of the developing map in linear coordinates of `y^⊥`: its "developed
  rows are exactly `(x + w, y)`" (tex 2213–2214), when `b` is complete. -/
  dev_isComplete : ∀ b, IsCompleteCmp V dev comp b →
    ∃ (x y : Fin V.dV → ℝ) (ι : (Fin (V.dV - 1) → ℝ) →ₗ[ℝ] (Fin V.dV → ℝ)),
    Function.Injective ι ∧ V.Ωf x y = 1 ∧ (∀ w, V.Ωf (ι w) y = 0) ∧
      ∀ w, dev (Φ b w) = (x + ι w, y)
  /-- (G) The action of `a_t` on components: `a_t` is a homeomorphism that maps fibers of the second
  row to fibers (tex 2392–2393), so it permutes their components; Borel by tex 2355–2362. -/
  τa : ℝ → Cmp ≃ᵐ Cmp
  /-- (G) `a_t` maps components to components (tex 2392–2393). -/
  comp_a : ∀ (t : ℝ) (p : Mt), comp (SL2.aSL t • p) = τa t (comp p)
  /-- (D) the counting lift of measures: "Measures are lifted by counting sheets" (tex 2186–2187).
  -/
  lift : Measure (unitAreaLocus A) → Measure Mt
  /-- (D) the counting formula `lift ρ E = ∫ #(pr⁻¹{x} ∩ E) dρ(x)`. -/
  lift_apply : ∀ (ρ : Measure (unitAreaLocus A)) (E : Set Mt), MeasurableSet E →
    lift ρ E = ∫⁻ x, ((pr ⁻¹' {x} ∩ E).encard : ℝ≥0∞) ∂ρ

attribute [instance] Cover.topMt Cover.t2Mt Cover.scMt Cover.measMt Cover.borelMt Cover.actMt
  Cover.grpΓ Cover.countΓ Cover.actΓ Cover.measCmp

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-! ### Components and complete components (tex 2203–2218) -/

lemma continuous_smul_const (h : SL(2, ℝ)) : Continuous fun p : G.Mt => h • p :=
  G.act_cont.comp (continuous_const.prodMk continuous_id)

lemma dev_aSL (t : ℝ) (p : G.Mt) :
    G.dev (SL2.aSL t • p) = (Real.exp t • (G.dev p).1, Real.exp (-t) • (G.dev p).2) := by
  rw [G.dev_smul]
  simp [SL2.aSL, SL2.a]

/-- The developed parametrization of a complete component covers the whole hyperplane
`y^⊥ = {w : Ω(w, y) = 0}` (a dimension count: `ι` is injective from `ℝ^{dV-1}` into `y^⊥`,
which has dimension `dV - 1` because `Ω(x, y) = 1`). -/
theorem range_ι_eq {x y : Fin G.V.dV → ℝ} {ι : (Fin (G.V.dV - 1) → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ)}
    (hι : Function.Injective ι) (hxy : G.V.Ωf x y = 1) (hιy : ∀ w, G.V.Ωf (ι w) y = 0) :
    LinearMap.range ι = LinearMap.ker (G.V.Ωf.flip y) := by
  have hle : LinearMap.range ι ≤ LinearMap.ker (G.V.Ωf.flip y) := by
    rintro _ ⟨w, rfl⟩
    exact hιy w
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [LinearMap.finrank_range_of_inj hι, Module.finrank_fin_fun]
  have hsurj : LinearMap.range (G.V.Ωf.flip y) = ⊤ := by
    refine eq_top_iff.2 fun c _ => ⟨c • x, ?_⟩
    rw [map_smul, LinearMap.flip_apply, hxy, smul_eq_mul, mul_one]
  have h := LinearMap.finrank_range_add_finrank_ker (G.V.Ωf.flip y)
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  omega

/-- a component lies in a fiber of the second row -/
theorem comp_fiber (p q : G.Mt) (h : G.comp p = G.comp q) : (G.dev p).2 = (G.dev q).2 :=
  connectedComponentIn_subset _ _ ((G.comp_iff q p).1 h)

/-- a connected set of points with one second row lies in one component -/
theorem comp_eq_of_isPreconnected {S : Set G.Mt} (hS : IsPreconnected S) {p q : G.Mt} (hp : p ∈ S)
    (hq : q ∈ S) (h : ∀ r ∈ S, (G.dev r).2 = (G.dev p).2) : G.comp q = G.comp p :=
  (G.comp_iff p q).2 (hS.subset_connectedComponentIn hp (fun r hr => h r hr) hq)

/-- `u_s` keeps the second row, and `s ↦ u_s p` is a path in the fiber, so it keeps the
component. -/
theorem comp_u (s : ℝ) (p : G.Mt) : G.comp (SL2.uSL s • p) = G.comp p := by
  have hu : Continuous SL2.uSL := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [SL2.u] <;> fun_prop
  have h0 : SL2.uSL 0 = 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SL2.uSL, SL2.u]
  have hc : Continuous fun t : ℝ => SL2.uSL t • p := G.act_cont.comp (hu.prodMk continuous_const)
  refine G.comp_eq_of_isPreconnected (isPreconnected_range hc) ⟨0, by simp only [h0, one_smul]⟩
    ⟨s, rfl⟩ ?_
  rintro _ ⟨t, rfl⟩
  simp only [G.dev_smul]
  simp [SL2.uSL, SL2.u]

/-- (D) **The complete components** ("We call such components *complete*", tex 2218): the
developing map is a bijection from the component onto the plane `x + y^⊥` (`IsCompleteCmp`). -/
def completeC : Set G.Cmp := {b | IsCompleteCmp G.V G.dev G.comp b}

/-- the set of complete components is Borel (Lemma 7.2, tex 2215–2216) -/
theorem measurableSet_completeC : MeasurableSet G.completeC := G.measurableSet_isComplete

/-- Lemma 7.2: the image of `Φ` lies in the component. -/
theorem comp_Φ : ∀ b ∈ G.completeC, ∀ w, G.comp (G.Φ b w) = b := G.comp_isComplete

/-- Lemma 7.2: "whose developed rows are exactly `(x + w, y)`". -/
theorem dev_Φ : ∀ b ∈ G.completeC, ∃ (x y : Fin G.V.dV → ℝ)
    (ι : (Fin (G.V.dV - 1) → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ)),
    Function.Injective ι ∧ G.V.Ωf x y = 1 ∧ (∀ w, G.V.Ωf (ι w) y = 0) ∧
      ∀ w, G.dev (G.Φ b w) = (x + ι w, y) := G.dev_isComplete

/-- Lemma 7.2: `Φ` is injective. -/
theorem injective_Φ : ∀ b ∈ G.completeC, Function.Injective (G.Φ b) := by
  intro b hb w w' h
  obtain ⟨x, y, ι, hι, -, -, hd⟩ := G.dev_Φ b hb
  have h1 := congrArg G.dev h
  rw [hd, hd, Prod.mk.injEq] at h1
  exact hι (add_left_cancel h1.1)

/-- Lemma 7.2: "whose image is the component of `p`" (tex 2214–2215). -/
theorem surj_Φ : ∀ b ∈ G.completeC, ∀ p : G.Mt, G.comp p = b → ∃ w, G.Φ b w = p := by
  intro b hb p hp
  obtain ⟨x, y, ι, hι, hxy, hιy, hd⟩ := G.dev_Φ b hb
  have hy : (G.dev p).2 = y := by
    rw [G.comp_fiber p (G.Φ b 0) (by rw [hp, G.comp_Φ b hb]), hd]
  have hk : (G.dev p).1 - x ∈ LinearMap.ker (G.V.Ωf.flip y) := by
    show G.V.Ωf ((G.dev p).1 - x) y = 0
    have h1 := G.dev_area p
    rw [hy] at h1
    rw [map_sub, LinearMap.sub_apply, h1, hxy, sub_self]
  rw [← G.range_ι_eq hι hxy hιy] at hk
  obtain ⟨w, hw⟩ := hk
  have hb' := hb
  obtain ⟨-, -, -, hinj⟩ := hb'
  refine ⟨w, hinj _ _ (G.comp_Φ b hb w) hp ?_⟩
  rw [hd, hw, add_sub_cancel, ← hy]

/-- Lemma 7.7 (tex 2392–2393): diagonal transport "takes complete components to complete
components" ("Diagonal transport acts invertibly and linearly on the developed rows"). -/
theorem complete_τa (t : ℝ) : ∀ b ∈ G.completeC, G.τa t b ∈ G.completeC := by
  rintro b ⟨p, hp, hsurj, hinj⟩
  have hback : ∀ q, G.comp q = G.τa t b → G.comp (SL2.aSL (-t) • q) = b := fun q hq => by
    rw [G.comp_a, hq, ← hp, ← G.comp_a, ← G.comp_a, smul_smul, SL2.aSL_mul, neg_add_cancel,
      SL2.aSL_zero, one_smul]
  refine ⟨SL2.aSL t • p, by rw [G.comp_a, hp], fun w hw => ?_, fun q q' hq hq' h => ?_⟩
  · rw [G.dev_aSL] at hw ⊢
    rw [map_smul, smul_eq_mul, mul_eq_zero] at hw
    obtain ⟨q, hq, hqd⟩ := hsurj (Real.exp (-t) • w) (by
      rw [map_smul, LinearMap.smul_apply, hw.resolve_left (Real.exp_pos _).ne', smul_zero])
    refine ⟨SL2.aSL t • q, by rw [G.comp_a, hq], ?_⟩
    rw [G.dev_aSL, hqd, smul_add, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul]
  · have h1 := hinj _ _ (hback q hq) (hback q' hq') (by rw [G.dev_aSL, G.dev_aSL, h])
    exact MulAction.injective _ h1

/-! ### The single-branch locus (tex 1008–1012) -/

/-- (D) **The multiple-branch set of `M`**: the points with two lifts that are not deck translates
of each other (tex 1008–1011). -/
def multBranch : Set (unitAreaLocus A) :=
  {x | ∃ p p' : G.Mt, G.pr p = x ∧ G.pr p' = x ∧ ∀ γ : G.Γ, γ • p ≠ p'}

/-- (D) **The single-branch locus**: the complement of the multiple-branch set. -/
def Ωs : Set (unitAreaLocus A) := G.multBranchᶜ

/-- the covering projection is locally injective: period coordinates (`chart`, `dev_local`) -/
theorem pr_injPatch (p : G.Mt) : ∃ U : Set G.Mt, IsOpen U ∧ p ∈ U ∧ InjOn G.pr U := by
  obtain ⟨ι, hι, hev, -⟩ := G.chart p (chartAt _ (G.pr p : X)) (chart_mem_atlas _ _)
    (mem_chart_source _ _)
  obtain ⟨V, hVs, hVo, hpV⟩ := mem_nhds_iff.1 hev
  obtain ⟨e, hpe, he⟩ := G.dev_local p
  refine ⟨V ∩ e.source, hVo.inter e.open_source, ⟨hpV, hpe⟩, fun q hq q' hq' h => ?_⟩
  have h1 := hVs hq.1
  have h2 := hVs hq'.1
  simp only [mem_ofPred_eq] at h1 h2
  rw [h, h2, Prod.mk.injEq] at h1
  refine e.injOn hq.2 hq'.2 ?_
  rw [← he]
  exact Subtype.ext (Prod.ext (hι h1.1).symm (hι h1.2).symm)

/-- the marked cover is locally compact (`dev_local`) -/
theorem locallyCompactSpace_Mt : LocallyCompactSpace G.Mt := by
  let H := {q : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) // G.V.Ωf q.1 q.2 = 1}
  have hcl : IsClosed {q : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) | G.V.Ωf q.1 q.2 = 1} := by
    refine isClosed_eq ?_ continuous_const
    simp only [VModel.Ωf_apply]
    have hc := G.V.absP.continuous_of_finiteDimensional
    exact (hc.comp continuous_fst).dotProduct
      (continuous_const.matrix_mulVec (hc.comp continuous_snd))
  have : LocallyCompactSpace H := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let C : ChartedSpace H G.Mt :=
    { atlas := univ
      chartAt := fun p => (G.dev_local p).choose
      mem_chart_source := fun p => (G.dev_local p).choose_spec.1
      chart_mem_atlas := fun _ => trivial }
  exact ChartedSpace.locallyCompactSpace H G.Mt

/-- the pairs of lifts of one point that are not deck related form a closed set -/
lemma isClosed_multPairs :
    IsClosed {q : G.Mt × G.Mt | G.pr q.1 = G.pr q.2 ∧ ∀ γ : G.Γ, γ • q.1 ≠ q.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨p, p'⟩ hq
  by_cases h : G.pr p = G.pr p'
  · obtain ⟨γ, hγ⟩ : ∃ γ : G.Γ, γ • p = p' := by
      by_contra hcon
      push Not at hcon
      exact hq ⟨h, hcon⟩
    obtain ⟨U, hUo, hpU, hinj⟩ := G.pr_injPatch p'
    have h1 : ∀ᶠ q : G.Mt × G.Mt in 𝓝 (p, p'), γ • q.1 ∈ U :=
      (((G.deck_cont γ).comp continuous_fst).tendsto (p, p')).eventually
        (hUo.mem_nhds (by simpa only [Function.comp_apply, hγ] using hpU))
    have h2 : ∀ᶠ q : G.Mt × G.Mt in 𝓝 (p, p'), q.2 ∈ U :=
      (continuous_snd.tendsto (p, p')).eventually (hUo.mem_nhds hpU)
    filter_upwards [h1, h2] with q hq1 hq2 hq3
    exact hq3.2 γ (hinj hq1 hq2 (by rw [G.pr_deck, hq3.1]))
  · have h1 : IsOpen {q : G.Mt × G.Mt | G.pr q.1 ≠ G.pr q.2} :=
      isOpen_ne_fun (G.pr_cont.comp continuous_fst) (G.pr_cont.comp continuous_snd)
    filter_upwards [h1.mem_nhds h] with q hq1 hq2
    exact hq1 hq2.1

/-- the single-branch locus is Borel: the multiple-branch set is a countable union of compact
sets -/
theorem measurableSet_Ωs : MeasurableSet G.Ωs := by
  have := G.locallyCompactSpace_Mt
  have h1 : IsSigmaCompact {q : G.Mt × G.Mt | G.pr q.1 = G.pr q.2 ∧ ∀ γ : G.Γ, γ • q.1 ≠ q.2} :=
    isSigmaCompact_univ.of_isClosed_subset G.isClosed_multPairs (subset_univ _)
  obtain ⟨K, hK, hKU⟩ := h1.image (G.pr_cont.comp continuous_fst)
  have h2 : G.multBranch = ⋃ n, K n := by
    rw [hKU]
    ext x
    constructor
    · rintro ⟨p, p', h1, h2, h3⟩
      exact ⟨(p, p'), ⟨h1.trans h2.symm, h3⟩, h1⟩
    · rintro ⟨⟨p, p'⟩, ⟨h1, h2⟩, h3⟩
      exact ⟨p, p', h3, h1.symm.trans h3, h2⟩
  rw [Ωs, h2]
  exact (MeasurableSet.iUnion fun n => (hK n).measurableSet).compl

/-- `μ`-almost every point has a single branch (`ae_single`) -/
theorem ae_Ωs : ∀ᵐ x ∂μ, x ∈ G.Ωs := by
  filter_upwards [G.ae_single] with x hx
  rintro ⟨p, p', h1, h2, h3⟩
  obtain ⟨γ, hγ⟩ := hx p p' h1 h2
  exact h3 γ hγ

/-- the single-branch locus is invariant (tex 1009) -/
theorem smul_Ωs (h : SL(2, ℝ)) (x : unitAreaLocus A) (hx : x ∈ G.Ωs) : h • x ∈ G.Ωs := by
  rintro ⟨p, p', h1, h2, h3⟩
  refine hx ⟨h⁻¹ • p, h⁻¹ • p', by rw [G.pr_smul, h1, inv_smul_smul],
    by rw [G.pr_smul, h2, inv_smul_smul], fun γ hγ => h3 γ ?_⟩
  rw [G.deck_comm] at hγ
  exact MulAction.injective _ hγ

/-- over a single-branch point the fibre of `pr` is one deck orbit -/
theorem fiber (p p' : G.Mt) (h : G.pr p = G.pr p') (hp : G.pr p ∈ G.Ωs) :
    ∃ γ : G.Γ, γ • p = p' := by
  by_contra hcon
  push Not at hcon
  exact hp ⟨p, p', rfl, h.symm, hcon⟩

/-- the multiple-branch set lies in `M` -/
lemma multBranch_subset_support : G.multBranch ⊆ μ.support := by
  rintro _ ⟨p, p', rfl, -, -⟩
  exact G.pr_mem p

/-- **The multiple-branch set is closed** ("this set is closed", tex 1009), when every compact
subset of `M` is covered by the deck translates of a compact subset of `M̃` (the field `proper` of
`FlatInputs`: "The intrinsic immersion is proper", tex 1006–1007). -/
theorem isClosed_multBranch (hproper : ∀ K : Set (unitAreaLocus A), IsCompact K →
    ∃ L : Set G.Mt, IsCompact L ∧ ∀ p : G.Mt, G.pr p ∈ K → ∃ γ : G.Γ, γ • p ∈ L) :
    IsClosed G.multBranch := by
  rw [← isSeqClosed_iff_isClosed]
  intro x x₀ hx hlim
  obtain ⟨L, hL, hLp⟩ := hproper _ hlim.isCompact_insert_range
  choose p p' hp hp' hne using hx
  have hin : ∀ n, x n ∈ insert x₀ (range x) := fun n => Or.inr ⟨n, rfl⟩
  choose γ hγ using fun n => hLp (p n) (by rw [hp n]; exact hin n)
  choose γ' hγ' using fun n => hLp (p' n) (by rw [hp' n]; exact hin n)
  obtain ⟨⟨q, q'⟩, -, φ, hφ, hq⟩ := (hL.prod hL).tendsto_subseq
    (x := fun n => (γ n • p n, γ' n • p' n)) (fun n => ⟨hγ n, hγ' n⟩)
  have hmem : ∀ n, (γ n • p n, γ' n • p' n) ∈
      {q : G.Mt × G.Mt | G.pr q.1 = G.pr q.2 ∧ ∀ δ : G.Γ, δ • q.1 ≠ q.2} := fun n => by
    refine ⟨by rw [G.pr_deck, G.pr_deck, hp, hp'], fun δ hδ => hne n ((γ' n)⁻¹ * (δ * γ n)) ?_⟩
    simp only at hδ
    rw [mul_smul, mul_smul, hδ, inv_smul_smul]
  have hqq := G.isClosed_multPairs.mem_of_tendsto hq (Eventually.of_forall fun n => hmem (φ n))
  have e1 : G.pr q = x₀ := by
    refine tendsto_nhds_unique ((G.pr_cont.tendsto q).comp ((continuous_fst.tendsto _).comp hq)) ?_
    refine (hlim.comp hφ.tendsto_atTop).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [G.pr_deck, hp]
  exact ⟨q, q', e1, hqq.1.symm.trans e1, hqq.2⟩

include G in
/-- `M` is invariant. -/
lemma smul_mem_support (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ μ.support) :
    h • x ∈ μ.support := by
  have := G.pr_mem (h • G.sec x)
  rwa [G.pr_smul, G.pr_sec x hx] at this

include G in
lemma smul_mem_support_iff (h : SL(2, ℝ)) (x : unitAreaLocus A) :
    h • x ∈ μ.support ↔ x ∈ μ.support := by
  refine ⟨fun hx => ?_, G.smul_mem_support h⟩
  have := G.smul_mem_support h⁻¹ hx
  rwa [inv_smul_smul] at this

lemma smul_mem_Ωs_iff (h : SL(2, ℝ)) (x : unitAreaLocus A) : h • x ∈ G.Ωs ↔ x ∈ G.Ωs := by
  refine ⟨fun hx => ?_, G.smul_Ωs h x⟩
  have := G.smul_Ωs h⁻¹ _ hx
  rwa [inv_smul_smul] at this

/-- The good locus: single-branch points of `M` (invariant, `μ`-conull). -/
def good : Set (unitAreaLocus A) := G.Ωs ∩ μ.support

lemma smul_mem_good_iff (h : SL(2, ℝ)) (x : unitAreaLocus A) : h • x ∈ G.good ↔ x ∈ G.good := by
  simp only [good, mem_inter_iff, G.smul_mem_Ωs_iff, G.smul_mem_support_iff]

lemma exists_deck (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ G.good) :
    ∃ γ : G.Γ, γ • G.sec (h • x) = h • G.sec x := by
  have hhx : h • x ∈ G.good := (G.smul_mem_good_iff h x).2 hx
  refine G.fiber _ _ ?_ ?_
  · rw [G.pr_sec _ hhx.2, G.pr_smul, G.pr_sec _ hx.2]
  · rw [G.pr_sec _ hhx.2]; exact hhx.1

open Classical in
/-- **The deck element of `h` at `x`**: `h • s(x) = γ • s(h • x)` for the Borel fundamental
domain `s = sec` (on the good locus; `1` elsewhere). -/
noncomputable def deckElt (h : SL(2, ℝ)) (x : unitAreaLocus A) : G.Γ :=
  if hx : x ∈ G.good then (G.exists_deck h hx).choose else 1

lemma deckElt_spec (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ G.good) :
    G.deckElt h x • G.sec (h • x) = h • G.sec x := by
  simp only [deckElt, hx, ↓reduceDIte]
  exact (G.exists_deck h hx).choose_spec

lemma deckElt_unique {h : SL(2, ℝ)} {x : unitAreaLocus A} (hx : x ∈ G.good) {γ : G.Γ}
    (hγ : γ • G.sec (h • x) = h • G.sec x) : G.deckElt h x = γ := by
  have h1 := G.deckElt_spec h hx
  rw [← hγ] at h1
  have h2 : (γ⁻¹ * G.deckElt h x) • G.sec (h • x) = G.sec (h • x) := by
    rw [mul_smul, h1, inv_smul_smul]
  have := G.deck_free _ _ h2
  rw [inv_mul_eq_one] at this
  exact this.symm

/-- **The deck cocycle identity** (coherence of the deck action and the lifted
`SL(2, ℝ)` action): `γ(h₁ h₂, x) = γ(h₂, x) γ(h₁, h₂ x)` on the good locus. -/
theorem deckElt_mul (h₁ h₂ : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ G.good) :
    G.deckElt (h₁ * h₂) x = G.deckElt h₂ x * G.deckElt h₁ (h₂ • x) := by
  have hx2 : h₂ • x ∈ G.good := (G.smul_mem_good_iff h₂ x).2 hx
  refine G.deckElt_unique hx ?_
  rw [mul_smul, mul_smul, G.deckElt_spec h₁ hx2, G.deck_comm, G.deckElt_spec h₂ hx, mul_smul]

lemma deckElt_one {x : unitAreaLocus A} : G.deckElt 1 x = 1 := by
  by_cases hx : x ∈ G.good
  · exact G.deckElt_unique hx (by rw [one_smul, one_smul, one_smul])
  · simp only [deckElt, hx, ↓reduceDIte]

/-- The matrix of the deck transformation `ρ γ` on the absolute part `V / K`. -/
noncomputable def ρabs (γ : G.Γ) : Matrix (Fin G.V.N) (Fin G.V.N) ℝ :=
  LinearMap.toMatrix' (G.V.absP ∘ₗ (G.ρ γ).toLinearMap ∘ₗ G.V.incl)

/-- The deck matrices act on `𝒱_a` through `ρabs` (they fix `K`). -/
lemma absP_ρ (γ : G.Γ) (v : Fin G.V.dV → ℝ) :
    G.V.absP (G.ρ γ v) = G.ρabs γ *ᵥ G.V.absP v := by
  have hk := G.ρ_K γ _ (G.V.sub_incl_mem_K v)
  have hk0 : G.V.absP (v - G.V.incl (G.V.absP v)) = 0 := G.V.sub_incl_mem_K v
  rw [ρabs, LinearMap.toMatrix'_mulVec]
  have : G.ρ γ v = G.ρ γ (G.V.incl (G.V.absP v)) + (v - G.V.incl (G.V.absP v)) := by
    rw [← hk, ← map_add, add_sub_cancel]
  rw [this, map_add, hk0, add_zero]
  rfl

lemma ρabs_mul (γ γ' : G.Γ) : G.ρabs (γ * γ') = G.ρabs γ * G.ρabs γ' := by
  refine mat_ext fun a => ?_
  rw [← Matrix.mulVec_mulVec]
  have h1 := G.absP_ρ (γ * γ') (G.V.incl a)
  have h2 := G.absP_ρ γ (G.ρ γ' (G.V.incl a))
  have h3 := G.absP_ρ γ' (G.V.incl a)
  rw [G.V.absP_incl] at h1 h3
  rw [← h1, ← h3, ← h2, map_mul, mul_apply_eq_comp]

lemma ρabs_one : G.ρabs 1 = 1 := by
  refine mat_ext fun a => ?_
  rw [Matrix.one_mulVec]
  have h1 := G.absP_ρ 1 (G.V.incl a)
  rw [G.V.absP_incl, map_one] at h1
  rw [← h1]
  exact G.V.absP_incl a

/-- The deck matrices are symplectic on `𝒱_a`. -/
lemma ρabs_symp (γ : G.Γ) : (G.ρabs γ).transpose * G.V.J * G.ρabs γ = G.V.J := by
  refine mat_symp_of_form fun a b => ?_
  have h := G.ρ_symp γ (G.V.incl a) (G.V.incl b)
  rwa [VModel.Ωf_apply, VModel.Ωf_apply, G.absP_ρ, G.absP_ρ, G.V.absP_incl, G.V.absP_incl] at h

lemma isUnit_det_hframe (p : G.Mt) : IsUnit (G.hframe p).det :=
  Matrix.isUnit_det_of_left_inverse (B := (G.hframe p).transpose * G.hodgeG p) (G.hframe_orth p)

/-- **The cocycle on the balanced space `B`** in the Hodge-orthonormal symplectic frames
`bframe` at the base points `s(x)`: `A_B(h, x) = Ψ_B(s(h x))ᵀ H(s(h x)) ρ_abs(γ(h, x))⁻¹ Ψ_B(s x)`
(`Ψ_Bᵀ H` is the left inverse of `Ψ_B`, by Hodge orthonormality). -/
noncomputable def balCocycle (h : SL(2, ℝ)) (x : unitAreaLocus A) :
    Matrix (Fin (G.V.N - 2)) (Fin (G.V.N - 2)) ℝ :=
  open Classical in
  if x ∈ G.good then
    (G.bframe (G.sec (h • x))).transpose * G.hodgeG (G.sec (h • x)) *
      G.ρabs (G.deckElt h x)⁻¹ * G.bframe (G.sec x)
  else 1

/-! ### The objects of Section 7 (`SectionData`) -/

/-- **Transport of flat volume** (field `flat_transport` of `SectionData.IsRegular`, derived):
`a_t` maps the section of a complete component `b` onto the section of `τ_t b`, by an affine
bijection of the parameters (it multiplies the first row by `e^t`), hence flat volume onto a
constant multiple of flat volume. -/
theorem flat_transport (t : ℝ) (b : G.Cmp) (hb : b ∈ G.completeC) :
    ∃ D : ℝ≥0∞, ((volume : Measure (Fin (G.V.dV - 1) → ℝ)).map (G.Φ b)).map
      (fun p => SL2.aSL t • p) =
      D • (volume : Measure (Fin (G.V.dV - 1) → ℝ)).map (G.Φ (G.τa t b)) := by
  obtain ⟨x, y, ι, hι, -, -, hdev⟩ := G.dev_Φ b hb
  have hb' := G.complete_τa t b hb
  obtain ⟨x', y', ι', hι', -, -, hdev'⟩ := G.dev_Φ _ hb'
  have hT : ∀ w, ∃ w', G.Φ (G.τa t b) w' = SL2.aSL t • G.Φ b w := fun w =>
    G.surj_Φ _ hb' _ (by rw [G.comp_a, G.comp_Φ b hb])
  choose T hT using hT
  have hι'T : ∀ w, ι' (T w) = Real.exp t • (x + ι w) - x' := by
    intro w
    have h1 := congrArg Prod.fst (congrArg G.dev (hT w))
    rw [hdev', G.dev_aSL, hdev] at h1
    exact eq_sub_of_add_eq' h1
  have hL : ∀ w, ι' (T w - T 0) = Real.exp t • ι w := by
    intro w
    rw [map_sub, hι'T, hι'T, map_zero, add_zero, smul_add]
    abel
  let L : (Fin (G.V.dV - 1) → ℝ) →ₗ[ℝ] (Fin (G.V.dV - 1) → ℝ) :=
    { toFun := fun w => T w - T 0
      map_add' := fun w₁ w₂ => hι' (by simp only [map_add, hL, smul_add])
      map_smul' := fun c w => hι' (by
        simp only [map_smul, hL, RingHom.id_apply]
        rw [smul_comm]) }
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h1 : Real.exp t • ι w = 0 := by
      rw [← hL]
      exact (congrArg ι' hw).trans (map_zero ι')
    have h2 : ι w = 0 := (smul_eq_zero.1 h1).resolve_left (Real.exp_pos t).ne'
    exact hι (h2.trans (map_zero ι).symm)
  have hdet : LinearMap.det L ≠ 0 := by
    have h := (LinearEquiv.det (LinearEquiv.ofInjectiveEndo L hLinj)).ne_zero
    rwa [LinearEquiv.coe_det] at h
  have hLm : Measurable L := (LinearMap.continuous_of_finiteDimensional L).measurable
  have hTeq : T = (fun w => w + T 0) ∘ L := funext fun w => (sub_add_cancel (T w) (T 0)).symm
  have hTm : Measurable T := by rw [hTeq]; exact (measurable_add_const _).comp hLm
  refine ⟨ENNReal.ofReal |(LinearMap.det L)⁻¹|, ?_⟩
  rw [Measure.map_map (G.continuous_smul_const _).measurable (G.measurable_Φ b)]
  have hcomp : (fun p => SL2.aSL t • p) ∘ G.Φ b = G.Φ (G.τa t b) ∘ T :=
    funext fun w => (hT w).symm
  rw [hcomp, ← Measure.map_map (G.measurable_Φ _) hTm, hTeq,
    ← Measure.map_map (measurable_add_const _) hLm,
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet,
    Measure.map_smul _ (measurable_add_const _).aemeasurable, map_add_right_eq_self,
    Measure.map_smul _ (G.measurable_Φ _).aemeasurable]

/-- **The objects of Section 7 as `SectionData`**: the marked cover, the counting lift, the
developed rows in coordinates of `V`, the area pairing `Ω` on `V`, the components, their
sections, and the lifted diagonal flow `a_{-j}` with its action on components. -/
noncomputable def toSectionData : SectionData (unitAreaLocus A) G.V.dV where
  M := G.Mt
  pr := G.pr
  lift := G.lift
  dev := G.dev
  Ω := G.V.Ωf
  C := G.Cmp
  comp := G.comp
  complete := G.completeC
  Φ := G.Φ
  flow j p := SL2.aSL (-(j : ℝ)) • p
  τ j := G.τa (-(j : ℝ))

/-- The counting lift commutes with the lifted action (field `lift_bwd`, derived from the
counting formula `lift_apply`). -/
theorem lift_map_smul (h : SL(2, ℝ)) (ρ : Measure (unitAreaLocus A)) :
    G.lift (ρ.map fun y => h • y) = (G.lift ρ).map fun p => h • p := by
  have hφ : Measurable fun y : unitAreaLocus A => h • y := (continuous_const_smul h).measurable
  have hψ : Measurable fun p : G.Mt => h • p := (G.continuous_smul_const h).measurable
  let e : unitAreaLocus A ≃ᵐ unitAreaLocus A :=
    { toEquiv := MulAction.toPerm h
      measurable_toFun := hφ
      measurable_invFun := (continuous_const_smul h⁻¹).measurable }
  ext E hE
  rw [G.lift_apply _ E hE, Measure.map_apply hψ hE, G.lift_apply _ _ (hψ hE)]
  have he : (ρ.map fun y => h • y) = ρ.map e := rfl
  rw [he, lintegral_map_equiv]
  refine lintegral_congr fun x => ?_
  congr 1
  have himg : (fun p : G.Mt => h • p) '' (G.pr ⁻¹' {x} ∩ (fun p => h • p) ⁻¹' E) =
      G.pr ⁻¹' {e x} ∩ E := by
    ext q
    constructor
    · rintro ⟨q₀, ⟨hq₀, hq₀E⟩, rfl⟩
      refine ⟨?_, hq₀E⟩
      simp only [mem_preimage, mem_singleton_iff] at hq₀ ⊢
      rw [G.pr_smul, hq₀]
      rfl
    · rintro ⟨hq, hqE⟩
      refine ⟨h⁻¹ • q, ⟨?_, ?_⟩, smul_inv_smul h q⟩
      · simp only [mem_preimage, mem_singleton_iff] at hq ⊢
        rw [G.pr_smul, hq]
        exact inv_smul_smul h x
      · simpa only [mem_preimage, smul_inv_smul] using hqE
  rw [← himg, (MulAction.injective h).encard_image]

/-- **Consistency check**: the inputs give the objects of Section 7 with all the properties
`SectionData.IsRegular` required by `backward_moment_criterion_of_leaf_sections_V`. -/
theorem isRegular_toSectionData : G.toSectionData.IsRegular where
  measurable_pr := G.pr_cont.measurable
  measurable_comp := G.measurable_comp
  measurable_Φ := G.measurable_Φ
  comp_Φ := G.comp_Φ
  injective_Φ := G.injective_Φ
  dev_Φ := G.dev_Φ
  measurable_flow _ := (G.continuous_smul_const _).measurable
  pr_flow _ z := G.pr_smul _ z
  dev_flow _ z := G.dev_smul _ z
  lift_bwd ρ _ := G.lift_map_smul _ ρ
  comp_flow _ z := G.comp_a _ z
  complete_τ _ := G.complete_τa _
  flat_transport _ b hb := G.flat_transport _ b hb

/-! ### Relative translations -/

/-- On a complete component a point is determined by its developed first row. -/
theorem eq_of_dev_fst_eq {p q : G.Mt} (hp : G.comp p ∈ G.completeC) (hpq : G.comp q = G.comp p)
    (hdev : (G.dev q).1 = (G.dev p).1) : q = p := by
  obtain ⟨x, y, ι, hι, -, -, hd⟩ := G.dev_Φ _ hp
  obtain ⟨w, hw⟩ := G.surj_Φ _ hp p rfl
  obtain ⟨w', hw'⟩ := G.surj_Φ _ hp q hpq
  rw [← hw, ← hw', hd, hd] at hdev
  rw [← hw, ← hw', hι (add_left_cancel hdev)]

open Classical in
/-- **The relative translation `R_w`** (Section 7.2): the point of the same component whose
developed rows are `(x + w, y)`, when it exists (it does on complete components for `w ∈ K`,
`exists_relTrans`); the identity otherwise. -/
noncomputable def Rw (w : Fin G.V.dV → ℝ) (p : G.Mt) : G.Mt :=
  if h : ∃ q, G.comp q = G.comp p ∧ G.dev q = ((G.dev p).1 + w, (G.dev p).2) then h.choose
  else p

/-- On a complete component, translation of the first row by `w ∈ K` stays in the component. -/
theorem exists_relTrans {p : G.Mt} (hp : G.comp p ∈ G.completeC) {w : Fin G.V.dV → ℝ}
    (hw : w ∈ G.V.K) :
    ∃ q, G.comp q = G.comp p ∧ G.dev q = ((G.dev p).1 + w, (G.dev p).2) := by
  obtain ⟨x, y, ι, hι, hxy, hιy, hd⟩ := G.dev_Φ _ hp
  obtain ⟨w₀, hw₀⟩ := G.surj_Φ _ hp p rfl
  have hwy : w ∈ LinearMap.ker (G.V.Ωf.flip y) := by
    show G.V.Ωf w y = 0
    exact (G.V.mem_K_iff w).1 hw y
  rw [← G.range_ι_eq hι hxy hιy] at hwy
  obtain ⟨u, rfl⟩ := hwy
  refine ⟨G.Φ (G.comp p) (w₀ + u), G.comp_Φ _ hp _, ?_⟩
  rw [hd, ← hw₀, hd, map_add, add_assoc]

/-- `R_w p` lies on the component of `p` and has developed rows `(x + w, y)`. -/
theorem Rw_spec {p : G.Mt} (hp : G.comp p ∈ G.completeC) {w : Fin G.V.dV → ℝ}
    (hw : w ∈ G.V.K) :
    G.comp (G.Rw w p) = G.comp p ∧ G.dev (G.Rw w p) = ((G.dev p).1 + w, (G.dev p).2) := by
  have h := G.exists_relTrans hp hw
  simp only [Rw, h, ↓reduceDIte]
  exact h.choose_spec

/-- `a_s R_w a_{-s} = R_{e^s w}` on complete components (Section 7.2, tex 2262–2264),
derived from uniqueness of the developed first row on a complete component. -/
theorem Rw_aSL {p : G.Mt} (hp : G.comp p ∈ G.completeC) {w : Fin G.V.dV → ℝ}
    (hw : w ∈ G.V.K) (s : ℝ) :
    G.Rw (Real.exp s • w) (SL2.aSL s • p) = SL2.aSL s • G.Rw w p := by
  have hp' : G.comp (SL2.aSL s • p) ∈ G.completeC := by
    rw [G.comp_a]; exact G.complete_τa s _ hp
  obtain ⟨h1, h2⟩ := G.Rw_spec hp' (G.V.K.smul_mem _ hw)
  obtain ⟨h3, h4⟩ := G.Rw_spec hp hw
  refine G.eq_of_dev_fst_eq ?_ ?_ ?_
  · rw [G.comp_a, h3, ← G.comp_a]; exact hp'
  · rw [h1, G.comp_a, G.comp_a, h3]
  · rw [h2, G.dev_aSL, G.dev_aSL, h4, smul_add]

/-- `R_w` commutes with `U` on complete components (Section 7.2, tex 2261). -/
theorem Rw_uSL {p : G.Mt} (hp : G.comp p ∈ G.completeC) {w : Fin G.V.dV → ℝ}
    (hw : w ∈ G.V.K) (s : ℝ) :
    G.Rw w (SL2.uSL s • p) = SL2.uSL s • G.Rw w p := by
  have hp' : G.comp (SL2.uSL s • p) ∈ G.completeC := by rw [G.comp_u]; exact hp
  obtain ⟨h1, h2⟩ := G.Rw_spec hp' hw
  obtain ⟨h3, h4⟩ := G.Rw_spec hp hw
  refine G.eq_of_dev_fst_eq ?_ ?_ ?_
  · rw [G.comp_u, h3]; exact hp
  · rw [h1, G.comp_u, G.comp_u, h3]
  · rw [h2, G.dev_smul, G.dev_smul, h4]
    simp [SL2.uSL, SL2.u, add_right_comm]

/-! ### Norms and the properties of centers used in Lemma 7.2 -/

/-- The ambient harmonic norm (squared) at `p` (Convention 5.1, tex 1636–1638: "We use Hodge norms
in absolute cohomology and independent Euclidean norms on the labelled kernel"), in the harmonic
splitting at `p` (tex 1645–1646).  The kernel coordinate is the one in the tangent kernel `K`: on
`π⁻¹ B` this is the `J` norm of tex 1790–1796.  The norm with the coordinate in the full labelled
kernel is `Setting.ambQ` (`Statements/Sec05_Lemma55_56_FullKernel.lean`). -/
def harmQ (p : G.Mt) (v : Fin G.V.dV → ℝ) : ℝ :=
  G.V.quad (G.hodgeG p) v +
    ((G.V.adapt v).2 - G.hs p *ᵥ G.V.absP v) ⬝ᵥ ((G.V.adapt v).2 - G.hs p *ᵥ G.V.absP v)

/-- The center `p = (x, y)` satisfies (5.4) (`eq:yperp`, tex 1856–1860) eventually:
`e^{-l} ‖A(a_{-l}, p)|_{y^⊥}‖ ≤ C e^{-δ l}` for all large integers `l`, in the ambient harmonic
norms at `p` and `a_{-l} p` (in the marked cover the transport is the identity of `V`). -/
def YperpEventually (p : G.Mt) : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧ ∀ᶠ l : ℕ in atTop, ∀ w : Fin G.V.dV → ℝ, G.V.Ωf w (G.dev p).2 = 0 →
    Real.exp (-(2 * (l : ℝ))) * G.harmQ (SL2.aSL (-(l : ℝ)) • p) w ≤
      (C * Real.exp (-(δ * l))) ^ 2 * G.harmQ p w

/-- The center has arbitrarily late returns downstairs to one compact set (proof of Lemma 7.2,
tex 2221–2222: "having arbitrarily late compact returns downstairs"). -/
def LateCompactReturns (p : G.Mt) : Prop :=
  ∃ Kc : Set (unitAreaLocus A), IsCompact Kc ∧
    ∃ᶠ l : ℕ in atTop, SL2.aSL (-(l : ℝ)) • G.pr p ∈ Kc

end Cover

/-- `r_Z = min(1, sys Z) / 100` (Lemma 5.2, tex 1654). -/
noncomputable def rsys [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)
    (y : unitAreaLocus A) : ℝ :=
  min 1 (𝔐.sys (y : X)) / 100

/-- The sum of the `l` largest exponents, counted with multiplicity, of a spectrum with distinct
exponents `χ 0 > χ 1 > ⋯` and multiplicities `k`: `Λ_l = λ_1 + ⋯ + λ_l` (tex 793). -/
noncomputable def topSum {p : ℕ} (χ : Fin p → ℝ) (k : Fin p → ℕ) (l : ℕ) : ℝ :=
  ∑ i : Fin p, χ i * ((min (k i) (l - ∑ j ∈ Finset.univ.filter (fun j => j < i), k j) : ℕ) : ℝ)

/-- **The geometric inputs of Theorem 1.10** (groups B–E of the design on top of `Cover`). The top
theorem does not ask this structure: it is built from `Sat7.StratumCore` by
`Sat7.StratumCore.toStratumInputs`, where `kzI`, `Λ`, `Λ_eq`, `rates`, `hull`, `complete_of` and
`R_cont` are proved from the multiplicative ergodic theorem, the cited axioms and the geometry.
None of the fields is the conclusion of a dynamical or measure-theoretic statement of the paper:
the "almost surely" halves of Lemmas 5.2 and 7.2 and of the invariance of the lift of `μ` under
`R_w` are not among them. -/
structure StratumInputs [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)
    (μ : Measure (unitAreaLocus A)) where
  /-- (A, B-data, D-data) the marked cover and its geometric structure (`Cover`). -/
  G : Cover (g := g) (κ := κ) μ
  /-- (external) the inputs of Theorem 1.11 (`KZ.Inputs`): the multiplicative ergodic theorem,
  [Fo02], [AEM17], [Fi17], [EFW18]. -/
  kzI : KZ.Inputs (g := g) (m := m) (κ := κ) A μ
  /-- (D) `Λ_l = λ_1 + ⋯ + λ_l`, the partial sums of the exponents on `B` (tex 793–794). -/
  Λ : ℕ → ℝ
  /-- (D) the exponents on `B` are those of `𝒱_a` without the top exponent `1` (multiplicity one,
  `kzI.top`), tex 785–793. -/
  Λ_eq : ∀ l, Λ l = topSum kzI.spec.χ kzI.spec.k (l + 1) - 1
  /-- (external) Oseledets' theorem in frame form on `B` with the Hodge norm (design item 4):
  at `μ`-a.e. point the `l`-volume growth of the transport on `B` (flat transport read in Hodge
  frames at both ends) has exponential rate `Λ_l`, forwards and backwards. -/
  rates : ∀ᵐ x ∂μ, ∀ p : G.Mt, G.pr p = x → ∀ l ≤ G.V.N - 2,
    Tendsto (fun n : ℕ => Real.log (extNormSq l ((G.bframe (SL2.aSL n • p)).transpose *
      G.hodgeG (SL2.aSL n • p) * G.bframe p)) / (2 * n)) atTop (𝓝 (Λ l)) ∧
    Tendsto (fun n : ℕ => Real.log (extNormSq l ((G.bframe (SL2.aSL (-(n : ℝ)) • p)).transpose *
      G.hodgeG (SL2.aSL (-(n : ℝ)) • p) * G.bframe p)) / (2 * n)) atTop (𝓝 (Λ l))
  /-- (external) [EFW18, Theorem 1.2(1)] in the form `HullSymplectic`: "The `G`-algebraic hull on
  `B`
  is `Sp(B)`" (Section 3, fact (a), tex 1034–1036), for the cocycle on `B` in the frames `bframe`.
  -/
  hull : ∀ m' k : ℕ, HullSymplectic μ G.V.Jb G.balCocycle m' k
  /-- (G) Lemma 5.2, estimate (5.2): "`‖C(g, Z)‖ ≪ ‖g‖ (r_Z^{-1} + r_{gZ}^{-1}) r_{gZ}^{-1}`"
  (tex 1654–1658), with `C(g, p) = hs p - hs (g p)` the shear of the harmonic splitting (in the
  marked
  cover transport is the identity, tex 1647–1649), Hodge norm on the source and Euclidean norm on
  `K`; multiplied out by `r_Z r_{gZ}²` (weaker if a systole vanished).  The exponential tails under
  `ρ_s` ("Consequently, …") are a measure-theoretic consequence (with (2.2)) and are *not* assumed.
  -/
  shear : ∃ Cs : ℝ, ∀ (h : SL(2, ℝ)) (p : G.Mt) (a : Fin G.V.N → ℝ),
    ((G.hs p - G.hs (h • p)) *ᵥ a) ⬝ᵥ ((G.hs p - G.hs (h • p)) *ᵥ a) *
        (rsys 𝔐 (G.pr p) * rsys 𝔐 (G.pr (h • p)) ^ 2) ^ 2 ≤
      (Cs * entrySum h.val * (rsys 𝔐 (G.pr p) + rsys 𝔐 (G.pr (h • p)))) ^ 2 *
        (a ⬝ᵥ (G.hodgeG p *ᵥ a))
  /-- (G) The geometric half of Lemma 7.2 (design item 6): "Fix a center `p = (x, y)` satisfying
  (5.4) eventually and having arbitrarily late compact returns downstairs" (tex 2221–2222); the rest
  of the proof (tex 2224–2272) shows that its component is complete.  That almost every point has
  these two properties ("These conditions hold almost surely", tex 2222–2223) is dynamics and is
  not assumed. -/
  complete_of : ∀ p : G.Mt, G.YperpEventually p → G.LateCompactReturns p →
    G.comp p ∈ G.completeC
  /-- (G) "The action is continuous in the parameter, and locally continuous in the surface for each
  finite path on its domain, by finite chart continuation" (tex 2266–2268). -/
  R_cont : ContinuousOn (fun q : (Fin G.V.dV → ℝ) × G.Mt => G.Rw q.1 q.2)
    ((G.V.K : Set (Fin G.V.dV → ℝ)) ×ˢ (G.comp ⁻¹' G.completeC))
  /-- (G) on the complete locus `R_w` "preserves affine volume in marked charts, with inverse
  `R_{-w}`" (tex 2269–2271).  (The other half, "this partial flow has full domain almost surely",
  is Lemma 7.2 plus dynamics and is not assumed.) -/
  lift_R : ∀ w ∈ G.V.K, ((G.lift μ).restrict (G.comp ⁻¹' G.completeC)).map (G.Rw w) =
    (G.lift μ).restrict (G.comp ⁻¹' G.completeC)

/-- **Theorem 1.10 from the stratum inputs and the leafwise section conclusion.** -/
theorem backward_moment_criterion_of_inputs (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hlabm : Measurable lab)
    (hlab : ∀ᵐ z ∂ν, BackwardMoments.IsLabel (lab z) z)
    (B : Theorem18Top.ProductBox (unitAreaLocus A)) (hB : B.IsRegular μ)
    (I : StratumInputs 𝔐 μ) (Wt : Set I.G.Mt) (hW : IsBoxLift I.G.toSectionData B Wt)
    (hleaf : ∀ᵐ z ∂ν, BackwardMoments.IsExceptional id μ (lab z) →
      LeafSectionConclusion I.G.toSectionData (lab z)) :
    ν = μ :=
  backward_moment_criterion_of_leaf_sections_V hg hκ 𝔐 x₀ μ hμ herg hsupp ν hνM hU hsys hheight
    hdec hdich huniq lab hlabm hlab B hB I.G.V.dV I.G.toSectionData I.G.isRegular_toSectionData
    Wt hW (fun x hx => I.G.pr_surj x (hsupp ▸ hx)) hleaf

end Thm18
end RationalBilliards
