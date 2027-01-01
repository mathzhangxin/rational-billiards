/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.ShearBound
import RationalBilliards.Hodge.FormsUnderAffineMaps

/-!
# The marked cover read from the periods of the surfaces

The developed rows, the harmonic splitting and the Hodge norm of a class are determined by its
periods along the paths of the surfaces (`HarmData.eq_zero_of_periods`). Hence `SL(2, ℝ)` acts on
the rows by matrix multiplication (`HarmData.dev_smul`, tex 763–764), rotations are isometries of
the harmonic norm (`HarmData.hodge_rot`, tex 1045–1047), and the deck maps act by their matrices
(tex 782, 986, 1645–1649, 2187).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat11Top

open Dynamics Moduli Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

namespace HarmData

variable {𝔐 : SurfaceModel g κ A} {V : VModel} {Mt : Type} [MulAction SL(2, ℝ) Mt]
  {pr : Mt → unitAreaLocus A} {dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)}
  {hs : Mt → Matrix (Fin V.r) (Fin V.N) ℝ} {hodgeG : Mt → Matrix (Fin V.N) (Fin V.N) ℝ}
  (P : HarmData 𝔐 V pr dev hs hodgeG)

/-- the zero form is holomorphic, with zero periods and zero energy -/
lemma zero_form (α : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ) :
    ∃ ϑ : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _ α.complexCharts,
      (∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _ α.complexCharts ϑ x) ∧
      (∀ γ, formPeriod α ϑ γ = 0) ∧ Sat13.energy α ϑ = 0 := by
  refine ⟨(0 : ℂ) • α.ω, fun x => @TauCeti.RiemannSurface.OneForm.HolomorphicAt.const_smul 𝔐.S₀ _
    α.complexCharts _ _ (α.holomorphic x) 0, fun γ => ?_, ?_⟩
  · rw [formPeriod_smul, zero_mul]
  · rw [Sat13.energy_smul]; simp

/-- **A class of `V` is determined by its periods on the relative paths of one surface** -/
theorem eq_zero_of_periods (hpos : ∀ p, (hodgeG p).PosDef) (q : Mt) {v : Fin V.dV → ℝ}
    (hv : ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → P.ev q γ (P.inc v) = 0) : v = 0 := by
  obtain ⟨ϑ, h1, h2, h3⟩ := zero_form (𝔐 := 𝔐) (𝔐.α (pr q))
  have h4 := P.harm_of_form q v ϑ h1 fun i j γ hγ => by rw [hv i j γ hγ, h2, Complex.zero_re]
  have h5 := P.harm_of_form q 0 ϑ h1 fun i j γ _ => by rw [map_zero, map_zero, h2, Complex.zero_re]
  have h6 := P.energy q (V.absP v) ϑ h1 fun i j γ hγ => by
    rw [← h4, hv i j γ hγ, h2, Complex.zero_re]
  have h7 : V.absP v = 0 := by
    by_contra hne
    have := (hpos q).dotProduct_mulVec_pos hne
    rw [star_trivial] at this
    rw [h3, eq_comm, ENNReal.ofReal_eq_zero] at h6
    exact absurd h6 (not_le.2 this)
  rw [h7] at h4
  rw [map_zero, map_zero] at h5
  have h8 : P.inc v = 0 := h4.trans h5.symm
  have h9 : v = V.vec 0 (V.adapt v).2 := by
    refine V.adapt.injective ?_
    have : V.adapt v = ((V.adapt v).1, (V.adapt v).2) := rfl
    rw [VModel.vec, LinearEquiv.apply_symm_apply, this]
    exact Prod.ext h7 rfl
  have h10 := P.prK_inc 0 (V.adapt v).2
  rw [← h9, h8, map_zero] at h10
  rw [h9, ← h10]
  exact map_zero V.adapt.symm

/-- the matrix `B` on `ℂ = ℝ²` in coordinates -/
lemma matC_eq (B : Matrix (Fin 2) (Fin 2) ℝ) (v : ℂ) :
    Sat13.matC B v = ⟨B 0 0 * v.re + B 0 1 * v.im, B 1 0 * v.re + B 1 1 * v.im⟩ :=
  Sat13.matC_apply B (by ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct])

include P in
/-- **`SL(2, ℝ)` acts on the developed rows by matrix multiplication** (tex 763–764) -/
theorem dev_smul (hpos : ∀ p, (hodgeG p).PosDef) (h : SL(2, ℝ)) (p : Mt) :
    dev (h • p) = prodMatTwoRealAct (Fin V.dV → ℝ) h.val (dev p) := by
  obtain ⟨φ, hφ, hev⟩ := P.ev_smul h p
  have hdet : (h⁻¹).val.det ≠ 0 := by rw [(h⁻¹).2]; exact one_ne_zero
  have hd : h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact h.2
  have key : ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ →
      P.ev (h • p) γ (P.inc (dev p).1) = h.val 1 1 * P.ev (h • p) γ (P.inc (dev (h • p)).1) -
          h.val 0 1 * P.ev (h • p) γ (P.inc (dev (h • p)).2) ∧
      P.ev (h • p) γ (P.inc (dev p).2) = -h.val 1 0 * P.ev (h • p) γ (P.inc (dev (h • p)).1) +
          h.val 0 0 * P.ev (h • p) γ (P.inc (dev (h • p)).2) := by
    intro i j γ hγ
    have e1 := P.ev_dev (h • p) i j γ hγ
    have e2 := P.ev_dev p i j (φ ∘ γ) (hγ.map hφ)
    rw [← hev i j γ hγ, Sat14.pathPeriod_affine hφ hdet hγ, ← e1, matC_eq] at e2
    have e3 := congrArg Complex.re e2
    have e4 := congrArg Complex.im e2
    simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one] at e3 e4
    exact ⟨by rw [e3]; ring, by rw [e4]⟩
  rw [prodMatTwoRealAct_apply]
  refine Prod.ext ?_ ?_
  · refine sub_eq_zero.1 (P.eq_zero_of_periods hpos (h • p) fun i j γ hγ => ?_)
    obtain ⟨k1, k2⟩ := key i j γ hγ
    simp only [map_sub, map_add, map_smul, smul_eq_mul, k1, k2]
    linear_combination (-(P.ev (h • p) γ (P.inc (dev (h • p)).1))) * hd
  · refine sub_eq_zero.1 (P.eq_zero_of_periods hpos (h • p) fun i j γ hγ => ?_)
    obtain ⟨k1, k2⟩ := key i j γ hγ
    simp only [map_sub, map_add, map_smul, smul_eq_mul, k1, k2]
    linear_combination (-(P.ev (h • p) γ (P.inc (dev (h • p)).2))) * hd

/-! ### Rotations -/

/-- **The harmonic representative does not change under a rotation** (tex 1045–1047, 1645–1646) -/
theorem harm_rot (θ : ℝ) (p : Mt) (a : Fin V.N → ℝ) :
    P.harm p a = P.harm (SL2.rSL θ • p) a ∧ ENNReal.ofReal (a ⬝ᵥ (hodgeG p *ᵥ a)) =
      ENNReal.ofReal (a ⬝ᵥ (hodgeG (SL2.rSL θ • p) *ᵥ a)) := by
  obtain ⟨φ, hφ, hev⟩ := P.ev_smul (SL2.rSL θ) p
  obtain ⟨hf, ϑ, h1, h2⟩ := (P.harm_spec p a _).1 rfl
  set M : Matrix (Fin 2) (Fin 2) ℝ := ((SL2.rSL θ)⁻¹).val with hM
  have hM' : M = Matrix.adjugate (SL2.r θ) := Matrix.SpecialLinearGroup.coe_inv _
  rw [Matrix.adjugate_fin_two] at hM'
  have e0 : M 1 1 = M 0 0 := by
    rw [hM']; simp [SL2.r]
  have e1 : M 0 1 = -M 1 0 := by
    rw [hM']; simp [SL2.r]
  have hd : M 0 0 * M 0 0 + M 1 0 * M 1 0 = 1 := by
    have := ((SL2.rSL θ)⁻¹).2
    rw [← hM, Matrix.det_fin_two, e0, e1] at this
    linarith
  have hc : (⟨M 0 0, M 1 0⟩ : ℂ) ≠ 0 := fun h => by
    have a1 : M 0 0 = 0 := congrArg Complex.re h
    have a2 : M 1 0 = 0 := congrArg Complex.im h
    rw [a1, a2] at hd; norm_num at hd
  obtain ⟨η, h3, h4, h5⟩ := Sat14.exists_pull_rot hφ hc (fun v => by
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Complex.mul_re, ← hM, e1]; ring
    · simp [Matrix.mulVec, dotProduct, Complex.mul_im, ← hM, e0]; ring) ϑ h1
  have h6 : ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → P.ev (SL2.rSL θ • p) γ (P.harm p a) =
      (formPeriod (𝔐.α (pr (SL2.rSL θ • p))) η γ).re := fun i j γ hγ => by
    rw [h4 i j γ hγ, hev i j γ hγ, h2 i j _ (hγ.map hφ)]
  have h7 := (P.harm_spec (SL2.rSL θ • p) a _).2 ⟨hf, η, h3, h6⟩
  refine ⟨h7, ?_⟩
  rw [← P.energy p a ϑ h1 h2, h5]
  exact P.energy (SL2.rSL θ • p) a η h3 (by rw [← h7]; exact h6)

include P in
/-- **"the isometric action of rotations"** (tex 1045–1047) -/
theorem hodge_rot (hpos : ∀ p, (hodgeG p).PosDef) (θ : ℝ) (p : Mt) (v : Fin V.dV → ℝ) :
    V.quad (hodgeG (SL2.rSL θ • p)) v = V.quad (hodgeG p) v := by
  have h0 : ∀ q (a : Fin V.N → ℝ), 0 ≤ a ⬝ᵥ (hodgeG q *ᵥ a) := fun q a => by
    have := (hpos q).posSemidef.dotProduct_mulVec_nonneg a
    rwa [star_trivial] at this
  exact ((ENNReal.ofReal_eq_ofReal_iff (h0 _ _) (h0 _ _)).1 (P.harm_rot θ p (V.absP v)).2).symm

/-! ### Change of marking -/

/-- (D) **What a deck transformation is: a change of the marking.**  `γ p` is the same surface as
`p` (`pr_deck`) with another marking; the change of marking is a linear map `T` of `H¹(S, Σ; ℝ)`,
whose restriction to `V` is the deck matrix `ρ γ` (tex 2187), which fixes the classes of the full
kernel ("The kernel `K` is fixed in the labelled frames", tex 782; labelled zeros, tex 986), and the
pairing of a class with a path of the surface does not depend on the marking in which it is
written. -/
def DeckMarking {Γ : Type} [Group Γ] [MulAction Γ Mt]
    (ρ : Γ →* ((Fin V.dV → ℝ) ≃ₗ[ℝ] (Fin V.dV → ℝ))) : Prop :=
  ∀ (γ : Γ) (p : Mt), ∃ T : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ),
    (∀ v, T (P.inc v) = P.inc (ρ γ v)) ∧ (∀ f, T (P.kap f) = P.kap f) ∧
      ∀ i j c, IsRelPath 𝔐.p₀ κ i j c → ∀ u, P.ev (γ • p) c (T u) = P.ev p c u

section Deck

variable {P} {Γ : Type} [Group Γ] [MulAction Γ Mt] {ρ : Γ →* ((Fin V.dV → ℝ) ≃ₗ[ℝ] (Fin V.dV → ℝ))}
  (hD : P.DeckMarking ρ) (hpr : ∀ (γ : Γ) (p : Mt), pr (γ • p) = pr p)

include hD hpr

/-- **the developed rows of deck translates** (tex 2187) -/
theorem dev_deck (hpos : ∀ p, (hodgeG p).PosDef) (γ : Γ) (p : Mt) :
    dev (γ • p) = (ρ γ (dev p).1, ρ γ (dev p).2) := by
  obtain ⟨T, hT, -, hev⟩ := hD γ p
  have key : ∀ i j c, IsRelPath 𝔐.p₀ κ i j c →
      P.ev (γ • p) c (P.inc (dev (γ • p)).1) = P.ev (γ • p) c (P.inc (ρ γ (dev p).1)) ∧
      P.ev (γ • p) c (P.inc (dev (γ • p)).2) = P.ev (γ • p) c (P.inc (ρ γ (dev p).2)) := by
    intro i j c hc
    have e1 := P.ev_dev (γ • p) i j c hc
    rw [hpr γ p, ← P.ev_dev p i j c hc] at e1
    rw [← hT, ← hT, hev i j c hc, hev i j c hc]
    exact ⟨congrArg Complex.re e1, congrArg Complex.im e1⟩
  refine Prod.ext ?_ ?_
  · exact sub_eq_zero.1 (P.eq_zero_of_periods hpos (γ • p) fun i j c hc => by
      rw [map_sub, map_sub, (key i j c hc).1, sub_self])
  · exact sub_eq_zero.1 (P.eq_zero_of_periods hpos (γ • p) fun i j c hc => by
      rw [map_sub, map_sub, (key i j c hc).2, sub_self])

omit hpr in
/-- **the deck matrices fix `K`** (tex 782, 986) -/
theorem rho_K [Nonempty Mt] (hpos : ∀ p, (hodgeG p).PosDef) (γ : Γ) (v : Fin V.dV → ℝ)
    (hv : v ∈ V.K) : ρ γ v = v := by
  obtain ⟨p⟩ := ‹Nonempty Mt›
  obtain ⟨T, hT, hK, -⟩ := hD γ p
  have h1 : v = V.vec 0 (V.adapt v).2 := by
    refine V.adapt.injective ?_
    rw [VModel.vec, LinearEquiv.apply_symm_apply]
    exact Prod.ext hv rfl
  obtain ⟨f, hf⟩ := P.inc_K (V.adapt v).2
  rw [← h1] at hf
  refine sub_eq_zero.1 (P.eq_zero_of_periods hpos p fun i j c _ => ?_)
  rw [map_sub, ← hT, hf, hK, sub_self, map_zero]

/-- the harmonic representative at `γ p` -/
theorem harm_deck (γ : Γ) (p : Mt) (a : Fin V.N → ℝ) (z : Fin V.r → ℝ) :
    ∃ T : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ),
      (∀ v, T (P.inc v) = P.inc (ρ γ v)) ∧ (∀ f, T (P.kap f) = P.kap f) ∧
      T (P.harm p a) = P.harm (γ • p) (V.absP (ρ γ (V.vec a z))) ∧
      ENNReal.ofReal (a ⬝ᵥ (hodgeG p *ᵥ a)) = ENNReal.ofReal
        (V.absP (ρ γ (V.vec a z)) ⬝ᵥ (hodgeG (γ • p) *ᵥ V.absP (ρ γ (V.vec a z)))) := by
  obtain ⟨T, hT, hK, hev⟩ := hD γ p
  obtain ⟨⟨f, hf⟩, ϑ, h1, h2⟩ := (P.harm_spec p a _).1 rfl
  obtain ⟨f₁, hf₁⟩ := P.inc_K z
  obtain ⟨f₂, hf₂⟩ := P.inc_K (V.adapt (ρ γ (V.vec a z))).2
  have hsplit : ∀ v, P.inc v = P.inc (V.vec (V.absP v) 0) + P.inc (V.vec 0 (V.adapt v).2) := by
    intro v
    rw [← map_add]
    congr 1
    refine V.adapt.injective ?_
    rw [map_add, VModel.vec, VModel.vec, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · simp [VModel.absP]
    · simp
  -- the class at `γ p`
  have hcl : ∃ f', T (P.harm p a) - P.inc (V.vec (V.absP (ρ γ (V.vec a z))) 0) = P.kap f' := by
    refine ⟨f - f₁ + f₂, ?_⟩
    have e1 : P.harm p a = P.inc (V.vec a z) - P.kap f₁ + P.kap f := by
      have := hsplit (V.vec a z)
      rw [V.absP_vec, show (V.adapt (V.vec a z)).2 = z by simp [VModel.vec], hf₁] at this
      rw [this, ← hf]; abel
    have e2 := hsplit (ρ γ (V.vec a z))
    rw [hf₂] at e2
    rw [e1, map_add, map_sub, hT, hK, hK, e2, map_add, map_sub]
    abel
  have main : ∀ (x : unitAreaLocus A), x = pr p →
      ∃ ϑ' : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _ (𝔐.α x).complexCharts,
      (∀ y, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α x).complexCharts ϑ' y) ∧
      (∀ i j c, IsRelPath 𝔐.p₀ κ i j c →
        P.ev p c (P.harm p a) = (formPeriod (𝔐.α x) ϑ' c).re) ∧
      Sat13.energy (𝔐.α x) ϑ' = ENNReal.ofReal (a ⬝ᵥ (hodgeG p *ᵥ a)) := by
    rintro x rfl
    exact ⟨ϑ, h1, h2, P.energy p a ϑ h1 h2⟩
  obtain ⟨ϑ', k1, k2, k3⟩ := main _ (hpr γ p)
  have k4 : ∀ i j c, IsRelPath 𝔐.p₀ κ i j c →
      P.ev (γ • p) c (T (P.harm p a)) = (formPeriod (𝔐.α (pr (γ • p))) ϑ' c).re :=
    fun i j c hc => by rw [hev i j c hc, k2 i j c hc]
  have k5 := (P.harm_spec (γ • p) _ _).2 ⟨hcl, ϑ', k1, k4⟩
  refine ⟨T, hT, hK, k5, ?_⟩
  rw [← k3]
  exact P.energy (γ • p) _ ϑ' k1 (by rw [← k5]; exact k4)

/-- **the Hodge norm does not depend on the marking** (tex 799–800) -/
theorem hodge_deck (hpos : ∀ p, (hodgeG p).PosDef) (γ : Γ) (p : Mt) (v : Fin V.dV → ℝ) :
    V.quad (hodgeG (γ • p)) (ρ γ v) = V.quad (hodgeG p) v := by
  have h0 : ∀ q (a : Fin V.N → ℝ), 0 ≤ a ⬝ᵥ (hodgeG q *ᵥ a) := fun q a => by
    have := (hpos q).posSemidef.dotProduct_mulVec_nonneg a
    rwa [star_trivial] at this
  have hv : V.vec (V.absP v) (V.adapt v).2 = v := V.adapt.symm_apply_apply v
  obtain ⟨-, -, -, -, h⟩ := harm_deck hD hpr γ p (V.absP v) (V.adapt v).2
  rw [hv] at h
  exact ((ENNReal.ofReal_eq_ofReal_iff (h0 _ _) (h0 _ _)).1 h).symm

/-- **the harmonic splitting is natural**: a deck image of a harmonic lift is a harmonic lift (tex
1645–1649) -/
theorem hs_deck (γ : Γ) (p : Mt) (a : Fin V.N → ℝ) : ∃ a' : Fin V.N → ℝ,
    ρ γ (V.vec a (hs p *ᵥ a)) = V.vec a' (hs (γ • p) *ᵥ a') := by
  obtain ⟨T, hT, hK, h, -⟩ := harm_deck hD hpr γ p a (hs p *ᵥ a)
  set w := ρ γ (V.vec a (hs p *ᵥ a)) with hw
  refine ⟨V.absP w, ?_⟩
  have hwv : V.vec (V.absP w) (V.adapt w).2 = w := V.adapt.symm_apply_apply w
  -- `harm p a` is the lift in `V` up to a class of the kernel on which `prK` vanishes
  obtain ⟨f, hf⟩ := ((P.harm_spec p a _).1 rfl).1
  obtain ⟨f₁, hf₁⟩ := P.inc_K (hs p *ᵥ a)
  have e0 : V.vec a (hs p *ᵥ a) = V.vec a 0 + V.vec 0 (hs p *ᵥ a) := by
    rw [VModel.vec, VModel.vec, VModel.vec, ← map_add]; simp
  have e1 : P.harm p a = P.inc (V.vec a (hs p *ᵥ a)) + P.kap (f - f₁) := by
    rw [e0, map_add, hf₁, map_sub, ← hf]; abel
  have e2 : P.prK (P.kap (f - f₁)) = 0 := by
    have := congrArg P.prK e1
    rw [map_add, P.prK_inc, ← P.hs_eq] at this
    exact left_eq_add.1 this
  have e3 : hs (γ • p) *ᵥ V.absP w = (V.adapt w).2 := by
    rw [P.hs_eq, ← h, e1, map_add, hT, hK, map_add, e2, add_zero, ← hw]
    conv_lhs => rw [← hwv]
    rw [P.prK_inc]
  rw [e3, hwv]

end Deck

end HarmData

/-! ### The deck matrices are symplectic -/

/-- **"Pairing is preserved by flat transport"** (tex 2554).  The developed rows are locally all
pairs `(x, y)` with `Ω(x, y) = 1` (`dev_local`, tex 768–769), and the rows `(L x, L y)` of a deck
translate have area one too; a bilinear form with this property is `Ω`, by homogeneity. -/
theorem symp_of_dev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Mt : Type*} [TopologicalSpace Mt] [Nonempty Mt] (Ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {dev : Mt → E × E}
    (h1 : ∀ p, Ω (dev p).1 (dev p).2 = 1)
    (hloc : IsLocalHomeomorph fun p : Mt => (⟨dev p, h1 p⟩ : {q : E × E // Ω q.1 q.2 = 1}))
    (L : E →ₗ[ℝ] E) (hL : ∀ p, Ω (L (dev p).1) (L (dev p).2) = 1) (v w : E) :
    Ω (L v) (L w) = Ω v w := by
  obtain ⟨p⟩ := ‹Nonempty Mt›
  set x := (dev p).1 with hx
  set y := (dev p).2 with hy
  have hΩc : Continuous fun q : E × E => Ω q.1 q.2 := by
    have : Continuous fun q : E × E => (LinearMap.toContinuousLinearMap (Ω q.1)) q.2 := by
      have h2 : Continuous fun x : E => (LinearMap.toContinuousLinearMap (Ω x) : E →L[ℝ] ℝ) :=
        ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).toLinearMap ∘ₗ
          Ω).continuous_of_finiteDimensional
      exact (h2.comp continuous_fst).clm_apply continuous_snd
    exact this
  -- near `dev p`, in the area-one locus
  have hN : ∀ᶠ q in 𝓝 (⟨dev p, h1 p⟩ : {q : E × E // Ω q.1 q.2 = 1}),
      Ω (L q.1.1) (L q.1.2) = 1 := by
    have h2 := hloc.isOpenMap.image_mem_nhds (univ_mem (f := 𝓝 p))
    filter_upwards [h2] with q hq
    obtain ⟨p', -, rfl⟩ := hq
    exact hL p'
  -- near `(x, y)`, everywhere
  have hN' : ∀ᶠ q : E × E in 𝓝 (x, y), Ω (L q.1) (L q.2) = Ω q.1 q.2 := by
    have hxy : Ω x y = 1 := h1 p
    have hne : ∀ᶠ q : E × E in 𝓝 (x, y), Ω q.1 q.2 ≠ 0 :=
      hΩc.continuousAt.eventually_ne (by rw [hxy]; exact one_ne_zero)
    have hc : ContinuousAt (fun q : E × E => ((Ω q.1 q.2)⁻¹ • q.1, q.2)) (x, y) :=
      ((hΩc.continuousAt.inv₀ (by simp only [hxy]; exact one_ne_zero)).smul
        continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
    have hv : (fun q : E × E => ((Ω q.1 q.2)⁻¹ • q.1, q.2)) (x, y) = dev p := by
      change ((Ω x y)⁻¹ • x, y) = dev p
      rw [hxy, inv_one, one_smul]
    rw [nhds_subtype_eq_comap, eventually_comap] at hN
    have hc' : Tendsto (fun q : E × E => ((Ω q.1 q.2)⁻¹ • q.1, q.2)) (𝓝 (x, y)) (𝓝 (dev p)) :=
      hv ▸ hc.tendsto
    filter_upwards [hc'.eventually hN, hne] with q hq hq0
    have h3 : Ω ((Ω q.1 q.2)⁻¹ • q.1) q.2 = 1 := by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq0]
    have h4 : Ω (L ((Ω q.1 q.2)⁻¹ • q.1)) (L q.2) = 1 :=
      hq ⟨((Ω q.1 q.2)⁻¹ • q.1, q.2), h3⟩ rfl
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_eq_one₀ hq0] at h4
    exact h4.symm
  -- a bilinear form that vanishes on an open set
  have hl : ∀ a b : ℝ, Tendsto (fun t : ℝ => (x + (a * t) • v, y + (b * t) • w)) (𝓝 0)
      (𝓝 (x, y)) := fun a b => by
    have : Continuous fun t : ℝ => (x + (a * t) • v, y + (b * t) • w) := by fun_prop
    simpa using this.tendsto 0
  have h5 := ((hl 1 1).eventually hN').and (((hl 1 0).eventually hN').and
    (((hl 0 1).eventually hN').and ((hl 0 0).eventually hN')))
  obtain ⟨t, ⟨e1, e2, e3, e4⟩, ht⟩ := ((h5.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have ht0 : t ≠ 0 := ht
  simp only [one_mul, zero_mul, zero_smul, add_zero, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul] at e1 e2 e3 e4
  have e5 : t * t * (Ω (L v) (L w)) = t * t * Ω v w := by linear_combination e1 - e2 - e3 + e4
  exact mul_left_cancel₀ (mul_ne_zero ht0 ht0) e5

end Sat11Top
end RationalBilliards
