/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.FourFlags
import RationalBilliards.Sec04_Walks.IsotropicPairing
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi

/-!
# Lemma 11.2: transversality in degree `d₀`

Abstract form of Lemma 11.2 of the paper ("Transversality in degree `d₀`", Section 11.2) and of
the linear algebra in its proof.  At an affine regular point `Z`, `V = 𝓑 = π⁻¹ B` is the relative
balanced space, `π : V → B` the projection onto the balanced absolute space (`dim B = 2n`,
symplectic), `K = ker π` (`dim K = r`), `d₀ = n + r`.  The essential span `𝒲_Z ⊂ ∧ⁿ V` of the
transported decaying planes `A(u_s, Z)⁻¹ N_{u_s Z}` is given by its annihilator `𝒜` (alternating
`n`-forms on `V`).

* `exists_lagrangian_sup_eq_top`: for `dim U ≥ n` there is a Lagrangian `L` with `L + U = B`
  (the isotropic pairing construction, `exists_isotropic_dual`).
* `detAlong`, `detAlong_ne_zero_iff`: the alternating form `Y ↦ det_C(pr_C Y)` is nonzero exactly
  on the `n`-frames spanning a complement of `P`; it encodes both "the volume wedge of `P`" and
  "failing to span `B` with `U₀` is linear on the volume wedge".
* `exists_shear_isCompl`: if `π N' + π P = B`, a shear `v ↦ v + f(π v)`, `f : B → K`, moves `N'`
  to a complement of `P` (the difference of the lifts on `π N' ∩ π P`, changed to an isomorphism
  onto `K / (P ∩ K)`).
* `rel_transversality`: **Lemma 11.2**: no `d₀`-plane fails to be complementary to the transported
  plane at almost every point of the horocycle, from the definition of `𝒲_Z` (essential span),
  its shear invariance ([EFW18]) and the fact that its absolute projection contains all
  Lagrangian volume lines.
-/

open Module Submodule MeasureTheory

namespace RationalBilliards

namespace RelDirections

section Helpers

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- two subspaces with trivial intersection and complementary dimensions are complements -/
theorem isCompl_of_disjoint_finrank {p q : Submodule ℝ V} (h : Disjoint p q)
    (hd : finrank ℝ p + finrank ℝ q = finrank ℝ V) : IsCompl p q := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq p q
  rw [h.eq_bot, finrank_bot, add_zero, hd] at e
  exact isCompl_iff.2 ⟨h, codisjoint_iff.2 (Submodule.eq_top_of_finrank_eq e)⟩

omit [FiniteDimensional ℝ V] in
/-- a complement of `a` inside `c ⊇ a` -/
theorem exists_compl_le (a c : Submodule ℝ V) (h : a ≤ c) :
    ∃ m : Submodule ℝ V, m ≤ c ∧ a ⊓ m = ⊥ ∧ a ⊔ m = c := by
  obtain ⟨m', hm'⟩ := a.exists_isCompl
  refine ⟨m' ⊓ c, inf_le_right, ?_, ?_⟩
  · exact eq_bot_iff.2 (le_trans (inf_le_inf_left a inf_le_left) hm'.disjoint.eq_bot.le)
  · rw [← sup_inf_assoc_of_le m' h, hm'.codisjoint.eq_top, top_inf_eq]

/-- every subspace is contained in a subspace of any larger dimension -/
theorem exists_le_finrank_eq (p : Submodule ℝ V) (k : ℕ) (h1 : finrank ℝ p ≤ k)
    (h2 : k ≤ finrank ℝ V) : ∃ W : Submodule ℝ V, p ≤ W ∧ finrank ℝ W = k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  induction j generalizing p with
  | zero => exact ⟨p, le_rfl, by simp⟩
  | succ j ih =>
    have hne : p ≠ ⊤ := by
      intro hp
      rw [hp, finrank_top] at h2
      omega
    obtain ⟨v, hv⟩ : ∃ v, v ∉ p := by
      by_contra hcon
      push Not at hcon
      exact hne (eq_top_iff.2 fun x _ => hcon x)
    have hf := Submodule.finrank_sup_span_singleton hv
    obtain ⟨W, hW, hWr⟩ := ih (p ⊔ span ℝ {v}) (by omega) (by omega)
    exact ⟨W, le_trans le_sup_left hW, by omega⟩

/-- the alternating form `Y ↦ det_C (pr_C Y)`, `pr_C` the projection onto `C` along `P` -/
noncomputable def detAlong (P C : Submodule ℝ V) (h : IsCompl C P) {n : ℕ}
    (hC : finrank ℝ C = n) : V [⋀^Fin n]→ₗ[ℝ] ℝ :=
  (Module.finBasisOfFinrankEq ℝ C hC).det.compLinearMap (C.projectionOnto P h)

/-- `det_C (pr_C Y) ≠ 0` exactly when the span of `Y` is a complement of `P` -/
theorem detAlong_ne_zero_iff (P C : Submodule ℝ V) (h : IsCompl C P) {n : ℕ}
    (hC : finrank ℝ C = n) (Y : Fin n → V) :
    detAlong P C h hC Y ≠ 0 ↔ IsCompl P (span ℝ (Set.range Y)) := by
  set b := Module.finBasisOfFinrankEq ℝ C hC
  set pr := C.projectionOnto P h
  have hdim : finrank ℝ C + finrank ℝ P = finrank ℝ V := Submodule.finrank_add_eq_of_isCompl h
  rw [detAlong, AlternatingMap.compLinearMap_apply]
  constructor
  · intro h0
    have hu : IsUnit (b.det (pr ∘ Y)) := isUnit_iff_ne_zero.2 h0
    obtain ⟨hli, _⟩ := (b.is_basis_iff_det).2 hu
    have hY : LinearIndependent ℝ Y := LinearIndependent.of_comp pr hli
    have hfin : finrank ℝ (span ℝ (Set.range Y)) = n := by
      rw [finrank_span_eq_card hY, Fintype.card_fin]
    refine isCompl_of_disjoint_finrank ?_ (by omega)
    rw [Submodule.disjoint_def]
    intro v hvP hvY
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hvY
    have h1 : pr (∑ i, c i • Y i) = 0 := (projectionOnto_apply_eq_zero_iff h).2 hvP
    simp only [map_sum, map_smul] at h1
    have hc := Fintype.linearIndependent_iff.1 hli c h1
    simp [hc]
  · intro hc
    have hfin : finrank ℝ (span ℝ (Set.range Y)) = n := by
      have := Submodule.finrank_add_eq_of_isCompl hc
      omega
    have hY : LinearIndependent ℝ Y :=
      linearIndependent_iff_card_eq_finrank_span.2 (by rw [Fintype.card_fin]; exact hfin.symm)
    have hli : LinearIndependent ℝ (pr ∘ Y) :=
      hY.map (by rw [ker_projectionOnto]; exact hc.disjoint.symm)
    have hsp := hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hC])
    exact ((b.is_basis_iff_det).1 ⟨hli, hsp⟩).ne_zero

end Helpers

section Lagrangian

variable {B : Type*} [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]

/-- **A Lagrangian completing a subspace of dimension at least `n`.**  In a symplectic space of
dimension `2n`, for every subspace `U` with `dim U ≥ n` there is a Lagrangian `L` with
`L + U = B`.  Paper (proof of Lemma 11.2): "apply the isotropic pairing construction … to
`U₀^{⊥_B}`, of dimension `n - r + b`, and extend the testing isotropic plane to a Lagrangian."
Here the testing plane is an `n`-dimensional subspace containing `U₀^{⊥}`, and the isotropic
pairing construction (`exists_isotropic_dual`) directly gives a Lagrangian. -/
theorem exists_lagrangian_sup_eq_top {ω : LinearMap.BilinForm ℝ B} (hω : ω.IsAlt)
    (hnd : ω.Nondegenerate) {n : ℕ} (hB : finrank ℝ B = 2 * n) (U : Submodule ℝ B)
    (hU : n ≤ finrank ℝ U) :
    ∃ L : Fin n → B, LinearIndependent ℝ L ∧ (∀ i j, ω (L i) (L j) = 0) ∧
      span ℝ (Set.range L) ⊔ U = ⊤ := by
  set Uo := ω.orthogonal U
  have hUo : finrank ℝ Uo = 2 * n - finrank ℝ U := by
    rw [LinearMap.BilinForm.finrank_orthogonal hnd, hB]
  obtain ⟨W, hUoW, hW⟩ := exists_le_finrank_eq Uo n (by omega) (by omega)
  obtain ⟨I, hI, hIiso, hIperf⟩ := exists_isotropic_dual hω hnd W (by omega)
  rw [hW] at hI
  set bI := Module.finBasisOfFinrankEq ℝ I hI
  refine ⟨fun i => (bI i : B), bI.linearIndependent.map' I.subtype (Submodule.ker_subtype _),
    fun i j => hIiso _ (bI i).2 _ (bI j).2, ?_⟩
  -- `I` is contained in the span of the frame
  have hIL : I ≤ span ℝ (Set.range fun i => (bI i : B)) := by
    intro y hy
    have h := bI.sum_repr ⟨y, hy⟩
    have h' : y = ∑ i, bI.repr ⟨y, hy⟩ i • (bI i : B) := by
      have := congrArg Subtype.val h
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    rw [h']
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  by_contra hne
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
    inferInstance
  have hφx : ∀ x ∈ span ℝ (Set.range fun i => (bI i : B)) ⊔ U, φ x = 0 := by
    intro x hx
    have : φ x ∈ (span ℝ (Set.range fun i => (bI i : B)) ⊔ U).map φ := ⟨x, hx, rfl⟩
    rw [hφ] at this
    exact this
  set v := (ω.toDual hnd).symm φ
  have hv : ∀ x, ω v x = φ x := fun x => LinearMap.BilinForm.apply_toDual_symm_apply φ x
  have hvUo : v ∈ Uo := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    rw [← hω.neg_eq, hv, hφx u ((le_sup_right : U ≤ span ℝ _ ⊔ U) hu), neg_zero]
  have hv0 : v = 0 := hIperf v (hUoW hvUo) fun y hy => by
    rw [hv]
    exact hφx y (le_sup_left (b := U) (hIL hy))
  apply hφ0
  ext x
  rw [← hv, hv0, LinearMap.map_zero₂, LinearMap.zero_apply]

end Lagrangian

section Shear

variable {V B : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]

/-- the relative shear `v ↦ v + f(π v)` -/
def shear (π : V →ₗ[ℝ] B) (f : B →ₗ[ℝ] V) : V →ₗ[ℝ] V := LinearMap.id + f ∘ₗ π

omit [FiniteDimensional ℝ B] in
/-- **The shear step of Lemma 11.2.**  `π : V → B` is the projection of `𝓑 = π⁻¹ B` to the
balanced absolute space (`dim B = 2n`, kernel `K` of dimension `r`), `P` a `d₀`-plane
(`d₀ = n + r`), and `Ψ` an `n`-frame projecting injectively to a plane `π N'` with
`π N' + π P = B`.  Then some shear `v ↦ v + f(π v)`, `f : B → K`, moves `N' = span Ψ` to a
complement of `P`.  Paper: "On this last intersection take the difference of the lifts in `N'`
and `P`, modulo `P ∩ K`.  By a shear `B → K` … one can change this map to any isomorphism onto
`K/(P ∩ K)`, since the dimensions agree.  The resulting sheared `N'` meets `P` trivially." -/
theorem exists_shear_isCompl (π : V →ₗ[ℝ] B) (hπ : LinearMap.range π = ⊤) {n r : ℕ}
    (hB : finrank ℝ B = 2 * n) (hK : finrank ℝ (LinearMap.ker π) = r)
    (P : Submodule ℝ V) (hP : finrank ℝ P = n + r)
    (Ψ : Fin n → V) (hΨ : LinearIndependent ℝ (π ∘ Ψ))
    (hspan : span ℝ (Set.range (π ∘ Ψ)) ⊔ P.map π = ⊤) :
    ∃ f : B →ₗ[ℝ] V, π ∘ₗ f = 0 ∧ IsCompl P (span ℝ (Set.range (shear π f ∘ Ψ))) := by
  classical
  set K := LinearMap.ker π with hKdef
  set N := span ℝ (Set.range Ψ) with hNdef
  have hΨli : LinearIndependent ℝ Ψ := LinearIndependent.of_comp π hΨ
  have hN : finrank ℝ N = n := by rw [finrank_span_eq_card hΨli, Fintype.card_fin]
  have hV : finrank ℝ V = 2 * n + r := by
    have := LinearMap.finrank_range_add_finrank_ker π
    rw [hπ, finrank_top, hB, hK] at this
    omega
  have hNmap : N.map π = span ℝ (Set.range (π ∘ Ψ)) := by
    rw [hNdef, Submodule.map_span, ← Set.range_comp]
  -- `N` meets the kernel trivially
  have hNK : Disjoint N K := by
    rw [Submodule.disjoint_def]
    intro v hvN hvK
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hvN
    have h1 : π (∑ i, c i • Ψ i) = 0 := hvK
    simp only [map_sum, map_smul] at h1
    have hc := Fintype.linearIndependent_iff.1 hΨ c h1
    simp [hc]
  have hKmap : K.map π = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  -- `N + P + K = V`
  have htop : N ⊔ (P ⊔ K) = ⊤ := by
    have h1 : (N ⊔ (P ⊔ K)).map π = ⊤ := by
      rw [Submodule.map_sup, Submodule.map_sup, hNmap, hKmap, sup_bot_eq, hspan]
    have h2 := Submodule.comap_map_eq π (N ⊔ (P ⊔ K))
    rw [h1, Submodule.comap_top] at h2
    rw [h2, sup_assoc, sup_assoc, sup_idem]
  -- a complement `T` of `P ∩ K` in `K`
  obtain ⟨T, hTK, hPKT, hPKTs⟩ := exists_compl_le (P ⊓ K) K inf_le_right
  have hPT : P ⊓ T = ⊥ := by
    rw [← hPKT, inf_assoc, inf_eq_right.2 hTK]
  have hPTs : P ⊔ T = P ⊔ K := by
    refine le_antisymm (sup_le_sup_left hTK _) (sup_le le_sup_left ?_)
    rw [← hPKTs]
    exact sup_le (le_trans inf_le_left le_sup_left) le_sup_right
  -- the intersection `X = N ∩ π⁻¹(π P)` has the dimension of `T`
  set X := N ⊓ (P ⊔ K) with hXdef
  have hX : finrank ℝ X = finrank ℝ T := by
    have e1 := Submodule.finrank_sup_add_finrank_inf_eq N (P ⊔ K)
    have e2 := Submodule.finrank_sup_add_finrank_inf_eq P K
    have e3 := Submodule.finrank_sup_add_finrank_inf_eq (P ⊓ K) T
    rw [htop, finrank_top] at e1
    rw [hPKTs, hPKT, finrank_bot] at e3
    rw [hN] at e1
    rw [hP, hK] at e2
    rw [hK] at e3
    rw [hV] at e1
    change finrank ℝ (N ⊓ (P ⊔ K) : Submodule ℝ V) = _
    omega
  let φ : X ≃ₗ[ℝ] T := LinearEquiv.ofFinrankEq X T hX
  -- the projection onto `T` along `P ⊕ C`, `C` a complement of `P + K`
  obtain ⟨C, hC⟩ := (P ⊔ K).exists_isCompl
  have hTPC : IsCompl T (P ⊔ C) := by
    refine isCompl_iff.2 ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro t htT htPC
      obtain ⟨p, hp, c, hc, rfl⟩ := Submodule.mem_sup.1 htPC
      have hcPK : c ∈ P ⊔ K := by
        have : c = (p + c) - p := by abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.mem_sup_right (hTK htT))
          (Submodule.mem_sup_left hp)
      have hc0 : c = 0 := (Submodule.disjoint_def.1 hC.disjoint) c hcPK hc
      rw [hc0, add_zero] at htT ⊢
      exact (Submodule.disjoint_def.1 (disjoint_iff.2 hPT)) p hp htT
    · rw [codisjoint_iff, ← sup_assoc, sup_comm T P, hPTs, hC.codisjoint.eq_top]
  let prT : V →ₗ[ℝ] T := T.projectionOnto (P ⊔ C) hTPC
  have hprT : ∀ v ∈ P ⊔ T, v - (prT v : V) ∈ P := by
    intro v hv
    obtain ⟨p, hp, t, ht, rfl⟩ := Submodule.mem_sup.1 hv
    have h1 : prT p = 0 :=
      (projectionOnto_apply_eq_zero_iff hTPC).2 (Submodule.mem_sup_left hp)
    have h2 : prT t = ⟨t, ht⟩ := projectionOnto_apply_of_mem_left hTPC ht
    rw [map_add, h1, h2, zero_add]
    simpa using hp
  -- the correction on `X`
  let h : X →ₗ[ℝ] V := T.subtype ∘ₗ (φ.toLinearMap - prT ∘ₗ X.subtype)
  have hhK : ∀ x, h x ∈ K := fun x => hTK (by
    simp only [h, LinearMap.comp_apply, Submodule.subtype_apply]
    exact Submodule.coe_mem _)
  -- a left inverse of `π` on `X`
  have hinj : LinearMap.ker (π ∘ₗ X.subtype) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hx' : (x : V) ∈ K := hx
    have h0 := (Submodule.disjoint_def.1 hNK) x (inf_le_left (b := P ⊔ K) x.2) hx'
    rw [Submodule.mem_bot]
    exact Subtype.ext h0
  obtain ⟨lam, hlam⟩ := (π ∘ₗ X.subtype).exists_leftInverse_of_injective hinj
  have hlam' : ∀ x : X, lam (π x) = x := fun x => by
    have := LinearMap.congr_fun hlam x
    simpa using this
  have hπf : π ∘ₗ (h ∘ₗ lam) = 0 := by
    ext b
    exact hhK (lam b)
  refine ⟨h ∘ₗ lam, hπf, ?_⟩
  set S := shear π (h ∘ₗ lam) with hS
  have hπS : ∀ v, π (S v) = π v := by
    intro v
    have := LinearMap.congr_fun hπf (π v)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
    simp [hS, shear, this]
  have hSinj : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    have hv' : S v = 0 := hv
    have hπv : π v = 0 := by rw [← hπS, hv', map_zero]
    have : S v = v := by simp [hS, shear, hπv]
    rw [Submodule.mem_bot, ← this, hv']
  have hspan_eq : span ℝ (Set.range (S ∘ Ψ)) = N.map S := by
    rw [hNdef, Submodule.map_span, Set.range_comp]
  rw [hspan_eq]
  refine isCompl_of_disjoint_finrank ?_ ?_
  · rw [Submodule.disjoint_def]
    rintro _ hwP ⟨v, hvN, rfl⟩
    have hvPK : v ∈ P ⊔ K := by
      have h1 : π (S v) ∈ P.map π := ⟨S v, hwP, rfl⟩
      rw [hπS] at h1
      have h2 : v ∈ (P.map π).comap π := h1
      rw [Submodule.comap_map_eq] at h2
      exact h2
    have hvX : v ∈ X := ⟨hvN, hvPK⟩
    have hSv : S v = v + h ⟨v, hvX⟩ := by
      have := hlam' ⟨v, hvX⟩
      simp only [hS, shear, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply]
      rw [this]
    have hSv' : S v = (v - (prT v : V)) + (φ ⟨v, hvX⟩ : V) := by
      rw [hSv]
      simp only [h, LinearMap.comp_apply, LinearMap.sub_apply, Submodule.subtype_apply,
        LinearEquiv.coe_toLinearMap, Submodule.coe_sub]
      abel
    have hp := hprT v (by rw [hPTs]; exact hvPK)
    have hφP : (φ ⟨v, hvX⟩ : V) ∈ P := by
      have : (φ ⟨v, hvX⟩ : V) = S v - (v - (prT v : V)) := by rw [hSv']; abel
      rw [this]
      exact Submodule.sub_mem _ hwP hp
    have hφ0 : (φ ⟨v, hvX⟩ : V) = 0 :=
      (Submodule.disjoint_def.1 (disjoint_iff.2 hPT)) _ hφP (Submodule.coe_mem _)
    have hx0 : (⟨v, hvX⟩ : X) = 0 := by
      have : φ ⟨v, hvX⟩ = 0 := Subtype.ext hφ0
      exact (LinearEquiv.map_eq_zero_iff φ).1 this
    have hv0 : v = 0 := congrArg Subtype.val hx0
    rw [hv0, map_zero]
  · have hmap : finrank ℝ (N.map S) = n := by
      rw [← hN]
      exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective S hSinj N).symm
    omega

end Shear

section Main

variable {V B : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]

/-- **Lemma 11.2 (transversality in degree `d₀`), main assertion, at one affine center.**

Data (the fibre at one affine regular point `Z`): `V = 𝓑 = π⁻¹ B` with the projection
`π : V → B` onto the balanced absolute space (`dim B = 2n`, symplectic form `ω`), kernel `K` of
dimension `r`; the transported decaying planes `Ψ s = A(u_s, Z)⁻¹ N_{u_s Z}` (as `n`-frames)
along the horocycle, `s` distributed by `μ`; and the essential span `𝒲_Z ⊂ ∧ⁿ V`, given by its
annihilator `𝒜` (the alternating `n`-forms, i.e. linear forms on `∧ⁿ V`, vanishing on `𝒲_Z`).

Hypotheses:
* `hgen` (D): "the smallest subspace containing the lines for almost every `g`" — the lines are in
  `𝒲_Z`: for almost every `s`, every form of `𝒜` vanishes at `Ψ s`.
* `hmin` (D): same sentence, minimality: a form vanishing on almost every line vanishes on `𝒲_Z`.
  (Reduction from Haar measure to the horocycle: "The same span is obtained for `g = u_s`", Remark
  11.3.)
* `hshear` (G, [EFW18, Def. 2.2, Thm 1.2(1)]): "its stabilizer contains every shear
  `v ↦ v + f(π v)`, `f : B_Z → K`. … Stabilizing the determinant line preserves `𝒲_Z`", in
  annihilator form.
* `hlag` (first paragraph of the proof; Lemma 4.1's determinant-line argument and the hull): "The
  absolute projection of the essential span contains the volume lines of all Lagrangians", in
  annihilator form: an alternating form `β` on `B` with `β ∘ π` vanishing on `𝒲_Z` vanishes on
  every Lagrangian frame. (`hlag_of_frameDense` derives it from the Zariski density of the
  projected planes, Lemma 4.1.)

Conclusion: no `d₀`-plane `P ⊂ 𝓑` (`d₀ = n + r`) fails to be complementary to the transported
plane `Ψ s` for almost every `s`, i.e. no nonzero simple `d₀`-wedge lies in the common lower
space along the horocycle (the lower space at `u_s Z` consists of the wedges whose product with
the volume line of `N` vanishes, first assertion of the lemma, an Oseledets input). -/
theorem rel_transversality {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (π : V →ₗ[ℝ] B) (hπ : LinearMap.range π = ⊤) {n r : ℕ} (hB : finrank ℝ B = 2 * n)
    (hK : finrank ℝ (LinearMap.ker π) = r) {ω : LinearMap.BilinForm ℝ B} (hω : ω.IsAlt)
    (hnd : ω.Nondegenerate) (Ψ : S → Fin n → V) (𝒜 : Set (V [⋀^Fin n]→ₗ[ℝ] ℝ))
    (hgen : ∀ᵐ s ∂μ, ∀ a ∈ 𝒜, a (Ψ s) = 0)
    (hmin : ∀ a : V [⋀^Fin n]→ₗ[ℝ] ℝ, (∀ᵐ s ∂μ, a (Ψ s) = 0) → a ∈ 𝒜)
    (hshear : ∀ a ∈ 𝒜, ∀ f : B →ₗ[ℝ] V, π ∘ₗ f = 0 → a.compLinearMap (shear π f) ∈ 𝒜)
    (hlag : ∀ β : B [⋀^Fin n]→ₗ[ℝ] ℝ, β.compLinearMap π ∈ 𝒜 → ∀ L : Fin n → B,
      LinearIndependent ℝ L → (∀ i j, ω (L i) (L j) = 0) → β L = 0)
    (P : Submodule ℝ V) (hP : finrank ℝ P = n + r) :
    ¬ ∀ᵐ s ∂μ, ¬ IsCompl P (span ℝ (Set.range (Ψ s))) := by
  intro hbad
  have hV : finrank ℝ V = 2 * n + r := by
    have := LinearMap.finrank_range_add_finrank_ker π
    rw [hπ, finrank_top, hB, hK] at this
    omega
  -- the test form `ω_P = det_C ∘ pr_C`: nonzero exactly on complements of `P`
  obtain ⟨C, hC⟩ := P.exists_isCompl
  have hCn : finrank ℝ C = n := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    omega
  set ωP := detAlong P C hC.symm hCn
  have hωP : ωP ∈ 𝒜 := by
    refine hmin ωP ?_
    filter_upwards [hbad] with s hs
    by_contra h0
    exact hs ((detAlong_ne_zero_iff P C hC.symm hCn (Ψ s)).1 h0)
  -- a Lagrangian `L` with `L + π P = B`
  set U := P.map π
  have hU : n ≤ finrank ℝ U := by
    have e := LinearMap.finrank_range_add_finrank_ker (π.domRestrict P)
    have e1 : LinearMap.range (π.domRestrict P) = U := by
      rw [LinearMap.range_domRestrict]
    have e2 : finrank ℝ (LinearMap.ker (π.domRestrict P)) ≤ r := by
      rw [← hK, ← Submodule.finrank_map_subtype_eq]
      refine Submodule.finrank_mono ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    rw [e1, hP] at e
    omega
  obtain ⟨L, hLli, hLiso, hLU⟩ := exists_lagrangian_sup_eq_top hω hnd hB U hU
  -- the form `β`: nonzero on `L`, and only on planes spanning `B` together with `π P`
  set Lsp := span ℝ (Set.range L)
  have hLn : finrank ℝ Lsp = n := by rw [finrank_span_eq_card hLli, Fintype.card_fin]
  obtain ⟨M, hMU, hM1, hM2⟩ := exists_compl_le (Lsp ⊓ U) U inf_le_right
  have hLM : IsCompl Lsp M := by
    refine isCompl_iff.2 ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
    · rw [← hM1, inf_assoc, inf_eq_right.2 hMU]
    · rw [← hLU, ← hM2, ← sup_assoc, sup_eq_left.2 (inf_le_left : Lsp ⊓ U ≤ Lsp)]
  set β := detAlong M Lsp hLM hLn
  have hβL : β L ≠ 0 := (detAlong_ne_zero_iff M Lsp hLM hLn L).2 hLM.symm
  have hne : ¬ ∀ᵐ s ∂μ, (β.compLinearMap π) (Ψ s) = 0 :=
    fun h => hβL (hlag β (hmin _ h) L hLli hLiso)
  -- a generating plane in `𝒲_Z` with `π N' + π P = B`
  obtain ⟨s, hs1, hs2⟩ : ∃ s, (β.compLinearMap π) (Ψ s) ≠ 0 ∧ ∀ a ∈ 𝒜, a (Ψ s) = 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    filter_upwards [hgen] with s hs
    by_contra h0
    obtain ⟨a, ha, ha0⟩ := hcon s h0
    exact ha0 (hs a ha)
  rw [AlternatingMap.compLinearMap_apply] at hs1
  have hc := (detAlong_ne_zero_iff M Lsp hLM hLn (π ∘ Ψ s)).1 hs1
  have hli : LinearIndependent ℝ (π ∘ Ψ s) := by
    have hfin : finrank ℝ (span ℝ (Set.range (π ∘ Ψ s))) = n := by
      have e1 := Submodule.finrank_add_eq_of_isCompl hc
      have e2 := Submodule.finrank_add_eq_of_isCompl hLM
      omega
    exact linearIndependent_iff_card_eq_finrank_span.2 (by rw [Fintype.card_fin]; exact hfin.symm)
  have hsp : span ℝ (Set.range (π ∘ Ψ s)) ⊔ U = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← hc.codisjoint.eq_top, sup_comm]
    exact sup_le_sup_left hMU _
  -- shear it to a complement of `P`; the sheared plane is still in `𝒲_Z`
  obtain ⟨f, hf, hcompl⟩ := exists_shear_isCompl π hπ hB hK P hP (Ψ s) hli hsp
  have h0 := hs2 _ (hshear ωP hωP f hf)
  rw [AlternatingMap.compLinearMap_apply] at h0
  exact (detAlong_ne_zero_iff P C hC.symm hCn _).2 hcompl h0

end Main

section Bridge

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {N n : ℕ}

/-- an alternating form is multiplied by the determinant under a change of frame:
`β(X g) = det g · β(X)` -/
theorem alt_map_mul_matrix (β : (Fin N → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ) (X : Fin n → Fin N → ℝ)
    (g : Matrix (Fin n) (Fin n) ℝ) :
    β (fun k => ∑ l, g l k • X l) = g.det * β X := by
  set Lc : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ) := (Matrix.of fun i l => X l i).mulVecLin with hLc
  have hL : ∀ c : Fin n → ℝ, Lc c = ∑ l, c l • X l := by
    intro c
    funext i
    simp [hLc, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  set φ := β.compLinearMap Lc
  obtain ⟨cols, hcols⟩ : ∃ cols : Fin n → Fin n → ℝ, ∀ k l, cols k l = g l k :=
    ⟨fun k l => g l k, fun _ _ => rfl⟩
  have h := AlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin n)) φ
  have h1 := congrArg (fun f : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ => f cols) h
  rw [smul_apply, Pi.basisFun_det] at h1
  have e1 : φ cols = β (fun k => ∑ l, g l k • X l) := by
    simp only [φ, AlternatingMap.compLinearMap_apply, hL, hcols]
  have e2 : φ (Pi.basisFun ℝ (Fin n)) = β X := by
    simp only [φ, AlternatingMap.compLinearMap_apply, hL, Pi.basisFun_apply]
    congr 1
    funext k
    simp [Pi.single_apply]
  have e3 : Matrix.detRowAlternating cols = g.det := by
    change (Matrix.of cols).det = g.det
    have : Matrix.of cols = g.transpose := by
      ext k l
      simp [hcols]
    rw [this, Matrix.det_transpose]
  rw [e1, e2, e3, smul_eq_mul] at h1
  rw [h1, mul_comm]

/-- the columns of a frame indexed by `Fin 0 ⊕ Fin n` -/
def frameCols (Φ : Matrix (Fin N) (Fin 0 ⊕ Fin n) ℝ) : Fin n → Fin N → ℝ :=
  fun k i => Φ i (Sum.inr k)

/-- the frame with given columns -/
def frameOf (X : Fin n → Fin N → ℝ) : Matrix (Fin N) (Fin 0 ⊕ Fin n) ℝ :=
  Matrix.of fun i j => Sum.elim (fun e => Fin.elim0 e) (fun k => X k i) j

/-- the polynomial in the entries of a frame given by an alternating form on its columns -/
noncomputable def altPoly (β : (Fin N → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ) :
    MvPolynomial (Fin N × (Fin 0 ⊕ Fin n)) ℝ :=
  ∑ r : Fin n → Fin N, MvPolynomial.C (β fun k => Pi.single (r k) 1) *
    ∏ k, MvPolynomial.X (r k, Sum.inr k)

theorem frameEval_altPoly (β : (Fin N → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ)
    (Φ : Matrix (Fin N) (Fin 0 ⊕ Fin n) ℝ) : frameEval Φ (altPoly β) = β (frameCols Φ) := by
  classical
  have hcol : frameCols Φ = fun k => ∑ i, Φ i (Sum.inr k) • (Pi.single i (1 : ℝ)) := by
    funext k j
    simp [frameCols, Finset.sum_apply, Pi.single_apply]
  rw [hcol]
  have h := β.toMultilinearMap.map_sum (fun k i => Φ i (Sum.inr k) • (Pi.single i (1 : ℝ)))
  simp only [AlternatingMap.coe_multilinearMap] at h
  rw [h]
  unfold frameEval altPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h2 := β.toMultilinearMap.map_smul_univ (fun k => Φ (r k) (Sum.inr k))
    (fun k => (Pi.single (r k) (1 : ℝ)))
  simp only [AlternatingMap.coe_multilinearMap] at h2
  rw [h2, map_mul, MvPolynomial.eval_C, map_prod, smul_eq_mul, mul_comm]
  simp [MvPolynomial.eval_X]

/-- the columns of `Φ · frameChange gh x gl` are those of `Φ` mixed by `gl` -/
theorem frameCols_mul_frameChange (Φ : Matrix (Fin N) (Fin 0 ⊕ Fin n) ℝ)
    (gh : Matrix (Fin 0) (Fin 0) ℝ) (x : Matrix (Fin 0) (Fin n) ℝ)
    (gl : Matrix (Fin n) (Fin n) ℝ) :
    frameCols (Φ * frameChange gh x gl) = fun k => ∑ l, gl l k • frameCols Φ l := by
  funext k i
  simp [frameCols, frameChange, Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_apply,
    mul_comm]

/-- **The absolute projection of the essential span contains all Lagrangian volume lines**
(the hypothesis `hlag` of `rel_transversality`), from the Zariski density of the projected
decaying planes.  Paper (proof of Lemma 11.2): "The absolute projection of the essential span
contains the volume lines of all Lagrangians.  (This follows also by forming the essential span
of the projected lines directly.)"; Remark 11.3: "Formation of the span commutes with projection.
Indeed, the annihilator of its image consists of exactly the linear forms whose pullbacks kill
the generating lines almost everywhere."

Hypotheses: `hgen` (D) as in `rel_transversality`; `hdense` (Lemma 4.1 / Lemma 3.4, density part,
for the balanced absolute cocycle and the projected decaying Lagrangians `π N`, which are
equivariant under the lower triangular group): the frames `π Ψ s` are Zariski dense among isotropic
frames of `B = ℝ^N` with symplectic matrix `J`. -/
theorem hlag_of_frameDense (J : Matrix (Fin N) (Fin N) ℝ) {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (π : V →ₗ[ℝ] (Fin N → ℝ)) (Ψ : S → Fin n → V)
    (𝒜 : Set (V [⋀^Fin n]→ₗ[ℝ] ℝ)) (hgen : ∀ᵐ s ∂μ, ∀ a ∈ 𝒜, a (Ψ s) = 0)
    (hdense : FrameDense J μ (fun s => frameOf (fun k => π (Ψ s k)))) :
    ∀ β : (Fin N → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ, β.compLinearMap π ∈ 𝒜 → ∀ L : Fin n → (Fin N → ℝ),
      LinearIndependent ℝ L → (∀ i j, Matrix.toBilin' J (L i) (L j) = 0) → β L = 0 := by
  intro β hβ L hL hiso
  have hcolsOf : ∀ X : Fin n → Fin N → ℝ, frameCols (frameOf X) = X := fun X => rfl
  -- the isotropic frame of `L`
  have hLiso : Isotropic J (frameOf L) := by
    unfold Isotropic
    ext a b
    rcases a with a | a
    · exact Fin.elim0 a
    rcases b with b | b
    · exact Fin.elim0 b
    have h := hiso a b
    rw [Matrix.toBilin'_apply'] at h
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum] at h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, frameOf, Matrix.of_apply, Sum.elim_inr,
      Matrix.zero_apply, Finset.sum_mul]
    rw [← h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hLinj : Function.Injective (frameOf L).mulVec := by
    intro c c' hcc
    have hsum : ∀ c : Fin 0 ⊕ Fin n → ℝ, (frameOf L).mulVec c = ∑ k, c (Sum.inr k) • L k := by
      intro c
      funext i
      simp [frameOf, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_apply,
        mul_comm]
    rw [hsum, hsum] at hcc
    have h0 : ∑ k, (c (Sum.inr k) - c' (Sum.inr k)) • L k = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hcc, sub_self]
    have hk := Fintype.linearIndependent_iff.1 hL _ h0
    funext j
    rcases j with j | j
    · exact Fin.elim0 j
    · exact sub_eq_zero.1 (hk j)
  have h := hdense (altPoly β) ?_ (frameOf L) hLiso hLinj
  · rw [frameEval_altPoly, hcolsOf] at h
    exact h
  · filter_upwards [hgen] with s hs gh x gl _ hgl
    rw [frameEval_altPoly, frameCols_mul_frameChange, hcolsOf, alt_map_mul_matrix]
    have := hs _ hβ
    rw [AlternatingMap.compLinearMap_apply] at this
    rw [this, mul_zero]

/-- **Lemma 11.2 (transversality in degree `d₀`), main assertion, assembled.** As
`rel_transversality`, with the balanced absolute space `B = ℝ^{2n}` carrying a nondegenerate
antisymmetric matrix `J`, and the hypothesis `hlag` replaced by the Zariski density `hdense` of the
projected decaying Lagrangians (Lemma 4.1 density part), through `hlag_of_frameDense`. For every
`d₀`-plane `P ⊂ 𝓑` (`d₀ = n + r`), `P` is complementary to the transported plane `Ψ s` for a set of
`s` of positive measure. -/
theorem rel_transversality_of_frameDense {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {S : Type*} [MeasurableSpace S] (μ : Measure S) {n r : ℕ}
    (J : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hJ : J.transpose = -J) (hJdet : IsUnit J.det)
    (π : V →ₗ[ℝ] (Fin (2 * n) → ℝ)) (hπ : LinearMap.range π = ⊤)
    (hK : finrank ℝ (LinearMap.ker π) = r)
    (Ψ : S → Fin n → V) (𝒜 : Set (V [⋀^Fin n]→ₗ[ℝ] ℝ))
    (hgen : ∀ᵐ s ∂μ, ∀ a ∈ 𝒜, a (Ψ s) = 0)
    (hmin : ∀ a : V [⋀^Fin n]→ₗ[ℝ] ℝ, (∀ᵐ s ∂μ, a (Ψ s) = 0) → a ∈ 𝒜)
    (hshear : ∀ a ∈ 𝒜, ∀ f : (Fin (2 * n) → ℝ) →ₗ[ℝ] V, π ∘ₗ f = 0 →
      a.compLinearMap (shear π f) ∈ 𝒜)
    (hdense : FrameDense J μ (fun s => frameOf (fun k => π (Ψ s k))))
    (P : Submodule ℝ V) (hP : finrank ℝ P = n + r) :
    ¬ ∀ᵐ s ∂μ, ¬ IsCompl P (span ℝ (Set.range (Ψ s))) :=
  rel_transversality μ π hπ (by simp) hK (isAlt_toBilin'_of_transpose_eq_neg hJ)
    (LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' J hJdet.ne_zero) Ψ 𝒜 hgen hmin
    hshear (hlag_of_frameDense J μ π Ψ 𝒜 hgen hdense) P hP

end Bridge

end RelDirections

end RationalBilliards
