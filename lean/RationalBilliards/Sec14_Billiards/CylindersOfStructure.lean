/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.Geodesics

/-!
# The cylinders of a translation structure

"A *cylinder* is a maximal open band of parallel regular closed geodesics missing `Σ`, it is counted
once, without orientation, by its primitive circumference" (tex 5285–5287).

* `ClosedGeo α`: a closed geodesic off the marked points, run once in the time one (primitive); its
  velocity `c` is the primitive core vector;
* `ClosedGeo.exists_near`: the parallel translates of a closed geodesic by small vectors are in its
  cylinder;
* `GeoEquiv`, `GeoEquiv.cylEquiv`: a homeomorphism that carries geodesics to geodesics, with the
  linear part `L`, carries cylinders to cylinders, and the core vectors by `± L`.
-/

open Set Filter Topology Dynamics Metric Function
open scoped Manifold Dynamics

namespace RationalBilliards
namespace Sat18

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) **a primitive closed geodesic** off the marked points, run once in the time one -/
structure ClosedGeo (α : TranslationStructure S₀ p₀ κ) where
  /-- the path -/
  γ : ℝ → S₀
  /-- the velocity: the primitive core vector -/
  c : ℂ
  ne : c ≠ 0
  geo : IsGeo α γ c
  least : IsLeast {T : ℝ | 0 < T ∧ Periodic γ T} 1

variable {α : TranslationStructure S₀ p₀ κ}

namespace ClosedGeo

lemma ext' {q q' : ClosedGeo α} (h : q.γ = q'.γ) (h' : q.c = q'.c) : q = q' := by
  cases q; cases q'; dsimp only at h h'; subst h h'; rfl

lemma per (q : ClosedGeo α) : Periodic q.γ 1 := q.least.1.2

lemma isCompact_range (q : ClosedGeo α) : IsCompact (range q.γ) :=
  q.per.compact_of_continuous one_ne_zero q.geo.continuous

omit [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] bc
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- the periods are the same, so the shifted path is primitive -/
lemma least_of_iff {γ γ' : ℝ → S₀} (h : IsLeast {T : ℝ | 0 < T ∧ Periodic γ T} 1)
    (hh : ∀ T, Periodic γ' T ↔ Periodic γ T) : IsLeast {T : ℝ | 0 < T ∧ Periodic γ' T} 1 := by
  have : {T : ℝ | 0 < T ∧ Periodic γ' T} = {T : ℝ | 0 < T ∧ Periodic γ T} := by
    ext T; simp only [mem_ofPred_eq, hh]
  rw [this]; exact h

/-- (D) the geodesic with another starting point -/
def shift (q : ClosedGeo α) (a : ℝ) : ClosedGeo α where
  γ t := q.γ (t + a)
  c := q.c
  ne := q.ne
  geo := by simpa using q.geo.affine 1 a
  least := least_of_iff q.least fun T =>
    ⟨fun h t => by have := h (t - a); dsimp only at this; rwa [sub_add_cancel, add_right_comm,
      sub_add_cancel] at this, fun h t => by dsimp only; rw [add_right_comm, h]⟩

/-- (D) the reversed geodesic -/
def rev (q : ClosedGeo α) : ClosedGeo α where
  γ t := q.γ (-t)
  c := -q.c
  ne := neg_ne_zero.2 q.ne
  geo := by simpa using q.geo.affine (-1) 0
  least := least_of_iff q.least fun T =>
    ⟨fun h t => by
      have := h (-(t + T))
      dsimp only at this
      rw [neg_neg, show -(-(t + T) + T) = t by ring] at this
      exact this.symm,
      fun h t => by dsimp only; have := h (-(t + T)); rw [← this]; congr 1; ring⟩

end ClosedGeo

/-- (D) a band: a deformation through primitive closed geodesics with the same vector -/
def BandStep (q q' : ClosedGeo α) : Prop :=
  q'.c = q.c ∧ ∃ F : ℝ × ℝ → S₀, ContinuousOn F (Icc 0 1 ×ˢ univ) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∃ b : ClosedGeo α, b.c = q.c ∧ ∀ t, b.γ t = F (s, t)) ∧
    (∀ t, q.γ t = F (0, t)) ∧ ∀ t, q'.γ t = F (1, t)

/-- (D) the generating relation of cylinders: bands and reversal -/
def CylStep (q q' : ClosedGeo α) : Prop := BandStep q q' ∨ q' = q.rev

variable (α) in
/-- (D) **the cylinders of a translation structure**: maximal bands of parallel closed regular
geodesics, without orientation (tex 5285–5287) -/
def Cyl : Type := Quot (CylStep (α := α))

/-- (D) the cylinder of a closed geodesic -/
def cyl (q : ClosedGeo α) : Cyl α := Quot.mk _ q

lemma cyl_surjective : Surjective (cyl (α := α)) := Quot.mk_surjective

lemma cyl_rev (q : ClosedGeo α) : cyl q.rev = cyl q :=
  (Quot.sound (r := CylStep) (Or.inr rfl : CylStep q q.rev)).symm

lemma cyl_eq_of_band {q q' : ClosedGeo α} (h : BandStep q q') : cyl q = cyl q' :=
  Quot.sound (Or.inl h)

lemma cyl_shift (q : ClosedGeo α) (a : ℝ) : cyl (q.shift a) = cyl q := by
  have h : BandStep q (q.shift a) := by
    refine ⟨rfl, fun p => q.γ (p.2 + p.1 * a), ?_, fun s _ => ⟨q.shift (s * a), rfl, fun t => rfl⟩,
      fun t => ?_, fun t => ?_⟩
    · exact (q.geo.continuous.comp (by fun_prop)).continuousOn
    · simp
    · simp [ClosedGeo.shift]
  exact (cyl_eq_of_band h).symm

/-- the core vector is determined up to sign -/
lemma vec_of_cyl_eq {q q' : ClosedGeo α} (h : cyl q = cyl q') : q'.c = q.c ∨ q'.c = -q.c := by
  have h1 := Quot.eqvGen_exact h
  clear h
  induction h1 with
  | rel q q' h =>
    rcases h with h | h
    · exact Or.inl h.1
    · exact Or.inr (by rw [h]; rfl)
  | refl q => exact Or.inl rfl
  | symm q q' _ ih =>
    rcases ih with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])
  | trans q q' q'' _ _ ih ih' =>
    rcases ih with h | h <;> rcases ih' with h' | h' <;> rw [h', h] <;> simp

/-- (D) a primitive core vector of a cylinder ("let `v_𝒞` be either primitive core vector") -/
noncomputable def cvec (C : Cyl α) : ℂ := (Quot.out C).c

lemma cvec_cyl (q : ClosedGeo α) : cvec (cyl q) = q.c ∨ cvec (cyl q) = -q.c :=
  vec_of_cyl_eq (q := q) (q' := Quot.out (cyl q)) (Quot.out_eq (cyl q)).symm

lemma norm_cvec_cyl (q : ClosedGeo α) : ‖cvec (cyl q)‖ = ‖q.c‖ := by
  rcases cvec_cyl q with h | h <;> rw [h]
  exact norm_neg _

/-! ### Closed geodesics lie in cylinders -/

/-- (D) a closed geodesic, run once -/
noncomputable def ClosedGeo.ofLeast {γ : ℝ → S₀} {c : ℂ} (h : IsGeo α γ c) (hc : c ≠ 0) {T₀ : ℝ}
    (hT : IsLeast {T : ℝ | 0 < T ∧ Periodic γ T} T₀) : ClosedGeo α where
  γ t := γ (T₀ * t)
  c := T₀ * c
  ne := mul_ne_zero (by exact_mod_cast hT.1.1.ne') hc
  geo := by simpa using h.affine T₀ 0
  least := by
    have h0 : 0 < T₀ := hT.1.1
    refine ⟨⟨one_pos, fun t => by dsimp only; rw [mul_add, mul_one, hT.1.2]⟩, fun T ⟨a1, a2⟩ => ?_⟩
    have h1 : T₀ ≤ T₀ * T := hT.2 ⟨mul_pos h0 a1, fun t => by
      have := a2 (t / T₀)
      dsimp only at this
      rwa [mul_add, mul_div_cancel₀ _ h0.ne'] at this⟩
    exact (le_mul_iff_one_le_right h0).1 h1

/-- **parallel translates by small vectors are in the same cylinder** -/
theorem ClosedGeo.exists_near (q : ClosedGeo α) : ∃ r > 0, ∀ δ ∈ ball (0 : ℂ) r,
    ∃ q' : ClosedGeo α, q'.c = q.c ∧ (∀ t, q'.γ t = dsp α (q.γ t) δ) ∧ cyl q' = cyl q := by
  obtain ⟨r, hr, h1, h2, h3, h4⟩ := exists_tube q.geo q.isCompact_range
  have key : ∀ δ ∈ ball (0 : ℂ) r, ∃ q' : ClosedGeo α, q'.c = q.c ∧
      ∀ t, q'.γ t = dsp α (q.γ t) δ := fun δ hδ =>
    ⟨⟨fun t => dsp α (q.γ t) δ, q.c, q.ne, h3 δ hδ, ClosedGeo.least_of_iff q.least fun T =>
      ⟨fun h t => h4 δ hδ _ _ (h t), fun h t => by dsimp only; rw [h t]⟩⟩, rfl, fun t => rfl⟩
  refine ⟨r, hr, fun δ hδ => ?_⟩
  obtain ⟨q', a1, a2⟩ := key δ hδ
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * δ ∈ ball (0 : ℂ) r := fun s hs => by
    rw [mem_ball_zero_iff] at hδ ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg δ) hs.2).trans_lt hδ
  refine ⟨q', a1, a2, (cyl_eq_of_band ⟨a1, fun p => dsp α (q.γ p.2) (p.1 * δ), ?_, fun s hs' => ?_,
    fun t => ?_, fun t => ?_⟩).symm⟩
  · refine h1.comp (f := fun p : ℝ × ℝ => ((p.1 : ℂ) * δ, p.2)) (by fun_prop) ?_
    rintro ⟨s, t⟩ ⟨hs', -⟩
    exact ⟨hs s hs', mem_univ _⟩
  · exact key _ (hs s hs')
  · dsimp only; rw [Complex.ofReal_zero, zero_mul, h2]
  · dsimp only; rw [Complex.ofReal_one, one_mul, a2]

/-! ### A closed geodesic is determined by a point and a direction -/

/-- (D) the direction of a closed geodesic -/
noncomputable def dir (q : ClosedGeo α) : ℂ :=
  (‖q.c‖⁻¹ : ℝ) * q.c

lemma norm_dir (q : ClosedGeo α) : ‖dir q‖ = 1 := by
  rw [dir, norm_mul, Complex.norm_real, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 q.ne)]

lemma dir_mul (q : ClosedGeo α) : q.c = (‖q.c‖ : ℝ) * dir q := by
  rw [dir, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 q.ne),
    Complex.ofReal_one, one_mul]

lemma isGeo_unit (q : ClosedGeo α) : IsGeo α (fun t => q.γ (t / ‖q.c‖)) (dir q) := by
  have := q.geo.affine ‖q.c‖⁻¹ 0
  simpa only [add_zero, div_eq_inv_mul, dir] using this

lemma eq_of_unit {q q' : ClosedGeo α} (h0 : q.γ 0 = q'.γ 0) (hd : dir q = dir q') : q = q' := by
  have e1 : 0 < ‖q.c‖ := norm_pos_iff.2 q.ne
  have e2 : 0 < ‖q'.c‖ := norm_pos_iff.2 q'.ne
  have h1 : (fun t => q.γ (t / ‖q.c‖)) = fun t => q'.γ (t / ‖q'.c‖) :=
    (isGeo_unit q).eq_of_eq (hd ▸ isGeo_unit q') (t₀ := 0) (by simpa using h0)
  have key : ∀ {q q' : ClosedGeo α}, 0 < ‖q.c‖ → 0 < ‖q'.c‖ →
      (fun t => q.γ (t / ‖q.c‖)) = (fun t => q'.γ (t / ‖q'.c‖)) → ‖q.c‖ ≤ ‖q'.c‖ := by
    intro q q' e1 e2 h1
    have h2 : Periodic q.γ (‖q'.c‖ / ‖q.c‖) := fun t => by
      have a1 := congrFun h1 (‖q.c‖ * t + ‖q'.c‖)
      have a2 := congrFun h1 (‖q.c‖ * t)
      rw [add_div, mul_div_cancel_left₀ _ e1.ne', add_div, div_self e2.ne', q'.per] at a1
      rw [mul_div_cancel_left₀ _ e1.ne'] at a2
      rw [a1, a2]
    have h3 := q.least.2 ⟨by positivity, h2⟩
    rwa [one_le_div e1] at h3
  have h2 : ‖q.c‖ = ‖q'.c‖ := le_antisymm (key e1 e2 h1) (key e2 e1 h1.symm)
  refine ClosedGeo.ext' (funext fun t => ?_) ?_
  · have := congrFun h1 (‖q.c‖ * t)
    rwa [mul_div_cancel_left₀ _ e1.ne', h2, mul_div_cancel_left₀ _ e2.ne'] at this
  · rw [dir_mul q, dir_mul q', h2, hd]

lemma dir_rev (q : ClosedGeo α) : dir q.rev = -dir q := by
  change ((‖-q.c‖⁻¹ : ℝ) : ℂ) * -q.c = -(((‖q.c‖⁻¹ : ℝ) : ℂ) * q.c)
  rw [norm_neg, mul_neg]

lemma dir_eq {q : ClosedGeo α} {L : ℝ} {v : ℂ} (hL : 0 < L) (hv : ‖v‖ = 1) (h : q.c = L * v) :
    dir q = v := by
  have h1 : ‖q.c‖ = L := by
    rw [h, norm_mul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg hL.le]
  rw [dir, h1, h, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hL.ne', Complex.ofReal_one,
    one_mul]

/-- two closed geodesics with a common point and the same direction are in the same cylinder -/
lemma cyl_eq_of_point {q q' : ClosedGeo α} {t t' : ℝ} (h0 : q.γ t = q'.γ t')
    (hd : dir q = dir q') : cyl q = cyl q' := by
  rw [← cyl_shift q t, ← cyl_shift q' t']
  congr 1
  exact eq_of_unit (by simpa [ClosedGeo.shift] using h0) hd

/-! ### Transport -/

section Transport

variable {T₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀] {m' : ℕ}
  {q₀ : Fin m' → T₀} {κ' : Fin m' → ℕ} {β : TranslationStructure T₀ q₀ κ'}

/-- a map with `f^* β = L α` carries geodesics to geodesics -/
lemma GeoAt.map {γ : ℝ → S₀} {c : ℂ} {t : ℝ} (h : GeoAt α γ c t) {f : S₀ → T₀}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (γ t)) (hm : f (γ t) ∉ range q₀) (L : ℂ → ℂ)
    (hL : ∀ v : ℂ, β.complexCovector (f (γ t))
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (γ t)) v) = L (α.complexCovector (γ t) v)) :
    GeoAt β (fun t => f (γ t)) (L c) t := by
  refine ⟨hm, MDifferentiableAt.comp t (I' := 𝓘(ℝ, ℂ)) hf h.diff, ?_⟩
  have h1 : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (f ∘ γ) t =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (γ t)).comp (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t) :=
    mfderiv_comp t hf h.diff
  have h2 : pathVelocity β (fun t => f (γ t)) t = β.complexCovector (f (γ t))
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (γ t))
        ((show ℝ →L[ℝ] ℂ from mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t) 1)) :=
    congrArg (fun M : ℝ →L[ℝ] ℂ => β.complexCovector (f (γ t)) (M 1)) h1
  rw [h2, hL]
  exact congrArg L h.vel

/-- (D) a homeomorphism that carries the geodesics of `α` to those of `β`, with linear part `L` -/
structure GeoEquiv (α : TranslationStructure S₀ p₀ κ) (β : TranslationStructure T₀ q₀ κ')
    (f : S₀ ≃ₜ T₀) (L : ℂ ≃ₗ[ℝ] ℂ) : Prop where
  map : ∀ γ c, IsGeo α γ c → IsGeo β (fun t => f (γ t)) (L c)
  inv : ∀ γ c, IsGeo β γ c → IsGeo α (fun t => f.symm (γ t)) (L.symm c)

namespace GeoEquiv

variable {f : S₀ ≃ₜ T₀} {L : ℂ ≃ₗ[ℝ] ℂ}

lemma symm (h : GeoEquiv α β f L) : GeoEquiv β α f.symm L.symm := ⟨h.inv, h.map⟩

/-- (D) the image of a closed geodesic -/
noncomputable def mapGeo (h : GeoEquiv α β f L) (q : ClosedGeo α) : ClosedGeo β where
  γ t := f (q.γ t)
  c := L q.c
  ne := (map_ne_zero_iff L L.injective).2 q.ne
  geo := h.map _ _ q.geo
  least := by
    have : {T : ℝ | 0 < T ∧ Periodic (fun t => f (q.γ t)) T} =
        {T : ℝ | 0 < T ∧ Periodic q.γ T} := by
      ext T
      exact and_congr Iff.rfl ⟨fun h t => f.injective (h t), fun h t =>
        congrArg f (h t)⟩
    rw [this]; exact q.least

lemma mapGeo_symm (h : GeoEquiv α β f L) (q : ClosedGeo α) : h.symm.mapGeo (h.mapGeo q) = q :=
  ClosedGeo.ext' (funext fun _ => f.symm_apply_apply _) (L.symm_apply_apply _)

lemma cylStep (h : GeoEquiv α β f L) {q q' : ClosedGeo α} (hq : CylStep q q') :
    CylStep (h.mapGeo q) (h.mapGeo q') := by
  rcases hq with ⟨h1, F, h2, h3, h4, h5⟩ | rfl
  · refine Or.inl ⟨congrArg L h1, fun p => f (F p), f.continuous.comp_continuousOn h2, fun s hs =>
      ?_,
      fun t => congrArg f (h4 t), fun t => congrArg f (h5 t)⟩
    obtain ⟨b, h6, h7⟩ := h3 s hs
    exact ⟨h.mapGeo b, congrArg L h6, fun t => congrArg f (h7 t)⟩
  · exact Or.inr (ClosedGeo.ext' rfl (map_neg L _))

/-- **cylinders are carried to cylinders** -/
noncomputable def cylEquiv (h : GeoEquiv α β f L) : Cyl α ≃ Cyl β where
  toFun := Quot.map h.mapGeo fun _ _ hq => h.cylStep hq
  invFun := Quot.map h.symm.mapGeo fun _ _ hq => h.symm.cylStep hq
  left_inv C := by
    obtain ⟨q, rfl⟩ := cyl_surjective C
    exact congrArg cyl (h.mapGeo_symm q)
  right_inv C := by
    obtain ⟨q, rfl⟩ := cyl_surjective C
    exact congrArg cyl (h.symm.mapGeo_symm q)

lemma cylEquiv_cyl (h : GeoEquiv α β f L) (q : ClosedGeo α) :
    h.cylEquiv (cyl q) = cyl (h.mapGeo q) := rfl

/-- **the core vectors are carried by `± L`** -/
theorem cvec_cylEquiv (h : GeoEquiv α β f L) (C : Cyl α) :
    cvec (h.cylEquiv C) = L (cvec C) ∨ cvec (h.cylEquiv C) = -L (cvec C) := by
  obtain ⟨q, rfl⟩ := cyl_surjective C
  rw [cylEquiv_cyl]
  rcases cvec_cyl (h.mapGeo q) with h1 | h1 <;> rcases cvec_cyl q with h2 | h2 <;>
    rw [h1, h2] <;> simp [mapGeo]

end GeoEquiv

end Transport

end Sat18
end RationalBilliards
