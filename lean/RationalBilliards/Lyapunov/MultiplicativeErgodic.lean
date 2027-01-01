/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Lyapunov.GoodPoints

/-!
# The multiplicative ergodic theorem

`Sat19Met.met : Ruelle79.METStatement`: Theorems (1.6) and (3.1) of [Ru79] (with §2 and §3.2), in
the
invertible case, are proved: the exponents exist by the subadditive ergodic theorem for the
compounds (`Sat19ComKing`, `Sat19ComExp`), the spectral projections converge by the argument of
[Ru79], Proposition (1.3) (`Sat19ComSpec`), the slow spaces of the two time directions are
transverse by Poincaré recurrence (`Sat19ComGood`), and the splitting is made of the oblique
projections (`Sat19ComLev`, `Sat19ComSpl`).
-/

open Set Filter Topology MeasureTheory Matrix Ruelle79

namespace RationalBilliards
namespace Sat19Met

/-! ### Small lemmas -/

section Small

variable {m : ℕ}

lemma eucl_eq (M : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    eucl (M *ᵥ u) = ‖eM M (WithLp.toLp 2 u)‖ := by
  rw [EuclideanSpace.norm_eq, eucl]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  show (M *ᵥ u) i * (M *ᵥ u) i = ‖(M *ᵥ u) i‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs, sq]

lemma mE_apply (F : EV m →L[ℝ] EV m) (u : Fin m → ℝ) :
    WithLp.toLp 2 (mE F *ᵥ u) = F (WithLp.toLp 2 u) := by
  ext i; exact congrFun (mE_mulVec F (WithLp.toLp 2 u)) i

lemma range_mE (F : EV m →L[ℝ] EV m) :
    LinearMap.range (Matrix.toLin' (mE F)) = dn (LinearMap.range F.toLinearMap) := by
  ext u
  rw [mem_dn]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨WithLp.toLp 2 w, (mE_apply F w).symm⟩
  · rintro ⟨w, hw⟩
    refine ⟨⇑w, ?_⟩
    have h1 : F w = WithLp.toLp 2 u := hw
    show mE F *ᵥ ⇑w = u
    rw [mE_mulVec, h1]

lemma mem_ker_mE (F : EV m →L[ℝ] EV m) (u : Fin m → ℝ) :
    u ∈ LinearMap.ker (Matrix.toLin' (mE F)) ↔ F (WithLp.toLp 2 u) = 0 := by
  rw [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply, ← mE_apply]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact congrArg (fun z : EV m => ⇑z) h

lemma toLp_ne {u : Fin m → ℝ} (h : u ≠ 0) : (WithLp.toLp 2 u : EV m) ≠ 0 := fun h1 =>
  h (congrArg (fun z : EV m => ⇑z) h1)

lemma tendsto_int_top {f : ℤ → ℝ} {l : ℝ} (h : Tendsto (fun n : ℕ => f n) atTop (𝓝 l)) :
    Tendsto f atTop (𝓝 l) := by
  have h1 : Tendsto Int.toNat atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩
  refine (h.comp h1).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with a ha
  show f (a.toNat : ℤ) = f a
  rw [Int.toNat_of_nonneg ha]

lemma tendsto_int_bot {f : ℤ → ℝ} {l : ℝ} (h : Tendsto (fun n : ℕ => f (-n)) atTop (𝓝 l)) :
    Tendsto f atBot (𝓝 l) := by
  have h1 : Tendsto (fun a : ℤ => (-a).toNat) atBot atTop :=
    tendsto_atBot_atTop.2 fun b => ⟨-b, fun a ha => by omega⟩
  refine (h.comp h1).congr' ?_
  filter_upwards [eventually_le_atBot 0] with a ha
  show f (-((-a).toNat : ℤ)) = f a
  rw [Int.toNat_of_nonneg (by omega), neg_neg]

end Small

variable {Ω : Type*} {k : ℕ}

/-- the good points -/
structure G1 (τ : Ω ≃ Ω) (T : Ω → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (X : Ω → Fin (k + 1) → ℝ) (x : Ω) : Prop extends G0 τ T X x where
  tr : ∀ r u, FF (X x) (Pf τ T X x) r u = u → BB (X x) (Pb τ T X x) r u = u → u = 0

/-- the good orbits -/
def Dl (τ : Ω ≃ Ω) (T : Ω → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (X : Ω → Fin (k + 1) → ℝ) :
    Set Ω := {x | ∀ n : ℕ, G1 τ T X (τ^[n] x) ∧ G1 τ T X (τ.symm^[n] x)}

/-- the projections of the splitting -/
noncomputable def pr (τ : Ω ≃ Ω) (T : Ω → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (X : Ω → Fin (k + 1) → ℝ) (r : ℕ) (x : Ω) : EV (k + 1) →L[ℝ] EV (k + 1) :=
  po (X x) (Pf τ T X x) (Pb τ T X x) r

section Point

variable {τ : Ω ≃ Ω} {T : Ω → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {X : Ω → Fin (k + 1) → ℝ}

lemma G1.spl {x : Ω} (h : G1 τ T X x) : ∃ b b' σ σ',
    Spl (X x) (fun n => eM (iter τ T n x)) (fun n => eM (iter τ.symm (bk τ T) n x)) b b' σ σ'
      (Pf τ T X x) (Pb τ T X x) ∧
    ∀ n i, ((iter τ T n x)ᵀ * iter τ T n x) *ᵥ ⇑(b n i) = σ n i ^ 2 • ⇑(b n i) := by
  obtain ⟨b, σ, H, L, he⟩ := h.gf
  obtain ⟨b', σ', H', L', -⟩ := h.gb
  exact ⟨b, b', σ, σ', ⟨h.anti, H, L, H', L', h.tr⟩, he⟩

lemma Dl.at {x : Ω} (h : x ∈ Dl τ T X) : G1 τ T X x := (h 0).1

lemma Dl.next {x : Ω} (h : x ∈ Dl τ T X) : τ x ∈ Dl τ T X := fun n => by
  refine ⟨(h (n + 1)).1, ?_⟩
  cases n with
  | zero => exact (h 1).1
  | succ n =>
    show G1 τ T X (τ.symm^[n] (τ.symm (τ x)))
    rw [τ.symm_apply_apply]; exact (h n).2

lemma Dl.prev {x : Ω} (h : x ∈ Dl τ T X) : τ.symm x ∈ Dl τ T X := fun n => by
  refine ⟨?_, (h (n + 1)).2⟩
  cases n with
  | zero => exact (h 1).2
  | succ n =>
    show G1 τ T X (τ^[n] (τ (τ.symm x)))
    rw [τ.apply_symm_apply]; exact (h n).1

lemma image_Dl : τ '' Dl τ T X = Dl τ T X := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact Dl.next hy
  · intro h; exact ⟨_, Dl.prev h, τ.apply_symm_apply x⟩

/-- the summands are invariant -/
lemma pr_step (hu : ∀ x, IsUnit (T x).det) {x : Ω} (h : x ∈ Dl τ T X) (r : ℕ) (u : EV (k + 1)) :
    pr τ T X r (τ x) (eM (T x) u) = eM (T x) u ↔ pr τ T X r x u = u := by
  obtain ⟨b, b', σ, σ', S, -⟩ := (Dl.at h).spl
  obtain ⟨b₁, b₁', σ₁, σ₁', S₁, -⟩ := (Dl.at (Dl.next h)).spl
  rw [pr, pr, S.po_fix, S₁.po_fix, (Dl.at h).stepF (Dl.at (Dl.next h)).toG0,
    (Dl.at h).stepB hu (Dl.at (Dl.next h)).toG0]

end Point

/-- the summands -/
noncomputable def WW (τ : Ω ≃ Ω) (T : Ω → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (X : Ω → Fin (k + 1) → ℝ) (x : Ω) (r : ℕ) : Submodule ℝ (Fin (k + 1) → ℝ) :=
  dn (LinearMap.range (pr τ T X r x).toLinearMap)

section Point2

variable {τ : Ω ≃ Ω} {T : Ω → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {X : Ω → Fin (k + 1) → ℝ}

lemma mem_WW {x : Ω} (h : x ∈ Dl τ T X) (r : ℕ) (u : Fin (k + 1) → ℝ) :
    u ∈ WW τ T X x r ↔ pr τ T X r x (WithLp.toLp 2 u) = WithLp.toLp 2 u := by
  obtain ⟨b, b', σ, σ', S, -⟩ := (Dl.at h).spl
  rw [WW, mem_dn]
  exact S.mem_po r _

lemma finrank_WW {x : Ω} (h : x ∈ Dl τ T X) {r : ℕ} (hr : r < cnt (X x)) :
    Module.finrank ℝ (WW τ T X x r) = (gp (X x) (lv (X x) r)).card := by
  obtain ⟨b, b', σ, σ', S, -⟩ := (Dl.at h).spl
  rw [WW, finrank_dn]
  exact S.finrank_po hr

lemma ker_pr {x : Ω} (h : x ∈ Dl τ T X) (r r' : ℕ) (hr : r' ≠ r) :
    WW τ T X x r' ≤ LinearMap.ker (Matrix.toLin' (mE (pr τ T X r x))) := by
  intro u hu
  obtain ⟨b, b', σ, σ', S, -⟩ := (Dl.at h).spl
  rw [mem_ker_mE, ← (mem_WW h r' u).1 hu]
  exact (S.po_po r r' _).trans (ite_eq_right hr.symm)

lemma indep_WW {x : Ω} (h : x ∈ Dl τ T X) : iSupIndep (WW τ T X x) := by
  rw [iSupIndep_def]
  intro r
  refine Submodule.disjoint_def.2 fun u hu hu' => ?_
  have h1 : (⨆ (r' : ℕ) (_ : r' ≠ r), WW τ T X x r') ≤
      LinearMap.ker (Matrix.toLin' (mE (pr τ T X r x))) :=
    iSup₂_le fun r' hr => ker_pr h r r' hr
  have h2 := (mem_ker_mE _ _).1 (h1 hu')
  rw [(mem_WW h r u).1 hu] at h2
  exact congrArg (fun z : EV (k + 1) => ⇑z) h2

lemma iSup_WW {x : Ω} (h : x ∈ Dl τ T X) : ⨆ r, WW τ T X x r = ⊤ := by
  obtain ⟨b, b', σ, σ', S, -⟩ := (Dl.at h).spl
  refine eq_top_iff.2 fun u _ => ?_
  have h1 := S.sum_po (WithLp.toLp 2 u)
  have h2 : u = ∑ r ∈ Finset.range (cnt (X x)), ⇑(pr τ T X r x (WithLp.toLp 2 u)) := by
    ext i
    have := congrArg (fun z : EV (k + 1) => z i) h1
    rw [Finset.sum_apply]
    refine this.symm.trans ?_
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  rw [h2]
  refine Submodule.sum_mem _ fun r _ => Submodule.mem_iSup_of_mem r ?_
  rw [mem_WW h]
  exact (S.po_po r r _).trans (ite_eq_left rfl)

lemma map_WW (hu : ∀ x, IsUnit (T x).det) {x : Ω} (h : x ∈ Dl τ T X) (r : ℕ) :
    (WW τ T X x r).map (Matrix.toLin' (T x)) = WW τ T X (τ x) r := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (mem_WW (Dl.next h) r _).2 ((pr_step hu h r _).2 ((mem_WW h r w).1 hw))
  · intro hx
    have h1 : T x *ᵥ ((T x)⁻¹ *ᵥ u) = u := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (hu x), one_mulVec]
    refine ⟨(T x)⁻¹ *ᵥ u, (mem_WW h r _).2 ((pr_step hu h r _).1 ?_), h1⟩
    have h2 : eM (T x) (WithLp.toLp 2 ((T x)⁻¹ *ᵥ u)) = WithLp.toLp 2 u := by
      ext i; exact congrFun h1 i
    rw [h2]
    exact (mem_WW (Dl.next h) r u).1 hx

lemma rate_top {x : Ω} (h : x ∈ Dl τ T X) (r : ℕ) (u : Fin (k + 1) → ℝ)
    (hu : u ∈ WW τ T X x r) (h0 : u ≠ 0) :
    r < cnt (X x) ∧
    Tendsto (fun k : ℤ => Real.log (eucl (iterZ τ T k x *ᵥ u)) / k) atTop (𝓝 (lv (X x) r)) ∧
    Tendsto (fun k : ℤ => Real.log (eucl (iterZ τ T k x *ᵥ u)) / k) atBot (𝓝 (lv (X x) r)) := by
  obtain ⟨b, b', σ, σ', S, -⟩ := (Dl.at h).spl
  have h1 := (mem_WW h r u).1 hu
  have hr : r < cnt (X x) := by
    by_contra hr
    rw [pr, S.po_top (not_lt.1 hr)] at h1
    exact toLp_ne h0 h1.symm
  obtain ⟨h2, h3⟩ := S.rate hr h1 (toLp_ne h0)
  have h3' := h3.neg
  rw [neg_neg] at h3'
  refine ⟨hr, tendsto_int_top (h2.congr fun n => ?_), tendsto_int_bot (h3'.congr fun n => ?_)⟩
  · rw [eucl_eq]; rfl
  · have h4 : iterZ τ T (-n) x = iter τ.symm (bk τ T) n x := by
      cases n with
      | zero => rfl
      | succ n => exact iterInv_eq τ T (n + 1) x
    rw [h4, eucl_eq]
    push_cast
    rw [div_neg]

lemma eig_iff {x : Ω} (h : x ∈ Dl τ T X) (t : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (Lam (X x) (Pf τ T X x))) t ↔
      ∃ r < cnt (X x), t = Real.exp (lv (X x) r) := by
  obtain ⟨b, b', σ, σ', S, -⟩ := (Dl.at h).spl
  rw [Module.End.hasEigenvalue_iff]
  constructor
  · intro h1
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 h1
    rw [eigenspace_Lam S.L] at hu
    by_contra h2
    push Not at h2
    refine toLp_ne hu0 (S.L.ext_P fun v hv => ?_)
    rw [map_zero]
    obtain ⟨r, hr, rfl⟩ := lv_surj S.anti hv
    exact hu _ hv (h2 r hr).symm
  · rintro ⟨r, hr, rfl⟩ h1
    have hv := (lt_cnt_mem S.anti r).1 hr
    rw [eigenspace_Lam_eq S.L hv] at h1
    have h2 := finrank_dn (LinearMap.range (Pf τ T X x (lv (X x) r)).toLinearMap)
    rw [h1, finrank_bot, S.L.finrank_range hv] at h2
    obtain ⟨i, hi⟩ := mem_vals.1 hv
    exact absurd (mem_gp.2 hi) (by rw [Finset.card_eq_zero.1 h2.symm]; simp)

lemma eig_dim {x : Ω} (h : x ∈ Dl τ T X) {r : ℕ} (hr : r < cnt (X x)) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (Lam (X x) (Pf τ T X x)))
      (Real.exp (lv (X x) r))) = Module.finrank ℝ (WW τ T X x r) := by
  obtain ⟨b, b', σ, σ', S, -⟩ := (Dl.at h).spl
  have hv := (lt_cnt_mem S.anti r).1 hr
  rw [finrank_WW h hr, eigenspace_Lam_eq S.L hv, finrank_dn, S.L.finrank_range hv]

lemma fwd {x : Ω} (h : x ∈ Dl τ T X) {r : ℕ} (hr : r < cnt (X x)) (u : Fin (k + 1) → ℝ)
    (h1 : u ∈ (⨆ (r' : ℕ) (_ : r' ≤ r), Module.End.eigenspace
      (Matrix.toLin' (Lam (X x) (Pf τ T X x))) (Real.exp (lv (X x) r'))))
    (h2 : u ∉ (⨆ (r' : ℕ) (_ : r' < r), Module.End.eigenspace
      (Matrix.toLin' (Lam (X x) (Pf τ T X x))) (Real.exp (lv (X x) r')))) :
    Tendsto (fun n : ℕ => Real.log (eucl (iter τ T n x *ᵥ u)) / n) atTop (𝓝 (lv (X x) r)) := by
  obtain ⟨b, b', σ, σ', S, -⟩ := (Dl.at h).spl
  have hv := (lt_cnt_mem S.anti r).1 hr
  have h3 : ∀ w ∈ vals (X x), lv (X x) r < w → Pf τ T X x w (WithLp.toLp 2 u) = 0 := by
    intro w hw hlt
    have h4 : (⨆ (r' : ℕ) (_ : r' ≤ r), Module.End.eigenspace
        (Matrix.toLin' (Lam (X x) (Pf τ T X x))) (Real.exp (lv (X x) r'))) ≤
        LinearMap.ker (Matrix.toLin' (mE (Pf τ T X x w))) := by
      refine iSup₂_le fun r' hr' z hz => ?_
      rw [mem_ker_mE]
      refine (eigenspace_Lam S.L _ z).1 hz w hw fun h5 => ?_
      have := lv_mono S.anti hr'
      rw [Real.exp_injective h5] at hlt
      linarith
    exact (mem_ker_mE _ _).1 (h4 h1)
  have h5 : Pf τ T X x (lv (X x) r) (WithLp.toLp 2 u) ≠ 0 := fun h6 => by
    refine h2 ?_
    have h7 := S.L.decomp (WithLp.toLp 2 u)
    have h8 : u = ∑ v ∈ vals (X x), ⇑(Pf τ T X x v (WithLp.toLp 2 u)) := by
      ext i
      have := congrArg (fun z : EV (k + 1) => z i) h7
      rw [Finset.sum_apply]
      refine this.symm.trans ?_
      simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rw [h8]
    refine Submodule.sum_mem _ fun v hv' => ?_
    by_cases hlt : v < lv (X x) r
    · obtain ⟨r', hr', rfl⟩ := lv_surj S.anti hv'
      have hrr : r' < r := by
        by_contra h9
        exact absurd hlt (not_lt.2 (lv_mono S.anti (not_lt.1 h9)))
      refine Submodule.mem_iSup_of_mem r' (Submodule.mem_iSup_of_mem hrr ?_)
      rw [eigenspace_Lam_eq S.L hv', mem_dn]
      exact ⟨WithLp.toLp 2 u, rfl⟩
    · have h9 : Pf τ T X x v (WithLp.toLp 2 u) = 0 := by
        rcases (not_lt.1 hlt).eq_or_lt with h10 | h10
        · rw [← h10]; exact h6
        · exact h3 v hv' h10
      rw [h9]
      exact Submodule.zero_mem _
  refine (S.L.rate_eq S.H hv h5 h3).congr fun n => ?_
  rw [eucl_eq]

end Point2

/-! ### The theorem -/

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma aem_pr (τ : Ω ≃ᵐ Ω) {T : Ω → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hT : Measurable T)
    {X : Ω → Fin (k + 1) → ℝ} (hX : Measurable X)
    (hg : ∀ᵐ x ∂μ, G0 τ.toEquiv T X x) (r : ℕ) :
    AEMeasurable (fun x => mE (pr τ.toEquiv T X r x)) μ := by
  have hgm : Measurable fun x => gap (X x) := measurable_gap.comp hX
  have hbk : Measurable (bk τ.toEquiv T) := measurable_matrix_inv (hT.comp τ.symm.measurable)
  have hF : ∀ r, AEMeasurable (fun x => mE (FF (X x) (Pf τ.toEquiv T X x) r)) μ := fun r => by
    refine aem_Fl τ.measurable hT (((measurable_lv r).comp hX).sub (hgm.div_const _))
      (hg.mono fun x hx => hx.gf) (hg.mono fun x hx i h => ?_)
    have h3 : X x i = lv (X x) r - gap (X x) / 2 := h
    have h1 := (aF_iff hx.anti r i).1 h3.le
    have := gap_pos (χ := X x)
    rcases lv_sep hx.anti r i with h2 | h2 <;> linarith
  have hB : ∀ r, AEMeasurable (fun x => mE (BB (X x) (Pb τ.toEquiv T X x) r)) μ := fun r => by
    refine aem_Fl (τ := τ.symm) τ.symm.measurable hbk
      (((measurable_lv r).comp hX).neg.add (hgm.div_const _))
      (hg.mono fun x hx => hx.gb) (hg.mono fun x hx i h => ?_)
    have h3 : bx (X x) i = -lv (X x) r + gap (X x) / 4 := h
    have h1 := (aB_iff hx.anti r i).1 h3.le
    have := gap_pos (χ := X x)
    unfold bx at h3
    linarith
  have hQ : ∀ r, AEMeasurable
      (fun x => mE (Qo (X x) (Pf τ.toEquiv T X x) (Pb τ.toEquiv T X x) r)) μ := fun r => by
    have h1 := aem_mul (hB r) (aem_inv (aem_add (hF r) (hB r)))
    refine h1.congr (Eventually.of_forall fun x => ?_)
    exact (mE_eM _).symm
  refine (aem_sub (hQ r) (hQ (r + 1))).congr (Eventually.of_forall fun x => ?_)
  exact ((mEl (m := k + 1)).map_sub (Qo (X x) (Pf τ.toEquiv T X x) (Pb τ.toEquiv T X x) r)
    (Qo (X x) (Pf τ.toEquiv T X x) (Pb τ.toEquiv T X x) (r + 1))).symm

/-- **the theorem in positive dimension** -/
theorem met_succ (τ : Ω ≃ᵐ Ω) (hτ : MeasurePreserving τ μ μ)
    {T : Ω → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hT : Measurable T)
    (hu : ∀ x, IsUnit (T x).det) (h1 : Integrable (fun x => logPlusNorm (T x)) μ)
    (h2 : Integrable (fun x => logPlusNorm (T x)⁻¹) μ) : Nonempty (METData μ τ T) := by
  have hτ' : MeasurePreserving τ.symm μ μ := hτ.symm τ
  have hui : ∀ x, IsUnit ((T x)⁻¹).det := fun x => by
    rw [Matrix.det_nonsing_inv]; exact (Ring.inverse_unit (hu x).unit).symm ▸ ((hu x).unit⁻¹).isUnit
  have hbk : Measurable (bk τ.toEquiv T) := measurable_matrix_inv (hT.comp τ.symm.measurable)
  have hbu : ∀ x, IsUnit (bk τ.toEquiv T x).det := fun x => hui _
  obtain ⟨χ, m1, m2, m3⟩ := exists_exp hτ hT hu h1 h2
  obtain ⟨χ', n1, n2, n3⟩ := exists_exp (τ := τ.symm) hτ' hbk hbu
    (hτ'.integrable_comp_of_integrable h2)
    ((hτ'.integrable_comp_of_integrable h1).congr (Eventually.of_forall fun x => by
      show logPlusNorm (T (τ.symm x)) = logPlusNorm ((T (τ.symm x))⁻¹)⁻¹
      rw [Matrix.nonsing_inv_nonsing_inv _ (hu _)]))
  have hback := exp_back τ hτ hT hu m1 m2 m3 n3
  let X : Ω → Fin (k + 1) → ℝ := fun x i => χ i x
  have hX : Measurable X := measurable_pi_iff.2 m1
  have hg : ∀ᵐ x ∂μ, G0 τ.toEquiv T X x := by
    filter_upwards [m2, m3, n3, hback] with x e2 e3 e4 e5
    obtain ⟨g1, g2⟩ := e3.good hu
    have e6 : (fun i => χ' i x) = bx (X x) := funext e5
    rw [e6] at e4
    exact ⟨g2, g1, (e4.good hbu).1, funext e2⟩
  have hg1 : ∀ᵐ x ∂μ, G1 τ.toEquiv T X x := by
    filter_upwards [hg, trans_ae τ hτ hT hu hX hg] with x e1 e2
    exact ⟨e1, e2⟩
  have hD : ∀ᵐ x ∂μ, x ∈ Dl τ.toEquiv T X := by
    have e1 := ae_all_iff.2 fun n : ℕ => (hτ.iterate n).quasiMeasurePreserving.ae hg1
    have e2 := ae_all_iff.2 fun n : ℕ => (hτ'.iterate n).quasiMeasurePreserving.ae hg1
    filter_upwards [e1, e2] with x f1 f2 n
    exact ⟨f1 n, f2 n⟩
  refine ⟨{
    Δ := Dl τ.toEquiv T X
    null_compl := hD
    image_eq := image_Dl (τ := τ.toEquiv)
    s := fun x => cnt (X x)
    lam := fun x r => lv (X x) r
    W := fun x r => WW τ.toEquiv T X x r
    P := fun r x => mE (pr τ.toEquiv T X r x)
    Λ := fun x => Lam (X x) (Pf τ.toEquiv T X x)
    lam_strictMono := fun x hx r r' h h' => lv_strict (Dl.at hx).anti h h'
    tendsto_Λ := fun x hx => by
      obtain ⟨b, σ, H, L, he⟩ := (Dl.at hx).gf
      exact tendsto_gram H L he
    hasEigenvalue_iff := fun x hx t => eig_iff hx t
    finrank_eigenspace := fun x hx r hr => eig_dim hx hr
    fwd_rate := fun x hx r hr u e1 e2 => fwd hx hr u e1 e2
    inv_s := fun x hx => congrArg cnt (Dl.at hx).inv
    inv_lam := fun x hx r _ => congrArg (fun z => lv z r) (Dl.at hx).inv
    indep := fun x hx => indep_WW hx
    iSup_eq_top := fun x hx => iSup_WW hx
    W_eq_bot := fun x hx r hr => by
      refine (Submodule.eq_bot_iff _).2 fun u hu' => ?_
      by_contra h0
      exact absurd (rate_top hx r u hu' h0).1 (not_lt.2 hr)
    aemeasurable_P := fun r => aem_pr τ hT hX hg r
    P_idem := fun x hx r => by
      obtain ⟨b, b', σ, σ', S, -⟩ := (Dl.at hx).spl
      rw [← mE_mul]
      congr 1
      refine ContinuousLinearMap.ext fun y => ?_
      exact (S.po_po r r y).trans (ite_eq_left rfl)
    range_P := fun x hx r => range_mE _
    ker_P := fun x hx r r' hr => ker_pr hx r r' hr
    rate_atTop := fun x hx r u hu' h0 => (rate_top hx r u hu' h0).2.1
    rate_atBot := fun x hx r u hu' h0 => (rate_top hx r u hu' h0).2.2
    map_W := fun x hx r => map_WW hu hx r
    ergodic_const := fun he => by
      have e1 : ∀ i, ∃ c, ∀ᵐ x ∂μ, χ i x = c := fun i => by
        obtain ⟨c, hc⟩ := he.ae_eq_const_of_ae_eq_comp_ae (g := χ i)
          (m1 i).aestronglyMeasurable (m2.mono fun x hx => hx i)
        exact ⟨c, hc⟩
      choose c hc using e1
      refine ⟨cnt c, fun r => lv c r, fun r => (gp c (lv c r)).card, ?_⟩
      filter_upwards [ae_all_iff.2 hc, hD] with x f1 f2
      have f3 : X x = c := funext f1
      refine ⟨congrArg cnt f3, fun r hr => ⟨congrArg (fun z => lv z r) f3, ?_⟩⟩
      rw [finrank_WW f2 (by rw [f3]; exact hr), f3] }⟩

omit [IsProbabilityMeasure μ] in
/-- **the theorem in dimension zero** -/
theorem met_zero (τ : Ω ≃ᵐ Ω) (T : Ω → Matrix (Fin 0) (Fin 0) ℝ) :
    Nonempty (METData μ τ T) := by
  have hs : ∀ (N : Submodule ℝ (Fin 0 → ℝ)), N = ⊥ := fun N => Subsingleton.elim _ _
  exact ⟨{
    Δ := univ
    null_compl := by simp
    image_eq := by simp
    s := fun _ => 0
    lam := fun _ _ => 0
    W := fun _ _ => ⊥
    P := fun _ _ => 0
    Λ := fun _ => 0
    lam_strictMono := fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    tendsto_Λ := fun x _ => by
      refine tendsto_const_nhds.congr fun n => Subsingleton.elim _ _
    hasEigenvalue_iff := fun x _ t => by
      rw [Module.End.hasEigenvalue_iff]
      constructor
      · intro h; exact absurd (hs _) h
      · rintro ⟨r, hr, -⟩; exact absurd hr (Nat.not_lt_zero _)
    finrank_eigenspace := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
    fwd_rate := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
    inv_s := fun _ _ => rfl
    inv_lam := fun _ _ _ _ => rfl
    indep := fun _ _ => by
      rw [iSupIndep_def]; intro r; exact disjoint_bot_left
    iSup_eq_top := fun _ _ => Subsingleton.elim _ _
    W_eq_bot := fun _ _ _ _ => rfl
    aemeasurable_P := fun _ => aemeasurable_const
    P_idem := fun _ _ _ => Subsingleton.elim _ _
    range_P := fun _ _ _ => Subsingleton.elim _ _
    ker_P := fun _ _ _ _ _ => bot_le
    rate_atTop := fun _ _ _ u _ h => absurd (Subsingleton.elim u 0) h
    rate_atBot := fun _ _ _ u _ h => absurd (Subsingleton.elim u 0) h
    map_W := fun _ _ _ => Subsingleton.elim _ _
    ergodic_const := fun _ => ⟨0, fun _ => 0, fun _ => 0, Eventually.of_forall fun _ =>
      ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩ }⟩

/-- **[Ru79] Theorems (1.6) and (3.1)**, the invertible case -/
theorem met : Ruelle79.METStatement := by
  intro Ω _ ρ _ τ hτ m T hT hu h1 h2
  cases m with
  | zero => exact met_zero τ T
  | succ k => exact met_succ τ hτ hT hu h1 h2

end Sat19Met
end RationalBilliards
