/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec03_Simplicity.SimplicityWithCover
import RationalBilliards.Sec03_Simplicity.TwoFlagsWithoutHull

/-!
# The flags of an exponent of `B`, and the equivariant family on `ℙ(E^λ)`

The objects of Section 3.2 (tex 1146–1191) for one exponent `0 < λ < 1` of the balanced space `B`
over a marked cover `G`, constructed from the multiplicative ergodic theorem; no premise of the
kind "the flags are equivariant" is left.

* `slowLt`, `bslowLt`: the forward and the backward growth sets of exponent `< c`;
  `mem_slowSub_iff`, `mem_bslowSub_iff`: the growth sets of exponent `≤ c` in formulas;
* `mulVec_mem_slowSub_iff`, …: the growth sets are equivariant under a triangular group, at every
  point;
* `exists_threshold`: `δ > 0` such that almost every point is regular for `λ`, with the dimensions
  of the flags;
* `IsDirectionFamily`: an `a_t`-equivariant family of measures on `ℙ(L/H)`, also equivariant under
  `-1` (tex 1168–1177); `exists_directionFamily`: there is one;
* `exists_flagFrames`: frames `Φ`, `Φ'` of the flags `F = (H ⊂ L)` and `F' = (H' ⊂ L')` such that
  every equivariant family completes them to a `FlagPairSetup`, the hypothesis of Lemma 3.3.

The hull theorem [EFW18] is not used.  `nonempty_simplicityData` in `SimplicityWithCover.lean` has
the same construction for the proof of Theorem 1.11, where only the existence is needed.

No `sorry`, no axiom.
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Topology Module
open scoped ENNReal NNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat7

open Dynamics Moduli Ruelle79 Thm18

/-- the Euclidean norm of `Ruelle79` (there is a second `eucl` in the project) -/
local notation "eucl" => Ruelle79.eucl

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

/-! ### The growth sets -/

variable (G) in
/-- (D) the forward growth set of exponent `< c`: the vectors whose forward growth has an exponent
`≤ c'` for some `c' < c` -/
noncomputable def slowLt (c : ℝ) (x : unitAreaLocus A) : Submodule ℝ (Fin (G.V.N - 2) → ℝ) :=
  ⨆ c' : Iio c, slowSub G c' x

variable (G) in
/-- (D) the backward growth set of exponent `< c` -/
noncomputable def bslowLt (c : ℝ) (x : unitAreaLocus A) : Submodule ℝ (Fin (G.V.N - 2) → ℝ) :=
  ⨆ c' : Iio c, bslowSub G c' x

/-- `v ∈ slowSub G c x`: the forward growth of `v` has exponent at most `c`, in the Hodge norm -/
theorem mem_slowSub_iff {c : ℝ} {x : unitAreaLocus A} {v : Fin (G.V.N - 2) → ℝ} :
    v ∈ slowSub G c x ↔ ∀ ε > 0, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop,
      eucl (G.balCocycle (SL2.aSL t) x *ᵥ v) ≤ C * Real.exp ((c + ε) * t) := Iff.rfl

/-- `v ∈ bslowSub G c x`: the backward growth of `v` has exponent at most `c`, in the Hodge norm -/
theorem mem_bslowSub_iff {c : ℝ} {x : unitAreaLocus A} {v : Fin (G.V.N - 2) → ℝ} :
    v ∈ bslowSub G c x ↔ ∀ ε > 0, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop,
      eucl (G.balCocycle (SL2.aSL (-t)) x *ᵥ v) ≤ C * Real.exp ((c + ε) * t) := by
  rw [mem_bslowSub, mem_slowSub_iff]
  simp only [eucl_bwd]

private lemma mem_slowLt {c : ℝ} {x : unitAreaLocus A} {v : Fin (G.V.N - 2) → ℝ} :
    v ∈ slowLt G c x ↔ ∃ c' < c, v ∈ slowSub G c' x := by
  have : Nonempty (Iio c) := ⟨⟨c - 1, sub_one_lt c⟩⟩
  rw [slowLt, Submodule.mem_iSup_of_directed]
  · exact ⟨fun ⟨c', h⟩ => ⟨c', c'.2, h⟩, fun ⟨c', h1, h2⟩ => ⟨⟨c', h1⟩, h2⟩⟩
  · exact Monotone.directed_le fun a b hab => slowSub_mono (Subtype.coe_le_coe.2 hab) x

private lemma bslowSub_mono {c c' : ℝ} (h : c ≤ c') (x : unitAreaLocus A) :
    bslowSub G c x ≤ bslowSub G c' x := fun _ hv =>
  mem_bslowSub.2 (slowSub_mono h _ (mem_bslowSub.1 hv))

theorem mem_bslowLt {c : ℝ} {x : unitAreaLocus A} {v : Fin (G.V.N - 2) → ℝ} :
    v ∈ bslowLt G c x ↔ G.balCocycle rq x *ᵥ v ∈ slowLt G c (rq • x) := by
  have : Nonempty (Iio c) := ⟨⟨c - 1, sub_one_lt c⟩⟩
  rw [mem_slowLt, bslowLt, Submodule.mem_iSup_of_directed]
  · exact ⟨fun ⟨c', h⟩ => ⟨c', c'.2, mem_bslowSub.1 h⟩,
      fun ⟨c', h1, h2⟩ => ⟨⟨c', h1⟩, mem_bslowSub.2 h2⟩⟩
  · exact Monotone.directed_le fun a b hab => bslowSub_mono (Subtype.coe_le_coe.2 hab) x

/-- **the forward growth sets are equivariant under the lower triangular group** (tex 1183–1186), at
every point -/
theorem mulVec_mem_slowSub_iff {h : SL(2, ℝ)} (hh : h.1 0 1 = 0) {c : ℝ} {x : unitAreaLocus A}
    {v : Fin (G.V.N - 2) → ℝ} :
    G.balCocycle h x *ᵥ v ∈ slowSub G c (h • x) ↔ v ∈ slowSub G c x := by
  refine ⟨fun hv => ?_, mulVec_mem_slowSub hh⟩
  have hh' : (h⁻¹).1 0 1 = 0 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [hh]
  have h1 := mulVec_mem_slowSub hh' hv
  rwa [Matrix.mulVec_mulVec, ← G.balCocycle_mul, inv_mul_cancel, G.balCocycle_one,
    Matrix.one_mulVec, inv_smul_smul] at h1

theorem mulVec_mem_slowLt_iff {h : SL(2, ℝ)} (hh : h.1 0 1 = 0) {c : ℝ} {x : unitAreaLocus A}
    {v : Fin (G.V.N - 2) → ℝ} :
    G.balCocycle h x *ᵥ v ∈ slowLt G c (h • x) ↔ v ∈ slowLt G c x := by
  simp only [mem_slowLt, mulVec_mem_slowSub_iff hh]

private lemma rq_conj {h : SL(2, ℝ)} (hh : h.1 1 0 = 0) :
    ∃ b : SL(2, ℝ), b.1 0 1 = 0 ∧ rq * h = b * rq := by
  refine ⟨rq * h * rq⁻¹, ?_, by group⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [rq, SL2.rSL, SL2.r, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, hh]

private lemma rq_transport {h b : SL(2, ℝ)} (hb : rq * h = b * rq) (x : unitAreaLocus A)
    (v : Fin (G.V.N - 2) → ℝ) : G.balCocycle rq (h • x) *ᵥ (G.balCocycle h x *ᵥ v) =
      G.balCocycle b (rq • x) *ᵥ (G.balCocycle rq x *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← G.balCocycle_mul, ← G.balCocycle_mul, hb]

/-- **the backward growth sets are equivariant under the upper triangular group** (tex 1183–1185),
at every point -/
theorem mulVec_mem_bslowSub_iff {h : SL(2, ℝ)} (hh : h.1 1 0 = 0) {c : ℝ} {x : unitAreaLocus A}
    {v : Fin (G.V.N - 2) → ℝ} :
    G.balCocycle h x *ᵥ v ∈ bslowSub G c (h • x) ↔ v ∈ bslowSub G c x := by
  obtain ⟨b, hb, e⟩ := rq_conj hh
  rw [mem_bslowSub, mem_bslowSub, rq_transport e, ← rq_smul e, mulVec_mem_slowSub_iff hb]

theorem mulVec_mem_bslowLt_iff {h : SL(2, ℝ)} (hh : h.1 1 0 = 0) {c : ℝ} {x : unitAreaLocus A}
    {v : Fin (G.V.N - 2) → ℝ} :
    G.balCocycle h x *ᵥ v ∈ bslowLt G c (h • x) ↔ v ∈ bslowLt G c x := by
  obtain ⟨b, hb, e⟩ := rq_conj hh
  rw [mem_bslowLt, mem_bslowLt, rq_transport e, ← rq_smul e, mulVec_mem_slowLt_iff hb]

/-- at a regular point a growth set does not change when no exponent is passed -/
private lemma slowSub_le_of_gap (D : METData μ (MeasurableEquiv.smul (SL2.aSL 1) :
      unitAreaLocus A ≃ᵐ unitAreaLocus A) (G.balCocycle (SL2.aSL 1)))
    {x : unitAreaLocus A} (hx : x ∈ D.Δ) {c c' : ℝ}
    (h : ∀ r < D.s x, D.lam x r ≤ c' ∨ c < D.lam x r) : slowSub G c x ≤ slowSub G c' x := by
  intro v hv
  by_cases hv0 : v = 0
  · rw [hv0]; exact Submodule.zero_mem _
  obtain ⟨r, hr, -, -, hrate⟩ := D.exists_rate hx hv0
  have hrate' : Tendsto (fun n : ℕ =>
      Real.log (eucl (G.balCocycle (SL2.aSL n) x *ᵥ v)) / n) atTop (𝓝 (D.lam x r)) := by
    refine hrate.congr fun n => ?_
    have e : iter (MeasurableEquiv.smul (SL2.aSL 1) : unitAreaLocus A ≃ᵐ unitAreaLocus A)
        (G.balCocycle (SL2.aSL 1)) n x = G.balCocycle (SL2.aSL (n : ℝ)) x :=
      G.iter_balCocycle x n
    rw [e]
  have hpos : ∀ n : ℕ, 0 < eucl (G.balCocycle (SL2.aSL n) x *ᵥ v) := fun n =>
    Ruelle79.eucl_pos fun h0 => hv0 (G.injective_balCocycle (SL2.aSL n) x
      (by rw [h0, Matrix.mulVec_zero]))
  rcases h r hr with h1 | h1
  · exact G.mem_slowB_of_rate hrate' h1
  · exact absurd hv (G.not_mem_slowB_of_rate hpos hrate' h1)

/-- **Thresholds around `±λ`**: for an exponent `0 < λ < 1` there are `δ > 0` and `m'` such that
almost every point is regular for `λ` with the slack `δ`, `dim H' = m'` and `dim L' = m' + k`, where
`k` is the multiplicity of `λ`; the growth sets at `-λ ∓ δ` are `H'` and `L'`; and
`E^λ = L ∩ (H')^⊥` ("only opposite exponents pair nontrivially", tex 1156–1158), where `E^λ` is the
set of the vectors of forward exponent at most `λ` and backward exponent at most `-λ`.  (Compare
`exists_simplicityData`.) -/
theorem exists_threshold (hMET : METStatement)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (G : Cover (g := g) (κ := κ) μ)
    (Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) (hc : G.ChartComparison Sp)
    (i : Fin Sp.p) (h0 : 0 < Sp.χ i) (h1 : Sp.χ i < 1) :
    ∃ (δ : ℝ) (m' : ℕ), 0 < δ ∧ 2 * δ < Sp.χ i ∧
      (∀ᵐ x ∂μ, x ∈ flagSet G (-Sp.χ i - δ) (-Sp.χ i + δ) m' (Sp.k i)) ∧
      (∀ᵐ x ∂μ, RegularAt G (Sp.χ i) δ x) ∧
      ∀ᵐ x ∂μ, slowSub G (-Sp.χ i - δ) x = slowLt G (-Sp.χ i) x ∧
        slowSub G (-Sp.χ i + δ) x = slowSub G (-Sp.χ i) x ∧
        ∀ v, v ∈ slowSub G (Sp.χ i) x ⊓ bslowSub G (-Sp.χ i) x ↔ v ∈ bslowSub G (-Sp.χ i) x ∧
          ∀ w ∈ slowLt G (-Sp.χ i) x, v ⬝ᵥ (G.V.Jb *ᵥ w) = 0 := by
  classical
  have hprob : IsProbabilityMeasure μ := hμ.2.1
  have hne : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨DB⟩ := G.nonempty_metData hMET hμ
  have hspec := ae_balanced_spectrum hMET hμ G Sp hc DB
  have hsymm := KZ.symm_of_met hMET hμ Sp (G.hodgeFrames Sp hc)
  set lam := Sp.χ i with hlam
  -- a gap around `±lam`
  have hgap : ∀ a : ℝ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, Sp.χ j ≠ a → 2 * δ ≤ |Sp.χ j - a| := by
    intro a
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : Sp.χ j = a
    · exact Eventually.of_forall fun δ h => absurd hj h
    · have h2 : 0 < |Sp.χ j - a| / 2 := by
        have := abs_pos.2 (sub_ne_zero.2 hj); positivity
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds h2)] with δ hδ _
      linarith
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hlt1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < lam / 2 :=
    nhdsWithin_le_nhds (gt_mem_nhds (half_pos h0))
  have hlt2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 - lam :=
    nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.2 h1))
  obtain ⟨δ, hδ, hg1, hg2, hδ1, hδ2⟩ :=
    (hpos.and ((hgap lam).and ((hgap (-lam)).and (hlt1.and hlt2)))).exists
  have hδ0 : 0 < δ := hδ
  have hδlam : 2 * δ < lam := by linarith
  -- every exponent on `B` is an exponent on `𝒱_a`
  have hval : ∀ x, x ∈ DB.Δ → (∀ φ : ℝ → ℝ, ∑ i, (Sp.k i : ℝ) * φ (Sp.χ i) =
      ∑ r ∈ Finset.range (DB.s x), (Module.finrank ℝ (DB.W x r) : ℝ) * φ (DB.lam x r) +
        φ (-1) + φ 1) → ∀ r < DB.s x, ∃ j, Sp.χ j = DB.lam x r := by
    intro x hx hid r hr
    by_contra hno
    push Not at hno
    have h2 := hid fun v => if v = DB.lam x r then 1 else 0
    rw [Finset.sum_eq_zero fun j _ => by simp [hno j]] at h2
    have h3 : (1 : ℝ) ≤ Module.finrank ℝ (DB.W x r) := by
      exact_mod_cast Submodule.one_le_finrank_iff.2 (DB.W_ne_bot hx hr)
    have h4 := Finset.single_le_sum (f := fun r' => (Module.finrank ℝ (DB.W x r') : ℝ) *
      (if DB.lam x r' = DB.lam x r then (1 : ℝ) else 0)) (fun r' _ =>
        mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num)) (Finset.mem_range.2 hr)
    simp only [ite_true, mul_one] at h4
    have h5 : ∀ v : ℝ, (0 : ℝ) ≤ if v = DB.lam x r then 1 else 0 := fun v => by
      split_ifs <;> norm_num
    linarith [h5 (-1), h5 1]
  have hreg : ∀ᵐ x ∂μ, RegularAt G lam δ x := by
    filter_upwards [hspec] with x ⟨hx, hid⟩
    refine regularAt_of_metData DB hx hδ0 hδlam (fun r hr => ?_) (fun r hr => ?_)
    · obtain ⟨j, hj⟩ := hval x hx hid r hr
      by_cases hjl : Sp.χ j = lam
      · exact Or.inr (Or.inl (hj ▸ hjl))
      · have h2 := hg1 j hjl
        rw [hj] at h2
        rcases le_abs.1 h2 with h | h
        · exact Or.inr (Or.inr (by linarith))
        · exact Or.inl (by linarith)
    · obtain ⟨j, hj⟩ := hval x hx hid r hr
      by_cases hjl : Sp.χ j = -lam
      · exact Or.inr (Or.inl (hj ▸ hjl))
      · have h2 := hg2 j hjl
        rw [hj] at h2
        rcases le_abs.1 h2 with h | h
        · exact Or.inr (Or.inr (by linarith))
        · exact Or.inl (by linarith)
  -- the dimensions of the growth sets
  let cnt : ℝ → ℝ := fun c => ∑ j, (Sp.k j : ℝ) * if Sp.χ j < c then 1 else 0
  have hdimc : ∀ c : ℝ, -1 < c → c < 1 → (∀ j, Sp.χ j ≠ c) → ∀ᵐ x ∂μ,
      (Module.finrank ℝ (slowSub G c x) : ℝ) = cnt c - 1 := by
    intro c hc1 hc2 hcj
    filter_upwards [hspec] with x ⟨hx, hid⟩
    rw [finrank_slowSub DB hx fun r hr h => by
      obtain ⟨j, hj⟩ := hval x hx hid r hr
      exact hcj j (hj.trans h)]
    have h2 := hid fun v => if v < c then 1 else 0
    simp only [hc1, ite_true, not_lt.2 hc2.le, ite_false, add_zero] at h2
    show _ = (∑ j, (Sp.k j : ℝ) * if Sp.χ j < c then 1 else 0) - 1
    rw [h2, Finset.sum_filter]
    push_cast
    rw [add_sub_cancel_right]
    exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
  have hrev : Sp.χ (Fin.rev i) = -lam := (hsymm i).1
  have hcH : ∀ j, Sp.χ j ≠ -lam - δ := fun j hj => by
    have h2 := hg2 j (by rw [hj]; linarith)
    rw [hj, show -lam - δ - -lam = -δ by ring, abs_neg, abs_of_pos hδ0] at h2
    linarith
  have hcL : ∀ j, Sp.χ j ≠ -lam + δ := fun j hj => by
    have h2 := hg2 j (by rw [hj]; linarith)
    rw [hj, show -lam + δ - -lam = δ by ring, abs_of_pos hδ0] at h2
    linarith
  have hcnt : cnt (-lam + δ) = cnt (-lam - δ) + Sp.k i := by
    have h2 : (Sp.k i : ℝ) = ∑ j, (Sp.k j : ℝ) * if j = Fin.rev i then 1 else 0 := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [(hsymm i).2]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_add]
    congr 1
    by_cases hj : j = Fin.rev i
    · subst hj
      rw [hrev, ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_left rfl, zero_add]
    · have hj' : Sp.χ j ≠ -lam := fun h => hj (Sp.χ_anti.injective (h.trans hrev.symm))
      have h3 := hg2 j hj'
      rw [ite_eq_right hj, add_zero]
      rcases le_abs.1 h3 with h | h
      · rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
      · rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]
  have hH := hdimc (-lam - δ) (by linarith) (by linarith) hcH
  have hL := hdimc (-lam + δ) (by linarith) (by linarith) hcL
  obtain ⟨x₀, hx₀⟩ := hH.exists
  refine ⟨δ, Module.finrank ℝ (slowSub G (-lam - δ) x₀), hδ0, hδlam, ?_, hreg, ?_⟩
  · filter_upwards [hH, hL] with x h2 h3
    refine ⟨by exact_mod_cast h2.trans hx₀.symm, ?_⟩
    have h4 : (Module.finrank ℝ (slowSub G (-lam + δ) x) : ℝ) =
        Module.finrank ℝ (slowSub G (-lam - δ) x₀) + Sp.k i := by rw [h3, hx₀, hcnt]; ring
    exact_mod_cast h4
  · filter_upwards [hspec, hreg] with x ⟨hx, hid⟩ hr₀
    have key : ∀ r < DB.s x, DB.lam x r ≤ -lam - 2 * δ ∨ DB.lam x r = -lam ∨
        -lam + 2 * δ ≤ DB.lam x r := fun r hr => by
      obtain ⟨j, hj⟩ := hval x hx hid r hr
      by_cases hjl : Sp.χ j = -lam
      · exact Or.inr (Or.inl (hj ▸ hjl))
      · have h2 := hg2 j hjl
        rw [hj] at h2
        rcases le_abs.1 h2 with h | h
        · exact Or.inr (Or.inr (by linarith))
        · exact Or.inl (by linarith)
    have hLt : slowLt G (-lam) x ≤ slowSub G (-lam - δ) x := fun v hv => by
      obtain ⟨c', hc', hv'⟩ := mem_slowLt.1 hv
      refine slowSub_le_of_gap DB hx (c := c') (fun r hr => ?_) hv'
      rcases key r hr with h | h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
      · exact Or.inr (by linarith)
    have hLt' : slowSub G (-lam - δ) x ≤ slowLt G (-lam) x := fun v hv =>
      mem_slowLt.2 ⟨_, by linarith, hv⟩
    refine ⟨le_antisymm hLt' hLt, le_antisymm (slowSub_le_of_gap DB hx fun r hr => ?_)
      (slowSub_mono (by linarith) x), fun v => ⟨fun hv => ⟨hv.2, fun w hw => ?_⟩, fun hv =>
        ⟨?_, hv.1⟩⟩⟩
    · rcases key r hr with h | h | h
      · exact Or.inl (by linarith)
      · exact Or.inl h.le
      · exact Or.inr (by linarith)
    · exact form_eq_zero_of_slow (by linarith) hv.1 (hLt hw)
    · -- the part of `v` in `H` is orthogonal to everything
      obtain ⟨s, hs, h, hh, rfl⟩ := Submodule.mem_sup.1 (hr₀.transH (Submodule.mem_top (x := v)))
      have htop : ⊤ ≤ slowSub G (-lam - δ) x ⊔ bslowSub G lam x := by
        refine top_le_of_W DB hx fun r hr => ?_
        rcases key r hr with h | h | h
        · exact le_sup_of_le_left (W_le_slowSub DB hx (by linarith))
        · exact le_sup_of_le_right (W_le_bslowSub DB hx (by linarith))
        · exact le_sup_of_le_right (W_le_bslowSub DB hx (by linarith))
      have h0' : h = 0 := eq_zero_of_form htop (fun w hw => ?_)
        fun w hw => form_eq_zero_of_bslow (by linarith) hw hh
      · rw [h0', add_zero]; exact hs
      · have e1 := hv.2 w (hLt' hw)
        have e2 := form_eq_zero_of_slow (G := G) (x := x) (by linarith) hs hw
        rw [add_dotProduct, e2, zero_add] at e1
        rw [form_swap, e1, neg_zero]

/-! ### The equivariant family -/

section Family

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {N m' k : ℕ}

/-- (D) **an equivariant family of probability measures on `ℙ(L/H)`** (tex 1168–1177: "Choose a
measurable `a_t`-equivariant family of probability measures on `ℙ(E^λ)` over `μ`, also equivariant
under `-I`"), read in `L/H ≅ E^λ` in the frame `Φ` of `H ⊂ L`, on the unit sphere:
`qCoc (C g x) (Φ x) (Φ (g x))` is the matrix of the map `L/H → L/H` that `C(g, x)` induces, and
`sphAct` its action on the directions.  The measures are antipodally symmetric (`symm`), which is
the same as a measure on the projective space. -/
structure IsDirectionFamily (μ : Measure Ω) (C : SL(2, ℝ) → Ω → Matrix (Fin N) (Fin N) ℝ)
    (Φ : Ω → Matrix (Fin N) (Fin m' ⊕ Fin k) ℝ) (κ : Kernel Ω (Sph k)) : Prop where
  markov : IsMarkovKernel κ
  diag : ∀ t : ℝ, ∀ᵐ x ∂μ,
    (κ x).map (sphAct (qCoc (C (SL2.aSL t) x) (Φ x) (Φ (SL2.aSL t • x)))) = κ (SL2.aSL t • x)
  neg : ∀ᵐ x ∂μ,
    (κ x).map (sphAct (qCoc (C (-1) x) (Φ x) (Φ ((-1 : SL(2, ℝ)) • x)))) = κ ((-1 : SL(2, ℝ)) • x)
  symm : ∀ x, (κ x).map (sphAct (-1 : Matrix (Fin k) (Fin k) ℝ)) = κ x

open Classical in
/-- **Such a family exists** (tex 1170–1177), for the frames `Φ` of a flag that is equivariant under
`a_t` and `-1` on an invariant conull set `R` -/
theorem exists_directionFamily (hk : 0 < k) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (pres : ∀ h : SL(2, ℝ), MeasurePreserving (fun x : Ω => h • x) μ μ)
    (meas_a : Measurable fun p : ℝ × Ω => SL2.aSL p.1 • p.2)
    (C : SL(2, ℝ) → Ω → Matrix (Fin N) (Fin N) ℝ) (C_one : ∀ x, C 1 x = 1)
    (C_mul : ∀ g h x, C (g * h) x = C g (h • x) * C h x)
    (C_meas_a : Measurable fun p : ℝ × Ω => C (SL2.aSL p.1) p.2) (C_meas_neg : Measurable (C (-1)))
    (Φ : Ω → Matrix (Fin N) (Fin m' ⊕ Fin k) ℝ) (Φ_meas : Measurable Φ)
    (Φ_inj : ∀ x, Function.Injective (Φ x).mulVec) (R : Set Ω) (hR : MeasurableSet R)
    (hRae : ∀ᵐ x ∂μ, x ∈ R) (hRa : ∀ t : ℝ, ∀ x ∈ R, SL2.aSL t • x ∈ R)
    (hRn : ∀ x ∈ R, (-1 : SL(2, ℝ)) • x ∈ R)
    (Φ_a : ∀ t, ∀ x ∈ R, ∃ gh y gl, IsUnit (gh : Matrix (Fin m') (Fin m') ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      C (SL2.aSL t) x * Φ x = Φ (SL2.aSL t • x) * frameChange gh y gl)
    (Φ_neg : ∀ x ∈ R, ∃ gh y gl, IsUnit (gh : Matrix (Fin m') (Fin m') ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      C (-1) x * Φ x = Φ ((-1 : SL(2, ℝ)) • x) * frameChange gh y gl) :
    ∃ κ : Kernel Ω (Sph k), IsDirectionFamily μ C Φ κ := by
  let D : SL(2, ℝ) → Ω → Matrix (Fin k) (Fin k) ℝ := fun g x =>
    if x ∈ R then qCoc (C g x) (Φ x) (Φ (g • x)) else 1
  have Dm : ∀ {g x}, x ∈ R → D g x = qCoc (C g x) (Φ x) (Φ (g • x)) := fun hx => ite_eq_left hx
  have Dn : ∀ {g x}, x ∉ R → D g x = 1 := fun hx => ite_eq_right hx
  let Eq : SL(2, ℝ) → Prop := fun g => (∀ x, g • x ∈ R ↔ x ∈ R) ∧ ∀ x ∈ R, ∃ gh y gl,
    IsUnit (gh : Matrix (Fin m') (Fin m') ℝ).det ∧ IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      C g x * Φ x = Φ (g • x) * frameChange gh y gl
  have Deq : ∀ {g x gh y gl}, x ∈ R → C g x * Φ x = Φ (g • x) * frameChange gh y gl →
      D g x = gl := fun hx h => by rw [Dm hx]; exact qCoc_eq_of_frameChange (Φ_inj _) h
  have hdet : ∀ {g}, Eq g → ∀ x, IsUnit (D g x).det := fun {g} hg x => by
    by_cases hx : x ∈ R
    · obtain ⟨gh, y, gl, -, hgl, e⟩ := hg.2 x hx
      rwa [Deq hx e]
    · rw [Dn hx, Matrix.det_one]; exact isUnit_one
  have hmul : ∀ {g h}, Eq g → Eq h → ∀ x, D (g * h) x = D g (h • x) * D h x := by
    intro g h hg hh x
    by_cases hx : x ∈ R
    · obtain ⟨gh₁, y₁, gl₁, -, -, e₁⟩ := hh.2 x hx
      obtain ⟨gh₂, y₂, gl₂, -, -, e₂⟩ := hg.2 (h • x) ((hh.1 x).2 hx)
      rw [Deq hx e₁, Deq ((hh.1 x).2 hx) e₂]
      refine Deq hx (gh := gh₂ * gh₁) (y := gh₂ * y₁ + y₂ * gl₁) ?_
      rw [C_mul, mul_smul, Matrix.mul_assoc, e₁, ← Matrix.mul_assoc, e₂, Matrix.mul_assoc,
        frameChange_mul]
    · rw [Dn hx, Dn hx, Dn fun h' => hx ((hh.1 x).1 h'), Matrix.mul_one]
  have hone : ∀ x, D 1 x = 1 := fun x => by
    by_cases hx : x ∈ R
    · refine Deq hx (gh := 1) (y := 0) ?_
      rw [C_one, one_smul, frameChange_one, Matrix.one_mul, Matrix.mul_one]
    · exact Dn hx
  have hneg2 : ∀ x : Ω, (-1 : SL(2, ℝ)) • (-1 : SL(2, ℝ)) • x = x := fun x => by
    rw [← mul_smul, neg_mul_neg, one_mul, one_smul]
  have hEa : ∀ t, Eq (SL2.aSL t) := fun t => ⟨fun x => ⟨fun h => by
    have := hRa (-t) _ h
    rwa [← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul] at this, hRa t x⟩, Φ_a t⟩
  have hEn : Eq (-1) := ⟨fun x => ⟨fun h => by
    have := hRn _ h
    rwa [hneg2] at this, hRn x⟩, Φ_neg⟩
  obtain ⟨κ, hκM, hκa, hκneg, hκsymm⟩ := exists_equivariant_kernel μ hk
    (fun t x => SL2.aSL t • x) meas_a (fun x => by rw [SL2.aSL_zero, one_smul])
    (fun s t x => by rw [← SL2.aSL_mul, mul_smul]) (fun t => pres (SL2.aSL t))
    (fun t x => D (SL2.aSL t) x)
    (Measurable.ite (hR.preimage measurable_snd) (measurable_qCoc C_meas_a
      (Φ_meas.comp measurable_snd) (Φ_meas.comp meas_a)) measurable_const)
    (fun t => hdet (hEa t)) (fun s t x => by rw [← SL2.aSL_mul, hmul (hEa s) (hEa t)])
    (fun x => (-1 : SL(2, ℝ)) • x) (pres (-1)).measurable hneg2 (pres (-1))
    (fun t x => by rw [← mul_smul, SL2.neg_one_mul_comm, mul_smul])
    (D (-1)) (Measurable.ite hR (measurable_qCoc C_meas_neg Φ_meas
      (Φ_meas.comp (pres (-1)).measurable)) measurable_const) (hdet hEn)
    (fun x => by rw [← hmul hEn hEn, neg_mul_neg, one_mul, hone])
    (fun t x => by rw [← hmul (hEa t) hEn, ← hmul hEn (hEa t), SL2.neg_one_mul_comm])
  refine ⟨κ, hκM, fun t => ?_, ?_, hκsymm⟩
  · filter_upwards [hκa t, hRae] with x hx hr
    rwa [Dm hr] at hx
  · filter_upwards [hκneg, hRae] with x hx hr
    rwa [Dm hr] at hx

end Family

/-! ### The flags -/

/-- **The flags of the exponent `λ` and the premises of Lemma 3.3** (tex 1146–1195), for a measure
`μ` with a marked cover `G`.  `λ = χ_i`, `0 < λ < 1`, is an exponent of multiplicity `k = k_i`.
There are measurable families of frames, of rank `m' + k`,

* `Φ` of the backward growth flag `H ⊂ L`, `L = ⊕_{α ≥ λ} E^α` (backward exponent `≤ -λ`),
  `H = ⊕_{α > λ} E^α` (backward exponent `< -λ`);
* `Φ'` of the forward growth flag `H' ⊂ L'`, `L' = ⊕_{α ≤ -λ} E^α`, `H' = ⊕_{α < -λ} E^α`,

almost everywhere; there is an equivariant family `κ` on `ℙ(L/H)`; and with **every** such family
these frames form a `FlagPairSetup`: the equivariance of the flags under the triangular groups,
their transversality, the bounds of the quotient cocycles along the unipotent groups and the single
exponent of each quotient are proved here and not assumed.  Also `E^λ = L ∩ (H')^⊥` almost
everywhere. -/
theorem exists_flagFrames (hMET : METStatement)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (G : Cover (g := g) (κ := κ) μ)
    (Sp : KZ.Spectrum (g := g) (m := m) (κ := κ) A μ) (hc : G.ChartComparison Sp)
    (i : Fin Sp.p) (h0 : 0 < Sp.χ i) (h1 : Sp.χ i < 1) :
    ∃ (m' : ℕ) (Φ Φ' : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin m' ⊕ Fin (Sp.k i)) ℝ),
      Measurable Φ ∧ Measurable Φ' ∧
      (∀ᵐ x ∂μ, IsFlagFrame (Φ x) (bslowLt G (-Sp.χ i) x) (bslowSub G (-Sp.χ i) x)) ∧
      (∀ᵐ x ∂μ, IsFlagFrame (Φ' x) (slowLt G (-Sp.χ i) x) (slowSub G (-Sp.χ i) x)) ∧
      (∀ᵐ x ∂μ, ∀ v, v ∈ slowSub G (Sp.χ i) x ⊓ bslowSub G (-Sp.χ i) x ↔
        v ∈ bslowSub G (-Sp.χ i) x ∧ ∀ w ∈ slowLt G (-Sp.χ i) x, v ⬝ᵥ (G.V.Jb *ᵥ w) = 0) ∧
      (∃ κ' : Kernel (unitAreaLocus A) (Sph (Sp.k i)),
        IsDirectionFamily μ G.balCocycle Φ κ') ∧
      ∀ κ' : Kernel (unitAreaLocus A) (Sph (Sp.k i)), IsDirectionFamily μ G.balCocycle Φ κ' →
        ∃ P : FlagPairSetup (unitAreaLocus A) (G.V.N - 2) m' (Sp.k i),
          P.μ = μ ∧ P.J = G.V.Jb ∧ P.A = G.balCocycle ∧ P.Φ = Φ ∧ P.Φ' = Φ' ∧ P.κ = κ' := by
  obtain ⟨δ, p, hδ, hlam, hdim, hreg, hsub⟩ := exists_threshold hMET hμ G Sp hc i h0 h1
  have hk : 0 < Sp.k i := Sp.k_pos i
  set lam := Sp.χ i
  set k := Sp.k i
  have hprob : IsProbabilityMeasure μ := hμ.2.1
  have hne : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
  have hinv : ∀ h : SL(2, ℝ), MeasurePreserving (fun x : unitAreaLocus A => h • x) μ μ :=
    fun h => ⟨(continuous_const_smul h).measurable,
      Thm18.hinvR_of_affine (g := g) (κ := κ) μ hμ h⟩
  obtain ⟨Φ, hΦm, horth, hiso, hΦ⟩ := exists_flagFrame (G := G) (cH := -lam - δ) (cL := -lam + δ)
    (by linarith) (by linarith) p k hdim.exists
  have hrq : ∀ᵐ x ∂μ, rq • x ∈ flagSet G (-lam - δ) (-lam + δ) p k :=
    (hinv rq).quasiMeasurePreserving.ae hdim
  have hregrq : ∀ᵐ x ∂μ, RegularAt G lam δ (rq • x) :=
    (hinv rq).quasiMeasurePreserving.ae hreg
  have hD := measurableSet_flagSet (G := G) (-lam - δ) (-lam + δ) p k
  have hrqm : Measurable fun x : unitAreaLocus A => rq • x := (continuous_const_smul rq).measurable
  have ha : ∀ t : ℝ, (SL2.aSL t).1 0 1 = 0 := fun t => by simp [SL2.aSL, SL2.a]
  have hub : ∀ s : ℝ, (SL2.ubarSL s).1 0 1 = 0 := fun s => by simp [SL2.ubarSL, SL2.ubar]
  have hneg : (-1 : SL(2, ℝ)).1 0 1 = 0 := by simp
  have ea : ∀ t : ℝ, rq * SL2.aSL t = SL2.aSL (-t) * rq := fun t => by
    rw [rq_aSL, neg_neg]
  have en : rq * (-1 : SL(2, ℝ)) = -1 * rq := (SL2.neg_one_mul_comm _).symm
  have hjoint := Sat6.measurable_balCocycle_joint G
  have hsubrq : ∀ᵐ x ∂μ, slowSub G (-lam - δ) (rq • x) = slowLt G (-lam) (rq • x) ∧
      slowSub G (-lam + δ) (rq • x) = slowSub G (-lam) (rq • x) :=
    ((hinv rq).quasiMeasurePreserving.ae hsub).mono fun x hx => ⟨hx.1, hx.2.1⟩
  have hRa : ∀ t : ℝ, ∀ x, rq • x ∈ flagSet G (-lam - δ) (-lam + δ) p k →
      rq • SL2.aSL t • x ∈ flagSet G (-lam - δ) (-lam + δ) p k := fun t x hx => by
    rw [← rq_smul (ea t)]; exact smul_mem_flagSet (ha _) hx
  have hRn : ∀ x, rq • x ∈ flagSet G (-lam - δ) (-lam + δ) p k →
      rq • (-1 : SL(2, ℝ)) • x ∈ flagSet G (-lam - δ) (-lam + δ) p k := fun x hx => by
    rw [← rq_smul en]; exact smul_mem_flagSet hneg hx
  have hmeasA := ((SL2.continuous_aSL.comp continuous_fst).smul
    (continuous_snd (X := ℝ) (Y := unitAreaLocus A))).measurable
  have hCa : Measurable fun p : ℝ × unitAreaLocus A => G.balCocycle (SL2.aSL p.1) p.2 :=
    hjoint.comp ((SL2.continuous_aSL.measurable.comp measurable_fst).prodMk measurable_snd)
  refine ⟨p, bk Φ, Φ, bk_meas hΦm, hΦm, ?_, ?_,
    hsub.mono fun x hx => hx.2.2, ?_, fun κ' hκ => ?_⟩
  · filter_upwards [hrq, hsubrq] with x hx hs
    have hf := hΦ _ hx
    rw [hs.1, hs.2] at hf
    have hback : ∀ (v : Fin (G.V.N - 2) → ℝ) {T : Submodule ℝ (Fin (G.V.N - 2) → ℝ)} {ι : Type}
        [Fintype ι] (M : Matrix (Fin (G.V.N - 2)) ι ℝ), LinearMap.range M.mulVecLin = T →
        (v ∈ LinearMap.range ((G.balCocycle rq x)ᵀ * M).mulVecLin ↔
          G.balCocycle rq x *ᵥ v ∈ T) := by
      rintro v T ι _ M rfl
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨c, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          ← Matrix.mul_assoc, rq_orth', Matrix.one_mul]
      · rintro ⟨c, hc⟩
        refine ⟨c, ?_⟩
        rw [Matrix.mulVecLin_apply] at hc ⊢
        rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_mulVec, rq_orth, Matrix.one_mulVec]
    refine ⟨bk_orth horth x, ?_, ?_⟩
    · ext v
      rw [mem_bslowLt, ← hback v _ hf.spanH]
      rfl
    · ext v
      rw [mem_bslowSub, ← hback v _ hf.spanL]
      rfl
  · filter_upwards [hdim, hsub] with x hx hs
    have hf := hΦ _ hx
    rwa [hs.1, hs.2.1] at hf
  · exact exists_directionFamily hk μ hinv hmeasA G.balCocycle G.balCocycle_one G.balCocycle_mul
      hCa (G.measurable_balCocycle _) (bk Φ) (bk_meas hΦm)
      (fun x => injective_of_orth (bk_orth horth x))
      {x | rq • x ∈ flagSet G (-lam - δ) (-lam + δ) p k} (hrqm hD) hrq hRa hRn
      (fun t x hx => bk_frame hΦ (ea t) (ha _) hx) (fun x hx => bk_frame hΦ en hneg hx)
  · refine ⟨{
      μ := μ
      prob := hprob
      pres := hinv
      meas_a := ((SL2.continuous_aSL.comp continuous_fst).smul continuous_snd).measurable
      meas_u := ((SL2.continuous_uSL.comp continuous_fst).smul continuous_snd).measurable
      meas_ubar := ((SL2.continuous_ubarSL.comp continuous_fst).smul continuous_snd).measurable
      J := G.V.Jb
      J_anti := G.V.Jb_anti
      J_det := Matrix.isUnit_det_of_left_inverse G.V.Jb_orth
      A := G.balCocycle
      A_one := G.balCocycle_one
      A_mul := G.balCocycle_mul
      A_symp := G.balCocycle_symp
      A_meas_a := hjoint.comp
        ((SL2.continuous_aSL.measurable.comp measurable_fst).prodMk measurable_snd)
      A_meas_u := hjoint.comp
        ((SL2.continuous_uSL.measurable.comp measurable_fst).prodMk measurable_snd)
      A_meas_ubar := hjoint.comp
        ((SL2.continuous_ubarSL.measurable.comp measurable_fst).prodMk measurable_snd)
      A_meas_neg := G.measurable_balCocycle _
      Φ := bk Φ
      Φ' := Φ
      Φ_meas := bk_meas hΦm
      Φ'_meas := hΦm
      Φ_iso := bk_iso hiso
      Φ'_iso := hiso
      Φ_inj := fun x => injective_of_orth (bk_orth horth x)
      Φ'_inj := fun x => injective_of_orth (horth x)
      reg := {x | rq • x ∈ flagSet G (-lam - δ) (-lam + δ) p k}
      reg_meas := hrqm hD
      reg_ae := hrq
      reg_a := fun t x hx => by
        show rq • SL2.aSL t • x ∈ flagSet G (-lam - δ) (-lam + δ) p k
        rw [← rq_smul (ea t)]; exact smul_mem_flagSet (ha _) hx
      reg_u := fun s x hx => by
        show rq • SL2.uSL s • x ∈ flagSet G (-lam - δ) (-lam + δ) p k
        rw [← rq_smul (rq_uSL s)]; exact smul_mem_flagSet (hub _) hx
      reg_neg := fun x hx => by
        show rq • (-1 : SL(2, ℝ)) • x ∈ flagSet G (-lam - δ) (-lam + δ) p k
        rw [← rq_smul en]; exact smul_mem_flagSet hneg hx
      reg' := flagSet G (-lam - δ) (-lam + δ) p k
      reg'_meas := hD
      reg'_ae := hdim
      reg'_a := fun t x hx => smul_mem_flagSet (ha _) hx
      reg'_ubar := fun s x hx => smul_mem_flagSet (hub _) hx
      reg'_neg := fun x hx => smul_mem_flagSet hneg hx
      Φ_a := fun t x hx => bk_frame hΦ (ea t) (ha _) hx
      Φ_u := fun s x hx => bk_frame hΦ (rq_uSL s) (hub _) hx
      Φ_neg := fun x hx => bk_frame hΦ en hneg hx
      Φ'_a := fun t x hx => frame_lower hΦ (ha _) hx
      Φ'_ubar := fun s x hx => frame_lower hΦ (hub _) hx
      Φ'_neg := fun x hx => frame_lower hΦ hneg hx
      transverse := ?_
      D_u_bdd := ?_
      D_a_sub := ?_
      D'_ubar_bdd := ?_
      D'_a_sub := ?_
      κ := κ'
      markov := hκ.markov
      κ_a := hκ.diag
      κ_neg := hκ.neg
      κ_symm := hκ.symm }, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · -- transversality
      filter_upwards [hdim, hrq, hreg] with x hx hx' hr
      refine blocks_isUnit (fun c hc => ?_) (fun c hc => ?_)
      · have hv : Φ x *ᵥ Sum.elim c 0 ∈ slowSub G (-lam - δ) x := by
          rw [← (hΦ x hx).spanH, ← LabelGenFlags.submatrix_inl_mulVec]; exact ⟨c, rfl⟩
        have h0 : Φ x *ᵥ Sum.elim c 0 = 0 := eq_zero_of_form hr.transH
          (fun w hw => form_eq_zero_of_slow (by linarith) hw hv) (fun w hw => by
            obtain ⟨c', rfl⟩ := exists_bk_H hΦ hx' hw
            refine mulVec_dot_eq_zero fun s => ?_
            rcases s with i | i
            · exact Or.inr (hc i)
            · exact Or.inl rfl)
        have h1 := injective_of_orth (horth x) (h0.trans (Matrix.mulVec_zero _).symm)
        funext i
        exact congrFun h1 (Sum.inl i)
      · have hv : Φ x *ᵥ c ∈ slowSub G (-lam + δ) x := by
          rw [← (hΦ x hx).spanL]; exact ⟨c, rfl⟩
        have h0 : Φ x *ᵥ c = 0 := eq_zero_of_form hr.transL
          (fun w hw => form_eq_zero_of_slow (by linarith) hw hv) (fun w hw => by
            obtain ⟨c', rfl⟩ := exists_bk_L hΦ hx' hw
            exact mulVec_dot_eq_zero fun s => Or.inr (hc s))
        exact injective_of_orth (horth x) (h0.trans (Matrix.mulVec_zero _).symm)
    · refine ⟨((k : ℝ) * (k * 9)) * (k * (k * 9)), fun s hs x _ => ?_⟩
      have hu : ∀ {s : ℝ}, |s| ≤ 4 → ∀ y z : unitAreaLocus A,
          absSum (qCoc (G.balCocycle (SL2.uSL s) y) (bk Φ y) (bk Φ z)) ≤ (k : ℝ) * (k * 9) := by
        intro s hs y z
        refine absSum_le_of_entry fun i j => ?_
        rw [qCoc_apply (bk_orth horth _)]
        refine (SpecBridge.abs_dot_le_eucl _ _).trans ?_
        rw [eucl_col_of_orth (bk_orth horth _), one_mul]
        refine (eucl_uSL_le hs y _).trans ?_
        rw [eucl_col_of_orth (bk_orth horth _), mul_one]
      have hs4 : |s| ≤ 4 := by rw [abs_of_nonneg hs.1]; linarith [hs.2]
      exact mul_le_mul (hu hs4 _ _) (hu (by rwa [abs_neg]) _ _) (absSum_nonneg _) (by positivity)
    · filter_upwards [hrq, hregrq] with x hx hr
      refine (quot_subexp hΦ hk hx hr).congr fun j => ?_
      rw [bk_qCoc horth (ea (tj j))]
    · refine ⟨((k : ℝ) * (k * 9)) * (k * (k * 9)), fun s hs x _ => ?_⟩
      have hs4 : |s| ≤ 4 := by rw [abs_of_nonneg hs.1]; linarith [hs.2]
      exact mul_le_mul (quot_bounded horth hs4 _ _) (quot_bounded horth (by rwa [abs_neg]) _ _)
        (absSum_nonneg _) (by positivity)
    · filter_upwards [hdim, hreg] with x hx hr
      exact quot_subexp hΦ hk hx hr

end Sat7
end RationalBilliards
