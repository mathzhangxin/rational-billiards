/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec12_Closing.ProductBoxRegular

/-!
# The equicontinuity step of Lemma 12.1

"Compare `y, y'` at the same `p`. If one terminal point is in `supp f`, start at that endpoint. By
the compact endpoint bound of Lemma 5.2, the change of the terminal second row in its chart is at
most `C e^{-t} e^{t} ‖y - y'‖`. … Thus continuation in a finite collection of enlarged terminal
charts justifies the comparison uniformly": the leaf averages of a compactly supported function
over a box are equicontinuous, uniformly in the time (Lemma 12.1). Paper: tex 5020–5033.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace RationalBilliards
namespace Sat9Box

open Dynamics Moduli Thm18 SectionToBox

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- the bounded moves `a_1 r_θ` -/
noncomputable def mv (θ : ℝ) : SL(2, ℝ) := SL2.aSL 1 * SL2.rSL θ

lemma continuous_mv : Continuous mv := by
  have h : Continuous SL2.rSL := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [SL2.r] <;> fun_prop
  exact continuous_const.mul h

/-- the entry sum is submultiplicative on `2 × 2` matrices -/
lemma entrySum_mul (P Q : Matrix (Fin 2) (Fin 2) ℝ) :
    entrySum (P * Q) ≤ entrySum P * entrySum Q := entrySum_mul_le P Q

/-- the entry sums of the bounded moves and of their inverses are bounded -/
lemma exists_mv_bound : ∃ E > 0, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
    entrySum (mv θ).val ≤ E ∧ entrySum ((mv θ)⁻¹).val ≤ E := by
  have hc : Continuous fun P : SL(2, ℝ) => entrySum P.val := by
    unfold entrySum
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (continuous_subtypeVal.matrix_elem i j).abs
  obtain ⟨E, hE⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    (hc.comp continuous_mv).continuousOn
  obtain ⟨E', hE'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    (hc.comp continuous_mv.inv).continuousOn
  refine ⟨max 1 (max E E'), by positivity, fun θ hθ => ⟨?_, ?_⟩⟩
  · exact (le_abs_self _).trans ((hE θ hθ).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (le_abs_self _).trans ((hE' θ hθ).trans ((le_max_right _ _).trans (le_max_right _ _)))

lemma entrySum_aSL {t : ℝ} (ht : 0 ≤ t) : entrySum (SL2.aSL t).val ≤ 2 * Real.exp t := by
  have h : entrySum (SL2.aSL t).val = Real.exp t + Real.exp (-t) := by
    simp [entrySum, SL2.aSL, SL2.a, Fin.sum_univ_two, abs_of_pos, Real.exp_pos]
  rw [h]
  have : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
  linarith

/-- the lower bound of `r_Z` on compact subsets of `supp μ` (Section 2.3); it is the theorem
`Sat10Top.rsys_lb` -/
def SysLB (𝔐 : SurfaceModel g κ A) (μ : Measure (unitAreaLocus A)) : Prop :=
  ∀ K : Set (unitAreaLocus A), IsCompact K → K ⊆ μ.support → ∃ c > 0, ∀ x ∈ K, c ≤ rsys 𝔐 x

/-- the moved surfaces are uniformly thick, in the form used below -/
theorem SysLB.exists_thick (hlb : SysLB 𝔐 μ) (G : Cover (g := g) (κ := κ) μ) {K : Set G.Mt}
    (hK : IsCompact K) : ∃ c > 0, ∀ x ∈ G.pr '' K, ∃ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      c ≤ rsys 𝔐 (mv θ • x) := by
  have hc : IsCompact (G.pr '' ((fun z => mv 0 • z) '' K)) :=
    (hK.image (G.act_cont.comp (continuous_const.prodMk continuous_id))).image G.pr_cont
  obtain ⟨c, hc0, h⟩ := hlb _ hc (by rintro _ ⟨q, -, rfl⟩; exact G.pr_mem q)
  refine ⟨c, hc0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
  rw [← G.pr_smul]
  exact h _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩

/-- the shear bound (5.2), a field of the stratum inputs -/
def ShearBound (𝔐 : SurfaceModel g κ A) (G : Cover (g := g) (κ := κ) μ) : Prop :=
  ∃ Cs : ℝ, ∀ (h : SL(2, ℝ)) (p : G.Mt) (a : Fin G.V.N → ℝ),
    ((G.hs p - G.hs (h • p)) *ᵥ a) ⬝ᵥ ((G.hs p - G.hs (h • p)) *ᵥ a) *
        (rsys 𝔐 (G.pr p) * rsys 𝔐 (G.pr (h • p)) ^ 2) ^ 2 ≤
      (Cs * entrySum h.val * (rsys 𝔐 (G.pr p) + rsys 𝔐 (G.pr (h • p)))) ^ 2 *
        (a ⬝ᵥ (G.hodgeG p *ᵥ a))

lemma sq_add_dot {n : ℕ} (a b : Fin n → ℝ) : (a + b) ⬝ᵥ (a + b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := by
  have h : 0 ≤ (a - b) ⬝ᵥ (a - b) := by
    rw [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add] at h ⊢
  linarith

/-- **The compact endpoint bound** (Lemma 5.2 with Forni's bound; tex 5021–5025). -/
theorem exists_growth (hlb : SysLB 𝔐 μ) (G : Cover (g := g) (κ := κ) μ)
    (hsh : ShearBound 𝔐 G) {Kz L : Set G.Mt} (hKz : IsCompact Kz) (hL : IsCompact L) :
    ∃ C > 0, ∀ z ∈ Kz, ∀ t : ℝ, 0 ≤ t → ∀ γ : G.Γ, γ • SL2.aSL t • z ∈ L →
      ∀ v, G.harmQ (SL2.aSL t • z) v ≤ C * Real.exp (2 * t) * ‖v‖ ^ 2 := by
  obtain ⟨Cs, hCs⟩ := hsh
  obtain ⟨c, hc, hthick⟩ := hlb.exists_thick G (hKz.union hL)
  obtain ⟨E, hE, hmvE⟩ := exists_mv_bound
  -- the compact set of moved points
  set H : Set G.Mt := (fun x : ℝ × G.Mt => mv x.1 • x.2) ''
    (Icc (0 : ℝ) (2 * Real.pi) ×ˢ (Kz ∪ L)) with hHd
  have hHc : IsCompact H := (isCompact_Icc.prod (hKz.union hL)).image
    (G.act_cont.comp ((continuous_mv.comp continuous_fst).prodMk continuous_snd))
  obtain ⟨C₁, hC₁, hcmp⟩ := G.harmQ_comparable_on_compact ((Kz ∪ L) ∪ H)
    ((hKz.union hL).union hHc)
  set B := 2 * C₁ + 2 * ((|Cs| * (E * 2 * E)) ^ 2 * C₁ / (c * c ^ 2) ^ 2) with hB
  have hB0 : 0 < B := by positivity
  refine ⟨C₁ ^ 2 * (Real.exp 2 * C₁ + B), by positivity, fun z hz t ht γ hγ v => ?_⟩
  obtain ⟨θ₁, hθ₁, h₁⟩ := hthick (G.pr z) ⟨z, Or.inl hz, rfl⟩
  obtain ⟨θ₂, hθ₂, h₂⟩ := hthick _ ⟨_, Or.inr hγ, rfl⟩
  set k₁ := mv θ₁ with hk₁
  set k₂ := mv θ₂ with hk₂
  set z₁ := k₁ • z with hz₁
  set z₂ := k₂ • SL2.aSL t • z with hz₂
  set h := k₂ * SL2.aSL t * k₁⁻¹ with hh
  have hz₂h : z₂ = h • z₁ := by
    rw [hz₂, hz₁, hh, smul_smul, smul_smul, inv_mul_cancel_right]
  have hr₁ : c ≤ rsys 𝔐 (G.pr z₁) := by rw [hz₁, G.pr_smul]; exact h₁
  have hr₂ : c ≤ rsys 𝔐 (G.pr z₂) := by
    rw [hz₂, G.pr_smul]
    rwa [G.pr_deck] at h₂
  have hz₁H : z₁ ∈ (Kz ∪ L) ∪ H := Or.inr ⟨(θ₁, z), ⟨hθ₁, Or.inl hz⟩, rfl⟩
  have hv0 : 0 ≤ ‖v‖ ^ 2 := by positivity
  have hexp : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  -- comparison of the endpoint with the moved endpoint
  have hcompare : G.harmQ (SL2.aSL t • z) v ≤ C₁ ^ 2 * G.harmQ z₂ v := by
    have h1 := (hcmp _ (Or.inl (Or.inr hγ)) (G.ρ γ v)).2
    have h2 := (hcmp (k₂ • γ • SL2.aSL t • z)
      (Or.inr ⟨(θ₂, γ • SL2.aSL t • z), ⟨hθ₂, Or.inr hγ⟩, rfl⟩) (G.ρ γ v)).1
    rw [G.harmQ_deck] at h1
    rw [← G.deck_comm, G.harmQ_deck] at h2
    calc _ ≤ C₁ * ‖G.ρ γ v‖ ^ 2 := h1
      _ ≤ C₁ * (C₁ * G.harmQ z₂ v) := by gcongr
      _ = _ := by ring
  -- the absolute part
  have habs : G.V.quad (G.hodgeG z₂) v ≤ Real.exp 2 * C₁ * Real.exp (2 * t) * ‖v‖ ^ 2 := by
    have h1 : G.V.quad (G.hodgeG z₂) v ≤ Real.exp 2 * G.V.quad (G.hodgeG (SL2.aSL t • z)) v := by
      have h2 := G.forni 1 (SL2.rSL θ₂ • SL2.aSL t • z) v
      rw [G.hodge_rot, abs_one, mul_one] at h2
      rw [hz₂, hk₂, mv, mul_smul]
      exact h2
    have h3 := G.forni t z v
    rw [abs_of_nonneg ht] at h3
    have h4 := (G.quad_le_harmQ z v).trans (hcmp z (Or.inl (Or.inl hz)) v).2
    calc _ ≤ Real.exp 2 * (Real.exp (2 * t) * (C₁ * ‖v‖ ^ 2)) := by
          refine h1.trans (mul_le_mul_of_nonneg_left (h3.trans ?_) (Real.exp_pos _).le)
          exact mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ = _ := by ring
  -- the relative part
  have hrel : ((G.V.adapt v).2 - G.hs z₂ *ᵥ G.V.absP v) ⬝ᵥ
      ((G.V.adapt v).2 - G.hs z₂ *ᵥ G.V.absP v) ≤ B * Real.exp (2 * t) * ‖v‖ ^ 2 := by
    set a := G.V.absP v
    have e : (G.V.adapt v).2 - G.hs z₂ *ᵥ a =
        ((G.V.adapt v).2 - G.hs z₁ *ᵥ a) + (G.hs z₁ - G.hs z₂) *ᵥ a := by
      rw [sub_mulVec]; abel
    rw [e]
    refine (sq_add_dot _ _).trans ?_
    have hq₁ := (hcmp z₁ hz₁H v).2
    have hquad : 0 ≤ G.V.quad (G.hodgeG z₁) v := G.quad_hodgeG_nonneg z₁ v
    have hres : 0 ≤ ((G.V.adapt v).2 - G.hs z₁ *ᵥ a) ⬝ᵥ ((G.V.adapt v).2 - G.hs z₁ *ᵥ a) := by
      rw [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hq : G.harmQ z₁ v = G.V.quad (G.hodgeG z₁) v +
      ((G.V.adapt v).2 - G.hs z₁ *ᵥ a) ⬝ᵥ ((G.V.adapt v).2 - G.hs z₁ *ᵥ a) := rfl
    have hfirst : ((G.V.adapt v).2 - G.hs z₁ *ᵥ a) ⬝ᵥ ((G.V.adapt v).2 - G.hs z₁ *ᵥ a) ≤
        C₁ * ‖v‖ ^ 2 := by linarith
    have hqb : a ⬝ᵥ (G.hodgeG z₁ *ᵥ a) ≤ C₁ * ‖v‖ ^ 2 := by
      have : G.V.quad (G.hodgeG z₁) v ≤ C₁ * ‖v‖ ^ 2 := by linarith
      exact this
    have hs := hCs h z₁ a
    rw [← hz₂h] at hs
    set r₁ := rsys 𝔐 (G.pr z₁)
    set r₂ := rsys 𝔐 (G.pr z₂)
    have hr₁' : r₁ ≤ 1 / 100 := rsys_le 𝔐 _
    have hr₂' : r₂ ≤ 1 / 100 := rsys_le 𝔐 _
    have hr0 : 0 < r₁ := hc.trans_le hr₁
    have hr0' : 0 < r₂ := hc.trans_le hr₂
    set S := entrySum h.val with hS'
    have hS0 : 0 ≤ S := entrySum_nonneg _
    have hSb : S ≤ E * 2 * E * Real.exp t := by
      have h1 : S ≤ entrySum k₂.val * entrySum (SL2.aSL t).val * entrySum (k₁⁻¹).val := by
        have e1 : h.val = k₂.val * (SL2.aSL t).val * (k₁⁻¹).val := rfl
        rw [hS', e1]
        exact (entrySum_mul _ _).trans (mul_le_mul_of_nonneg_right (entrySum_mul _ _)
          (entrySum_nonneg _))
      calc S ≤ _ := h1
        _ ≤ E * (2 * Real.exp t) * E :=
          mul_le_mul (mul_le_mul (hmvE θ₂ hθ₂).1 (entrySum_aSL ht) (entrySum_nonneg _) hE.le)
            (hmvE θ₁ hθ₁).2 (entrySum_nonneg _) (by positivity)
        _ = _ := by ring
    set R := ((G.hs z₁ - G.hs z₂) *ᵥ a) ⬝ᵥ ((G.hs z₁ - G.hs z₂) *ᵥ a) with hR
    have hR0 : 0 ≤ R := by rw [hR, dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hsecond : R ≤ (|Cs| * (E * 2 * E)) ^ 2 * C₁ / (c * c ^ 2) ^ 2 * (Real.exp (2 * t) *
        ‖v‖ ^ 2) := by
      have h1 : R * (c * c ^ 2) ^ 2 ≤ R * (r₁ * r₂ ^ 2) ^ 2 := by gcongr
      have h2 : (Cs * S * (r₁ + r₂)) ^ 2 ≤ (|Cs| * (E * 2 * E * Real.exp t)) ^ 2 := by
        rw [← sq_abs, abs_mul, abs_mul, abs_of_nonneg hS0, abs_of_pos (add_pos hr0 hr0')]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        calc |Cs| * S * (r₁ + r₂) ≤ |Cs| * S * 1 := by gcongr; linarith
          _ ≤ |Cs| * (E * 2 * E * Real.exp t) := by rw [mul_one]; gcongr
      have hquad' : 0 ≤ a ⬝ᵥ (G.hodgeG z₁ *ᵥ a) := hquad
      have h3 : R * (c * c ^ 2) ^ 2 ≤
          (|Cs| * (E * 2 * E * Real.exp t)) ^ 2 * (C₁ * ‖v‖ ^ 2) :=
        h1.trans (hs.trans (mul_le_mul h2 hqb hquad' (by positivity)))
      have h4 : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), h4]
      calc _ ≤ _ := h3
        _ = _ := by ring
    calc _ ≤ 2 * (C₁ * ‖v‖ ^ 2 * Real.exp (2 * t)) +
          2 * ((|Cs| * (E * 2 * E)) ^ 2 * C₁ / (c * c ^ 2) ^ 2 * (Real.exp (2 * t) * ‖v‖ ^ 2)) := by
          have h5 : C₁ * ‖v‖ ^ 2 ≤ C₁ * ‖v‖ ^ 2 * Real.exp (2 * t) :=
            le_mul_of_one_le_right (by positivity) hexp
          linarith
      _ = _ := by rw [hB]; ring
  have hfin : G.harmQ z₂ v ≤ (Real.exp 2 * C₁ + B) * Real.exp (2 * t) * ‖v‖ ^ 2 := by
    have : G.harmQ z₂ v = G.V.quad (G.hodgeG z₂) v + ((G.V.adapt v).2 - G.hs z₂ *ᵥ G.V.absP v) ⬝ᵥ
      ((G.V.adapt v).2 - G.hs z₂ *ᵥ G.V.absP v) := rfl
    rw [this]; linarith
  calc _ ≤ C₁ ^ 2 * G.harmQ z₂ v := hcompare
    _ ≤ C₁ ^ 2 * ((Real.exp 2 * C₁ + B) * Real.exp (2 * t) * ‖v‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- **Continuation in finitely many terminal charts** (tex 5025–5030). -/
theorem exists_cont (G : Cover (g := g) (κ := κ) μ) {L : Set G.Mt} (hL : IsCompact L)
    {f : unitAreaLocus A → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ c : ℝ → G.Mt, ContinuousOn c (Icc 0 1) → c 0 ∈ L →
      (∀ s ∈ Icc (0 : ℝ) 1, dist (G.dev (c s)) (G.dev (c 0)) ≤ δ) →
        |f (G.pr (c 1)) - f (G.pr (c 0))| < ε := by
  have key : ∀ q₀ : G.Mt, ∃ N ∈ 𝓝 q₀, ∃ r > 0, ∀ c : ℝ → G.Mt, ContinuousOn c (Icc 0 1) →
      c 0 ∈ N → (∀ s ∈ Icc (0 : ℝ) 1, dist (G.dev (c s)) (G.dev (c 0)) ≤ r) →
        |f (G.pr (c 1)) - f (G.pr (c 0))| < ε := by
    intro q₀
    obtain ⟨E, hE, hfE⟩ := G.dev_local q₀
    have hEd : ∀ q, (E q).1 = G.dev q := fun q => by rw [← hfE]
    set U : Set G.Mt := E.source ∩ (fun q => f (G.pr q)) ⁻¹' Metric.ball (f (G.pr q₀)) (ε / 2)
      with hU
    have hUo : IsOpen U := E.open_source.inter (Metric.isOpen_ball.preimage (hf.comp G.pr_cont))
    have hq₀ : q₀ ∈ U := ⟨hE, mem_preimage.2 (Metric.mem_ball_self (half_pos hε))⟩
    have ho : IsOpen (E '' U) := E.isOpen_image_of_subset_source hUo inter_subset_left
    have hEp : ProperSpace (Sat9Top.H G.V) :=
      ProperSpace.of_isClosed (isClosed_eq (Sat9Top.cont_Ω G.V) continuous_const)
    obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (ho.mem_nhds ⟨q₀, hq₀, rfl⟩)
    -- the compact set over the closed ball
    set Q : Set G.Mt := E.symm '' Metric.closedBall (E q₀) ρ with hQ
    have hbt : Metric.closedBall (E q₀) ρ ⊆ E.target := by
      refine hball.trans ?_
      rintro _ ⟨q, hq, rfl⟩; exact E.map_source hq.1
    have hQc : IsClosed Q :=
      ((isCompact_closedBall _ _).image_of_continuousOn (E.continuousOn_symm.mono hbt)).isClosed
    have hQU : Q ⊆ U := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨q, hq, rfl⟩ := hball hz
      rw [E.left_inv hq.1]; exact hq
    have hUQ : ∀ q ∈ U, dist (G.dev q) (G.dev q₀) ≤ ρ → q ∈ Q := fun q hq hd =>
      ⟨E q, by rw [Metric.mem_closedBall, Subtype.dist_eq, hEd, hEd]; exact hd, E.left_inv hq.1⟩
    refine ⟨U ∩ G.dev ⁻¹' Metric.ball (G.dev q₀) (ρ / 2), inter_mem (hUo.mem_nhds hq₀)
      (G.dev_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hρ))),
      ρ / 2, half_pos hρ, fun c hc h0 hd => ?_⟩
    have hdist : ∀ s ∈ Icc (0 : ℝ) 1, dist (G.dev (c s)) (G.dev q₀) ≤ ρ := fun s hs => by
      have h1 : dist (G.dev (c 0)) (G.dev q₀) < ρ / 2 := h0.2
      linarith [dist_triangle (G.dev (c s)) (G.dev (c 0)) (G.dev q₀), hd s hs]
    have hsub : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ U := by
      have h1 : IsOpen ((Icc (0 : ℝ) 1).domRestrict c ⁻¹' U) :=
        hUo.preimage (continuousOn_iff_continuous_domRestrict.1 hc)
      have h2 : (Icc (0 : ℝ) 1).domRestrict c ⁻¹' U = (Icc (0 : ℝ) 1).domRestrict c ⁻¹' Q := by
        ext s
        exact ⟨fun h => hUQ _ h (hdist s.1 s.2), fun h => hQU h⟩
      have h3 : IsClopen ((Icc (0 : ℝ) 1).domRestrict c ⁻¹' U) :=
        ⟨by rw [h2]; exact hQc.preimage (continuousOn_iff_continuous_domRestrict.1 hc), h1⟩
      have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
      have h4 := h3.eq_univ ⟨⟨0, by simp⟩, h0.1⟩
      intro s hs
      have : (⟨s, hs⟩ : Icc (0 : ℝ) 1) ∈ (Icc (0 : ℝ) 1).domRestrict c ⁻¹' U := by
        rw [h4]; trivial
      exact this
    have h5 : dist (f (G.pr (c 1))) (f (G.pr q₀)) < ε / 2 := (hsub 1 (by simp)).2
    have h6 : dist (f (G.pr (c 0))) (f (G.pr q₀)) < ε / 2 := h0.1.2
    rw [← Real.dist_eq]
    linarith [dist_triangle_right (f (G.pr (c 1))) (f (G.pr (c 0))) (f (G.pr q₀))]
  choose N hN r hr hcr using key
  obtain ⟨T, hTL, hT⟩ := hL.elim_nhds_subcover N fun q _ => hN q
  by_cases hne : T.Nonempty
  · obtain ⟨q₁, hq₁, hmin⟩ := T.exists_min_image r hne
    refine ⟨r q₁, hr q₁, fun c hc h0 hd => ?_⟩
    obtain ⟨q, hq, hcq⟩ := mem_iUnion₂.1 (hT h0)
    exact hcr q c hc hcq fun s hs => (hd s hs).trans (hmin q hq)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨1, one_pos, fun c _ h0 _ => ?_⟩
    exact absurd (hT h0) (by simp)

namespace BoxChart

variable {G : Cover (g := g) (κ := κ) μ} (b : BoxChart G)

/-- the one-sided comparison: the first terminal point lies over the support of the test function -/
theorem terminal_aux (hlb : SysLB 𝔐 μ) (hG : Sat7.ProperMod G)
    (hsh : ShearBound 𝔐 G) {f : unitAreaLocus A → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ t : ℝ, 0 ≤ t →
      ∀ u ∈ Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ, ∀ y ∈ Metric.ball b.y₀ b.ρ,
        ∀ y' ∈ Metric.ball b.y₀ b.ρ, dist y y' < δ → SL2.aSL t • G.pr (b.Zm (u, y)) ∈ tsupport f →
          |f (SL2.aSL t • G.pr (b.Zm (u, y))) - f (SL2.aSL t • G.pr (b.Zm (u, y')))| < ε := by
  obtain ⟨L, hL, hLp⟩ := hG _ hfc
  obtain ⟨δ₁, hδ₁, hcont⟩ := exists_cont G hL hf hε
  obtain ⟨C, hC, hgrow⟩ := exists_growth (𝔐 := 𝔐) hlb G hsh
    (b.isCompact_Qc.image_of_continuousOn b.Zt_cont) hL
  obtain ⟨C₁, hC₁, hcmp⟩ := G.harmQ_comparable_on_compact L hL
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn
    (continuous_fst.comp G.dev_cont).continuousOn
  -- uniform continuity of the denominator
  set η := δ₁ / (2 * (|M| + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ₂, hδ₂, hDu⟩ := Metric.uniformContinuousOn_iff.1
    (b.isCompact_Qc.uniformContinuousOn_of_continuous b.continuous_D.continuousOn) η hη0
  set δ₃ := δ₁ / (√(C₁ * C)) with hδ₃
  have hCC : 0 < √(C₁ * C) := Real.sqrt_pos.2 (by positivity)
  have hδ₃0 : 0 < δ₃ := by positivity
  refine ⟨min δ₂ δ₃, lt_min hδ₂ hδ₃0, fun t ht u hu y hy y' hy' hd hsupp => ?_⟩
  -- the interpolating path
  let ys : ℝ → (Fin G.V.dV → ℝ) := fun s => y + s • (y' - y)
  have hysc : Continuous ys := by fun_prop
  have hys : ∀ s ∈ Icc (0 : ℝ) 1, ys s ∈ Metric.ball b.y₀ b.ρ := fun s hs => by
    have h1 := (convex_ball b.y₀ b.ρ).add_smul_sub_mem hy hy' hs
    exact h1
  have hzs : ∀ s ∈ Icc (0 : ℝ) 1, (u, ys s) ∈ b.Q := fun s hs => ⟨hu, hys s hs⟩
  have hdy : ∀ s ∈ Icc (0 : ℝ) 1, ‖ys s - y‖ ≤ dist y y' := fun s hs => by
    simp only [ys, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    rw [dist_comm, dist_eq_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  have hq0 : ys 0 = y := by simp [ys]
  have hq1 : ys 1 = y' := by simp [ys]
  have hZy : b.Zm (u, y) = b.Zt (u, y) := b.Zm_eq ⟨hu, hy⟩
  have hZy' : b.Zm (u, y') = b.Zt (u, y') := b.Zm_eq ⟨hu, hy'⟩
  obtain ⟨γ, hγ⟩ := hLp (SL2.aSL t • b.Zt (u, y)) (by rw [G.pr_smul, ← hZy]; exact hsupp)
  let c : ℝ → G.Mt := fun s => γ • SL2.aSL t • b.Zt (u, ys s)
  have hcc : ContinuousOn c (Icc 0 1) := by
    have h1 : ContinuousOn (fun s => b.Zt (u, ys s)) (Icc 0 1) :=
      b.Zt_cont.comp (continuous_const.prodMk hysc).continuousOn fun s hs => b.Q_subset (hzs s hs)
    exact ((G.deck_cont γ).comp (G.continuous_smul_const _)).comp_continuousOn h1
  have hc0 : c 0 = γ • SL2.aSL t • b.Zt (u, y) := by simp only [c, hq0]
  have hdev : ∀ s ∈ Icc (0 : ℝ) 1, G.dev (c s) =
      (G.ρ γ (Real.exp t • (b.D (u, ys s))⁻¹ • (b.x₀ + b.ι u)), G.ρ γ (Real.exp (-t) • ys s)) :=
    fun s hs => by
      simp only [c]
      rw [G.dev_deck, G.dev_aSL, b.dev_Zt' (b.Q_subset (hzs s hs))]
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hmain := hcont c hcc (by rw [hc0]; exact hγ) fun s hs => by
    have hDs := b.D_pos (b.Q_subset (hzs s hs))
    have hD0 := b.D_pos (b.Q_subset (hzs 0 h0I))
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · -- the first row changes by a scalar
      have e : (G.dev (c s)).1 = (b.D (u, ys 0) / b.D (u, ys s)) • (G.dev (c 0)).1 := by
        rw [hdev s hs, hdev 0 h0I]
        simp only
        rw [← map_smul]
        congr 1
        rw [smul_comm _ (Real.exp t), smul_smul (b.D (u, ys 0) / b.D (u, ys s))]
        congr 2
        field_simp
      have e2 : (G.dev (c s)).1 - (G.dev (c 0)).1 =
          ((b.D (u, ys 0) - b.D (u, ys s)) / b.D (u, ys s)) • (G.dev (c 0)).1 := by
        rw [e, sub_div, div_self hDs.ne', sub_smul, one_smul]
      have h1 : |b.D (u, ys 0) - b.D (u, ys s)| ≤ η := by
        rw [← Real.dist_eq]
        refine (hDu (u, ys 0) (b.Q_subset (hzs 0 h0I)) (u, ys s) (b.Q_subset (hzs s hs)) ?_).le
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, hq0, dist_comm, dist_eq_norm]
        exact (hdy s hs).trans_lt (hd.trans_le (min_le_left _ _))
      have h2 : 1 / 2 < b.D (u, ys s) := (b.hD _ (b.Q_subset (hzs s hs)).1 _
        (b.Q_subset (hzs s hs)).2).1
      have h3 : ‖(G.dev (c 0)).1‖ ≤ |M| := by
        rw [hc0]; exact (hM _ hγ).trans (le_abs_self _)
      rw [dist_eq_norm, e2, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hDs]
      have h4 : |b.D (u, ys 0) - b.D (u, ys s)| / b.D (u, ys s) ≤ 2 * η := by
        rw [div_le_iff₀ hDs]
        nlinarith
      calc _ ≤ 2 * η * |M| := by gcongr
        _ ≤ δ₁ := by
          rw [hη]
          have : 2 * (δ₁ / (2 * (|M| + 1))) * |M| = δ₁ * (|M| / (|M| + 1)) := by field_simp
          rw [this]
          have h5 : |M| / (|M| + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          exact mul_le_of_le_one_right hδ₁.le h5
    · -- the second row
      set v := Real.exp (-t) • (ys s - ys 0) with hv
      have e : (G.dev (c s)).2 - (G.dev (c 0)).2 = G.ρ γ v := by
        rw [hdev s hs, hdev 0 h0I]
        simp only
        rw [← map_sub, ← smul_sub]
      have h1 := (hcmp _ hγ (G.ρ γ v)).1
      rw [G.harmQ_deck] at h1
      have h2 := hgrow (b.Zt (u, y)) (mem_image_of_mem _ (b.Q_subset ⟨hu, hy⟩)) t ht γ hγ v
      have h3 : ‖v‖ = Real.exp (-t) * ‖ys s - ys 0‖ := by
        rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have h4 : Real.exp (2 * t) * ‖v‖ ^ 2 = ‖ys s - ys 0‖ ^ 2 := by
        rw [h3, mul_pow, ← mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]
        have : 2 * t + ((2 : ℕ) : ℝ) * -t = 0 := by push_cast; ring
        rw [this, Real.exp_zero, one_mul]
      have h5 : ‖G.ρ γ v‖ ^ 2 ≤ C₁ * C * ‖ys s - ys 0‖ ^ 2 := by
        calc _ ≤ C₁ * (C * Real.exp (2 * t) * ‖v‖ ^ 2) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 hC₁.le)
          _ = C₁ * C * (Real.exp (2 * t) * ‖v‖ ^ 2) := by ring
          _ = _ := by rw [h4]
      have h6 : ‖ys s - ys 0‖ ≤ δ₃ := by
        rw [hq0]; exact (hdy s hs).trans (hd.le.trans (min_le_right _ _))
      rw [dist_eq_norm, e]
      have h7 : ‖G.ρ γ v‖ ≤ √(C₁ * C) * ‖ys s - ys 0‖ := by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact h5
      refine h7.trans ?_
      calc _ ≤ √(C₁ * C) * δ₃ := by gcongr
        _ = δ₁ := by rw [hδ₃]; field_simp
  have hp : ∀ s, G.pr (c s) = SL2.aSL t • G.pr (b.Zt (u, ys s)) := fun s => by
    simp only [c]; rw [G.pr_deck, G.pr_smul]
  rw [hp, hp, hq0, hq1, abs_sub_comm] at hmain
  rw [hZy, hZy']
  exact hmain

/-- **The equicontinuity step of Lemma 12.1** (tex 5020–5033): the field `terminal` of
`ProductBox.IsRegular`. -/
theorem terminal (hlb : SysLB 𝔐 μ) (hG : Sat7.ProperMod G)
    (hsh : ShearBound 𝔐 G) (f : unitAreaLocus A → ℝ) (hf : Continuous f)
    (hfc : HasCompactSupport f) (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ t : ℝ, 0 ≤ t →
      ∀ u ∈ Metric.ball (0 : Fin (G.V.dV - 1) → ℝ) b.ρ, ∀ y ∈ Metric.ball b.y₀ b.ρ,
        ∀ y' ∈ Metric.ball b.y₀ b.ρ, dist y y' < δ →
          |f (SL2.aSL t • G.pr (b.Zm (u, y))) - f (SL2.aSL t • G.pr (b.Zm (u, y')))| < ε := by
  obtain ⟨δ, hδ, h⟩ := b.terminal_aux hlb hG hsh hf hfc hε
  refine ⟨δ, hδ, fun t ht u hu y hy y' hy' hd => ?_⟩
  by_cases h1 : SL2.aSL t • G.pr (b.Zm (u, y)) ∈ tsupport f
  · exact h t ht u hu y hy y' hy' hd h1
  · by_cases h2 : SL2.aSL t • G.pr (b.Zm (u, y')) ∈ tsupport f
    · rw [abs_sub_comm]
      exact h t ht u hu y' hy' y hy (by rwa [dist_comm]) h2
    · rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2, sub_zero,
        abs_zero]
      exact hε

end BoxChart

end Sat9Box
end RationalBilliards
