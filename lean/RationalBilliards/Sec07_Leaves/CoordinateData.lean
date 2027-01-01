/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.NoDiagonalStabilizer
import RationalBilliards.Sec05_Flags.ComponentsAndTightness

/-!
# The coordinate data (7.3) from the canonical flag

The lifted plane `Ê_k` at a centre (`ptLift`, tex 1735–1760): the canonical frame with its decaying
lift. The coordinate data of the paper (tex 2457–2499) exist at the positive stages
(`posData_exists`) and at the negative stages (`negData_exists`).
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards

namespace Thm18

open Dynamics Moduli FlatGr RelPlanes Cosets SectionToBox

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

namespace FlatBundle

variable (FI : FlatInputs G)

/-- the orthogonal change of Hodge frames `orthB` is measurable in the base point -/
lemma measurable_orthB : Measurable (orthB FI) := by
  have hs : Measurable fun x : unitAreaLocus A => secB FI (τB FI x) :=
    (measurable_secB FI).comp (measurable_τB FI)
  have hd : Measurable fun x : unitAreaLocus A => G.ρabs (dkB FI (G.sec x)) :=
    measurable_comp_countable (fun x => dkB FI (G.sec x)) (fun γ _ => G.ρabs γ)
      (fun γ => G.sec_meas (measurableSet_dkB_preimage FI γ)) (fun _ => measurable_const)
  unfold orthB
  exact measurable_matrix_mul (measurable_matrix_mul (measurable_matrix_mul
    (measurable_matrix_transpose (G.bframe_meas.comp hs)) (G.hodgeG_cont.measurable.comp hs)) hd)
    (G.bframe_meas.comp G.sec_meas)

/-- the frame `relFrame` of a measurable plane field is measurable in the base point -/
lemma measurable_relFrame {k : ℕ} {Fk : FlatBundle FI 0 → bSub FI k} (hFk : Measurable Fk) :
    Measurable (relFrame FI k Fk) :=
  measurable_matrix_mul (measurable_matrix_transpose (measurable_orthB FI))
    ((measurable_frS FI k).comp (measurable_subtypeVal.comp (hFk.comp (measurable_τB FI))))

end FlatBundle

end Cover

namespace CD2

/-- measurability of `x ↦ M x *ᵥ u x` -/
lemma mvMeas {α ι κ' : Type*} [MeasurableSpace α] [Fintype κ']
    {M : α → Matrix ι κ' ℝ} {u : α → κ' → ℝ} (hM : Measurable M) (hu : Measurable u) :
    Measurable fun x => M x *ᵥ u x := by
  refine measurable_pi_iff.2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun l _ => hM.eval_matrix.mul ((measurable_pi_apply l).comp hu)

/-- `[M | u] c = M c' + c_last u` -/
lemma snocCol_mulVec {d i : ℕ} (M : Matrix (Fin d) (Fin i) ℝ) (u : Fin d → ℝ)
    (c : Fin (i + 1) → ℝ) :
    MixedCase.snocCol M u *ᵥ c = M *ᵥ (fun k => c k.castSucc) + c (Fin.last i) • u := by
  funext a
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm]

/-- `T [M | u] = [T M | T u]` for a rectangular `T` -/
lemma mul_snocCol' {d d' i : ℕ} (T : Matrix (Fin d') (Fin d) ℝ) (M : Matrix (Fin d) (Fin i) ℝ)
    (u : Fin d → ℝ) : T * MixedCase.snocCol M u = MixedCase.snocCol (T * M) (T *ᵥ u) := by
  ext a k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply]

/-- columns of `S` followed by those of `L` -/
def appendCols {d s l : ℕ} (S : Matrix (Fin d) (Fin s) ℝ) (L : Matrix (Fin d) (Fin l) ℝ) :
    Matrix (Fin d) (Fin (s + l)) ℝ :=
  Matrix.of fun i j => Fin.append (S i) (L i) j

lemma appendCols_mulVec {d s l : ℕ} (S : Matrix (Fin d) (Fin s) ℝ) (L : Matrix (Fin d) (Fin l) ℝ)
    (c : Fin (s + l) → ℝ) :
    appendCols S L *ᵥ c =
      S *ᵥ (fun j => c (Fin.castAdd l j)) + L *ᵥ (fun j => c (Fin.natAdd s j)) := by
  funext i
  simp [appendCols, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

/-- **The orthogonal complement of a column span**: for a full rank frame `Q`, `1 - projOf Q` is
an orthogonal projection of trace `d - k` whose range is `{v | Qᵀ v = 0}`. -/
theorem compl_projOf {d k : ℕ} {Q : Matrix (Fin d) (Fin k) ℝ} (hQ : 0 < gramDet Q) :
    IsOrthProj (1 - projOf Q) ∧ (1 - projOf Q).trace = ((d - k : ℕ) : ℝ) ∧
      ∀ v, v ∈ LinearMap.range (1 - projOf Q).mulVecLin ↔ Q.transpose *ᵥ v = 0 := by
  obtain ⟨⟨hs, hi⟩, ht⟩ := projOf_mem hQ
  have hkd : k ≤ d := by
    have h1 := LinearMap.finrank_range_of_inj (f := Q.mulVecLin) ((gramDet_pos_iff Q).1 hQ)
    have h2 := Submodule.finrank_le (LinearMap.range Q.mulVecLin)
    simp only [Module.finrank_fin_fun] at h1 h2
    change Module.finrank ℝ (LinearMap.range Q.mulVecLin) = k at h1
    omega
  have hu : IsUnit (Q.transpose * Q).det := isUnit_iff_ne_zero.2 hQ.ne'
  have hQP : Q.transpose * projOf Q = Q.transpose := by
    rw [projOf, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mul]
  refine ⟨⟨?_, ?_⟩, ?_, fun v => ⟨?_, fun hv => ?_⟩⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_one, hs]
  · rw [sub_mul, mul_sub, mul_sub, hi, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  · rw [Matrix.trace_sub, Matrix.trace_one, ht, Fintype.card_fin]
    push_cast [hkd]
    ring
  · rintro ⟨u, rfl⟩
    change Q.transpose *ᵥ ((1 - projOf Q) *ᵥ u) = 0
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hQP, sub_self, Matrix.zero_mulVec]
  · refine ⟨v, ?_⟩
    change (1 - projOf Q) *ᵥ v = v
    have h0 : projOf Q *ᵥ v = 0 := by
      rw [projOf, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, h0, sub_zero]

/-- the range of the chosen frame of an orthogonal projection is its range -/
theorem range_colFrame {d m : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : IsOrthProj P)
    (ht : P.trace = m) :
    LinearMap.range (colFrame m P).mulVecLin = LinearMap.range P.mulVecLin := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨u, rfl⟩
    exact colFrame_mem P u
  · rw [LinearMap.finrank_range_of_inj (colFrame_injective hP ht), Module.finrank_fin_fun,
      finrank_range_of_isOrthProj hP ht]

/-- **Borel–Cantelli for the slope tails, uniformly over the points of a fiber** (proof of
Proposition 5.3 (iii), tex 1746–1751): if for every `ξ > 0` the set of `x` over which some point
`p` has `f L p > C_ξ e^{ξ L}` has mass at most `C'_ξ e^{-c_ξ L}`, then almost surely, for every
`ε > 0`, eventually `f L p ≤ e^{ε L}` at every point `p` over `x`. -/
theorem ae_subexp_of_tails_fiber {Ω P : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (π : P → Ω) (f : ℕ → P → ℝ)
    (htail : ∀ ξ : ℝ, 0 < ξ → ∃ C C' c : ℝ, 0 ≤ C' ∧ 0 < c ∧ ∀ L : ℕ,
      ρ {x | ∃ p, π p = x ∧ C * Real.exp (ξ * L) < f L p} ≤
        ENNReal.ofReal (C' * Real.exp (-(c * L)))) :
    ∀ᵐ x ∂ρ, ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∀ p, π p = x → f L p ≤ Real.exp (ε * L) := by
  have key : ∀ n : ℕ, ∀ᵐ x ∂ρ, ∀ᶠ L : ℕ in atTop, ∀ p, π p = x →
      f L p ≤ Real.exp (2 * (1 / ((n : ℝ) + 1)) * L) := by
    intro n
    set ξ : ℝ := 1 / ((n : ℝ) + 1) with hξ
    have hξ0 : 0 < ξ := by positivity
    obtain ⟨C, C', c, hC', hc, hρ⟩ := htail ξ hξ0
    have hsum : Summable fun L : ℕ => C' * Real.exp (-(c * L)) := by
      have h := (Real.summable_exp_nat_mul_iff (a := -c)).2 (by linarith)
      refine (h.mul_left C').congr fun L => ?_
      congr 2
      ring
    have hfin : ∑' L : ℕ, ρ {x | ∃ p, π p = x ∧ C * Real.exp (ξ * L) < f L p} ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun L => hρ L)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun L => by positivity) hsum]
      exact ENNReal.ofReal_ne_top
    have hlim : Tendsto (fun L : ℕ => Real.exp (ξ * L)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hξ0)
    filter_upwards [ae_eventually_notMem hfin] with x hx
    filter_upwards [hx, hlim.eventually (eventually_ge_atTop C)] with L hL hLC p hp
    have h1 : f L p ≤ C * Real.exp (ξ * L) := not_lt.1 fun h => hL ⟨p, hp, h⟩
    have h2 : C * Real.exp (ξ * L) ≤ Real.exp (ξ * L) * Real.exp (ξ * L) :=
      mul_le_mul_of_nonneg_right hLC (Real.exp_pos _).le
    rw [← Real.exp_add] at h2
    calc f L p ≤ Real.exp (ξ * L + ξ * L) := h1.trans h2
      _ = Real.exp (2 * ξ * L) := by ring_nf
  filter_upwards [ae_all_iff.2 key] with x hx ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  filter_upwards [hx n] with L hL p hp
  refine (hL p hp).trans (Real.exp_le_exp.2 ?_)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  nlinarith

/-- the squared Frobenius norm -/
def frob {a b : ℕ} (S : Matrix (Fin a) (Fin b) ℝ) : ℝ := ∑ i, ∑ j, S i j ^ 2

lemma frob_nonneg {a b : ℕ} (S : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ frob S :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma mulVec_dot_le_frob {a b : ℕ} (S : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℝ) :
    (S *ᵥ v) ⬝ᵥ (S *ᵥ v) ≤ frob S * (v ⬝ᵥ v) := by
  simp only [dotProduct, frob, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => S i j) v
  simp only [Matrix.mulVec, dotProduct] at h ⊢
  calc (∑ j, S i j * v j) * (∑ j, S i j * v j) = (∑ j, S i j * v j) ^ 2 := by ring
    _ ≤ (∑ j, S i j ^ 2) * ∑ j, v j ^ 2 := h
    _ = _ := by rw [Finset.sum_mul]; simp only [sq]

end CD2

open CD2

namespace Cover

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-- **The slope of a plane in relative harmonic coordinates at a center** (Convention 5.1;
"the lift", tex 1746–1751): for a frame `E` in adapted coordinates, with absolute block
`A = hL(q) πE` and kernel block `B` of `hLr(q) E`, the matrix `S = B (AᵀA)⁻¹ Aᵀ`; when `A` is
injective, `hLr(q) E = grMat S · A` (`hLr_mul_eq_grMat`). -/
noncomputable def slopeM {i : ℕ} (E : Matrix (Fin (G.V.N + G.V.r)) (Fin i) ℝ) (q : G.Mt) :
    Matrix (Fin G.V.r) (Fin G.V.N) ℝ :=
  (G.hLr q * E).submatrix (Fin.natAdd G.V.N) id *
    ((G.hL q * G.absPart E).transpose * (G.hL q * G.absPart E))⁻¹ *
    (G.hL q * G.absPart E).transpose

theorem hLr_mul_eq_grMat {i : ℕ} (E : Matrix (Fin (G.V.N + G.V.r)) (Fin i) ℝ) (q : G.Mt)
    (hA : 0 < gramDet (G.hL q * G.absPart E)) :
    G.hLr q * E = grMat (G.slopeM E q) * (G.hL q * G.absPart E) := by
  have hu : IsUnit ((G.hL q * G.absPart E).transpose * (G.hL q * G.absPart E)).det :=
    isUnit_iff_ne_zero.2 hA.ne'
  refine mat_ext_mulVec fun c => ?_
  set v := E *ᵥ c
  have hv : v = Fin.append (fun j => v (Fin.castAdd G.V.r j)) (fun j => v (Fin.natAdd G.V.N j)) :=
    (Fin.append_castAdd_natAdd).symm
  have habs : G.absPart E *ᵥ c = fun j => v (Fin.castAdd G.V.r j) := by
    funext j; simp [absPart, v, Matrix.mulVec, dotProduct]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, grMat_mulVec,
    habs]
  change G.hLr q *ᵥ v = _
  conv_lhs => rw [hv, hLr_mulVec]
  congr 1
  -- the kernel block
  have hB : (G.hLr q * E).submatrix (Fin.natAdd G.V.N) id *ᵥ c =
      (fun j => v (Fin.natAdd G.V.N j)) - G.hs q *ᵥ fun j => v (Fin.castAdd G.V.r j) := by
    have h1 : (G.hLr q * E) *ᵥ c = G.hLr q *ᵥ v := by rw [← Matrix.mulVec_mulVec]
    rw [hv, hLr_mulVec] at h1
    funext j
    have := congrFun h1 (Fin.natAdd G.V.N j)
    simp only [Fin.append_right] at this
    rw [← this]
    simp [Matrix.mulVec, dotProduct]
  rw [← hB, slopeM, ← habs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  set Aq := G.hL q * G.absPart E
  set Bq := (G.hLr q * E).submatrix (Fin.natAdd G.V.N) id
  have e : Bq * (Aq.transpose * Aq)⁻¹ * Aq.transpose * G.hL q * G.absPart E =
      Bq * ((Aq.transpose * Aq)⁻¹ * (Aq.transpose * Aq)) := by
    simp only [Aq, Matrix.mul_assoc]
  rw [e, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]

end Cover
namespace CD2

/-- almost everywhere for a disintegrated measure ⇒ almost everywhere on almost every leaf -/
lemma ae_leaf_of_ae {Y B : Type*} [MeasurableSpace Y] [MeasurableSpace B] {m : Measure Y}
    {π : Y → B} {β : Measure B} {κ : B → Measure Y} (h : IsFiberDisintegration m π β κ)
    {P : Y → Prop} (hP : ∀ᵐ x ∂m, P x) : ∀ᵐ b ∂β, ∀ᵐ x ∂κ b, P x := by
  set S := (toMeasurable m {x | ¬ P x})ᶜ
  have hS0 : m Sᶜ = 0 := by rw [compl_compl, measure_toMeasurable]; exact ae_iff.1 hP
  filter_upwards [Cosets.ae_leaf_compl_null h (measurableSet_toMeasurable _ _).compl hS0]
    with b hb
  refine measure_mono_null (fun x hx => ?_) hb
  exact fun h' => h' (subset_toMeasurable m _ hx)

/-- **Frames with almost surely constant span differ by invertible changes of frame**: if almost
every frame has full rank and the same span `U`, all of them are `W₀ c` for one `W₀`. -/
lemma frame_const_of_range {Y : Type*} [MeasurableSpace Y] {k : Measure Y} {d n : ℕ}
    {F : Y → Matrix (Fin d) (Fin n) ℝ} (hfull : ∀ᵐ p ∂k, 0 < gramDet (F p))
    (hU : ∃ U : Submodule ℝ (Fin d → ℝ), ∀ᵐ p ∂k, LinearMap.range (F p).mulVecLin = U) :
    ∃ W₀ : Matrix (Fin d) (Fin n) ℝ, ∀ᵐ p ∂k,
      ∃ c : Matrix (Fin n) (Fin n) ℝ, IsUnit c.det ∧ F p = W₀ * c := by
  by_cases hk : k = 0
  · exact ⟨0, by simp [hk]⟩
  obtain ⟨U, hU⟩ := hU
  have : (ae k).NeBot := ae_neBot.2 hk
  obtain ⟨p₀, hp₀, hU₀⟩ := (hfull.and hU).exists
  have hdim : Module.finrank ℝ U = n := by
    rw [← hU₀, LinearMap.finrank_range_of_inj ((gramDet_pos_iff _).1 hp₀),
      Module.finrank_fin_fun]
  refine ⟨F p₀, ?_⟩
  filter_upwards [hfull, hU] with p hp hUp
  exact exists_eq_mul_of_mem U hdim ((gramDet_pos_iff _).1 hp₀) ((gramDet_pos_iff _).1 hp)
    (fun v => hU₀ ▸ ⟨v, rfl⟩) (fun v => hUp ▸ ⟨v, rfl⟩)

/-- `range [M | y] = range M ⊔ ℝy` -/
lemma range_snocCol {d i : ℕ} (M : Matrix (Fin d) (Fin i) ℝ) (y : Fin d → ℝ) :
    LinearMap.range (MixedCase.snocCol M y).mulVecLin =
      LinearMap.range M.mulVecLin ⊔ Submodule.span ℝ {y} := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    change MixedCase.snocCol M y *ᵥ c ∈ _
    rw [snocCol_mulVec]
    exact Submodule.add_mem_sup ⟨_, rfl⟩
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · refine sup_le ?_ ?_
    · rintro _ ⟨c, rfl⟩
      refine ⟨Fin.snoc c 0, ?_⟩
      change MixedCase.snocCol M y *ᵥ _ = M *ᵥ c
      rw [snocCol_mulVec]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]
    · refine (Submodule.span_singleton_le_iff_mem _ _).2 ⟨Fin.snoc 0 1, ?_⟩
      change MixedCase.snocCol M y *ᵥ _ = y
      rw [snocCol_mulVec]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, one_smul, Matrix.mulVec_zero, zero_add]

end CD2

namespace StratumInputs

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

/-- the canonical frames are measurable (the canonical flag is a measurable field of planes) -/
lemma measurable_canonFrames (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (hFl : ∀ k hk, Measurable (Fl k hk)) (k : ℕ) : Measurable (I.canonFrames FI Fl k) := by
  by_cases hk : k ≤ I.G.V.N - 2
  · have e : I.canonFrames FI Fl k = Cover.FlatBundle.relFrame FI k (Fl k hk) := by
      funext x; simp only [canonFrames, hk, ↓reduceDIte]
    rw [e]
    exact Cover.FlatBundle.measurable_relFrame FI (hFl k hk)
  · have e : I.canonFrames FI Fl k = fun _ => 0 := by
      funext x; simp only [canonFrames, hk, ↓reduceDIte]
    rw [e]
    exact measurable_const

lemma measurable_harmVec {α : Type*} [MeasurableSpace α] {x : α → unitAreaLocus A}
    {a : α → Fin (I.G.V.N - 2) → ℝ} {z : α → Fin I.G.V.r → ℝ} (hx : Measurable x)
    (ha : Measurable a) (hz : Measurable z) :
    Measurable fun t => I.harmVec (x t) (a t) (z t) := by
  have hc : Continuous I.G.V.adapt.symm :=
    LinearMap.continuous_of_finiteDimensional I.G.V.adapt.symm.toLinearMap
  have hq : Measurable fun t => I.G.sec (x t) := I.G.sec_meas.comp hx
  have hb : Measurable fun t => I.G.bframe (I.G.sec (x t)) *ᵥ a t :=
    mvMeas (I.G.bframe_meas.comp hq) ha
  unfold harmVec VModel.vec
  exact hc.measurable.comp (hb.prodMk ((mvMeas
    (I.G.hs_cont.measurable.comp hq) hb).add hz))

variable (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)

/-- **The lifted plane `Ê_k` at a center `p`** (Proposition 5.3 (iii), tex 1735–1760, read in
`V`): the frame `u ↦ ρ(γ_p)(Ψ_B P_k u, κ_k u)` with `P_k` the canonical frame at `x = pr p`,
`κ_k` its decaying lift (`Cover.relCocycle.lift`) in the harmonic coordinates at the
fundamental-domain point `s(x)`, and `γ_p` the deck element with `γ_p s(x) = p`
(`Cover.repElt`).  At the base point of a component this is `liftMap`. -/
noncomputable def ptLift (k : ℕ) (p : I.G.Mt) : Matrix (Fin I.G.V.dV) (Fin k) ℝ :=
  LinearMap.toMatrix' ((I.G.ρ (I.G.repElt p)).toLinearMap ∘ₗ
    I.harmLin (I.G.pr p) (I.canonFrames FI Fl k (I.G.pr p))
      (I.G.relCocycle.lift (I.G.pr p) (I.canonFrames FI Fl k (I.G.pr p))))

lemma ptLift_mulVec (k : ℕ) (p : I.G.Mt) (u : Fin k → ℝ) :
    I.ptLift FI Fl k p *ᵥ u = I.G.ρ (I.G.repElt p) (I.harmVec (I.G.pr p)
      (I.canonFrames FI Fl k (I.G.pr p) *ᵥ u)
      (I.G.relCocycle.lift (I.G.pr p) (I.canonFrames FI Fl k (I.G.pr p)) *ᵥ u)) := by
  rw [ptLift, LinearMap.toMatrix'_mulVec]
  rfl

/-- the lifted frames are measurable in the center -/
lemma measurable_ptLift (hFl : ∀ k hk, Measurable (Fl k hk)) (k : ℕ) :
    Measurable (I.ptLift FI Fl k) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  have e : (fun p => I.ptLift FI Fl k p i j) = fun p => (I.G.ρ (I.G.repElt p) (I.harmVec
      (I.G.pr p) (I.canonFrames FI Fl k (I.G.pr p) *ᵥ Pi.single j 1)
      (I.G.relCocycle.lift (I.G.pr p) (I.canonFrames FI Fl k (I.G.pr p)) *ᵥ Pi.single j 1))) i := by
    funext p
    rw [← ptLift_mulVec, Matrix.mulVec_single_one]
    rfl
  rw [e]
  have hx : Measurable I.G.pr := I.G.pr_cont.measurable
  have hP := (I.measurable_canonFrames FI Fl hFl k).comp hx
  have hL := (I.G.measurable_relLift _ (I.measurable_canonFrames FI Fl hFl k)).comp hx
  have hv := I.measurable_harmVec hx
    (mvMeas hP (measurable_const (a := (Pi.single j 1 : Fin k → ℝ))))
    (mvMeas hL (measurable_const (a := (Pi.single j 1 : Fin k → ℝ))))
  refine measurable_comp_countable I.G.repElt
    (fun γ p => (I.G.ρ γ (I.harmVec (I.G.pr p)
      (I.canonFrames FI Fl k (I.G.pr p) *ᵥ Pi.single j 1)
      (I.G.relCocycle.lift (I.G.pr p) (I.canonFrames FI Fl k (I.G.pr p)) *ᵥ
        Pi.single j 1))) i)
    (fun γ => I.G.measurableSet_repElt_preimage γ) (fun γ => ?_)
  have hc : Continuous (I.G.ρ γ) :=
    LinearMap.continuous_of_finiteDimensional (I.G.ρ γ).toLinearMap
  exact (measurable_pi_apply i).comp (hc.measurable.comp hv)

/-- **The lifted plane and the second row are independent modulo `K`** (Proposition 5.3: the
absolute part of `Ê_k` is the plane `F_k ⊂ B = span(πx, πy)^⊥`, and `Ω(x, y) = 1`): at a center
over the good locus, `π(Ê_k u) + t πy = 0` forces `u = 0`, `t = 0`. -/
theorem absP_ptLift_indep (k : ℕ) (hk : k ≤ I.G.V.N - 2) {p : I.G.Mt}
    (hp : I.G.pr p ∈ I.G.good) (u : Fin k → ℝ) (t : ℝ)
    (h : I.G.V.absP (I.ptLift FI Fl k p *ᵥ u) + t • I.G.V.absP (I.G.dev p).2 = 0) :
    u = 0 ∧ t = 0 := by
  set x := I.G.pr p
  set q := I.G.sec x
  set γ := I.G.repElt p
  have hγ : γ • q = p := I.G.repElt_spec hp
  have hy : (I.G.dev p).2 = I.G.ρ γ (I.G.dev q).2 := by
    rw [← hγ, I.G.dev_deck]
  set Ψ := I.G.bframe q
  set P := I.canonFrames FI Fl k x
  have h1 : I.G.ρabs γ *ᵥ (Ψ *ᵥ (P *ᵥ u) + t • I.G.V.absP (I.G.dev q).2) = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, ← h, ptLift_mulVec, I.G.absP_ρ, hy, I.G.absP_ρ,
      harmVec, VModel.absP_vec]
  have hinj : Function.Injective (I.G.ρabs γ).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (I.G.isUnit_ρabs γ))
  have h2 : Ψ *ᵥ (P *ᵥ u) + t • I.G.V.absP (I.G.dev q).2 = 0 :=
    hinj (by rw [h1, Matrix.mulVec_zero])
  -- pair with `πx`
  have h3 := congrArg (fun v => I.G.V.absP (I.G.dev q).1 ⬝ᵥ (I.G.V.J *ᵥ v)) h2
  have hperp := (I.G.bframe_perp q (P *ᵥ u)).1
  have harea : I.G.V.absP (I.G.dev q).1 ⬝ᵥ (I.G.V.J *ᵥ I.G.V.absP (I.G.dev q).2) = 1 :=
    I.G.dev_area q
  have ht : t = 0 := by
    have e : I.G.V.absP (I.G.dev q).1 ⬝ᵥ (I.G.V.J *ᵥ (Ψ *ᵥ (P *ᵥ u) +
        t • I.G.V.absP (I.G.dev q).2)) = t := by
      rw [Matrix.mulVec_add, dotProduct_add, hperp, zero_add, Matrix.mulVec_smul,
        dotProduct_smul, harea, smul_eq_mul, mul_one]
    have e0 : I.G.V.absP (I.G.dev q).1 ⬝ᵥ (I.G.V.J *ᵥ (0 : Fin I.G.V.N → ℝ)) = 0 := by
      rw [Matrix.mulVec_zero, dotProduct_zero]
    have := h3
    rw [e, e0] at this
    exact this
  rw [ht, zero_smul, add_zero] at h2
  have h4 : P *ᵥ u = 0 := by
    have := congrArg (fun v => ((Ψ.transpose * I.G.hodgeG q)) *ᵥ v) h2
    simp only [Matrix.mulVec_zero] at this
    rwa [Matrix.mulVec_mulVec, I.G.bframe_orth, Matrix.one_mulVec] at this
  exact ⟨I.canonFrames_injective FI Fl hk x (by rw [h4, Matrix.mulVec_zero]), ht⟩

/-- **`[Ê_k | y]` has full rank** at every center over the good locus (`absP_ptLift_indep`). -/
theorem gramDet_snoc_ptLift_pos (k : ℕ) (hk : k ≤ I.G.V.N - 2) {p : I.G.Mt}
    (hp : I.G.pr p ∈ I.G.good) :
    0 < gramDet (MixedCase.snocCol (I.ptLift FI Fl k p) (I.G.dev p).2) := by
  refine (gramDet_pos_iff _).2 fun c c' hcc => ?_
  rw [← sub_eq_zero, ← Matrix.mulVec_sub, snocCol_mulVec] at hcc
  have h := congrArg I.G.V.absP hcc
  rw [map_add, map_smul, map_zero] at h
  obtain ⟨hu, ht⟩ := I.absP_ptLift_indep FI Fl k hk hp _ _ h
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa [sub_eq_zero] using ht
  · have := congrFun hu j
    simpa [sub_eq_zero] using this

/-- `dim V = N + r` -/
lemma dV_eq : I.G.V.dV = I.G.V.N + I.G.V.r := by
  have h := I.G.V.adapt.finrank_eq
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at h
  exact h

/-- `Ω` is antisymmetric on `V` -/
lemma Ωf_anti (v w : Fin I.G.V.dV → ℝ) : I.G.V.Ωf v w = -I.G.V.Ωf w v := by
  have h := I.G.V.Ωf_self (v + w)
  simp only [map_add, LinearMap.add_apply, I.G.V.Ωf_self, zero_add, add_zero] at h
  linarith

/-- the matrix of `π` -/
noncomputable def absM : Matrix (Fin I.G.V.N) (Fin I.G.V.dV) ℝ :=
  LinearMap.toMatrix' I.G.V.absP

/-- the matrix of `Ω` on `V` -/
noncomputable def omM : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  I.absM.transpose * I.G.V.J * I.absM

lemma Ωf_eq_dot (v w : Fin I.G.V.dV → ℝ) : I.G.V.Ωf v w = v ⬝ᵥ (I.omM *ᵥ w) := by
  have h : ∀ u, I.G.V.absP u = I.absM *ᵥ u := fun u => by
    rw [absM, LinearMap.toMatrix'_mulVec]
  rw [VModel.Ωf_apply, omM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h v, h w,
    Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]

/-- **The frame of `S(η)`** (Definition 7.4: `S(η) ⊂ K` the relative stabilizer): a basis of
`S(η)` when `dim S(η) = s`, `0` otherwise.  Constant in the center. -/
noncomputable def Sfr (η : Measure (unitAreaLocus A)) (s : ℕ) :
    Matrix (Fin I.G.V.dV) (Fin s) ℝ :=
  if h : Module.finrank ℝ (I.relStab η) = s then
    Matrix.of fun i j => ((Module.finBasisOfFinrankEq ℝ (I.relStab η) h j : I.relStab η) :
      Fin I.G.V.dV → ℝ) i
  else 0

lemma Sfr_mulVec {η : Measure (unitAreaLocus A)} {s : ℕ}
    (h : Module.finrank ℝ (I.relStab η) = s) (c : Fin s → ℝ) :
    I.Sfr η s *ᵥ c = (((Module.finBasisOfFinrankEq ℝ (I.relStab η) h).equivFun.symm c :
      I.relStab η) : Fin I.G.V.dV → ℝ) := by
  funext i
  simp only [Sfr, h, ↓reduceDIte, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

lemma range_Sfr {η : Measure (unitAreaLocus A)} {s : ℕ}
    (h : Module.finrank ℝ (I.relStab η) = s) :
    LinearMap.range (I.Sfr η s).mulVecLin = I.relStab η := by
  ext v
  constructor
  · rintro ⟨c, rfl⟩
    change I.Sfr η s *ᵥ c ∈ I.relStab η
    rw [I.Sfr_mulVec h]
    exact Submodule.coe_mem _
  · intro hv
    refine ⟨(Module.finBasisOfFinrankEq ℝ (I.relStab η) h).equivFun ⟨v, hv⟩, ?_⟩
    change I.Sfr η s *ᵥ _ = v
    rw [I.Sfr_mulVec h, LinearEquiv.symm_apply_apply]

lemma Sfr_injective {η : Measure (unitAreaLocus A)} {s : ℕ}
    (h : Module.finrank ℝ (I.relStab η) = s) : Function.Injective (I.Sfr η s).mulVec := by
  intro c c' hc
  rw [I.Sfr_mulVec h, I.Sfr_mulVec h] at hc
  exact (Module.finBasisOfFinrankEq ℝ (I.relStab η) h).equivFun.symm.injective
    (Subtype.ext hc)

/-- **The relative plane `ℝy + Ê_k` at a center** (Lemma 5.7: "the planes `ℝy + Ê_i`", in the
coordinates of `V`): the frame `[Ê_k | y]`. -/
noncomputable def relPl (k : ℕ) (p : I.G.Mt) : Matrix (Fin I.G.V.dV) (Fin (k + 1)) ℝ :=
  MixedCase.snocCol (I.ptLift FI Fl k p) (I.G.dev p).2

lemma measurable_relPl (hFl : ∀ k hk, Measurable (Fl k hk)) (k : ℕ) :
    Measurable (I.relPl FI Fl k) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [relPl, MixedCase.snocCol_last]
    exact (measurable_pi_apply i).comp (measurable_snd.comp I.G.dev_cont.measurable)
  · simp only [relPl, MixedCase.snocCol_castSucc]
    exact (I.measurable_ptLift FI Fl hFl k).eval_matrix

/-- `absP` kills nothing of `[Ê_k | y]` (`absP_ptLift_indep`) -/
lemma relPl_absP_injective (k : ℕ) (hk : k ≤ I.G.V.N - 2) {p : I.G.Mt}
    (hp : I.G.pr p ∈ I.G.good) (c : Fin (k + 1) → ℝ)
    (h : I.G.V.absP (I.relPl FI Fl k p *ᵥ c) = 0) : c = 0 := by
  rw [relPl, snocCol_mulVec, map_add, map_smul] at h
  obtain ⟨hu, ht⟩ := I.absP_ptLift_indep FI Fl k hk hp _ _ h
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa using ht
  · simpa using congrFun hu j

/-- **The positive stage frame** `[S(η) | Ê_ℓ | y]` of `W_ℓ = span(y, S(η), Ê_ℓ)`
(tex 2457–2482, (7.4)) at a center. -/
noncomputable def WposF (η : Measure (unitAreaLocus A)) (s ℓ : ℕ) (p : I.G.Mt) :
    Matrix (Fin I.G.V.dV) (Fin (s + ℓ + 1)) ℝ :=
  MixedCase.snocCol (appendCols (I.Sfr η s) (I.ptLift FI Fl ℓ p)) (I.G.dev p).2

lemma measurable_WposF (hFl : ∀ k hk, Measurable (Fl k hk)) (η : Measure (unitAreaLocus A))
    (s ℓ : ℕ) : Measurable (I.WposF FI Fl η s ℓ) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [WposF, MixedCase.snocCol_last]
    exact (measurable_pi_apply i).comp (measurable_snd.comp I.G.dev_cont.measurable)
  · simp only [WposF, MixedCase.snocCol_castSucc, appendCols, Matrix.of_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      exact measurable_const
    · simp only [Fin.append_right]
      exact (I.measurable_ptLift FI Fl hFl ℓ).eval_matrix

lemma WposF_mulVec (η : Measure (unitAreaLocus A)) (s ℓ : ℕ) (p : I.G.Mt)
    (c : Fin (s + ℓ + 1) → ℝ) :
    I.WposF FI Fl η s ℓ p *ᵥ c = I.Sfr η s *ᵥ (fun j => c (Fin.castAdd ℓ j).castSucc) +
      I.relPl FI Fl ℓ p *ᵥ Fin.snoc (fun j => c (Fin.natAdd s j).castSucc) (c (Fin.last _)) := by
  rw [WposF, snocCol_mulVec, appendCols_mulVec, relPl, snocCol_mulVec]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  abel

/-- `range [S | Ê_ℓ | y] = S(η) ⊔ (ℝy + Ê_ℓ)` -/
lemma range_WposF {η : Measure (unitAreaLocus A)} {s : ℕ}
    (h : Module.finrank ℝ (I.relStab η) = s) (ℓ : ℕ) (p : I.G.Mt) :
    LinearMap.range (I.WposF FI Fl η s ℓ p).mulVecLin =
      I.relStab η ⊔ LinearMap.range (I.relPl FI Fl ℓ p).mulVecLin := by
  rw [← I.range_Sfr h]
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    change I.WposF FI Fl η s ℓ p *ᵥ c ∈ _
    rw [WposF_mulVec]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  · refine sup_le ?_ ?_
    · rintro _ ⟨a, rfl⟩
      refine ⟨Fin.snoc (Fin.append a 0) 0, ?_⟩
      change I.WposF FI Fl η s ℓ p *ᵥ _ = I.Sfr η s *ᵥ a
      rw [WposF_mulVec]
      have e1 : (fun j => (Fin.snoc (Fin.append a 0) 0 : Fin (s + ℓ + 1) → ℝ)
          (Fin.castAdd ℓ j).castSucc) = a := by
        funext j; simp
      have e2 : (Fin.snoc (fun j => (Fin.snoc (Fin.append a 0) 0 : Fin (s + ℓ + 1) → ℝ)
          (Fin.natAdd s j).castSucc) ((Fin.snoc (Fin.append a 0) 0 : Fin (s + ℓ + 1) → ℝ)
            (Fin.last _)) : Fin (ℓ + 1) → ℝ) = 0 := by
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [Fin.snoc_last, Pi.zero_apply]
        · simp only [Fin.snoc_castSucc, Fin.append_right, Pi.zero_apply]
      rw [e1, e2, Matrix.mulVec_zero, add_zero]
    · rintro _ ⟨c, rfl⟩
      refine ⟨Fin.snoc (Fin.append 0 (fun j => c j.castSucc)) (c (Fin.last ℓ)), ?_⟩
      change I.WposF FI Fl η s ℓ p *ᵥ _ = I.relPl FI Fl ℓ p *ᵥ c
      rw [WposF_mulVec]
      have e1 : (fun j => (Fin.snoc (Fin.append 0 (fun j => c j.castSucc)) (c (Fin.last ℓ)) :
          Fin (s + ℓ + 1) → ℝ) (Fin.castAdd ℓ j).castSucc) = 0 := by
        funext j; simp
      have e2 : (Fin.snoc (fun j => (Fin.snoc (Fin.append 0 (fun j => c j.castSucc))
          (c (Fin.last ℓ)) : Fin (s + ℓ + 1) → ℝ) (Fin.natAdd s j).castSucc)
          ((Fin.snoc (Fin.append 0 (fun j => c j.castSucc)) (c (Fin.last ℓ)) :
            Fin (s + ℓ + 1) → ℝ) (Fin.last _)) : Fin (ℓ + 1) → ℝ) = c := by
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc, Fin.append_right]
      rw [e1, e2, Matrix.mulVec_zero, zero_add]

/-- **The positive stage frame has full rank** at every center over the good locus, when
`dim S(η) = s` (`S(η) ⊂ K` and `absP_ptLift_indep`). -/
lemma gramDet_WposF_pos {η : Measure (unitAreaLocus A)} {s : ℕ}
    (h : Module.finrank ℝ (I.relStab η) = s) {ℓ : ℕ} (hℓ : ℓ ≤ I.G.V.N - 2) {p : I.G.Mt}
    (hp : I.G.pr p ∈ I.G.good) : 0 < gramDet (I.WposF FI Fl η s ℓ p) := by
  refine (gramDet_pos_iff _).2 fun c c' hcc => ?_
  rw [← sub_eq_zero, ← Matrix.mulVec_sub, WposF_mulVec] at hcc
  set d := c - c'
  have hS : I.Sfr η s *ᵥ (fun j => d (Fin.castAdd ℓ j).castSucc) ∈ I.G.V.K :=
    I.relStab_le_K η (by rw [← I.range_Sfr h]; exact ⟨_, rfl⟩)
  have habs := congrArg I.G.V.absP hcc
  rw [map_add, map_zero, show I.G.V.absP _ = 0 from hS, zero_add] at habs
  have h2 := I.relPl_absP_injective FI Fl ℓ hℓ hp _ habs
  rw [h2, Matrix.mulVec_zero, add_zero] at hcc
  have h1 := I.Sfr_injective h (hcc.trans (Matrix.mulVec_zero _).symm)
  rw [← sub_eq_zero]
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · have := congrFun h2 (Fin.last ℓ)
    simp only [Fin.snoc_last, Pi.zero_apply] at this
    exact this
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact congrFun h1 j
    · have := congrFun h2 j.castSucc
      simp only [Fin.snoc_castSucc, Pi.zero_apply] at this
      exact this

/-- `Ω`-orthogonality to a column span, in matrix form -/
lemma mem_omegaPerp_range_iff {n : ℕ} (M : Matrix (Fin I.G.V.dV) (Fin n) ℝ)
    (v : Fin I.G.V.dV → ℝ) :
    v ∈ I.omegaPerp (LinearMap.range M.mulVecLin) ↔ (I.omM * M).transpose *ᵥ v = 0 := by
  have key : ∀ c, I.G.V.Ωf v (M *ᵥ c) = ((I.omM * M).transpose *ᵥ v) ⬝ᵥ c := fun c => by
    rw [Ωf_eq_dot, Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_mulVec, dotProduct_comm]
  constructor
  · intro h
    funext j
    have h1 := h (M *ᵥ Pi.single j 1) ⟨_, rfl⟩
    rw [key] at h1
    simpa [dotProduct_single] using h1
  · rintro h _ ⟨c, rfl⟩
    change I.G.V.Ωf v (M *ᵥ c) = 0
    rw [key, h, zero_dotProduct]

/-- `Ω` pairs `ℝy + Ê_k` nondegenerately with `V` (its absolute part has full rank): the frame
`Ω [Ê_k | y]` has full rank -/
lemma gramDet_omM_relPl_pos (k : ℕ) (hk : k ≤ I.G.V.N - 2) {p : I.G.Mt}
    (hp : I.G.pr p ∈ I.G.good) : 0 < gramDet (I.omM * I.relPl FI Fl k p) := by
  refine (gramDet_pos_iff _).2 fun c c' hcc => ?_
  rw [← sub_eq_zero, ← Matrix.mulVec_sub, ← Matrix.mulVec_mulVec] at hcc
  have hK : I.relPl FI Fl k p *ᵥ (c - c') ∈ I.G.V.K := by
    refine (I.G.V.mem_K_iff _).2 fun w => ?_
    rw [Ωf_anti, Ωf_eq_dot, hcc, dotProduct_zero, neg_zero]
  rw [← sub_eq_zero]
  exact I.relPl_absP_injective FI Fl k hk hp _ hK

/-- **The negative stage frame** of `π⁻¹F_k^⊥ ∩ y^⊥ = (ℝy + Ê_k)^{⊥_Ω}` (tex 2492–2499; `K` is
the radical of `Ω`) with `m` columns: the chosen frame of the orthogonal projection onto the
Euclidean complement of `Ω(ℝy + Ê_k)`. -/
noncomputable def WnegF (m k : ℕ) (p : I.G.Mt) : Matrix (Fin I.G.V.dV) (Fin m) ℝ :=
  colFrame m (1 - projOf (I.omM * I.relPl FI Fl k p))

lemma measurable_WnegF (hFl : ∀ k hk, Measurable (Fl k hk)) (m k : ℕ) :
    Measurable (I.WnegF FI Fl m k) :=
  (measurable_colFrame m).comp (measurable_const.sub (measurable_projOf
    (measurable_matrix_mul measurable_const (I.measurable_relPl FI Fl hFl k))))

/-- the negative stage frame spans the `Ω`-orthogonal of `ℝy + Ê_k` and has full rank -/
lemma WnegF_spec {m k : ℕ} (hk : k ≤ I.G.V.N - 2) (hm : m + (k + 1) = I.G.V.dV) {p : I.G.Mt}
    (hp : I.G.pr p ∈ I.G.good) :
    LinearMap.range (I.WnegF FI Fl m k p).mulVecLin =
      I.omegaPerp (LinearMap.range (I.relPl FI Fl k p).mulVecLin) ∧
      0 < gramDet (I.WnegF FI Fl m k p) := by
  obtain ⟨hO, ht, hr⟩ := compl_projOf (I.gramDet_omM_relPl_pos FI Fl k hk hp)
  have ht' : (1 - projOf (I.omM * I.relPl FI Fl k p)).trace = m := by
    rw [ht]; congr 1; omega
  refine ⟨?_, (gramDet_pos_iff _).2 (colFrame_injective hO ht')⟩
  rw [WnegF, range_colFrame hO ht']
  ext v
  rw [hr, mem_omegaPerp_range_iff]

/-- **The relative planes are nested** at a base point with nested canonical frames and nested
lifts (`NestedAt`, Proposition 5.3 (i), (iii)): `ℝy + Ê_j ⊂ ℝy + Ê_{j+1}`. -/
lemma range_relPl_le {n j : ℕ} {p : I.G.Mt}
    (hN : I.NestedAt (I.canonFrames FI Fl) n (I.G.pr p)) (hj : j < n) :
    LinearMap.range (I.relPl FI Fl j p).mulVecLin ≤
      LinearMap.range (I.relPl FI Fl (j + 1) p).mulVecLin := by
  obtain ⟨c, hc1, hc2⟩ := hN.2 j hj
  rintro _ ⟨d, rfl⟩
  refine ⟨Fin.snoc (c *ᵥ fun k => d k.castSucc) (d (Fin.last j)), ?_⟩
  change I.relPl FI Fl (j + 1) p *ᵥ _ = I.relPl FI Fl j p *ᵥ d
  rw [relPl, relPl, snocCol_mulVec, snocCol_mulVec, ptLift_mulVec, ptLift_mulVec]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hc2, hc1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-! ### Adapted coordinates -/

/-- adapted coordinates `V → ℝ^{N+r}` as a linear map (`Cover.acoord`) -/
noncomputable def acL : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin (I.G.V.N + I.G.V.r) → ℝ) where
  toFun := I.G.acoord
  map_add' v w := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [Cover.acoord, map_add, Fin.append_left, Fin.append_right]
  map_smul' c v := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [Cover.acoord, map_smul, Fin.append_left, Fin.append_right]

lemma acL_injective : Function.Injective I.acL := by
  intro v w h
  apply I.G.V.adapt.injective
  have h1 : ∀ i, (I.G.V.adapt v).1 i = (I.G.V.adapt w).1 i := fun i => by
    have := congrFun h (Fin.castAdd I.G.V.r i)
    simpa [acL, Cover.acoord] using this
  have h2 : ∀ i, (I.G.V.adapt v).2 i = (I.G.V.adapt w).2 i := fun i => by
    have := congrFun h (Fin.natAdd I.G.V.N i)
    simpa [acL, Cover.acoord] using this
  exact Prod.ext (funext h1) (funext h2)

/-- the matrix of the adapted coordinates -/
noncomputable def acM : Matrix (Fin (I.G.V.N + I.G.V.r)) (Fin I.G.V.dV) ℝ :=
  LinearMap.toMatrix' I.acL

lemma acM_mulVec (v : Fin I.G.V.dV → ℝ) : I.acM *ᵥ v = I.G.acoord v := by
  rw [acM, LinearMap.toMatrix'_mulVec]; rfl

lemma range_acM_mul {n : ℕ} (M : Matrix (Fin I.G.V.dV) (Fin n) ℝ) :
    LinearMap.range (I.acM * M).mulVecLin = (LinearMap.range M.mulVecLin).map I.acL := by
  ext v
  simp only [LinearMap.mem_range, Submodule.mem_map, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨M *ᵥ c, ⟨c, rfl⟩, by rw [← Matrix.mulVec_mulVec, acM_mulVec]; rfl⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, by rw [← Matrix.mulVec_mulVec, acM_mulVec]; rfl⟩

lemma gramDet_acM_mul_pos {n : ℕ} {M : Matrix (Fin I.G.V.dV) (Fin n) ℝ} (hM : 0 < gramDet M) :
    0 < gramDet (I.acM * M) := by
  refine (gramDet_pos_iff _).2 fun c c' h => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, acM_mulVec, acM_mulVec] at h
  exact (gramDet_pos_iff M).1 hM (I.acL_injective h)

variable (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-- the frame of `Ê_k` at `p` in adapted coordinates (`E` of `Cover.RelPlaneBounds`) -/
noncomputable def EA (k : ℕ) (p : I.G.Mt) : Matrix (Fin (I.G.V.N + I.G.V.r)) (Fin k) ℝ :=
  I.acM * I.ptLift FI Fl k p

/-- the second row of `p` in adapted coordinates -/
noncomputable def yA (p : I.G.Mt) : Fin (I.G.V.N + I.G.V.r) → ℝ := I.G.acoord (I.G.dev p).2

lemma snoc_EA (k : ℕ) (p : I.G.Mt) :
    MixedCase.snocCol (I.EA FI Fl k p) (I.yA p) = I.acM * I.relPl FI Fl k p := by
  rw [relPl, mul_snocCol', EA, yA, acM_mulVec]

/-- the backward integer times at which the base point of `p` lies in `Kc n` -/
def retK (n : ℕ) (p : I.G.Mt) : Set ℕ := {L | SL2.aSL (-(L : ℝ)) • I.G.pr p ∈ Kc n}

/-- **`hy` of `RelPlaneBounds` holds at every center** (tex 1868–1869: "The actual row `y` has
harmonic norm one and transports backwards to `e^{−l}` times the new second row"): from the
bound `hrow` on the harmonic norm of the actual second row (G, an input of Theorem 1.10 here) and
`dev(a_{-L} p) = (e^{-L} x, e^{L} y)`. -/
theorem hy_of_hrow (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1) (p : I.G.Mt)
    (Ret : Set ℕ) : ∀ ε > 0, ∀ᶠ L : ℕ in atTop, L ∈ Ret →
      (I.G.hLr (SL2.aSL (-(L : ℝ)) • p) *ᵥ I.yA p) ⬝ᵥ
          (I.G.hLr (SL2.aSL (-(L : ℝ)) • p) *ᵥ I.yA p) ≤
        Real.exp (2 * (-1 + ε) * L) * ((I.G.hLr p *ᵥ I.yA p) ⬝ᵥ (I.G.hLr p *ᵥ I.yA p)) := by
  intro ε hε
  set y := (I.G.dev p).2
  simp only [yA, ← Cover.harmQ_eq_hLr]
  -- `Q_p(y) > 0`
  have hc0 : 0 < I.G.harmQ p y := by
    rw [Cover.harmQ_eq_hLr]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm fun h0 => ?_)
    have h1 := dotProduct_self_eq_zero.1 h0
    have hu : IsUnit (I.G.hLr p) := (Matrix.isUnit_iff_isUnit_det _).2 (Cover.isUnit_hLr _ p)
    have h2 : I.G.acoord y = 0 := by
      have := congrArg (fun v => (I.G.hLr p)⁻¹ *ᵥ v) h1
      simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
      rwa [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu),
        Matrix.one_mulVec] at this
    refine I.dev_snd_ne_zero p (I.acL_injective ?_)
    rw [map_zero]
    exact h2
  have hlim : Tendsto (fun L : ℕ => Real.exp (-(2 * ε) * L)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0 : ℝ) < 2 * ε by positivity))
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0 : ℝ) < 2 * ε by positivity))).congr ?_
    intro L
    simp only [Function.comp_apply]
    ring_nf
  filter_upwards [hlim.eventually (gt_mem_nhds hc0)] with L hL _
  -- `Q_{a_{-L}p}(y) ≤ e^{-2L}`
  have hdev : (I.G.dev (SL2.aSL (-(L : ℝ)) • p)).2 = Real.exp L • y := by
    rw [I.G.dev_aSL]; simp [y]
  have hyl : I.G.harmQ (SL2.aSL (-(L : ℝ)) • p) y ≤ Real.exp (-(2 * (L : ℝ))) := by
    have h1 : y = Real.exp (-(L : ℝ)) • (I.G.dev (SL2.aSL (-(L : ℝ)) • p)).2 := by
      rw [hdev, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    rw [h1, Cover.harmQ_smul]
    have h2 := hrow (SL2.aSL (-(L : ℝ)) • p)
    have h3 : Real.exp (-(L : ℝ)) ^ 2 = Real.exp (-(2 * (L : ℝ))) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [h3]
    have := Real.exp_pos (-(2 * (L : ℝ)))
    nlinarith
  refine hyl.trans ?_
  have e : Real.exp (-(2 * (L : ℝ))) =
      Real.exp (2 * (-1 + ε) * L) * Real.exp (-(2 * ε) * L) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_left hL.le (Real.exp_pos _).le

lemma absPart_EA_mulVec (k : ℕ) (p : I.G.Mt) (c : Fin k → ℝ) :
    I.G.absPart (I.EA FI Fl k p) *ᵥ c = I.G.V.absP (I.ptLift FI Fl k p *ᵥ c) := by
  funext j
  have h : (I.EA FI Fl k p *ᵥ c) (Fin.castAdd I.G.V.r j) =
      I.G.V.absP (I.ptLift FI Fl k p *ᵥ c) j := by
    rw [EA, ← Matrix.mulVec_mulVec, acM_mulVec]
    simp [Cover.acoord, VModel.absP]
  rw [← h]
  simp [Cover.absPart, Matrix.mulVec, dotProduct]

/-- the absolute block of `Ê_k` in harmonic coordinates at any center `q` is injective, at a
center `p` over the good locus -/
lemma gramDet_hL_absPart_pos (k : ℕ) (hk : k ≤ I.G.V.N - 2) {p : I.G.Mt}
    (hp : I.G.pr p ∈ I.G.good) (q : I.G.Mt) :
    0 < gramDet (I.G.hL q * I.G.absPart (I.EA FI Fl k p)) := by
  refine (gramDet_pos_iff _).2 fun c c' h => ?_
  rw [← sub_eq_zero, ← Matrix.mulVec_sub, ← Matrix.mulVec_mulVec] at h
  have hu : IsUnit (I.G.hL q) := (Matrix.isUnit_iff_isUnit_det _).2 (I.G.isUnit_hL q)
  have h1 : I.G.absPart (I.EA FI Fl k p) *ᵥ (c - c') = 0 :=
    (Matrix.mulVec_injective_iff_isUnit.2 hu) (by rw [h, Matrix.mulVec_zero])
  rw [absPart_EA_mulVec] at h1
  rw [← sub_eq_zero]
  exact (I.absP_ptLift_indep FI Fl k hk hp _ 0 (by rw [h1, zero_smul, add_zero])).1

/-- **The almost sure inputs of Lemma 5.7 for the relative planes `ℝy + Ê_i`, `i ≤ dim B / 2`**
(tex 1884–1933; "take the almost sure bounds above, simultaneously for rational positive slacks, at
all large integer returns to each compact set", tex 1893–1895), for the canonical flag `Fl` and the
measure `ν` of Theorem 1.10. The bounds are required at the late returns of the base point to the
compact sets `Kc n`; the slope bound `hslope` and `hy` of `Cover.RelPlaneBounds` are *not* inputs
(they are derived: at good centres). Fields:
* `compact`, `exhaust` (D): the sets `Kc n` are compact and every compact set lies in one of them
  ("Work on a countable compact exhaustion", tex 1892);
* `gap` (Theorem 3.1, simplicity, and `λ_n > 0` when `i = n`, `r > 0`): the sequence `Γ_h`, "the
  sum of the first `h` entries of `1, λ_1, …, λ_n, 0, …, 0, λ_{n+1}, …, λ_{2n}, −1`" (tex
  1911–1916), is strictly concave at `h = k = i + 1`: `Γ_{k−1} + Γ_{k+1} < 2Γ_k`, `Γ_k = Λ_i + 1`
  (`Γm i`, `Γp i` are the exterior exponents of Lemma 5.5 in degrees `N + r − i`, `N + r − i − 2`,
  as in `secondRow_relPlanes_eq`);
* `ret` (Corollary 4.5, "At arbitrarily late compact returns, which exist by
  Corollary~\ref{cor:labels}", tex 1755; also `ae_lateCompactReturns` with `exhaust`): almost every
  point returns infinitely often to one of the `Kc n`;
* `ext` (Lemma 5.5 and its consequence (3), "The same estimate holds … on compact endpoint
  restrictions in the original norms", tex 1808–1810; "The same exterior estimate applies to the
  preimage of `B` in the entire relative bundle with its harmonic splitting", tex 1849–1852): the
  exterior bounds of the relative transport at every lift of almost every point, at late returns;
* `vol` (Proposition 5.3 (ii), "The backward volume on `F_i` over time `j` is `exp(−jΛ_i+o(j))`"),
  for the absolute part of `Ê_i` in Hodge-orthonormal coordinates;
* `tail` (proof of Proposition 5.3 (iii), tex 1748–1751, "The entire lift has norm at most
  `C_ξ e^{ξL}` outside mass `O_ξ(e^{−c_ξ L})`, for any `ξ > 0`"): the lift at the transported
  center `a_{-L} p` is read as the slope `slopeM` of the transported plane `Ê_i(p)` in relative
  harmonic coordinates there ("the flags at negative times are the flat transports of these flags",
  tex 1730–1731; "Backward contraction characterizes the lifts", tex 1759), its norm as the
  Frobenius norm; the mass is that of the set of base points over which some lift has a large slope
  (the slope does not depend on the marking). -/
structure L57Inputs (ν : Measure (unitAreaLocus A)) : Prop where
  compact : ∀ n, IsCompact (Kc n)
  exhaust : ∀ K : Set (unitAreaLocus A), IsCompact K → ∃ n, K ⊆ Kc n
  gap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1)
  ret : ∀ᵐ x ∂ν, ∃ n, ∃ᶠ L : ℕ in atTop, SL2.aSL (-(L : ℝ)) • x ∈ Kc n
  ext : ∀ i ≤ (I.G.V.N - 2) / 2, ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → ∀ n, ∀ ε > 0,
    ∀ᶠ L : ℕ in atTop, L ∈ I.retK Kc n p →
      extNormSq (I.G.V.N + I.G.V.r - i) (I.G.trR (SL2.aSL (-(L : ℝ))) p) ≤
          Real.exp (2 * (Γm i + ε) * L) ∧
        extNormSq (I.G.V.N + I.G.V.r - (i + 2)) (I.G.trR (SL2.aSL (-(L : ℝ))) p) ≤
          Real.exp (2 * (Γp i + ε) * L)
  vol : ∀ i ≤ (I.G.V.N - 2) / 2, ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → ∀ n, ∀ ε > 0,
    ∀ᶠ L : ℕ in atTop, L ∈ I.retK Kc n p →
      gramDet (I.G.hL (SL2.aSL (-(L : ℝ)) • p) * I.G.absPart (I.EA FI Fl i p)) ≤
        Real.exp (2 * (-I.Λ i + ε) * L) * gramDet (I.G.hL p * I.G.absPart (I.EA FI Fl i p))
  tail : ∀ i ≤ (I.G.V.N - 2) / 2, ∀ ξ : ℝ, 0 < ξ → ∃ C C' c : ℝ, 0 ≤ C' ∧ 0 < c ∧
    ∀ L : ℕ, ν {x | ∃ p : I.G.Mt, I.G.pr p = x ∧ C * Real.exp (ξ * L) <
      frob (I.G.slopeM (I.EA FI Fl i p) (SL2.aSL (-(L : ℝ)) • p))} ≤
        ENNReal.ofReal (C' * Real.exp (-(c * L)))

/-- **The centers of the conull set of Lemma 5.7** (tex 1893–1898): the base point is good
(`BaseGood`: good locus, nested full rank canonical frames, `F_n^{⊥_B} = F_{2n-n}`), (5.4)
holds eventually ("Include (5.4) and backward genericity", tex 1894), it returns
infinitely often to some `Kc n`, and the bounds `RelPlaneBounds` of the relative planes
`ℝy + Ê_i` hold for all `i ≤ dim B / 2` at the late returns to every `Kc n`. -/
def Good57 (p : I.G.Mt) : Prop :=
  I.BaseGood FI Fl (I.G.pr p) ∧ I.G.YperpEventually p ∧
    (∃ n, ∃ᶠ L : ℕ in atTop, L ∈ I.retK Kc n p) ∧
    ∀ i ≤ (I.G.V.N - 2) / 2, ∀ n, Cover.RelPlaneBounds p (I.retK Kc n p) (I.EA FI Fl i p)
      (I.yA p) (I.Λ i) (Γm i) (Γp i)

/-- **The reading predicate of Lemma 5.7**: every lift of the base point is a center of the
conull set (`Good57`).  This is the predicate `Gd` of the generic stages. -/
def Gd57 (Fl' : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (x : unitAreaLocus A) : Prop :=
  ∀ p : I.G.Mt, I.G.pr p = x → I.Good57 FI Fl' Kc Γm Γp p

/-- **Lemma 5.7's conull set is conull** (tex 1893–1898): under the almost sure inputs
`L57Inputs`, almost every point of `ν` satisfies the reading predicate `Gd57`.  The slope field
`hslope` of `RelPlaneBounds` is derived from the tail bound by Borel–Cantelli
(`ae_subexp_of_tails_fiber`) and the graph form of the transported plane (`hLr_mul_eq_grMat`);
`hy` from `hrow` (`hy_of_hrow`); `hP` from `gramDet_snoc_ptLift_pos`.

Hypotheses: `hrow` (G: "The actual row `y` has harmonic norm one", tex 1868), `hBG` (E:
`ae_baseGood`, from the canonical flag), `hyν` ((5.4) eventually at every lift, the conclusion of
`StratumInputs.ae_yperpEventually`), `H` (see `L57Inputs`). -/
theorem ae_gd57 (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (ν : Measure (unitAreaLocus A)) (hBG : ∀ᵐ x ∂ν, I.BaseGood FI Fl x)
    (hyν : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.YperpEventually p)
    (H : I.L57Inputs FI Fl Kc Γm Γp ν) : ∀ᵐ x ∂ν, I.Gd57 FI Kc Γm Γp Fl x := by
  have hsl : ∀ i, ∀ᵐ x ∂ν, i ≤ (I.G.V.N - 2) / 2 → ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop,
      ∀ p, I.G.pr p = x →
        frob (I.G.slopeM (I.EA FI Fl i p) (SL2.aSL (-(L : ℝ)) • p)) ≤ Real.exp (ε * L) := by
    intro i
    by_cases hi : i ≤ (I.G.V.N - 2) / 2
    · filter_upwards [ae_subexp_of_tails_fiber ν I.G.pr
        (fun L p => frob (I.G.slopeM (I.EA FI Fl i p) (SL2.aSL (-(L : ℝ)) • p)))
        (H.tail i hi)] with x hx _ ε hε
      exact hx ε hε
    · exact Eventually.of_forall fun x h => absurd h hi
  have hext : ∀ i, ∀ᵐ x ∂ν, i ≤ (I.G.V.N - 2) / 2 → ∀ p : I.G.Mt, I.G.pr p = x → ∀ n, ∀ ε > 0,
      ∀ᶠ L : ℕ in atTop, L ∈ I.retK Kc n p →
        extNormSq (I.G.V.N + I.G.V.r - i) (I.G.trR (SL2.aSL (-(L : ℝ))) p) ≤
            Real.exp (2 * (Γm i + ε) * L) ∧
          extNormSq (I.G.V.N + I.G.V.r - (i + 2)) (I.G.trR (SL2.aSL (-(L : ℝ))) p) ≤
            Real.exp (2 * (Γp i + ε) * L) := by
    intro i
    by_cases hi : i ≤ (I.G.V.N - 2) / 2
    · filter_upwards [H.ext i hi] with x hx _ using hx
    · exact Eventually.of_forall fun x h => absurd h hi
  have hvol : ∀ i, ∀ᵐ x ∂ν, i ≤ (I.G.V.N - 2) / 2 → ∀ p : I.G.Mt, I.G.pr p = x → ∀ n, ∀ ε > 0,
      ∀ᶠ L : ℕ in atTop, L ∈ I.retK Kc n p →
        gramDet (I.G.hL (SL2.aSL (-(L : ℝ)) • p) * I.G.absPart (I.EA FI Fl i p)) ≤
          Real.exp (2 * (-I.Λ i + ε) * L) * gramDet (I.G.hL p * I.G.absPart (I.EA FI Fl i p)) := by
    intro i
    by_cases hi : i ≤ (I.G.V.N - 2) / 2
    · filter_upwards [H.vol i hi] with x hx _ using hx
    · exact Eventually.of_forall fun x h => absurd h hi
  filter_upwards [hBG, hyν, H.ret, ae_all_iff.2 hsl, ae_all_iff.2 hext, ae_all_iff.2 hvol]
    with x hbg hyp hret hsl' hext' hvol' p hpx
  subst hpx
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  refine ⟨hbg, hyp p rfl, ?_, fun i hi n => ⟨?_, hext' i hi p rfl n, hvol' i hi p rfl n, ?_,
    I.hy_of_hrow hrow p _⟩⟩
  · obtain ⟨n, hn⟩ := hret
    exact ⟨n, hn⟩
  · rw [snoc_EA]
    exact I.gramDet_acM_mul_pos (I.gramDet_snoc_ptLift_pos FI Fl i (hi.trans hNB) hbg.1)
  · intro ε hε
    filter_upwards [hsl' i hi (2 * ε) (by positivity)] with L hL _
    refine ⟨I.G.slopeM (I.EA FI Fl i p) (SL2.aSL (-(L : ℝ)) • p),
      I.G.hLr_mul_eq_grMat _ _ (I.gramDet_hL_absPart_pos FI Fl i (hi.trans hNB) hbg.1 _),
      fun a => (mulVec_dot_le_frob _ a).trans ?_⟩
    have h2 := hL p rfl
    exact mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun j _ => mul_self_nonneg _)

/-- `dim 𝒱_a ≥ 2` (`Ω(x, y) = 1` and `Ω` is alternating) -/
lemma two_le_N (p : I.G.Mt) : 2 ≤ I.G.V.N := by
  by_contra h
  push Not at h
  have h1 := I.G.dev_area p
  rw [VModel.Ωf_apply] at h1
  have hJ : ∀ i j : Fin I.G.V.N, I.G.V.J i j = 0 := by
    intro i j
    have hij : i = j := Fin.ext (by omega)
    subst hij
    have := congrFun (congrFun I.G.V.J_anti i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    linarith
  have h0 : I.G.V.J = 0 := by ext i j; exact hJ i j
  rw [h0, Matrix.zero_mulVec, dotProduct_zero] at h1
  exact zero_ne_one h1

/-- property at every lift of almost every point ⇒ property at almost every point of the
counting lift -/
lemma ae_lift_of_ae (η : Measure (unitAreaLocus A)) {P : I.G.Mt → Prop}
    (h : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → P p) : ∀ᵐ p ∂(I.G.lift η), P p := by
  set Z := toMeasurable η {x | ¬ ∀ p : I.G.Mt, I.G.pr p = x → P p}
  have hZ0 : η Z = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 h
  have hN := I.G.lift_preimage_null η (measurableSet_toMeasurable _ _) hZ0
  refine measure_mono_null (fun p hp => ?_) hN
  exact subset_toMeasurable η _ fun hall => hp (hall p rfl)

variable {FI Fl Kc Γm Γp}

/-- **Lemma 5.7 for two centers** (tex 1884–1933, `Cover.relPlanes_eq_of_bounds`): two centers of
the conull set on a common component have the same relative plane `ℝy + Ê_i`, given the return
charts (`hR`, G) and the gap (Theorem 3.1). -/
lemma range_relPl_eq_of_good
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1)) {i : ℕ}
    (hi : i ≤ (I.G.V.N - 2) / 2) {p p' : I.G.Mt} (hp : I.Good57 FI Fl Kc Γm Γp p)
    (hp' : I.Good57 FI Fl Kc Γm Γp p') (hc : I.G.comp p = I.G.comp p') :
    LinearMap.range (I.relPl FI Fl i p).mulVecLin =
      LinearMap.range (I.relPl FI Fl i p').mulVecLin := by
  obtain ⟨R, n, hRn⟩ := hR p p' hp hp' hc
  have hy : I.yA p' = I.yA p := by rw [yA, yA, I.G.comp_fiber p p' hc]
  have h2N := I.two_le_N p
  have hiN : i + 2 ≤ I.G.V.N + I.G.V.r := by omega
  have hb' := hp'.2.2.2 i hi n
  rw [hy] at hb'
  obtain ⟨c, hc, hcc⟩ := Cover.relPlanes_eq_of_bounds R (fun j => (hRn j).1)
    (fun j => (hRn j).2) hiN (I.yA p) (I.EA FI Fl i p) (I.EA FI Fl i p') (hgap i hi)
    (hp.2.2.2 i hi n) hb'
  have h1 : I.acM * I.relPl FI Fl i p' = I.acM * I.relPl FI Fl i p * c := by
    rw [← snoc_EA, ← snoc_EA, hy, hcc]
  have h2 : (LinearMap.range (I.relPl FI Fl i p').mulVecLin).map I.acL =
      (LinearMap.range (I.relPl FI Fl i p).mulVecLin).map I.acL := by
    rw [← range_acM_mul, ← range_acM_mul, h1]
    ext v
    exact mem_range_mul_unit_iff hc v
  exact (Submodule.map_injective_of_injective I.acL_injective h2).symm

/-- **Lemma 5.7 read on almost every component** (`Cosets.ae_const_of_pairwise`): the relative
plane `ℝy + Ê_i` is almost surely constant on almost every component, for every disintegration
(7.1) of the counting lift of a measure for which almost every center is in the conull set. -/
theorem ae_range_relPl_const (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    {β : Measure I.G.Cmp} {κ' : I.G.Cmp → Measure I.G.Mt}
    (hκ' : IsFiberDisintegration (I.G.lift η) I.G.comp β κ')
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hgood : ∀ᵐ p ∂(I.G.lift η), I.Good57 FI Fl Kc Γm Γp p) {i : ℕ}
    (hi : i ≤ (I.G.V.N - 2) / 2) :
    ∀ᵐ b ∂β, ∃ U : Submodule ℝ (Fin I.G.V.dV → ℝ), ∀ᵐ p ∂κ' b,
      LinearMap.range (I.relPl FI Fl i p).mulVecLin = U := by
  have := I7.measurableEq
  set S := (toMeasurable (I.G.lift η) {p | ¬ I.Good57 FI Fl Kc Γm Γp p})ᶜ
  have hS : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hS0 : I.G.lift η Sᶜ = 0 := by
    rw [compl_compl, measure_toMeasurable]; exact ae_iff.1 hgood
  have hSG : ∀ p ∈ S, I.Good57 FI Fl Kc Γm Γp p := fun p hp => by
    by_contra h
    exact hp (subset_toMeasurable _ _ h)
  filter_upwards [Cosets.ae_const_of_pairwise hκ' hS hS0
    (fun p => LinearMap.range (I.relPl FI Fl i p).mulVecLin) (fun U U' => U = U')
    (fun p hp p' hp' hc => I.range_relPl_eq_of_good hR hgap hi (hSG p hp) (hSG p' hp') hc)]
    with b ⟨U, hU⟩
  exact ⟨U, hU.mono fun p h => h.symm⟩

/-- **A property of the relative plane read at one center of the conull set on each component
holds at almost every center** (`Cosets.ae_of_reading`; tex 2470–2472). -/
theorem ae_of_reading57 (η : Measure (unitAreaLocus A))
    {β : Measure I.G.Cmp} {κ' : I.G.Cmp → Measure I.G.Mt}
    (hκ' : IsFiberDisintegration (I.G.lift η) I.G.comp β κ')
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hgood : ∀ᵐ p ∂(I.G.lift η), I.Good57 FI Fl Kc Γm Γp p) {i : ℕ}
    (hi : i ≤ (I.G.V.N - 2) / 2) (rd : I.G.Cmp → I.G.Mt)
    (Q : I.G.Cmp → Submodule ℝ (Fin I.G.V.dV → ℝ) → Prop)
    (hrd : ∀ᵐ b ∂β, κ' b ≠ 0 → I.Good57 FI Fl Kc Γm Γp (rd b) ∧ I.G.comp (rd b) = b ∧
      Q b (LinearMap.range (I.relPl FI Fl i (rd b)).mulVecLin)) :
    ∀ᵐ p ∂(I.G.lift η), Q (I.G.comp p) (LinearMap.range (I.relPl FI Fl i p).mulVecLin) :=
  Cosets.ae_of_reading hκ' (S := {p | I.Good57 FI Fl Kc Γm Γp p}) (ae_iff.1 hgood)
    (fun p => LinearMap.range (I.relPl FI Fl i p).mulVecLin) (fun U U' => U = U')
    (fun _ hp _ hp' hc => I.range_relPl_eq_of_good hR hgap hi hp hp' hc) rd Q
    (fun _ _ _ h hU => h ▸ hU) hrd

variable (FI Fl)

/-- **The reading center** of a component for a predicate `R` on the base: the point
`Φ_b(rdPt b)` at which the generic stages are read. -/
noncomputable def rdC (R : unitAreaLocus A → Prop) (b : I.G.Cmp) : I.G.Mt :=
  I.G.Φ b (I.G.rdPt R b)

lemma genI_Φ_zero (R : unitAreaLocus A → Prop) (b : I.G.Cmp) :
    (I.genI R).G.Φ b 0 = I.rdC R b := by
  show I.G.Φ b (0 + _) = _
  rw [zero_add]; rfl

lemma genI_cmpDeck_eq (R : unitAreaLocus A → Prop) {b : I.G.Cmp}
    (hg : (I.genI R).basePt b ∈ I.G.good) :
    (I.genI R).cmpDeck b = I.G.repElt (I.rdC R b) := by
  have h := (I.genI R).cmpDeck_spec hg
  rw [genI_Φ_zero] at h
  have hb : (I.genI R).basePt b = I.G.pr (I.rdC R b) := by rw [genI_basePt]; rfl
  rw [hb] at h hg
  exact (I.G.repElt_unique hg h).symm

/-- the lifted plane read at the reading point is the point-level lift at the reading center -/
lemma genI_liftMap_eq (R : unitAreaLocus A → Prop) {b : I.G.Cmp}
    (hg : (I.genI R).basePt b ∈ I.G.good) (k : ℕ) (u : Fin k → ℝ) :
    (I.genI R).liftMap (I.canonFrames FI Fl) k b u = I.ptLift FI Fl k (I.rdC R b) *ᵥ u := by
  have hb : (I.genI R).basePt b = I.G.pr (I.rdC R b) := by rw [genI_basePt]; rfl
  rw [ptLift_mulVec, ← I.genI_cmpDeck_eq R hg, ← hb]
  rfl

/-- **The positive generic stages are the relative planes at the reading center**
(`gStages_eq_spans`): `ι_b(W_j) = S(η) ⊔ (ℝy + Ê_j)(Φ_b(rdPt b))`. -/
lemma map_gWpos_eq (Gd : unitAreaLocus A → Prop) {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (hg : I.BaseGood FI Fl ((I.genI (I.RdGood FI Fl Gd)).basePt b))
    (η : Measure (unitAreaLocus A)) {j : ℕ} (hj : j ≤ (I.G.V.N - 2) / 2) :
    (I.gWpos FI Fl Gd j η b).map (I.G.secι b) =
      I.relStab η ⊔ LinearMap.range (I.relPl FI Fl j (I.rdC (I.RdGood FI Fl Gd) b)).mulVecLin := by
  rw [(I.gStages_eq_spans FI Fl Gd hb hg η).1 j hj, relPl, range_snocCol]
  have hy : I.G.secY b = (I.G.dev (I.rdC (I.RdGood FI Fl Gd) b)).2 := by
    rw [rdC, ((I.G.sec_spec hb).2.2.2 _)]
  have hL : LinearMap.range ((I.genI (I.RdGood FI Fl Gd)).liftMap (I.canonFrames FI Fl) j b) =
      LinearMap.range (I.ptLift FI Fl j (I.rdC (I.RdGood FI Fl Gd) b)).mulVecLin := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply,
      I.genI_liftMap_eq FI Fl _ hg.1]
  rw [hy, hL, sup_comm (Submodule.span ℝ _), sup_assoc, sup_comm (Submodule.span ℝ _)]

/-- **The negative generic stages lie in the `Ω`-orthogonal of the relative plane at the reading
center** (`gStages_eq_spans`; `π⁻¹F_j^⊥ ∩ y^⊥ = (ℝy + Ê_j)^{⊥_Ω}` since `K` is the radical). -/
lemma secι_mem_omegaPerp_of_gWneg (Gd : unitAreaLocus A → Prop) {b : I.G.Cmp}
    (hb : b ∈ I.G.completeC) (hg : I.BaseGood FI Fl ((I.genI (I.RdGood FI Fl Gd)).basePt b))
    (η : Measure (unitAreaLocus A)) {j : ℕ} (hj : j ≤ (I.G.V.N - 2) / 2)
    {w : Fin (I.G.V.dV - 1) → ℝ} (hw : w ∈ I.gWneg FI Fl Gd j η b) :
    I.G.secι b w ∈
      I.omegaPerp (LinearMap.range (I.relPl FI Fl j (I.rdC (I.RdGood FI Fl Gd) b)).mulVecLin) := by
  set R := I.RdGood FI Fl Gd
  set q := I.rdC R b
  rw [(I.gStages_eq_spans FI Fl Gd hb hg η).2 j hj] at hw
  have hw' : ∀ f ∈ LinearMap.range ((I.genI R).absMap (I.canonFrames FI Fl) j b),
      I.G.V.Ωf (I.G.secι b w) f = 0 := hw
  have hy : I.G.V.Ωf (I.G.secι b w) (I.G.dev q).2 = 0 := by
    have h1 := (I.G.sec_spec hb).2.2.1 w
    have e : I.G.secY b = (I.G.dev q).2 := by
      show _ = (I.G.dev (I.G.Φ b (I.G.rdPt R b))).2
      rw [(I.G.sec_spec hb).2.2.2]
    rwa [e] at h1
  have hK : ∀ k ∈ I.G.V.K, I.G.V.Ωf (I.G.secι b w) k = 0 := fun k hk => by
    rw [Ωf_anti, (I.G.V.mem_K_iff k).1 hk, neg_zero]
  have hb' : (I.genI R).basePt b = I.G.pr q := by rw [genI_basePt]; rfl
  rintro _ ⟨c, rfl⟩
  change I.G.V.Ωf (I.G.secι b w) (I.relPl FI Fl j q *ᵥ c) = 0
  rw [relPl, snocCol_mulVec, map_add, map_smul, hy, smul_zero, add_zero]
  set u := fun k : Fin j => c k.castSucc
  have hdiff : I.ptLift FI Fl j q *ᵥ u - (I.genI R).absMap (I.canonFrames FI Fl) j b u ∈
      I.G.V.K := by
    show I.G.V.absP _ = 0
    rw [map_sub, ← I.genI_liftMap_eq FI Fl R hg.1]
    simp only [liftMap, absMap, harmLin, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
      Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply]
    rw [I.G.absP_ρ, I.G.absP_ρ, harmVec, VModel.absP_vec, VModel.absP_incl, sub_self]
  have h1 := hK _ hdiff
  rw [map_sub, hw' _ ⟨u, rfl⟩, sub_zero] at h1
  exact h1

/-- the second row is `Ω`-orthogonal to `ℝy + Ê_j` (the absolute part of `Ê_j` lies in
`B = span(πx, πy)^⊥`) -/
lemma dev_snd_mem_omegaPerp (j : ℕ) {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good) :
    (I.G.dev p).2 ∈ I.omegaPerp (LinearMap.range (I.relPl FI Fl j p).mulVecLin) := by
  set q := I.G.sec (I.G.pr p)
  have hγ : I.G.repElt p • q = p := I.G.repElt_spec hp
  have hy : (I.G.dev p).2 = I.G.ρ (I.G.repElt p) (I.G.dev q).2 := by
    conv_lhs => rw [← hγ, I.G.dev_deck]
  rintro _ ⟨c, rfl⟩
  change I.G.V.Ωf (I.G.dev p).2 (I.relPl FI Fl j p *ᵥ c) = 0
  rw [relPl, snocCol_mulVec, map_add, map_smul, I.G.V.Ωf_self, smul_zero, add_zero,
    ptLift_mulVec, hy, I.G.ρ_symp, VModel.Ωf_apply, harmVec, VModel.absP_vec]
  exact (I.G.bframe_perp q _).2

lemma omegaPerp_anti {F F' : Submodule ℝ (Fin I.G.V.dV → ℝ)} (h : F ≤ F') :
    I.omegaPerp F' ≤ I.omegaPerp F := fun _ hv f hf => hv f (h hf)

variable {FI Fl}

/-- the link of the directions for any coordinate data with the properties of
`exists_coordData_of_planes` (`exists_coeffs_of_dim`, `CoordData.Z_mulVec`) -/
lemma hlink_of_props {dw dq : ℕ} (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (Wf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 1)) ℝ)
    (Wpf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 2)) ℝ)
    (hD : ∀ᵐ p ∂(I.G.lift η),
      (∀ v, D.A p *ᵥ v ∈ LinearMap.range (Wf p).mulVecLin) ∧
      Function.Injective (D.A p).mulVec ∧
      (∀ v, (I.G.dev p).2 ⬝ᵥ (D.A p *ᵥ v) = 0) ∧
      D.e p ∈ LinearMap.range (Wpf p).mulVecLin ∧ D.e p ∉ LinearMap.range (Wf p).mulVecLin)
    (hWpfull : ∀ᵐ p ∂(I.G.lift η), 0 < gramDet (Wpf p))
    (hWy : ∀ᵐ p ∂(I.G.lift η), (I.G.dev p).2 ∈ LinearMap.range (Wf p).mulVecLin)
    (hnest : ∀ᵐ p ∂(I.G.lift η),
      LinearMap.range (Wf p).mulVecLin ≤ LinearMap.range (Wpf p).mulVecLin)
    (esec : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ)
    (hesec : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      I.G.secι (I.G.comp p) (esec (I.G.comp p)) ∈ LinearMap.range (Wpf p).mulVecLin) :
    ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → ∃ ce : IZ dw dq → ℝ,
      (∀ k, ce (Sum.inr (Sum.inr k)) = 0) ∧
        I.G.secι (I.G.comp p) (esec (I.G.comp p)) = D.Z p *ᵥ ce := by
  filter_upwards [hD, hWpfull, hWy, hnest, hesec] with p ⟨hA1, hA2, hA3, he1, he2⟩ hWp hy hn hes
    hc
  obtain ⟨a, v, t, hw⟩ := exists_coeffs_of_dim hWp (I.dev_snd_ne_zero p) hy hA1 hA2 hA3 he2 hn
    he1 _ (hes hc)
  refine ⟨Sum.elim (Sum.elim (fun _ => a) v) (Sum.elim (fun _ => t) 0), fun k => rfl, ?_⟩
  rw [hw, D.Z_mulVec]
  have h0 : (D.ιQ *ᵥ fun _ => (0 : ℝ)) = 0 := Matrix.mulVec_zero _
  simp [h0]

variable (FI Kc Γm Γp)

/-- the frame properties of coordinate data (7.3) relative to frames `Wf ⊂ Wpf` at almost
every center (the conclusion of `exists_coordData_of_planes`) together with `hlink` for the
stage direction `esec` -/
def CoordProps {dw dq : ℕ} (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (Wf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 1)) ℝ)
    (Wpf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 2)) ℝ)
    (esec : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) : Prop :=
  ∀ᵐ p ∂(I.G.lift η),
    ((∀ v, D.A p *ᵥ v ∈ LinearMap.range (Wf p).mulVecLin) ∧
      Function.Injective (D.A p).mulVec ∧
      (∀ v, (I.G.dev p).2 ⬝ᵥ (D.A p *ᵥ v) = 0) ∧
      D.e p ∈ LinearMap.range (Wpf p).mulVecLin ∧ D.e p ∉ LinearMap.range (Wf p).mulVecLin) ∧
    (I.G.comp p ∈ I.G.completeC → ∃ ce : IZ dw dq → ℝ,
      (∀ k, ce (Sum.inr (Sum.inr k)) = 0) ∧
        I.G.secι (I.G.comp p) (esec (I.G.comp p)) = D.Z p *ᵥ ce)

/-- **The paper's coordinate data of the positive stage `ℓ`** (tex 2401–2405, 2457–2482, (7.3)):
the `Q` frame is `ι_Q` of `Q = K ⊖ S(η)` (Definition 7.4); `(y, A)` frames
`W_ℓ = span(y, S(η), Ê_ℓ)` and `e ∈ W_{ℓ+1} \ W_ℓ` at almost every center; the stage direction
`gEpos ℓ` read at the reading center of Lemma 5.7 has zero `Q` coordinate. -/
def PosData (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (s ℓ : ℕ) (η : Measure (unitAreaLocus A)) (D : I.CoordData (s + ℓ) (I.G.V.r - s)) : Prop :=
  D.ιQ = I.ιQr η s ∧ I.CoordProps D η (I.WposF FI Fl η s ℓ)
    (fun p => (I.WposF FI Fl η s (ℓ + 1) p : Matrix (Fin I.G.V.dV) (Fin (s + ℓ + 2)) ℝ))
    (I.gEpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η)

/-- the dimension of `W` beyond `y` at the negative stage `k`: `dim V - k - 2` -/
def dwn (k : ℕ) : ℕ := I.G.V.dV - k - 2

/-- **The paper's coordinate data of the negative stage `k`** (tex 2492–2499): `(y, A)` frames
`W_k^- = (ℝy + Ê_k)^{⊥_Ω} = π⁻¹F_k^⊥ ∩ y^⊥` and `e ∈ W_{k-1}^- \ W_k^-` at almost every center;
the stage direction `gEneg k` read at the reading center has a coordinate expansion
(`Q = 0`). -/
def NegData (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (k : ℕ) (η : Measure (unitAreaLocus A)) (D : I.CoordData (I.dwn k) 0) : Prop :=
  I.CoordProps D η (I.WnegF FI Fl (I.dwn k + 1) k) (I.WnegF FI Fl (I.dwn k + 2) (k - 1))
    (I.gEneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η)

/-- trivial coordinate data (used only where the paper's data do not exist) -/
noncomputable def trivData (dw dq : ℕ) (ιQ : Matrix (Fin I.G.V.dV) (Fin dq) ℝ) :
    I.CoordData dw dq where
  A := fun _ => 0
  e := fun _ => 0
  ιQ := ιQ
  measurable_A := measurable_const
  measurable_e := measurable_const
  const_A := fun _ _ _ => rfl
  const_e := fun _ _ _ => rfl

open Classical in
/-- **The coordinate data of the positive stages, constructed from the canonical flag**: the
paper's data (`PosData`) where they exist (for almost every label, `posData_exists`), trivial
data with the same `Q` frame otherwise. -/
noncomputable def Dpos
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (s ℓ : ℕ) (η : Measure (unitAreaLocus A)) : I.CoordData (s + ℓ) (I.G.V.r - s) :=
  if h : ∃ D, I.PosData FI Kc Γm Γp Fl s ℓ η D then h.choose
  else I.trivData _ _ (I.ιQr η s)

open Classical in
/-- **The coordinate data of the negative stages, constructed from the canonical flag**
(`NegData` where they exist, `negData_exists`). -/
noncomputable def Dneg
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (k : ℕ) (η : Measure (unitAreaLocus A)) : I.CoordData (I.dwn k) 0 :=
  if h : ∃ D, I.NegData FI Kc Γm Γp Fl k η D then h.choose else I.trivData _ _ 0

/-- `hDQ`: the `Q` frame of the constructed data is `ι_Q` (Definition 7.4) -/
lemma Dpos_ιQ (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (s ℓ : ℕ) (η : Measure (unitAreaLocus A)) :
    (I.Dpos FI Kc Γm Γp Fl s ℓ η).ιQ = I.ιQr η s := by
  unfold Dpos
  split_ifs with h
  · exact h.choose_spec.1
  · rfl

lemma Dpos_spec {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
    {s ℓ : ℕ} {η : Measure (unitAreaLocus A)} (h : ∃ D, I.PosData FI Kc Γm Γp Fl s ℓ η D) :
    I.PosData FI Kc Γm Γp Fl s ℓ η (I.Dpos FI Kc Γm Γp Fl s ℓ η) := by
  unfold Dpos
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

lemma Dneg_spec {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
    {k : ℕ} {η : Measure (unitAreaLocus A)} (h : ∃ D, I.NegData FI Kc Γm Γp Fl k η D) :
    I.NegData FI Kc Γm Γp Fl k η (I.Dneg FI Kc Γm Γp Fl k η) := by
  unfold Dneg
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

variable {FI Kc Γm Γp}

/-- the reading centers used for Lemma 5.7: the reading center of a complete component, a
center of the conull set on any other component (if there is one) -/
noncomputable def rdAny (R : unitAreaLocus A → Prop) (Pg : I.G.Mt → Prop) (b : I.G.Cmp) :
    I.G.Mt :=
  haveI := Classical.dec (b ∈ I.G.completeC)
  haveI := Classical.dec (∃ p, Pg p ∧ I.G.comp p = b)
  if b ∈ I.G.completeC then I.rdC R b
  else if h : ∃ p, Pg p ∧ I.G.comp p = b then h.choose else I.G.Φ b 0

/-- **Reading at the reading centers**: under the hypotheses of `ae_of_reading57`, a property of
the relative plane `ℝy + Ê_i` which holds at the reading center of almost every complete
component holds at almost every center of a complete component. -/
theorem ae_of_reading_rdC (I7 : Sec7Inputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    {β : Measure I.G.Cmp} {κ' : I.G.Cmp → Measure I.G.Mt}
    (hκ' : IsFiberDisintegration (I.G.lift η) I.G.comp β κ')
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) {i : ℕ}
    (hi : i ≤ (I.G.V.N - 2) / 2) (Q : I.G.Cmp → Submodule ℝ (Fin I.G.V.dV → ℝ) → Prop)
    (hQ : ∀ b, b ∈ I.G.completeC →
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl)
        ((I.genI (I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl))).basePt b) →
      Q b (LinearMap.range
        (I.relPl FI Fl i (I.rdC (I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl)) b)).mulVecLin)) :
    ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      Q (I.G.comp p) (LinearMap.range (I.relPl FI Fl i p).mulVecLin) := by
  have := I7.measurableEq
  set R := I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl)
  have hgood : ∀ᵐ p ∂(I.G.lift η), I.Good57 FI Fl Kc Γm Γp p :=
    I.ae_lift_of_ae η (hRd.mono fun x hx p hp => hx.2 p hp)
  set S := (toMeasurable (I.G.lift η) {p | ¬ I.Good57 FI Fl Kc Γm Γp p})ᶜ
  have hS : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hS0 : I.G.lift η Sᶜ = 0 := by
    rw [compl_compl, measure_toMeasurable]; exact ae_iff.1 hgood
  have hSG : ∀ p ∈ S, I.Good57 FI Fl Kc Γm Γp p := fun p hp => by
    by_contra h
    exact hp (subset_toMeasurable _ _ h)
  have key := I.ae_of_reading57 η hκ' hR hgap hgood hi
    (I.rdAny R (I.Good57 FI Fl Kc Γm Γp))
    (fun b U => b ∈ I.G.completeC → Q b U) (by
      filter_upwards [I.ae_gStages_good I7 FI Fl (I.Gd57 FI Kc Γm Γp Fl) η hRd hκ',
        Cosets.ae_exists_mem_fiber hκ' hS hS0] with b h1 h2 hκb
      by_cases hb : b ∈ I.G.completeC
      · have hrd : I.rdAny R (I.Good57 FI Fl Kc Γm Γp) b = I.rdC R b := by
          simp only [rdAny, hb, ↓reduceIte]
        rw [hrd]
        have hg := h1 hb hκb
        refine ⟨hg.2 _ ?_, I.G.comp_Φ b hb _, fun _ => hQ b hb hg⟩
        rw [genI_basePt]; rfl
      · obtain ⟨p, hpS, hpb⟩ := h2 hκb
        have hex : ∃ p, I.Good57 FI Fl Kc Γm Γp p ∧ I.G.comp p = b := ⟨p, hSG p hpS, hpb⟩
        have hrd : I.rdAny R (I.Good57 FI Fl Kc Γm Γp) b = hex.choose := by
          simp only [rdAny, hb, hex, ↓reduceIte, ↓reduceDIte]
        rw [hrd]
        exact ⟨hex.choose_spec.1, hex.choose_spec.2, fun h => absurd h hb⟩)
  filter_upwards [key] with p hp hc
  exact hp hc

/-- **The paper's coordinate data exist at the positive stages** (for one label): from the
canonical flag, Lemma 5.7 on components (`ae_range_relPl_const`), the reading of the generic
stages at the reading center (`map_gWpos_eq`, `ae_of_reading_rdC`), and
`exists_coordData_of_planes`.

Hypotheses: `I7` (G); `hR` (G: the return charts of Lemma 5.7, `RelSecondRowCharts`, for two
centers of the conull set on a common component, "At arbitrarily late backward integer returns `l`
of `Z` to one compact set", tex 1899–1913); `hgap` (Theorem 3.1); `η` finite (D: a label); `hRd`
(the reading predicate holds `η`-almost surely; for the labels of Theorem 1.10, `ae_baseGood`,
`ae_gd57` and `ae_ae_of_bind`); `hs` (D: `dim S(η) = s`, `ExS`); `hℓ` (D: a positive stage
`ℓ < n`). -/
theorem posData_exists (I7 : Sec7Inputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (hFl : ∀ k hk, Measurable (Fl k hk))
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) {s : ℕ}
    (hs : Module.finrank ℝ (I.relStab η) = s) {ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) :
    ∃ D, I.PosData FI Kc Γm Γp Fl s ℓ η D := by
  have := I7.standardBorel
  have := I7.measurableEq
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨β, κ', -, -, hκ'⟩ :=
    Centered.exists_kernel_disintegration (I.G.lift η) I.G.measurable_comp
  have hgood : ∀ᵐ p ∂(I.G.lift η), I.Good57 FI Fl Kc Γm Γp p :=
    I.ae_lift_of_ae η (hRd.mono fun x hx p hp => hx.2 p hp)
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  set Wf := I.WposF FI Fl η s ℓ
  set Wpf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (s + ℓ + 2)) ℝ :=
    fun p => I.WposF FI Fl η s (ℓ + 1) p
  have hWfull : ∀ᵐ p ∂(I.G.lift η), 0 < gramDet (Wf p) :=
    hgood.mono fun p hp => I.gramDet_WposF_pos FI Fl hs (by omega) hp.1.1
  have hWpfull : ∀ᵐ p ∂(I.G.lift η), 0 < gramDet (Wpf p) :=
    hgood.mono fun p hp => I.gramDet_WposF_pos FI Fl hs (ℓ := ℓ + 1) (by omega) hp.1.1
  have hrW : ∀ p, LinearMap.range (Wf p).mulVecLin =
      I.relStab η ⊔ LinearMap.range (I.relPl FI Fl ℓ p).mulVecLin := fun p =>
    I.range_WposF FI Fl hs ℓ p
  have hrWp : ∀ p, LinearMap.range (Wpf p).mulVecLin =
      I.relStab η ⊔ LinearMap.range (I.relPl FI Fl (ℓ + 1) p).mulVecLin := fun p =>
    I.range_WposF FI Fl hs (ℓ + 1) p
  have hWy : ∀ᵐ p ∂(I.G.lift η), (I.G.dev p).2 ∈ LinearMap.range (Wf p).mulVecLin :=
    Eventually.of_forall fun p => by
      rw [hrW, relPl, range_snocCol]
      exact Submodule.mem_sup_right (Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self _))
  have hnest : ∀ᵐ p ∂(I.G.lift η),
      LinearMap.range (Wf p).mulVecLin ≤ LinearMap.range (Wpf p).mulVecLin :=
    hgood.mono fun p hp => by
      rw [hrW, hrWp]
      exact sup_le_sup_left (I.range_relPl_le FI Fl hp.1.2.1 hℓ) _
  have hWconst : ∀ᵐ b ∂β, ∃ W₀ : Matrix (Fin I.G.V.dV) (Fin (s + ℓ + 1)) ℝ,
      ∀ᵐ p ∂κ' b, ∃ c : Matrix (Fin (s + ℓ + 1)) (Fin (s + ℓ + 1)) ℝ, IsUnit c.det ∧
        Wf p = W₀ * c := by
    filter_upwards [I.ae_range_relPl_const I7 η hκ' hR hgap hgood (i := ℓ) (by omega),
      ae_leaf_of_ae hκ' hWfull] with b ⟨U, hU⟩ hfull
    exact frame_const_of_range hfull ⟨_, hU.mono fun p hp => by rw [hrW, hp]⟩
  have hWpconst : ∀ᵐ b ∂β, ∃ W₀ : Matrix (Fin I.G.V.dV) (Fin (s + ℓ + 2)) ℝ,
      ∀ᵐ p ∂κ' b, ∃ c : Matrix (Fin (s + ℓ + 2)) (Fin (s + ℓ + 2)) ℝ, IsUnit c.det ∧
        Wpf p = W₀ * c := by
    filter_upwards [I.ae_range_relPl_const I7 η hκ' hR hgap hgood (i := ℓ + 1) (by omega),
      ae_leaf_of_ae hκ' hWpfull] with b ⟨U, hU⟩ hfull
    exact frame_const_of_range hfull ⟨_, hU.mono fun p hp => by rw [hrWp, hp]⟩
  obtain ⟨D, hDQ, hD⟩ := I.exists_coordData_of_planes I7 η hκ' (I.ιQr η s) Wf Wpf
    (I.measurable_WposF FI Fl hFl η s ℓ) (I.measurable_WposF FI Fl hFl η s (ℓ + 1)) hWfull
    hWpfull hWy hWconst hWpconst
  -- the stage direction lies in `W_{ℓ+1}` at almost every center (Lemma 5.7 at the reading point)
  have hesec : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      I.G.secι (I.G.comp p) (I.gEpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η (I.G.comp p)) ∈
        LinearMap.range (Wpf p).mulVecLin := by
    filter_upwards [I.ae_of_reading_rdC I7 Fl η hκ' hR hgap hRd (i := ℓ + 1) (by omega)
      (fun b U => I.G.secι b (I.gEpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η b) ∈ I.relStab η ⊔ U)
      (fun b hb hg => by
        rw [← I.map_gWpos_eq FI Fl _ hb hg.1 η (j := ℓ + 1) (by omega)]
        refine Submodule.mem_map_of_mem ?_
        rw [(I.gStage_spec FI Fl _).2.1]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))] with p hp hc
    rw [hrWp]
    exact hp hc
  exact ⟨D, hDQ, (hD.and (I.hlink_of_props D η Wf Wpf hD hWpfull hWy hnest _ hesec)).mono
    fun p hp => hp⟩

/-- **The paper's coordinate data exist at the negative stages** (for one label; tex
2492–2499): `W_k^- = (ℝy + Ê_k)^{⊥_Ω}`, `W_{k-1}^-`, Lemma 5.7 on components and the reading of
`gEneg` at the reading center (`secι_mem_omegaPerp_of_gWneg`).  Hypotheses as in
`posData_exists`, with `1 ≤ k ≤ n`. -/
theorem negData_exists (I7 : Sec7Inputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (hFl : ∀ k hk, Measurable (Fl k hk))
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ (I.G.V.N - 2) / 2) :
    ∃ D, I.NegData FI Kc Γm Γp Fl k η D := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := I7.standardBorel
  have := I7.measurableEq
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨β, κ', -, -, hκ'⟩ :=
    Centered.exists_kernel_disintegration (I.G.lift η) I.G.measurable_comp
  have hgood : ∀ᵐ p ∂(I.G.lift η), I.Good57 FI Fl Kc Γm Γp p :=
    I.ae_lift_of_ae η (hRd.mono fun x hx p hp => hx.2 p hp)
  have hdV := I.dV_eq
  have hm1 : I.dwn (j + 1) + 1 + (j + 1 + 1) = I.G.V.dV := by unfold dwn; omega
  have hm2 : I.dwn (j + 1) + 2 + (j + 1) = I.G.V.dV := by unfold dwn; omega
  set Wf := I.WnegF FI Fl (I.dwn (j + 1) + 1) (j + 1)
  set Wpf := I.WnegF FI Fl (I.dwn (j + 1) + 2) j
  have hWs : ∀ p, I.G.pr p ∈ I.G.good →
      LinearMap.range (Wf p).mulVecLin =
        I.omegaPerp (LinearMap.range (I.relPl FI Fl (j + 1) p).mulVecLin) ∧
        0 < gramDet (Wf p) := fun p hp => I.WnegF_spec FI Fl (by omega) hm1 hp
  have hWps : ∀ p, I.G.pr p ∈ I.G.good →
      LinearMap.range (Wpf p).mulVecLin =
        I.omegaPerp (LinearMap.range (I.relPl FI Fl j p).mulVecLin) ∧
        0 < gramDet (Wpf p) := fun p hp => I.WnegF_spec FI Fl (by omega) hm2 hp
  have hWfull : ∀ᵐ p ∂(I.G.lift η), 0 < gramDet (Wf p) :=
    hgood.mono fun p hp => (hWs p hp.1.1).2
  have hWpfull : ∀ᵐ p ∂(I.G.lift η), 0 < gramDet (Wpf p) :=
    hgood.mono fun p hp => (hWps p hp.1.1).2
  have hWy : ∀ᵐ p ∂(I.G.lift η), (I.G.dev p).2 ∈ LinearMap.range (Wf p).mulVecLin :=
    hgood.mono fun p hp => by
      rw [(hWs p hp.1.1).1]
      exact I.dev_snd_mem_omegaPerp FI Fl (j + 1) hp.1.1
  have hnest : ∀ᵐ p ∂(I.G.lift η),
      LinearMap.range (Wf p).mulVecLin ≤ LinearMap.range (Wpf p).mulVecLin :=
    hgood.mono fun p hp => by
      rw [(hWs p hp.1.1).1, (hWps p hp.1.1).1]
      exact I.omegaPerp_anti (I.range_relPl_le FI Fl hp.1.2.1 (by omega))
  have hWconst : ∀ᵐ b ∂β, ∃ W₀ : Matrix (Fin I.G.V.dV) (Fin (I.dwn (j + 1) + 1)) ℝ,
      ∀ᵐ p ∂κ' b, ∃ c : Matrix (Fin (I.dwn (j + 1) + 1)) (Fin (I.dwn (j + 1) + 1)) ℝ,
        IsUnit c.det ∧ Wf p = W₀ * c := by
    filter_upwards [I.ae_range_relPl_const I7 η hκ' hR hgap hgood (i := j + 1) hkn,
      ae_leaf_of_ae hκ' hWfull, ae_leaf_of_ae hκ' hgood] with b ⟨U, hU⟩ hfull hg
    refine frame_const_of_range hfull ⟨I.omegaPerp U, ?_⟩
    filter_upwards [hU, hg] with p hp hgp
    rw [(hWs p hgp.1.1).1, hp]
  have hWpconst : ∀ᵐ b ∂β, ∃ W₀ : Matrix (Fin I.G.V.dV) (Fin (I.dwn (j + 1) + 2)) ℝ,
      ∀ᵐ p ∂κ' b, ∃ c : Matrix (Fin (I.dwn (j + 1) + 2)) (Fin (I.dwn (j + 1) + 2)) ℝ,
        IsUnit c.det ∧ Wpf p = W₀ * c := by
    filter_upwards [I.ae_range_relPl_const I7 η hκ' hR hgap hgood (i := j) (by omega),
      ae_leaf_of_ae hκ' hWpfull, ae_leaf_of_ae hκ' hgood] with b ⟨U, hU⟩ hfull hg
    refine frame_const_of_range hfull ⟨I.omegaPerp U, ?_⟩
    filter_upwards [hU, hg] with p hp hgp
    rw [(hWps p hgp.1.1).1, hp]
  obtain ⟨D, -, hD⟩ := I.exists_coordData_of_planes I7 η hκ' 0 Wf Wpf
    (I.measurable_WnegF FI Fl hFl _ _) (I.measurable_WnegF FI Fl hFl _ _) hWfull
    hWpfull hWy hWconst hWpconst
  have hesec : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      I.G.secι (I.G.comp p) (I.gEneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) (j + 1) η (I.G.comp p)) ∈
        LinearMap.range (Wpf p).mulVecLin := by
    filter_upwards [I.ae_of_reading_rdC I7 Fl η hκ' hR hgap hRd (i := j) (by omega)
      (fun b U => I.G.secι b (I.gEneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) (j + 1) η b) ∈
        I.omegaPerp U)
      (fun b hb hg => by
        refine I.secι_mem_omegaPerp_of_gWneg FI Fl _ hb hg.1 η (j := j) (by omega) ?_
        have h := (I.gStage_spec FI Fl (I.Gd57 FI Kc Γm Γp Fl)).2.2.2 (j + 1) (by omega) η b
        change I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) j η b = _ at h
        rw [h]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)),
      hgood] with p hp hgp hc
    rw [(hWps p hgp.1.1).1]
    exact hp hc
  exact ⟨D, (hD.and (I.hlink_of_props D η Wf Wpf hD hWpfull hWy hnest _ hesec)).mono
    fun p hp => hp⟩

end StratumInputs

variable [hS : IsAbelianStratum g κ A]

end Thm18

end RationalBilliards
