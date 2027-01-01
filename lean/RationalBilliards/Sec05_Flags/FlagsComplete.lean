/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.CanonicalPlane

/-!
# Proposition 5.3: the whole canonical flag

`Sec05_Flags/CanonicalPlane.lean` constructs, for each dimension `k`, the canonical measurable plane
field
`F_k` over `ρ`: every `U`-invariant lift of `ρ` to `k`-planes is its graph measure, and `F_k` is
`U`-equivariant (Proposition 5.3 (i)).  This file proves the remaining assertions of
Proposition 5.3 (i) about the flag as a whole, each a consequence of this uniqueness:

* `ae_nested`: the planes are nested, `F_k ⊂ F_{k+1}` almost surely.  The paper obtains "a
  `U`-invariant measure on complete flags of `B` over `ρ` by averaging over intervals and using
  compactness of the fibers"; its projections to `k`- and `(k+1)`-planes are `U`-invariant lifts,
  hence the graph measures of `F_k` and `F_{k+1}`, and the flags it charges are nested.  The
  averaging is `GrowthSetup.exists_invariant_lift` (`Sec07_Leaves/InvariantLift.lean`), applied to a
  bundle of
  incident pairs with heights pulled back from the base.  The incidence is expressed by the
  measurable condition `exists_mul_eq_iff`.
* `ae_perp_eq`: `F_k^{⊥_B} = F_{d-k}` almost surely ("by taking the orthogonal flag"): the
  symplectic complement commutes with the symplectic cocycle (`perp_smul`, from the uniqueness
  of orthogonal complements `exists_mul_eq_of_orth`), so the graph measure of `F_k^⊥` is
  `U`-invariant.

The bundles of planes (`PlaneBundle`), the bundle of incident pairs and the symplectic
complement map are data (in the paper: Grassmannians and flag manifolds of the Hodge bundle).
-/

open MeasureTheory Filter Topology Module
open scoped ENNReal MatrixGroups

namespace RationalBilliards

/-! ### Orthogonal complements -/

section Orth

open Matrix

private lemma rank_eq_of_gramDet_pos {d m : ℕ} {R : Matrix (Fin d) (Fin m) ℝ}
    (h : 0 < gramDet R) : R.rank = m := by
  rw [← Matrix.rank_transpose_mul_self, Matrix.rank_of_isUnit _
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h.ne')), Fintype.card_fin]

/-- **uniqueness of the orthogonal complement**: two nondegenerate `m`-frames orthogonal to the
same nondegenerate `k`-frame in dimension `k + m` span the same plane -/
theorem exists_mul_eq_of_orth {d k m : ℕ} (hdim : k + m = d) {N : Matrix (Fin d) (Fin k) ℝ}
    {R R' : Matrix (Fin d) (Fin m) ℝ} (hN : 0 < gramDet N) (hR : 0 < gramDet R)
    (hR' : 0 < gramDet R') (h : R.transpose * N = 0) (h' : R'.transpose * N = 0) :
    ∃ c : Matrix (Fin m) (Fin m) ℝ, IsUnit c.det ∧ R' = R * c := by
  have hker : ∀ {X : Matrix (Fin d) (Fin m) ℝ}, X.transpose * N = 0 →
      LinearMap.range X.mulVecLin ≤ LinearMap.ker N.transpose.mulVecLin := by
    intro X hX v hv
    obtain ⟨u, rfl⟩ := hv
    have e : N.transpose * X = 0 := by
      rw [← Matrix.transpose_transpose (N.transpose * X), Matrix.transpose_mul,
        Matrix.transpose_transpose, hX, Matrix.transpose_zero]
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      e, Matrix.zero_mulVec]
  have hfin : finrank ℝ (LinearMap.ker N.transpose.mulVecLin) = m := by
    have h1 := LinearMap.finrank_range_add_finrank_ker N.transpose.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, rank_eq_of_gramDet_pos hN,
      finrank_fin_fun] at h1
    omega
  have hRr : LinearMap.range R.mulVecLin = LinearMap.ker N.transpose.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq (hker h)
      (by rw [Matrix.finrank_range_mulVecLin, rank_eq_of_gramDet_pos hR, hfin])
  have hsub : LinearMap.range R'.mulVecLin ≤ LinearMap.range R.mulVecLin := hRr ▸ hker h'
  have hG : IsUnit (R.transpose * R).det := isUnit_iff_ne_zero.2 hR.ne'
  obtain ⟨c, hc⟩ : ∃ c : Matrix (Fin m) (Fin m) ℝ,
      c = (R.transpose * R)⁻¹ * R.transpose * R' := ⟨_, rfl⟩
  have hproj : R * c = R' := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    obtain ⟨u, hu⟩ := hsub (LinearMap.mem_range_self R'.mulVecLin v)
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hu
    change (R * c) *ᵥ v = R' *ᵥ v
    calc (R * c) *ᵥ v = (R * ((R.transpose * R)⁻¹ * R.transpose)) *ᵥ (R' *ᵥ v) := by
          rw [hc, Matrix.mulVec_mulVec]
          simp only [Matrix.mul_assoc]
      _ = (R * ((R.transpose * R)⁻¹ * (R.transpose * R))) *ᵥ u := by
          rw [← hu, Matrix.mulVec_mulVec]
          simp only [Matrix.mul_assoc]
      _ = R' *ᵥ v := by rw [Matrix.nonsing_inv_mul _ hG, Matrix.mul_one, hu]
  refine ⟨c, ?_, hproj.symm⟩
  have h2 := gramDet_mul_right R c
  rw [hproj] at h2
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [h0] at h2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h2
  rw [h2] at hR'
  exact lt_irrefl _ hR'

end Orth

namespace PlaneBundle

/-! ### Incidence of frames, in measurable form -/

/-- for a nondegenerate frame `Q`, the column space of `P` lies in that of `Q` iff
`Q adj(QᵀQ) Qᵀ P = det(QᵀQ) P` (a multiple of the orthogonal projection) -/
theorem exists_mul_eq_iff {d k m : ℕ} {P : Matrix (Fin d) (Fin k) ℝ}
    {Q : Matrix (Fin d) (Fin m) ℝ} (hQ : 0 < gramDet Q) :
    (∃ c : Matrix (Fin m) (Fin k) ℝ, P = Q * c) ↔
      Q * (Q.transpose * Q).adjugate * Q.transpose * P = (Q.transpose * Q).det • P := by
  have hG : (Q.transpose * Q).det ≠ 0 := hQ.ne'
  constructor
  · rintro ⟨c, rfl⟩
    rw [Matrix.mul_assoc (Q * _), ← Matrix.mul_assoc Q.transpose, Matrix.mul_assoc Q,
      ← Matrix.mul_assoc _ (Q.transpose * Q), Matrix.adjugate_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul]
  · intro h
    refine ⟨(Q.transpose * Q).det⁻¹ • ((Q.transpose * Q).adjugate * Q.transpose * P), ?_⟩
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, smul_smul,
      inv_mul_cancel₀ hG, one_smul]

/-! ### Nestedness -/

variable {Ω Z Z' W ι ι' : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [MulAction SL(2, ℝ) Ω] [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction SL(2, ℝ) Z] [MetricSpace Z'] [SecondCountableTopology Z']
  [MeasurableSpace Z'] [BorelSpace Z'] [MulAction SL(2, ℝ) Z'] [MetricSpace W]
  [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W] [MulAction SL(2, ℝ) W]
  {d k : ℕ}

/-- the image of a `U`-invariant lift under an equivariant bundle map is a `U`-invariant
lift -/
private lemma map_invariant_lift {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MulAction SL(2, ℝ) X] [MulAction SL(2, ℝ) Y] {p : X → Y} (hp : Measurable p)
    (hpeq : ∀ (g : SL(2, ℝ)) x, p (g • x) = g • p x)
    (hX : ∀ g : SL(2, ℝ), Measurable fun x : X => g • x)
    (hY : ∀ g : SL(2, ℝ), Measurable fun y : Y => g • y) {ν : Measure X}
    (hν : ∀ t : ℝ, ν.map (fun x => SL2.uSL t • x) = ν) :
    ∀ t : ℝ, (ν.map p).map (fun y => SL2.uSL t • y) = ν.map p := by
  intro t
  rw [Measure.map_map (hY _) hp]
  have e : (fun y => SL2.uSL t • y) ∘ p = p ∘ fun x => SL2.uSL t • x := by
    funext x
    simp [hpeq]
  rw [e, ← Measure.map_map hp (hX _), hν t]

/-- under the graph measure of a section `F`, almost every plane is the value of `F` at its
base point -/
private lemma ae_eq_section {X : Type*} [MeasurableSpace X] (B : PlaneBundle Ω Z ι d k)
    (ρ : Measure Ω) {F : Ω → Z} (hF : Measurable F) (hπF : ∀ x, B.π (F x) = x)
    {ν : Measure X} {p : X → Z} (hp : Measurable p) (h : ν.map p = ρ.map F) :
    ∀ᵐ w ∂ν, F (B.π (p w)) = p w := by
  have hD : MeasurableSet {z : Z | F (B.π z) = z} :=
    measurableSet_eq_fun (hF.comp B.π_cont.measurable) measurable_id
  have h1 : ∀ᵐ z ∂(ρ.map F), F (B.π z) = z := by
    rw [ae_map_iff hF.aemeasurable hD]
    exact ae_of_all _ fun x => by rw [hπF]
  rw [← h] at h1
  exact (ae_map_iff hp.aemeasurable hD).1 h1

/-- **Proposition 5.3: nestedness of the canonical flag.**  Hypotheses:
* `B`, `B'` (D): the bundles of `k`- and `(k+1)`-planes of `B` (as in
  `Sec05_Flags/CanonicalPlane.lean`).
* `W`, `p`, `q`, `hp`–`hinc`, `sec` (D): the bundle of incident pairs (partial flags) with its
  continuous `SL(2, ℝ)`-action, equivariant projections and a measurable section (e.g. the
  coordinate flags); `hproper` (D): "compactness of the fibers" (flag manifolds are compact).
* `hρ`, `hH`, `hCb` (Section 4.1, (4.4)): `ρ` is `U`-invariant with the height bound.
* `huniq`, `huniq'` (Proposition 5.3 (i), `exists_canonical_plane`): every `U`-invariant lift of
  `ρ` is the graph measure of `F`, resp. `F'`. Conclusion: `F x ⊂ F' x` almost surely. -/
theorem ae_nested (B : PlaneBundle Ω Z ι d k) (B' : PlaneBundle Ω Z' ι' d (k + 1))
    (p : W → Z) (q : W → Z') (hp : Continuous p) (hq : Continuous q)
    (hpeq : ∀ (g : SL(2, ℝ)) (w : W), p (g • w) = g • p w)
    (hqeq : ∀ (g : SL(2, ℝ)) (w : W), q (g • w) = g • q w)
    (hπ : ∀ w, B'.π (q w) = B.π (p w))
    (hW : ∀ g : SL(2, ℝ), Continuous fun w : W => g • w)
    (hWu : Continuous fun a : ℝ × W => SL2.uSL a.1 • a.2)
    (hproper : ∀ K : Set Z, IsCompact K → IsCompact (p ⁻¹' K))
    (hinc : ∀ w, ∃ c : Matrix (Fin (k + 1)) (Fin k) ℝ, B.frame (p w) = B'.frame (q w) * c)
    (sec : Ω → W) (hsec : Measurable sec) (hπsec : ∀ x, B.π (p (sec x)) = x)
    (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞) (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (hρ : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) (hH : B.HeightBound Cb ρ)
    {F : Ω → Z} (hF : Measurable F) (hπF : ∀ x, B.π (F x) = x)
    (huniq : ∀ ν : Measure Z, IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map B.π = ρ → ν = ρ.map F)
    {F' : Ω → Z'} (hF' : Measurable F') (hπF' : ∀ x, B'.π (F' x) = x)
    (huniq' : ∀ ν : Measure Z', IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map B'.π = ρ → ν = ρ.map F') :
    ∀ᵐ x ∂ρ, ∃ c : Matrix (Fin (k + 1)) (Fin k) ℝ, B.frame (F x) = B'.frame (F' x) * c := by
  -- the walk data on the bundle of pairs: heights pulled back by `p`, zero cocycle
  let G : GrowthSetup W ι :=
    { act_cont := hW
      act_cont_u := hWu
      c := fun _ _ => 0
      c_mul := fun _ _ _ => by simp
      c_cont := fun _ => continuous_const
      c_cont_u := continuous_const
      Cc := 0
      c_bdd_u := fun _ _ _ => by simp
      c_bdd_a := fun _ => by simp
      f := fun a w => B.f a (p w)
      f_lsc := fun a L => (B.f_lsc a L).preimage hp
      a₀ := B.a₀
      f_proper := fun L hL => hproper _ (B.f_proper L hL)
      drift := fun a => by
        obtain ⟨m, hm, Bd, hBd, h⟩ := B.drift a
        exact ⟨m, hm, Bd, hBd, fun w => by simpa only [hpeq] using h (p w)⟩ }
  have hπW : Continuous fun w => B.π (p w) := B.π_cont.comp hp
  have hπWeq : ∀ (g : SL(2, ℝ)) (w : W), B.π (p (g • w)) = g • B.π (p w) := fun g w => by
    rw [hpeq, B.π_eq]
  have hρf : ∫⁻ x, B.fΩ B.a₀ x ∂ρ ≠ ∞ := by
    have h := hH 0 B.a₀
    have e : (fun x : Ω => SL2.aSL (-((0 : ℕ) : ℝ)) • x) = id := by
      funext x
      simp [SL2.aSL_zero]
    rw [e, Measure.map_id] at h
    exact ne_top_of_le_ne_top (hCb _) h
  have hν₀ : IsProbabilityMeasure (ρ.map sec) :=
    (Measure.isProbabilityMeasure_map_iff hsec.aemeasurable).2 inferInstance
  have hν₀π : (ρ.map sec).map (fun w => B.π (p w)) = ρ := by
    rw [Measure.map_map hπW.measurable hsec]
    have e : (fun w => B.π (p w)) ∘ sec = id := funext hπsec
    rw [e, Measure.map_id]
  obtain ⟨ν, hν, hνU, hνρ⟩ := G.exists_invariant_lift B.actΩ_meas (fun w => B.π (p w)) hπW
    hπWeq (B.fΩ B.a₀) (B.fΩ_meas _) (fun w => B.f_eq _ _) ρ hρ hρf (ρ.map sec) hν₀π
  -- its projections are `U`-invariant lifts, hence the graph measures of `F` and `F'`
  have hWm : ∀ g : SL(2, ℝ), Measurable fun w : W => g • w := fun g => (hW g).measurable
  have hZm : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z := fun g =>
    (B.act_cont g).measurable
  have hZ'm : ∀ g : SL(2, ℝ), Measurable fun z : Z' => g • z := fun g =>
    (B'.act_cont g).measurable
  have hpF : ν.map p = ρ.map F := by
    refine huniq _ ((Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).2 hν)
      (map_invariant_lift hp.measurable hpeq hWm hZm hνU) ?_
    rw [Measure.map_map B.π_cont.measurable hp.measurable]
    exact hνρ
  have hqF : ν.map q = ρ.map F' := by
    refine huniq' _ ((Measure.isProbabilityMeasure_map_iff hq.measurable.aemeasurable).2 hν)
      (map_invariant_lift hq.measurable hqeq hWm hZ'm hνU) ?_
    rw [Measure.map_map B'.π_cont.measurable hq.measurable]
    have e : B'.π ∘ q = fun w => B.π (p w) := funext hπ
    rw [e]
    exact hνρ
  have h1 := ae_eq_section B ρ hF hπF hp.measurable hpF
  have h2 := ae_eq_section B' ρ hF' hπF' hq.measurable hqF
  -- the incidence, as a measurable condition on the base
  obtain ⟨Inc, hInc⟩ : ∃ Inc : Set Ω, Inc = {x | B'.frame (F' x) *
      ((B'.frame (F' x)).transpose * B'.frame (F' x)).adjugate * (B'.frame (F' x)).transpose *
        B.frame (F x) =
      ((B'.frame (F' x)).transpose * B'.frame (F' x)).det • B.frame (F x)} := ⟨_, rfl⟩
  have hIncm : MeasurableSet Inc := by
    rw [hInc]
    have hQ : Measurable fun x => B'.frame (F' x) := B'.frame_meas.comp hF'
    have hP : Measurable fun x => B.frame (F x) := B.frame_meas.comp hF
    have hcont1 : Continuous fun A : Matrix (Fin d) (Fin (k + 1)) ℝ × Matrix (Fin d) (Fin k) ℝ =>
        A.1 * (A.1.transpose * A.1).adjugate * A.1.transpose * A.2 := by fun_prop
    have hcont2 : Continuous fun A : Matrix (Fin d) (Fin (k + 1)) ℝ × Matrix (Fin d) (Fin k) ℝ =>
        (A.1.transpose * A.1).det • A.2 := by fun_prop
    have hm1 := hcont1.measurable.comp (hQ.prodMk hP)
    have hm2 := hcont2.measurable.comp (hQ.prodMk hP)
    simp only [Function.comp_def] at hm1 hm2
    exact measurableSet_eq_fun hm1 hm2
  have hIncW : ∀ᵐ w ∂ν, B.π (p w) ∈ Inc := by
    filter_upwards [h1, h2] with w hw1 hw2
    rw [hInc]
    show _ = _
    rw [hπ] at hw2
    rw [hw1, hw2]
    exact (exists_mul_eq_iff (B'.frame_pos (q w))).1 (hinc w)
  have hIncρ : ∀ᵐ x ∂ρ, x ∈ Inc := by
    rw [← hνρ]
    exact (ae_map_iff hπW.measurable.aemeasurable hIncm).2 hIncW
  filter_upwards [hIncρ] with x hx
  rw [hInc] at hx
  exact (exists_mul_eq_iff (B'.frame_pos (F' x))).2 hx

/-! ### The symplectic complement -/

/-- the symplectic complement commutes with the cocycle: if `perp z` is the plane of dimension
`m = d - k` that is `J`-orthogonal to `z`, then `perp (g • z) = g • perp z` -/
theorem perp_smul {Z'' ι'' : Type*} [MetricSpace Z''] [SecondCountableTopology Z'']
    [MeasurableSpace Z''] [BorelSpace Z''] [MulAction SL(2, ℝ) Z''] {m : ℕ} (hdim : k + m = d)
    (B : PlaneBundle Ω Z ι d k) (B'' : PlaneBundle Ω Z'' ι'' d m) (hA : B''.A = B.A)
    (perp : Z → Z'') (hπperp : ∀ z, B''.π (perp z) = B.π z)
    (horth : ∀ z, (B''.frame (perp z)).transpose * B.J * B.frame z = 0)
    (g : SL(2, ℝ)) (z : Z) : perp (g • z) = g • perp z := by
  obtain ⟨c₁, hc₁, h₁⟩ := B''.frame_smul g (perp z)
  obtain ⟨c₂, hc₂, h₂⟩ := B.frame_smul g z
  rw [hA, hπperp] at h₁
  have hJo : B.J.transpose * B.J = 1 := B.J_orth
  have hN : 0 < gramDet (B.J * B.frame (g • z)) := by
    rw [gramDet_orthogonal_mul hJo]
    exact B.frame_pos _
  have hR : (B''.frame (g • perp z)).transpose * (B.J * B.frame (g • z)) = 0 := by
    rw [h₁, h₂]
    have e : (B.A g (B.π z) * B''.frame (perp z) * c₁).transpose *
        (B.J * (B.A g (B.π z) * B.frame z * c₂)) =
        c₁.transpose * ((B''.frame (perp z)).transpose *
          ((B.A g (B.π z)).transpose * B.J * B.A g (B.π z)) * B.frame z) * c₂ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e, B.A_symp, horth, Matrix.mul_zero, Matrix.zero_mul]
  have hR' : (B''.frame (perp (g • z))).transpose * (B.J * B.frame (g • z)) = 0 := by
    rw [← Matrix.mul_assoc]
    exact horth _
  obtain ⟨c, hc, hcc⟩ := exists_mul_eq_of_orth hdim hN (B''.frame_pos _) (B''.frame_pos _) hR hR'
  refine (B''.frame_ext _ _ ?_ ⟨c, hc, hcc⟩).symm
  rw [B''.π_eq, hπperp, hπperp, B.π_eq]

/-- **Proposition 5.3 (i): `F_i^{⊥_B} = F_{2n-i}`.**  Hypotheses: `B`, `B''` (D) the bundles of
`k`- and `m`-planes of the same symplectic cocycle (`hA`), `k + m = d`; `perp` (D) the symplectic
complement, characterized by `hπperp`, `horth` ("`F_i^{⊥_B}`": the `J`-orthogonal plane of
complementary dimension); `hFU` (Proposition 5.3 (i)) the graph measure of `F` is `U`-invariant;
`huniq''` (Proposition 5.3 (i)) `F''` is the canonical field of `m`-planes. Conclusion: the
symplectic complement of `F x` is `F'' x` almost surely ("Uniqueness also gives
`F_i^{⊥_B}=F_{2n-i}`, by taking the orthogonal flag"). -/
theorem ae_perp_eq {Z'' ι'' : Type*} [MetricSpace Z''] [SecondCountableTopology Z'']
    [MeasurableSpace Z''] [BorelSpace Z''] [MulAction SL(2, ℝ) Z''] {m : ℕ} (hdim : k + m = d)
    (B : PlaneBundle Ω Z ι d k) (B'' : PlaneBundle Ω Z'' ι'' d m) (hA : B''.A = B.A)
    (perp : Z → Z'') (hperp : Measurable perp)
    (hπperp : ∀ z, B''.π (perp z) = B.π z)
    (horth : ∀ z, (B''.frame (perp z)).transpose * B.J * B.frame z = 0)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] {F : Ω → Z} (hF : Measurable F)
    (hπF : ∀ x, B.π (F x) = x)
    (hFU : ∀ t : ℝ, (ρ.map F).map (fun z => SL2.uSL t • z) = ρ.map F)
    {F'' : Ω → Z''} (hF'' : Measurable F'') (hπF'' : ∀ x, B''.π (F'' x) = x)
    (huniq'' : ∀ ν : Measure Z'', IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map B''.π = ρ → ν = ρ.map F'') :
    ∀ᵐ x ∂ρ, perp (F x) = F'' x := by
  have hGm : Measurable fun x => perp (F x) := hperp.comp hF
  have hmap : ρ.map (fun x => perp (F x)) = (ρ.map F).map perp := by
    rw [Measure.map_map hperp hF]
    rfl
  have hGU : ∀ t : ℝ, (ρ.map (fun x => perp (F x))).map (fun z => SL2.uSL t • z) =
      ρ.map (fun x => perp (F x)) := by
    rw [hmap]
    exact map_invariant_lift hperp (perp_smul hdim B B'' hA perp hπperp horth)
      (fun g => (B.act_cont g).measurable) (fun g => (B''.act_cont g).measurable) hFU
  exact B''.ae_eq_of_unique ρ hF'' hπF'' huniq'' hGm (ae_of_all _ fun x => by
    rw [hπperp, hπF]) hGU

end PlaneBundle

end RationalBilliards
