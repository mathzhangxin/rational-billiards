/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.SurfacesOfOneComponent
import RationalBilliards.Sec15_LShape.FewerSquares
import RationalBilliards.Sec15_LShape.IsomorphismFromSquares
import RationalBilliards.Sec15_LShape.SquaresOfLSurface
import RationalBilliards.Sec15_LShape.CuspOfDirection
import RationalBilliards.Strata.E1_PeriodsAdditive

/-!
# Every level cover of `H(2)` contains the L-shaped surfaces

Paper v14, tex 219–224, 368–371, 752–756: a point `P : StratumPt 2 (2)` carries a finite level cover
of a component of `H(2)`, the stratum of the surfaces of genus two with one double zero.

* `exists_gauss_pt`: the cover contains a square-tiled surface (relative periods in `ℤ[i]`);
* `exists_move`: it is closed under linear maps of positive determinant, up to isomorphism;
* `InS P Y`: (D) it contains a surface tiled by unit squares with the squares `Y`; `InS.shear`,
  `InS.turn`: this is invariant under `SL(2, ℤ)`;
* `exists_primitive`: it contains one whose period lattice is `ℤ²`, the one with the fewest squares;
* `exists_two_cyl`: so it contains `S2(1, w, 0, 0, k, 1)` (`Sq.exists_lam`);
* **`exists_lX`**: this is an L-shaped surface `lX a b` up to a linear map.

No `sorry`, no axiom.
-/

open MeasureTheory Set Filter Topology Metric Dynamics Function Equiv
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace OneH2

open Sec13 Sat11Top Sat12Com Sat13 Sat19 Sat20 Moduli

section Affine

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- a matrix of positive determinant is a scaling of a matrix of determinant one -/
lemma exists_scale_sl {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : 0 < B.det) :
    ∃ (r : {r : ℝ // 0 < r}) (A : SL(2, ℝ)),
      B = ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * A.val := by
  have hr := Real.sqrt_pos.2 hB
  refine ⟨⟨√B.det, hr⟩, ⟨(√B.det)⁻¹ • B, ?_⟩, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt hB.le, inv_mul_cancel₀ hB.ne']
  · change B = (√B.det • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((√B.det)⁻¹ • B)
    rw [smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

/-- **every linear map of positive determinant is the derivative of an affine homeomorphism to
another structure** -/
theorem exists_affine (hm : 0 < m) (hinj : Injective p₀) (a : TranslationStructure S₀ p₀ κ)
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : 0 < B.det) :
    ∃ (b : TranslationStructure S₀ p₀ κ) (f : S₀ ≃ₜ S₀), IsAffineHomeo a b B f := by
  obtain ⟨r, A, rfl⟩ := exists_scale_sl hB
  obtain ⟨y, hy⟩ := exists_rl hm hinj A (mkS a)
  obtain ⟨b, hb⟩ := mkS_surj y
  obtain ⟨f, hf, -⟩ := hy.rep hm rfl hb
  obtain ⟨c, hc⟩ := exists_isLinearlyDeformedBy_scale b r.2
  exact ⟨c, _, hf.trans (IsAffineHomeo.of_isLinearlyDeformedBy hc)⟩

/-- an isomorphism between affine images gives an isomorphism of the structures -/
theorem iso_of_affine {T₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀]
    [ConnectedSpace T₀] [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
    {q₀ : Fin m → T₀} {a a' : TranslationStructure S₀ p₀ κ} {b c : TranslationStructure T₀ q₀ κ}
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : IsUnit B.det) {g : S₀ ≃ₜ S₀} (hg : IsAffineHomeo a a' B g)
    {Ψ : S₀ ≃ₜ T₀} (hΨ : IsoTS a' b Ψ) {f : T₀ ≃ₜ T₀} (hf : IsAffineHomeo c b B f) :
    IsoTS a c ((g.trans Ψ).trans f.symm) := by
  have hf' := hf.symm hB
  refine ⟨fun i => ?_, ?_, ?_, fun x hx v => ?_⟩
  · change f.symm (Ψ (g (p₀ i))) = q₀ i
    rw [hg.map_marked, hΨ.marks, hf.symm_marked]
  · exact hf'.smooth.comp (hΨ.smooth.comp hg.smooth fun x hx => hg.notMem hx) fun x hx =>
      hΨ.notMem (hg.notMem hx)
  · exact hg.smooth_symm.comp (hΨ.smooth_symm.comp hf.smooth fun x hx => hf.notMem hx) fun x hx =>
      hΨ.notMem_symm (hf.notMem hx)
  · have h1 := hg.notMem hx
    have h2 := hΨ.notMem h1
    obtain ⟨a1, a2⟩ := aff_hd hg hx
    obtain ⟨b1, b2⟩ := aff_hd hf' h2
    have h3 : dm ((g.trans Ψ).trans f.symm) x =
        (dm f.symm (Ψ (g x))).comp ((dm Ψ (g x)).comp (dm g x)) :=
      (HD.comp (f := fun x => Ψ (g x)) b1 ((hΨ.hd h1).comp a1)).dm_eq
    rw [h3]
    have e1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L (dm Ψ (g x) (dm g x v))) b2
    have e2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) a2
    refine e1.trans ?_
    change lm B⁻¹ (cv b (Ψ (g x)) (dm Ψ (g x) (dm g x v))) = _
    rw [hΨ.form _ h1]
    refine (congrArg (lm B⁻¹) e2).trans ?_
    change lm B⁻¹ (lm B (cv a x v)) = _
    rw [← lm_mul, Matrix.nonsing_inv_mul _ hB, lm_one]

end Affine

variable (P : StratumPt 2 (![2] : Fin 1 → ℕ))

/-- **the cover is closed under linear maps of positive determinant** -/
theorem exists_move (y : P.X) {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : 0 < B.det) :
    ∃ (y' : P.X) (f : P.𝔐.S₀ ≃ₜ P.𝔐.S₀), IsAffineHomeo (P.𝔐.α y) (P.𝔐.α y') B f := by
  obtain ⟨r, A, rfl⟩ := exists_scale_sl hB
  obtain ⟨f, hf⟩ := P.𝔐.spec.2.2.1 A y
  obtain ⟨β, h1, h2⟩ := P.𝔐.spec.2.2.2.1 r (A • y)
  obtain ⟨g, hg⟩ := IsAffineHomeo.of_markedDiffeo h2
  have h3 := (hf.trans (IsAffineHomeo.of_isLinearlyDeformedBy h1)).trans (hg.symm (by simp))
  rw [inv_one, one_mul] at h3
  exact ⟨_, _, h3⟩

/-- a twisted map at a surface of the cover is a map at another surface of it -/
theorem untwist {y : P.X} {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : 0 < B.det) {G : P.𝔐.S₀ → T}
    (hG : TorM (P.𝔐.α y) (lm B) G) : ∃ (y' : P.X) (F' : P.𝔐.S₀ → T), TorMap (P.𝔐.α y') F' ∧
      ∃ f : P.𝔐.S₀ ≃ₜ P.𝔐.S₀, ∀ x, F' (f x) = G x := by
  obtain ⟨y', f, hf⟩ := exists_move P y hB
  have h1 : TorM (P.𝔐.α y) ((ContinuousLinearMap.id ℝ ℂ).comp (lm B)) G := by
    rwa [ContinuousLinearMap.id_comp]
  exact ⟨y', _, (h1.push hf).of_id, f, fun x => congrArg G (f.symm_apply_apply x)⟩

/-- the squares of a map -/
lemma exists_squares {y : P.X} {F : P.𝔐.S₀ → T} (H : TorMap (P.𝔐.α y) F) : Nonempty (Pre F) := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural (P.𝔐.α y)
  exact exists_pre H h𝓛 ⟨_, H.marked 0⟩

/-- **the cover contains a square-tiled surface** -/
theorem exists_gauss_pt : ∃ (y : P.X) (F : P.𝔐.S₀ → T), TorMap (P.𝔐.α y) F := by
  have hinj := P.𝔐.spec.1
  let a := P.𝔐.α (P.x : P.X)
  obtain ⟨ζ, hζ, h1⟩ := exists_cut hinj (isCl_cv a)
  obtain ⟨r, e, ξ, hξ, h2⟩ := exists_intg_comb hζ
  obtain ⟨ε, A, hA⟩ := exists_linFam hinj a fun k => (hξ k).1
  obtain ⟨M, x, y, hM, hv⟩ := exists_gauss_near e hA.pos
  set v : Fin r → ℂ := fun k => ((x k : ℂ) + y k * Complex.I) / M - e k with hvd
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hG : Gauss (scl hinj ⟨M, hM0⟩ (A v)) := fun δ hδ => by
    choose n hn using fun k => (hξ k).2 δ hδ
    refine ⟨∑ k, x k * n k, ∑ k, y k * n k, ?_⟩
    have hl : ∀ k, IsCl (ξ k) := fun k => (hξ k).1.1
    rw [cv_scl, fP_smul, hA.cv_eq v hv, fP_add (isCl_cv a) (lin_mem (fun k => (hξ k).1) v).1 hδ.1,
      fP_lin hl v hδ.1, ← h1 δ hδ, h2 δ hδ, ← Finset.sum_add_distrib, Finset.mul_sum]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hn, hvd]
    field_simp
    ring
  obtain ⟨F, H⟩ := exists_tor Nat.one_pos hG
  -- the path in the linear family
  have hε : ∀ s : unitInterval, ‖((s : ℝ) : ℂ) • v‖ < ε := fun s => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) s.2.2).trans_lt hv
  have hfam := hA.family (T := unitInterval) (g := fun s => ((s : ℝ) : ℂ) • v) (by fun_prop) hε
  obtain ⟨c, -, -, hc⟩ := P.𝔐.spec.2.2.2.2.2.1 (P.x : P.X) _ hfam (equiv_of_cv (by
    have : (((0 : unitInterval) : ℝ) : ℂ) • v = 0 := by simp
    rw [this]; exact hA.cv_zero))
  have h5 := hc 1
  have h6 : (((1 : unitInterval) : ℝ) : ℂ) • v = v := by simp
  rw [h6] at h5
  obtain ⟨g, hg⟩ := IsAffineHomeo.of_markedDiffeo h5
  have hg' := hg.symm (by simp)
  rw [inv_one] at hg'
  let B : Matrix (Fin 2) (Fin 2) ℝ := (M : ℝ) • 1
  have hBa : ∀ z : ℂ, lm B z = (M : ℂ) * z := fun z =>
    Complex.ext (by simp [B, lm_re]) (by simp [B, lm_im])
  have hG' : TorM (A v) ((lm B).comp (lm 1)) F := ⟨H.marked, fun x g hg => by
    have h7 : ∀ᶠ y in 𝓝 x, HD (fun y => (M : ℂ) * g y) (cv (scl hinj ⟨M, hM0⟩ (A v)) y) y := by
      filter_upwards [hg] with y hy
      have h8 := HD.outer (lm B).hasFDerivAt hy
      rw [cv_scl]
      have e1 : (lm B).comp (cv (A v) y) = (((M : ℝ) : ℂ) • cv (A v)) y := by
        ext1 u; exact hBa _
      have e2 : (fun x => lm B (g x)) = fun y => (M : ℂ) * g y := funext fun y => hBa _
      rw [e1, e2] at h8
      exact h8
    filter_upwards [H.loc x _ h7] with y hy
    rw [hy, ContinuousLinearMap.comp_apply, lm_one, hBa, mul_sub]⟩
  obtain ⟨y', F', H', -⟩ := untwist P (y := c 1) (B := B)
    (by simp only [B, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]; positivity)
    (hG'.push hg')
  exact ⟨y', F', H'⟩

/-- (D) the cover contains a surface tiled by unit squares, with the squares `Y` -/
def InS (Y : Sq.Surf) : Prop := ∃ (y : P.X) (F : P.𝔐.S₀ → T) (_ : TorMap (P.𝔐.α y) F) (Q : Pre F)
  (h : Sq.IsH2 Q.r Q.u), @Sq.ofFin Q.I Q.finI Q.r Q.u h = Y

variable {P}

lemma InS.of_conj {y : P.X} {F : P.𝔐.S₀ → T} (H : TorMap (P.𝔐.α y) F) (Q : Pre F) {ι : Type}
    [Finite ι] {r u : Perm ι} (h : Sq.IsH2 r u) {e : ι ≃ Q.I} (he : Sq.Conj r u Q.r Q.u e) :
    InS P (Sq.ofFin h) := by
  have := Q.finI
  exact ⟨y, F, H, Q, he.isH2 h, (Sq.ofFin_eq_iff _ _).2 ⟨_, he.symm⟩⟩

/-- a linear map of the squares -/
lemma InS.step {y : P.X} {F : P.𝔐.S₀ → T} (H : TorMap (P.𝔐.α y) F)
    {N : Matrix (Fin 2) (Fin 2) ℤ} (hN : 0 < N.det) {ι : Type} [Finite ι] {r u : Perm ι}
    (h : Sq.IsH2 r u)
    (hc : ∀ Q' : Pre fun x => Nb N (F x), ∃ e : ι ≃ Q'.I, Sq.Conj r u Q'.r Q'.u e) :
    InS P (Sq.ofFin h) := by
  have hd : (rl N).det = (N.det : ℝ) := by simp [rl, Matrix.det_fin_two]
  obtain ⟨y', F', H', f, hf⟩ := untwist P (by rw [hd]; exact_mod_cast hN) (torM_nb H N)
  obtain ⟨Q'⟩ := exists_squares P H'
  obtain ⟨e, he⟩ := hc (pull Q' f hf)
  exact InS.of_conj H' Q' h he

lemma InS.shear {Y : Sq.Surf} (h : InS P Y) : InS P (Sq.shear Y) := by
  obtain ⟨y, F, H, Q, h, rfl⟩ := h
  have := Q.finI
  obtain ⟨𝓛, h𝓛⟩ := exists_natural (P.𝔐.α y)
  rw [Sq.shear_ofFin]
  exact InS.step H (N := !![1, 1; 0, 1]) (by simp [Matrix.det_fin_two]) _
    fun Q' => shear_corr H h𝓛 Q Q'

lemma InS.turn {Y : Sq.Surf} (h : InS P Y) : InS P (Sq.turn Y) := by
  obtain ⟨y, F, H, Q, h, rfl⟩ := h
  have := Q.finI
  obtain ⟨𝓛, h𝓛⟩ := exists_natural (P.𝔐.α y)
  rw [Sq.turn_ofFin]
  exact InS.step H (N := !![0, -1; 1, 0]) (by simp [Matrix.det_fin_two]) _
    fun Q' => turn_corr H h𝓛 Q Q'

/-- the shear has finite order on every surface -/
lemma exists_shear_iter (Y : Sq.Surf) : ∃ n, Sq.shear^[n] (Sq.shear Y) = Y := by
  have h1 : ∀ (n : ℕ) {ι : Type} [Finite ι] {r u : Perm ι} (h : Sq.IsH2 r u),
      ∃ h' : Sq.IsH2 r (u * r⁻¹ ^ n), Sq.shear^[n] (Sq.ofFin h) = Sq.ofFin h' := by
    intro n ι _ r u h
    induction n with
    | zero =>
      have e : u = u * r⁻¹ ^ 0 := by rw [pow_zero, mul_one]
      exact ⟨e ▸ h, by rw [iterate_zero, id]; congr 1⟩
    | succ n ih =>
      obtain ⟨h', e⟩ := ih
      have h3 : (u * r⁻¹ ^ n) * r⁻¹ = u * r⁻¹ ^ (n + 1) := by rw [pow_succ, mul_assoc]
      refine ⟨h3 ▸ h'.shear, ?_⟩
      rw [iterate_succ_apply', e, Sq.shear_ofFin]
      congr 1
  obtain ⟨n, r, u, h, rfl⟩ : ∃ (n : ℕ) (r u : Perm (Fin n)) (h : Sq.IsH2 r u), Y = Sq.ofFin h := by
    induction Y using Quotient.inductionOn with
    | h A => exact ⟨A.n, A.r, A.u, A.isH2, (Sq.mk_eq_ofFin (A := A) (e := Equiv.refl _) A.isH2
        ⟨fun _ => rfl, fun _ => rfl⟩).symm⟩
  have h0 := orderOf_pos r
  refine ⟨orderOf r - 1, ?_⟩
  rw [← iterate_succ_apply, show (orderOf r - 1).succ = orderOf r by omega]
  obtain ⟨h', e⟩ := h1 (orderOf r) h
  rw [e]
  congr 1
  rw [inv_pow, pow_orderOf_eq_one, inv_one, mul_one]

/-- **the squares may be moved in the orbit of `SL(2, ℤ)`** -/
theorem InS.orbit {Y Y' : Sq.Surf} (h : InS P Y) (hY : Quot.mk Sq.Move Y = Quot.mk Sq.Move Y') :
    InS P Y' := by
  refine (Sq.eq_of_orbit (f := InS P) (fun Y => propext ⟨fun h => ?_, InS.shear⟩)
    (fun Y => propext ⟨fun h => ?_, InS.turn⟩) hY).mp h
  · obtain ⟨n, hn⟩ := exists_shear_iter Y
    rw [← hn]
    clear hn
    induction n with
    | zero => exact h
    | succ n ih => rw [iterate_succ_apply']; exact ih.shear
  · rw [← Sq.turn_turn Y]; exact h.turn

variable (P)

/-- **the cover contains a primitive square-tiled surface** -/
theorem exists_primitive : ∃ Y, InS P Y ∧ Sq.Prim Y := by
  classical
  let N : ℕ → Prop := fun n => ∃ (y : P.X) (F : P.𝔐.S₀ → T) (_ : TorMap (P.𝔐.α y) F) (Q : Pre F),
    Nat.card Q.I = n
  have hN : ∃ n, N n := by
    obtain ⟨y, F, H⟩ := exists_gauss_pt P
    obtain ⟨Q⟩ := exists_squares P H
    exact ⟨_, y, F, H, Q, rfl⟩
  obtain ⟨y, F, H, Q, hQ⟩ := Nat.find_spec hN
  obtain ⟨𝓛, h𝓛⟩ := exists_natural (P.𝔐.α y)
  have h2 := isH2_pre H h𝓛 Q
  have := Q.finI
  refine ⟨_, ⟨y, F, H, Q, h2, rfl⟩, (Sq.lattice_ofFin h2).2 ?_⟩
  by_contra hL
  obtain ⟨B, G, hB, hG, hlt⟩ := exists_fewer H h𝓛 Q hL
  obtain ⟨y', F', H', f, hf⟩ := untwist P hB hG
  obtain ⟨Q'⟩ := exists_squares P H'
  exact Nat.find_min hN (hQ ▸ hlt (pull Q' f hf)) ⟨y', F', H', Q', rfl⟩

/-- **the cover contains a surface `S2(1, w, 0, 0, k, 1)`** -/
theorem exists_two_cyl : ∃ (w k : ℕ) (hw : 1 < w) (hk : 0 < k),
    InS P (Sq.S2 one_pos hw one_pos (one_pos.trans hw) hk one_pos) := by
  obtain ⟨Y, hY, hp⟩ := exists_primitive P
  have hq : Sq.PrimQ (Quot.mk Sq.Move Y) := fun Y' h =>
    (Sq.eq_of_orbit Sq.prim_shear Sq.prim_turn h).mpr hp
  obtain ⟨w, s, a, g, H⟩ := Sq.exists_one hq Y rfl
  obtain ⟨w', k, H'⟩ := Sq.exists_lam hq g w s a H
  have hw' : 0 < w' := by obtain ⟨s, H⟩ := H'; exact one_pos.trans H.2.1
  obtain ⟨_, hw, _, _, hk, _, e⟩ := H'.all hw'
  exact ⟨w', k, hw, hk, hY.orbit e.symm⟩

/-- the sides of the L-shaped surface `lX (1 / w) (1 / (1 + k))` -/
lemma exists_fits {w k : ℕ} (hw : 1 < w) (hk : 0 < k) : ∃ (a b : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) (x y : ℝ), Fits (lDims ha ha1 hb hb1) x y w k := by
  have hw0 : (1 : ℝ) < w := by exact_mod_cast hw
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have ha : (0 : ℝ) < 1 / w := by positivity
  have ha1 : (1 : ℝ) / w < 1 := by rw [div_lt_one (by linarith)]; exact hw0
  have hb : (0 : ℝ) < 1 / (1 + k) := by positivity
  have hb1 : (1 : ℝ) / (1 + k) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hs : 0 < Table.lScale (1 / w) (1 / (1 + k)) := div_pos one_pos (Real.sqrt_pos.2
    (add_pos hb (mul_pos ha (sub_pos.2 hb1))))
  refine ⟨_, _, ha, ha1, hb, hb1, w / Table.lScale (1 / w) (1 / (1 + k)),
    (1 + k) / Table.lScale (1 / w) (1 / (1 + k)), ?_⟩
  set s := Table.lScale (1 / (w : ℝ)) (1 / (1 + k))
  have hw1 : (w : ℝ) ≠ 0 := by linarith
  have hk1 : (1 + k : ℝ) ≠ 0 := by linarith
  refine ⟨by positivity, by positivity, hw, hk, ?_, ?_, ?_, ?_⟩
  · change s * (1 / w) * (w / s) = 1; field_simp
  · change s * (1 - 1 / w) * (w / s) = w - 1; field_simp
  · change s * (1 / (1 + k)) * ((1 + k) / s) = 1; field_simp
  · change s * (1 - 1 / (1 + k)) * ((1 + k) / s) = k; field_simp; ring

/-- **every level cover of a component of `H(2)` contains an L-shaped surface** (tex 219–224,
370–371, 752–756) -/
theorem exists_lX : ∃ (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (y : unitAreaLocus P.A), StratumPt.IsPt (lX ha ha1 hb hb1) (P.at y) := by
  obtain ⟨w, k, hw, hk, y, F, H, Q, hQ, hY⟩ := exists_two_cyl P
  have := Q.finI
  obtain ⟨a, b, ha, ha1, hb, hb1, s, t, hfit⟩ := exists_fits hw hk
  refine ⟨a, b, ha, ha1, hb, hb1, ?_⟩
  set D := lDims ha ha1 hb hb1 with hD
  obtain ⟨G, hG, hGp⟩ := exists_torM_L hfit
  have hB : 0 < (!![s, 0; 0, t] : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [Matrix.det_fin_two_of]; have := mul_pos hfit.hx hfit.hy; linarith
  obtain ⟨b', f, hf⟩ := exists_affine Nat.one_pos D.zero_spec.1 D.trans hB
  have hG' : TorM D.trans ((ContinuousLinearMap.id ℝ ℂ).comp (lm !![s, 0; 0, t])) G := by
    rw [ContinuousLinearMap.id_comp]; exact hG
  have H' := (hG'.push hf).of_id
  obtain ⟨𝓛, h𝓛⟩ := exists_natural b'
  obtain ⟨Q'⟩ := exists_pre H' h𝓛 ⟨_, H'.marked 0⟩
  obtain ⟨e, he⟩ := conj_L hfit hw hk H' Q' f fun i z hz => by
    rw [comp_apply, f.symm_apply_apply, hGp i z hz]
  obtain ⟨e', he'⟩ := (Sq.ofFin_eq_iff _ _).1 hY
  have he'' : Sq.Conj Q.r Q.u Q'.r Q'.u (e'.trans e) :=
    ⟨fun j => by simp [he'.1, he.1], fun j => by simp [he'.2, he.2]⟩
  obtain ⟨Ψ, hΨ⟩ := iso_of_conj H Q H' Q' he''
  -- back by the inverse of the diagonal map
  have hBu : IsUnit (!![s, 0; 0, t] : Matrix (Fin 2) (Fin 2) ℝ).det := hB.ne'.isUnit
  obtain ⟨y', g, hg⟩ := exists_move P y (B := (!![s, 0; 0, t] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹) (by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_pos.2 hB)
  have hg' := hg.symm (by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact (inv_pos.2 hB).ne'.isUnit)
  rw [Matrix.nonsing_inv_nonsing_inv _ hBu] at hg'
  have hΘ := iso_of_affine hBu hg' hΨ hf
  set Θ := (g.symm.trans Ψ).trans f.symm
  -- the form of `lX` is the form of the L
  have hcv : cv (LSurf.norm D) = cv D.trans := by
    funext x; ext1 v
    have h1 : (LSurf.norm D).complexCovector x v =
        (((√(LSurf.ar D))⁻¹ : ℝ) : ℂ) * D.trans.complexCovector x v :=
      (exists_scaled D.trans (inv_pos.2 (Real.sqrt_pos.2 (LSurf.ar_pos D)))).choose_spec.1 x v
    have h2 : (((√(LSurf.ar D))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [show LSurf.ar D = 1 from ar_lDims ha ha1 hb hb1, Real.sqrt_one, inv_one,
        Complex.ofReal_one]
    exact h1.trans (by rw [h2, one_mul]; rfl)
  have hΘ' : IsoTS (P.𝔐.α y') (LSurf.norm D) Θ := ⟨hΘ.marks, hΘ.smooth, hΘ.smooth_symm,
    fun x hx v => by rw [hcv]; exact hΘ.form x hx v⟩
  have h2 := Sat13.flatArea_iso Θ hΘ'.smooth hΘ'.form
  have h3 : flatArea (LSurf.norm D) = 1 := (lX ha ha1 hb hb1).area
  rw [h3, Sat13.flatArea_eq P.𝔐] at h2
  have h4 : P.A y' = 1 := ENNReal.ofReal_eq_one.1 h2.symm
  exact ⟨⟨y', h4⟩, (Generic.realizes_iff P y').2 ⟨Θ, hΘ'⟩⟩

end OneH2
end RationalBilliards
