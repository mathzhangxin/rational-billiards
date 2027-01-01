/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.SquareTilingAsPolygons

/-!
# The glued squares are the surface

`Q` is the tiling by unit squares of a translation structure with Gaussian integral periods
(`Strata/E5_Tiling.lean`), `Q.S.poly` the system of its squares.

* **`Tile.homeo`**: the glued squares are homeomorphic to the surface; the point `z` of the closed
  square `i` goes to `Q.Jb i z`, which is `Q.J i z` off the corners.

No `sorry`, no axiom.
-/

open Set Filter Topology Function
open scoped Manifold

namespace RationalBilliards
namespace Sat20

open PolySystem PolySystem.Three Sec13 Sat13 Sat18

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a : Dynamics.TranslationStructure S₀ p₀ κ}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-- (D) the closed unit square -/
def Cq : Set ℂ := {z | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1}

lemma closure_rect : closure (Table.rect 1 1).carrier = Cq := by
  have h : (Table.rect 1 1).carrier = Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1 := rfl
  rw [h, Complex.closure_reProdIm, closure_Ioo zero_ne_one]; rfl

lemma cq_cases {z : ℂ} (hz : z ∈ Cq) : z ∈ Dm ∨ ∃ j, z = (s j).1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  by_cases h : z ∈ Dm
  · exact Or.inl h
  right
  rw [mem_dm, not_lt] at h
  have a1 : |z.re - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have a2 : |z.im - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have b1 : |z.re - 1 / 2| = 1 / 2 := by linarith
  have b2 : |z.im - 1 / 2| = 1 / 2 := by linarith
  have c1 : z.re = 0 ∨ z.re = 1 := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 b1 with h | h
    · right; linarith
    · left; linarith
  have c2 : z.im = 0 ∨ z.im = 1 := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 b2 with h | h
    · right; linarith
    · left; linarith
  rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
  · exact ⟨0, Complex.ext c1 c2⟩
  · exact ⟨3, Complex.ext c1 c2⟩
  · exact ⟨1, Complex.ext c1 c2⟩
  · exact ⟨2, Complex.ext c1 c2⟩

lemma corner_notMem (j : Fin 4) : (s j).1 ∉ Dm := by
  rw [mem_dm]; fin_cases j <;> norm_num [s, abs_of_pos, abs_of_neg]

lemma corner_mem_cq (j : Fin 4) : (s j).1 ∈ Cq := by
  fin_cases j <;> norm_num [s, Cq]

namespace Tile

variable (Q : Tile a 𝓛)

open Classical in
/-- (D) the coordinates on the closed squares -/
noncomputable def Jb (i : Q.I) (z : ℂ) : S₀ :=
  if z ∈ Dm then Q.J i z else Q.vx (Q.S.vc i (SqSys.cidx z))

lemma Jb_dm (i : Q.I) {z : ℂ} (hz : z ∈ Dm) : Q.Jb i z = Q.J i z := ite_eq_left hz

lemma Jb_s (i : Q.I) (j : Fin 4) : Q.Jb i (s j).1 = Q.vx (Q.S.vc i j) := by
  unfold Jb; rw [ite_eq_right (corner_notMem j), SqSys.cidx_s]

lemma continuousOn_Jb (i : Q.I) : ContinuousOn (Q.Jb i) Cq := by
  intro z hz
  rcases cq_cases hz with h | ⟨j, rfl⟩
  · refine ((Q.sol i z h).cont.congr ?_).continuousWithinAt
    filter_upwards [isOpen_dm.mem_nhds h] with w hw using (Q.Jb_dm i hw).symm
  · have h1 : Tendsto (Q.Jb i) (𝓝[insert (s j).1 Dm] (s j).1) (𝓝 (Q.vx (Q.S.vc i j))) := by
      rw [nhdsWithin_insert]
      refine Tendsto.sup ?_ ?_
      · rw [← Q.Jb_s i j]; exact tendsto_pure_nhds _ _
      · have h2 := Q.corner i (SqSys.cb j).1 (SqSys.cb j).2
        rw [← SqSys.s_fst] at h2
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw using (Q.Jb_dm i hw).symm
    show Tendsto (Q.Jb i) (𝓝[Cq] (s j).1) (𝓝 (Q.Jb i (s j).1))
    rw [Q.Jb_s]
    refine h1.mono_left ?_
    let F : Set ℂ := range (fun j => (s j).1) \ {(s j).1}
    have hF : Fᶜ ∈ 𝓝 (s j).1 :=
      ((finite_range fun j => (s j).1).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        fun h => h.2 rfl
    refine nhdsWithin_le_iff.2 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hF] with w hw hw'
    rcases cq_cases hw with h | ⟨k, rfl⟩
    · exact Or.inr h
    · left
      by_contra h
      exact hw' ⟨⟨k, rfl⟩, h⟩

lemma Jb_not (i : Q.I) {z : ℂ} (hz : z ∉ Dm) : Q.Jb i z = Q.vx (Q.S.vc i (SqSys.cidx z)) :=
  ite_eq_right hz

omit Q in
lemma side_cases (j : Fin 4) {z : ℂ} (hz : z ∈ segment ℝ (s j).1 (s j).2) :
    ((z = (s j).1 ∨ z = (s j).2) ∧ z ∉ Dm ∧ z + shd j ∉ Dm) ∨ (z ∈ Dm ∧ z + shd j ∈ Dm) := by
  have h1 : (s j).2 ∉ Dm := by rw [← s_succ]; exact corner_notMem _
  have h2 : (s j).1 + shd j ∉ Dm := by
    have e : (s j).1 + shd j = (s (j + 3)).1 := by
      fin_cases j <;> simp [s, shd, Complex.ext_iff]
    rw [e]; exact corner_notMem _
  have h3 : (s j).2 + shd j ∉ Dm := by
    have e : (s j).2 + shd j = (s (j + 2)).1 := by
      fin_cases j <;> simp [s, shd, Complex.ext_iff]
    rw [e]; exact corner_notMem _
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
  rcases hu.eq_or_lt with rfl | hu
  · obtain rfl : v = 1 := by linarith
    refine Or.inl ⟨Or.inr (by simp), ?_⟩
    simpa using ⟨h1, h3⟩
  rcases hv.eq_or_lt with rfl | hv
  · obtain rfl : u = 1 := by linarith
    refine Or.inl ⟨Or.inl (by simp), ?_⟩
    simpa using ⟨corner_notMem j, h2⟩
  right
  obtain rfl : u = 1 - v := by linarith
  have a1 : |v - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have a2 : |1 - v - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  constructor <;> rw [mem_dm] <;> fin_cases j <;> simp [s, shd] <;> norm_num [abs_of_pos] at * <;>
    linarith

/-- the coordinates of neighbours agree -/
lemma J_nb (i : Q.I) (j : Fin 4) {z : ℂ} (h1 : z ∈ Dm) (h2 : z + shd j ∈ Dm) :
    Q.J (Q.S.nb i j) (z + shd j) = Q.J i z := by
  fin_cases j
  · have e : z + shd 0 = z + Complex.I := by simp [shd, Complex.ext_iff]
    have := Q.up (Q.S.u.symm i) z h1 (e ▸ h2)
    rw [Equiv.apply_symm_apply, ← e] at this
    exact this
  · have e : z + shd 1 + 1 = z := by simp [shd, Complex.ext_iff]
    have := Q.right i _ h2 (by rw [show z + shd ⟨1, by omega⟩ + 1 = z from e]; exact h1)
    rw [show z + shd ⟨1, by omega⟩ + 1 = z from e] at this
    exact this.symm
  · have e : z + shd 2 + Complex.I = z := by simp [shd, Complex.ext_iff]
    have := Q.up i _ h2 (by rw [show z + shd ⟨2, by omega⟩ + _ = z from e]; exact h1)
    rw [show z + shd ⟨2, by omega⟩ + _ = z from e] at this
    exact this.symm
  · have e : z + shd 3 = z + 1 := by simp [shd, Complex.ext_iff]
    have := Q.right (Q.S.r.symm i) z h1 (e ▸ h2)
    rw [Equiv.apply_symm_apply, ← e] at this
    exact this

/-- the coordinates agree across the sides -/
lemma Jb_glue (i : Q.I) (j : Fin 4) {z : ℂ} (hz : z ∈ segment ℝ (s j).1 (s j).2) :
    Q.Jb (Q.S.nb i j) (z + shd j) = Q.Jb i z := by
  rcases side_cases j hz with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [Q.Jb_not _ h2, Q.Jb_not _ h3]
    refine congrArg Q.vx (Q.S.vc_step (v := (i, z)) (w := (Q.S.nb i j, z + shd j)) ?_).symm
    exact ⟨s j, Q.S.mem_poly i j, h1, by rw [SqSys.next_poly, SqSys.shift_poly]⟩
  · rw [Q.Jb_dm _ h1, Q.Jb_dm _ h2]; exact Q.J_nb i j h1 h2

/-- the surface glued from the squares -/
theorem geo : GeoSys Q.S.poly := Q.S.geoSys_poly

omit Q in
lemma closure_piece {I V : Type} {S : SqSys I V} (i : I) : closure (S.poly.piece i) = Cq :=
  closure_rect

/-- (D) the map from the glued squares -/
noncomputable def toS : Q.geo.Space → S₀ :=
  Quot.lift (fun q : Pt Q.S.poly => Q.Jb q.1 q.2.1) fun q q' h => by
    obtain ⟨e, he, h1, h2⟩ := h
    obtain ⟨j, rfl⟩ := mem_sides.1 he
    have e1 : q'.1 = Q.S.nb q.1 j := (congrArg Prod.fst h2).trans (Q.S.next_poly _ _)
    have e2 : (q'.2 : ℂ) = q.2.1 + shd j :=
      (congrArg Prod.snd h2).trans (congrArg (q.2.1 + ·) (Q.S.shift_poly _ _))
    rw [e1, e2]; exact (Q.Jb_glue _ _ h1).symm

lemma toS_pt (i : Q.I) (z : ℂ) (hz : z ∈ closure (Q.S.poly.piece i)) :
    Q.toS (Q.geo.pt i z hz) = Q.Jb i z := rfl

lemma continuous_toS : Continuous Q.toS := by
  refine continuous_quot_lift _ (continuous_sigma fun i => ?_)
  refine (Q.continuousOn_Jb i).comp_continuous continuous_subtypeVal fun z => ?_
  rw [← closure_piece (S := Q.S) i]; exact z.2

lemma surjective_toS : Surjective Q.toS := fun x => by
  rcases Q.surj x with ⟨v, rfl⟩ | ⟨i, z, hz, h1, h2, rfl⟩
  · obtain ⟨i, rfl⟩ := Q.S.surj v
    refine ⟨Q.geo.pt i (s 0).1 (by rw [closure_piece]; exact corner_mem_cq 0), ?_⟩
    rw [toS_pt, Jb_s]; rfl
  · exact ⟨Q.geo.pt i z (by rw [closure_piece]; exact ⟨h1, h2⟩), by rw [toS_pt, Q.Jb_dm i hz]⟩

lemma pt_nb (i : Q.I) (j : Fin 4) {z w : ℂ} (hz : z ∈ segment ℝ (s j).1 (s j).2)
    (hw : w = z + shd j) (h1 : z ∈ closure (Q.S.poly.piece i))
    (h2 : w ∈ closure (Q.S.poly.piece (Q.S.nb i j))) :
    Q.geo.pt i z h1 = Q.geo.pt (Q.S.nb i j) w h2 := by
  refine mk_eq_of_gstep ⟨s j, Q.S.mem_poly i j, hz, ?_⟩
  rw [SqSys.next_poly, SqSys.shift_poly]
  exact Prod.ext rfl hw

omit Q in
lemma mem_side_right {z : ℂ} (h : z.re = 1) (h' : z.im ∈ Icc (0 : ℝ) 1) :
    z ∈ segment ℝ (s 1).1 (s 1).2 :=
  ⟨1 - z.im, z.im, by linarith [h'.2], h'.1, by ring, by
    simp [s, Complex.ext_iff, h]⟩

omit Q in
lemma mem_side_top {z : ℂ} (h : z.im = 1) (h' : z.re ∈ Icc (0 : ℝ) 1) :
    z ∈ segment ℝ (s 2).1 (s 2).2 :=
  ⟨z.re, 1 - z.re, h'.1, by linarith [h'.2], by ring, by
    simp [s, Complex.ext_iff, h]⟩

lemma injective_toS : Injective Q.toS := by
  intro x x' hx
  obtain ⟨⟨i, z, hz⟩, rfl⟩ := mk_surjective x
  obtain ⟨⟨i', z', hz'⟩, rfl⟩ := mk_surjective x'
  have hx' : Q.Jb i z = Q.Jb i' z' := hx
  have hC : z ∈ Cq := by rw [← closure_piece (S := Q.S) i]; exact hz
  have hC' : z' ∈ Cq := by rw [← closure_piece (S := Q.S) i']; exact hz'
  have hmem : ∀ i j, (s j).1 ∈ closure (Q.S.poly.piece i) := fun i j => by
    rw [closure_piece]; exact corner_mem_cq j
  rcases cq_cases hC with h | ⟨j, rfl⟩ <;> rcases cq_cases hC' with h' | ⟨j', rfl⟩
  · rw [Q.Jb_dm _ h, Q.Jb_dm _ h'] at hx'
    -- the cases of points on a common side
    have hr : ∀ i i' z z' (hz : z ∈ closure (Q.S.poly.piece i))
        (hz' : z' ∈ closure (Q.S.poly.piece i')), z ∈ Cq → z' ∈ Cq → z ∈ Dm → z' ∈ Dm →
        Q.J i z = Q.J i' z' → z = z' + 1 → Q.geo.pt i z hz = Q.geo.pt i' z' hz' := by
      rintro i i' z z' hz hz' hC hC' h h' e rfl
      rw [Q.right i z' h' h] at e
      obtain rfl := Q.inj' _ _ _ h' e
      have h1 : (z' + 1).re = 1 := by
        have a1 := hC.1.2; have a2 := hC'.1.1
        simp only [Complex.add_re, Complex.one_re] at a1 ⊢; linarith
      exact Q.pt_nb i 1 (mem_side_right h1 hC.2) (by simp [shd, Complex.ext_iff]) hz hz'
    have hu : ∀ i i' z z' (hz : z ∈ closure (Q.S.poly.piece i))
        (hz' : z' ∈ closure (Q.S.poly.piece i')), z ∈ Cq → z' ∈ Cq → z ∈ Dm → z' ∈ Dm →
        Q.J i z = Q.J i' z' → z = z' + Complex.I → Q.geo.pt i z hz = Q.geo.pt i' z' hz' := by
      rintro i i' z z' hz hz' hC hC' h h' e rfl
      rw [Q.up i z' h' h] at e
      obtain rfl := Q.inj' _ _ _ h' e
      have h1 : (z' + Complex.I).im = 1 := by
        have a1 := hC.2.2; have a2 := hC'.2.1
        simp only [Complex.add_im, Complex.I_im] at a1 ⊢; linarith
      exact Q.pt_nb i 2 (mem_side_top h1 hC.1) (by simp [shd, Complex.ext_iff]) hz hz'
    obtain ⟨m, n, hmn⟩ := Q.inj _ _ _ _ h h' hx'
    rcases dm_sub h h' hmn with e | e | e | e | e
    · subst e
      obtain rfl := Q.inj' _ _ _ h hx'
      rfl
    · exact hr _ _ _ _ hz hz' hC hC' h h' hx' e
    · exact (hr _ _ _ _ hz' hz hC' hC h' h hx'.symm e).symm
    · exact hu _ _ _ _ hz hz' hC hC' h h' hx' e
    · exact (hu _ _ _ _ hz' hz hC' hC h' h hx'.symm e).symm
  · rw [Q.Jb_dm _ h, Q.Jb_s] at hx'; exact absurd hx' (Q.notV _ _ h _)
  · rw [Q.Jb_dm _ h', Q.Jb_s] at hx'; exact absurd hx'.symm (Q.notV _ _ h' _)
  · rw [Q.Jb_s, Q.Jb_s] at hx'
    have h1 := Q.vx_inj hx'
    refine Q.S.vertex_rel (fun i j => Q.geo.pt i (s j).1 (hmem i j)) (fun i => ?_) (fun i => ?_)
      (fun i => ?_) (fun i => ?_) h1
    · exact Q.pt_nb i 1 (left_mem_segment ℝ _ _) (by simp [s, shd, Complex.ext_iff]) _ _
    · exact Q.pt_nb i 1 (by rw [← show (s 2).1 = (s 1).2 from s_succ 1]
                            exact right_mem_segment ℝ _ _) (by simp [s, shd, Complex.ext_iff]) _ _
    · exact Q.pt_nb i 2 (by rw [← show (s 3).1 = (s 2).2 from s_succ 2]
                            exact right_mem_segment ℝ _ _) (by simp [s, shd, Complex.ext_iff]) _ _
    · exact Q.pt_nb i 2 (left_mem_segment ℝ _ _) (by simp [s, shd, Complex.ext_iff]) _ _

/-- (D) **the glued squares are the surface** -/
noncomputable def homeo : Q.geo.Space ≃ₜ S₀ :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective Q.toS ⟨Q.injective_toS, Q.surjective_toS⟩) Q.continuous_toS

lemma homeo_pt (i : Q.I) (z : ℂ) (hz : z ∈ closure (Q.S.poly.piece i)) :
    Q.homeo (Q.geo.pt i z hz) = Q.Jb i z := rfl

end Tile

end Sat20
end RationalBilliards
