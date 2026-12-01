import UV.RelativeChordGreen

/-! A uniform bound on the actual periodized massive Dirac inverse,
with distance measured to the period lattice in the locked plane. -/
noncomputable section
namespace UV.RelativeSoft
set_option maxHeartbeats 600000
open MeasureTheory Set Real Metric
open scoped Matrix.Norms.L2Operator

def diracTorusKernel (b : NormalReciprocalBasis) (m : ℝ) (x : OSFourSpace) :=
  ∑' w : NormalReciprocalLattice b, diracGreenLift m ((w:OSFourSpace)+x)

private theorem torus_period (b : NormalReciprocalBasis) (m : ℝ) (w : NormalReciprocalLattice b)
    (x : OSFourSpace) : diracTorusKernel b m ((w:OSFourSpace)+x) = diracTorusKernel b m x := by
  apply Eq.trans _ ((Equiv.addRight w).tsum_eq (fun j : NormalReciprocalLattice b => diracGreenLift m ((j:OSFourSpace)+x)))
  apply tsum_congr
  intro j
  change diracGreenLift m ((j:OSFourSpace)+(w+x)) = diracGreenLift m (((j+w : NormalReciprocalLattice b):OSFourSpace)+x)
  rw [Submodule.coe_add,add_assoc]

/-- The singular image carries the explicit free heat cost. The
remaining spin matrices have a uniformly bounded absolute sum, even
across the boundaries where a nearest representative changes. -/
theorem relative_chord_torus_green_bound (b : NormalReciprocalBasis) {m : ℝ} (hm : 0<m) :
    ∃ B : ℝ, 0≤B ∧ ∀ x : OSFourSpace, x ∉ NormalReciprocalLattice b →
      let d := infDist x (NormalReciprocalLattice b : Set OSFourSpace)
      0<d ∧ ‖diracTorusKernel b m x‖ ≤ B+((4*π)^2)⁻¹*(4*m/d^2+16/d^3) := by
  classical
  let L := NormalReciprocalLattice b
  have cl : IsClosed (L:Set OSFourSpace) := by
    change IsClosed (L.toAddSubgroup : Set OSFourSpace); exact AddSubgroup.isClosed_of_discrete
  obtain ⟨δ,hδ,M,hM,images⟩ := relative_chord_regular_images b hm
  let C := ((4*π)^2)⁻¹
  have hC : 0≤C := by dsimp [C]; positivity
  let D := fun w : L => C*‖M w‖
  have hD : Summable D := hM.norm.mul_left C
  refine ⟨∑' w,D w,tsum_nonneg (fun _ => mul_nonneg hC (norm_nonneg _)),?_⟩
  intro x hx d
  obtain ⟨v,hv,distv⟩ := cl.exists_infDist_eq_dist ⟨0,L.zero_mem⟩ x
  let w : L := ⟨v,hv⟩
  let z := x-v
  have hz : z≠0 := by intro h; apply hx; exact sub_eq_zero.mp h ▸ hv
  have dn : d=‖z‖ := distv.trans (dist_eq_norm x v)
  have nearest (j : L) : ‖z‖ ≤ ‖(j:OSFourSpace)+z‖ := by
    rw [←dn]
    have hd := infDist_le_dist_of_mem (x := x) (show v-(j:OSFourSpace) ∈ (L:Set OSFourSpace) from L.sub_mem hv j.property)
    simpa only [dist_eq_norm,sub_sub_eq_add_sub,add_sub_assoc,z,add_comm x] using hd
  have h0 := relative_chord_green_major hm z hz
  have val := (relative_chord_free_lift hm (norm_pos_iff.mpr hz)).2
  let O := C*(4*m/‖z‖^2+16/‖z‖^3)
  have bound (j : L) : ‖diracGreenLift m ((j:OSFourSpace)+z)‖ ≤ D j+(if j=(0:L) then O else 0) := by
    by_cases hj : j=0
    · subst j
      simp only [Submodule.coe_zero, zero_add]
      have H0 : ‖diracGreenLift m z‖ ≤ O := h0.trans (mul_le_mul_of_nonneg_left val hC)
      exact H0.trans (le_add_of_nonneg_left (mul_nonneg hC (norm_nonneg (M 0))))
    · have hpos := (norm_pos_iff.mpr hz).trans_le (nearest j)
      have hh := relative_chord_green_major hm ((j:OSFourSpace)+z) (norm_pos_iff.mp hpos)
      have reg := images z (Or.inr nearest) j hj
      have hreg := (le_abs_self _).trans (reg.trans (le_abs_self _))
      simpa [D,hj] using hh.trans (mul_le_mul_of_nonneg_left hreg hC)
  have hs : Summable (fun j : L => if j=0 then O else 0) := (hasSum_ite_eq 0 O).summable
  have ht : Summable (fun j : L => D j + (if j=0 then O else 0)) := hD.add hs
  have hf := ht.of_nonneg_of_le (fun _ => norm_nonneg _) bound
  have hn := (norm_tsum_le_tsum_norm hf).trans (hf.tsum_le_tsum bound ht)
  have px := torus_period b m w z
  have ez : (w:OSFourSpace)+z=x := by dsimp [w,z]; abel
  rw [ez] at px
  rw [dn,px]
  refine ⟨norm_pos_iff.mpr hz,hn.trans_eq ?_⟩
  rw [hD.tsum_add hs,tsum_ite_eq]

end UV.RelativeSoft
