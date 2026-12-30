import UV.SewnScalarMark
/-! Transverse Maxwell sewing of the scalar response. -/
noncomputable section
open Real Set Filter MeasureTheory UV.SectorPlane
open scoped Topology RealInnerProductSpace
namespace UV.SewnScalar
abbrev V := ScalarMomentum

def carrier (m t : ℝ) := exp (-m^2*t)/(4*π*t)^2
def normal (κ r t : ℝ) := sqrt (κ/(2*π*t)) * exp (-κ*r^2/(2*t))

def pair (m t : ℝ) (Q : V) (u : UnitVector V) :=
  t*exp (-m^2*t)/(2*π)^4 *
  ∫ s in (0:ℝ)..1, ∫ k, (2*⟪u.val,k⟫)^2*portalHeatLeg t s Q k

def direct (m t : ℝ) (u : UnitVector V) :=
  2*‖u.val‖^2*exp (-m^2*t)/(2*π)^4 * ∫ k : V, exp (-t*‖k‖^2)

theorem current_pair {t : ℝ} (ht : 0 < t) (m : ℝ) (Q : V) (u : UnitVector V)
    (hu : ⟪u.val,Q⟫ = 0) :
    pair m t Q u = 2*carrier m t * portalSpinMark (t*‖Q‖^2) := by
  unfold pair
  simp_rw [portal_gaussian_orbital ht _ Q u hu,portal_gaussian_spin ht]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  unfold carrier portalSpinMark
  field_simp
  ring

theorem direct_contact {t : ℝ} (ht : 0 < t) (m : ℝ) (u : UnitVector V) :
    direct m t u = 2*carrier m t := by
  have hg := portal_gaussian_spin ht 0 (0:V)
  simp [portalHeatLeg] at hg
  unfold direct carrier
  simp_rw [neg_mul t]
  rw [u.property,hg]
  field_simp
  norm_num

theorem transverse {t : ℝ} (ht : 0 < t) (m : ℝ) (Q : V) (u : UnitVector V)
    (hu : ⟪u.val,Q⟫ = 0) :
    direct m t u - pair m t Q u = ‖Q‖^2 * (t*carrier m t*g (t*‖Q‖^2)) := by
  rw [current_pair ht m Q u hu,direct_contact ht]
  linear_combination -carrier m t * contact (t*‖Q‖^2)

abbrev Frame := OrthonormalBasis (Fin 4) ℝ V

theorem frame_exists {Q : V} (hQ : Q ≠ 0) :
    ∃ b : Frame, Q = ‖Q‖ • b 0 := by
  let b : Frame := EuclideanSpace.basisFun (Fin 4) ℝ
  let u := ‖Q‖⁻¹ • Q
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hQ)]
  let S := (ℝ ∙ (b 0-u))ᗮ.reflection
  have hv : S (b 0) = u := Submodule.reflection_sub ((b.orthonormal.norm_eq_one 0).trans hu.symm)
  refine ⟨b.map S,?_⟩
  rw [OrthonormalBasis.map_apply,hv,show u = ‖Q‖⁻¹ • Q from rfl,
    smul_inv_smul₀ (norm_ne_zero_iff.mpr hQ)]

def pol (b : Frame) (i : Fin 3) : UnitVector V :=
  ⟨b i.succ,b.orthonormal.norm_eq_one _⟩

def density (κ r m e t : ℝ) (Q : V) (b : Frame) :=
  e^2 * normal κ r t * ∑ i : Fin 3, (direct m t (pol b i) - pair m t Q (pol b i))/‖Q‖^2

def response (κ r m e X : ℝ) :=
  3*e^2 * ∫ t in Ioi (0:ℝ), t*carrier m t*normal κ r t*g (t*X)

theorem sewn_slice {t : ℝ} (ht : 0 < t) (κ r m e : ℝ) {Q : V} (hQ : Q ≠ 0)
    (b : Frame) (hb : Q = ‖Q‖ • b 0) :
    density κ r m e t Q b = 3*e^2 * (t*carrier m t*normal κ r t*g (t*‖Q‖^2)) := by
  have H (i : Fin 3) : ⟪(pol b i).val,Q⟫ = 0 := by
    rw [hb,inner_smul_right]
    simp [pol,orthonormal_iff_ite.mp b.orthonormal]
  have N : ‖Q‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hQ)
  unfold density
  simp_rw [fun i => transverse ht m Q _ (H i),mul_div_cancel_left₀ _ N]
  simp
  ring

theorem sewn_response (κ r m e : ℝ) {Q : V} (hQ : Q ≠ 0)
    (b : Frame) (hb : Q = ‖Q‖ • b 0) :
    (∫ t in Ioi (0:ℝ), density κ r m e t Q b) = response κ r m e (‖Q‖^2) := by
  unfold response
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using sewn_slice ht κ r m e hQ b hb

end UV.SewnScalar
