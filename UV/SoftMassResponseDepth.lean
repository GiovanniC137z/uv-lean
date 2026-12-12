import UV.SoftMassResponse

/-! The massive response differs from the massless response by at most
a depth-independent constant. This also controls the scaled limit. -/
noncomputable section
namespace UV.SoftMass
open Real MeasureTheory Filter Set
open scoped Topology

theorem loss {L m : ℝ} (hL : 0<L) (hm : 0<m) (e : ℝ) :
    qedKappa (kernel (2*L) 0) 0 e - qedKappa (kernel (2*L) 0) m e ≤
      e^2/(8*π^2)*m^2 := by
  have hi := oqed_kernel_square_integrable (a:=2*L) (M:=0) (by positivity) le_rfl
  have hj := qedKappa_density_integrable (F:=kernel (2*L) 0)
    (by unfold kernel depthProfile; fun_prop) hi m
  rw [qedKappa_massless,qedKappa,←mul_sub,←integral_sub hi hj]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hk : 0<m^2 := by positivity
  have hu := proper_time_inverse_square_integrable hk 0
  calc
    _ ≤ ∫ u in Ioi (0:ℝ), m^4 * (exp (-u*(0:ℝ)^2)/(u+m^2)^2) := by
      apply integral_mono_ae (hi.sub hj) (hu.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u h
      have hp : 0<u := h
      have h1 := kernel_le_one (a:=2*L) (M:=0) (by positivity) le_rfl hp.le
      have h2 : kernel (2*L) 0 u ^ 2 ≤ 1 := pow_le_one₀ (kernel_pos (2*L) 0 u).le h1
      simp only [Pi.sub_apply]
      rw [show (-u*(0:ℝ)^2)=0 by ring,exp_zero]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left h2 (pow_nonneg hm.le 4)]
    _ ≤ m^4 * (1/m^2) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (proper_time_inverse_square_bound hk 0) (by positivity)
    _ = _ := by field_simp


theorem scaled_depth_limit {m : ℝ} (hm : 0<m) (e : ℝ) :
    Tendsto (fun L => L^2*coefficient L m e) (𝓝[>] 0) (𝓝 (-e^2/(64*π^2))) := by
  let c := -e^2/(64*π^2)
  let d := e^2/(8*π^2)*m^2
  have eq {L : ℝ} (hL : 0<L) : L^2*coefficient L m e =
      c+L^2*(qedKappa (kernel (2*L) 0) 0 e - qedKappa (kernel (2*L) 0) m e) := by
    rw [coefficient_ward,oqed_qedKappa_massless (by positivity) le_rfl]
    unfold c
    field_simp
    ring
  have hu : Tendsto (fun L : ℝ => c+L^2*d) (𝓝[>] 0) (𝓝 c) := by
    have hc : Continuous (fun L : ℝ => c+L^2*d) := by fun_prop
    simpa using (hc.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=(0:ℝ))).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with L h
    have hL : 0<L := h
    rw [eq hL]
    apply le_add_of_nonneg_right
    refine mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ?_)
    rw [oqed_qedKappa_massless (by positivity) le_rfl]
    exact oqed_qedKappa_le (by positivity) le_rfl m e
  · filter_upwards [self_mem_nhdsWithin] with L h
    have hL : 0<L := h
    rw [eq hL]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (loss hL hm e) (sq_nonneg _)) _

end UV.SoftMass
