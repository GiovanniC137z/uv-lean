import UV.ZeroMaxwellFrame
import UV.ZeroMarkedKernel
import UV.ZeroLoopPair
import UV.ZeroRayVariance

/-! Contract the two internal photon slots in an orthonormal transverse
frame. The estimates work for any three unit vectors at each lattice
mode, hence in particular for the Maxwell projector. No regularity in
the frame variable is needed because the inner sums are countable. -/

noncomputable section
open MeasureTheory Real UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks UV.RelativeSoft
namespace UV.MarkedRay

set_option maxHeartbeats 1100000

def vacuumKernel (κ α m z : ℝ) (E : Frame) : Kernel := fun r p k =>
  z ^ 2 / 2 * ∑ i, relativePolarization m (softDepthWidth κ α r) 1 (E p i) p k

def responseKernel (κ α m z : ℝ) (E : Frame) (q : OSFourSpace) : Kernel := fun r p k =>
  z ^ 4 / 2 * exp (-(2 * (r : ℝ) * ‖q‖)) *
    ∑ i, fourth (blocks m (softDepthWidth κ α r)
      ![softTransverse, softTransverse, E p i, E p i] ![q,-q,p,-p] k)

def vacuumTerm (κ α m z : ℝ) (E : Frame) (R : ℝ) (r : Depth) :=
  (2 * π * R) ^ 4 * loopDensity R⁻¹ (vacuumKernel κ α m z E) r

def responseTerm (κ α m z : ℝ) (E : Frame) (R : ℝ) (j : Fin 4) :=
  loopDensity R⁻¹ (responseKernel κ α m z E
    (heatSectorCoordinates (softRayMomentum (softRayIndex j / R))))

variable {κ α m : ℝ} {N : ℕ}

theorem vacuum_measurable (hκ : 0 < κ) (hm : 0 < m) (α z : ℝ) (E : Frame)
    (p k : OSFourSpace) :
    Measurable (fun r => vacuumKernel κ α m z E r p k) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    relative_polarization_measurable hκ hm α (E p i) p k)

theorem response_measurable (hκ : 0 < κ) (hm : 0 < m) (α z : ℝ) (E : Frame)
    (q p k : OSFourSpace) :
    Measurable (fun r => responseKernel κ α m z E q r p k) := by
  unfold responseKernel
  refine Measurable.mul (by fun_prop) (Finset.measurable_sum _ fun i _ => ?_)
  exact fourth_kernel_measurable hκ hm α _ _ _

theorem vacuum_cost (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hN : 4 * α ≤ (N : ℝ)) (z : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ E : Frame, estimate C N 6 (vacuumKernel κ α m z E) := by
  obtain ⟨B,hB,H⟩ := full_polarization_packet hκ hα hm hN
  refine ⟨z ^ 2 / 2 * 3 * B, by positivity, ?_⟩
  intro E r p k
  rw [vacuumKernel, abs_mul, abs_of_nonneg (by positivity : 0 ≤ z ^ 2 / 2)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => H (E p i) r p k)
  simp only [Real.norm_eq_abs, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs ..).trans h)
    (by positivity)).trans_eq (by ring)

theorem response_cost (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hN : 4 * α ≤ (N : ℝ)) (z b : ℝ) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Frame) (q : OSFourSpace), ‖q‖ ≤ b →
      estimate C (N * 4) 24 (responseKernel κ α m z E q) := by
  obtain ⟨B,hB,H⟩ := fourth_kernel_bound hκ hα hm hN
  refine ⟨z ^ 4 / 2 * 3 * B * (1 + b) ^ 24, by positivity, ?_⟩
  intro E q hq r p k
  have hx := mul_nonneg hb (norm_nonneg p)
  have hp : ∀ j : Fin 4, ‖(![q,-q,p,-p] : Transfers) j‖ ≤ 4 * ((1 + b) * (1 + ‖p‖)) := by
    intro j
    fin_cases j <;> simp <;> linarith [norm_nonneg p]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    H ![softTransverse, softTransverse, E p i, E p i] ![q,-q,p,-p] ((1 + b) * (1 + ‖p‖))
      (by linarith [norm_nonneg p]) hp r k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at h
  have hr := r.property.1
  have he : |z ^ 4 / 2 * exp (-(2 * (r : ℝ) * ‖q‖))| ≤ z ^ 4 / 2 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  simp only [mul_pow] at h
  rw [responseKernel, abs_mul]
  exact (mul_le_mul he ((Finset.abs_sum_le_sum_abs ..).trans h) (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem volume_vacuum (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hN : 4 * α ≤ (N : ℝ)) (z : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (E : Frame) (R : ℝ), 1 ≤ R →
      Measurable (vacuumTerm κ α m z E R) ∧
      ∀ r : Depth, |vacuumTerm κ α m z E R r| ≤
        (2 * π * R) ^ 4 * (B * ((r : ℝ)⁻¹) ^ (N + 8)) := by
  obtain ⟨C,hC,H⟩ := vacuum_cost hκ hα hm hN z
  obtain ⟨B,hB,L⟩ := density_control hC N 6
  refine ⟨B,hB,fun E R hR => ?_⟩
  have hp := zero_lt_one.trans_le hR
  obtain ⟨hi,hb⟩ := L R⁻¹ (inv_pos.mpr hp) (inv_le_one_of_one_le₀ hR)
    _ (H E) (vacuum_measurable hκ hm α z E)
  refine ⟨measurable_const.mul hi,fun r => ?_⟩
  rw [vacuumTerm,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2 * π * R) ^ 4)]
  exact mul_le_mul_of_nonneg_left (hb r) (by positivity)

theorem volume_response (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hN : 4 * α ≤ (N : ℝ)) (z : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (E : Frame) (R : ℝ), 1 ≤ R → ∀ j : Fin 4,
      Measurable (responseTerm κ α m z E R j) ∧
      ∀ r : Depth, |responseTerm κ α m z E R j r| ≤
        A * ((r : ℝ)⁻¹) ^ (N * 4 + 26) := by
  obtain ⟨C,hC,H⟩ := response_cost hκ hα hm hN z 4 (by norm_num)
  obtain ⟨A,hA,L⟩ := density_control hC (N * 4) 24
  refine ⟨A,hA,fun E R hR j => ?_⟩
  have hp := zero_lt_one.trans_le hR
  let q := heatSectorCoordinates (softRayMomentum (softRayIndex j / R))
  have hq : ‖q‖ ≤ 4 := by
    unfold q
    rw [LinearIsometryEquiv.norm_map, softRayMomentum_norm,
      abs_of_pos (div_pos (softRayIndex_pos j) hp), div_le_iff₀ hp]
    have hj : (j.val : ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
    unfold softRayIndex
    linarith
  exact L R⁻¹ (inv_pos.mpr hp) (inv_le_one_of_one_le₀ hR)
    _ (H E q hq) (response_measurable hκ hm α z E q)

end UV.MarkedRay
