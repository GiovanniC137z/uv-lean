import UV.NeutralTipMaxwellLog
import UV.NeutralTipChargeTail
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The scalar chord variance as a line integral of the full mean-zero
torus kernel, and its exact zero-image normalization. -/
noncomputable section
open Real MeasureTheory Set
open scoped RealInnerProductSpace ENNReal
open UV.SectorPlane UV.NeutralTipCharge
namespace UV.NeutralTipMaxwell

theorem segment_difference_integral (v : ℝ) :
    ‖segment v‖^2=2*∫ t in (0:ℝ)..1, (1-t)*cos (t*v) := by
  by_cases h : v=0
  · subst v
    simp only [segment,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,intervalIntegral.integral_const,
      sub_zero,one_smul,norm_one,one_pow,cos_zero,mul_one]
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun t : ℝ => t) intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
      intervalIntegral.integral_const,integral_id]
    norm_num
  let primitive := fun t : ℝ => (1-t)*sin (t*v)/v-cos (t*v)/v^2
  have deriv (t : ℝ) : HasDerivAt primitive ((1-t)*cos (t*v)) t := by
    have lin := (hasDerivAt_id t).mul_const v
    have a := ((((hasDerivAt_id t).const_sub 1).mul lin.sin).div_const v).sub (lin.cos.div_const (v^2))
    apply a.congr_deriv
    dsimp; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv t)
    ((show Continuous (fun t : ℝ => (1-t)*cos (t*v)) by fun_prop).intervalIntegrable ..)]
  have endpoint := segment_endpoint_identity v
  dsimp [primitive]; simp only [sub_self,zero_mul,zero_div,one_mul,zero_sub,sub_zero,sin_zero,cos_zero]
  field_simp; linear_combination endpoint

def scalarKernel (δ : Fin 3 → ℝ) (V r : ℝ) (x : Spatial) :=
  (∑' k, weight δ r k * cos ⟪orderedTorusMomentum δ k,x⟫)/(2*V)

theorem scalar_kernel_continuous {δ : Fin 3 → ℝ} {d r : ℝ} (hd : 0<d) (hδ : ∀ i,d≤δ i)
    (hr : 0<r) (V : ℝ) : Continuous (scalarKernel δ V r) := by
  unfold scalarKernel
  apply Continuous.div_const
  apply continuous_tsum (fun k => (show Continuous (fun x : Spatial => weight δ r k * cos ⟪orderedTorusMomentum δ k,x⟫)
    by fun_prop)) (weight_sum hd hδ hr).1
  intro k x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg δ r k)]
  exact mul_le_of_le_one_right (weight_nonneg _ _ _) (abs_cos_le_one _)

theorem scalar_chord_integral {δ : Fin 3 → ℝ} {d r : ℝ} (hd : 0<d) (hδ : ∀ i,d≤δ i)
    (hr : 0<r) (V : ℝ) (z : Spatial) :
    scalarVariance δ V r z/2 = ‖z‖^2*∫ t in (0:ℝ)..1, (1-t)*scalarKernel δ V r (t • z) := by
  let f := fun (k : OrderedHopWinding) (t : ℝ) =>
    weight δ r k*((1-t)*cos (t*⟪orderedTorusMomentum δ k,z⟫))
  have cap (k) {t : ℝ} (h : t∈Icc 0 1) : ‖f k t‖≤weight δ r k := by
    dsimp [f]; rw [abs_mul,abs_mul,abs_of_nonneg (weight_nonneg δ r k),abs_of_nonneg (sub_nonneg.mpr h.2)]
    apply mul_le_of_le_one_right (weight_nonneg _ _ _)
    exact (mul_le_of_le_one_right (sub_nonneg.mpr h.2) (abs_cos_le_one _)).trans (sub_le_self _ h.1)
  have sm := (weight_sum hd hδ hr).1
  have series (t : ℝ) (h : t∈Icc 0 1) : Summable (fun k => f k t) :=
    Summable.of_norm (sm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => cap k h))
  have swap : HasSum (fun k => ∫ t in (0:ℝ)..1, f k t) (∫ t in (0:ℝ)..1, ∑' k, f k t) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => weight δ r k)
    · intro k; exact (show Continuous (f k) by dsimp [f]; fun_prop).aestronglyMeasurable
    · intro k; apply ae_of_all; intro t h
      rw [uIoc_of_le zero_le_one] at h; exact cap k ⟨h.1.le,h.2⟩
    · exact ae_of_all _ fun _ _ => sm
    · exact intervalIntegrable_const
    · apply ae_of_all; intro t h; rw [uIoc_of_le zero_le_one] at h
      exact (series t ⟨h.1.le,h.2⟩).hasSum
  have pair (k) : scalarTerm δ r z k = 2*‖z‖^2*(∫ t in (0:ℝ)..1, f k t) := by
    simp only [scalarTerm,segment_difference_integral,f,intervalIntegral.integral_const_mul]; ring
  have coord (t : ℝ) : (1-t)*scalarKernel δ V r (t • z) = (∑' k, f k t)/(2*V) := by
    simp only [f,scalarKernel,inner_smul_right,←mul_div_assoc]
    rw [←tsum_mul_left]; congr 1; apply tsum_congr; intro k; ring
  rw [scalarVariance]
  simp_rw [pair,coord]
  rw [tsum_mul_left,swap.tsum_eq,intervalIntegral.integral_div]
  ring

/-- The zero-image kernel on the same normalized line integral yields
exactly the arctangent-log formula used by the radial charge theorem. -/
theorem scalar_flat_chord {r : ℝ} (hr : 0<r) (z : Spatial) :
    ‖z‖^2 * (∫ t in (0:ℝ)..1,
      (1-t)/(4*π^2*((2*r)^2+‖t • z‖^2))) = scalarHalfVariance r ‖z‖ := by
  let l := ‖z‖
  let g := fun s : ℝ => (l-s)/((2*r)^2+s^2)
  have scale := intervalIntegral.smul_integral_comp_mul_right (a := (0:ℝ)) (b := 1) g l
  simp only [zero_mul,one_mul,smul_eq_mul] at scale
  rw [←scalar_half_variance_integral hr]
  change _ = (∫ s in (0:ℝ)..l, g s)/(4*π^2)
  rw [←scale]
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr; intro t _
  dsimp only [g,l]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_inv_rev,div_eq_mul_inv]
  ring

/-- A uniform scalar image remainder on a local spatial ball contributes
at most its bound times the squared length of a short lifted chord. -/
theorem short_scalar_remainder {δ : Fin 3 → ℝ} {d r c B : ℝ}
    (hd : 0<d) (hδ : ∀ i,d≤δ i) (V : ℝ) (hr : 0<r) (hB : 0≤B)
    (image : ∀ x : Spatial, ‖x‖≤c →
      |scalarKernel δ V r x-(4*π^2*((2*r)^2+‖x‖^2))⁻¹|≤ B) (z : Spatial) (hz : ‖z‖≤c) :
    |scalarVariance δ V r z/2-scalarHalfVariance r ‖z‖|≤‖z‖^2*B := by
  let S := fun t : ℝ => (1-t)*scalarKernel δ V r (t • z)
  let P := fun t : ℝ => (1-t)/(4*π^2*((2*r)^2+‖t • z‖^2))
  have hS : Continuous S :=
    (continuous_const.sub continuous_id).mul ((scalar_kernel_continuous hd hδ hr V).comp
      (continuous_id.smul continuous_const))
  have hP : Continuous P := by
    dsimp [P]
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro t; positivity
  rw [scalar_chord_integral hd hδ hr V,←scalar_flat_chord hr]
  change |‖z‖^2*(∫ t in (0:ℝ)..1, S t)-‖z‖^2*(∫ t in (0:ℝ)..1, P t)|≤_
  rw [←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),←intervalIntegral.integral_sub
    (hS.intervalIntegrable 0 1) (hP.intervalIntegrable 0 1)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have point (t : ℝ) (ht : t∈uIoc (0:ℝ) 1) : ‖S t-P t‖≤B := by
    rw [uIoc_of_le zero_le_one] at ht
    have cap : ‖t • z‖≤c := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz
    dsimp only [S,P]
    rw [div_eq_mul_inv,←mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_mul_of_nonneg_left (image _ cap) (sub_nonneg.mpr ht.2)).trans
      (mul_le_of_le_one_left hB (sub_le_self _ ht.1.le))
  simpa only [sub_zero,abs_one,mul_one,Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const point

theorem flat_chord_upper {r l : ℝ} (hr : 0<r) (hl : 0≤l) :
    scalarHalfVariance r l ≤ l/(16*π*r) := by
  let u := l/(2*r)
  have u₀ : 0≤u := by dsimp [u]; positivity
  have hlog : 0≤log (1+u^2) := log_nonneg (by linarith [sq_nonneg u])
  change (u*arctan u-log (1+u^2)/2)/(4*π^2) ≤ _
  calc _ ≤ (u*(π/2))/(4*π^2) :=
        div_le_div_of_nonneg_right ((sub_le_self _ (by positivity)).trans
          (mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two _).le u₀)) (by positivity)
    _ = _ := by dsimp [u]; field_simp; ring

/-- The physical transverse short-chord bound follows by dropping the
nonnegative longitudinal endpoint energy. -/
theorem short_transverse_upper {δ : Fin 3 → ℝ} {d V r c B : ℝ}
    (hd : 0<d) (hδ : ∀ i,d≤δ i) (hV : 0<V) (hr : 0<r) (hB : 0≤B)
    (image : ∀ x : Spatial, ‖x‖≤c →
      |scalarKernel δ V r x-(4*π^2*((2*r)^2+‖x‖^2))⁻¹|≤B) (z : Spatial) (hz : ‖z‖≤c) :
    variance δ V r z/2 ≤ ‖z‖^2*B+‖z‖/(16*π*r) := by
  have a := (abs_le.mp (short_scalar_remainder hd hδ V hr hB image z hz)).2
  have b := flat_chord_upper hr (norm_nonneg z)
  have id := (torus_projection_identity hd hδ hr hV z).2.2.2
  have nonneg : 0≤(∑' k,endpointTerm δ r z k)/V := div_nonneg (tsum_nonneg (endpoint_nonneg δ r z)) hV.le
  linarith

end UV.NeutralTipMaxwell
