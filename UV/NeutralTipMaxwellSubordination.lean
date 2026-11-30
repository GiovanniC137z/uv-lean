import UV.NeutralTipMaxwellChord
import UV.Subordination

/-! Reciprocal Gaussian subordination of the full mean-zero, equal-time
spatial scalar covariance. The integration variable is the square root
of the heat time. -/

noncomputable section
open Real MeasureTheory Set
open scoped RealInnerProductSpace ENNReal
open UV.SectorPlane
namespace UV.NeutralTipMaxwell

theorem heat_subordination_mode {r a : ℝ} (hr : 0<r) (ha : 0<a) :
    IntegrableOn (fun w : ℝ => exp (-(r^2/w^2))*exp (-(w^2*a^2))) (Ioi 0) ∧
    (∫ w : ℝ in Ioi 0, exp (-(r^2/w^2))*exp (-(w^2*a^2))) =
      (sqrt π/2)*(exp (-(2*r*a))/a) := by
  have hi := (integrable_exp_neg_mul_sq (sq_pos_of_pos ha)).integrableOn (s := Ioi (0:ℝ))
  constructor
  · apply hi.mono' (by fun_prop)
    filter_upwards with w
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le)]
    apply (mul_le_of_le_one_left (exp_pos _).le (exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (sq_nonneg _))))).trans_eq
    congr 1; ring
  · have ident (w : ℝ) (hw : 0<w) : exp (-(r^2/w^2))*exp (-(w^2*a^2)) =
        UV.subordinationGaussian (r*a) (a*w) := by
      rw [←exp_add,UV.subordinationGaussian]; congr 1; field_simp; ring
    rw [setIntegral_congr_fun measurableSet_Ioi ident,integral_comp_mul_left_Ioi _ 0 ha,mul_zero,
      UV.subordinationGaussian_integral (mul_nonneg hr.le ha.le),smul_eq_mul]
    ring_nf

def nonzeroHeatWave (δ : Fin 3 → ℝ) (x : Spatial) (w : ℝ) (k : OrderedHopWinding) :=
  let p := orderedTorusMomentum δ k
  if k=0 then 0 else exp (-(w^2*‖p‖^2))*cos ⟪p,x⟫

/-- Each Fourier mode is subordinated before the sum. Positive width and
the lattice mass bound justify exchanging the infinite series and integral. -/
theorem scalar_heat_subordination {δ : Fin 3 → ℝ} {d V r : ℝ}
    (hd : 0<d) (hδ : ∀ i,d≤δ i) (hr : 0<r) (hV : 0<V) (x : Spatial) :
    scalarKernel δ V r x = (V*sqrt π)⁻¹ * ∫ w : ℝ in Ioi 0,
      exp (-(r^2/w^2))*(∑' k, nonzeroHeatWave δ x w k) := by
  let f := fun (k : OrderedHopWinding) (w : ℝ) => exp (-(r^2/w^2))*nonzeroHeatWave δ x w k
  have normBound (k) : (∫ w in Ioi (0:ℝ), ‖f k w‖) ≤ (sqrt π/2)*weight δ r k := by
    by_cases hk : k=0
    · simp [hk,f,nonzeroHeatWave,weight]
    let p := orderedTorusMomentum δ k
    have hp : 0<‖p‖ := hd.trans_le (ordered_torus_gap hd hδ hk)
    obtain ⟨hi,int⟩ := heat_subordination_mode hr hp
    have coeff (w : ℝ) : ‖f k w‖ =
        (exp (-(r^2/w^2))*exp (-(w^2*‖p‖^2)))*|cos ⟪p,x⟫| := by
      dsimp only [f,nonzeroHeatWave]
      rw [if_neg hk,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),mul_assoc]
    simp_rw [coeff]
    rw [integral_mul_const,int,weight,if_neg hk]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  have hi (k) : IntegrableOn (f k) (Ioi 0) := by
    by_cases hk : k=0
    · simp [hk,f,nonzeroHeatWave]
    let p := orderedTorusMomentum δ k
    have hp : 0<‖p‖ := hd.trans_le (ordered_torus_gap hd hδ hk)
    simpa only [f,nonzeroHeatWave,if_neg hk,mul_assoc,p] using
      (heat_subordination_mode hr hp).1.mul_const (cos ⟪p,x⟫)
  have sums : Summable (fun k => ∫ w in Ioi (0:ℝ), ‖f k w‖) :=
    ((weight_sum hd hδ hr).1.mul_left _).of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) normBound
  have swap := (hasSum_integral_of_summable_integral_norm hi sums).tsum_eq
  have one (k) : (∫ w in Ioi (0:ℝ), f k w) =
      (sqrt π/2)*(weight δ r k*cos ⟪orderedTorusMomentum δ k,x⟫) := by
    by_cases hk : k=0
    · simp [hk,f,nonzeroHeatWave,weight]
    let p := orderedTorusMomentum δ k
    have hp : 0<‖p‖ := hd.trans_le (ordered_torus_gap hd hδ hk)
    simp only [f,nonzeroHeatWave,weight,if_neg hk]
    simp_rw [←mul_assoc]
    rw [integral_mul_const,(heat_subordination_mode hr hp).2]
  simp only [one,tsum_mul_left] at swap
  simp only [f,tsum_mul_left] at swap
  unfold scalarKernel
  rw [←swap]
  field_simp

end UV.NeutralTipMaxwell
