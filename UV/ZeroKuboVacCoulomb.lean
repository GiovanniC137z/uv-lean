import UV.ZeroKuboVacCharge

/-! Each vertical leg loses its spatially constant part at its own actual times. The interval norm and a single spatial difference pay for the entire Gauss multiplier. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {s : Finset Mode} {n : Finset Tone} {R a : ℝ}
    (hr : 0<R) (ha : 0<a) (Y : Coords s n)
    (u v : ℝ) (y : Spatial) (r : Bool)
def impulse (Y : Coords s n) (r : Bool) (u v : ℝ) (i : s) (t : ℝ) :=
  ∫ w in (t+u)..(t+v),potential Y i (scalar r) w

theorem impulse_cont (i : s) : Continuous (impulse Y r u v i) := by
  have hh := potential_cont Y i (scalar r)
  unfold impulse
  simp_rw [fun t => primitive_move (t+u) (t+v) hh]
  exact ((primitive_cont hh).comp (continuous_id.add continuous_const)).sub
    ((primitive_cont hh).comp (continuous_id.add continuous_const))

def coulomb (R a : ℝ) (y : Spatial) (k : Mode) :=
  (harmonic R k y-harmonic R k 0)*(gain R a k/freq R k:ℝ)

theorem integrate_scalar (R a : ℝ) (z : TwoBandPoint) :
    vertical (scalarLine R a Y r) u v y z =
      unitMass R * ∑ i : s,impulse Y r u v i z.1 *
        part r (harmonic R i (z.2+y)*(gain R a i/freq R i:ℝ)) := by
  simp only [vertical,scalarLine,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finset_sum]
  · simp only [impulse,intervalIntegral.integral_mul_const]
  intro i _
  exact ((potential_cont Y i (scalar r)).mul continuous_const).intervalIntegrable ..

theorem spatial_subtraction (R a : ℝ) (z : TwoBandPoint) :
    synth R (fun i : s => i.val) r (fun i => coulomb R a y i) (impulse Y r u v) z =
      vertical (scalarLine R a Y r) u v y z - vertical (scalarLine R a Y r) u v 0 z := by
  rw [synth_sum,integrate_scalar,integrate_scalar,←mul_sub,←Finset.sum_sub_distrib]
  apply congrArg (unitMass R * ·)
  apply Finset.sum_congr rfl
  intro i _
  simp only [coulomb,←mul_assoc,mul_sub,sub_mul,map_sub,harmonic_add]

include hr ha
theorem coulomb_le (k : Mode) : ‖coulomb R a y k‖ ≤ ‖y‖ := by
  have hk := freq_pos hr k
  have hv := harmonic_lip R k y 0
  rw [sub_zero] at hv
  rw [coulomb,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (div_pos (show 0<gain R a k from exp_pos _) hk)]
  apply le_trans (mul_le_mul hv (div_le_div_of_nonneg_right (gain_le ha k) hk.le)
    (div_pos (show 0<gain R a k from exp_pos _) hk).le (by positivity))
  exact le_of_eq (by field_simp)

theorem vertical_mode :
    Budget (full R) (fun z => vertical (scalarLine R a Y r) u v y z -
      vertical (scalarLine R a Y r) u v 0 z)
      ((‖y‖*|v-u|)^2*total Y) := by
  refine (channel hr Y (scalar r) (fun i => coulomb R a y i) (impulse Y r u v)
    (fun _ => v-u) (‖y‖*|v-u|) (impulse_cont Y u v r)
    (fun i => gate_size u v (potential_cont ..) (potential_budget Y i (scalar r)))
    (fun i => mul_le_mul_of_nonneg_right (coulomb_le hr ha y i) (abs_nonneg _))).congr ?_
  exact spatial_subtraction Y u v y r R a

end UV.SlabPhoton.Vacuum
