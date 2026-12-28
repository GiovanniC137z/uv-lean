import UV.ZeroKuboVacBeam

/-! In the projected field every slot is priced in the same whitened free norm. Spatial differences cancel the Gauss singularity even in the instantaneous channel. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {s : Finset Mode} {n : Finset Tone} {R a : ℝ}
    (hr : 0<R) (ha : 0<a) (Y : Coords s n)
def total (Y : Coords s n) := ∑ l,Y l^2
theorem total_nn : 0≤total Y := Finset.sum_nonneg fun _ _ => sq_nonneg _

include hr in
theorem channel (j : Port) (b : s → ℂ) (f : s → ℝ → ℝ) (d : s → ℝ) (M : ℝ)
    (hf : ∀ i,Continuous (f i))
    (hb : ∀ i,Budget volume (f i) ((d i)^2*‖signal Y i j‖^2))
    (hd : ∀ i,‖b i‖*|d i| ≤ M) :
    Budget (full R) (synth R (fun i : s => i.val) j.1 b f) (M^2*total Y) := by
  have hc := synth_budget (fun i : s => i.val) j.1 b f hr Subtype.val_injective hf hb
  apply hc.weaken
  apply le_trans _ (mul_le_mul_of_nonneg_left (channel_cost Y j) (sq_nonneg M))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←mul_assoc,←sq_abs (d i),←mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hd i) _) (sq_nonneg _)

def vertical (B : TwoBandPoint → ℝ) (u v : ℝ) (y : Spatial) (z : TwoBandPoint) :=
  ∫ t in z.1+u..z.1+v,B (t,z.2+y)

theorem vertical_cont {B : TwoBandPoint → ℝ} (hB : Continuous B) (u v : ℝ)
    (y : Spatial) : Continuous (vertical B u v y) := by
  have he (z : TwoBandPoint) : vertical B u v y z =
      (∫ t in u..v,B (z.1+t,z.2+y)) :=
    (intervalIntegral.integral_comp_add_left (fun t => B (t,z.2+y)) z.1).symm
  rw [funext he]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  dsimp [Function.uncurry]
  fun_prop

end UV.SlabPhoton.Vacuum
