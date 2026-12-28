import UV.ZeroKuboVacCharge

/-! Separate the two effects of a basepoint translation on the projected field. The amplitude and the momentum of a transverse mode enter different estimates. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {s : Finset Mode} {n : Finset Tone} {R : ℝ}
   (hr : 0<R) (a : ℝ) (Y : Coords s n) (d : Ray) (w y : Spatial) (u : ℝ)

def phase (R a : ℝ) (d : Ray) (w y : Spatial) (k : Mode) :=
  harmonic R k y * (beam R a k d.2 w:ℂ)

def timed (hr : 0<R) (Y : Coords s n) (d : Ray) (u : ℝ) (i : s) (t : ℝ) :=
  response (freq_pos hr i) (signal Y i (ray d)) (t+u)

def spot (hr : 0<R) (a : ℝ) (Y : Coords s n) (d : Ray) (w y : Spatial) (u : ℝ)
    (z : TwoBandPoint) := vectorLine hr a Y d (z.1+u,z.2+y) w

theorem spot_cont : Continuous (spot hr a Y d w y u) :=
  ((vector_cont hr a Y d).comp ((continuous_fst.add continuous_const).prodMk
    (continuous_snd.add continuous_const))).clm_apply continuous_const

theorem timed_cont (i : s) : Continuous (timed hr Y d u i) :=
  (response_cont _ _).comp (continuous_id.add continuous_const)

theorem spot_sum (z : TwoBandPoint) :
    spot hr a Y d w y u z =
    unitMass R * ∑ i : s,timed hr Y d u i z.1 * part d.1 (harmonic R i z.2*phase R a d w y i) := by
  simp only [spot,vectorLine,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    smul_eq_mul,timed,harmonic_add,phase,←mul_assoc]
  apply congrArg (unitMass R * ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (harmonic R _ _ * _),←Complex.real_smul,map_smul,smul_eq_mul]
  ring

theorem spot_eq (z : TwoBandPoint) :
    synth R (fun i : s => i.val) d.1 (fun i => phase R a d w y i) (timed hr Y d u) z =
    spot hr a Y d w y u z := by
  rw [synth_sum,spot_sum]

theorem shift_clock (z : TwoBandPoint) :
    synth R (fun i : s => i.val) d.1 (fun i => phase R a d w y i)
      (fun i t => timed hr Y d u i t-timed hr Y d 0 i t) z =
    spot hr a Y d w y u z - spot hr a Y d w y 0 z := by
  rw [synth_sum,spot_sum,spot_sum,←mul_sub,←Finset.sum_sub_distrib]
  simp only [sub_mul]

theorem shift_location (z : TwoBandPoint) :
    synth R (fun i : s => i.val) d.1
      (fun i => phase R a d w y i-phase R a d w 0 i) (timed hr Y d 0) z =
    spot hr a Y d w y 0 z - spot hr a Y d w 0 0 z := by
  rw [synth_sum,spot_sum,spot_sum,←mul_sub,←Finset.sum_sub_distrib]
  simp only [mul_sub,map_sub]

end UV.SlabPhoton.Vacuum
