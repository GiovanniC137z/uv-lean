import UV.ZeroKuboVacControl
import UV.ZeroKuboVacPhysical

/-! A single directed link in the full Gaussian coordinates. The Coulomb source is an oriented interval in carrier time. The transverse source is an oscillator sampled at the arrival time and integrated along the lifted spatial segment. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R : ℝ} (hr : 0<R) (a : ℝ) (x y : Step) (z : Spatial) (k : Mode)

def verticalSource (R a : ℝ) (x y : Step) (k : Mode) (r : Bool) : Signal :=
  (unitMass R * part r (harmonic R k x.2*(gain R a k/freq R k:ℝ))) • gate x.1 y.1
def along (R : ℝ) (x : Step) (z : Spatial) (k : Mode) (r : Bool) (t : ℝ) :=
  part r (harmonic R k (x.2+t • z))
def mean (R : ℝ) (x : Step) (z : Spatial) (k : Mode) (r : Bool) :=
  ∫ t in (0:ℝ)..1,along R x z k r t
def horizontalSource (hr : 0<R) (a : ℝ) (x y : Step) (z : Spatial) (k : Mode) (d : Ray) :
    Signal :=
  (unitMass R * mean R x z k d.1 * beam R a k d.2 z) • source (freq_pos hr k) y.1
def push (R : ℝ) (w : Wind) (x y : Step) : Spatial := y.2-x.2+wind R (winding w)
def linkSource (hr : 0<R) (a : ℝ) (w : Wind) (x y : Step) (k : Mode) (j : Port) : Signal :=
  match j.2 with
  | none => verticalSource R a x y k j.1
  | some l => horizontalSource hr a x y (push R w x y) k (j.1,l)

theorem along_tangent (R : ℝ) (r : Bool) : Continuous (along R x z k r) :=
  (part r).continuous.comp ((harmonic_cont R k).comp (by fun_prop))

theorem port_sum (f : Port → ℝ) :
    (∑ j, f j)=(∑ r,f (scalar r))+(∑ d,f (ray d)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option,Finset.sum_add_distrib,Ray,Fintype.sum_prod_type,scalar,ray]

variable {s : Finset Mode} {n : Finset Tone} (Y : Coords s n)

theorem scalar_test (Y : Coords s n) (i : s) (j : Port) (u v : ℝ) :
    (∫ t in u..v,potential Y i j t)=⟪signal Y i j,gate u v⟫ := by
  simp only [potential,signal,sum_inner,real_inner_smul_left,gate_sound]
  rw [intervalIntegral.integral_finset_sum]
  · simp only [intervalIntegral.integral_const_mul]
  exact fun h _ => (continuous_const.mul (sound_cont h.val)).intervalIntegrable ..

theorem scalar_profile (R : ℝ) (r : Bool) :
    (∫ t in x.1..y.1,scalarLine R a Y r (t,x.2))=
      ∑ i : s,⟪signal Y i (scalar r),verticalSource R a x y i r⟫ := by
  simp only [scalarLine,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finset_sum]
  · simp only [intervalIntegral.integral_mul_const,scalar_test,Finset.mul_sum,verticalSource,
      real_inner_smul_right]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  exact fun i _ => ((potential_cont Y i (scalar r)).mul continuous_const).intervalIntegrable ..

theorem vector_profile (d : Ray) :
    (∫ t in (0:ℝ)..1,vectorLine hr a Y d (y.1,x.2+t • z) z)=
      ∑ i : s,⟪signal Y i (ray d),horizontalSource hr a x y z i d⟫ := by
  simp only [vectorLine,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,smul_eq_mul,
    intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finset_sum]
  · simp only [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
      horizontalSource,real_inner_smul_right,mean,along,Finset.mul_sum,response]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  intro i _
  exact ((continuous_const.mul (along_tangent x z i R d.1)).mul continuous_const).intervalIntegrable ..

end UV.SlabPhoton.Vacuum
