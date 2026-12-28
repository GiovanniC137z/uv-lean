import UV.ZeroKuboImages
import UV.ZeroKuboLineNorm
import UV.ZeroKuboPrimitiveGauge

/-! Exact marked Wilson phase. The periodic coboundary keeps every lattice image and leaves the trace invariant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.RelativeSoft.Chord
variable {R : ℝ} {hr : 0<R} {B : Connection (frame hr)}

def anchor (R : ℝ) (B : V → V) (o x y : V) := ⟪arm R (x-o),B (y+o)⟫
def link (R : ℝ) (B : V → V) (o x u z y : V) :=
  line B (x+y) z + (anchor R B o x y-anchor R B o u y)

def offset (R : ℝ) (B : V → V) (o d z y : V) :=
  ⟪miss R d z,B (y+o)⟫

theorem link_cont (B : Connection (frame hr)) (o x u z : V) :
    Continuous (link R B.A o x u z) := by
  have h := B.ha
  have hc : Continuous (fun y => line B.A (x+y) z) := by
    unfold line
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    fun_prop
  unfold link anchor
  fun_prop

theorem residual_eq (B : Connection (frame hr)) (o x z y : V)
    (w : Net (frame hr)) :
    residual B.A o ((w:V)+(x-o)) z y = line B.A (x+y) z - ⟪z,B.A (y+o)⟫ := by
  have h (t : ℝ) : slope B.A o ((w:V)+(x-o)) z y t =
      ⟪z,B.A (x+y+t • z)⟫ - ⟪z,B.A (y+o)⟫ := by
    rw [slope,diff,show y+o+(w+(x-o)+t • z)=(w:V)+(x+y+t • z) by abel,
      B.periodic w,inner_sub_right]
  have hc := B.ha
  have ht : Continuous (fun t : ℝ => ⟪z,B.A (x+y+t • z)⟫) := by fun_prop
  have hi : Integrable (fun t : ℝ => ⟪z,B.A (x+y+t • z)⟫) segmentLaw :=
    ht.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [residual,line,intervalIntegral.integral_of_le zero_le_one]
  simp_rw [h]
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  rfl

theorem link_formula (B : Connection (frame hr)) (o x u y : V) (w v : Net (frame hr)) :
    link R B.A o x u (path x u v) y =
      residual B.A o (path o x w) (path x u v) y + offset R B.A o (path o x w) (path x u v) y := by
  have he : path o x w + path x u v=((w+v:Net (frame hr)):V)+(u-o) := by
    rw [path,path,Submodule.coe_add]
    abel
  rw [link,offset,miss,he,arm_period hr]
  unfold path
  rw [arm_period hr,residual_eq,inner_sub_left,inner_sub_left,anchor,anchor]
  ring

end UV.SlabPhoton.Periodic
