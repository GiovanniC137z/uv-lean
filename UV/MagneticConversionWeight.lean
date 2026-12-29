import UV.MagneticConversionModel

/-! Continuous compactly supported momentum packets and a nonnegative relative packet of strictly positive mass. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane RootMagneticPhysicalFourier
local notation "S" => Spatial

theorem mom_open {s:Set S} (a:IsOpen s) (h:s.Nonempty):0<mom s:=by
  rw [mom,physicalMomentumMeasure,scaledMomentumMeasure,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' (a.measure_pos volume h).ne'

theorem support_pos {f:S→ℂ} (a:Continuous f) (h:∃ p,f p≠0):
    0<mom (Function.support f):=mom_open (isOpen_ne_fun a continuous_const) h

def kernelBump:ContDiffBump (0:S):=⟨1,2,by norm_num,by norm_num⟩
def rel (p:S):ℝ:=kernelBump p
def relC (p:S):ℂ:=rel p

theorem rel_pos (p:S):0≤rel p:=kernelBump.nonneg
theorem rel_zero:rel 0=1:=kernelBump.one_of_mem_closedBall (by simp [kernelBump])
theorem rel_c:Continuous rel:=kernelBump.continuous
theorem rel_packet:Packet relC:=⟨Complex.continuous_ofReal.comp rel_c,
  kernelBump.hasCompactSupport.comp_left (g:=Complex.ofReal) rfl⟩
theorem rel_int:Integrable rel mom:=rel_c.integrable_of_hasCompactSupport kernelBump.hasCompactSupport

theorem packet_int {f:S→ℂ} (p:Packet f):Integrable f mom:=p.1.integrable_of_hasCompactSupport p.2
theorem packet_mem {f:S→ℂ} (p:Packet f):MemLp f 2 mom:=p.1.memLp_of_hasCompactSupport p.2


end UV.Conversion
