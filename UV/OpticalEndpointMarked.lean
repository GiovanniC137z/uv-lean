import UV.OpticalEndpointNormalization

/-! Single off-diagonal insertions in the actual four-slot trace. The two diagonal spin terms vanish, including the onsite jump. Precisely the two ordered returns of the splice remain. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open UV.FixedShell UV.FurtherOptical
open scoped Matrix Matrix.Norms.L2Operator

namespace Clifford

theorem zero_band (i : Bool) (x : Spatial) : (band i*alpha x).trace=0 := by
  have h := congrArg Matrix.trace (flip x)
  rw [Matrix.trace_add,Matrix.trace_mul_comm (alpha x),Matrix.trace_zero] at h
  have z : (beta*alpha x).trace=0 := by linear_combination h / 2
  cases i <;> simp [band,particle_expr,hole_expr,add_mul,sub_mul,off_trace,z]

theorem contraction (x u : Spatial) (R : Kernel) (s : ℝ) :
    (lift x R s s * alpha u).trace =
      R false true s s * (tile x false true * alpha u).trace +
      R true false s s * (tile x true false * alpha u).trace := by
  simp only [lift,pair,add_mul,smul_mul_assoc,Matrix.trace_add,Matrix.trace_smul,diagonal,
    zero_band,smul_eq_mul,mul_zero,zero_add,add_zero]
  rw [add_comm]

theorem trace_splice {cal : Bool} (M : Model cal) (p : M.Path) {φ : ℝ→ℂ} (c : Continuous φ)
    (k : Site) {s : ℝ} (hs : s∈Icc (0:ℝ) M.T) (u : Spatial) :
    (M.spinG p φ k s s * alpha u).trace =
      let h (i : Bool) := ∫ t,(M.onsite p k t:ℂ)*M.bridge p φ k i s t ∂M.slab
      h false * (tile (M.charged k) false true * alpha u).trace +
      h true * (tile (M.charged k) true false * alpha u).trace := by
  dsimp only [Model.spinG]
  rw [contraction,←M.splice p c k false hs,←M.splice p c k true hs]
  rfl

end Clifford

end UV.OpticalMoment
