import UV.PairDiracOpenContour
import UV.PairDiracPrescription

/-! Recover the exact scalar function in each spectral channel.
The two sides of the contour may be integrated separately after the
open subtraction, and in the closed case without any subtraction. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

def scalarR (z : Line) (p : ℝ) : List Bool → ℂ
  | [] => 1
  | c::cs => (param (chooseLine z c)-(p:ℂ))⁻¹*scalarR z p cs
def scalarPart (D : Rule) (p : ℝ) (s : Bool) (w : ℝ) :=
  mult D (rim w s)*(scalarR (w,s) p (profile D)-base D (rim w s))

theorem scalar_closed (p : ℝ) (s : Bool) :
    scalarPart .closed p s=fun w =>
      ((I-(p:ℂ))⁻¹)^5*(weight (rim w s)/(rim w s-(p:ℂ))) := by
  funext w
  have he : param fixed=I := by simp [param,fixed,rim,point]
  simp only [scalarPart,mult,profile,base,packet,scalarR,chooseLine,Bool.false_eq_true,
    if_true,if_false,he,sub_zero,div_eq_mul_inv]
  change weight (rim w s)*((rim w s-(p:ℂ))⁻¹*_)=_
  ring

theorem scalar_open (p : ℝ) (s : Bool) (f : ℂ → ℂ) (hf : Frame f) :
    scalarPart (.charged f hf) p s=openSide f s p := by
  funext w
  simp [scalarPart,mult,profile,base,scalarR,chooseLine,param,openSide]

theorem scalar_int (D : Rule) (p : ℝ) (s : Bool) : Integrable (scalarPart D p s) := by
  cases D with
  | closed => rw [scalar_closed];exact (weighted_rim s p).const_mul _
  | charged f hf => rw [scalar_open];exact side_integrable hf s p

theorem scalar_value (D : Rule) (p : ℝ) :
    origin D + denomC⁻¹*((∫ w,scalarPart D p false w)-
      (∫ w,scalarPart D p true w))=value D p := by
  cases D with
  | closed =>
    rw [origin,zero_add,scalar_closed,scalar_closed,integral_const_mul,integral_const_mul,
      ←mul_sub,←integral_sub (weighted_rim false p) (weighted_rim true p),mul_comm,←div_eq_mul_inv]
    exact heat_value p
  | charged f hf =>
    rw [origin,scalar_open,scalar_open,side_open_value hf,value,denomC]
    have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    simp only [ofReal_zero]
    field_simp
    <;> ring

end UV.PairPlane.Diagonal
