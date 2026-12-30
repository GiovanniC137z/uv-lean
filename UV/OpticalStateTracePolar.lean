import UV.OpticalAngularVacuumIntrinsic
import UV.OpticalEndpointQuotientResult
import UV.ThermalDuhamelDiagonal

/-! Column independence for arbitrary bounded complex readouts, using polarization of the transported square sums. A graph insertion need not be a positive or self-adjoint operator. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.StateTrace

set_option maxHeartbeats 1500000

open UV.WilsonForm.AngularVacuum UV.ThermalPair.Duhamel UV.OpticalMoment.Model
open scoped ComplexInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {v w : ℕ → H} {ρ : H →L[ℂ] H}

def squareSum (A : H →L[ℂ] H) (v : ℕ → H) : ℂ :=
  ((∑' i, ‖A (v i)‖^2 : ℝ) : ℂ)

omit [CompleteSpace H] in
theorem square_sum (A : H →L[ℂ] H) (hs : Summable (fun i => ‖v i‖^2)) :
    HasSum (fun i => (‖A (v i)‖ : ℂ)^2) (squareSum A v) := by
  simpa [squareSum] using (transported A hs).hasSum.mapL Complex.ofRealCLM

def read (A : H →L[ℂ] H) (v : ℕ → H) : ℂ :=
  (squareSum (A+1) v - squareSum (A-1) v +
    (squareSum (A-Complex.I • (1 : H →L[ℂ] H)) v -
     squareSum (A+Complex.I • (1 : H →L[ℂ] H)) v)*Complex.I)/4

omit [CompleteSpace H] in
theorem read_sum (A : H →L[ℂ] H) (hs : Summable (fun i => ‖v i‖^2)) :
    HasSum (fun i => ⟪A (v i),v i⟫_ℂ) (read A v) := by
  refine (((square_sum (A+1) hs).sub (square_sum (A-1) hs)).add
    (((square_sum (A-Complex.I • (1 : H →L[ℂ] H)) hs).sub
      (square_sum (A+Complex.I • (1 : H →L[ℂ] H)) hs)).mul_right Complex.I)).div_const 4 |>.congr_fun ?_
  intro i
  exact (inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (A (v i)) (v i))

theorem same_read (A : H →L[ℂ] H) (hv : Summable (fun i => ‖v i‖^2))
    (hw : Summable (fun i => ‖w i‖^2)) (rv : Represents v ρ) (rw' : Represents w ρ) :
    (∑' i, ⟪A (v i),v i⟫_ℂ) = ∑' i, ⟪A (w i),w i⟫_ℂ := by
  have he (B : H →L[ℂ] H) : squareSum B v = squareSum B w :=
    congrArg Complex.ofReal (same_mass B hv hw rv rw')
  simp only [(read_sum A hv).tsum_eq,(read_sum A hw).tsum_eq,read,he]

end UV.OpticalMoment.StateTrace
