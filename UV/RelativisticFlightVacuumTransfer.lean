import UV.RelativisticFlightVacuumEmpty
import UV.RelativisticFlightVacuumEvolution

/-! Sum the actual diagonal semigroup coefficients in all angular blocks. The inverse-energy functional calculus acts on the same closed form that contains the raised Wilson jumps. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay
variable (M:Model) (e:ℝ) {n:ℕ} {u:SpinFrame n} (h:unitFrame u)

variable (l:ℤ) (t:ℝ) (v:Model.State)

def blockValue (j:ℤ):=diagonal (realization M e h l j) (bound M e h) t (ket v n j)
def matrixElement (j:ℤ):ℂ:=
  ⟪ket v n j,evolve (realization M e h l j) (bound M e h) t (ket v n j)⟫

def pure:ℝ:=∑' j,blockValue M e h l t v j

variable (ht:0≤t)
include ht
theorem block_nn (j:ℤ):0≤blockValue M e h l t v j:=
  diagonal_nn (realization M e h l j) (bound M e h) ht (ket v n j)
theorem block_real (j:ℤ):matrixElement M e h l t v j=(blockValue M e h l t v j:ℂ):=by
  rw [matrixElement,blockValue,diagonal,time_square _ _ ht,Complex.ofReal_re]

theorem block_cap (j:ℤ):
    blockValue M e h l t v j≤exp (t*bound M e h)*‖ket v n j‖^2:=
  diagonal_upper (realization M e h l j) (bound M e h) ht (ket v n j)

theorem block_total:Summable (blockValue M e h l t v):=
  ((all_angular v n).summable.mul_left (exp (t*bound M e h))).of_nonneg_of_le
    (block_nn M e h l t v ht) (block_cap M e h l t v ht)

theorem pure_sum:HasSum (matrixElement M e h l t v) (pure M e h l t v:ℂ):=by
  have a:=(block_total M e h l t v ht).hasSum
  exact (Complex.ofRealCLM.hasSum a).congr_fun fun j=>block_real M e h l t v ht j

theorem pure_bound:0≤pure M e h l t v ∧
    pure M e h l t v≤exp (t*bound M e h)*‖v‖^2:=by
  have g:=(all_angular v n).mul_left (exp (t*bound M e h))
  unfold pure
  exact ⟨tsum_nonneg (block_nn M e h l t v ht),
    ((block_total M e h l t v ht).tsum_le_tsum
      (block_cap M e h l t v ht) g.summable).trans_eq g.tsum_eq⟩

theorem pure_pos (b:v≠0):0<pure M e h l t v:=by
  obtain ⟨j,w⟩:=occupied_block b n
  exact (block_total M e h l t v ht).tsum_pos (block_nn M e h l t v ht) j
    (diagonal_strict (realization M e h l j) (bound M e h) (flight_trial M e h l j) ht w)

end UV.WilsonForm.FlightVacuum
