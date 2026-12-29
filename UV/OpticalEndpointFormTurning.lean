import UV.OpticalEndpointFormBlank

/-! Changing the real hopping amplitude changes each lifted spatial entry linearly. The Maxwell process, phases, spin frame and spatial Fourier basis stay fixed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder Decay
variable {cal:Bool} (M:Model cal) (d:Chart) (j:ℤ) (e:ℝ) {n:ℕ}
variable (s:M.E.detPower<2) {u:SpinFrame n} (h:unitFrame u)

open SlabKernel UV.OpticalMoment.AllStrength

def turn (g:ℝ) : Model cal:={M with g:=g}

theorem same (g:ℝ) (v:ℝ×Waves):connection (turn M g) v=connection M v:=by
  rfl

theorem linear_step (g r:ℝ) (A:Flux) (x y:Mesh):
    (spatial (turn M g) e r A).val x y=
      (g:ℂ)*(spatial (turn M 1) e r A).val x y:=by
  rw [spatial_exact,spatial_exact,spatialStep,spatialStep]
  by_cases q:x.1∈M.cell ∧ y.1∈M.cell
  · rw [if_pos (show x.1∈(turn M g).cell ∧ y.1∈(turn M g).cell from q),
      if_pos (show x.1∈(turn M 1).cell ∧ y.1∈(turn M 1).cell from q),←tsum_mul_left]
    refine tsum_congr fun k=>?_
    rw [matrixLift,matrixLift,oneImage,oneImage,Complex.ofReal_mul,
      show (turn M g).g=g from rfl,show (turn M 1).g=1 from rfl,one_mul,
      mul_assoc (g:ℂ),mul_left_comm _ (g:ℂ)]
    rfl
  rw [if_neg (show ¬(x.1∈(turn M g).cell ∧ y.1∈(turn M g).cell) from q),
    if_neg (show ¬(x.1∈(turn M 1).cell ∧ y.1∈(turn M 1).cell) from q),mul_zero]

theorem matrix_entry {Y:Type} [MeasurableSpace Y] (ν:Measure Y) [IsFiniteMeasure ν]
    (A:Bounded Y) (u v:Lp ℂ 2 ν):
    ⟪u,operator ν A v⟫=∫ x,(∫ y,A.val x y*v y ∂ν)*conj (u x) ∂ν:=by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [operator_coe ν A v] with x k
  rw [RCLike.inner_apply,k]

theorem linear_link (g r:ℝ) (w:Waves) (a b:Mode n):
    (physicalLink (turn M g) s e h).val r w a b=
      (g:ℂ)*(physicalLink (turn M 1) s e h).val r w a b:=by
  rw [physical_columns,physical_columns,same,same,matrix_entry,matrix_entry]
  simp_rw [linear_step M e g,mul_assoc (g:ℂ),integral_const_mul,mul_assoc (g:ℂ),integral_const_mul]
  rfl

end Lowest

end UV.WilsonForm
