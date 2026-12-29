import UV.OpticalAngularVacuumBlock

/-! Undo the common lower shift. In the physical form the auxiliary angular floor cancels exactly, with the same radial kinetic, Maxwell, mass, Coulomb and Wilson terms on every orbit. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay FlightVacuum
variable {cal:Bool} (M:Model cal) (e:ℝ) {n:ℕ} {u:SpinFrame n} (h:unitFrame u)

variable (δ θ:ℝ) (l j:ℤ)

def physicalDensity (r:ℝ) (x:Occupied n):ℝ:=
    ∑ i∈x.support,
      (M.m*i.1.card+maxwell M i.2+frequency θ l j i.1^2/r^8)*‖x i‖^2

def physicalPotential (r:ℝ) (x:Occupied n):ℝ:=
    physicalDensity M θ l j r x+(Lowest.electro M e n r x x).re+(interaction M e h r x x).re

theorem pointwise_form (r:ℝ) (x:Occupied n):
    (floorBlock M e δ n r x x).re+(remainder δ θ l j n r x x).re+(interaction M e h r x x).re=
      physicalPotential M e h θ l j r x:=by
  rw [angular_exact,physicalPotential,diagonalBlock,base,Complex.add_re,level_diag]
  simp only [Band.angular,Int.cast_zero,zero_pow (by decide:2≠0),zero_div,Complex.ofReal_zero,
    zero_mul,zero_add,physicalDensity,free,add_mul,Finset.sum_add_distrib,Lowest.electro]
  ring

variable (a:allowed M δ) (b:Separated δ θ l j)

def physicalCost (x:C (Occupied n)):ℝ:=
  (∫ r,r^4*‖deriv (wave (embed _) x) r‖^2 ∂dr)+
   ∫ r,r^4*physicalPotential M e h θ l j r (x.val r) ∂dr

theorem physical_cost (x:C (Occupied n)):
    let c:=operatorBlock M e h δ θ l j a b
    ‖c.z x‖^2-shift M e h δ a*‖Decay.entrance quartic n x‖^2=physicalCost M e h θ l j x:=by
  intro c
  have f:=(floor_reg M e δ n).fibre
  have g:=(remainder_reg δ θ l j b n).fibre
  have k:=regular_hop M e h
  have eq: (quartic.potential (floorBlock M e δ n) x x).re+
      (quartic.potential (remainder δ θ l j n) x x).re+
      (quartic.potential (interaction M e h) x x).re =
      ∫ r,r^4*physicalPotential M e h θ l j r (x.val r) ∂dr:=by
    have w:=quartic.potential_int f x
    have v:=quartic.potential_int g x
    have s:Integrable (fun r=>quartic.f r*(floorBlock M e δ n r (x.val r) (x.val r)).re+
        quartic.f r*(remainder δ θ l j n r (x.val r) (x.val r)).re) dr:=w.add v
    rw [quartic.potential_re f,quartic.potential_re g,quartic.potential_re k,
      ←integral_add w v,←integral_add s (quartic.potential_int k x)]
    refine integral_congr_ae (.of_forall fun r=>?_)
    dsimp only
    rw [←mul_add,←mul_add,pointwise_form]
    rfl
  rw [physicalCost,←eq,Closed.square,blockForm,Complex.add_re,anchored,shifted_re,floorPart,
    Chart.diagonal,Complex.add_re,quartic.kinetic_re,hop]
  change _= (∫ r,quartic.f r*‖deriv (wave (embed _) x) r‖^2 ∂dr)+_
  ring

end UV.WilsonForm.AngularVacuum
