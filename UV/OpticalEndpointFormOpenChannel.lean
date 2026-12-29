import UV.OpticalEndpointFormBright
import UV.OpticalEndpointFormMeanColumn

/-! The full Wilson hopping form couples the vacuum to a specific normalized pair at every positive depth. The contraction is exact, including the CAR orientation, the photon-vacuum average and all spatial windings. -/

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
open UV.FixedShell UV.OpticalMoment.AllStrength SlabKernel
variable (b:M.E.b=0) (unit:M.g=1) (r:ℝ)

abbrev ket (i:fibres 1):Occupied 1:=Finsupp.single i 1
variable (s:M.E.detPower<2)
theorem photon_pair (w:Waves) (z:Oscillator.basis MaxwellMode 0 w=1) (F:Mode 1→Mode 1→ℂ):
    raise (Oscillator.basis MaxwellMode) (species false) (species true) F w (ket bright) (ket (vac 1))=
      F zeroMode zeroMode*orientation:=by
  rw [raise,tsum_eq_single (zeroMode,zeroMode)]
  · simp only [entry,ket,sample_single,bright,vac,z,one_smul,constant_ann,and_self,if_true]
  rintro ⟨i,k⟩ h
  have b:¬(i=zeroMode ∧ k=zeroMode):=fun p=>h (Prod.ext p.1 p.2)
  simp only [entry,ket,sample_single,bright,vac,z,one_smul,constant_ann,if_neg b,mul_zero]

def entryCost (r:ℝ):=offBlock M s e one_unit r (ket bright) (ket (vac 1))
theorem entry_value :
    entryCost M e s r=(∫ w,(physicalLink M s e one_unit).val r w zeroMode zeroMode ∂white MaxwellMode)*orientation:=by
  rw [entryCost,offBlock,Link.interaction,ket,ket,no_raise,map_zero,add_zero,Link.mean,←integral_mul_const]
  apply integral_congr_ae
  filter_upwards [Oscillator.ground (I:=MaxwellMode)] with w z
  exact photon_pair w z _

include b unit in
theorem entry_ne:entryCost M e s r≠0:=by
  rw [entry_value]
  exact mul_ne_zero (fun u=>by
    have k:=mean_column M e b unit r s
    rw [u,Complex.zero_re] at k
    exact lt_irrefl _ k) oriented

end Lowest

end UV.WilsonForm
