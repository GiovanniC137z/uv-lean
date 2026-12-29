import UV.RelativisticFlightVacuumOrbital
import UV.RelativisticFlightVacuumDefect

/-! The covariant translation in a single occupied slot leaves the residual particles fixed. Each displacement acts isometrically on the common position and photon basis. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {cal:Bool} (M:Model cal)
variable {n:ℕ} (u:SpinFrame n)

variable (e r:ℝ) (z:Spatial)
def shiftedRaw (i:Probe n) (y:Mesh × Waves):=
  phase M e r z y.1.1 y.2*M.placeWave i.1.2 z*raw M u i y

theorem shiftedRaw_m (i:Probe n):
    Measurable (fun y:(ℝ × Spatial) × Mesh × Waves=>shiftedRaw M u e y.1.1 y.1.2 i y.2):=
  ((phase_m M e).mul ((M.placeWave_c i.1.2).measurable.comp measurable_fst.snd)).mul
    ((raw_m M u i).comp measurable_snd)
theorem shiftedRaw_mem (i:Probe n):MemLp (shiftedRaw M u e r z i) 2 (dataLaw M):=by
  apply (raw_mem M u i).of_le
  · exact ((shiftedRaw_m M u e i).comp (f:=fun y=>((r,z),y))
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  filter_upwards with y
  rw [shiftedRaw,norm_mul,norm_mul,phase_unit,M.placeWave_unit,one_mul,one_mul]

def carried (i:Probe n):Response M:=(shiftedRaw_mem M u e r z i).toLp _
theorem carried_ae (i:Probe n):⇑(carried M u e r z i) =ᵐ[dataLaw M] shiftedRaw M u e r z i:=
  (shiftedRaw_mem M u e r z i).coeFn_toLp

theorem carried_on (h:unitFrame u):Orthonormal ℂ (carried M u e r z):=by
  apply orthonormal_iff_ite.mpr
  intro i j
  let c (i:Probe n):=M.placeWave i.1.2 z
  have a:⟪carried M u e r z i,carried M u e r z j⟫=
      (conj (c i)*c j)*⟪orbital M u i,orbital M u j⟫:=by
    rw [L2.inner_def,L2.inner_def,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [carried_ae M u e r z i,carried_ae M u e r z j,
      orbital_ae M u i,orbital_ae M u j] with y p q b d
    rw [p,q,b,d]
    have k:=Complex.conj_mul' (phase M e r z y.1.1 y.2)
    rw [phase_unit] at k
    norm_num at k
    simp only [shiftedRaw,RCLike.inner_apply,map_mul,c]
    linear_combination (conj (M.placeWave i.1.2 z)*M.placeWave j.1.2 z*
      (raw M u j y*conj (raw M u i y))) * k
  rw [a,orthonormal_iff_ite.mp (orbital_on M u h)]
  by_cases b:i=j
  · subst j
    simp [c,Complex.conj_mul',M.placeWave_unit]
  simp [b]

end UV.WilsonForm.FlightVacuum
