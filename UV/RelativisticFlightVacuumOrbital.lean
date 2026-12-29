import UV.RelativisticFlightVacuumHermite

/-! The one-particle coordinate and the entire photon Fock space share a single L² space. Translation is the phase of the physical reciprocal momentum, including on a lifted displacement. -/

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

abbrev dataLaw:=M.meshLaw.prod noise
abbrev Response:=Lp ℂ 2 (dataLaw M)
abbrev Probe (n:ℕ):=Mode n × Counts

def raw (i:Probe n) (y:Mesh × Waves):=modeVec M u i.1 y.1*osc i.2 y.2
theorem raw_m (i:Probe n):Measurable (raw M u i):=
  ((Lp.stronglyMeasurable _).measurable.comp measurable_fst).mul
    ((Lp.stronglyMeasurable _).measurable.comp measurable_snd)
theorem raw_mem (i:Probe n):MemLp (raw M u i) 2 (dataLaw M):=by
  rw [memLp_two_iff_integrable_sq_norm (raw_m M u i).aestronglyMeasurable]
  simp only [raw,norm_mul,mul_pow]
  exact (Lp.memLp (modeVec M u i.1)).norm.integrable_sq.mul_prod (Lp.memLp (osc i.2)).norm.integrable_sq
def orbital (i:Probe n):Response M:=(raw_mem M u i).toLp _
theorem orbital_ae (i:Probe n):⇑(orbital M u i) =ᵐ[dataLaw M] raw M u i:=
  (raw_mem M u i).coeFn_toLp

theorem orbital_on (h:unitFrame u):Orthonormal ℂ (orbital M u):=by
  apply orthonormal_iff_ite.mpr
  intro i j
  have a:=orthonormal_iff_ite.mp (mode_on M u h) i.1 j.1
  have b:=orthonormal_iff_ite.mp (Oscillator.basis MaxwellMode).orthonormal i.2 j.2
  rw [L2.inner_def] at a b ⊢
  have e:∀ᵐ y ∂dataLaw M,⟪orbital M u i y,orbital M u j y⟫=
      ⟪modeVec M u i.1 y.1,modeVec M u j.1 y.1⟫*⟪osc i.2 y.2,osc j.2 y.2⟫:=by
    filter_upwards [orbital_ae M u i,orbital_ae M u j] with y c d
    rw [c,d]
    simp only [raw,RCLike.inner_apply,map_mul]
    ring
  rw [integral_congr_ae e,dataLaw,integral_prod_mul
    (fun x=>⟪modeVec M u i.1 x,modeVec M u j.1 x⟫) (fun x=>⟪osc i.2 x,osc j.2 x⟫),a]
  unfold osc
  rw [b]
  obtain ⟨i,k⟩:=i
  obtain ⟨j,l⟩:=j
  by_cases p:i=j <;> by_cases q:k=l <;> simp [p,q]

theorem translate_orbital (i:Mode n) (z:Spatial) (x:Mesh):
    M.placeWave i.2 z*modeFn M u i x=modeFn M u i (x.1+z,x.2):=by
  have t:M.placeWave i.2 (x.1+z)=M.placeWave i.2 x.1*M.placeWave i.2 z:=by
    rw [placeWave,placeWave,placeWave,inner_add_right,Complex.ofReal_add,add_mul,Complex.exp_add]
  simp only [modeFn,basisTone,t]
  ring

end UV.WilsonForm.FlightVacuum
