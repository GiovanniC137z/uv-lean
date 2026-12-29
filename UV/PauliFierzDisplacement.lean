import UV.PauliFierzCharge
import UV.SwitchedProbeReadout

/-! The source is the spatial sum of two independent displacements at one conserved depth. Its probability density is obtained from the translated heat density. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ClosedReturn

def gaussian (s:Depth):Measure Spatial :=
  volume.withDensity (fun z=>ENNReal.ofReal (twoBandDisplacementDensity (√s.val) z))
instance gaussian_prob (s:Depth):IsProbabilityMeasure (gaussian s):=by
  have hs:=sqrt_pos.mpr s.property
  have m:=twoBand_displacement_density_mass hs
  have i:Integrable (twoBandDisplacementDensity (√s.val)):=by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans m)
  constructor
  rw [gaussian,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ←ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _=>by unfold twoBandDisplacementDensity; positivity),
    m,ENNReal.ofReal_one]

def displacement (x:Slot) (q:(ℝ × Spatial) × Spatial):=readoutOffset x.1 q.1 + q.2
theorem displacement_m (x:Slot):Measurable (displacement x):=by unfold displacement readoutOffset;fun_prop

def endpoint (x:Slot):Measure Spatial:=(readoutLaw.prod (gaussian x.2)).map (displacement x)
instance endpoint_prob (x:Slot) : IsProbabilityMeasure (endpoint x):=
  Measure.isProbabilityMeasure_map (displacement_m x).aemeasurable

theorem endpoint_ac (x:Slot) : endpoint x ≪ volume:=by
  apply Measure.AbsolutelyContinuous.mk
  intro s m h
  rw [endpoint,Measure.map_apply (displacement_m x) m,Measure.prod_apply (displacement_m x m)]
  have p (q:ℝ × Spatial) : gaussian x.2 (Prod.mk q ⁻¹' (displacement x ⁻¹' s))=0:=by
    apply withDensity_absolutelyContinuous
    change volume ((fun y=>readoutOffset x.1 q + y) ⁻¹' s)=0
    rw [←Measure.map_apply (by fun_prop) m,map_add_left_eq_self]
    exact h
  simp_rw [p]
  simp

theorem endpoint_density (x:Slot) :
    ∃ w:Spatial→ℝ≥0∞,Measurable w ∧ volume.withDensity w=endpoint x :=
  ⟨_,Measure.measurable_rnDeriv ..,Measure.withDensity_rnDeriv_eq _ _ (endpoint_ac x)⟩

end UV.PauliFierz
