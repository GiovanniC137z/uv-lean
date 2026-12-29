import UV.OpticalEndpointBundleRows

/-! Strong measurability from scalar matrix entries in a countable basis. All choices of spatial basis, including a magnetic eigenbasis, use the same argument. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace Magnetic


variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Z:Type} [MeasurableSpace Z] {ν:Measure Z}

variable {I:Type} [Countable I] (b:HilbertBasis I ℂ H)
theorem from_coordinates {f:Z→H}
    (h:∀ i,Measurable (fun z=>⟪b i,f z⟫)) : StronglyMeasurable f := by
  let u:=fun s:Finset I=>fun z=>∑ i∈s,⟪b i,f z⟫ • b i
  have a:∀ s,StronglyMeasurable (u s):=fun s=>Finset.stronglyMeasurable_fun_sum s fun i _=>
    (h i).stronglyMeasurable.smul stronglyMeasurable_const
  refine stronglyMeasurable_of_tendsto (atTop:Filter (Finset I)) a (tendsto_pi_nhds.mpr fun z=>?_)
  have a':=b.hasSum_repr (f z)
  simp_rw [b.repr_apply_apply] at a'
  exact a'

omit [Countable I] in
theorem column_energy (x:H) :
    (∑' i,ENNReal.ofReal (‖⟪b i,x⟫‖^2))=ENNReal.ofReal (‖x‖^2) := by
  have u:HasSum (fun i=>‖⟪b i,x⟫‖^2) (‖x‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,b.repr_apply_apply,LinearIsometryEquiv.norm_map]
      using lp.hasSum_norm (by norm_num : 0<(2:ℝ≥0∞).toReal) (b.repr x)
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun i=>sq_nonneg _) u.summable,u.tsum_eq]

omit [Countable I] in
theorem columns_real (x:H) :
    HasSum (fun i=>‖⟪b i,x⟫‖^2) (‖x‖^2):=by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,b.repr_apply_apply,LinearIsometryEquiv.norm_map]
    using lp.hasSum_norm (by norm_num : 0<(2:ℝ≥0∞).toReal) (b.repr x)


end Magnetic

end UV.OpticalMoment
