import UV.OpticalEndpointConnected
import UV.OpticalEndpointReadings

/-! An actual nonzero normalization for the neutral radial ground preparation. The general coefficient theorem allows a preparation-dependent nonzero denominator, exactly as in the statement. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)

open UV.NeutralTipCharge UV.OpticalCurrentCone
open private UV.OpticalPairVolume.prepared_weight_measure from UV.NeutralTipGroundKernel

theorem read_ae {f : ℝ→Prop} (h : ∀ᵐ r ∂radialMeasure,f r) (t : ℝ) :
    ∀ᵐ p ∂M.law,f (p.val t) := by
  have a : M.law.map (fun p=>p.val t) ≪ radialMeasure := by
    rw [neutral_continuous_radial_marginal M.ht t,UV.OpticalPairVolume.prepared_weight_measure]
    exact withDensity_absolutelyContinuous _ _
  exact ae_of_ae_map (observe t).aemeasurable (a.ae_le h)

theorem reference (t : ℝ) :
    ∀ᵐ p ∂M.law,read neutralPreparedMode (p.val t)=1 := by
  apply M.read_ae (f:=fun r=>read neutralPreparedMode r=1) _ t
  filter_upwards [radial_in,neutral_prepared_mode_coe] with r hr e
  change neutralPreparedMode r=(unitWave r:ℂ) at e
  rw [read,e,div_self (Complex.ofReal_ne_zero.mpr (wave_pos hr).ne')]

def zeroField (N : ℕ) (v w : RadialL2) (j : ℤ) (p : M.Path) :=
  M.weight N (M.constantPhase Unit) v w j (p,())

theorem vacuum_finite (N : ℕ) (v w : RadialL2) (j : ℤ) :
    Integrable (M.zeroField N v w j) M.law := by
  obtain ⟨C,_,h⟩:=M.weight_bound (X:=Unit) N
  obtain ⟨_,_,b⟩:=polynomial_moments M.E.cost M.ht 0 C
  have m : Measurable (M.zeroField N v w j) :=
    (M.weight_m N (M.constantPhase Unit) v w j).comp (measurable_id.prodMk measurable_const)
  apply (b v w).1.mono' m.aestronglyMeasurable
  filter_upwards [M.good] with p hp
  simpa only [volumePay,pow_zero,one_mul,major,B,zeroField] using
    h (M.constantPhase Unit) v w j p hp ()

theorem neutral_vacuum (N : ℕ) :
    exp (-(energy*M.T)) ≤
      (∫ p,M.zeroField N neutralPreparedMode neutralPreparedMode 0 p ∂M.law).re := by
  letI : IsProbabilityMeasure M.law := neutral_continuous_radial_probability M.ht
  have i:=M.vacuum_finite N neutralPreparedMode neutralPreparedMode 0
  change _ ≤ RCLike.re (∫ p,M.zeroField N neutralPreparedMode neutralPreparedMode 0 p ∂M.law)
  rw [←integral_re i]
  have a : exp (-(energy*M.T)) = ∫ _ : M.Path,exp (-(energy*M.T)) ∂M.law := by simp
  rw [a]
  apply integral_mono_ae (integrable_const _) i.re
  filter_upwards [M.reference 0,M.reference M.T,M.good] with p u v h
  change _≤(M.zeroField N neutralPreparedMode neutralPreparedMode 0 p).re
  simp only [zeroField,weight,constantPhase,external,u,v,angular,Int.cast_zero,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,add_zero,map_one,one_mul,mul_one,
    relative,if_pos h,Complex.re_ofReal_mul]
  exact le_mul_of_one_le_right (exp_pos _).le (M.determinant_real N p h).2

end Model

end UV.OpticalMoment
