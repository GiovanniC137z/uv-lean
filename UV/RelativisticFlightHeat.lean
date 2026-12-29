import UV.ContinueTwoBandFourier
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! The displacement on each jump is a rescaled three-dimensional heat draw. The Gaussian convention keeps all lifts on the cover of the physical torus. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

def heat:Measure S:=volume.withDensity (fun z=>ENNReal.ofReal (twoBandDisplacementDensity 1 z))
theorem heat_nn (z:S):0≤twoBandDisplacementDensity 1 z:=by unfold twoBandDisplacementDensity;positivity
theorem heat_m:Measurable (fun z=>ENNReal.ofReal (twoBandDisplacementDensity 1 z)):=by
  unfold twoBandDisplacementDensity;fun_prop

theorem heat_moments (n:ℕ):Integrable (fun z:S=>‖z‖^n) heat:=by
  rw [heat,integrable_withDensity_iff_integrable_smul₀' heat_m.aemeasurable
    (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (heat_nn _),smul_eq_mul,Complex.ofReal_one,one_mul,
    Complex.norm_real,Real.norm_of_nonneg (heat_nn _),mul_comm] using
    twoBand_displacement_density_moment 1 zero_lt_one n

instance : IsProbabilityMeasure heat:=by
  have a:Integrable (twoBandDisplacementDensity 1):=Integrable.of_integral_ne_zero
    ((twoBand_displacement_density_mass zero_lt_one).trans_ne one_ne_zero)
  constructor
  rw [heat,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ←ofReal_integral_eq_lintegral_ofReal a (.of_forall heat_nn),twoBand_displacement_density_mass
      zero_lt_one,ENNReal.ofReal_one]

theorem heat_invariant (f:S≃ₗᵢ[ℝ] S):MeasurePreserving f heat heat:=by
  have h:=f.measurePreserving
  refine ⟨h.measurable,?_⟩
  ext s a
  rw [Measure.map_apply h.measurable a,heat,withDensity_apply _ (h.measurable a),withDensity_apply _ a]
  have v:=setLIntegral_map (μ:=volume) a heat_m h.measurable
  rw [h.map_eq] at v
  simpa only [twoBandDisplacementDensity,f.norm_map] using v.symm

theorem wave_mass (k:S):
    (∫ z, twoBandDisplacementWave k z ∂heat)=((exp (-‖k‖^2):ℝ):ℂ):=by
  rw [heat,integral_withDensity_eq_integral_toReal_smul heat_m
    (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (heat_nn _),Complex.real_smul,twoBandSpatialHop,
    Complex.ofReal_one,one_mul,one_pow,mul_comm] using twoBand_displacement_fourier 1 zero_lt_one k

def flip (p:S):S≃ₗᵢ[ℝ] S:=(ℝ ∙ p).reflection

theorem flip_parallel (p z:S):⟪flip p z,p⟫=⟪z,p⟫:=by
  have e:flip p p=p:=Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  simpa only [e] using (flip p).inner_map_map z p

theorem flip_orthogonal {p u:S} (a:⟪p,u⟫=0) (z:S):⟪flip p z,u⟫= -⟪z,u⟫:=by
  have e:flip p u= -u:=Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr a)
  have h:=(flip p).inner_map_map z u
  rw [e,inner_neg_right] at h
  exact neg_eq_iff_eq_neg.mp h


end UV.Flight
