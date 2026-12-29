import UV.MagneticConversionClusterHolder
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Exact finite Gaussian law and a coupling on a common probability space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.MarkedPhoton

abbrev Sample (ι:Type):=ι→ℝ
def noise (ι:Type) [Fintype ι]:Measure (Sample ι):=Measure.pi fun _=>gaussianReal 0 1

instance noise_probability:IsProbabilityMeasure (noise ι):=by unfold noise;infer_instance

omit [DecidableEq ι] in
theorem noise_norm (k:ℕ) (a b:ℝ):
    Integrable (fun z:Sample ι=>(a+b*‖z‖)^k) (noise ι):=by
  by_cases e:k=0
  · simp [e]
  have h:MemLp (fun z:Sample ι=>z) k (noise ι):=by
    apply memLp_pi_iff.mpr
    intro i
    exact (memLp_id_gaussianReal' k (by finiteness)).comp_measurePreserving
      (measurePreserving_eval (fun _:ι=>gaussianReal 0 1) i)
  have g:=((memLp_const a).add (h.norm.const_mul b)).integrable_norm_pow e
  refine g.mono' (by fun_prop) ?_
  filter_upwards with z
  rw [norm_pow];exact le_rfl

omit [DecidableEq ι] in
theorem noise_fourier (t:Sample ι):photonCharacteristic (noise ι) t=
    Complex.exp (-((t ⬝ᵥ t:ℝ):ℂ)/2):=by
  have h:photonCharacteristic (noise ι) t=
      charFun ((noise ι).map (WithLp.toLp 2)) (WithLp.toLp 2 t):=by
    rw [charFun_apply,integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable (by fun_prop)]
    simp [photonCharacteristic,EuclideanSpace.inner_eq_star_dotProduct]
  rw [h,noise,charFun_pi]
  change (∏ i,charFun (gaussianReal 0 1) (t i))=_
  simp_rw [charFun_gaussianReal]
  rw [←Complex.exp_sum]
  congr 1
  simp [dotProduct,pow_two,←Finset.sum_div,neg_div]

def draw (A:Cov ι) (z:Sample ι):Sample ι:=CFC.sqrt A *ᵥ z

@[fun_prop] theorem draw_cont (A:Cov ι):Continuous (draw A):=by unfold draw;fun_prop

def law (A:Cov ι):Measure (Sample ι):=(noise ι).map (draw A)

instance law_probability (A:Cov ι):IsProbabilityMeasure (law A):=
  Measure.isProbabilityMeasure_map (draw_cont A).measurable.aemeasurable

theorem law_characteristic {A:Cov ι} (a:A.PosSemidef) (t:Sample ι):
    photonCharacteristic (law A) t=Complex.exp (-((t ⬝ᵥ (A *ᵥ t):ℝ):ℂ)/2):=by
  have h:photonCharacteristic (law A) t=photonCharacteristic (noise ι) (t ᵥ* CFC.sqrt A):=by
    unfold law photonCharacteristic
    rw [integral_map (draw_cont A).measurable.aemeasurable (by fun_prop)]
    simp_rw [draw,Matrix.dotProduct_mulVec]
  rw [h,noise_fourier]
  have e:(CFC.sqrt A)ᵀ=CFC.sqrt A:=by
    rw [←Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (root_positive A).1.eq
  have c:t ⬝ᵥ (A *ᵥ t)=(t ᵥ* CFC.sqrt A) ⬝ᵥ (t ᵥ* CFC.sqrt A):=by
    conv_lhs => rw [←root_squared a,←mulVec_mulVec,dotProduct_mulVec]
    rw [←mulVec_transpose,e]
  rw [c]

theorem law_exact {A:Cov ι} (a:A.PosSemidef):law A=photonProjectionLaw A a:=
  gaussian_projection_law_eq A a _ (law_characteristic a)


end Cluster
end UV.Conversion
