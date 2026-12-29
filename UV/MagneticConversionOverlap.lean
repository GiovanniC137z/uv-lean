import UV.MagneticConversionModel

/-! The vacuum projection uses one Gaussian measurement for both heat legs and the Poisson readout. Their exponential factors multiply before integrating the normal coordinate. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
variable {Λ:Type} [MeasurableSpace Λ] {η:Measure Λ}
local notation "N" => Lp ℂ 2 η
open ProbabilityTheory
variable {F:Free μ} {B:Chart μ η} {K:Core F B}
namespace Local
variable (Z:Local K)


def normalLaw (K:Core F B):Measure Λ:=η.withDensity (Free.weight (B.J K.vac))

theorem probability : IsProbabilityMeasure (normalLaw K):=by
  constructor
  change η.withDensity (Free.weight (B.J K.vac)) univ=1
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  let f:=B.J K.vac
  change (∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂η)=1
  rw [←ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
      (.of_forall fun _=>sq_nonneg _),←Free.lp_sq]
  simp [f,K.unit]

def heatPair (k l:S):=(Z.relative 2).actual (Z.L^2*two k l)
  (mul_nonneg (sq_nonneg _) (two_nonneg ..))
def overlap (k l:S) (x:Λ):=Real.exp (-(Z.a x)*‖k‖-Z.tau x*two k l)

theorem overlap_value (k l:S) (x:Λ):
    (Z.poisson k).val x*(Z.heatPair k l).val x=Z.overlap k l x:=by
  simp only [poisson,heatPair,Ratio.actual,relative,photonD,overlap,tau,a,pow_one,←Real.exp_add]
  congr 1;ring

theorem overlap_int (k l:S):
    ⟪B.act (Z.poisson k) K.vac,B.act (Z.heatPair k l) K.vac⟫.re=
    ∫ x,Z.overlap k l x ∂normalLaw K:=by
  rw [←B.J.inner_map_map,L2.inner_def,normalLaw,
    integral_withDensity_eq_integral_toReal_smul₀ (Free.weight_m _)
      (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  refine (integral_re (L2.integrable_inner (𝕜:=ℂ) (B.J (B.act (Z.poisson k) K.vac))
    (B.J (B.act (Z.heatPair k l) K.vac)))).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [B.val (Z.poisson k) K.vac,B.val (Z.heatPair k l) K.vac] with x p t
  change ⟪B.J (B.act (Z.poisson k) K.vac) x,B.J (B.act (Z.heatPair k l) K.vac) x⟫.re=_
  rw [p,t,Free.weight,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,←Z.overlap_value,
    RCLike.inner_apply,map_mul,Complex.conj_ofReal,mul_mul_mul_comm,Complex.mul_conj,
    ←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  ring

theorem overlap_strict (k l:S):
    0<⟪B.act (Z.poisson k) K.vac,B.act (Z.heatPair k l) K.vac⟫.re:=by
  letI:=probability (K:=K)
  have m:Measurable (Z.overlap k l):=by
    have w:=Z.width_m
    unfold overlap tau a;fun_prop
  have p (x:Λ):0<Z.overlap k l x:=Real.exp_pos _
  have a:Integrable (Z.overlap k l) (normalLaw K):=by
    refine (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable (.of_forall fun x=>?_)
    rw [Real.norm_of_nonneg (p x).le,←Z.overlap_value]
    exact (mul_le_of_le_one_left ((Z.heatPair k l).nn x)
      ((Z.poisson k).cap x)).trans ((Z.heatPair k l).cap x)
  rw [Z.overlap_int,integral_pos_iff_support_of_nonneg (fun x=>(p x).le) a,
    show Function.support (Z.overlap k l)=univ from eq_univ_of_forall (fun x=>(p x).ne'),measure_univ]
  exact zero_lt_one


end Local
end UV.Conversion
