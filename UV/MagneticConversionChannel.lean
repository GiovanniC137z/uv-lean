import UV.MagneticConversionProduct
import UV.MagneticConversionShift

/-! One photon polarization block or one pair block with its independent relative momentum. Momentum P is the total removed momentum, measured in inverse length. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
variable {α:Type} [MeasurableSpace α] {ν:Measure α}

def tail (p:S):ℝ:=1/(1+‖p‖)^2
theorem tail_pos (p:S):0<tail p:=by unfold tail;positivity
theorem tail_le (p:S):tail p≤1:=by
  unfold tail
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg p]
theorem tail_mem:MemLp tail 2 mom:=by
  apply (memLp_two_iff_integrable_sq_norm (μ:=mom) (f:=tail) (show Measurable tail by unfold tail;fun_prop).aestronglyMeasurable).mpr
  have q:Integrable (fun x:S=>(1+‖x‖)^(-(4:ℝ))) (volume:Measure S):=
    integrable_one_add_norm (by norm_num [finrank_euclideanSpace])
  have r (x:S):‖tail x‖^2=(1+‖x‖)^(-(4:ℝ)):=by
    rw [Real.norm_of_nonneg (tail_pos _).le,tail,Real.rpow_neg (by positivity),
      show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
    field_simp
  simp_rw [r]
  exact q.smul_measure ENNReal.ofReal_ne_top

structure Channel (ν:Measure α) where
  d:S×α→ℝ
  dm:Measurable d
  dn:∀ x,0≤d x
  hit:S×α→ℂ
  hm:Measurable hit
  b:α→ℝ
  mass:MemLp b 2 ν
  C:ℝ
  cp:0≤C
  major:∀ x,‖hit x‖≤C*(1+d x)^5*(tail x.1*‖b x.2‖)

namespace Channel
variable (D:Channel ν)

def packet {V:Type} [NormedAddCommGroup V] (f:S×α→V):Prop:=
  MemLp f 2 (mom.prod ν) ∧ ∃ r:ℝ,0≤r ∧ ∀ x,f x≠0→D.d x≤r

def kernel (n:ℕ) (x:S×α):ℂ:=D.hit x * decay n (D.d x)
theorem km (n:ℕ):Measurable (D.kernel n):=by
  have a:=D.dm
  have b:=D.hm
  unfold kernel decay;fun_prop

theorem cap (n:ℕ) (x:S×α):
    ‖D.kernel n x‖≤D.C*((1+D.d x)^5*decay n (D.d x))*(tail x.1*‖D.b x.2‖):=by
  rw [kernel,norm_mul,Complex.norm_real,Real.norm_of_nonneg (decay_pos _ (D.dn x))]
  refine (mul_le_mul_of_nonneg_right (D.major x) (decay_pos _ (D.dn x))).trans_eq ?_
  ring

theorem kernel_poly (n:ℕ) (x:S×α):
    ‖D.kernel n x‖≤D.C*(6^5*cost n)*(tail x.1*‖D.b x.2‖):=
  (D.cap n x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (kernel_bound (D.dn x) n) D.cp)
      (mul_nonneg (tail_pos _).le (norm_nonneg _)))

end Channel
end UV.Conversion
