import UV.OpticalEndpointFormRadiation
import UV.OpticalEndpointOrderedBasis

/-! Real standing waves use both reciprocal signs with one Gaussian coordinate per polarization and signed momentum. The straight chord includes its whole winding. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
namespace Band
variable {cal:Bool} (M:Model cal)

def both (z:ℂ):ℝ:=z.re+z.im
theorem both_le {z:ℂ} (h:‖z‖≤1):|both z|≤2:=by
  unfold both
  linarith [abs_add_le z.re z.im,Complex.abs_re_le_norm z,Complex.abs_im_le_norm z]

def line (r:ℝ) (a:Address) (n:LiftIndex) (j:MaxwellMode):ℝ:=
  let u:=M.cord a.2.1 a.2.2 n
  amplitude M r j.2*(inner ℝ (polarization M j).val u*
    both (M.flatMean j.2.val a.2.1 u))

theorem reverse_line (r t:ℝ) (x y:Spatial) (n:LiftIndex) (j:MaxwellMode):
    line M r (t,y,x) (-n) j= -line M r (t,x,y) n j:=by
  simp only [line,M.flat_reverse]
  rw [M.cord_rev,inner_neg_right,neg_mul,mul_neg]

theorem line_bound (r:ℝ) (a:Address) (n:LiftIndex) (j:MaxwellMode):
    line M r a n j^2≤amplitude M r j.2^2*(‖M.cord a.2.1 a.2.2 n‖*2)^2:=by
  let u:=M.cord a.2.1 a.2.2 n
  have b:|inner ℝ (polarization M j).val u|≤‖u‖:=by
    simpa only [Real.norm_eq_abs,(polarization M j).property,one_mul] using
      (norm_inner_le_norm (𝕜:=ℝ) (polarization M j).val u)
  rw [line,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [←sq_abs,abs_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul b (both_le (M.flatMean_le ..)) (abs_nonneg _) (norm_nonneg _)) 2

theorem line_sum (r:ℝ) (a:Address) (n:LiftIndex):
    Summable (fun j=>line M r a n j^2):=by
  apply (summable_prod_of_nonneg (fun _=>sq_nonneg _)).mpr
  exact ⟨fun i=>((amplitude_sum M r).mul_right _).of_nonneg_of_le
    (fun _=>sq_nonneg _) (fun k=>line_bound M r a n (i,k)),summable_of_finite_support (Set.toFinite _)⟩

def lineVector (r:ℝ) (a:Address) (n:LiftIndex):PhotonSpace:=
  ⟨line M r a n,memℓp_gen (by simpa using line_sum M r a n)⟩

theorem vector_rev (r t:ℝ) (x y:Spatial) (n:LiftIndex):
    lineVector M r (t,y,x) (-n)= -lineVector M r (t,x,y) n:=
  lp.ext (funext fun j=>reverse_line M r t x y n j)

end Band

end UV.WilsonForm
