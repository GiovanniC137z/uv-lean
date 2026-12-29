import UV.OpticalEndpointFormFreeze
import UV.OpticalEndpointFormBessel

/-! The spatial Hilbert–Schmidt bound has exponent (3+2b)α/2 for every real connection, including spin derivatives. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.OpticalMoment UV.SectorPlane SlabKernel UV.OpticalMoment.Magnetic UV.OpticalMoment.AllStrength
namespace Band
variable {I Ω:Type} [MeasurableSpace Ω]
open UV.OpticalMoment.Model
variable {cal:Bool} (M:Model cal)

theorem order_pos:0<M.E.detPower:=by
  have a:=M.E.ha
  unfold Exponents.detPower;positivity

theorem square_bill :
    ∃ C:ℝ,0≤C ∧ ∀ (e r:ℝ) (A:Flux),
      squareCost M.meshLaw (spatial M e r A)≤C*clamp r^(-M.E.detPower):=by
  obtain ⟨D,h,b⟩:=M.row_invoice
  have a:0≤M.meshLaw.real univ:=measureReal_nonneg
  refine ⟨M.meshLaw.real univ*D*4,by positivity,fun e r A=>?_⟩
  let F:=spatial M e r A
  rw [squareCost,integral_prod _ (square_int M.meshLaw F)]
  have z:=b (fixed M r) (fixed_in M r) A e M.T (right_mem_Ioc.mpr M.ht)
  apply (integral_mono_of_nonneg (ae_of_all _ fun x=>integral_nonneg fun _=>sq_nonneg _)
    (integrable_const (D*M.E.rate (clamp r))) (ae_of_all _ z)).trans
  rw [integral_const,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (dominant M (clamp_mem r)) h) a).trans_eq (by ring)

def columns (u v:I→Lp ℂ 2 M.meshLaw) (e r:ℝ) (A:Flux) (i j:I) :=
  ⟪u i,operator M.meshLaw (spatial M e r A) (v j)⟫

def wilson {cap:ℝ} (hs:M.E.detPower<cap) (e:ℝ) {A:ℝ×Ω→Flux} (ma:flux_m A)
    {u v:I→Lp ℂ 2 M.meshLaw} (a:Orthonormal ℂ u) (b:Orthonormal ℂ v):Link Ω I cap where
  val r t:=columns M u v e r (A (r,t))
  m i j:=matrix_m M.meshLaw (fun z:ℝ×Ω=>spatial M e z.1 (A z)) (spatial_m M e ma) (u i) (v j)
  s:=M.E.detPower
  C:=(square_bill M).choose
  pos:=order_pos M
  sub:=hs
  nn:=(square_bill M).choose_spec.1
  hs r t F G:=(matrix_cost M.meshLaw _ a b F G).trans
    ((square_bill M).choose_spec.2 e r (A (r,t)))

end Band

end UV.WilsonForm
