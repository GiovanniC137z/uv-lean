import UV.OpticalEndpointFormInvoice
import UV.ContinueTwoBandFourierSchurTest

/-! The row integral costs only the derivative power. Reversal supplies the column bound. The square cost is the actual Hilbert–Schmidt series, uniformly over all Wilson phases. -/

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

def slots:ℝ:=(Measure.count (α:=UV.FixedShell.Slot)).real univ
theorem slots_nn:0≤slots:=measureReal_nonneg

theorem row_one (e r:ℝ) (A:Flux) (x:Mesh):
    (∫ y,‖(spatial M e r A).val x y‖ ∂M.meshLaw)≤M.spreadRate (clamp r)*slots:=by
  let p:=fixed M r
  let F:=M.images (2*M.lapseAt p M.T) x.1
  have k:=mul_pos (by norm_num:(0:ℝ)<2) (M.lapseAt_pos p M.T)
  have u:=M.image_i k x.1
  apply (integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _)
    ((u.comp_fst (Measure.count (α:=UV.FixedShell.Slot))).const_mul (M.spreadRate (clamp r))) ?_).trans_eq
  · rw [integral_const_mul,integral_fun_fst F,M.image_mass k,smul_eq_mul,mul_one];rfl
  exact ae_of_all _ fun y=>by
    dsimp only
    rw [spatial_exact]
    exact M.spatialStep_le p A e M.T x y

theorem op_one (e r:ℝ) (A:Flux):
    ‖operator M.meshLaw (spatial M e r A)‖≤M.widenPrice*slots*clamp r^(-M.E.plain):=by
  have h:=M.spreadRate_nn (clamp r)
  have a:=row_one M e r A
  have u:∀ y,(∫ x,‖(spatial M e r A).val x y‖ ∂M.meshLaw)≤M.spreadRate (clamp r)*slots:=by
    intro y
    simp_rw [spatial_exact,fun x=>M.spatialStep_adj (fixed M r) A e M.T y x,Complex.norm_conj]
    simpa only [spatial_exact] using a y
  apply (schur_test M.meshLaw _ (mul_nonneg h slots_nn) a u).trans_eq
  have p:0<clamp r:=(clamp_mem r).1
  rw [spreadRate,pulse,abs_of_pos p,←rpow_neg p.le,←rpow_mul_natCast p.le,
    show -(M.E.α/2)*(M.E.b:ℝ)= -M.E.plain by unfold Exponents.plain;ring]
  ring

theorem uniform_spatial :
    ∃ D C:ℝ,0≤D ∧ 0≤C ∧ ∀ e:ℝ,∀ r∈interval,∀ A:Flux,
      ‖operator M.meshLaw (spatial M e r A)‖≤D*r^(-M.E.plain) ∧
      ∀ (J:Type) [Countable J] (b:HilbertBasis J ℂ (Lp ℂ 2 M.meshLaw)),
      Summable (fun i=>‖operator M.meshLaw (spatial M e r A) (b i)‖^2) ∧
      (∑' i,‖operator M.meshLaw (spatial M e r A) (b i)‖^2)≤C*r^(-M.E.detPower):=by
  obtain ⟨C,h,c⟩:=square_bill M
  refine ⟨_,C,mul_nonneg M.widen_nn slots_nn,h,fun e r hr A=>⟨?_,?_⟩⟩
  · simpa only [clamp,if_pos hr] using op_one M e r A
  intro J _ b
  refine ⟨operator_square_columns _ _ b,?_⟩
  rw [square_columns]
  simpa only [clamp,if_pos hr] using c e r A

end Band

end UV.WilsonForm
