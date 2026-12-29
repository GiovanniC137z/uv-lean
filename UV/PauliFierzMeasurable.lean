import UV.PauliFierzScores
import UV.PauliFierzLaw
import UV.PauliFierzKernel
import UV.PauliFierzHeatField

/-! Measurable dependence on boundary distance and squared width, followed by arbitrary measurable specialization. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

open Spectral
theorem rho_measurable : Measurable (fun y:Slot=>B.ρ y e):=by
  letI:=fock_second
  exact energy_measurable (X:=Fock) (R:=fun y=>B.R y e)
    (fun _=>B.R_sa ..) (fun z=>(B.quad_lsc e z).measurable)
    (fun y=>B.R_dense y e) (fun y=>B.vacuumImage y e) (embed v)
    (fun y=>B.on_image y e) ((embed_norm v).trans v_norm)

theorem column_sm (u:Fock):
    StronglyMeasurable (fun p:ℝ × Slot=>B.T p.2 e p.1 u):=by
  letI:=fock_second
  exact joint_heat (X:=Fock) (R:=fun y=>B.R y e) (fun _=>B.R_sa ..)
    (fun z=>(B.quad_lsc e z).measurable) (fun _=>B.R_positive ..) (fun y=>B.R_dense y e) u

theorem transfer_m (t:ℝ):Measurable (fun y:Slot=>B.transfer y e t):=
  Complex.continuous_re.measurable.comp
    (stronglyMeasurable_const.inner (𝕜:=ℂ) ((B.column_sm e (embed v)).comp_measurable
      (measurable_const.prodMk measurable_id))).measurable

end Charge

end UV.PauliFierz
