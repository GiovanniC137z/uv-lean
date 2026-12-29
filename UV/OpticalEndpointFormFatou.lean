import UV.OpticalEndpointFormWeight

/-! Lower semicontinuity for nonnegative multiplication costs in the physical Hilbert norm. Both the state and the cost may vary. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Decay
variable {S:Type} [NormedAddCommGroup S]

open Chart
def bill (V:ℝ→ℝ) (u:Space S):=∫⁻ r, ENNReal.ofReal (V r*‖u r‖^2) ∂dr

theorem bill_fatou {x:ℕ→Space S} {u:Space S} {B:ℕ→ℝ} {D:ℝ}
    {V:ℕ→ℝ→ℝ} {W:ℝ→ℝ}
    (m:∀ i,Measurable (V i)) (a:Tendsto x atTop (𝓝 u))
    (b:∀ r∈interval,Tendsto (fun i=>V i r) atTop (𝓝 (W r))) (e:Tendsto B atTop (𝓝 D))
    (h:∀ i,bill (V i) (x i)≤ENNReal.ofReal (B i)):
    bill W u≤ENNReal.ofReal D:=by
  obtain ⟨k,mk,t⟩:=(tendstoInMeasure_of_tendsto_Lp a).exists_seq_tendsto_ae
  let f:=fun (i:ℕ) (r:ℝ)=>ENNReal.ofReal (V (k i) r*‖x (k i) r‖^2)
  have fm:∀ i,Measurable (f i):=fun i=>((m _).mul
    ((Lp.stronglyMeasurable (x (k i))).norm.measurable.pow_const _)).ennreal_ofReal
  have z:bill W u=∫⁻ r,liminf (fun i=>f i r) atTop ∂dr:=by
    apply lintegral_congr_ae
    filter_upwards [radial_ae,t] with r hr tr
    exact (ENNReal.tendsto_ofReal (((b r hr).comp mk.tendsto_atTop).mul (tr.norm.pow 2))).liminf_eq.symm
  rw [z,←(ENNReal.tendsto_ofReal (e.comp mk.tendsto_atTop)).liminf_eq]
  exact (lintegral_liminf_le fm).trans (liminf_le_liminf (.of_forall fun i=>h (k i)))

theorem bill_bound {u:Space S} {W f:ℝ→ℝ}
    (a:∀ r∈interval,0≤W r) (i:Integrable f dr)
    (h:∀ᵐ r ∂dr,W r*‖u r‖^2≤f r):bill W u≤ENNReal.ofReal (∫ r,f r ∂dr):=by
  have z:0≤ᶠ[ae dr] f:=by
    filter_upwards [h,radial_ae] with r t b
    exact le_trans (mul_nonneg (a _ b) (sq_nonneg _)) t
  rw [ofReal_integral_eq_lintegral_ofReal i z]
  exact lintegral_mono_ae (h.mono fun _ k=>ENNReal.ofReal_le_ofReal k)

end Decay

end UV.WilsonForm
