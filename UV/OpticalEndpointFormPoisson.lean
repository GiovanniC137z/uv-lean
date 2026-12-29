import UV.OpticalEndpointFormGauss
import UV.OpticalEndpointOrderedVolume
import UV.MovingGaussModes

/-! The Coulomb price has the actual exponential form factor squared, the reciprocal box momenta and the volume normalization. The harmless extension at nonpositive radii never enters the form. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
namespace Band
variable {I K Γ:Type} [DecidableEq I] [LinearOrder K] [DecidableEq Γ]
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane
variable {cal:Bool} (M:Model cal)

def radius (r:ℝ):=if 0<r then M.width r else 1
theorem radius_pos (r:ℝ):0<radius M r:=by
  unfold radius
  split
  · exact M.width_pos (by assumption)
  exact zero_lt_one
theorem radius_m:Measurable (radius M):=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) M.width_meas measurable_const

def cost (e r:ℝ) (k:NonzeroMode):ℝ:=
  (e^2/(2*M.cellSize))*(exp (-(2*radius M r*‖M.momentum k.val‖))/‖M.momentum k.val‖^2)

theorem cost_nonneg (e r:ℝ) (k:NonzeroMode):0≤cost M e r k:=by
  have v:=M.cellSize_pos
  unfold cost;positivity
theorem cost_sum (e r:ℝ): Summable (cost M e r):=
  (coulomb_terms M.hd M.gap (radius_pos M r)).mul_left _
theorem cost_mono (e:ℝ) {r u:ℝ} (h:0<r) (l:r≤u) (k:NonzeroMode):
    cost M e u k≤cost M e r k:=by
  have a:radius M r≤radius M u:=by
    rw [radius,radius,if_pos h,if_pos (h.trans_le l),Model.width,Model.width,
      abs_of_pos h,abs_of_pos (h.trans_le l)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow h.le l M.E.hg.le) M.ha.le
  have v:=M.cellSize_pos
  unfold cost
  gcongr

def poisson (e:ℝ):Width NonzeroMode where
  weight:=cost M e
  m k:=by
    have a:=radius_m M
    unfold cost
    fun_prop
  nn:=cost_nonneg M e
  fin:=cost_sum M e
  cap B h k:=by
    rcases B.eq_empty_or_nonempty with b|b
    · exact ⟨0,le_rfl,by simp [b]⟩
    obtain ⟨r,hr,l⟩:=h.exists_isMinOn b continuousOn_id
    refine ⟨∑' i,cost M e r i,tsum_nonneg (cost_nonneg M e r),fun u hu=>?_⟩
    exact (cost_sum M e u).tsum_le_tsum (cost_mono M e (k hr).1 (l hu)) (cost_sum M e r)

theorem physical_weight (e:ℝ) {r:ℝ} (hr:r∈interval) (k:NonzeroMode):
    (poisson M e).weight r k=e^2/(2*M.cellSize)*
      (exp (-(2*(M.a*r^M.E.γ)*‖M.momentum k.val‖))/‖M.momentum k.val‖^2):=by
  simp only [poisson,cost,radius,if_pos hr.1,Model.width,abs_of_pos hr.1]

end Band

end UV.WilsonForm
