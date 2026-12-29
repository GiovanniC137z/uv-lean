import UV.RelativisticFlightVacuumHeight

/-! Uniform quadratic variance on every compact interior collar. The raised part only decreases each nonnegative transverse mode price. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {cal:Bool} (M:Model cal)

def fieldBudget (t:ℝ):=4*∑' j:MaxwellMode,Band.amplitude M t j.2^2

theorem fieldBudget_nn (t:ℝ):0≤fieldBudget M t:=
  mul_nonneg (by norm_num) (tsum_nonneg fun _=>sq_nonneg _)

theorem raised_smaller (t r:ℝ) (h:radius M t≤radius M r) (z:Spatial) (k:NonzeroMode):
    Band.amplitude M (liftRadius M r z) k^2≤Band.amplitude M t k^2:=by
  rw [amplitude_sq,amplitude_sq,height]
  have a:=M.cellSize_pos
  have l:=h.trans (le_add_of_nonneg_right (norm_nonneg z))
  gcongr

theorem variance (t r:ℝ) (h:radius M t≤radius M r) (z x:Spatial):
    ‖lineVector M (liftRadius M r z) (segment M x z) 0‖^2≤fieldBudget M t*‖z‖^2:=by
  have a:Summable (fun j:MaxwellMode=>Band.amplitude M t j.2^2):=by
    apply (summable_prod_of_nonneg (fun _=>sq_nonneg _)).mpr
    exact ⟨fun _=>amplitude_sum M t,summable_of_finite_support (Set.toFinite _)⟩
  let v:=lineVector M (liftRadius M r z) (segment M x z) 0
  rw [←(coord_sq unitBasis v).tsum_eq]
  refine ((coord_sq unitBasis v).summable.tsum_le_tsum
    (g:=fun j:MaxwellMode=>Band.amplitude M t j.2^2*(‖z‖*2)^2) ?_ (a.mul_right _)).trans_eq ?_
  · intro j
    rw [unit_coord]
    apply (line_bound M _ _ _ j).trans
    simp only [segment,displacement]
    exact mul_le_mul_of_nonneg_right (raised_smaller M _ _ h _ _) (sq_nonneg _)
  rw [tsum_mul_right,fieldBudget]
  ring

theorem lower_radius (K:Set ℝ) (a:IsCompact K) (h:K⊆interval):
    ∃ t:ℝ,∀ r∈K,radius M t≤radius M r:=by
  rcases K.eq_empty_or_nonempty with f|f
  · exact ⟨1,by simp [f]⟩
  obtain ⟨t,u,g⟩:=a.exists_isMinOn f continuousOn_id
  refine ⟨t,fun r hr=>?_⟩
  rw [radius,radius,if_pos (h u).1,if_pos (h hr).1,Model.width,Model.width,
    abs_of_pos (h u).1,abs_of_pos (h hr).1]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (h u).1.le (g hr) M.E.hg.le) M.ha.le

end UV.WilsonForm.FlightVacuum
