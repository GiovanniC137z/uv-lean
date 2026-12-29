import UV.OpticalEndpointFormBareBlock
import UV.OpticalEndpointFormChargeState

/-! A pair component means nonzero overlap with a genuine scalar test at some two-fermion, net-zero occupation and some photon configuration. Absence forces convergence to zero even in the interacting form norm. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder Decay
variable {cal:Bool} (M:Model cal) (d:Chart) (j:ℤ) (e:ℝ) {n:ℕ}
variable (s:M.E.detPower<2) {u:SpinFrame n} (h:unitFrame u)
variable {g t μ:ℝ}
  (r:Relative (entrance d n) (diag M d j e n) (hop M d e s h 1) t)
  (l:|g|<window (β d j) (threshold M) t)
  (c:Closed (entrance d n) (fieldQ M d j e s h g t))
  (f:Bottom (entrance d n) (fieldQ M d j e s h g t) μ)

def HasPair (v:Chart.Space (Hilbert (fibres n))):Prop:=
  ∃ i:fibres n,doublet i.1 ∧ ∃ x:C ℂ,⟪entrance d n (place i x),v⟫≠0

theorem no_pair {v:Chart.Space (Hilbert (fibres n))} (z:¬HasPair d v) (x:C (Occupied n)):
    ⟪entrance d n (pairs n x),v⟫=0:=by
  obtain ⟨F,hF⟩:=occupied_set x
  rw [resolve_test x F hF,map_sum,map_sum,sum_inner]
  refine Finset.sum_eq_zero fun i _=>?_
  by_cases b:doublet i.1
  · have a:pairs n (place i (piece i x))=place i (piece i x):=
      single_kept (sector doublet) b _
    rw [a]
    exact Classical.byContradiction fun k=>z ⟨i,b,piece i x,k⟩
  have a:pairs n (place i (piece i x))=0:=single_lost (sector doublet) b _
  rw [a,map_zero,inner_zero_left]

include r l
theorem pair_zero {y:c.Y} (z:¬HasPair d (c.j y)) {x:ℕ→C (Occupied n)}
    (w:Tendsto (fun i=>c.z (x i)) atTop (𝓝 y)):
    Tendsto (fun i=>c.z (pairs n (x i))) atTop (𝓝 0):=by
  have a:=ground_trial M d j e s h r l
  obtain ⟨v,b,k⟩:=project_limit c (diagonal_p M d j e n) (rel M d j e s h r l)
    (pairs n) (keep_twice _) (projected_inner d _) (sector_diag M d j e within_pair) w
  have q:v=0:=by
    apply c.one a
    rw [map_zero]
    apply ext_inner_left ℂ
    intro u'
    rw [inner_zero_right]
    exact a.total.induction_on (p:=fun t=>⟪t,c.j v⟫=0) u'
      (isClosed_eq (by fun_prop) continuous_const) (fun j=>(k j).trans (no_pair d z j))
  exact q ▸ b

end Lowest

end UV.WilsonForm
