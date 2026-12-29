import UV.OpticalEndpointFormBoundState
import UV.OpticalEndpointFormLehmann

/-! Attainment and isolation in the full interacting Hamiltonian. Arbitrary finite occupation tests approximate the extremal form vectors in the form norm. -/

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

include r l
theorem ground_trial:Trial (entrance d n) (fieldQ M d j e s h g t):=
  trial M d j e s h (rel M d j e s h r l)

theorem ground_bottom:∃ μ:ℝ, Bottom (entrance d n) (fieldQ M d j e s h g t) μ:=by
  have a:=ground_trial M d j e s h r l
  obtain ⟨x,w⟩:=normalized d
  have u: ‖entrance d n (place (vac n) x)‖=1:=(slot_norm d (vac n) x).trans w
  exact ⟨_,(bottom ⟨a.swap,a.add,a.scale⟩ a.faithful ⟨_,u⟩
    (μ:=1) (fun y=>by rw [one_mul];exact a.lower y)).2⟩

include f
theorem compact_control (x:C (Occupied n)):
    (μ+threshold M/2)*‖entrance d n x‖^2≤‖c.z x‖^2+threshold M*‖probe d n x‖^2:=by
  rw [c.square]
  exact (mul_le_mul_of_nonneg_right (add_le_add (upper M d j e s h f) le_rfl)
    (sq_nonneg _)).trans (escape_floor M d j e s h r l x)

theorem compact_states:Tight c μ:=
  trapped c (ground_trial M d j e s h r l) f (probe d n)
    (compact_control M d j e s h r l c f) (half_pos (positive_threshold M))
    (compact_probe M d j e s h r l c)

theorem isolation:Isolated c μ ∧
    ∃ y:c.Y,‖c.j y‖=1 ∧ Minimal c μ y ∧ c.graph t (c.j y) ((μ-t) • c.j y):=by
  have a:=ground_trial M d j e s h r l
  have b:=compact_states M d j e s h r l c f
  obtain ⟨y,w,p⟩:=attain c b f
  exact ⟨isolated c a f b,y,w,p,ground_graph c a f t p⟩

end Lowest

end UV.WilsonForm
