import UV.OpticalEndpointFormPairProjection

/-! Strict lowering below the bare radial threshold forces a pair in every ground vector. In particular the pair conclusion cannot come from the positivity of the diagonal form alone. -/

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

include r l f

theorem visible {y:c.Y} (m:Minimal c μ y) (unit:‖c.j y‖=1)
    {x:ℕ→C (Occupied n)} (w:Tendsto (fun i=>c.z (x i)) atTop (𝓝 y)):
    ¬Tendsto (fun i=>c.z (blank n (x i))) atTop (𝓝 0):=by
  intro z
  have k:=(c.j.continuous.tendsto _).comp w
  have t':=(c.j.continuous.tendsto _).comp z
  have b:(μ+threshold M/2)*‖c.j y‖^2≤‖y‖^2+threshold M*‖c.j 0‖^2:=by
    refine le_of_tendsto_of_tendsto ((k.norm.pow 2).const_mul _)
      ((w.norm.pow 2).add ((t'.norm.pow 2).const_mul _)) (.of_forall fun i=>?_)
    have e':‖entrance d n (blank n (x i))‖=‖probe d n (x i)‖:=slot_norm d _ _
    simp only [Function.comp_apply,c.test,e']
    exact compact_control M d j e s h r l c f (x i)
  unfold Minimal at m
  rw [map_zero,norm_zero,m,unit,one_pow,mul_one,mul_one] at b
  linarith only [b,positive_threshold M]

theorem lowered (strict:μ<β d j+t) {y:c.Y} (m:Minimal c μ y) (unit:‖c.j y‖=1):
    HasPair d (c.j y):=by
  by_contra z
  have a:=ground_trial M d j e s h r l
  obtain ⟨x,w,_⟩:=near c a y
  have b:=pair_zero M d j e s h r l c z w
  obtain ⟨J,K⟩:=blank_reduces M d j e (n:=n)
  obtain ⟨v,k,_⟩:=project_limit c (diagonal_p M d j e n) (rel M d j e s h r l)
    (blank n) blank_repeats J K w
  have t₀ i:⟪entrance d n (blank n (x i)),entrance d n (x i)⟫=
      ⟪entrance d n (blank n (x i)),entrance d n (blank n (x i))⟫:=by
    have o:=J (blank n (x i)) (x i)
    rw [blank_repeats] at o
    exact o
  have q:=eliminate c a f m strict w k b t₀ (fun i=>blank_lower M d j e s h g t (x i))
  exact visible M d j e s h r l c f m unit w (q ▸ k)

end Lowest

end UV.WilsonForm
