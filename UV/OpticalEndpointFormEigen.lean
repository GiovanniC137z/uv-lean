import UV.OpticalEndpointFormPenalty
import UV.OpticalEndpointFormResidual

/-! Weighted eigenvector estimate in the full form domain. The approximation depends on the eigenvector only, and every fixed multiplier is removed before its regularization parameter tends to zero. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Decay
open Band
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S} {n b:Form V} {d:Chart} {s:ℝ}
variable (p:Regular π₀ n) (h:Relative (d.lift π₀) (d.diagonal π₀ n) (d.potential b) s)
  (c:Closed (d.lift π₀) (shifted (d.lift π₀) (d.diagonal π₀ n) (d.potential b) s))

variable (W:Weight) {L Z:ℝ→ℝ} {E D:ℝ} (q:Fibre b) (a:Floor π₀ n b L)
    (g:∀ r∈interval,0≤Z r) (f:∀ r∈interval,Z r≤price W L E D r)
include p a g f q

theorem error_bill (x:C V):
    bill Z (d.lift π₀ x)≤ENNReal.ofReal (error c E x (W.applyTo (W.applyTo x))+
      D*‖d.lift π₀ x‖^2):=by
  rw [error,c.law,shifted,Complex.add_re,Complex.add_re,Complex.re_ofReal_mul,W.cross]
  apply (penalty_bill W a p.fibre q g f x).trans_eq
  congr 1
  ring

variable [CompleteSpace S]
include h
theorem eigen_bill (m:Measurable Z) {u:Chart.Space S} (eig:c.graph s u (E • u)):
    bill Z u≤ENNReal.ofReal (D*‖u‖^2):=by
  obtain ⟨y,rfl,v⟩:=(c.graph_eq s _ _).mp eig
  obtain ⟨t,ht,j⟩:=mem_closure_iff_seq_limit.mp (c.dense y)
  choose x k using ht
  have z:Tendsto (fun i=>c.z (x i)) atTop (𝓝 y):=by simp_rw [k];exact j
  have r:Tendsto (fun i=>d.lift π₀ (x i)) atTop (𝓝 (c.j y)):=by
    simpa only [Function.comp_def,c.test] using (c.j.continuous.tendsto y).comp z
  have l:=(err_zero p h c y E W v z).add ((r.norm.pow 2).const_mul D)
  rw [zero_add] at l
  exact bill_fatou (fun _=>m) r (fun _ _=>tendsto_const_nhds) l
    (fun i=>error_bill p c W q a g f (x i))

end Decay

end UV.WilsonForm
