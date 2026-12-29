import UV.OpticalEndpointFormGap
import UV.OpticalEndpointFormEigen

/-! Remove the positive shift in the exponential by Fatou. The radial probability density already includes the chart factor f. -/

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

variable {L:ℝ→ℝ} {B J E c₀:ℝ}
include p h
theorem exponential_bill [CompleteSpace S] (q:Fibre b) (a:Floor π₀ n b L)
    (t:0≤c₀) (nn:0≤B)
    (near:Tendsto (fun r=>(L r-E)*r^8) (𝓝[>] (0:ℝ)) (𝓝 J)) (z:9*c₀^2<J)
    (floor:∀ r∈interval,-B≤(L r-E)*r^8)
    {u:Chart.Space S} (eig:c.graph s u (E • u)):
    ∃ θ:ℝ,0<θ ∧ bill (signal c₀ 0 θ) u<⊤:=by
  obtain ⟨θ,D,w,l⟩:=lower_bound t nn near z floor
  let ε:=fun k:ℕ=>1/((k:ℝ)+1)
  have ep:∀ k,0<ε k:=fun k=>by unfold ε;positivity
  have m:∀ k,bill (signal c₀ (ε k) θ) u≤ENNReal.ofReal (D*‖u‖^2):=by
    intro k
    exact eigen_bill p h c _ q a (fun r _=>by unfold signal;positivity)
      (l _ (ep k)) (signal_m ..) eig
  have r (x:ℝ) (hx:x∈interval):Tendsto (fun k=>signal c₀ (ε k) θ x)
      atTop (𝓝 (signal c₀ 0 θ x)):=by
    have f:ContinuousAt (fun y=>signal c₀ y θ x) 0:=by
      have a:=hx.1
      unfold signal ag
      fun_prop (disch:=positivity)
    exact f.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨θ,w,(bill_fatou (fun _=>signal_m ..) tendsto_const_nhds r tendsto_const_nhds m).trans_lt
    ENNReal.ofReal_lt_top⟩

end Decay

end UV.WilsonForm
