import UV.CriticalWilsonFubini

/-! Compact real charge intervals and ordinary differentiation of the full integral. The derivative is taken after the Maxwell average but is absolutely integrable already on the product. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)
variable (G:Ground)
local notation "μ" => commonGaussian 4
local notation "ν" => (volume:Measure DepthPoint)
variable {J:Sample→ℂ} (h:Insert J)

def LocalBound (n:ℕ):Prop:=∀ K:ℝ,0≤K→∃ z:ℝ,-1<z ∧ B.Major v w G n z (window K 0)

theorem local_of_global {n:ℕ} {z:ℝ} (p:-1<z)
    (a:B.Major v w G n z (fun _=>univ)):B.LocalBound v w G n:=by
  intro K _
  exact ⟨z,p,fun N=>by
    obtain ⟨D,d,u⟩:=a N
    exact ⟨D,d,fun j y t e _=>u j y t e (mem_univ _)⟩⟩

theorem inside (t:DepthPoint) {e x:ℝ} (h: x∈Metric.ball e 1):
    x∈window (|e| +1) 0 t:=by
  change |x|≤_
  rw [rpow_zero,mul_one]
  rw [Metric.mem_ball,Real.dist_eq] at h
  linarith only [h,abs_sub_abs_le_abs_sub x e]

variable {n:ℕ} (b:B.LocalBound v w G n)
include b h
theorem actual (e:ℝ):B.Absolute v w G J n e:=by
  obtain ⟨z,p,a⟩:=b (|e| +1) (by positivity)
  exact B.absolute v w G h a p (fun t=>inside t (Metric.mem_ball_self zero_lt_one))

theorem control_ball (e:ℝ):
    ∃ g:DepthPoint→ℝ, Integrable g ν ∧ ∀ t x, x∈Metric.ball e 1 →
      ‖iteratedDeriv n (B.radial v w G J t) x‖ ≤ g t:=by
  obtain ⟨z,p,a⟩:=b (|e| +1) (by positivity)
  obtain ⟨C,_,f⟩:=a (amount J)
  exact ⟨_,(radial_integrable p).const_mul C,fun t x hx=>
    (B.radial_norm v w G h n t x).trans (f h le_rfl t x (inside t hx))⟩

theorem continuous_order:Continuous (B.derivative v w G J n):=by
  rw [continuous_iff_continuousAt]
  intro e
  obtain ⟨g,i,f⟩:=B.control_ball v w G h b e
  apply continuousAt_of_dominated (F:=fun x t=>iteratedDeriv n (B.radial v w G J t) x)
    (bound:=g) (.of_forall fun x=>(B.radial_meas v w G h n x).aestronglyMeasurable) _ i
  · exact .of_forall fun t=>(diff_at_order (B.radial_smooth v w G h t) n e).continuousAt
  filter_upwards [Metric.ball_mem_nhds e zero_lt_one] with x hx
  exact .of_forall fun t=>f t x hx

theorem next_order (c:B.LocalBound v w G (n+1)) (e:ℝ):
    HasDerivAt (B.derivative v w G J n) (B.derivative v w G J (n+1) e) e:=by
  obtain ⟨g,i,f⟩:=B.control_ball v w G h c e
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀:=e)
    (F:=fun x t=>iteratedDeriv n (B.radial v w G J t) x)
    (F':=fun x t=>iteratedDeriv (n+1) (B.radial v w G J t) x) (bound:=g)
    zero_lt_one (.of_forall fun x=>(B.radial_meas v w G h n x).aestronglyMeasurable)
    (B.actual v w G h b e).2.1 (B.radial_meas v w G h _ _).aestronglyMeasurable
    (.of_forall f) i (.of_forall fun t x _=>by
      dsimp only
      rw [iteratedDeriv_succ]
      exact (diff_at_order (B.radial_smooth v w G h t) n x).hasDerivAt)).2

end Chords
end UV.CriticalWilson
