import UV.RelativisticFlightComponents
import UV.RelativisticFlightGeometric

/-! All finite even moments of the completed compensated complex current from one-event estimates. The selected reflection acts on all the phases as well as the displacement. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {A:Type} [MeasurableSpace A] [Zero A]
variable (ρ:ℕ→Measure A) [∀ s,IsFiniteMeasure (ρ s)]
variable {f:A→A} {g:A→ℝ}
open Finset
variable {C d:ℝ}

variable {v:Slot→Stream A→ℂ}

structure Symmetric (ρ:ℕ→Measure A) [∀ s,IsFiniteMeasure (ρ s)] (v:Slot→Stream A→ℂ)
    (f:A→A):Prop where
  preserve:∀ s,MeasurePreserving f (ρ s) (ρ s)
  fixed:f 0=0
  measurable:∀ i,Measurable (v i)
  odd:OddAt (swapAt f) v

theorem shell_convergence {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {a:Slot→Stream A→E} (mp:∀ s,MeasurePreserving f (ρ s) (ρ s)) (z:f 0=0)
    (m:∀ i,Measurable (a i)) (h:OddAt (swapAt f) a)
    (b:∀ j w,‖a j w‖^2≤g (mark j w)) (gm:Measurable g)
    (cp:0≤C) (c:∀ s,(∫⁻ x,ENNReal.ofReal (g x) ∂ρ (s+1))≤ENNReal.ofReal (C/4^s)):
    ∀ᵐ w ∂process ρ,Summable fun s=>segment a s w:=
  geometric_ae (segment_m m) cp fun s=>(shell_second ρ mp z m h b gm _).trans (c s)

theorem all_moments (r:Symmetric ρ v f) (u:∀ᵐ w ∂process ρ,Summable fun s=>segment v s w)
    (d1:1≤d) (a:∀ j w,‖v j w‖≤d) (b:∀ j w,‖v j w‖^2≤g (mark j w))
    (gm:Measurable g) (gp:∀ x,0≤g x) (gi:Integrable g (Measure.sum ρ))
    (cp:0≤C) (cd:C≤d^2) (B:(∫ x,g x ∂Measure.sum ρ)≤C)
    {n:ℕ} (hn:0<n):
    (∫⁻ w,‖packet v w‖ₑ^(2*n) ∂process ρ)≤ENNReal.ofReal (pairPrice n d C):=by
  have a1:∀ s,Integrable g (ρ s):=fun s=>gi.mono_measure (Measure.le_sum _ _)
  have a2:=hasSum_integral_measure gi
  simp_rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _)]
  refine packet_bound (F:=fun z:ℂ=>ENNReal.ofReal (‖z‖^(2*n))) r.measurable
    (ENNReal.continuous_ofReal.comp (continuous_norm.pow _)) u (fun D=>batch_complex ρ r.preserve r.fixed r.measurable
      r.odd d1 a b gm gp a1 cp cd D ?_ hn)
  rw [←a2.tsum_eq] at B
  exact (a2.summable.sum_le_tsum _ fun _ _=>integral_nonneg gp).trans B


end UV.Flight
