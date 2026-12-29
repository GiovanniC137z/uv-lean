import UV.RelativisticFlightPassage
import UV.RelativisticFlightSelection

/-! The second moment of a shell uses each jump once, even with random observation times or phases. -/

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
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]
variable {f:A→A} {g:A→ℝ}
open Finset

theorem shell_second {v:Slot→Stream A→E} (mp:∀ s,MeasurePreserving f (ρ s) (ρ s))
    (z:f 0=0) (m:∀ i,Measurable (v i)) (h:OddAt (swapAt f) v)
    (b:∀ j w,‖v j w‖^2≤g (mark j w)) (gm:Measurable g) (s:ℕ):
    (∫⁻ w,ENNReal.ofReal (‖segment v s w‖^2) ∂process ρ)≤∫⁻ x,ENNReal.ofReal (g x) ∂ρ s:=by
  have e:batch v {s}=segment v s:=by funext w;simp [batch]
  rw [←e,←shell_mass ρ s gm.ennreal_ofReal]
  refine slots_bound _ m (F:=fun x=>ENNReal.ofReal (‖x‖^2)) (by fun_prop) (fun n=>?_)
  rw [signed_variance (swapAt_mp ρ mp z) (select_m m) (select_odd h)]
  exact lintegral_mono fun w=>by simpa only [sum_singleton] using select_sum (D:={s}) (n:=n) b w

theorem batch_cosh {v:Slot→Stream A→ℝ} (mp:∀ s,MeasurePreserving f (ρ s) (ρ s))
    (z:f 0=0) (m:∀ i,Measurable (v i)) (h:OddAt (swapAt f) v)
    (a:∀ j w,|v j w|≤1) (b:∀ j w,(v j w)^2≤g (mark j w))
    (gm:Measurable g) (gp:∀ x,0≤g x) (gi:∀ s,Integrable g (ρ s)) (D:Finset ℕ):
    (∫⁻ w,ENNReal.ofReal (cosh (batch v D w)) ∂process ρ)≤
    ENNReal.ofReal (exp (∑ s∈D,∫ x,g x ∂ρ s)):=by
  have q:∀ s,Integrable (fun x=>1+g x) (ρ s):=fun s=>(integrable_const _).add (gi s)
  have F:=family ρ D (measurable_const.add gm) q
  have p:∀ w:Stream A,0≤∏ s∈D,Config.tensor (fun a=>1+g a) (w s):=
    fun w=>prod_nonneg fun s _=>prod_nonneg fun i _=>add_nonneg zero_le_one (gp _)
  have e:(∫ w,∏ s∈D,Config.tensor (fun a=>1+g a) (w s) ∂process ρ)=
      exp (∑ s∈D,∫ x,g x ∂ρ s):=by
    rw [F.2,Real.exp_sum]
    refine prod_congr rfl fun s _=>?_
    rw [tensor_real _ (measurable_const.add gm) (q s)]
    simp
  rw [←e,ofReal_integral_eq_lintegral_ofReal F.1 (.of_forall p)]
  refine slots_bound _ m (F:=fun x=>ENNReal.ofReal (cosh x))
    (cosh_meas measurable_id).ennreal_ofReal fun n=>?_
  rw [signed_cosh (swapAt_mp ρ mp z) (select_m m) (select_odd h)]
  exact lintegral_mono (select_prod a gp b)


end UV.Flight
