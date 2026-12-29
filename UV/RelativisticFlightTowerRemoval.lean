import UV.RelativisticFlightTowerSeed
import UV.RelativisticFlightTowerField

/-! The annihilation row of a fixed occupation coefficient is square summable over any injective family of labels. Both complex conventions are retained. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.ThermalPair.Smeared ContinuousLinearMap UV.ThermalPair.Occupation
namespace Model.Tower.Sea
local notation "sg" => UV.ThermalPair.Occupation.sign
variable {J:Type} [LinearOrder J]

theorem flip_injective (s:Finset J):
    Function.Injective (fun i:J=>(toggle i s,())):=by
  intro i j h
  by_contra b
  have e:toggle i s=toggle j s:=congrArg Prod.fst h
  have m:=mem_toggle_same i s
  rw [e,mem_toggle_other (Ne.symm b)] at m
  exact (iff_not_self m)

theorem low_norm (v:F J) (s:Finset J) (i:J):
    ‖lower i v (s,())‖≤‖v (toggle i s,())‖:=by
  rw [lower,annihilator_apply,norm_mul]
  by_cases h:i∈s
  · simp [h]
  simp [h,UV.ThermalPair.Occupation.sign]

def orient (d:Bool) (x:ℂ):=if d then conj x else x
theorem orient_norm (d:Bool) (x:ℂ):‖orient d x‖=‖x‖:=by cases d <;> simp [orient]

theorem reduction {I:Type} (p:I→J) (e:Function.Injective p) (v:F J) (s:Finset J)
    (c:I→ℂ) (b:∀ i,‖c i‖≤‖lower (p i) v (s,())‖):Memℓp c 2:=by
  apply (memℓp_gen_iff (p:=2) (by norm_num)).mpr
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  refine ((square v).summable.comp_injective ((flip_injective s).comp e)).of_nonneg_of_le
    (fun _=>sq_nonneg _) fun i=>?_
  exact pow_le_pow_left₀ (norm_nonneg _) ((b i).trans (low_norm ..)) 2

theorem coefficient {I:Type} {f:I→F J} {a:F J} (h:HasSum f a) (s:Finset J):
    HasSum (fun i=>f i (s,())) (a (s,())):=by
  have g:=h.mapL (innerSL ℂ (lp.single 2 (s,()) 1:F J))
  simpa [lp.inner_single_left,RCLike.inner_apply] using g

end Model.Tower.Sea
end UV.OpticalMoment
