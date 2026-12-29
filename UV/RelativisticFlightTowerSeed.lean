import UV.RelativisticFlightTowerCAR

/-! Empty occupation and its elementary variations in the onsite torus representation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.ThermalPair.Smeared ContinuousLinearMap UV.ThermalPair.Occupation
namespace Model.Tower.Sea
local notation "sg" => UV.ThermalPair.Occupation.sign
variable {J:Type} [LinearOrder J]

abbrev F (J:Type):=Fock J Unit
def seed (J:Type) [LinearOrder J]:F J:=lp.single 2 (∅,()) 1
abbrev lower (i:J):F J→L[ℂ]F J:=annihilator i

theorem ordinary:CAR (lower (J:=J)):=⟨occupation_mixed,occupation_anticommutes⟩

theorem norm_seed:‖seed J‖=1:=by rw [seed,lp.norm_single (by norm_num),norm_one]

theorem read_seed (v:F J):⟪seed J,v⟫=v (∅,()):=by
  rw [seed,lp.inner_single_left]
  simp [RCLike.inner_apply]

theorem empty_seed (i:J):lower i (seed J)=0:=by
  ext ⟨s,a⟩
  have h:i∉s→toggle i s≠∅:=by
    intro j c
    have g:= (mem_toggle_same i s).mpr j
    simp [c] at g
  rw [lower,annihilator_apply]
  by_cases a:i∈s
  · simp [a]
  simp [a,h a,seed]

theorem recover (v:F J) (i:J) (s:Finset J) (h:i∉s):
    v (insert i s,())=sg i s*lower i v (s,()):=by
  rw [lower,annihilator_apply,if_neg h,toggle,if_neg h,←mul_assoc,
    UV.ThermalPair.Occupation.sign_mul_self,one_mul]

theorem only_empty (v:F J) (h:∀ i,lower i v=0):v=v (∅,()) • seed J:=by
  ext ⟨s,a⟩
  cases a
  induction s using Finset.induction_on with
  | empty=>simp [seed]
  | @insert i s y _=>rw [recover v i s y,h];simp [seed]

theorem one (i:J):star (lower i) (seed J)=lp.single 2 ({i},()) 1:=by
  ext ⟨s,a⟩
  rw [star_eq_adjoint,lower,occupation_adjoint,creator_apply]
  by_cases h:s={i}
  · subst s;simp [seed,toggle,UV.ThermalPair.Occupation.sign,parity,show ({i}:Finset J).filter (fun x=>x < i)=∅ by ext t; simp; aesop]
  have f:toggle i s≠∅:=by
    intro y
    have g:=congrArg (toggle i) y
    simp [toggle_self,show toggle i ∅={i} by simp [toggle]] at g
    exact h g
  simp [h,f,seed]

end Model.Tower.Sea
end UV.OpticalMoment
