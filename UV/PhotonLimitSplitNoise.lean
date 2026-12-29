import UV.PhotonLimitSplitBank
import UV.ZeroKuboVacCharacteristic

/-! Linear excitation of the three independent finite panels. All entries of a closed word see the same realization of each panel. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Join

def emit (n:ℕ) (v:Deck) (x:Triple):ℝ:=
  SlabPhoton.cylinder (trunc n) (coord v hub) x.1+
    SlabPhoton.cylinder (trunc n) (coord v lhs) x.2.1+
    SlabPhoton.cylinder (trunc n) (coord v rhs) x.2.2

theorem emit_m (n:ℕ) (v:Deck):Measurable (emit n v):=by
  unfold emit SlabPhoton.cylinder
  fun_prop

theorem emit_add (n:ℕ) (v w:Deck) (x:Triple):emit n (v+w) x=emit n v x+emit n w x:=by
  simp only [emit,SlabPhoton.cylinder,coord,hub,lhs,rhs,Pi.add_apply,Prod.fst_add,Prod.snd_add,
    inner_add_right,add_mul,Finset.sum_add_distrib]
  ring

theorem emit_smul (n:ℕ) (r:ℝ) (v:Deck) (x:Triple):emit n (r • v) x=r*emit n v x:=by
  simp only [emit,SlabPhoton.cylinder,coord,hub,lhs,rhs,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,
    real_inner_smul_right,mul_assoc,←Finset.mul_sum,mul_add]

theorem char_plus (x y:ℝ):character (x+y)=character x * character y:=by
  rw [character,character,character,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem emit_char (n:ℕ) (v:Deck):
    (∫ x,character (emit n v x) ∂noise)=
      ((exp (-(SlabPhoton.cost (trunc n) (coord v hub)+
      SlabPhoton.cost (trunc n) (coord v lhs)+SlabPhoton.cost (trunc n) (coord v rhs))/2):ℝ):ℂ):=by
  have e (u:Sample):(∫ x,character (SlabPhoton.cylinder (trunc n) u x) ∂white Key)=
      Complex.exp ((-SlabPhoton.cost (trunc n) u /2:ℝ):ℂ):=by
    simpa only [one_pow,one_mul] using white_cylinder (trunc n) u 1
  simp only [emit,add_assoc,char_plus]
  let F:=fun (f:Pack→Signal) (x:Sample)=>character (SlabPhoton.cylinder (trunc n) (coord v f) x)
  rw [noise,integral_prod_mul (F hub) (fun x:Sample × Sample=>F lhs x.1*F rhs x.2),
    integral_prod_mul (F lhs) (F rhs)]
  dsimp only [F]
  rw [e,e,e,←Complex.exp_add,←Complex.exp_add,
    Complex.ofReal_exp]
  congr 1
  push_cast
  ring

end Join
end UV.PhotonLimit
