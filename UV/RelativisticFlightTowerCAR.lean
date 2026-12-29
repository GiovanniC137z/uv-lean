import UV.ThermalPairSmearedCAR

/-! The canonical relations used for both polarizations, on an arbitrary complex Hilbert space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.ThermalPair.Smeared ContinuousLinearMap
namespace Model.Tower.Sea
variable {J H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure CAR [DecidableEq J] (A:J→H→L[ℂ]H) : Prop where
  mixed:MixedCAR A
  skew:∀ i j,A i*A j+A j*A i=0

variable [DecidableEq J] {A:J→H→L[ℂ]H} (a:CAR A)
def swapOp (d:Bool) (B:H→L[ℂ]H):=if d then star B else B

theorem swap_twice (d:Bool) (B:H→L[ℂ]H):swapOp d (swapOp d B)=B:=by
  cases d <;> simp [swapOp]

include a

theorem CAR.right (i j:J):A i*star (A j)+star (A j)*A i =
    if i=j then 1 else 0:=by
  rw [add_comm,a.mixed]
  by_cases h:i=j
  · subst j;rfl
  rw [if_neg h,if_neg (Ne.symm h)]

theorem CAR.both (i j:J):star (A i)*star (A j)+star (A j)*star (A i)=0:=by
  simpa only [star_add,star_mul,star_zero] using congrArg star (a.skew j i)

theorem CAR.switched (d:J→Bool):CAR (fun i=>swapOp (d i) (A i)):=by
  have m (i j:J): star (A i)*A j+A j*star (A i)=if i=j then 1 else 0:=a.mixed i j
  constructor
  · intro i j
    dsimp only
    by_cases e:i=j
    · subst j
      cases d i <;> simp [swapOp,m,a.right]
    cases d i <;> cases d j <;> simp [swapOp,a.skew,a.both,m,a.right,e]
  intro i j
  by_cases e:i=j
  · subst j
    cases d i <;> simp [swapOp,a.skew,a.both]
  cases d i <;> cases d j <;> simp [swapOp,a.skew,a.both,m,a.right,e]

theorem CAR.off (i j:J) (h:i≠j) (v:H):A i (star (A j) v) = -star (A j) (A i v):=by
  have b:=a.right i j
  rw [if_neg h] at b
  exact eq_neg_of_add_eq_zero_left (congrArg (fun f:H→L[ℂ]H=>f v) b)

theorem CAR.flip (i j:J) (v:H):A i (A j v) = -A j (A i v):=by
  exact eq_neg_of_add_eq_zero_left (congrArg (fun f:H→L[ℂ]H=>f v) (a.skew i j))

theorem CAR.sq (i:J) (v:H):A i (A i v)=0:=by
  have h:=a.flip i i v
  have b:(2:ℂ) • A i (A i v)=0:=by rw [two_smul];exact (add_eq_zero_iff_eq_neg.mpr h)
  exact (smul_eq_zero.mp b).resolve_left (by norm_num)

end Model.Tower.Sea
end UV.OpticalMoment
