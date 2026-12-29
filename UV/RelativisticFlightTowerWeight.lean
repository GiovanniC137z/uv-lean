import UV.RelativisticFlightTowerCollar

/-! An absolutely summable scale on all collar eigenlevels, including both signs of angular momentum and both spin entries. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Collar
variable (C:Collar)

def scale (q:Level):=1+C.level q
theorem one_scale (q:Level):1≤C.scale q:=le_add_of_nonneg_right (C.nn q)
theorem scale_pos (q:Level):0<C.scale q:=zero_lt_one.trans_le (C.one_scale q)

theorem compare_scale (j:ℤ) (n:ℕ):
    (1+(j:ℝ)^2)*((n:ℝ)+1)^2 ≤ (1+C.ground)^2*C.scale (j,n)^2:=by
  have h:=C.compare j n
  have h₁:=C.nn (j,n)
  have h₂:=C.base
  have b:((n:ℝ)+1)^2≤π^2*((n:ℝ)+1)^2:=
    le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith [Real.pi_gt_three]))
  rw [←mul_pow, sq ((1+C.ground)*C.scale (j,n))]
  apply mul_le_mul _ _ (sq_nonneg _) (mul_nonneg (by positivity) (C.scale_pos _).le)
  all_goals unfold scale; nlinarith [sq_nonneg (j:ℝ),sq_nonneg ((n:ℝ)+1)]

theorem internal_sum:Summable (fun q:Level=>1/C.scale q^2):=by
  have z:Summable (fun j:ℤ=>1/(1+(j:ℝ)^2)):=by
    have m:Summable (fun j:ℤ=>if j=0 then (1:ℝ) else 0):=(hasSum_ite_eq 0 1).summable
    apply (m.add (Real.summable_one_div_int_pow.mpr (by decide:1<(2:ℕ)))).of_nonneg_of_le
      (fun j=>by positivity)
    intro j
    by_cases a:j=0
    · simp [a]
    simp only [a,if_false,zero_add]
    exact one_div_le_one_div_of_le (sq_pos_of_ne_zero (by exact_mod_cast a))
      (le_add_of_nonneg_left zero_le_one)
  have u:Summable (fun n:ℕ=>1/((n:ℝ)+1)^2):=by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide:1<(2:ℕ)))
  refine ((z.mul_of_nonneg u (fun j=>by simp only [Pi.zero_apply];positivity)
    (fun i=>by simp only [Pi.zero_apply];positivity)).mul_left ((1+C.ground)^2)).of_nonneg_of_le
      (fun _=>by positivity) ?_
  rintro ⟨j,n⟩
  have p:=C.scale_pos (j,n)
  dsimp only
  rw [div_mul_div_comm,one_mul,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact C.compare_scale j n

def w (i:State):=1/C.scale i.1^2
theorem w_pos (i:State):0<C.w i:=one_div_pos.mpr (sq_pos_of_pos (C.scale_pos _))
theorem w_small (i:State):C.w i≤1:=
  one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (C.one_scale _)) |>.trans_eq (one_div_one)
theorem finite:Summable C.w:=by
  have s:=C.internal_sum.mul_of_nonneg (hasSum_fintype (fun _:Fin 2=>(1:ℝ))).summable
    (fun i=>by simp only [Pi.zero_apply];positivity) (fun _=>zero_le_one)
  simpa only [mul_one] using s

end Collar
end Tower
end Model
end UV.OpticalMoment
