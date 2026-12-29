import UV.ZeroKuboComparison

/-! A discrete supporting line estimate bounds a change in the center of a second difference. It uses no smoothness or dimension-dependent constant. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Source
variable {n:ℕ} {V:Cube n→ℝ} {δ:ℝ}

theorem discrete (f:ℕ→ℝ) (q:ℝ) (h:∀ j,f (j+2)+f j-2*f (j+1)≥ -2*q) (N:ℕ):
    (N:ℝ)*(f 1-f 0) ≤ f N-f 0+N*((N:ℝ)-1)*q:=by
  have g (j:ℕ):f 1-f 0≤f (j+1)-f j+2*j*q:=by
    induction j with
    | zero=>simp
    | succ j t=>push_cast;linarith only [h j,t]
  induction N with
  | zero=>simp
  | succ j t=>
    push_cast
    linarith only [t,g j]

def diff (V:Cube n→ℝ) (x a:Cube n):=V (x+a)+V (x-a)-2*V x
theorem diff_step (h:Curvature V δ) (x a b:Cube n):
    -2*(δ*quad b)≤diff V x (a+b)+diff V x (a-b)-2*diff V x a:=by
  have p : -((δ*quad b)) ≤ V (x+a+b)+V (x+a-b)-2*V (x+a) := (abs_le.mp (h (x+a) b)).1
  have m : -((δ*quad b)) ≤ V (x-a+b)+V (x-a-b)-2*V (x-a) := (abs_le.mp (h (x-a) b)).1
  rw [diff,diff,diff,←add_assoc,show x-(a+b)=x-a-b by abel,
    show x+(a-b)=x+a-b by abel,show x-(a-b)=x-a+b by abel]
  linarith only [p,m]

theorem extrapolate (h:Curvature V δ) (x a b:Cube n) (N:ℕ):
    (N:ℝ)*(diff V x (a+b)-diff V x a) ≤
    diff V x (a+(N:ℝ) • b)-diff V x a+N*((N:ℝ)-1)*(δ*quad b):=by
  let f:=fun j:ℕ=>diff V x (a+(j:ℝ) • b)
  have g (j:ℕ):f (j+2)+f j-2*f (j+1)≥ -2*(δ*quad b):=by
    have t:=diff_step h x (a+((j:ℝ)+1) • b) b
    rw [show a+((j:ℝ)+1) • b+b=a+((j:ℝ)+2) • b by module,
      show a+((j:ℝ)+1) • b-b=a+(j:ℝ) • b by module] at t
    simpa only [f,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using t
  simpa only [f,Nat.cast_one,Nat.cast_zero,one_smul,zero_smul,add_zero] using discrete f _ g N

end Source
end UV.HeatBulk
