import UV.RelativisticFlightVacuumDifference

/-! Every finite superposition has a genuine quadratic small-displacement bound. This estimate precedes integration against the singular Lévy density. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {cal:Bool} (M:Model cal)
variable {n:ℕ} (u:SpinFrame n)
variable (s:Residual n) (e:ℝ)

theorem test_square (h:unitFrame u) (t:ℝ) (x:Occupied n):
    ∃ A:ℝ,0≤A ∧ ∀ r,radius M t≤radius M r→∀ z:Spatial,
      ‖displacementOp M u s e r z x‖^2≤A*‖z‖^2:=by
  induction x using Finsupp.induction_linear with
  | zero=>exact ⟨0,le_rfl,by simp⟩
  | add x y i j=>
    obtain ⟨A,a,b⟩:=i
    obtain ⟨D,d,f⟩:=j
    refine ⟨2*(A+D),by positivity,fun r hr z=>?_⟩
    let T:=displacementOp M u s e r z
    rw [map_add]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans
    change (‖T x‖+‖T y‖)^2≤_
    have q:‖T x‖^2≤_:=b r hr z
    have p:‖T y‖^2≤_:=f r hr z
    linarith only [q,p,sq_nonneg (‖T x‖-‖T y‖)]
  | single a c=>
    by_cases k:∃ i,removal s a i
    · obtain ⟨i,w⟩:=k
      exact ⟨‖c‖^2*errorBudget M (charge s.1 e) t a.2 i.mode.2,
        mul_nonneg (sq_nonneg _) (errorBudget_nn ..),fun r l z=>by
          rw [op_one M u s e r z w,norm_smul,norm_mul,norm_sign,mul_one,mul_pow,mul_assoc]
          exact mul_le_mul_of_nonneg_left (loss_bound M u _ r z (i.mode,a.2) h l) (sq_nonneg _)⟩
    exact ⟨0,le_rfl,fun r _ z=>by rw [op_off M u s e r z k];simp⟩

def overlap (r:ℝ) (z:Spatial) (x y:Occupied n):ℂ:=
  ⟪displacementOp M u s e r z x,displacementOp M u s e r z y⟫

theorem overlap_bound (h:unitFrame u) (t:ℝ) (x y:Occupied n):
    ∃ A:ℝ,0≤A ∧ ∀ r,radius M t≤radius M r→∀ z:Spatial,‖overlap M u s e r z x y‖≤A*‖z‖^2:=by
  obtain ⟨A,a,b⟩:=test_square M u s e h t x
  obtain ⟨D,d,f⟩:=test_square M u s e h t y
  refine ⟨(A+D)/2,by positivity,fun r l z=>?_⟩
  apply (norm_inner_le_norm ..).trans
  linarith only [b r l z,f r l z,
    sq_nonneg (‖displacementOp M u s e r z x‖-‖displacementOp M u s e r z y‖)]

theorem overlap_column (h:unitFrame u) (r:ℝ) (z:Spatial) (x y:Occupied n):
    ‖overlap M u s e r z x y‖≤4*‖embed _ y‖*‖embed _ x‖:=by
  apply (norm_inner_le_norm ..).trans
  apply (mul_le_mul (op_small M u s e r z h x) (op_small M u s e r z h y)
    (norm_nonneg _) (by positivity)).trans_eq
  ring

end UV.WilsonForm.FlightVacuum
