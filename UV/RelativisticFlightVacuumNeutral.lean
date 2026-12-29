import UV.RelativisticFlightVacuumDiagonal

/-! Restriction to net charge zero commutes with the full jump form. The condition at a residual is the sum of its own charge and the signed unit charge removed. -/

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
variable (e:ℝ)

def admitted (s:Residual n):Prop:=charge s.1 1+Lowest.net s.2=0
theorem admitted_iff {s:Residual n} {a:fibres n} {i:Signed n} (p:removal s a i):
    Lowest.neutral a.1↔admitted s:=by
  rw [Lowest.neutral,Lowest.net,←p.2.2,Finset.sum_insert p.2.1,admitted,←p.1,sign_exact,mul_one]
  rfl

theorem project_op (s:Residual n) (r:ℝ) (z:Spatial) (x:Occupied n):
    displacementOp M u s e r z (Lowest.cut (Lowest.sector Lowest.neutral) x)=
      if admitted s then displacementOp M u s e r z x else 0:=by
  induction x using Finsupp.induction_linear with
  | zero=>simp
  | add x y a b=>simp only [map_add,a,b];split <;>simp
  | single a c=>
    rw [singleton]
    by_cases p:∃ i,removal s a i
    · simp only [admitted_iff p.choose_spec]
      split <;>simp
    split <;>simp [op_off M u s e r z p]

theorem jump_neutral (d:Chart):
    Lowest.Preserves (Lowest.zeroCharge n) (jump M u e d):=by
  intro x y
  apply tsum_congr
  intro s
  unfold piece Chart.potential
  apply integral_congr_ae
  filter_upwards with r
  simp only [Chart.insert,Lowest.zeroCharge,Lowest.keep_at]
  refine congrArg (_*·) ?_
  apply integral_congr_ae
  filter_upwards with z
  simp only [element,overlap,project_op]
  split <;> simp

theorem angular_neutral (d:Chart) (l j:ℤ):
    Lowest.Preserves (Lowest.zeroCharge n) (d.potential (centrifugal d l j n)):=by
  intro x y
  apply integral_congr_ae
  filter_upwards with r
  simp only [Chart.insert,Lowest.zeroCharge,Lowest.keep_at,centrifugal,level,lp.inner_eq_tsum]
  refine congrArg (_*·) (congrArg (_*·) (tsum_congr fun i=>?_))
  simp only [embed_at,weighted_at,Lowest.cut_at]
  split <;>simp

end UV.WilsonForm.FlightVacuum
