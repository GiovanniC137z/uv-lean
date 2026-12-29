import UV.PhotonLimitSpaceSignal
import UV.PhotonLimitSpacePair
import UV.PhotonLimitSpaceDet

/-! Every finite joint panel respects the spatial action. Both Gaussian fields are transformed together, including the true Gauss multiplier. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Space
variable {R:ℝ} (hr:0<R) (y:Spatial) {n:ℕ}

def phase (R:ℝ) (y:Spatial) (k:Mode):ℂ:=harmonic R k y
theorem phase_unit (R:ℝ) (k:Mode):‖phase R y k‖=1:=harmonic_unit ..

variable (d:Panel) (u:Sample) (a:ℝ)
theorem scalar_shift (R:ℝ) (t:ℝ) (x:Spatial):
    φ R a (cut d (rotate (turnBack (phase R y)) u)) (t,x)=φ R a (cut d u) (t,x+y):=by
  simp only [φ,scalarLine,←Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  conv_rhs=>rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have m (a b c:ℂ):a*b*c=a*c*b:=by ring
  simp only [potential_move,turnBack,phase,harmonic_add,m (harmonic R i x) (harmonic R i y)]
  exact part_rotate _ _ _

theorem vector_shift (t:ℝ) (x:Spatial):
    A hr a (cut d (rotate (turnBack (phase R y)) u)) (t,x)=A hr a (cut d u) (t,x+y):=by
  simp only [A,Ray,Fintype.sum_prod_type,vectorLine,←Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  conv_rhs=>rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  conv_rhs=>rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [response_move hr (turnBack (phase R y)) d u i t,turnBack,phase,harmonic_add,←Finset.sum_smul]
  rw [part_rotate]

theorem back:Shift (fields hr a (cut d u)) (fields hr a
    (cut d (rotate (turnBack (phase R y)) u))) y:=
  ⟨vector_shift hr y d u a,scalar_shift y d u a R⟩

theorem translate_log (m σ g L q:ℝ) (n:ℕ):
    logProj hr m σ g a L q n (rotate (turnBack (phase R y)) u)=logProj hr m σ g a L q n u:=
  (back hr y (panels n) u a).value hr y m σ g L q

end Space
end UV.PhotonLimit
