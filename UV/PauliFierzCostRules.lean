import UV.PauliFierzCostClass
import UV.PauliFierzSoft

/-! Explicit polynomial costs of exponential photon integrals and all finite sector sums. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

namespace Paid

theorem inv_rate {a:ℝ} (h:0<a): Paid (fun x=>(a*x.1.val)⁻¹):=by
  simpa only [mul_inv] using (fixed (inv_nonneg.mpr h.le)).mul inv

theorem inv_half {a:ℝ} (h:0<a): Paid (fun x=>(a*x.1.val/2)⁻¹):=by
  have e (r:ℝ):a*r/2=a/2*r:=by ring
  simp_rw [e]
  exact inv_rate (half_pos h)

theorem one_rate {a:ℝ} (h:0<a): Paid (fun x=>oneBudget (a*x.1.val)):=by
  have l:0≤2*δ:=mul_nonneg zero_le_two δ_pos.le
  simp only [oneBudget,div_eq_mul_inv,←inv_pow]
  have y:=inv_half h
  simp only [div_eq_mul_inv] at y
  exact (fixed l).mul ((fixed Real.pi_pos.le).mul (y.pow 2))

theorem summation {ι:Type} {F:ι→Slot→ℝ} (s:Finset ι) (h:∀ i,Paid (F i)):
    Paid (fun x=>∑ i∈s,F i x):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp only [Finset.sum_empty];exact fixed le_rfl
  | @insert i s n ih=>simp only [Finset.sum_insert n];exact (h i).add ih

theorem sectors {a:ℝ} (h:0<a) (N:ℕ):Paid (fun x=>budget N (a*x.1.val+a*x.1.val)):=by
  simp_rw [←add_mul]
  exact summation (F:=fun i x=>(wt i).toReal*oneBudget ((a+a)*x.1.val)^i)
    (Finset.range (N+1)) fun i=>(fixed ENNReal.toReal_nonneg).mul ((one_rate (add_pos h h)).pow i)

def cost (x:Slot):=δ*(2*π/x.1.val)
theorem cost_paid : Paid cost:=by
  unfold cost
  simp only [div_eq_mul_inv]
  exact (fixed δ_pos.le).mul ((fixed (by positivity)).mul inv)
theorem cost_bound (x:Slot):vacuumCost x.1 x.2≤cost x:=
  vacuumCost_le x.1.property x.2.property.le
end Paid

end UV.PauliFierz
