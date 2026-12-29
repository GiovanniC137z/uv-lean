import UV.OpticalEndpointFormLocal
import UV.OpticalEndpointFormColumn

/-! The integrated diagonal and hopping forms use the same weighted measure. Absolute integrability is obtained before forming either integral. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open scoped ComplexInnerProductSpace
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S}

namespace Chart
variable (d:Chart)

def insert (n:Form V) (r:ℝ) (x y:C V):=(d.f r:ℂ)*n r (x.val r) (y.val r)
def potential (n:Form V) (x y:C V):=∫ r,d.insert n r x y ∂dr

variable {n:Form V} (h:Fibre n)
include h
theorem insert_pair (r:ℝ): Pairing (d.insert n r):=by
  apply Pairing.times _ (d.f r)
  exact ⟨fun x y=>(h.pair r).swap _ _,fun x y z=>(h.pair r).add _ _ _,
    fun x y c=>(h.pair r).scale _ _ _⟩

theorem insert_m (x y:C V):Measurable (fun r=>d.insert n r x y):=
  d.m.complex_ofReal.mul (h.test_m x y)

theorem insert_int (x y:C V):Integrable (fun r=>d.insert n r x y) dr:=by
  obtain ⟨A,a⟩:=test_budget h x y _ (core_compact y) (core_support y)
  have l:=d.hp
  refine (integrable_const (μ:=dr) (d.hi*max 0 A)).mono'
    (d.insert_m h x y).aestronglyMeasurable ?_
  filter_upwards [radial_ae] with r hr
  rw [insert,norm_mul,Complex.norm_real,Real.norm_of_nonneg (d.pos hr).le]
  refine mul_le_mul (d.cap hr) ?_ (norm_nonneg _) l.le
  by_cases w:r∈tsupport y.val
  · exact (a r w).trans (le_max_right ..)
  rw [show y.val r=0 from Function.notMem_support.mp (fun e=>w (subset_closure e)),(positive_tests (h.pair r) _).2,norm_zero]
  exact le_max_left ..

theorem potential_pair:Pairing (d.potential n):=
  integrate_pairing (p:=d.insert n) (fun r _=>d.insert_pair h r) (d.insert_int h)

theorem potential_column (g:Columns π₀ n) (y:C V):
    ∃ A:ℝ,∀ x:C V,(d.potential n x y).re≤A*‖d.lift π₀ x‖:=by
  obtain ⟨A,a,k⟩:=right_budget h _ (core_compact y) (g:=fun x=>‖π₀ x‖)
    (fun z=>g z _ (core_compact y) (core_support y)) y
  refine ⟨√d.hi*A*√(dr.real univ),fun x=>(Complex.re_le_norm _).trans
    (d.column_bound (d.insert_m h x y).aestronglyMeasurable
      (mul_nonneg (sqrt_nonneg _) a) ?_).2⟩
  filter_upwards [radial_ae] with r hr
  by_cases w:r∈tsupport y.val
  · rw [insert,norm_mul,Complex.norm_real,Real.norm_of_nonneg (d.pos hr).le,field,norm_smul,
      Real.norm_of_nonneg (sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (k _ _ w) (d.pos hr).le).trans ?_
    calc
      _=√(d.f r)*A*(√(d.f r)*‖wave π₀ x r‖):=by
        rw [mul_mul_mul_comm,mul_self_sqrt (d.pos hr).le];rfl
      _≤_:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (d.cap hr)) a) (by positivity)
  rw [insert,show y.val r=0 from Function.notMem_support.mp (fun e=>w (subset_closure e)),(positive_tests (h.pair r) _).2,
    mul_zero,norm_zero]
  positivity

theorem potential_re (x:C V):
    (d.potential n x x).re=∫ r,d.f r*(n r (x.val r) (x.val r)).re ∂dr:=by
  refine (integral_re (d.insert_int h x x)).symm.trans ?_
  exact integral_congr_ae (.of_forall fun _=>Complex.re_ofReal_mul ..)


end Chart

end UV.WilsonForm
