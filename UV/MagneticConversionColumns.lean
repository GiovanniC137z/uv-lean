import UV.MagneticConversionChannel

/-! Bounds for a single term of the width expansion, uniform in the total spatial momentum and the independent relative slot. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
variable {α:Type} [MeasurableSpace α] {ν:Measure α}
namespace Channel
variable [SFinite ν] (D:Channel ν)
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
local notation "π₀" => mom.prod ν


def product (n:ℕ) (f:S×α→V) (x:S×α):=D.kernel n x • f x
def column (n:ℕ) (f:S×α→V) (p:S):V:=∫ y,D.product n f (p,y) ∂ν

def Bound (n:ℕ) (f:S×α→V) (C:ℝ):Prop:=
  0≤C ∧ ∀ x,f x≠0→‖D.kernel n x‖≤C*(tail x.1*‖D.b x.2‖)

omit [SFinite ν] [InnerProductSpace ℂ V] in
theorem poly (n:ℕ) (f:S×α→V):D.Bound n f (D.C*(6^5*cost n)):=
  ⟨mul_nonneg D.cp (mul_nonneg (by norm_num) (cost_pos n).le),fun x _=>D.kernel_poly n x⟩

omit [SFinite ν] [InnerProductSpace ℂ V] in
theorem local_bound (n:ℕ) {f:S×α→V} {r:ℝ} (p:0≤r) (q:∀ x,f x≠0→D.d x≤r):
    D.Bound n f (D.C*((1+r)^5*budget r n)):=by
  refine ⟨mul_nonneg D.cp (by unfold budget;positivity),fun x hx=>(D.cap n x).trans ?_⟩
  have t:=D.dn x
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (tail_pos _).le (norm_nonneg _))
  apply mul_le_mul_of_nonneg_left _ D.cp
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith [q x hx]) 5)
    (budget_bound t (q x hx) n) (decay_pos _ t) (by positivity)

variable {D:Channel ν} {f:S×α→V} {n:ℕ} {C:ℝ} (a:D.Bound n f C)
include a

omit [SFinite ν] in
theorem Bound.est (x:S×α):
    ‖D.product n f x‖≤C*‖tail x.1*D.b x.2‖*‖f x‖:=by
  rw [product,norm_smul,norm_mul,Real.norm_of_nonneg (tail_pos _).le]
  by_cases h:f x=0
  · simp [h]
  exact mul_le_mul_of_nonneg_right (a.2 x h) (norm_nonneg _)

theorem Bound.data (m:MemLp f 2 π₀):
    Integrable (D.product n f) π₀ ∧
    (∫ x,‖D.product n f x‖ ∂π₀)≤C*(size mom tail*size ν D.b)*size π₀ f:=by
  obtain ⟨p,q⟩:=product_size tail_mem D.mass
  rw [←q]
  exact local_est m p ((D.km n).aestronglyMeasurable.smul m.1) a.1 (.of_forall a.est)

theorem Bound.col (m:MemLp f 2 π₀):
    MemLp (D.column n f) 2 mom ∧ size mom (D.column n f)≤C*size ν D.b*size π₀ f:=by
  apply relative_size m D.mass (a.data m).1 a.1
  intro p y
  refine (a.est (p,y)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ a.1) (norm_nonneg _))
  rw [norm_mul,Real.norm_of_nonneg (tail_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (tail_le p)


end Channel
end UV.Conversion
