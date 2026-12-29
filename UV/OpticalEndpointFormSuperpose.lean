import UV.OpticalEndpointFormFibre

/-! Closure of the local form conditions under finite physical sums and nonnegative radial potentials. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Band
variable {I K Γ:Type} [DecidableEq I] [LinearOrder K] [DecidableEq Γ]


variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] {ι:V→ₗ[ℂ] S} {p q:Form V}

def Regular (ι:V→ₗ[ℂ] S) (p:Form V) :=
  (∀ r,Pairing (p r)) ∧ (∀ x y,Measurable (fun r=>p r x y)) ∧
  Columns ι p ∧ ∀ r∈interval,∀ x,0≤(p r x x).re

theorem Regular.fibre (a:Regular ι p):Fibre p:=⟨a.1,a.2.1,column_local a.2.2.1⟩
theorem Regular.add (a:Regular ι p) (b:Regular ι q):
    Regular ι (fun r x y=>p r x y+q r x y):=by
  refine ⟨fun _=>(a.1 _).plus (b.1 _),fun x y=>(a.2.1 x y).add (b.2.1 x y),?_,?_⟩
  · intro y K h k
    obtain ⟨A,s,u⟩:=a.2.2.1 y K h k
    obtain ⟨B,t,v⟩:=b.2.2.1 y K h k
    refine ⟨A+B,add_nonneg s t,fun x r hr=>?_⟩
    rw [add_mul]
    exact (norm_add_le ..).trans (add_le_add (u x r hr) (v x r hr))
  intro r hr x
  exact add_nonneg (a.2.2.2 r hr x) (b.2.2.2 r hr x)

theorem regular_scalar {g:ℝ→ℝ} (m:Measurable g) (c:ContinuousOn g interval)
    (a:∀ r∈interval,0≤g r) :
    Regular ι (fun r x y=>(g r:ℂ)*⟪ι x,ι y⟫):=by
  refine ⟨fun r=>(Pairing.pull ι).times (g r),fun x y=>m.complex_ofReal.mul measurable_const,?_,?_⟩
  · intro y K h k
    obtain ⟨C,l⟩:=h.exists_bound_of_continuousOn (c.mono k)
    refine ⟨max 0 C*‖ι y‖,by positivity,fun x r hr=>?_⟩
    rw [norm_mul,Complex.norm_real,mul_assoc,mul_comm ‖ι y‖]
    exact mul_le_mul ((l _ hr).trans (le_max_right ..)) (norm_inner_le_norm ..)
      (norm_nonneg _) (le_max_left ..)
  intro r hr x
  rw [Complex.re_ofReal_mul]
  exact mul_nonneg (a _ hr) (inner_self_nonneg (𝕜:=ℂ))


end Band

end UV.WilsonForm
