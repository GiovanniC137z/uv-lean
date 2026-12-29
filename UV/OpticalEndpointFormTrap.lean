import UV.OpticalEndpointFormLowest

/-! The gap in the excited channels transfers compactness of the radial vacuum coordinate to minimizing sequences. No compactness is imposed on the infinitely many flat spatial bands. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {ι:D→ₗ[ℂ] X} {q:D→D→ℂ} {μ:ℝ}
variable (c:Closed ι q) (a:Trial ι q) (f:Bottom ι q μ)

variable {Z:Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] (P:D→ₗ[ℂ] Z)

def deficit (c:Closed ι q) (μ:ℝ) (x:D):=‖c.z x‖^2-μ*‖ι x‖^2

def Tight (c:Closed ι q) (μ:ℝ):Prop:=
  ∀ x:ℕ→D,Tendsto (fun i=>‖c.z (x i)‖^2) atTop (𝓝 μ)→
    Tendsto (fun i=>‖ι (x i)‖) atTop (𝓝 1)→
    ∃ k:ℕ→ℕ,StrictMono k ∧ ∃ v:c.Y,Tendsto (fun i=>c.z (x (k i))) atTop (𝓝 v)

def Localized (c:Closed ι q) (P:D→ₗ[ℂ] Z):Prop:=
  ∀ x:ℕ→D,∀ B:ℝ,(∀ i,‖c.z (x i)‖^2≤B)→
    ∃ k:ℕ→ℕ,StrictMono k ∧ CauchySeq (fun i=>P (x (k i)))

theorem twice {Y:Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (x y:Y):
    ‖x+y‖^2+‖x-y‖^2=2*(‖x‖^2+‖y‖^2):=by
  simpa only [sq] using parallelogram_law_with_norm ℂ x y

include f in
theorem parallelogram (x y:D):
    ‖c.z (x-y)‖^2-μ*‖ι (x-y)‖^2≤2*(deficit c μ x+deficit c μ y):=by
  have u:=f.lower (x+y)
  rw [←c.square,map_add,map_add] at u
  rw [map_sub,map_sub,deficit,deficit]
  linarith only [u,twice (c.z x) (c.z y),congrArg (μ*·) (twice (ι x) (ι y))]

variable {δ B:ℝ} (le:∀ x,(μ+δ)*‖ι x‖^2≤‖c.z x‖^2+B*‖P x‖^2)
include a f le
theorem control (h:0<δ) (x y:D):
    ‖c.z x-c.z y‖^2≤
      ((μ+δ)*(2*(deficit c μ x+deficit c μ y))+μ*B*‖P x-P y‖^2)/δ:=by
  have m:=zero_lt_one.trans_le (pos a f)
  rw [le_div_iff₀ h,←map_sub,←map_sub]
  linarith only [mul_le_mul_of_nonneg_left (le (x-y)) m.le,
    mul_le_mul_of_nonneg_left (parallelogram c f x y) (add_pos m h).le]

theorem trapped (h:0<δ) (s:Localized c P):Tight c μ:=by
  intro x u v
  obtain ⟨K,k⟩:=u.bddAbove_range
  obtain ⟨l,m,j⟩:=s x K (fun i=>k (mem_range_self i))
  rw [cauchySeq_iff_tendsto_dist_atTop_0,←prod_atTop_atTop_eq] at j
  have r:Tendsto (fun i=>deficit c μ (x (l i))) atTop (𝓝 0):=by
    simpa only [Function.comp_def,deficit,one_pow,mul_one,sub_self] using
      (u.sub ((v.pow 2).const_mul μ)).comp m.tendsto_atTop
  have o:=(((((r.comp tendsto_fst).add (r.comp tendsto_snd)).const_mul 2).const_mul
    (μ+δ)).add ((j.pow 2).const_mul (μ*B))).div_const δ
  simp only [Function.comp_apply,zero_pow (show (2:ℕ)≠0 by decide),add_zero,mul_zero,zero_div] at o
  refine ⟨l,m,cauchySeq_tendsto_of_complete ?_⟩
  rw [cauchySeq_iff_tendsto_dist_atTop_0,←prod_atTop_atTop_eq]
  have w:=o.sqrt
  rw [sqrt_zero] at w
  apply squeeze_zero (fun _=>dist_nonneg) _ w
  intro i
  simp only [dist_eq_norm]
  exact le_sqrt_of_sq_le (control c a f P le h _ _)

end Lowest

end UV.WilsonForm
