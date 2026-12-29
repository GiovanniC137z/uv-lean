import UV.MagneticConversionClusterIndependent
import UV.MagneticConversionClusterVanish
import UV.MagneticConversionClusterNoise

/-! Grouped moments and exact factorization for the cut covariance. Each sample has one owner, with arbitrarily many samples per owner. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {I:Type} [LinearOrder I]

def respects (owner:ι→I) (f:I→Sample ι→ℂ):Prop:=
  ∀ i x y,(∀ j,owner j=i→x j=y j)→f i x=f i y

def moment (A:Cov ι) (f:I→Sample ι→ℂ):Table I:=
  fun s=>∫ x,∏ i∈s,f i x ∂law A

omit [LinearOrder I] in
theorem moment_empty (A:Cov ι) (f:I→Sample ι→ℂ):moment A f ∅=1:=by
  simp [moment]

omit [LinearOrder I] in
theorem factor_cut {A:Cov ι} (a:Corr A) (owner:ι→I)
    {f:I→Sample ι→ℂ} (m:∀ i,Measurable (f i)) (e:respects owner f) (p:I→Bool):
    Independent p (moment (cut (p ∘ owner) A) f):=by
  have u (s:Finset I):
      moment (cut (p ∘ owner) A) f s=
      moment A f (s.filter (fun i=>p i=true))*moment A f (s.filter (fun i=>p i=false)):=by
    let g:=fun (b:Bool) (x:Sample ι)=>∏ i∈s.filter (fun i=>p i=b),f i x
    have q:moment (cut (p ∘ owner) A) f s=
        ∫ x,g true x*g false x ∂law (cut (p ∘ owner) A):=by
      unfold moment g
      apply integral_congr_ae
      filter_upwards with x
      simpa using (Finset.prod_filter_mul_prod_filter_not s (fun i=>p i=true)
        (fun i=>f i x)).symm
    rw [q]
    apply split_expected a (p ∘ owner) (g true) (g false)
    · unfold g;fun_prop
    · intro x y
      apply Finset.prod_congr rfl
      intro i hi
      apply e
      intro j hj
      rw [mix_at,Function.comp_apply,hj,(Finset.mem_filter.mp hi).2,if_pos rfl]
    · intro x y
      apply Finset.prod_congr rfl
      intro i hi
      apply e
      intro j hj
      rw [mix_at,Function.comp_apply,hj,(Finset.mem_filter.mp hi).2,if_neg (by decide)]
  intro s b
  rw [u,u,u]
  cases b <;> simp [Finset.filter_filter, moment_empty, mul_comm]


end Cluster
end UV.Conversion
