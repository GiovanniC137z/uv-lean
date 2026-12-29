import UV.OpticalEndpointFormEigenstates

/-! The variational bottom is computed on normalized literal tests. A lower estimate tested on vectors of norm one is homogeneous on the whole core. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {ι:D→ₗ[ℂ] X} {q:D→D→ℂ} {μ:ℝ}

def values (ι:D→ₗ[ℂ] X) (q:D→D→ℂ):Set ℝ:={a|∃ x,‖ι x‖=1 ∧ (q x x).re=a}
def infimum (ι:D→ₗ[ℂ] X) (q:D→D→ℂ):=sInf (values ι q)
structure Bottom (ι:D→ₗ[ℂ] X) (q:D→D→ℂ) (μ:ℝ):Prop where
  lower:∀ x,μ*‖ι x‖^2≤(q x x).re
  seq:∃ x:ℕ→D,(∀ i,‖ι (x i)‖=1) ∧ Tendsto (fun i=>(q (x i) (x i)).re) atTop (𝓝 μ)

theorem homogeneous (a:Pairing q) (x:D) (r:ℝ):
    (q ((r:ℂ) • x) ((r:ℂ) • x)).re=r^2*(q x x).re:=by
  rw [a.scale,a.right_smul,Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul,sq,mul_assoc]

theorem lower_of_unit (a:Pairing q) (i:Function.Injective ι)
    (h:∀ x,‖ι x‖=1→μ≤(q x x).re) (x:D):μ*‖ι x‖^2≤(q x x).re:=by
  by_cases k:ι x=0
  · have z:x=0:=i (k.trans (map_zero ι).symm)
    rw [k,z,norm_zero,(positive_tests a _).1,Complex.zero_re]
    simp
  have u:=norm_pos_iff.mpr k
  have b:=h (((‖ι x‖⁻¹:ℝ):ℂ) • x) (by
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ u.ne'])
  rw [homogeneous a,inv_pow,inv_mul_eq_div] at b
  exact (le_div_iff₀ (by positivity)).mp b

theorem bottom (a:Pairing q) (i:Function.Injective ι)
    (v:∃ x,‖ι x‖=1) (u:∀ x,μ*‖ι x‖^2≤(q x x).re):
    μ ≤ infimum ι q ∧ Bottom ι q (infimum ι q):=by
  obtain ⟨z,hz⟩:=v
  have m:(values ι q).Nonempty:=⟨_,z,hz,rfl⟩
  have n:μ∈lowerBounds (values ι q):=by
    rintro _ ⟨x,h,rfl⟩
    simpa only [h,one_pow,mul_one] using u x
  have b:BddBelow (values ι q):=⟨_,n⟩
  obtain ⟨t,_,l,w⟩:=exists_seq_tendsto_sInf m b
  choose x e r using (show ∀ k,∃ y,‖ι y‖=1 ∧ (q y y).re=t k from w)
  refine ⟨le_csInf m n,lower_of_unit a i (fun y h=>csInf_le b ⟨y,h,rfl⟩),
    x,e,l.congr' (.of_forall fun k=>(r k).symm)⟩

theorem Bottom.compare (f:Bottom ι q μ) {ν:ℝ} (h:∀ x,‖ι x‖=1→ν≤(q x x).re):
    ν≤μ:=by
  obtain ⟨x,w,t⟩:=f.seq
  exact ge_of_tendsto t (.of_forall fun k=>h _ (w k))

theorem Bottom.lift (f:Bottom ι q μ) (c:Closed ι q) (y:c.Y):
    μ*‖c.j y‖^2≤‖y‖^2:=by
  refine c.dense.induction_on (p:=fun v=>μ*‖c.j v‖^2≤‖v‖^2) y
    (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro x
  rw [c.test,c.square];exact f.lower _

end Lowest

end UV.WilsonForm
