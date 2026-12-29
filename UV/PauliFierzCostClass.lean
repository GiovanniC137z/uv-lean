import UV.PauliFierzSupport

/-! Uniform coefficient bounds are built by a finite number of additions and products from constants and inverse distance. The width never incurs a cost. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

inductive Paid : (Slot→ℝ)→Prop
  | fixed {a:ℝ} (h:0≤a) : Paid (fun _=>a)
  | inv : Paid (fun x=>x.1.val⁻¹)
  | add {f g} : Paid f → Paid g → Paid (fun x=>f x+g x)
  | mul {f g} : Paid f → Paid g → Paid (fun x=>f x*g x)

namespace Paid
variable {f g:Slot→ℝ} (h:Paid f)
include h

theorem nn (x:Slot) : 0≤f x:=by
  induction h with
  | fixed p=>exact p
  | inv=>exact inv_nonneg.mpr x.1.property.le
  | add _ _ a b=>exact add_nonneg a b
  | mul _ _ a b=>exact mul_nonneg a b

theorem meas : Measurable f:=by
  induction h with
  | fixed _=>exact measurable_const
  | inv=>exact measurable_fst.subtype_coe.inv
  | add _ _ a b=>exact a.add b
  | mul _ _ a b=>exact a.mul b

theorem pow (n:ℕ) : Paid (fun x=>f x^n):=by
  induction n with
  | zero=>simp only [pow_zero];exact fixed zero_le_one
  | succ n ih=>simp only [pow_succ];exact ih.mul h

def radial (x:Slot):=max 1 x.1.val⁻¹
theorem ceiling : ∃ K:ℕ,∃ C:ℝ,0≤C ∧ ∀ x,f x ≤ C*radial x^K:=by
  have p (x):1≤radial x:=le_max_left ..
  have q (x):0≤radial x:=zero_le_one.trans (p x)
  induction h with
  | @fixed a v=>exact ⟨0,a,v,by simp⟩
  | inv=>exact ⟨1,1,zero_le_one,fun x=>by rw [pow_one,one_mul];exact le_max_right ..⟩
  | add _ _ ih ik=>
    obtain ⟨n,C,c,b⟩:=ih
    obtain ⟨m,D,d,r⟩:=ik
    refine ⟨n+m,C+D,add_nonneg c d,fun x=>?_⟩
    rw [add_mul]
    exact add_le_add ((b x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (p x) (Nat.le_add_right ..)) c))
      ((r x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (p x) (Nat.le_add_left ..)) d))
  | mul a b ih ik=>
    obtain ⟨n,C,c,u⟩:=ih
    obtain ⟨m,D,d,v⟩:=ik
    refine ⟨n+m,C*D,mul_nonneg c d,fun x=>?_⟩
    rw [pow_add,mul_mul_mul_comm]
    exact mul_le_mul (u x) (v x) (b.nn _) (mul_nonneg c (pow_nonneg (q _) _))

theorem integrate (L:Law): Integrable (fun r=>f (L.slot r)) L.ν:=by
  induction h with
  | fixed _=>exact integrable_const _
  | inv=>simpa only [pow_one] using L.moments 1
  | add _ _ a b=>exact a.add b
  | @mul u v hu hv _ _=>
    obtain ⟨k,C,a,b⟩:=(hu.mul hv).ceiling
    refine (((integrable_const (1:ℝ)).add (L.moments k)).const_mul C).mono'
      ((hu.mul hv).meas.comp L.slot_m).aestronglyMeasurable (.of_forall fun r=>?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hu.nn _) (hv.nn _))]
    apply (b _).trans
    apply mul_le_mul_of_nonneg_left _ a
    change (max 1 r.val⁻¹)^k ≤ 1 + r.val⁻¹^k
    have t:=inv_nonneg.mpr (show 0<r.val from r.property).le
    rcases le_total 1 r.val⁻¹ with e|e
    · rw [max_eq_right e];linarith
    rw [max_eq_left e,one_pow]
    exact le_add_of_nonneg_right (pow_nonneg t _)
end Paid

end UV.PauliFierz
