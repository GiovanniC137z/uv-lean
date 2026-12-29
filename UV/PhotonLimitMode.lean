import UV.PhotonLimitFilter
import UV.PhotonLimitSquared

/-! Data required of one real polarization. Both inequalities are required for every finite list of real times, with the same constants as the slab. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral


structure Mode (F:ℝ→ℝ) (k δ:ℝ):Prop where
  pos:0<k
  small:δ<1
  nn:0≤δ
  con:Continuous F
  even:∀ x,F (-x)=F x
  hank:Hankel F
  both:∀ {I:Type} [Fintype I] (t w:I→ℝ),
    (1+δ)⁻¹*toe (base k) t w≤toe F t w ∧ toe F t w≤(1-δ)⁻¹*toe (base k) t w

namespace Mode
variable {F:ℝ→ℝ} {k δ:ℝ} (h:Mode F k δ)
include h
theorem at_zero:0<F 0:=by
  have t:=(h.both (fun _:Unit=>0) (fun _=>1)).1
  simp [toe,base] at t
  have :=h.nn
  have :=h.pos
  exact lt_of_lt_of_le (by positivity) t

theorem bound:∃ M,∀ t,|F t|≤M:=by
  obtain ⟨M,q⟩:=h.hank.bounded
  refine ⟨M,fun t=>?_⟩
  rcases le_total 0 t with b|b
  · exact q t b
  rw [←h.even]
  exact q _ (neg_nonneg.mpr b)

theorem error (c d:ℝ) (p:∀ {I:Type} [Fintype I] (t w:I→ℝ),
    d*toe (base k) t w≤c*toe F t w):
    Station (fun t=>c*F t-d*base k t) where
  con:=(continuous_const.mul h.con).sub (continuous_const.mul (b_cont _))
  even t:=by rw [h.even,b_even]
  bounded:=by
    obtain ⟨M,b⟩:=h.bound
    refine ⟨|c| *M+|d| *(1/(2*k)),fun t=>?_⟩
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul]
    gcongr
    · exact b _
    exact b_bound h.pos _
  form:=by
    intro I _ t w
    refine (sub_nonneg.mpr (p t w)).trans_eq ?_
    simp only [toe,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib,mul_left_comm,mul_assoc]
end Mode

end Spectral
end UV.PhotonLimit
