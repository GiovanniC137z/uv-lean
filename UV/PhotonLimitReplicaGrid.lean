import UV.PhotonLimitAverage

/-! Summing all rectangular blocks and removing a common positive scalar both preserve positivity. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open UV.OpticalMoment Magnetic
variable {I:Type} [Fintype I]

theorem Good.blocks {J:Type} [Fintype J] {K:I × J→I × J→ℂ} (h:Good K):
    Good (fun i j=>∑ a,∑ b,K (i,a) (j,b)):=by
  intro z
  have e:=h (fun i=>z i.1)
  simp only [Fintype.sum_prod_type] at e
  convert e using 1
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _=>Finset.sum_comm

theorem Good.cancel {a:ℝ} (p:0<a) {K:I→I→ℂ} (h:Good (fun i j=>(a:ℂ)*K i j)):
    Good K:=by
  intro z
  have e:=h z
  simp only [←mul_assoc] at e
  have f:positive ((a:ℂ)*(∑ i,∑ j,z i*conj (z j)*K i j)):=by
    simpa only [Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm] using e
  simp only [positive,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero] at f
  exact ⟨(mul_nonneg_iff_of_pos_left p).mp f.1,(mul_eq_zero.mp f.2).resolve_left p.ne'⟩


end UV.PhotonLimit
