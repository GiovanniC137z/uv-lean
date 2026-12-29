import UV.PhotonLimitReplicaLimit

/-! Real stationary quadratic forms, cosine modulation, and complex positivity after complexification. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral
variable {I:Type} [Fintype I]

def toe (F:ℝ→ℝ) (t w:I→ℝ):=∑ i,∑ j,w i*w j*F (t i-t j)
structure Station (F:ℝ→ℝ):Prop where
  con:Continuous F
  even:∀ t,F (-t)=F t
  bounded:∃ M,∀ t,|F t|≤M
  form:∀ {I:Type} [Fintype I] (t w:I→ℝ),0≤toe F t w

def modulate (F:ℝ→ℝ) (ω t:ℝ):=cos (ω*t)*F t
namespace Station
variable {F:ℝ→ℝ} (h:Station F)
include h
theorem modulated (ω:ℝ):Station (modulate F ω) where
  con:=(Real.continuous_cos.comp (continuous_const.mul continuous_id')).mul h.con
  even t:=by rw [modulate,modulate,h.even,mul_neg,cos_neg]
  bounded:=by
    obtain ⟨M,b⟩:=h.bounded
    refine ⟨M,fun t=>?_⟩
    rw [modulate,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (b t)
  form:=by
    intro J _ t w
    refine (add_nonneg (h.form t (fun i=>w i*cos (ω*t i))) (h.form t (fun i=>w i*sin (ω*t i)))).trans_eq ?_
    simp only [toe,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
    rw [modulate,mul_sub,cos_sub]
    ring

theorem complexify (t:I→ℝ):Good (fun i j=>(F (t i-t j):ℂ)):=by
  intro z
  constructor
  · simpa only [Complex.re_sum,Complex.mul_re,Complex.conj_re,Complex.conj_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_neg,sub_neg_eq_add,
      add_mul,Finset.sum_add_distrib,toe] using
        add_nonneg (h.form t (fun i=>(z i).re)) (h.form t (fun i=>(z i).im))
  simp only [Complex.im_sum,Complex.mul_im,Complex.conj_im,Complex.conj_re,Complex.ofReal_im,
    Complex.ofReal_re,mul_zero,zero_add,mul_neg,neg_add_eq_sub,sub_mul,Finset.sum_sub_distrib]
  rw [sub_eq_zero,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  rw [mul_comm (z j).im,←h.even (t j-t i),neg_sub]
end Station

end Spectral
end UV.PhotonLimit
