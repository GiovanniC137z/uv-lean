import UV.PhotonLimitCutPositive

/-! Cauchy bounds for a single row and for the difference between two normalized boundary rows, retaining both parts of the complex expectation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory


open UV.OpticalMoment.Magnetic
theorem cauchy_aux {A B C D:ℂ}
    (h:∀ z:ℂ,positive (A+z*B+conj z*C+z*conj z*D))
    (d:D.re≤1):‖C‖^2≤A.re:=by
  have e:=(h 0).2
  have s:=(h 1).2
  have t:=(h (-1)).2
  have r:=(h Complex.I).2
  simp at e s t r
  have x:B.re=C.re:=by linarith
  have y:B.im= -C.im:=by linarith
  have v:=(h (-C)).1
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.conj_re,Complex.conj_im,x,y] at v
  rw [Complex.sq_norm,Complex.normSq_apply]
  linarith only [v,mul_le_mul_of_nonneg_left d (add_nonneg (mul_self_nonneg C.re) (mul_self_nonneg C.im))]

theorem Good.cauchy {K:Fin 2→Fin 2→ℂ} (h:Good K) (d:(K 1 1).re≤1):
    ‖K 0 1‖^2≤(K 0 0).re:=by
  apply cauchy_aux (B:=K 1 0) _ d
  intro z
  convert h ![1,z] using 1
  simp [Fin.sum_univ_two]
  ring

theorem Good.difference {K:Fin 3→Fin 3→ℂ} (h:Good K) (d:(K 2 2).re≤1):
    ‖K 0 2-K 1 2‖^2≤(K 0 0-K 0 1-K 1 0+K 1 1).re:=by
  apply cauchy_aux (B:=K 2 0-K 2 1) _ d
  intro z
  convert h ![1,-1,z] using 1
  simp [Fin.sum_univ_three]
  ring


end UV.PhotonLimit
