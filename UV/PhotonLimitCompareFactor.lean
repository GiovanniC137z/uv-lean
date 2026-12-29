import UV.PhotonLimitCompareSeries

/-! An extra closed matter word contributes the two opposite real source shifts, with its full signed coefficient. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
namespace Comparison
variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
namespace Params
variable (D:Params) (μ:Measure X) [IsProbabilityMeasure μ] (U:Sheet X)

variable (r:ℕ) {k:ℕ}

def factor (P:Vacuum.Path k) (x:X):ℂ:=
  (Vacuum.realPart D.m D.σ D.g D.R D.q (U.lines x k) P:ℂ)*D.monomial U r x

theorem factor_b (P:Vacuum.Path k) (x:X):‖D.factor U r P x‖≤
    |signed D.m D.σ D.g D.R P| *D.size^r:=by
  rw [factor,norm_mul,Complex.norm_real]
  exact mul_le_mul (real_le ..) (D.mono_b U r x) (norm_nonneg _) (abs_nonneg _)

theorem factor_int (k:ℕ):
    Integrable (Function.uncurry (D.factor (k:=k) U r)) ((words D.L D.R k).prod μ):=by
  have h:Measurable (fun p:Vacuum.Path k × X=>
      signed D.m D.σ D.g D.R p.1 * cos (D.q * U.j k p)):=
    ((signed_meas _ _ _ _ _).comp measurable_fst).mul ((measurable_const.mul (U.mj k)).cos)
  exact (((absolute D.hs D.hg D.hr D.L (2*k+1)).1.mul_const (D.size^r)).comp_fst μ).mono'
    ((Complex.measurable_ofReal.comp h).mul
      ((D.mono_m U r).comp measurable_snd)).aestronglyMeasurable
    (ae_of_all _ fun _=>D.factor_b U r _ _)

theorem cos_pair (q x t:ℝ):
    (cos (q*x):ℂ)*character t=(character (t+q*x)+character (t+(-q)*x))/2:=by
  simp only [character,Complex.ofReal_cos,Complex.cos,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_neg,add_mul,Complex.exp_add,neg_mul]
  ring

theorem factor_eq (P:Vacuum.Path k):
    (∫ x,D.factor U r P x ∂μ)=(signed D.m D.σ D.g D.R P:ℂ)*
      ((D.moment μ (U.shift P D.q) r+D.moment μ (U.shift P (-D.q)) r)/2):=by
  rw [moment,moment,←integral_add (D.mono_int μ _ _) (D.mono_int μ _ _),
    ←integral_div,←integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x=>?_
  have t (q:ℝ):D.value (U.shift P q) x=D.value U x:=rfl
  simp only [factor,Vacuum.realPart,Complex.ofReal_mul,monomial,t]
  have l (q:ℝ):(U.shift P q).p x=U.p x+q*U.lines x k P:=rfl
  simp only [l]
  rw [←mul_add, mul_div_assoc,←cos_pair]
  ring

end Params
end Comparison
end UV.PhotonLimit
