import UV.CriticalWilsonTangent
import UV.CriticalWilsonStructure

/-! Sharp leading exponential for the first two charge derivatives. The real uniform bound absorbs the tangent in its real direction, and skew-adjointness kills the imaginary cross term. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane
variable {I:Type} [DecidableEq I]

theorem perturb {E:Type} [NormedAddCommGroup E] {A Q:E} {H B:ℝ}
    (a:‖A‖≤B) (b:‖A‖^2≤H) (p:(1+B)*‖A-Q‖≤1):
    ‖Q‖^2≤H+3:=by
  have u:=norm_nonneg (A-Q)
  have g:=mul_le_mul_of_nonneg_right a u
  have h:=mul_nonneg (norm_nonneg A) u
  have d:‖A-Q‖≤1:=by linarith
  have e:‖Q‖≤‖A-Q‖+‖A‖:=by rw [norm_sub_rev];exact norm_le_norm_sub_add _ _
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) e 2,pow_le_pow_left₀ u d 2,b,p,g,u]

structure Envelope (f:ℝ→TraceKernel I) (H B D E:ℝ) : Prop extends Chiral f where
  length : ∀ y, ‖(f y).2‖≤B
  square : ∀ y, ‖(f y).2‖^2≤H
  first : ∀ y,‖deriv f y‖≤D
  second : ∀ y,‖iteratedDeriv 2 f y‖≤E

variable {f:ℝ→TraceKernel I} {H B D E S:ℝ}

omit [DecidableEq I] in
theorem Envelope.tangent_bound (h:Envelope f H B D E) (x:ℝ)
    (hs:0<S) (hd:D≤S) (he:(2+B)*E≤S^2)
    {z:ℂ} (hz:‖z‖=S⁻¹):
    ‖(f x).2+z • (deriv f x).2‖≤B+1 ∧
    ‖(f x).2+z • (deriv f x).2‖^2≤H+4:=by
  have ht:‖z‖*‖(deriv f x).2‖≤1:=by
    rw [hz,inv_mul_le_iff₀ hs,mul_one]
    exact (norm_snd_le _).trans ((h.first x).trans hd)
  constructor
  · apply (norm_add_le ..).trans
    rw [norm_smul]
    exact add_le_add (h.length _) ht
  apply (complex_tangent _ _ (h.tangent x) z).trans
  have ep:0≤E:=(norm_nonneg _).trans (h.second x)
  have bp:0≤B:=(norm_nonneg _).trans (h.length x)
  have v := tangent_error h.smooth x z.re h.second
  have w:= (norm_snd_le _).trans v
  have k:‖z.re‖≤S⁻¹:=(Complex.abs_re_le_norm z).trans_eq hz
  have u:(1+B)*‖(f (x+z.re) - (f x+z.re • deriv f x)).2‖≤1:=by
    apply (mul_le_mul_of_nonneg_left w (by positivity:0≤1+B)).trans
    calc
      _ ≤ (2+B)*(E*(S⁻¹)^2) := by gcongr;linarith
      _ ≤ 1 := by rw [←mul_assoc,inv_pow,←div_eq_mul_inv,div_le_one (by positivity)];exact he
  have g:=perturb (h.length (x+z.re)) (h.square (x+z.re))
    (Q:=(f x).2+z.re • (deriv f x).2) u
  linarith only [g,pow_le_pow_left₀ (by positivity) ht 2]


end UV.CriticalWilson
