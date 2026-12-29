import UV.OpticalEndpointFormCharged
import UV.PauliFierzContinuity

/-! The heat operator of the shifted form is strictly positive on nonzero vectors. The dyadic argument needs no ground state, compact resolvent or lower bound on the inverse spectrum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {D X:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X] {ι:D→ₗ[ℂ] X} {q:D→D→ℂ}
open UV.PauliFierz.Spectral ContinuousLinearMap
variable (c:Closed ι q)

theorem square_transfer (v:X) {t:ℝ} (h:0≤t):
    ⟪v,heat c.R t v⟫=(‖heat c.R (t/2) v‖^2:ℝ):=by
  have b:0≤t/2:=div_nonneg h zero_le_two
  have g:=heat_add c.positive b b
  rw [add_halves] at g
  have k:adjoint (heat c.R (t/2))=heat c.R (t/2):=heat_sa c.R (t/2)
  rw [g,mul_apply,←k,adjoint_inner_right,k,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

variable (a:Trial ι q)
include a

theorem heat_faithful (v:X) {t:ℝ} (h:0≤t) (f:heat c.R t v=0):v=0:=by
  let u:ℕ→ℝ:=fun k=>t*(1/2:ℝ)^k
  have pos (k:ℕ):0≤u k:=by unfold u;positivity
  have z (k:ℕ):heat c.R (u k) v=0:=by
    induction k with
    | zero=>simpa only [u,pow_zero,mul_one] using f
    | succ k p=>
      have b:=square_transfer c v (pos k)
      rw [p,inner_zero_right] at b
      rw [show u (k+1)=u k/2 by unfold u;rw [pow_succ];ring]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp b.symm))
  have l:Tendsto u atTop (𝓝[≥] 0):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall pos⟩
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num:0≤(1/2:ℝ)) (by norm_num)).const_mul t
  have k:=(heat_continuous c.symmetric v c.positive (c.dense_R a) (0:ℝ) (mem_Ici.mpr le_rfl)).tendsto.comp l
  simp only [Function.comp_def,z,heat_zero c.symmetric,one_apply] at k
  exact tendsto_nhds_unique k tendsto_const_nhds

theorem heat_strict {v:X} (b:v≠0) {t:ℝ} (h:0≤t):
    0<⟪v,heat c.R t v⟫.re:=by
  rw [square_transfer c v h,Complex.ofReal_re]
  exact pow_pos (norm_pos_iff.mpr (fun z=>b (heat_faithful c a v (div_nonneg h zero_le_two) z))) _

end UV.WilsonForm.FlightVacuum
