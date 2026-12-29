import UV.RelativisticFlightVacuumHeat

/-! Undo the common coercivity shift in the inverse spectral calculus. The diagonal is the square norm of the evolved half-slab vector. Its bound is independent of the angular block. -/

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

variable (b:ℝ)
def evolve (t:ℝ):X→L[ℂ]X:=exp (t*b) • heat c.R t

theorem start:evolve c b 0=1:=by simp [evolve,heat_zero c.symmetric]

theorem compose {t r:ℝ} (h:0≤t) (k:0≤r):
    evolve c b (r+t)=evolve c b r*evolve c b t:=by
  rw [evolve,evolve,evolve,add_mul,Real.exp_add,heat_add c.positive h k,
    smul_mul_assoc,mul_smul_comm,smul_smul]

theorem evolve_continuous (a:Trial ι q) (v:X):ContinuousOn (fun t=>evolve c b t v) (Ici 0):=
  (show Continuous (fun t=>exp (t*b)) by fun_prop).continuousOn.smul
    (heat_continuous c.symmetric v c.positive (c.dense_R a))

def diagonal (t:ℝ) (v:X):ℝ:=⟪v,evolve c b t v⟫.re

theorem time_square {t:ℝ} (h:0≤t) (v:X):
    ⟪v,evolve c b t v⟫=(exp (t*b)*‖heat c.R (t/2) v‖^2:ℝ):=by
  rw [evolve,smul_apply,←Complex.coe_smul,inner_smul_right,square_transfer c v h,Complex.ofReal_mul]

theorem diagonal_nn {t:ℝ} (h:0≤t) (v:X):0≤diagonal c b t v:=by
  rw [diagonal,time_square c b h,Complex.ofReal_re]
  positivity

theorem diagonal_upper {t:ℝ} (h:0≤t) (v:X):diagonal c b t v≤exp (t*b)*‖v‖^2:=by
  rw [diagonal,time_square c b h,Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (heat_contract v c.positive _) _) (exp_nonneg _)

theorem diagonal_strict (a:Trial ι q) {t:ℝ} (h:0≤t) {v:X} (w:v≠0):
    0<diagonal c b t v:=by
  rw [diagonal,evolve,smul_apply,←Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul]
  exact mul_pos (exp_pos _) (heat_strict c a w h)

end UV.WilsonForm.FlightVacuum
