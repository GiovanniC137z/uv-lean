import UV.RelativisticFlightVacuumParseval
import UV.OpticalEndpointFormPrice

/-! Embed the prepared normal data with no matter particles, no holes and the ground photon occupation. The total mass in the angular sectors is exactly the input squared norm. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open CircleClock UV.OpticalCurrentCone UV.ContinueCollarHSIdentity
variable (v:Model.State)

theorem angular_int (j:ℤ):Integrable (fun r=>‖angularValue v j r‖^2) dr:=by
  refine (profile_int v).integral_prod_left.mono'
    ((angular_m v j).norm.pow_const _).aestronglyMeasurable ?_
  filter_upwards [pointwise v] with r a
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (a.summable.le_tsum j (fun _ _=>sq_nonneg _)).trans_eq a.tsum_eq

abbrev Block (n:ℕ):=Chart.Space (Hilbert (fibres n))

def emptyColumn (n:ℕ) (j:ℤ) (r:ℝ):Hilbert (fibres n):=
  angularValue v j r • atom (Lowest.vac n)

theorem empty_norm (n:ℕ) (j:ℤ) (r:ℝ):‖emptyColumn v n j r‖=‖angularValue v j r‖:=by
  rw [emptyColumn,norm_smul,norm_atom,mul_one]

theorem empty_mem (n:ℕ) (j:ℤ):MemLp (emptyColumn v n j) 2 dr:=by
  have m:StronglyMeasurable (emptyColumn v n j):=(angular_m v j).stronglyMeasurable.smul_const _
  rw [memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable]
  simp only [empty_norm]
  exact angular_int v j

def ket (n:ℕ) (j:ℤ):Block n:=(empty_mem v n j).toLp _

theorem ket_mass (n:ℕ) (j:ℤ):
    ‖ket v n j‖^2=∫ r,‖angularValue v j r‖^2 ∂dr:=by
  let x:=ket v n j
  have a:=congrArg RCLike.re (L2.inner_def (𝕜:=ℂ) x x)
  rw [←integral_re (L2.integrable_inner (𝕜:=ℂ) x x)] at a
  simp only [←norm_sq_eq_re_inner] at a
  refine a.trans (integral_congr_ae ?_)
  filter_upwards [(empty_mem v n j).coeFn_toLp] with r e
  unfold x ket
  rw [e,empty_norm]

theorem all_angular (n:ℕ):HasSum (fun j=>‖ket v n j‖^2) (‖v‖^2):=by
  simp only [ket_mass]
  exact angular_sum v

theorem occupied_block {v:Model.State} (h:v≠0) (n:ℕ):∃ j,ket v n j≠0:=by
  by_contra! f
  have a:=all_angular v n
  simp only [f,norm_zero,zero_pow (by decide:2≠0)] at a
  exact h (norm_eq_zero.mp (sq_eq_zero_iff.mp (a.unique hasSum_zero)))

end UV.WilsonForm.FlightVacuum
