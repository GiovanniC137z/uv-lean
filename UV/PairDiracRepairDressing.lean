import UV.PairDiracRepairWilson
import UV.PairDiracRepairEnvelope

/-! The uncompensated charged endpoint keeps its sampled scalar primitive. This factor has no extra spatial derivative. Its sign and location phases have modulus one. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure Y}
    {A : X → Y → ℂ} {p : X → ℝ} {T a : ℝ}

def gauss (a : ℝ) (d : Leg X) (t : ℝ) (x : X) :=
  (exp (-(a*‖kick d x‖)):ℂ) * hoppingPulse (d.freq x) t

def endPrice (a : ℝ) (d : Leg X) (x : X) :=
  endCost a d.kind (d.freq x) (kick d x)

theorem gauss_meas (d : Leg X) (a t : ℝ) : Measurable (gauss a d t) := by
  have hk := (kick_meas d).norm
  unfold gauss
  apply Measurable.mul
  · fun_prop
  · exact pulse_at d.freq_meas measurable_const

theorem gauss_estimate (ha : 0<a) (d : Leg X) (hd : d.kind = .coulomb)
    {t : ℝ} (ht : t∈Icc 0 T) (x : X) :
    ‖gauss a d t x‖ ≤ (T+2)*endPrice a d x := by
  rw [gauss,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,
    endPrice,endCost,hd,timeCost,mul_left_comm (T+2)]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (pulse_decay ht _) (norm_nonneg _) (exp_pos _).le
  nlinarith [norm_nonneg (kick d x)]

theorem attach_phase (ha : 0<a) (d : Leg X) (hd : d.kind = .coulomb)
    {t : ℝ} (ht : t∈Icc 0 T) (h : Estimate μ A p) :
    Estimate μ (fun x y => gauss a d t x*A x y) (fun x => endPrice a d x*p x) :=
  h.factor (gauss_meas d a t) (fun _ => (end_pos ..).le)
    (show 0≤T+2 by linarith [ht.1,ht.2]) (gauss_estimate ha d hd ht)

theorem attach_mask (h : Estimate μ A p) {b : X → ℂ} (hm : Measurable b)
    (hb : ∀ x,‖b x‖ ≤ 1) :
    Estimate μ (fun x y => b x*A x y) p := by
  simpa only [one_mul] using h.factor hm (q:=fun _ => 1) (fun _ => zero_le_one)
    zero_le_one (fun x => (hb x).trans_eq (one_mul _).symm)

end UV.FixedShell
