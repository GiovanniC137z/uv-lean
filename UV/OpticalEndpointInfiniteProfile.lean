import UV.OpticalEndpointModel
import UV.CTContinuumSew
import UV.CTPhotonEnvelope

/-! One spatial envelope after independent frequency integration. An arbitrary positive loss in the high momentum exponent suffices in three dimensions. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

def tail (h r : ℝ) := (r⁻¹)^2*r^(-1-h)
def cap (h r : ℝ) := if r≤1 then (r⁻¹)^2 else tail h r
def low (s : Bool) (r : ℝ) := if s then r⁻¹ else 1
def price (h : ℝ) (s d : Bool) (r : ℝ) :=
  if r=0 then 0 else if r≤1 then low s r*low d r else tail h r

theorem cap_nn (h : ℝ) {r : ℝ} (hr : 0≤r) : 0≤cap h r := by
  unfold cap tail;split <;> positivity

theorem price_nn (h : ℝ) (s d : Bool) {r : ℝ} (hr : 0≤r) :
    0≤price h s d r := by
  unfold price low tail
  split_ifs <;> positivity

theorem cap_m (h : ℝ) : Measurable (cap h) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop)
    (by unfold tail;fun_prop)

theorem price_m (h : ℝ) (s d : Bool) : Measurable (price h s d) := by
  have m (a : Bool) : Measurable (low a) := by
    cases a
    · exact measurable_const
    · exact measurable_id.inv
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_id measurable_const)
      ((m s).mul (m d)) (by unfold tail;fun_prop))

theorem cap_integrable {h : ℝ} (hp : 0<h) :
    Integrable (fun p : Spatial => cap h ‖p‖) := by
  rw [integrable_fun_norm_addHaar (E:=Spatial) volume (f:=cap h)]
  have u : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext x
    simp only [mem_Ioi,mem_union,mem_Ioc]
    constructor
    · exact fun e=>(le_or_gt x 1).imp (And.intro e) id
    · rintro (p|p);exact p.1;linarith
  rw [u,integrableOn_union]
  constructor
  · apply (integrableOn_const (C:=(1:ℝ)) (measure_Ioc_lt_top (a:=(0:ℝ)) (b:=1)).ne).congr_fun
      _ measurableSet_Ioc
    intro r hr
    simp only [smul_eq_mul,finrank_euclideanSpace_fin,cap,if_pos hr.2]
    norm_num only [Nat.reduceSub]
    rw [←mul_pow,mul_inv_cancel₀ hr.1.ne',one_pow]
  · apply (integrableOn_Ioi_rpow_of_lt (a:=-1-h) (by linarith) (by norm_num: (0:ℝ)<1)).congr_fun
      _ measurableSet_Ioi
    intro r hr
    have p : 1<r:=hr
    simp only [smul_eq_mul,finrank_euclideanSpace_fin,cap,if_neg p.not_ge,tail]
    norm_num only [Nat.reduceSub]
    rw [←mul_assoc,←mul_pow,mul_inv_cancel₀ (by linarith : r≠0),one_pow,one_mul]

end ContinuousLoop

end UV.OpticalMoment
