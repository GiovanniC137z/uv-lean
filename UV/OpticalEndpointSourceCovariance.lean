import UV.OpticalEndpointSourceVolume

/-! A change of transverse frequency is the product of two scalar leg factors of norm at most one. The excluded harmonic mode stays excluded in either case. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open CircleClock RadialCut
def load (w : Bool) : ℝ := if w then M.a else 0

theorem load_nonneg (w : Bool) : 0≤M.load w := by cases w <;> simp [load,M.ha.le]

def boundaryLine (w : Bool) (z : Photon) :=
  if z.1=0 then 0 else (z.2^2+constitutiveFrequencySq (M.load w) ‖M.momentum z.1‖)⁻¹

def adjust (w : Bool) (z : Photon) :=
  if z.1=0 then 1 else
    sqrt ((z.2^2+‖M.momentum z.1‖^2)/(z.2^2+constitutiveFrequencySq (M.load w) ‖M.momentum z.1‖))

theorem adjust_m (w : Bool) : Measurable (M.adjust w) := by
  have h : Measurable (fun z : Photon=>‖M.momentum z.1‖) := M.waveNumber measurable_id
  have t : Measurable (fun z : Photon=>z.2^2) := measurable_snd.pow_const (2:ℕ)
  exact Measurable.ite ((measurableSet_singleton (0:Site)).preimage measurable_fst)
    measurable_const ((t.add (h.pow_const (2:ℕ))).div
      (t.add ((h.pow_const (2:ℕ)).add (measurable_const.mul (h.pow_const (3:ℕ)))))).sqrt

theorem adjust_band (w : Bool) (z : Photon) :
    0≤M.adjust w z ∧ M.adjust w z≤1 ∧ M.adjust w z^2*M.lineT z=M.boundaryLine w z := by
  by_cases hz:z.1=0
  · simp [adjust,lineT,boundaryLine,hz]
  have f:=M.freq_pos hz
  have h:=M.load_nonneg w
  have a : 0<z.2^2+‖M.momentum z.1‖^2:=by positivity
  have b : z.2^2+‖M.momentum z.1‖^2≤z.2^2+constitutiveFrequencySq (M.load w) ‖M.momentum z.1‖ :=
    by unfold constitutiveFrequencySq;exact add_le_add le_rfl (le_add_of_nonneg_right (by positivity))
  have c:=a.trans_le b
  rw [adjust,if_neg hz,boundaryLine,if_neg hz,lineT,if_neg hz,sq_sqrt (div_nonneg a.le c.le)]
  refine ⟨sqrt_nonneg _,sqrt_le_one.mpr ((div_le_one c).mpr b),?_⟩
  field_simp

theorem ordinary_line (z : Photon) : M.adjust false z=1 ∧ M.boundaryLine false z=M.lineT z := by
  by_cases h:z.1=0
  · simp [adjust,lineT,boundaryLine,h]
  have p:=M.freq_pos h
  have a : 0<z.2^2+‖M.momentum z.1‖^2:=by positivity
  simp [load,adjust,lineT,boundaryLine,constitutiveFrequencySq,h,a.ne']

end Model

end UV.OpticalMoment
