import UV.ExchangeDepthSew
import UV.SelectionFinishField

/-! The actual Fourier readout of each oriented edge in a common Hilbert space over all spatial momenta and carrier frequencies. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open private UV.ClosedReturn.current_measurable from UV.ClosedFinishCost
abbrev Fibre := EuclideanSpace ℂ (Fin 3)
abbrev Photon := Lp Fibre 2 spectralMeasure
variable {V r : ℝ}

def multiplier (d V : ℝ) (a : Mode) :=
  if a.1=0 then 0 else
    sqrt ((a.2^2+‖orderedTorusMomentum (fun _=>d) a.1‖^2)⁻¹/(2*π)/V)

def feature (d V : ℝ) (x z : Spatial) (r t : ℝ) (a : Mode) : Fibre :=
  multiplier d V a • chordCurrent (orderedTorusMomentum (fun _=>d) a.1) x z r t a.2

theorem feature_meas (d V : ℝ) (x z : Spatial) (r t : ℝ) : Measurable (feature d V x z r t) := by
  apply measurable_from_prod_countable_right
  intro k
  have w : Measurable (fun ν : ℝ => multiplier d V (k,ν)) := by
    by_cases h : k=0 <;> simp [multiplier,h]
    fun_prop
  have v : Measurable (fun ν:ℝ => chordCurrent (orderedTorusMomentum (fun _=>d) k) x z r t ν) :=
    UV.ClosedReturn.current_measurable (orderedTorusMomentum (fun _=>d) k)
      (x:=fun _ : ℝ=>x) (z:=fun _=>z) (r:=fun _=>r) (t:=fun _=>t) (ν:=id)
      measurable_const measurable_const measurable_const measurable_const measurable_id
  exact w.smul v

theorem feature_four (d : ℝ) (hv : 0<V) (x z : Fin 4→Spatial) (u t : Fin 4→ℝ) (a : Mode) :
    ‖∑ i,feature d V (x i) (z i) (u i) (t i) a‖^2=transverse d x z u t a / V := by
  unfold feature transverse exchangeFrequency exchangeCurrent
  rw [←Finset.smul_sum,norm_smul,mul_pow]
  dsimp only
  by_cases h : a.1=0
  · simp [multiplier,h]
  rw [multiplier,if_neg h,if_neg h,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]
  ring

theorem feature_mem (hd : 0<d) (hv : 0<V) (x z : Spatial) (hr : 0<r) (t : ℝ) :
    MemLp (feature d V x z r t) 2 spectralMeasure := by
  apply (memLp_two_iff_integrable_sq_norm (feature_meas d V x z r t).aestronglyMeasurable).mpr
  let X := fun _ : Fin 4 => x
  let Z := fun _ : Fin 4 => z
  let R := fun _ : Fin 4 => r
  let U := fun _ : Fin 4 => t
  have i : Integrable (transverse d X Z R U) spectralMeasure :=
    (exchange_frequency_mass hd hr X Z R U (fun _=>le_rfl)).1
  apply Integrable.congr ((i.div_const V).div_const 16)
  apply ae_of_all
  intro a
  change (transverse d X Z R U a/V)/16=‖feature d V x z r t a‖^2
  rw [←feature_four d hv]
  simp only [X,Z,R,U,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [←Nat.cast_smul_eq_nsmul ℝ,norm_smul]
  norm_num
  ring

def ray (hd : 0<d) (hv : 0<V) (x z : Spatial) (hr : 0<r) (t : ℝ) : Photon :=
  (feature_mem hd hv x z hr t).toLp _

theorem ray_value (hd : 0<d) (hv : 0<V) (x z : Spatial) (hr : 0<r) (t : ℝ) :
    (ray hd hv x z hr t : Mode → Fibre) =ᵐ[spectralMeasure] feature d V x z r t :=
  (feature_mem hd hv x z hr t).coeFn_toLp

end UV.BandExchange
