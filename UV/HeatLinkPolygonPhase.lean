import UV.HeatLinkPolygonWinding
import UV.HeatLinkVariationLift

/-! A single real shift in every Wilson side differentiates the complete oriented product, including marks that coincide on the same side. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Polygon

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.ExtendCurvaturePotential UV.NextCurvatureLaw UV.CellSpectrum Periodic
open UV.CriticalWilson.Modes
variable {R : ℝ} {D : ChordFrame}
variable (hr : 0 < R)
local notation "μR" => HeatLinkMarks.cellVolume (frame hr)
open UV.RelativeSoft.Chord
variable {n : ℕ} (B : Connection (frame hr)) (z : Fin n → V)
open UV.HeatBulk.Variation
variable (F : Connection (frame hr)) (e : ℝ)

def transport (F : Connection (frame hr)) (z : Fin n → V) (e : ℝ) (x : V) :=
  ∏ i, chordPhase e F.A (start z i+x) (z i)

theorem transport_eq (x : V) :
    transport hr F z e x = unit (e * J hr F z x) := by
  rw [transport,unit,J,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  rfl

theorem current_shift (x : V) (t : ℝ) :
    J hr (shift F B t) z x = J hr F z x + t * J hr B z x := by
  rw [J,J,J,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [line_plus (F:=F) (B:=dilation B t) (fun _ => rfl)]
  simp only [dilation,line,real_inner_smul_right,intervalIntegral.integral_const_mul]

def lifted (F B : Connection (frame hr)) (z : Fin n → V) (e : ℝ) (x : V) (t : ℝ) :=
  transport hr (shift F B t) z e x

theorem first (x : V) (t : ℝ) :
    HasDerivAt (lifted hr F B z e x)
      (lifted hr F B z e x t * (↑(e*J hr B z x)*Complex.I)) t := by
  have r := ((((hasDerivAt_id' t).mul_const (J hr B z x)).const_add
    (J hr F z x)).const_mul e).ofReal_comp
  unfold lifted
  simp only [transport_eq,current_shift,unit]
  simpa only [one_mul] using (r.mul_const Complex.I).cexp

theorem second (x : V) (t : ℝ) :
    deriv (deriv (lifted hr F B z e x)) t =
      ((-(e^2) * (J hr B z x)^2:ℝ):ℂ) * lifted hr F B z e x t := by
  have p : deriv (lifted hr F B z e x) =
      fun t => lifted hr F B z e x t * (↑(e*J hr B z x)*Complex.I) :=
    funext fun t => (first hr B z F e x t).deriv
  rw [p,((first hr B z F e x t).mul_const (↑(e*J hr B z x)*Complex.I)).deriv,
    mul_assoc,←sq,mul_pow,Complex.I_sq]
  push_cast
  ring


end UV.SlabPhoton.Polygon
