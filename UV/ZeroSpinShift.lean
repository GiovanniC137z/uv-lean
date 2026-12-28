import UV.ZeroHopField
import UV.ZeroRelativeWindow
import UV.ZeroAxisSpin

/-! A constant shift of the phase is translated to the incoming
momentum on the cover. In particular a half carrier shift can be
used on the same Hilbert space with the same winding sum. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1300000


open UV.RelativeSoft.Chord UV.FurtherCurvatureShell

local notation "V" => OSFourSpace
variable (D : ChordFrame) (a : V) {σ : ℝ} (hs : 0 < σ) {A : V → V}

def phaseField (e : ℝ) (A : V → V) (x : V) := a + e • A x

theorem phaseField_cont (e : ℝ) (ha : Continuous A) : Continuous (phaseField a e A) :=
  continuous_const.add (continuous_const.smul ha)

theorem phaseField_periodic (e : ℝ) (hp : LatticePeriodic D.basis A) :
    LatticePeriodic D.basis (phaseField a e A) := by
  intro w x
  simp only [phaseField,hp w x]

def twistedHop (e : ℝ) (ha : Continuous A) : Fiber D 4 →L[ℂ] Fiber D 4 :=
  fullHop D.basis hs 1 (phaseField_cont a e ha)

theorem twisted_skew (e : ℝ) (ha : Continuous A) (hp : LatticePeriodic D.basis A) :
    skewReal (twistedHop D a hs e ha) :=
  hop_skew D hs 1 _ (phaseField_periodic D a e hp)

section
open scoped RealInnerProductSpace

theorem phaseField_line (e : ℝ) (ha : Continuous A) (x z : V) :
    line (phaseField a e A) x z = ⟪z,a⟫ + e * line A x z := by
  have hi : IntervalIntegrable (fun t : ℝ => e * ⟪z,A (x+t • z)⟫) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  simp only [phaseField,line,inner_add_right,real_inner_smul_right]
  have hc : IntervalIntegrable (fun _ : ℝ => ⟪z,a⟫) volume 0 1 := intervalIntegrable_const
  rw [intervalIntegral.integral_add hc hi,
    intervalIntegral.integral_const,sub_zero,one_smul,intervalIntegral.integral_const_mul]

theorem shifted_integrand (e : ℝ) (ha : Continuous A) (x q z : V) (i j : Fin 4) :
    phase q z * liftedEntry σ 1 (phaseField a e A) x z i j =
      phase (q+a) z * marked 0 σ e A x z i j := by
  have hp : chordPhase 1 (phaseField a e A) x z = phase a z * chordPhase e A x z := by
    change Complex.exp (((1*line (phaseField a e A) x z:ℝ):ℂ)*Complex.I) =
      Complex.exp ((⟪z,a⟫:ℂ)*Complex.I) * Complex.exp (((e*line A x z:ℝ):ℂ)*Complex.I)
    rw [one_mul,phaseField_line a e ha,Complex.ofReal_add,add_mul,Complex.exp_add]
  simp only [liftedEntry,marked,pow_zero,one_mul,hp,phase,inner_add_right,
    Complex.ofReal_add,add_mul,Complex.exp_add,mul_assoc]

end

theorem shifted_column (e : ℝ) (ha : Continuous A) (k : TorusMode) (i j : Fin 4) :
    ∀ᵐ x ∂cellVolume D.basis,
      project D (twistedHop D a hs e ha (spinBasis D 4 (j,k))) i x =
      normalizedWave D.basis (D.mom k) x * fourierMark 0 σ e A x (D.mom k+a) i j := by
  rw [spin_basis_vector,twistedHop]
  erw [full_component D hs 1 (phaseField_cont a e ha) i j (cellBasis D k)]
  filter_upwards [column_read D hs 1 (phaseField_cont a e ha) i j k] with x hx
  rw [hx,fourierMark]
  simp_rw [shifted_integrand a e ha]

end UV.RelativeSpectrum