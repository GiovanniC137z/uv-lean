import UV.ZeroSpinStrict
import UV.ZeroMeasuredPhoton
import UV.ZeroStrictDepth

/-! Weak form of the proposed positive matrix law, tested in
every spinor with the carrier matrix on the right of the open
resolvent. The proof excludes even a family of positive scalar
measures without imposing cross-measure compatibility. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1300000


open UV.RelativeSoft.Chord UV.RelativeSoft.FlatPhoton UV.HeatLinkGround
open UV.FurtherCurvatureShell UV.HeatLinkMaxwell UV.NextCurvatureLaw
open UV.ContinueRelativeSpectralMoment
attribute [local instance] Measure.Subtype.measureSpace

local notation "V" => OSFourSpace
variable (D : ChordFrame) {L : ℝ} (hL : 0 < L) (θ : V) (s e : ℝ)

structure RestCircle (D : ChordFrame) where
  t : MeanZeroMode
  beta : ℝ
  pos : 0 < beta
  first : 0 < t.val 0
  axial : D.mom t = axis (2*Real.pi/beta)

variable (C : RestCircle D)

def spinFrequency (n : ℕ) (shift : ℝ) := (n+1+shift:ℝ)*(2*Real.pi/C.beta)

def twist (shift : ℝ) := axis (shift*(2*Real.pi/C.beta))

def samples {shift : ℝ} (h : 0 ≤ shift) : AxisSamples D (twist D C shift) where
  k n := (n+1) • C.t.val
  w n := spinFrequency D C n shift
  pos n := by have := C.pos; unfold spinFrequency; positivity
  top := by
    have ha : Tendsto (fun n : ℕ => (n+1+shift:ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop
    have h₀ := C.pos
    exact ha.atTop_mul_const (by positivity : (0:ℝ)<2*Real.pi/C.beta)
  atRest n := by
    have hn : D.mom ((n+1) • C.t.val) = (n+1:ℝ) • D.mom C.t := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [succ_nsmul,momentum_add,ih,Nat.cast_succ]
        simp only [add_smul,one_smul]
    rw [hn,C.axial,twist,spinFrequency,axis,axis,axis,smul_smul,
      add_mul (n+1:ℝ) shift,add_smul]

variable {m : ℝ} (hm : 0 < m) (A : AxisSamples D θ) (P : Measure Draw)

def weakReading (n : ℕ) (v : Fin 4 → ℂ) :=
  let d := spinBasis (D.dilate hL) 4
  ∫ y, ⟪vector d (A.k n) v,openLine (spinFree D hL θ hm) (spinShift D hL θ s e y)
    (vector d (A.k n) (euclideanGamma 0 *ᵥ v))⟫ ∂P

def PositiveRest : Prop :=
  ∀ v : Fin 4 → ℂ, ∃ ρ : Measure ℝ,
    (∀ n, Integrable (UV.ContinueRelativeSpectralMoment.kernel (A.w n)) ρ) ∧
    ∀ n, weakReading D hL θ s e hm A P n v =
      UV.ContinueRelativeSpectralMoment.coefficient ρ (A.w n)

include C in
theorem no_rest_law [IsProbabilityMeasure P] (μ : Measure DepthPoint) [IsProbabilityMeasure μ]
    (hd : μ.prod (commonGaussian 4) ≪ P)
    (hi : Integrable (scalePower 15) P) (hs : s ≠ 0) (he : e ≠ 0) :
    ¬ PositiveRest D hL θ s e hm A P := by
  intro pos
  have ht := strict_spin D hL θ s e hm A μ C.t _ C.first C.axial hs he
  apply open_exclusion D hL θ s e hm A P hi (fun h => ht (hd.ae_le h))
  obtain ⟨ρ,hρ,hw⟩ := pos restSpin
  refine ⟨ρ,hρ,fun n => ?_⟩
  have hv := hw n
  unfold weakReading at hv
  rw [rest_positive] at hv
  exact hv

end UV.RelativeSpectrum