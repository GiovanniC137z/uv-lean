import UV.ZeroPlaneMatrix
import UV.ZeroSampleMask

/-! The real Maxwell sample uses one cosine and one sine for each
nonzero pair of frequencies. Both signed characters in each quadrature
are retained, with their exact normalization and orientation. -/

noncomputable section
open Real MeasureTheory UV.SectorPlane UV.CellSpectrum UV.HeatLinkMarks UV.RelativeSoft
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.FurtherCurvatureShell UV.ContinueCurvatureModes
open scoped RealInnerProductSpace Classical
namespace UV.HeatLinkMaxwell

local notation "D" => ChordFrame.ofBasis periodBasis
local notation "M" => NormalReciprocalLattice D.reciprocal

set_option maxHeartbeats 1200000

theorem unit_chart (k : TorusMode) : D.mom k = phaseVector k := by
  ext i
  have h := D.pair i (phaseVector k)
  change ⟪periodBasis i,D.mom k⟫ = 2*π*phaseVector k i at h
  apply mul_left_cancel₀ (by positivity : 2*π≠0)
  simpa [periodBasis,Module.Basis.unitsSMul_apply,Units.smul_def,
    real_inner_smul_left,EuclideanSpace.inner_single_left] using h

def signedMode (k : MeanZeroMode) (b : Bool) : M := momentum D (if b then k.val else -k.val)

def quadrature (k : MeanZeroMode) (b : Bool) : ℂ :=
  (Real.sqrt 2:ℂ) / 2 * (if 0 < k.1 (firstActive k) then 1
    else if b then Complex.I else -Complex.I)

theorem signed_value (k : MeanZeroMode) (b : Bool) :
    (signedMode k b : OSFourSpace) = if b then phaseVector k else -phaseVector k := by
  simp only [signedMode,momentum_value,unit_chart]
  cases b <;> ext i <;> simp [phaseVector]

theorem signed_nonzero (k : MeanZeroMode) (b : Bool) : signedMode k b ≠ 0 := by
  intro h
  have he : D.mom (if b then k.val else -k.val) = D.mom 0 :=
    (congrArg Subtype.val h).trans D.zero.symm
  have h0 := D.mom_inj he
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,neg_eq_zero] at h0 <;> exact k.property h0

theorem mode_characters (k : MeanZeroMode) (x : OSFourSpace) :
    (modeOnCover k x:ℂ) = ∑ b : Bool, quadrature k b * phase (signedMode k b) x := by
  have hneg : phaseVector (-k.val) = -phaseVector k := by ext i; simp [phaseVector]
  have hx : phaseLinear (-k.val) x = -⟪x,phaseVector k⟫ := by
    change ⟪phaseVector (-k.val),x⟫ = _
    rw [hneg,inner_neg_left,real_inner_comm]
  have hy : phaseLinear k x = ⟪x,phaseVector k⟫ := real_inner_comm ..
  rw [Fintype.sum_bool]
  simp only [quadrature,phase,signed_value,Bool.false_eq_true,if_false,if_true,
    inner_neg_right,Complex.ofReal_neg]
  by_cases h : 0 < k.1 (firstActive k)
  · simp only [modeOnCover,h,if_true,smul_eq_mul,hy,Complex.ofReal_mul,Complex.ofReal_cos,Complex.cos]
    ring
  · simp only [modeOnCover,h,if_false,smul_eq_mul,hx,Complex.ofReal_mul,Complex.ofReal_sin,
      Complex.ofReal_neg,Complex.sin,neg_neg]
    ring

variable (S : Finset MeanZeroMode)

abbrev Channel := Fin 4 × S × Bool

def direction (i : Channel S) := osAxis i.1

def transfer (i : Channel S) := signedMode i.2.1.val i.2.2

def amplitude (a s : ℝ) (X : Sample) (i : Channel S) : ℂ :=
  (s:ℂ) * (readCoefficient a i.2.1.val (direction S i) X:ℂ) * quadrature i.2.1.val i.2.2

theorem finite_field {a : ℝ} (ha : 0 < a) (s : ℝ) (X : Sample) :
    PlaneField (fieldBound ha s (truncate S X)) (direction S) (transfer S) (amplitude S a s X) := by
  intro x z
  change (⟪z,field s a (truncate S X) x⟫:ℂ) = _
  rw [PiLp.inner_apply,Complex.ofReal_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : ⟪z,(osAxis i).val⟫ = z i := by simp [osAxis,EuclideanSpace.inner_single_right]
  simp only [RCLike.inner_apply,conj_trivial,field,PiLp.toLp_apply,truncate_cover,
    Fintype.sum_prod_type,amplitude,direction,transfer,he]
  rw [← Finset.sum_coe_sort S (fun k => readCoefficient a k (osAxis i) X * modeOnCover k x)]
  simp only [Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul,mode_characters]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring

end UV.HeatLinkMaxwell