import UV.ZeroFlatCovariance
import UV.ZeroDampedBlock

/-! A real coordinate can be a single transverse mode or a
normalized real superposition of two different standing waves at
the same frequency. This includes separated spatial and carrier
sines and cosines. Each polarization is a physical unit vector. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes UV.HeatLinkMaxwell
open scoped Topology Classical ContDiff RealInnerProductSpace
namespace UV.RelativeSoft.FlatPhoton
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
variable (D : ChordFrame)

set_option maxHeartbeats 1200000

structure Standing (waveNum : ℝ) where
  k : MeanZeroMode
  l : MeanZeroMode
  u : UnitVector V
  v : UnitVector V
  left : ‖D.mom k‖ = waveNum
  right : ‖D.mom l‖ = waveNum
  transverse : ⟪D.mom k,u.val⟫ = 0
  orthogonal : ⟪D.mom l,v.val⟫ = 0
  c : ℝ
  d : ℝ
  unit : c^2+d^2=1
  split : d=0 ∨ k≠l

def single_wave (k : MeanZeroMode) (u : UnitVector V) (hu : ⟪D.mom k,u.val⟫ = 0) :
    Standing D ‖D.mom k‖ :=
  ⟨k,k,u,u,rfl,rfl,hu,hu,1,0,by norm_num,Or.inl rfl⟩

variable {D} {waveNum : ℝ} (F : Standing D waveNum)

def modes : Finset MeanZeroMode := {F.k,F.l}

theorem modes_card : (modes F).card ≤ 2 :=
  (Finset.card_insert_le ..).trans (by simp)

theorem modes_shell (k) (hk : k ∈ modes F) : ‖D.mom k‖ = waveNum := by
  simp only [modes,Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact F.left
  · exact F.right

def reading (X : Sample) := F.c * raw D F.k F.u X + F.d * raw D F.l F.v X

theorem reading_meas : Measurable (reading F) :=
  (measurable_const.mul (raw_meas D F.k F.u)).add (measurable_const.mul (raw_meas D F.l F.v))

theorem reading_mask (X : Sample) : reading F (mask (blocks (modes F)) X) = reading F X := by
  rw [reading,raw_mask D F.k F.u _ (by simp [modes]),raw_mask D F.l F.v _ (by simp [modes])]
  rfl

theorem reading_mean : Integrable (reading F) (commonGaussian 4) ∧
    (∫ X, reading F X ∂commonGaussian 4) = 0 := by
  obtain ⟨hi,hi'⟩ := raw_centered D F.k F.u
  obtain ⟨hj,hj'⟩ := raw_centered D F.l F.v
  refine ⟨(hi.const_mul F.c).add (hj.const_mul F.d),?_⟩
  unfold reading
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul,
    hi',hj',mul_zero,mul_zero,add_zero]

theorem reading_square : Integrable (fun X => reading F X ^ 2) (commonGaussian 4) ∧
    (∫ X, reading F X ^ 2 ∂commonGaussian 4) = (waveNum^2)⁻¹ := by
  let U := raw D F.k F.u
  let W := raw D F.l F.v
  have h (X) : reading F X ^ 2 = (F.c^2 * U X ^ 2 + F.d^2 * W X ^ 2) +
      (2*F.c*F.d) * (U X * W X) := by unfold reading U W; ring
  have hi : Integrable (fun X => U X ^ 2) (commonGaussian 4) := by
    simpa only [U,sq] using raw_pair_integrable D F.k F.k F.u F.u
  have hj : Integrable (fun X => W X ^ 2) (commonGaussian 4) := by
    simpa only [W,sq] using raw_pair_integrable D F.l F.l F.v F.v
  have hl : Integrable (fun X => F.c^2 * U X ^ 2 + F.d^2 * W X ^ 2) (commonGaussian 4) :=
    (hi.const_mul (F.c^2)).add (hj.const_mul (F.d^2))
  have hr := (raw_pair_integrable D F.k F.l F.u F.v).const_mul (2*F.c*F.d)
  have hz : (2*F.c*F.d) * (∫ X, U X * W X ∂commonGaussian 4) = 0 := by
    rcases F.split with h'|h'
    · rw [h',mul_zero,zero_mul]
    · rw [raw_separate D F.k F.l F.u F.v h',mul_zero]
  simp_rw [h]
  refine ⟨hl.add hr,?_⟩
  rw [integral_add hl hr,integral_add (hi.const_mul _) (hj.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,hz,add_zero,
    raw_transverse D F.k F.u F.transverse, raw_transverse D F.l F.v F.orthogonal,
    F.left,F.right,←add_mul,F.unit,one_mul]

theorem reading_bound (r : DepthPoint) {X : Sample} (hx : X ∈ regularSet) :
    attenuation r waveNum * |reading F X| ≤ 2 * rawCost D * size r X := by
  have ha : 0 ≤ attenuation r waveNum := (exp_pos _).le
  have h₁ := boundary_discount D r F.u hx F.k
  have h₂ := boundary_discount D r F.v hx F.l
  rw [F.left] at h₁
  rw [F.right] at h₂
  have hc : |F.c| ≤ 1 := abs_le.mpr ⟨by nlinarith [F.unit,sq_nonneg F.d],
    by nlinarith [F.unit,sq_nonneg F.d]⟩
  have hd : |F.d| ≤ 1 := abs_le.mpr ⟨by nlinarith [F.unit,sq_nonneg F.c],
    by nlinarith [F.unit,sq_nonneg F.c]⟩
  unfold reading
  apply (mul_le_mul_of_nonneg_left (abs_add_le ..) ha).trans
  rw [abs_mul,abs_mul,mul_add]
  apply (add_le_add ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (abs_nonneg _) hc) ha).trans h₁) ((mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg _) hd) ha).trans h₂)).trans_eq
  ring

end UV.RelativeSoft.FlatPhoton