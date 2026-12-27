import UV.ZeroProfileSupport

/-! One actual Maxwell cosine at any nonzero reciprocal momentum
and any real amplitude lies in the uniform support. Normalization
uses the probability density exp(−x²)/√π for each raw coordinate. -/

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


set_option maxHeartbeats 1600000

variable (k : MeanZeroMode) (u : UnitVector V) (t : ℝ)

def pulse : Sample := fun i => if i.1=k then t*‖D.mom k‖/2 * u.val i.2.2 else 0

def realShape (r : ℝ) : Picture := fun i =>
  (exp (-r*‖D.mom k‖) * (sqrt 2*t/2 * u.val i)) • realTorusMode k

theorem raw_pulse (hu : ⟪D.mom k,u.val⟫ = 0) (i : Fin 4) :
    raw D k (osAxis i) (pulse D k u t) = sqrt 2*t/2 * u.val i := by
  let K := (ℝ ∙ D.mom k)ᗮ
  have hp : u.val ∈ K := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hu
  have hi := K.inner_starProjection_left_eq_right (osAxis i).val u.val
  rw [K.starProjection_eq_self_iff.mpr hp] at hi
  have he : ∑ a, (K.starProjection (osAxis i).val) a * u.val a = u.val i := by
    calc
      _ = ⟪K.starProjection (osAxis i).val,u.val⟫ := by
        simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,mul_comm]
      _ = u.val i := by rw [hi]; simp [osAxis,PiLp.inner_apply,EuclideanSpace.single_apply,RCLike.inner_apply]
  have hk : ‖D.mom k‖ ≠ 0 := norm_ne_zero_iff.mpr fun h =>
    k.property (D.mom_inj (h.trans D.zero.symm))
  unfold raw compressedGaussianPhoton
  rw [←he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [compressedMaxwellWeight,pulse,slot,ite_true,norm_one,K]
  field_simp <;> ring

theorem pulse_limit (hu : ⟪D.mom k,u.val⟫ = 0) (r : ℝ) :
    Tendsto (fun S => partialPicture D r S (pulse D k u t))
      atTop (𝓝 (realShape D k u t r)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({k} : Finset MeanZeroMode)] with S hS
  funext i
  unfold partialPicture
  rw [Finset.sum_eq_single_of_mem k (Finset.singleton_subset_iff.mp hS)]
  · rw [raw_pulse D k u t hu]; rfl
  intro l _ hl
  simp [raw,compressedGaussianPhoton,pulse,slot,hl]

theorem pulse_support (hu : ⟪D.mom k,u.val⟫ = 0) {r : ℝ} (hr : 0 < r)
    {δ : ℝ} (hd : 0 < δ) :
    commonGaussian 4 {X | ‖picture D r X - realShape D k u t r‖ < δ} ≠ 0 :=
  picture_support D hr _ _ (pulse_limit D k u t hu r) hd

def realize (s : ℝ) (P : Picture) (x : V) : V :=
  WithLp.toLp 2 fun i => s * P i (coverPoint (pull D x))

theorem realize_cosine (hk : 0 < k.val 0) (s r : ℝ) (x : V) :
    realize D s (realShape D k u t r) x =
      (s*t*exp (-r*‖D.mom k‖)*cos ⟪D.mom k,x⟫) • u.val := by
  have h₀ : firstActive k = 0 :=
    le_antisymm (Finset.min'_le (Finset.univ.filter (fun i => k.val i ≠ 0)) 0
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk.ne'⟩)) (Fin.zero_le _)
  ext i
  change s*((exp (-r*‖D.mom k‖)*(sqrt 2*t/2*u.val i)) • realTorusMode k)
    (coverPoint (pull D x)) = (s*t*exp (-r*‖D.mom k‖)*cos ⟪D.mom k,x⟫) * u.val i
  rw [ContinuousMap.smul_apply,smul_eq_mul, realTorusMode_cover_eq,modeOnCover,h₀,if_pos hk,phase,smul_eq_mul]
  have h := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  linear_combination (s*t*exp (-r*‖D.mom k‖)*u.val i*cos ⟪D.mom k,x⟫/2) * h

end UV.RelativeSoft.FlatPhoton