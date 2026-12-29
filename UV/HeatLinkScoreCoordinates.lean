import UV.HeatLinkScoreResponse

/-! Physical directions in the unnormalized torus L² metric. Both the free and damped norms are recovered from the active real Fourier slots. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton.Periodic
open UV.HeatBulk.Variation
variable {a m R : ℝ}
open UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell Harmonics Source Volume
variable (hr : 0 < R) (hR : 1 ≤ R) (ha : 0 < a) (hm : 0 < m) (e : ℝ)
  {f : Probe} (t : Transverse f)
open private frequency_ge_one from UV.HeatLinkMaxwellModes

def coordinates (c : MeanZeroMode → ℝ) (f : Probe) (i : ModeSlot 4) :=
  if i.2.1=0 then c i.1 * (f i.1) i.2.2 else 0

def value (c : MeanZeroMode → ℝ) (f : Probe) (k : MeanZeroMode) := c k ^ 2 * ‖f k‖^2

variable (c : MeanZeroMode → ℝ) (j : Summable (value c f))

theorem amount (k : MeanZeroMode) :
    (∑' i : Fin 2 × Fin 4, coordinates c f (k,i) ^ 2) = value c f k := by
  rw [tsum_fintype,Fintype.sum_prod_type,Finset.sum_eq_single (0:Fin 2)]
  · simp only [coordinates,if_true,mul_pow,←Finset.mul_sum,value,
      EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  · intro x _ hx
    simp [coordinates,hx]
  simp

include j
theorem actual_cost : Summable (fun i => coordinates c f i ^ 2) ∧
    free (coordinates c f) = ∑' k,value c f k := by
  have h : Summable (fun i => coordinates c f i ^ 2) :=
    (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun _ => summable_of_finite_support (Set.toFinite _),by simpa only [amount] using j⟩
  exact ⟨h,h.tsum_prod.trans (tsum_congr (amount c))⟩

include hr ha in
theorem filtered_cost :
    filtered a R (coordinates c f) =
      ∑' k,exp (-a*‖momentum R k‖)^2 * value c f k := by
  have h := cost_sum hr ha _ (actual_cost c j).1
  refine h.tsum_prod.trans (tsum_congr fun k => ?_)
  simp only [chargeCost,tsum_mul_left,amount,screen_read hr]

include t

omit j in
include hr in
theorem coordinate_mode (k : MeanZeroMode) :
    boundary R k (raw (coordinates c f)) = (c k/‖momentum R k‖) • f k := by
  have g : (ℝ ∙ phaseVector k)ᗮ.starProjection (f k) = f k :=
    Submodule.starProjection_eq_self_iff.mpr
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (t k))
  have q : (WithLp.toLp 2 (fun i => raw (coordinates c f) (slot k i)) : V) =
      (c k/√2) • f k := by
    ext i
    simp only [raw,coordinates,slot,if_true,PiLp.toLp_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [boundary,boundaryVector,q,map_smul,g,smul_smul,smul_smul,
    frequency_norm,momentum_norm hr]
  congr 1
  have z : latticeFrequency k ≠ 0 :=
    ne_of_gt (zero_lt_one.trans_le (frequency_ge_one k))
  field_simp

theorem physical_direction (k : MeanZeroMode) (l : Fin 4) :
    (∫ x,(read hr ha (coordinates c f)).A x l * mode hr k x ∂cellVolume (frame hr)) =
      exp (-a*‖momentum R k‖) * (c k/‖momentum R k‖) * f k l := by
  unfold Variation.read
  rw [sampled_mode hr ha k _ (raw_regular _ (actual_cost c j).1),coordinate_mode hr t c k,
    PiLp.smul_apply,smul_eq_mul,mul_assoc]


end UV.HeatBulk.Score
