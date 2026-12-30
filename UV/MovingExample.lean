import UV.MovingProfile
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! An explicit smooth switch. The resulting profiles also meet the optional fixed outer derivative four. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.WeightedRadial UV.WeightedRadialSource UV.FreeSlopeTip
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
namespace UV.MovingCollar
variable {f F g ψ η : ℝ → ℝ} {h q E M K c b x r : ℝ}


variable {u χ : ℝ → ℝ} {d : ℝ}


def mix (s a b : ℝ) := (1-s)*a+s*b
def cut (y : ℝ) := mix (smoothTransition (y-1)) (y^2) 1
def outside (y : ℝ) := mix (smoothTransition (4*y-2)) (y^2) (y^4)

theorem mix_pos {a b : ℝ} (x : ℝ) (ha : 0<a) (hb : 0<b) : 0<mix (smoothTransition x) a b := by
  have h := smoothTransition.nonneg x
  rcases h.eq_or_lt with h|h
  · simpa [mix,←h] using ha
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr (smoothTransition.le_one _)) ha.le) (mul_pos h hb)

theorem example_switch : Switch (1/2) outside cut := by
  have h1 : ContDiff ℝ 2 (fun y : ℝ => smoothTransition (4*y-2)) :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h2 : ContDiff ℝ 2 (fun y : ℝ => smoothTransition (y-1)) :=
    smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨by norm_num,by norm_num,
    ((contDiff_const.sub h1).mul (contDiff_id.pow 2)).add (h1.mul (contDiff_id.pow 4)),
    ((contDiff_const.sub h2).mul (contDiff_id.pow 2)).add (h2.mul contDiff_const),
    ?_,fun y hy => mix_pos _ (sq_pos_of_pos hy.1) (pow_pos hy.1 _),?_,?_,?_,
    fun _ hy => mix_pos _ (sq_pos_of_pos hy) zero_lt_one⟩
  · intro y hy
    simp [outside,mix,smoothTransition.zero_of_nonpos (show 4*y-2≤0 by linarith [hy.2])]
  · simp [outside,mix]
  · intro y hy
    simp [cut,mix,smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.2)]
  · intro y hy
    simp [cut,mix,smoothTransition.one_of_one_le (show 1≤y-1 by linarith)]

theorem fixed_slope (hh : 0<h) (h1 : 2*h<1) : deriv (metric outside cut h) 1=4 := by
  have he : metric outside cut h =ᶠ[𝓝 (1:ℝ)] fun y => y^4 := by
    filter_upwards [Ioi_mem_nhds h1,Ioi_mem_nhds (by norm_num : (3:ℝ)/4<1)]
      with y (hy : 2*h<y) (hy' : 3/4<y)
    rw [same_outer example_switch hh hy.le]
    simp [outside,mix,smoothTransition.one_of_one_le (show 1≤4*y-2 by linarith)]
  rw [he.deriv_eq,(hasDerivAt_pow 4 (1:ℝ)).deriv]
  norm_num

end UV.MovingCollar
