import UV.PairDiracSymbol

/-! A Cauchy envelope that also integrates in the open spectral
parameter after any one mark. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator

def ray (x : ℝ) := (Real.sqrt (1+x^2))⁻¹
def envelope (x : ℝ) (k : Momentum) := ray (x-‖k‖)+ray (x- -‖k‖)

theorem ray_pos (x : ℝ) : 0<ray x := by unfold ray;positivity
theorem ray_sq (x : ℝ) : (ray x)^2=(1+x^2)⁻¹ := by
  rw [ray,inv_pow,Real.sq_sqrt (by positivity)]

theorem ray_le (x : ℝ) : ray x ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [ray_sq,one_pow]
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])

theorem rim_abs (x p : ℝ) (s : Bool) :
    ‖rim x s-(p:ℂ)‖⁻¹=ray (x-p) := by
  have he : ‖rim x s-(p:ℂ)‖^2=1+(x-p)^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [sub_re,sub_im,ofReal_im,ofReal_re,rim,point_im,point_re]
    cases s <;> norm_num <;> ring
  rw [ray,← he,Real.sqrt_sq (norm_nonneg _)]

theorem charge_triangle (z n : ℂ) :
    ‖z‖ + ‖n‖ ≤ ‖z-n‖+‖z+n‖ := by
  have h₁ := norm_add_le (z-n) (z+n)
  have h₂ := norm_sub_le (z+n) (z-n)
  rw [show z-n+(z+n)=2*z by ring,norm_mul,Complex.norm_ofNat] at h₁
  rw [show z+n-(z-n)=2*n by ring,norm_mul,Complex.norm_ofNat] at h₂
  linarith

theorem kernel_bound (z : Line) (p : Momentum) : ‖kernel z p‖≤envelope z.1 p := by
  let a := param z-(‖p‖:ℂ)
  let b := param z-↑(-‖p‖:ℝ)
  have ha : 0<‖a‖ := norm_pos_iff.mpr (no_zero _ _ _)
  have hb : 0<‖b‖ := norm_pos_iff.mpr (no_zero _ _ _)
  have hn : ‖numerator z p‖≤‖a‖+‖b‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_one,mul_one,slash_norm]
    simpa [a,b,Complex.norm_real,sub_neg_eq_add] using charge_triangle (param z) (‖p‖:ℂ)
  rw [kernel,norm_smul,norm_inv,denom,norm_mul,envelope,
    ← rim_abs _ _ z.2,← rim_abs _ _ z.2]
  change (‖a‖*‖b‖)⁻¹*‖numerator z p‖ ≤ ‖a‖⁻¹+‖b‖⁻¹
  rw [inv_mul_le_iff₀ (by positivity)]
  field_simp
  linarith

theorem kernel_two (z : Line) (p : Momentum) : ‖kernel z p‖≤2 :=
  (kernel_bound z p).trans ((add_le_add (ray_le _) (ray_le _)).trans_eq (by norm_num))

theorem fixed_bound (p : Momentum) : ‖kernel fixed p‖≤2*ray ‖p‖ := by
  apply (kernel_bound _ _).trans
  simp [fixed,envelope,ray,two_mul]

end UV.PairPlane.Diagonal
