import UV.ShellHeatGaussian
import UV.ShellRotationFrame
import UV.RadialSingletNeumann

noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Real RadialSinglet ShellTailTest
open scoped RealInnerProductSpace

variable (K : Neumann 248)

def north (r : ℝ) : V 248 := r • (direction 246 0).val
def turn (r θ : ℝ) : V 248 := r • (rotated 246 θ).val

theorem chord (r θ : ℝ) :
    ‖north r - turn r θ‖^2 = 2*r^2*(1-cos θ) := by
  rw [north,turn,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    (direction 246 0).property,(rotated 246 θ).property,Real.norm_eq_abs,mul_one,sq_abs]
  simp only [rotated,inner_add_right,real_inner_smul_right,orthogonal,real_inner_self_eq_norm_sq,
    (direction 246 0).property]
  ring

def angleMass := ∫ θ in (0:ℝ)..π, sin θ ^ 246

theorem angle_pos : 0 < angleMass := by
  obtain ⟨l,u,hl,_,h⟩ := angularGaussian_bounds
  have := (h 0 le_rfl).1
  simp [angularGaussian] at this
  exact hl.trans_le this

def meridian (t r θ : ℝ) := (vol 248/angleMass)*K.p t (north r) (turn r θ)
def singlet := polarAverage (meridian K)
def allStates (t r : ℝ) := vol 248*K.p t (north r) (north r)

theorem meridian_cont {t : ℝ} (ht : 0 < t) :
    Continuous (Function.uncurry (meridian K t)) := by
  have hc : Continuous (fun x : ℝ × ℝ => (north x.1,turn x.1 x.2)) := by
    simp only [north,turn,rotated]
    fun_prop
  exact continuous_const.mul ((K.spatial ht).comp hc)

theorem singlet_cont {t : ℝ} (ht : 0 < t) : Continuous (singlet K t) := by
  have he : singlet K t = fun r => ∫ θ in Icc (0:ℝ) π, sin θ ^ 246 * meridian K t r θ := by
    ext r
    rw [singlet,polarAverage,intervalIntegral.integral_of_le pi_pos.le,integral_Icc_eq_integral_Ioc]
  rw [he]
  exact continuous_parametric_integral_of_continuous (f:=fun r θ => sin θ ^ 246 * meridian K t r θ)
    ((by fun_prop : Continuous (fun z : ℝ × ℝ => sin z.2 ^ 246)).mul (meridian_cont K ht)) isCompact_Icc

theorem axis_ball {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) : north r ∈ B 248 := by
  rw [memB,north,norm_smul,(direction 246 0).property,mul_one,Real.norm_of_nonneg hr.1.le]
  exact hr.2

theorem turn_ball {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (θ : ℝ) : turn r θ ∈ B 248 := by
  rw [memB,turn,norm_smul,(rotated 246 θ).property,mul_one,Real.norm_of_nonneg hr.1.le]
  exact hr.2

theorem dimension_power {t : ℝ} (ht : 0 < t) : t^(-N 248) = (t^124)⁻¹ := by
  rw [Real.rpow_neg ht.le,show N 248 = ((124:ℕ):ℝ) by norm_num [N],Real.rpow_natCast]

theorem singlet_diagonal : DiagonalBounds (singlet K) radialProfile := by
  obtain ⟨C,hC,hb⟩ := K.gaussian_upper (by decide)
  have hv := vol_pos 248
  have ha := angle_pos
  have hm : 0 < massG 248 := by unfold massG; positivity
  have hd : 0 < vol 248/angleMass := by positivity
  apply polarAverage_diagonal_bounds
    (mul_pos hd (inv_pos.mpr hm)) (mul_pos hd hC) (k₁:=1) (k₂:=1/4) (by norm_num) (by norm_num)
  · exact fun _ ht => (singlet_cont K ht.1).aestronglyMeasurable
  · exact fun _ ht r _ => ((meridian_cont K ht.1).comp (continuous_const.prodMk continuous_id)).continuousOn
  intro t ht r hr θ _
  have hh := K.free_lower (axis_ball hr) (turn_ball hr θ) ht.1
  have hu := hb t ht _ (axis_ball hr) _ (turn_ball hr θ)
  rw [G,chord,dimension_power ht.1,show -(2*r^2*(1-cos θ))/(4*t) =
    -(1*(r^2/t))*((1-cos θ)/2) by ring] at hh
  rw [chord,dimension_power ht.1,show -(2*r^2*(1-cos θ))/(16*t) =
    -(1/4*(r^2/t))*((1-cos θ)/2) by ring] at hu
  rw [meridian,mul_assoc,mul_assoc (vol 248/angleMass) C]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hd.le
    rw [inv_mul_eq_div,div_le_iff₀ hm]
    exact hh
  exact mul_le_mul_of_nonneg_left hu hd.le

theorem radial_cost : HeatOrder (radialTrace (singlet K)) 2 1 :=
  singlet_heat_order (singlet_diagonal K)

end UV.ShellHeat
