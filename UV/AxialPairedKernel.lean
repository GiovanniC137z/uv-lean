import UV.AxialHeatPair

/-! A pointwise quadratic error for the paired radial kernel, summable over every nonzero integer. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}

variable {α β : Type} {a : ℝ}


theorem paired_kernel (hd : 0 < |d|) (hb : |b|≤|d| /2) (hr : r∈J) (hs : s∈J) :
    |K (d-b) r s+K (d- -b) r s-2*K d r s| ≤ 64*b^2/d^2 := by
  let z := collarDepth r
  let w := collarDepth s
  let V := Ioc 0 (min z w)
  have hi (x) : IntegrableOn (strip x z w) V :=
    (Continuous.continuousOn (by unfold strip;fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let D := fun v => strip (d-b) z w v+strip (d- -b) z w v-2*strip d z w v
  have hm : IntegrableOn D V := ((hi _).add (hi _)).sub ((hi _).const_mul 2)
  let C := 64*b^2/d^2
  have hp : 0≤C := by unfold C;positivity
  have h : (∫ v in V,|D v|) ≤ ∫ v in V,C*strip 0 z w v := by
    apply integral_mono_ae hm.abs ((hi 0).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have ht : 0≤z+w-2*v := by linarith [le_min_iff.mp hv.2]
    have he := shift_pair ht hd hb
    refine he.trans ?_
    apply mul_le_mul_of_nonneg_left _ hp
    rw [strip,abs_zero,neg_zero,zero_mul,exp_zero]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  have he : K (d-b) r s+K (d- -b) r s-2*K d r s = r^2*s^2*(∫ v in V,D v) := by
    have hh : IntegrableOn (fun v => strip (d-b) z w v+strip (d- -b) z w v) V :=
      (hi _).add (hi _)
    unfold D
    rw [integral_sub hh ((hi d).const_mul _),integral_const_mul,integral_add (hi _) (hi _)]
    dsimp only [V,z,w]
    simp only [strip_int _ (depth_pos hr) (depth_pos hs),K]
    ring
  rw [he,abs_mul,abs_of_nonneg (show 0≤r^2*s^2 by positivity)]
  refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans h) (by positivity)).trans ?_
  rw [integral_const_mul,mul_left_comm]
  exact mul_le_of_le_one_right hp (by
    dsimp only [V,z,w]
    rw [strip_int _ (depth_pos hr) (depth_pos hs)]
    exact K_le 0 hr hs)

theorem unit_l1 (x : RealRadialL2) (hx : ‖x‖=1) :
    (∫ r,|x r| ∂μ) ≤ 1 := by
  have hi : Integrable (fun r => (x r)^2) μ := (Lp.memLp x).integrable_sq
  have he : (∫ r,(x r)^2 ∂μ)=1 := by
    have h := real_inner_self_eq_norm_sq x
    rw [L2.inner_def,hx,one_pow] at h
    convert h using 1
    apply integral_congr_ae
    filter_upwards with r
    rw [sq]
    rfl
  have hl : Integrable (fun r => |x r|) μ := ((Lp.memLp x).integrable (by norm_num)).abs
  have hk := integral_mono (hl.const_mul 2) (hi.add (integrable_const (1:ℝ))) (fun r => by
    dsimp
    nlinarith [sq_nonneg (|x r| -1),sq_abs (x r)])
  simp only [Pi.add_apply] at hk
  rw [integral_const_mul,integral_add hi (integrable_const _),he] at hk
  norm_num [radialMeasure,volume_Ioc] at hk
  exact hk

end UV.AxialGreen
