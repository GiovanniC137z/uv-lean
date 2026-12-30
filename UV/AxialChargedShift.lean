import UV.AxialPairedKernel

/-! Off the zero harmonic the two heat variations have a summable quadratic majorant. -/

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


theorem pair_change (hd : 0 < |d|) (hb : |b|≤|d| /2)
    (x : RealRadialL2) (hx : ‖x‖=1) :
    change (d-b) d x+change (d- -b) d x ≤ 64*b^2/d^2 := by
  let C := 64*b^2/d^2
  have hp : 0≤C := by unfold C;positivity
  have hi : Integrable (fun r => |x r|) μ := ((Lp.memLp x).integrable (by norm_num)).abs
  have h (p : ℝ×ℝ) (hr : p.1∈J) (hs : p.2∈J) :
      (form (d-b) x x p-form d x x p)+(form (d- -b) x x p-form d x x p) ≤
        C*(|x p.1| * |x p.2|) := by
    let D := K (d-b) p.1 p.2+K (d- -b) p.1 p.2-2*K d p.1 p.2
    calc
      _ = D*(x p.1*x p.2) := by unfold D form;ring
      _ ≤ _ := by
        apply (le_abs_self _).trans
        rw [abs_mul,abs_mul]
        exact mul_le_mul_of_nonneg_right (paired_kernel hd hb hr hs) (by positivity)
  have hsub (u : ℝ) : Integrable (fun p => form u x x p-form d x x p)
      (radialMeasure.prod μ) := (form_int _ _ _).sub (form_int _ _ _)
  rw [change_eq,change_eq,form_pair,form_pair,form_pair,
    ←integral_sub (form_int _ _ _) (form_int _ _ _),
    ←integral_sub (form_int _ _ _) (form_int _ _ _),←integral_add (hsub _) (hsub _)]
  refine (integral_mono_ae ((hsub _).add (hsub _)) ((hi.mul_prod hi).const_mul C)
    (ae_pair.mono fun p hp => h p hp.1 hp.2)).trans ?_
  rw [integral_const_mul,integral_prod_mul (fun r => |x r|) (fun r => |x r|)]
  exact mul_le_of_le_one_right hp (mul_le_one₀ (unit_l1 x hx)
    (integral_nonneg fun _ => abs_nonneg _) (unit_l1 x hx))

def allowance (t : ℝ) := (64/10)*slopeBudget t + 2*(8/5)^2*bendBudget t

theorem nonzero_pair (ht : 0<t) (hd : 1 ≤ |d|) (hb : |b|≤1/2) :
    pair t d b ≤ allowance t*b^2*(1/d^2) := by
  have hp : 0 < |d| := by linarith
  have hg : |b| ≤ |d|/2 := by linarith
  let B := shiftBasis d
  obtain ⟨hs,hm⟩ := slope_mass B ht
  have h := hs.hasSum.mul_right (64*b^2/d^2)
  have hi : (F d-F (d-b))^2+(F d-F (d- -b))^2 ≤ 2*(8/5)^2*b^2*(1/d^2) := by
    have he (a : ℝ) (ha : |a|=|b|) : (F d-F (d-a))^2≤(8/5)^2*b^2*(1/d^2) := by
      have hh := F_lip hp (ha.trans_le hg)
      rw [ha] at hh
      have hk := pow_le_pow_left₀ (abs_nonneg _) hh 2
      rw [sq_abs,mul_pow,mul_pow,sq_abs] at hk
      refine hk.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity) ?_ (by decide))
        (by positivity))
      exact div_le_one_of_le₀ (by nlinarith [sq_abs d]) (sq_nonneg _)
    linarith only [he b rfl,he (-b) (abs_neg _)]
  refine (heat_pair_upper B ht h (fun i => mul_le_mul_of_nonneg_left
    (pair_change hp hg _ (B.basis.orthonormal.norm_eq_one i)) (slope_pos ht (eigen_pos B i)).le)).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_right hm (by positivity))
    (mul_le_mul_of_nonneg_left hi (bend_nn ht))).trans_eq (by unfold allowance;ring)

end UV.AxialGreen
