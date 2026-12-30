import UV.MovingCost

/-! A smooth switch χ and one fixed outer extension u produce the entire family, with no h-dependent curvature hypothesis. Two continuous derivatives suffice. -/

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


structure Switch (d : ℝ) (u χ : ℝ → ℝ) : Prop where
  radius : 0<d
  compact : d≤1
  smooth : ContDiff ℝ 2 u
  smoothSwitch : ContDiff ℝ 2 χ
  base : ∀ y∈Icc (0:ℝ) d,u y=y^2
  outer : ∀ y∈Ioc (0:ℝ) 1,0<u y
  boundary : u 1=1
  small : ∀ y∈Icc (0:ℝ) 1,χ y=y^2
  large : ∀ y : ℝ,2≤y → χ y=1
  positive : ∀ y : ℝ,0<y → 0<χ y

def metric (u χ : ℝ → ℝ) (h y : ℝ) := u y*χ (y/h)
def shape (χ : ℝ → ℝ) (y : ℝ) := y^2*χ y

theorem smooth_deriv (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from hf)).2.2

theorem smooth_ac (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨L,hL⟩ := (isCompact_uIcc (a:=a) (b:=b)).exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  exact (convex_uIcc a b |>.lipschitzOnWith_of_nnnorm_deriv_le
    (C:=L.toNNReal) (fun x _ => hf.differentiable le_rfl x)
    (fun x hx => by
      change ‖deriv f x‖ ≤ (L.toNNReal:ℝ)
      exact (hL x hx).trans (le_coe_toNNReal L))).absolutelyContinuousOnInterval

variable (D : Switch d u χ)
include D

theorem metric_smooth (h : ℝ) : ContDiff ℝ 2 (metric u χ h) :=
  D.smooth.mul (D.smoothSwitch.comp (contDiff_id.div_const h))

theorem shape_smooth : ContDiff ℝ 2 (shape χ) :=
  (contDiff_id.pow 2).mul D.smoothSwitch

theorem metric_pos (hh : 0<h) (hr : r∈Ioc (0:ℝ) 1) : 0<metric u χ h r :=
  mul_pos (D.outer r hr) (D.positive _ (div_pos hr.1 hh))

theorem same_outer (hh : 0<h) (hr : 2*h≤r) : metric u χ h r=u r := by
  rw [metric,D.large _ ((le_div_iff₀ hh).mpr hr),mul_one]

theorem inner_shape (hh : 0<h) (hr : r∈Icc (0:ℝ) d) :
    metric u χ h r=h^2*shape χ (r/h) := by
  rw [metric,D.base r hr,shape]
  field_simp

theorem central (hh : 0<h) (hd : 2*h<d) (hr : r∈Icc (0:ℝ) h) :
    metric u χ h r=r^4/h^2 := by
  rw [metric,D.base r ⟨hr.1,by linarith [hr.2]⟩,D.small _ ⟨div_nonneg hr.1 hh.le,
    (div_le_one hh).mpr hr.2⟩]
  ring

theorem core_cost (hh : 0<h) (hd : 2*h<d) (hr : r∈Ioo (0:ℝ) h) :
    deriv (deriv (metric u χ h)) r ^ 2 / metric u χ h r=144/h^2 := by
  have hloc : metric u χ h =ᶠ[𝓝 r] fun y => y^4/h^2 := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with y hy
    exact central D hh hd (Ioo_subset_Icc_self hy)
  have hd1 : deriv (fun y : ℝ => y^4/h^2) = fun y => 4*y^3/h^2 := by
    funext y
    rw [((hasDerivAt_pow 4 y).div_const (h^2)).deriv]
    norm_num
  have hd2 := (((hasDerivAt_pow 3 r).const_mul (4:ℝ)).div_const (h^2)).deriv
  rw [hloc.deriv.deriv_eq,hloc.eq_of_nhds,hd1,hd2]
  norm_num
  field_simp [hr.1.ne']
  ring

end UV.MovingCollar
