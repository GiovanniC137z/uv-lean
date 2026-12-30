import UV.MovingProfile

/-! A compact bound on two fixed shapes controls all metrics and their second derivatives, including the transition. -/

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


def envelope (f : ℝ → ℝ) (M : ℝ) :=
  ∀ y∈Icc (0:ℝ) 2, f y≤M ∧ |deriv (deriv f) y|≤M

theorem shapes_bounded (D : Switch d u χ) : ∃ M : ℝ, 0<M ∧ envelope u M ∧ envelope (shape χ) M := by
  let W := fun f : ℝ → ℝ => fun y => |f y|+|deriv (deriv f) y|
  have wc {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (W f) :=
    hf.continuous.abs.add ((smooth_deriv hf).continuous_deriv le_rfl).abs
  obtain ⟨L,hL⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=2)).exists_bound_of_continuousOn
    ((wc D.smooth).add (wc (shape_smooth D))).continuousOn
  refine ⟨|L|+1,by positivity,?_⟩
  have hh (y) (hy : y∈Icc (0:ℝ) 2) :
      |u y|+|deriv (deriv u) y|+(|shape χ y|+|deriv (deriv (shape χ)) y|) ≤ |L|+1 :=
    (le_abs_self _).trans ((hL y hy).trans (by linarith [le_abs_self L]))
  constructor <;> intro y hy <;> constructor <;>
    linarith only [hh y hy, abs_nonneg (u y),abs_nonneg (deriv (deriv u) y),
      abs_nonneg (shape χ y), abs_nonneg (deriv (deriv (shape χ)) y),
      le_abs_self (u y), le_abs_self (shape χ y)]

theorem zoom_acceleration (D : Switch d u χ) (hh : 0<h) (hr : r∈Ioo (0:ℝ) d) :
    deriv (deriv (metric u χ h)) r = deriv (deriv (shape χ)) (r/h) := by
  let V := shape χ
  have H : ContDiff ℝ 2 V := shape_smooth D
  have C : metric u χ h =ᶠ[𝓝 r] fun y => h^2*V (y/h) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with y hy
    exact inner_shape D hh (Ioo_subset_Icc_self hy)
  have hd : deriv (fun y => h^2*V (y/h)) = fun y => h*deriv V (y/h) := by
    funext y
    have hz := (H.differentiable (by norm_num) (y/h)).hasDerivAt
    have ha := (hz.comp y ((hasDerivAt_id' y).div_const h)).const_mul (h^2)
    rw [show (fun y => h^2*V (y/h))=fun z => h^2*(V ∘ fun s => s/h) z by rfl,
        ha.deriv]
    field_simp
  have hz := ((smooth_deriv H).differentiable le_rfl (r/h)).hasDerivAt
  have ha := (hz.comp r ((hasDerivAt_id' r).div_const h)).const_mul h
  rw [C.deriv.deriv_eq,hd]
  change deriv (fun z => h*(deriv V ∘ fun s => s/h) z) r = deriv (deriv V) (r/h)
  rw [ha.deriv]
  field_simp

end UV.MovingCollar
