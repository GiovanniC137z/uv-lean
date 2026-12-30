import UV.WilsonTransportDerivative

/-! Endpoint terms in the parallel transporter produce the integrated
field strength, with the minus sign for the stated orientation. -/
noncomputable section
open Filter MeasureTheory UV.SectorPlane
namespace UV.LinkCurvature

def transporter (B : WilsonConnection) (x : OSFourSpace) (v : V) (h e : ℝ) :=
  Complex.exp (-Complex.I * e * line B x v h)

def covariant (B : WilsonConnection) (x : OSFourSpace) (u v : V) (h e : ℝ) :=
  deriv (fun s : ℝ => transporter B (x+s • u.val) v h e) 0 +
    Complex.I * e * transporter B x v h e * ((B (x+h • v.val) u.val-B x u.val:ℝ):ℂ)

def flux (B : WilsonConnection) (x : OSFourSpace) (u v : V) (h : ℝ) :=
  ∫ t in (0:ℝ)..h, gradient B (x+t • v.val) u v - gradient B (x+t • v.val) v u

theorem flux_eq {B : WilsonConnection} (hB : ContDiff ℝ 1 B)
    (x : OSFourSpace) (u v : V) (h : ℝ) :
    flux B x u v h =
    (∫ t in (0:ℝ)..h, gradient B (x+t • v.val) u v) - (B (x+h • v.val) u.val-B x u.val) := by
  have hc (i j : V) : Continuous (fun t : ℝ => gradient B (x+t • v.val) i j) :=
    (gradient_continuous hB i j).comp (continuous_const.add (continuous_id.smul continuous_const))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => component hB x v u t) ((hc v u).intervalIntegrable (μ:=volume) 0 h)
  rw [flux,intervalIntegral.integral_sub ((hc u v).intervalIntegrable _ _)
    ((hc v u).intervalIntegrable _ _),he,zero_smul,add_zero]

theorem mixed {B : WilsonConnection} (hB : ContDiff ℝ 1 B)
    (x : OSFourSpace) (u v : V) (h e : ℝ) :
    covariant B x u v h e = -Complex.I*e*transporter B x v h e*flux B x u v h := by
  have d := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (translated hB x u v h))
  have hd := (d.const_mul (-Complex.I * (e:ℂ))).cexp
  unfold covariant transporter
  simp only [Function.comp_def,Complex.ofRealCLM_apply,zero_smul,add_zero] at hd
  rw [hd.deriv,flux_eq hB]
  push_cast
  ring

theorem unit_modulus (B : WilsonConnection) (x : OSFourSpace) (v : V) (h e : ℝ) :
    ‖transporter B x v h e‖ = 1 := by
  simp [transporter,Complex.norm_exp,Complex.mul_re]

theorem positive_vertex {B : WilsonConnection} (hB : ContDiff ℝ 1 B)
    (x : OSFourSpace) (u v : V) (h e : ℝ) :
    ‖covariant B x u v h e‖^2 = e^2 * |flux B x u v h|^2 := by
  rw [mixed hB]
  simp [unit_modulus,mul_pow]

end UV.LinkCurvature
