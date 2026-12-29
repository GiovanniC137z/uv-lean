import UV.OpticalEndpointLightModes

/-! Real multiplication on the free joint position probability space, and complex modulus in that space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}

abbrev State (P:Measure Ω):=Lp ℂ 2 P

def positive (f:State P):State P:=
  ((Lp.memLp f).norm.mono' ((Complex.measurable_ofReal.comp (Lp.stronglyMeasurable f).norm.measurable).aestronglyMeasurable)
    (by filter_upwards with x;simp)).toLp (fun w=>(‖f w‖:ℂ))

theorem positive_at (f:State P):∀ᵐ w ∂P,positive f w=(‖f w‖:ℂ):=MemLp.coeFn_toLp _

theorem equal_size {g f:State P} (a:∀ᵐ w ∂P,‖g w‖=‖f w‖):‖g‖=‖f‖:=
  le_antisymm (Lp.norm_le_norm_of_ae_le (a.mono fun _ h=>h.le))
    (Lp.norm_le_norm_of_ae_le (a.mono fun _ h=>h.ge))

theorem positive_norm (f:State P):‖positive f‖=‖f‖:=by
  apply equal_size
  filter_upwards [positive_at f] with w h
  simp [h]

def mult (G:Ω→ℝ) (f:State P) (w:Ω):ℂ:=(G w:ℂ)*f w
theorem mult_meas (G:Ω→ℝ) (g:Measurable G) (f:State P):Measurable (mult G f):=
  (Complex.measurable_ofReal.comp g).mul (Lp.stronglyMeasurable f).measurable

structure Factor (P:Measure Ω) where
  G:Ω→ℝ
  g:Measurable G
  C:ℝ
  bound:∀ᵐ w ∂P,|G w|≤C
namespace Factor
variable (D:Factor P)
theorem size (f:State P):∀ᵐ w ∂P,‖mult D.G f w‖≤D.C*‖f w‖:=by
  filter_upwards [D.bound] with w a
  rw [mult,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right a (norm_nonneg _)

def action (f:State P):State P:=
  (((Lp.memLp f).norm.const_mul D.C).mono'
    (mult_meas _ D.g f).aestronglyMeasurable (D.size f)).toLp _

theorem action_at (f:State P):∀ᵐ w ∂P,D.action f w=mult D.G f w:=MemLp.coeFn_toLp _

def op:State P→L[ℂ]State P:=by
  let A:State P→ₗ[ℂ]State P:={
    toFun:=D.action
    map_add':=by
      intro f g
      apply Lp.ext
      filter_upwards [D.action_at (f+g),D.action_at f,D.action_at g,Lp.coeFn_add f g,
        Lp.coeFn_add (D.action f) (D.action g)] with w h i j a b
      rw [h,b,Pi.add_apply,i,j,mult,a,Pi.add_apply,mul_add];rfl
    map_smul':=by
      intro c f
      apply Lp.ext
      filter_upwards [D.action_at (c • f),D.action_at f,Lp.coeFn_smul c f,
        Lp.coeFn_smul c (D.action f)] with w h i a b
      rw [h,RingHom.id_apply,b,Pi.smul_apply,i,mult,a,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mult,mul_left_comm] }
  apply A.mkContinuous D.C
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [D.action_at f,D.size f] with w h a
  exact (congrArg norm h).le.trans a

theorem op_at (f:State P):∀ᵐ w ∂P,D.op f w=(D.G w:ℂ)*f w:=D.action_at _
theorem estimate (f:State P):‖D.op f‖≤D.C*‖f‖:=by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [D.op_at f,D.size f] with w h a
  exact (congrArg norm h).le.trans a
end Factor


end UV.RadialLight
