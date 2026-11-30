import UV.WilsonPhotonSpatialMarks

/-! The first electric-charge derivative of the cutoff-free measured Wilson
weight and its realization by the differentiated charged Fourier sections. -/
noncomputable section
namespace UV.WilsonCharge
open Filter MeasureTheory Matrix Set UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped Topology ENNReal
private abbrev M := normalizedTorusVolume
private abbrev Slot := FourierSpinSlot

variable (m w g : ℝ) (h : Fin 4→ℝ) {X : Fin 4→Bool→Torus→ℝ}
  (meas : ∀ j b, Measurable (X j b)) (mom : ∀ j b (n : ℕ), MemLp (fun x => |X j b x|^n) 2 M)

def chargeKernelMark (n : ℕ) (e : ℝ) : HSKernel Slot :=
  (g:ℂ) • physicalMarkHS m w h (fun j b => phaseLp (meas j b) (mom j b) n e)

def chargeTraceMark (X : Fin 4→Bool→Torus→ℝ) (n : ℕ) (e : ℝ) :=
  (g:ℂ)*wilsonFirstWeight m w h (fun j b x => phaseMark n e (X j b x))

def chargeWeight (e : ℝ) :=
  Complex.exp (chargeTraceMark m w g h X 0 e)*hsDet (chargeKernelMark m w g h meas mom 0 e)

theorem charge_weight_entry (e : ℝ) :
    matrixEntry (chargeKernelMark m w g h meas mom 0 e) =
      chargedKernel m w g h (fun j b x => phaseMark 0 e (X j b x)) := by
  funext i k
  rw [chargedKernel,sample_section_mark id m w h meas mom e]
  change (g:ℂ)*matrixEntry (physicalMarkHS m w h _) i k = _
  rw [full_mark_entry]
  rfl

include meas mom in
private theorem trace_derivative (n : ℕ) (e : ℝ) :
    HasDerivAt (chargeTraceMark m w g h X n) (chargeTraceMark m w g h X (n+1) e) e :=
  (restored_trace_derivative m w h X meas (fun j b k => (mom j b k).mono_exponent (by norm_num)) n e).const_mul _

theorem charge_kernel_derivative (n : ℕ) (e : ℝ) :
    HasDerivAt (chargeKernelMark m w g h meas mom n) (chargeKernelMark m w g h meas mom (n+1) e) e :=
  ((full_charge_marks m w h meas mom).1 n e).const_smul (g:ℂ)

/-- The actual regularized finite matrix weight, including its restored
trace, converges to this differentiable weight at every real charge. -/
theorem sample_weight_hs_limit (e : ℝ) :
    Tendsto (fun s => sampleWeight s m w g h (fun j b x => phaseMark 0 e (X j b x))) atTop
      (𝓝 (chargeWeight m w g h meas mom e)) := by
  let A := chargeKernelMark m w g h meas mom 0 e
  have conv := spin_section_limit (matrixEntry A) (hs_det_limit A)
  rw [show matrixEntry A=_ from charge_weight_entry m w g h meas mom e] at conv
  exact conv.const_mul _

/-- Complex Fréchet differentiation of the Fredholm part and the explicit
real derivative of the restored first trace give the full sample response. -/
theorem sample_weight_derivative (e : ℝ) :
    let A := chargeKernelMark m w g h meas mom
    let t := chargeTraceMark m w g h X
    HasDerivAt (chargeWeight m w g h meas mom)
      ((Complex.exp (t 0 e)*t 1 e)*hsDet (A 0 e) +
        Complex.exp (t 0 e)*hsFirstDerivative (A 0 e) (A 1 e)) e :=
  ((trace_derivative m w g h meas mom 0 e).cexp).mul
    (((hs_det_hasFDerivAt _).restrictScalars ℝ).comp_hasDerivAt e (charge_kernel_derivative m w g h meas mom 0 e))

/-- The first derivative of the physical cutoff determinant converges to
the derivative of the same cutoff-free weight, after adding the trace. -/
theorem sample_weight_derivative_limit (e : ℝ) :
    Tendsto (fun s => deriv (fun v => sampleWeight s m w g h (fun j b x => phaseMark 0 v (X j b x))) e)
      atTop (𝓝 (deriv (chargeWeight m w g h meas mom) e)) := by
  let A := chargeKernelMark m w g h meas mom
  let t := chargeTraceMark m w g h X
  let a := A 0 e
  let b := A 1 e
  let cut := fun (s : Finset Slot) (u : HSKernel Slot) => regularizedDet (hsSection s u)
  have same (s : Finset TorusMode) (v : ℝ) :
      sampleWeight s m w g h (fun j b x => phaseMark 0 v (X j b x)) =
        Complex.exp (t 0 v)*cut (spinBox s) (A 0 v) := by
    change _ = _ * sectionDet (matrixEntry (A 0 v)) (spinBox s)
    rw [spin_det,show matrixEntry (A 0 v)=_ from charge_weight_entry m w g h meas mom v]
    rfl
  have cutDer (s : Finset TorusMode) :
      deriv (fun v => sampleWeight s m w g h (fun j b x => phaseMark 0 v (X j b x))) e =
        (Complex.exp (t 0 e)*t 1 e)*cut (spinBox s) a +
          Complex.exp (t 0 e)*fderiv ℂ (cut (spinBox s)) a b := by
    simp only [same]
    exact (((trace_derivative m w g h meas mom 0 e).cexp).mul
      (((hs_cut_differentiable (spinBox s) a).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt e
        (charge_kernel_derivative m w g h meas mom 0 e))).deriv
  simp only [cutDer,(sample_weight_derivative m w g h meas mom e).deriv]
  exact (((hs_det_limit a).comp spin_exhaust).const_mul _).add
    (((hs_cut_derivative_limit a b).comp spin_exhaust).const_mul _)

end UV.WilsonCharge
