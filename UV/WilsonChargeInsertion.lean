import UV.WilsonChargePhase
import UV.ContinueWilsonTorusHS

/-! The strong charge derivatives of the translated Wilson kernel in
the Hilbert–Schmidt norm of the measured torus. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory UV.ExtendCurvaturePotential UV.SectorPlane.WilsonKernel
open scoped ENNReal

private abbrev M := normalizedTorusVolume
abbrev KernelL2 := Lp ℂ 2 (M.prod M)

private instance torus_right_invariant : M.IsAddRightInvariant := by
  unfold M normalizedTorusVolume
  infer_instance

private theorem kernel_mem (K f : WilsonTorusL2) (a : Torus) :
    MemLp (fun z : Torus×Torus => wilsonTranslatedKernel K f a z.1 z.2) 2 (M.prod M) :=
  (memLp_two_iff_integrable_sq_norm (wilsonSquareKernel K f a).measurable.aestronglyMeasurable).mpr
    (wilsonSquareKernel K f a).square

private def kernelValue (K f : WilsonTorusL2) (a : Torus) : KernelL2 := (kernel_mem K f a).toLp _

theorem shifted_kernel_norm (K f : WilsonTorusL2) (a : Torus) : ‖kernelValue K f a‖=‖K‖*‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [l2_norm_square,mul_pow,←wilson_shifted_kernel_square K f a]
  apply integral_congr_ae
  filter_upwards [(kernel_mem K f a).coeFn_toLp] with z hz
  change ‖(kernelValue K f a) z‖^2=‖wilsonTranslatedKernel K f a z.1 z.2‖^2
  rw [show (kernelValue K f a) z=wilsonTranslatedKernel K f a z.1 z.2 from hz]

private theorem pullback {p : Torus→Prop} (a : Torus) (h : ∀ᵐ x ∂M,p x) :
    ∀ᵐ z ∂(M.prod M),p (z.2-a) := by
  have q : ∀ᵐ y ∂M,p (y+-a) := (measurePreserving_add_right M (-a)).quasiMeasurePreserving.ae h
  simpa only [sub_eq_add_neg] using (Measure.quasiMeasurePreserving_snd (μ:=M)).ae q

/-- The torus insertion as a continuous linear map from its actual phase
coefficient to the square-integrable kernel of the resulting operator. -/
def insertion (K : WilsonTorusL2) (a : Torus) : WilsonTorusL2 →L[ℝ] KernelL2 :=
  LinearMap.mkContinuous ({
    toFun := fun f => kernelValue K f a
    map_add' := fun f g => by
      apply Lp.ext
      filter_upwards [(kernel_mem K (f+g) a).coeFn_toLp,Lp.coeFn_add (kernelValue K f a) (kernelValue K g a),
        (kernel_mem K f a).coeFn_toLp,(kernel_mem K g a).coeFn_toLp,pullback a (Lp.coeFn_add f g)] with z h1 h2 h3 h4 h5
      change kernelValue K (f+g) a z = (kernelValue K f a+kernelValue K g a) z
      rw [h2,Pi.add_apply,show kernelValue K (f+g) a z=_ from h1,show kernelValue K f a z=_ from h3,show kernelValue K g a z=_ from h4]
      dsimp only [wilsonTranslatedKernel]
      rw [h5,Pi.add_apply,mul_add]
    map_smul' := fun c f => by
      apply Lp.ext
      filter_upwards [(kernel_mem K (c • f) a).coeFn_toLp,Lp.coeFn_smul c (kernelValue K f a),
        (kernel_mem K f a).coeFn_toLp,pullback a (Lp.coeFn_smul c f)] with z h1 h2 h3 h4
      change kernelValue K (c • f) a z = (c • kernelValue K f a) z
      rw [h2,Pi.smul_apply,show kernelValue K (c • f) a z=_ from h1,show kernelValue K f a z=_ from h3]
      dsimp only [wilsonTranslatedKernel]
      rw [h4,Pi.smul_apply,Complex.real_smul,Complex.real_smul]
      ring } : WilsonTorusL2 →ₗ[ℝ] KernelL2) ‖K‖ fun f => (shifted_kernel_norm K f a).le

/-- In the Hilbert–Schmidt kernel norm, differentiation puts each
successive phase mark into the same uncut reference convolution and
the same translated Wilson insertion. -/
theorem insertion_smooth (K : WilsonTorusL2) (a : Torus) {X : Torus→ℝ} (hX : Measurable X)
    (mom : ∀ n : ℕ,MemLp (fun y => |X y|^n) 2 M) :
    let Y := fun n e => insertion K a (phaseLp hX mom n e)
    ContDiff ℝ (⊤:ℕ∞) (Y 0) ∧ (∀ n, iteratedDeriv n (Y 0) = Y n) ∧
      (∀ n e,‖Y n e‖=‖K‖*‖phaseLp hX mom n e‖) := by
  intro Y
  have h (n : ℕ) (e : ℝ) : HasDerivAt (Y n) (Y (n+1) e) e :=
    (insertion K a).hasFDerivAt.comp_hasDerivAt e (charge_derivative hX mom n e)
  refine ⟨(insertion K a).contDiff.comp (smooth_wilson_phase hX mom).1,?_,fun n e => shifted_kernel_norm K _ a⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun e => (h n e).deriv


/-- The squared derivative norm is the Hilbert–Schmidt sum of the
marked physical operator in every countable Hilbert basis. -/
theorem insertion_derivative_hs {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ WilsonTorusL2)
    (K : WilsonTorusL2) (a : Torus) {X : Torus→ℝ} (hX : Measurable X)
    (mom : ∀ n : ℕ,MemLp (fun y => |X y|^n) 2 M) (n : ℕ) (e : ℝ) :
    let F := phaseLp hX mom
    let op := operator M (wilsonSquareKernel K (F n e) a)
    (∑' i, ENNReal.ofReal (‖op (b i)‖^2)) =
      ENNReal.ofReal (‖iteratedDeriv n (fun t => insertion K a (F 0 t)) e‖^2) := by
  intro F op
  have smooth := insertion_smooth K a hX mom
  rw [smooth.2.1 n,smooth.2.2 n e,mul_pow]
  exact wilson_shifted_operator_hs b K (F n e) a


theorem restored_trace_derivative (m w : ℝ) (h : Fin 4→ℝ) (X : Fin 4→Bool→Torus→ℝ)
    (meas : ∀ j b,Measurable (X j b)) (mom : ∀ j b (n : ℕ),MemLp (fun y => |X j b y|^n) 1 M)
    (n : ℕ) (e : ℝ) :
    HasDerivAt (fun t => wilsonFirstWeight m w h (fun j b x => phaseMark n t (X j b x)))
      (wilsonFirstWeight m w h (fun j b x => phaseMark (n+1) e (X j b x))) e := by
  apply HasDerivAt.fun_sum
  intro j _
  exact ((phase_mean_derivative (meas j true) (mom j true) n e).add
    (phase_mean_derivative (meas j false) (mom j false) n e)).const_mul _

/-- Real-charge derivatives of the restored first trace of the reference
inverse, with the displaced physical kernel, spin coefficient, and both
orientations kept. At charge zero these derivatives insert the bare
powers of the same torus interval. -/
theorem restored_trace_smooth (m w : ℝ) (h : Fin 4→ℝ) (X : Fin 4→Bool→Torus→ℝ)
    (meas : ∀ j b,Measurable (X j b)) (mom : ∀ j b (n : ℕ),MemLp (fun y => |X j b y|^n) 1 M) :
    let A := fun n e => wilsonFirstWeight m w h (fun j b x => phaseMark n e (X j b x))
    ContDiff ℝ (⊤:ℕ∞) (A 0) ∧ (∀ n,iteratedDeriv n (A 0)=A n) ∧
      ∀ n,iteratedDeriv n (A 0) 0 = wilsonFirstWeight m w h (fun j b x => (-Complex.I*(X j b x:ℂ))^n) := by
  intro A
  have d := restored_trace_derivative m w h X meas mom
  have D (n : ℕ) : iteratedDeriv n (A 0)=A n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun e => (d n e).deriv
  refine ⟨contDiff_iff_iteratedDeriv.mpr ⟨fun n _ => ?_,fun n _ => ?_⟩,D,fun n => ?_⟩
  · rw [D]; exact continuous_iff_continuousAt.mpr fun e => (d n e).continuousAt
  · rw [D]; exact fun e => (d n e).differentiableAt
  · rw [D]
    simp only [A,phaseMark, Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
    rfl

end UV.WilsonCharge
