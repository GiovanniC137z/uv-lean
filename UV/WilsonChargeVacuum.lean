import UV.WilsonChargeInfinite
import UV.WilsonChargeDetLower

/-! Nonvanishing of the measured infinite-mode Wilson determinant. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset MeasureTheory Filter UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped Matrix.Norms.L2Operator Topology

private abbrev M := normalizedTorusVolume
def inverseBound (m w : ℝ) := 1+4*(1+w)/m
def lowerWeight (m w : ℝ) := Real.exp (-(1/2+(inverseBound m w)^2)*physicalBudget m w)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (mode : ι→TorusMode) (inject : Function.Injective mode)
variable {m w g : ℝ} (hm : 0<m) (hw : 0≤w) (hg : g∈Set.Icc (0:ℝ) 1) (h : Fin 4→ℝ)
  (hlen : ∀ j,1≤h j) {X : Fin 4→Bool→Torus→ℝ} (meas : ∀ j b,Measurable (X j b))
  (mom : ∀ j b (n : ℕ),MemLp (fun x => |X j b x|^n) 2 M)
  (rev : ∀ j x, X j false x = -X j true (x-wilsonAxisDisplacement j (h j)))

include inject hm hw hg hlen rev in
/-- A cutoff-independent bound for the inverse of the relative matrix,
whose principal block has been divided out on the outgoing slot. -/
theorem relative_inverse_bound (e : ℝ) :
    let A := sectionMark mode m w h meas mom 0 e
    IsUnit (1+(g:ℂ) • A) ∧ ‖(1+(g:ℂ) • A)⁻¹‖ ≤ inverseBound m w := by
  intro A
  let U := fun j => linkMatrix mode (meas j true) (wilsonAxisDisplacement j (h j)) e
  let D := fullSection mode m w g h U
  let T := kineticBlock w h U
  let P := principalSection mode m w
  let B := 1+(g:ℂ) • A
  have gap := measured_section_gap mode inject hm hw hg h (fun j => meas j true) e
  have dunit := (inverse_from_gap hm D gap.1).1
  have bound : ‖D⁻¹‖≤m⁻¹ := by
    rw [cstar_norm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hm.le)
    intro y
    simpa only [div_eq_mul_inv,mul_comm m⁻¹] using gap.2.2.2 (WithLp.ofLp y)
  have factor : P*B=D := relative_section_factor mode h meas mom rev hm hw g e
  have left : (D⁻¹*P)*B=1 := by rw [mul_assoc,factor,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp dunit)]
  have unit := mulVec_injective_iff_isUnit.mp (fun x y eq => by
    have q := congrArg (fun z => (D⁻¹*P) *ᵥ z) eq
    simpa only [mulVec_mulVec,left,one_mulVec] using q : Function.Injective B.mulVec)
  have invEq : B⁻¹ = 1-(g:ℂ) • (D⁻¹*T) := by
    rw [inv_eq_left_inv left]
    have q := nonsing_inv_mul D ((isUnit_iff_isUnit_det _).mp dunit)
    conv_lhs at q => rhs; change P+(g:ℂ) • T
    rw [mul_add,mul_smul_comm] at q
    exact eq_sub_of_add_eq q
  have kn := kinetic_opnorm hw h hlen U (fun j x => link_matrix_contraction mode inject _ _ e x)
  have oneBound : ‖(1:Matrix (Fin 4×ι) (Fin 4×ι) ℂ)‖≤1 := by
    rw [cstar_norm_def,map_one]
    exact ContinuousLinearMap.norm_id_le
  refine ⟨unit,?_⟩
  change ‖B⁻¹‖≤_
  rw [invEq]
  apply (norm_sub_le ..).trans
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg.1]
  unfold inverseBound
  rw [div_eq_inv_mul]
  exact add_le_add oneBound ((mul_le_of_le_one_left (norm_nonneg _) hg.2).trans
    ((norm_mul_le ..).trans (mul_le_mul bound kn (norm_nonneg _) (inv_nonneg.mpr hm.le))))

include inject hm hw hg hlen rev in
theorem physical_det_lower (e : ℝ) :
    let A := sectionMark mode m w h meas mom 0 e
    lowerWeight m w ≤ ‖regularizedDet ((g:ℂ) • A)‖ := by
  intro A
  have bound := relative_inverse_bound mode inject hm hw hg h hlen meas mom rev e
  have hs := physical_square_budget mode inject hm hw h hlen meas mom rev e
  have square : squareSum ((g:ℂ) • A) = g^2*squareSum A := by
    simp only [squareSum,Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sq_abs,Finset.mul_sum]
  apply regularized_det_lower _ bound.1 _ bound.2
  rw [square]
  exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (pow_le_one₀ hg.1 hg.2)).trans hs

/-- Real positive constants independent of the field, charge and cutoff. -/
def firstBound (m w : ℝ) := max 0 (wilson_first_weight_uniform m w).choose
def weightLower (m w : ℝ) := Real.exp (-firstBound m w)*lowerWeight m w
def weightUpper (m w : ℝ) := Real.exp (firstBound m w+physicalBudget m w/2)

theorem weight_lower_pos (m w : ℝ) : 0<weightLower m w :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

variable (support : ∀ j,h j∈Set.Icc (1:ℝ) 2)

include inject hm hw hg support rev in
theorem physical_cutoff_sandwich (e : ℝ) :
    let A := sectionMark mode m w h meas mom 0 e
    let a₁ := wilsonFirstWeight m w h (fun j b x => phaseMark 0 e (X j b x))
    let W := Complex.exp ((g:ℂ)*a₁)*regularizedDet ((g:ℂ) • A)
    W.im=0 ∧ weightLower m w ≤ W.re ∧ W.re≤weightUpper m w := by
  intro A a₁ W
  have b := (wilson_first_weight_uniform m w).choose_spec h support
    (fun j b x => phaseMark 0 e (X j b x)) (fun j b x => by simp [phase_mark_norm])
  have first : |g*a₁.re|≤firstBound m w := by
    rw [abs_mul,abs_of_nonneg hg.1]
    exact ((mul_le_of_le_one_left (abs_nonneg _) hg.2).trans (Complex.abs_re_le_norm _)).trans
      (b.trans (le_max_right ..))
  have expNorm : ‖Complex.exp ((g:ℂ)*a₁)‖ = Real.exp (g*a₁.re) := by
    rw [Complex.norm_exp,Complex.re_ofReal_mul]
  have pos := physical_restored_positive mode h meas mom rev inject hm hw hg e
  have eq : W=Complex.exp ((g:ℂ)*(a₁-A.trace))*(1+(g:ℂ) • A).det := by
    rw [show (g:ℂ)*(a₁-A.trace)=(g:ℂ)*a₁ + -((g:ℂ)*A.trace) by ring,Complex.exp_add]
    simp only [W,regularizedDet,trace_smul,smul_eq_mul]
    ring
  change (Complex.exp ((g:ℂ)*(a₁-A.trace))*(1+(g:ℂ) • A).det).im=0 ∧
    0<(Complex.exp ((g:ℂ)*(a₁-A.trace))*(1+(g:ℂ) • A).det).re at pos
  rw [←eq] at pos
  have nw : ‖W‖=W.re := by
    have he : (W.re:ℂ) = W := Complex.ext rfl (by simp [pos.1])
    calc ‖W‖ = ‖(W.re:ℂ)‖ := congrArg norm he.symm
         _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos.2]
  refine ⟨pos.1,?_,?_⟩ <;> rw [←nw,show ‖W‖=_ from norm_mul _ _,expNorm]
  · exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp first).1)
      (physical_det_lower mode inject hm hw hg h (fun j => (support j).1) meas mom rev e)
      (Real.exp_pos _).le (Real.exp_pos _).le
  · rw [weightUpper,Real.exp_add]
    apply mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp first).2) _ (norm_nonneg _) (Real.exp_pos _).le
    apply (regularized_det_bound _).trans (Real.exp_le_exp.mpr ?_)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have sq : squareSum ((g:ℂ) • A) = g^2*squareSum A := by
      simp only [squareSum,Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        mul_pow,sq_abs,Finset.mul_sum]
    rw [sq]
    exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (pow_le_one₀ hg.1 hg.2)).trans
      (physical_square_budget mode inject hm hw h (fun j => (support j).1) meas mom rev e)

include hm hw hg support rev in
/-- Every exhausting charged Fourier cutoff on the fixed torus has
the same strictly positive, uniformly bounded real vacuum weight. -/
theorem physical_full_positive (e : ℝ) :
    let A := fun s : Finset TorusMode => sectionMark (fun k : s => k.val) m w h meas mom 0 e
    let a₁ := wilsonFirstWeight m w h (fun j b x => phaseMark 0 e (X j b x))
    ∃ W : ℝ, Tendsto (fun s => Complex.exp ((g:ℂ)*a₁)*regularizedDet ((g:ℂ) • A s)) atTop
      (𝓝 (W:ℂ)) ∧ weightLower m w≤W ∧ W≤weightUpper m w := by
  intro A a₁
  obtain ⟨z,hz,_⟩ := physical_det_limit hm hw h (fun j => (support j).1) meas mom rev e g
  let W := Complex.exp ((g:ℂ)*a₁)*z
  have hh (s : Finset TorusMode) := physical_cutoff_sandwich (fun k : s => k.val)
    Subtype.val_injective hm hw hg h meas mom rev support e
  have him : W.im=0 := tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hz)
    (tendsto_const_nhds.congr fun s => (hh s).1.symm)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hz
  exact ⟨W.re,(show (W.re:ℂ)=W from Complex.ext rfl (by simp [him])).symm ▸ hz,
    ge_of_tendsto' hr (fun s => (hh s).2.1),le_of_tendsto' hr (fun s => (hh s).2.2)⟩

end UV.WilsonCharge
