import UV.WilsonChargeWeightDerivative

/-! An integrable bound for the first real charge response, uniform over
the complete spatial support of the compact model and all real charge. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Matrix Finset Filter Set Real UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ENNReal Topology
private abbrev M := normalizedTorusVolume

def slotSize (X : Torus→ℝ) := 1+∫ x,X x^2 ∂M
def intervalSize (X : Fin 4→Bool→Torus→ℝ) := ∑ j,(slotSize (X j true)+slotSize (X j false))

theorem slot_size_pos (X : Torus→ℝ) : 0<slotSize X := by
  unfold slotSize
  linarith only [integral_nonneg (μ:=M) (fun x => sq_nonneg (X x))]

private theorem slot_marks {X : Torus→ℝ} (hx : Measurable X) (mom : ∀ n : ℕ,MemLp (fun x => |X x|^n) 2 M) (e : ℝ) :
    ‖phaseLp hx mom 0 e‖≤1 ∧ ‖∫ x,phaseMark 0 e (X x) ∂M‖≤1 ∧
      ‖phaseLp hx mom 1 e‖≤slotSize X ∧ ‖∫ x,phaseMark 1 e (X x) ∂M‖≤slotSize X := by
  have eq (n : ℕ) : ‖phaseLp hx mom n e‖^2 = ∫ x,(|X x|^n)^2 ∂M := by
    rw [UV.SectorPlane.WilsonKernel.l2_norm_square]
    apply integral_congr_ae
    filter_upwards [show (⇑(phaseLp hx mom n e):Torus→ℂ) =ᵐ[M] (fun x => phaseMark n e (X x)) from MemLp.coeFn_toLp _] with x h
    rw [h,phase_mark_norm]
  have one := eq 0
  simp at one
  have n1 := eq 1
  simp only [pow_one,sq_abs] at n1
  have square : Integrable (fun x => X x^2) M := by simpa only [pow_one,sq_abs] using (mom 1).integrable_sq
  have absI : Integrable (fun x => |X x|) M := by
    simpa only [pow_one] using (mom 1).integrable (by norm_num)
  refine ⟨by rcases one with h | h <;> linarith only [h],?_,?_,?_⟩
  · apply (norm_integral_le_of_norm_le_const (C:=1) (μ:=M) (ae_of_all _ (fun x => (phase_mark_norm 0 e (X x)).le.trans (by simp)))).trans_eq
    simp
  · unfold slotSize
    nlinarith only [n1,sq_nonneg (‖phaseLp hx mom 1 e‖-1/2)]
  · apply (norm_integral_le_integral_norm _).trans
    simp only [phase_mark_norm,pow_one]
    calc
      _ ≤ ∫ x,1+X x^2 ∂M := integral_mono absI ((integrable_const _).add square)
        (fun x => by nlinarith only [sq_nonneg (|X x|-1/2),sq_abs (X x)])
      _ = _ := by simp [integral_add (integrable_const _) square,slotSize]

private theorem uniform_trace_slot (m w : ℝ) : ∃ C : ℝ,0≤C ∧ ∀ l∈Icc (1:ℝ) 2,
    ‖((-2*w*wilsonDisplacedKernel l/(m+4*w):ℝ):ℂ)‖≤C := by
  obtain ⟨K,hK⟩ := wilson_displaced_bounded
  refine ⟨|-2*w/(m+4*w)| *max 0 K,by positivity,?_⟩
  intro l hl
  rw [Complex.norm_real,Real.norm_eq_abs,show -2*w*wilsonDisplacedKernel l/(m+4*w)=
    (-2*w/(m+4*w))*wilsonDisplacedKernel l by ring,abs_mul]
  exact mul_le_mul_of_nonneg_left ((hK l hl).trans (le_max_right ..)) (abs_nonneg _)

def sumB (B : Fin 4→Bool→ℝ) := ∑ j,(B j true+B j false)

theorem charge_mark_majorants (m w g : ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀ (h : Fin 4→ℝ), (∀ j,h j∈Icc (1:ℝ) 2) →
      ∀ {X : Fin 4→Bool→Torus→ℝ} (meas : ∀ j b,Measurable (X j b))
        (mom : ∀ j b (n : ℕ),MemLp (fun x => |X j b x|^n) 2 M) (e : ℝ),
      let A := chargeKernelMark m w g h meas mom
      let t := chargeTraceMark m w g h X
      ∀ (n : ℕ) (B : Fin 4→Bool→ℝ),
        (∀ j b,‖phaseLp (meas j b) (mom j b) n e‖≤B j b) →
        (∀ j b,‖∫ x,phaseMark n e (X j b x) ∂M‖≤B j b) →
        ‖A n e‖≤C*sumB B ∧ ‖t n e‖≤C*sumB B := by
  obtain ⟨K,hK,hHop⟩ := uniform_fourier_leg m w
  obtain ⟨T,hT,hTr⟩ := uniform_trace_slot m w
  let D := max K T
  let C := |g| *D
  have hD : 0≤D := hK.trans (le_max_left ..)
  refine ⟨C,mul_nonneg (abs_nonneg _) hD,?_⟩
  intro h hh X meas mom e A t n B hb hm
  have hk (j : Fin 4) (b : Bool) (a : ℝ) :
      ‖fourierLeg m w j a (wilsonVisitSpin j (if b then 1 else -1) (h j) w)
        (phaseLp (meas j b) (mom j b) n e)‖≤ D*B j b :=
    (hHop j b _ (hh j) a _).trans (mul_le_mul (le_max_left ..) (hb j b) (norm_nonneg _) hD)
  have kt (j : Fin 4) : ‖((-2*w*wilsonDisplacedKernel (h j)/(m+4*w):ℝ):ℂ)‖≤D :=
    (hTr _ (hh j)).trans (le_max_right ..)
  have sumle (f : Fin 4→ℝ) (hhf : ∀ j,f j≤D*(B j true+B j false)) : (∑ j,f j)≤D*sumB B := by
    simpa only [sumB,mul_sum] using sum_le_sum (fun j _ => hhf j)
  constructor
  · rw [show ‖A n e‖=|g| *‖physicalMarkHS m w h (fun j b => phaseLp (meas j b) (mom j b) n e)‖ by simp only [A,chargeKernelMark,norm_smul,Complex.norm_real,Real.norm_eq_abs],
        show C*sumB B=|g| *(D*sumB B) by dsimp [C]; ring]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (norm_sum_le _ _).trans (sumle _ _)
    intro j
    exact (norm_add_le ..).trans ((add_le_add (hk j true _) (hk j false _)).trans_eq (mul_add ..).symm)
  · rw [show ‖t n e‖=|g| *‖wilsonFirstWeight m w h (fun j b x => phaseMark n e (X j b x))‖ by simp [t,chargeTraceMark],
        show C*sumB B=|g| *(D*sumB B) by dsimp [C]; ring]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (norm_sum_le _ _).trans (sumle _ _)
    intro j
    rw [norm_mul]
    exact mul_le_mul (kt j) ((norm_add_le ..).trans (add_le_add (hm j true) (hm j false))) (norm_nonneg _) hD

private theorem uniform_marks (m w g : ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀ (h : Fin 4→ℝ), (∀ j,h j∈Icc (1:ℝ) 2) →
      ∀ {X : Fin 4→Bool→Torus→ℝ} (meas : ∀ j b,Measurable (X j b))
        (mom : ∀ j b (n : ℕ),MemLp (fun x => |X j b x|^n) 2 M) (e : ℝ),
      let A := chargeKernelMark m w g h meas mom
      let t := chargeTraceMark m w g h X
      ‖A 0 e‖ ≤ 8*C ∧ ‖t 0 e‖≤8*C ∧ ‖A 1 e‖≤C*intervalSize X ∧ ‖t 1 e‖≤C*intervalSize X := by
  obtain ⟨C,hC,gen⟩ := charge_mark_majorants m w g
  refine ⟨C,hC,?_⟩
  intro h hh X meas mom e A t
  have z := gen h hh meas mom e 0 (fun _ _ => 1) (fun j b => (slot_marks (meas j b) (mom j b) e).1)
    (fun j b => (slot_marks (meas j b) (mom j b) e).2.1)
  have o := gen h hh meas mom e 1 (fun j b => slotSize (X j b)) (fun j b => (slot_marks (meas j b) (mom j b) e).2.2.1)
    (fun j b => (slot_marks (meas j b) (mom j b) e).2.2.2)
  have sz : sumB (fun _ _ => 1)=8 := by norm_num [sumB,Fin.sum_univ_succ]
  rw [sz,mul_comm C 8] at z
  exact ⟨z.1,z.2,o.1,o.2⟩

/-- The derivative grows at most linearly in the sum of the eight
spatial second moments. Its coefficient is independent of the sample,
the length quadruple, and the real electric charge. -/
theorem uniform_weight_derivative (m w g : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (h : Fin 4→ℝ), (∀ j,h j∈Icc (1:ℝ) 2) →
      ∀ {X : Fin 4→Bool→Torus→ℝ} (meas : ∀ j b,Measurable (X j b))
        (mom : ∀ j b (n : ℕ),MemLp (fun x => |X j b x|^n) 2 M) (e : ℝ),
        ‖deriv (chargeWeight m w g h meas mom) e‖ ≤ C*intervalSize X := by
  obtain ⟨B,hB,h⟩ := uniform_marks m w g
  let R := 8*B
  let E := Real.exp R
  let F := Real.exp ((R+1)^2/2)
  refine ⟨2*E*F*B,by dsimp [E,F]; positivity,?_⟩
  intro l hl X meas mom e
  let A := chargeKernelMark m w g l meas mom
  let t := chargeTraceMark m w g l X
  obtain ⟨a0,t0,a1,t1⟩ := h l hl meas mom e
  have expB : ‖Complex.exp (t 0 e)‖≤E := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (((Complex.re_le_norm _).trans t0))
  have exponent : (‖A 0 e‖+1)^2/2≤(R+1)^2/2 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (add_le_add_right a0 1) 2) (by norm_num)
  have detB : ‖hsDet (A 0 e)‖≤F := (hs_det_bound _).trans (Real.exp_le_exp.mpr (le_trans
    (by nlinarith only [norm_nonneg (A 0 e)] : ‖A 0 e‖^2/2≤(‖A 0 e‖+1)^2/2) exponent))
  have derB : ‖hsFirstDerivative (A 0 e) (A 1 e)‖≤F*(B*intervalSize X) :=
    (hs_direction_bound _ _).trans (mul_le_mul (Real.exp_le_exp.mpr exponent) a1 (norm_nonneg _) (Real.exp_pos _).le)
  have N : 0≤B*intervalSize X := (norm_nonneg _).trans a1
  rw [(sample_weight_derivative m w g l meas mom e).deriv]
  apply (norm_add_le ..).trans
  simp only [norm_mul]
  have p := mul_le_mul (mul_le_mul expB t1 (norm_nonneg _) (Real.exp_pos _).le) detB
      (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le N)
  have q := mul_le_mul expB derB (norm_nonneg _) (Real.exp_pos _).le
  exact (add_le_add p q).trans_eq (by ring)

end UV.WilsonCharge
