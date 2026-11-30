import UV.WilsonChargePositive

/-! Positivity and a uniform mass bound for the same Fourier matrix whose
charge derivatives give the marked determinant and open lines. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix MeasureTheory Finset UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped ComplexConjugate Kronecker
private abbrev M := normalizedTorusVolume
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite Fourier inverse bound requires only measurability of the
four forward Wilson intervals. Reversal fixes all four backward links. -/
theorem measured_section_gap (mode : ι→TorusMode) (inject : Function.Injective mode)
    {m w g : ℝ} (hm : 0<m) (hw : 0≤w) (hg : g∈Set.Icc (0:ℝ) 1) (h : Fin 4→ℝ)
    {X : Fin 4→Torus→ℝ} (hx : ∀ j,Measurable (X j)) (e : ℝ) :
    let U := fun j => linkMatrix mode (hx j) (wilsonAxisDisplacement j (h j)) e
    let D := fullSection mode m w g h U
    (∀ v, m*(∑ i,‖v i‖^2) ≤ (star v ⬝ᵥ D *ᵥ v).re) ∧
    D.det.im=0 ∧ 0<D.det.re ∧
    ∀ y : Fin 4×ι→ℂ, ‖(WithLp.toLp 2 (D⁻¹ *ᵥ y) : EuclideanSpace ℂ _)‖ ≤
      ‖(WithLp.toLp 2 y : EuclideanSpace ℂ _)‖/m := by
  intro U D
  have c := fun j v => link_matrix_contraction mode inject (hx j) (wilsonAxisDisplacement j (h j)) e v
  have gap := full_section_gap mode hm hw hg h U c
  have pos := finite_positive_det mode hm hw hg h U c
  exact ⟨gap,pos.1,pos.2,(inverse_from_gap hm D gap).2⟩

variable (mode : ι→TorusMode) (h : Fin 4→ℝ) {X : Fin 4→Bool→Torus→ℝ}
  (meas : ∀ j b,Measurable (X j b)) (mom : ∀ j b (n : ℕ),MemLp (fun x => |X j b x|^n) 2 M)
  (rev : ∀ j x, X j false x = -X j true (x-wilsonAxisDisplacement j (h j)))

private def forward (e : ℝ) (j : Fin 4) :=
  linkMatrix mode (meas j true) (wilsonAxisDisplacement j (h j)) e

include rev
omit [Fintype ι] [DecidableEq ι] in
private theorem measured_hops (e : ℝ) (j : Fin 4) (i k : ι) :
    let U := forward mode h meas e j
    hopElement (mode i) (mode k) j (h j) (phaseLp (meas j true) (mom j true) 0 e) = U i k ∧
    hopElement (mode i) (mode k) j (-(h j)) (phaseLp (meas j false) (mom j false) 0 e) = Uᴴ i k := by
  refine ⟨(link_fourier ..).symm,?_⟩
  rw [←link_fourier]
  let a := wilsonAxisDisplacement j (h j)
  have eq : X j false = reverseInterval a (X j true) := funext (rev j)
  have back : linkMatrix mode (meas j false) (wilsonAxisDisplacement j (-(h j))) e =
      linkMatrix mode (reverse_interval_measurable (meas j true) a) (-a) e := by
    rw [axis_displacement_neg]
    congr 1
  exact congrFun (congrFun (back.trans (reverse_link_matrix ..)) i) k

/-- The cutoff block is exactly P(I+g P⁻¹T). Its Fourier-spin entries
contain the two displacements of the measured oriented connection. -/
theorem relative_section_factor {m w : ℝ} (hm : 0<m) (hw : 0≤w) (g e : ℝ) :
    let A := sectionMark mode m w h meas mom 0 e
    principalSection mode m w * (1+(g:ℂ) • A) = fullSection mode m w g h (forward mode h meas e) := by
  intro A
  rw [mul_add,mul_one,mul_smul_comm,fullSection]
  congr 2
  ext ⟨s,i⟩ ⟨t,k⟩
  have hp : 0<wilsonPrincipal m w (mode i) := by dsimp [wilsonPrincipal]; positivity
  rw [principalSection,diagonal_mul]
  change (wilsonPrincipal m w (mode i):ℂ)*(_⁻¹ * _) = _
  rw [←mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'),one_mul,kineticBlock,Matrix.sum_apply]
  apply sum_congr rfl
  intro j _
  obtain ⟨f,b⟩ := measured_hops mode h meas mom rev e j i k
  rw [f,b]
  simp only [wilsonVisitSpin,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,kronecker_apply,
    Matrix.add_apply,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_neg,Complex.ofReal_mul]
  ring

theorem relative_det_positive (inject : Function.Injective mode) {m w g : ℝ}
    (hm : 0<m) (hw : 0≤w) (hg : g∈Set.Icc (0:ℝ) 1) (e : ℝ) :
    let A := sectionMark mode m w h meas mom 0 e
    (1+(g:ℂ) • A).det.im=0 ∧ 0<(1+(g:ℂ) • A).det.re := by
  intro A
  have eq := congrArg Matrix.det (relative_section_factor mode h meas mom rev hm hw g e)
  rw [det_mul,principalSection,det_diagonal,←Complex.ofReal_prod] at eq
  let p := ∏ i : Fin 4×ι, wilsonPrincipal m w (mode i.2)
  have hp : 0<p := by apply prod_pos; intro _ _; dsimp [wilsonPrincipal]; positivity
  let D := fullSection mode m w g h (forward mode h meas e)
  change (p:ℂ)*(1+(g:ℂ) • A).det = D.det at eq
  have pos := measured_section_gap mode inject hm hw hg h (fun j => meas j true) e
  change _ ∧ D.det.im=0 ∧ 0<D.det.re ∧ _ at pos
  have im := congrArg Complex.im eq
  have re := congrArg Complex.re eq
  rw [Complex.im_ofReal_mul,pos.2.1] at im
  rw [Complex.re_ofReal_mul] at re
  exact ⟨(mul_eq_zero.mp im).resolve_left hp.ne',pos_of_mul_pos_right (re.symm ▸ pos.2.2.1) hp.le⟩

omit [DecidableEq ι] in
/-- The spin-traced compression has a real first trace at nonzero
background. This is needed separately from the displaced trace. -/
theorem section_trace_real (m w e : ℝ) : (sectionMark mode m w h meas mom 0 e).trace.im=0 := by
  let A := sectionMark mode m w h meas mom 0 e
  let U := forward mode h meas e
  let coeff (i : ι) (j : Fin 4) : ℂ := U j i i
  have eq : A.trace = ∑ i, (wilsonPrincipal m w (mode i):ℂ)⁻¹ *
      ∑ j, ((-2*w:ℝ):ℂ)*(coeff i j+conj (coeff i j)) := by
    simp only [A,trace,Matrix.diag,sectionMark,markedSection,Fintype.sum_prod_type]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [←mul_sum,sum_comm]
    congr 1
    apply sum_congr rfl
    intro j _
    obtain ⟨plus,minus⟩ := measured_hops mode h meas mom rev e j i i
    simp only [plus,minus,conjTranspose_apply,Complex.star_def,sum_add_distrib,←mul_sum]
    change coeff i j*(wilsonVisitSpin j 1 (h j) w).trace +
      conj (coeff i j)*(wilsonVisitSpin j (-1) (h j) w).trace=_
    rw [wilson_visit_spin_trace,wilson_visit_spin_trace]
    push_cast
    ring
  change A.trace.im=0
  rw [eq]
  simp [←Complex.ofReal_inv,Complex.im_sum]

/-- With the physical reverse hop the restored finite-section weight is
strictly positive on the whole real charge axis, including g=1. -/
theorem physical_restored_positive (inject : Function.Injective mode) {m w g : ℝ} (hm : 0<m) (hw : 0≤w)
    (hg : g∈Set.Icc (0:ℝ) 1) (e : ℝ) :
    let A := sectionMark mode m w h meas mom 0 e
    let a₁ := wilsonFirstWeight m w h (fun j b x => phaseMark 0 e (X j b x))
    let W := Complex.exp ((g:ℂ)*(a₁-A.trace))*(1+(g:ℂ) • A).det
    W.im=0 ∧ 0<W.re := by
  intro A a₁ W
  have rr := wilson_first_weight_real m w h (fun j b x => phaseMark 0 e (X j b x))
    (fun j x => by dsimp only; rw [rev j x,phase_mark_zero_conj])
  have ai : a₁.im=0 := by
    have q := congrArg Complex.im rr
    change -a₁.im=a₁.im at q
    linarith
  have ti := section_trace_real mode h meas mom rev m w e
  change A.trace.im=0 at ti
  have arg : (g:ℂ)*(a₁-A.trace) = ((g*(a₁.re-A.trace.re):ℝ):ℂ) := by
    apply Complex.ext <;> simp [ai,ti]
  have pos := relative_det_positive mode h meas mom rev inject hm hw hg e
  dsimp only [W]
  rw [arg,←Complex.ofReal_exp,Complex.im_ofReal_mul,Complex.re_ofReal_mul,pos.1,mul_zero]
  exact ⟨rfl,mul_pos (Real.exp_pos _) pos.2⟩

/-- At g=1, open Fourier-spin matrix elements are smooth at all real
electric charges for the physically paired interval phases. -/
theorem physical_open_smooth (inject : Function.Injective mode) {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (row col : Fin 4×ι) :
    let A := sectionMark mode m w h meas mom
    ContDiff ℝ (⊤:ℕ∞) (fun e => (1+A 0 e)⁻¹ row col * (wilsonPrincipal m w (mode col.2):ℂ)⁻¹) := by
  intro A
  apply contDiff_iff_contDiffAt.mpr
  intro e
  have pos := (relative_det_positive mode h meas mom rev inject hm hw (g:=1) ⟨zero_le_one,le_rfl⟩ e).2
  simp only [Complex.ofReal_one,one_smul] at pos
  apply section_open_at mode m w h meas mom e _ row col
  intro eq
  rw [eq,Complex.zero_re] at pos
  exact (lt_irrefl _) pos

end UV.WilsonCharge
