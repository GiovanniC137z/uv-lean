import UV.WilsonChargeInsertion
import UV.WilsonChargePlacements
import UV.ContinueWilsonFreeDeterminant
import UV.ContinueWilsonTorusBasis

/-! Real-charge variations of the mode-mixing Wilson matrix on a finite
Fourier section. The incoming and outgoing modes may differ. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Matrix UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open UV.ContinueCurvatureModes (torusCharacter_add torusCharacter_neg torus_character_integral)
open scoped ComplexConjugate Topology
private abbrev M := normalizedTorusVolume

/-- Fourier matrix element of a measured phase and the ensuing signed
translation. The Fourier multiplier of the reference inverse acts on the
outgoing mode. -/
def hopElement (k l : TorusMode) (j : Fin 4) (a : ℝ) (f : WilsonTorusL2) : ℂ :=
  Complex.exp ((((l j : ℝ)*a : ℝ):ℂ)*Complex.I) * inner ℂ (wilsonFourierMode (k-l)) f

theorem hopElement_eq_integral (k l : TorusMode) (j : Fin 4) (a : ℝ) (f : WilsonTorusL2) :
    hopElement k l j a f = ∫ x, conj (torusCharacter k x) *
      (f x * torusCharacter l (x+wilsonAxisDisplacement j a)) ∂M := by
  have h := wilson_basis_coefficient f (k-l)
  rw [wilsonFourierBasis.repr_apply_apply,wilson_basis_mode] at h
  rw [hopElement,h,←integral_const_mul]
  apply integral_congr_ae (.of_forall fun x => ?_)
  simp only [sub_eq_add_neg,torusCharacter_add,torusCharacter_neg,map_mul,
    starRingEnd_self_apply,wilson_torus_character_shift]
  ring

private theorem hopElement_deriv (k l : TorusMode) (j : Fin 4) (a : ℝ) {X : Torus→ℝ}
    (hm : Measurable X) (hp : ∀ n : ℕ,MemLp (fun x => |X x|^n) 2 M) (n : ℕ) (e : ℝ) :
    HasDerivAt (fun t => hopElement k l j a (phaseLp hm hp n t))
      (hopElement k l j a (phaseLp hm hp (n+1) e)) e := by
  let B := (innerSL ℂ (wilsonFourierMode (k-l))).restrictScalars ℝ
  exact (B.hasFDerivAt.comp_hasDerivAt e (charge_derivative hm hp n e)).const_mul _

private theorem hopElement_zero (k l : TorusMode) (j : Fin 4) (a : ℝ) {X : Torus→ℝ}
    (hm : Measurable X) (hp : ∀ n : ℕ, MemLp (fun x => |X x|^n) 2 M) :
    hopElement k l j a (phaseLp hm hp 0 0) =
      if k=l then Complex.exp ((((l j : ℝ)*a : ℝ):ℂ)*Complex.I) else 0 := by
  have h := wilson_basis_coefficient (phaseLp hm hp 0 0) (k-l)
  rw [wilsonFourierBasis.repr_apply_apply,wilson_basis_mode] at h
  rw [hopElement,h]
  have hr : (⇑(phaseLp hm hp 0 0) : Torus→ℂ) =ᵐ[M] fun x => phaseMark 0 0 (X x) :=
    MemLp.coeFn_toLp _
  have g : (∫ x,conj (torusCharacter (k-l) x) * phaseLp hm hp 0 0 x ∂M) =
      ∫ x,torusCharacter (-(k-l)) x ∂M := by
    apply integral_congr_ae
    filter_upwards [hr] with x hx
    rw [torusCharacter_neg,hx]
    simp [phaseMark]
  rw [g,torus_character_integral]
  by_cases he : k=l
  · simp [he]
  · rw [if_neg (neg_ne_zero.mpr (sub_ne_zero.mpr he)),if_neg he,mul_zero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev Idx (ι : Type*) := Fin 4 × ι
private abbrev Mat (ι : Type*) := Matrix (Idx ι) (Idx ι) ℂ

/-- The n-marked compression of P⁻¹T(e), with the two orientations,
the four physical spin matrices and the actual torus phases. -/
def markedSection (mode : ι → TorusMode) (m w : ℝ) (h : Fin 4→ℝ)
    (F : Fin 4→Bool→WilsonTorusL2) : Mat ι := fun row col =>
  (wilsonPrincipal m w (mode row.2):ℂ)⁻¹ * ∑ j,
    (hopElement (mode row.2) (mode col.2) j (h j) (F j true) * wilsonVisitSpin j 1 (h j) w row.1 col.1 +
     hopElement (mode row.2) (mode col.2) j (-(h j)) (F j false) * wilsonVisitSpin j (-1) (h j) w row.1 col.1)

variable (mode : ι → TorusMode) (m w : ℝ) (h : Fin 4→ℝ) {X : Fin 4→Bool→Torus→ℝ}
    (meas : ∀ j b,Measurable (X j b)) (mom : ∀ j b (n : ℕ),MemLp (fun x => |X j b x|^n) 2 M)

def sectionMark (n : ℕ) (e : ℝ) : Mat ι :=
  markedSection mode m w h (fun j b => phaseLp (meas j b) (mom j b) n e)

omit [Fintype ι] [DecidableEq ι] in
theorem section_entry_deriv (n : ℕ) (e : ℝ) (row col : Idx ι) :
    let A := sectionMark mode m w h meas mom
    HasDerivAt (fun t => A n t row col) (A (n+1) e row col) e := by
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro j _
  exact ((hopElement_deriv _ _ _ _ _ _ _ _).mul_const _).add
    ((hopElement_deriv _ _ _ _ _ _ _ _).mul_const _)

omit [Fintype ι] in
theorem section_zero (inject : Function.Injective mode) :
    sectionMark mode m w h meas mom 0 0 =
      blockDiagonal (fun i => (wilsonPrincipal m w (mode i):ℂ)⁻¹ • wilsonFreeHop w (mode i) h) := by
  ext ⟨s,i⟩ ⟨z,k⟩
  by_cases eq : i=k
  · subst k
    simp only [sectionMark,markedSection,hopElement_zero,if_true,blockDiagonal_apply_eq,
      Matrix.smul_apply,smul_eq_mul,Complex.ofReal_neg,mul_neg]
    congr 1
    unfold wilsonFreeHop
    rw [Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    have r := congrArg (fun D : DiracMatrix => D s z) (wilson_two_hop_characters j ((mode i j:ℝ)*h j) (h j) w)
    simpa only [add_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul] using r
  · have ne : mode i ≠ mode k := fun q => eq (inject q)
    simp [sectionMark,markedSection,hopElement_zero,blockDiagonal_apply,ne,eq]

theorem section_det_zero {m w : ℝ} (hm : 0<m) (hw : 0≤w) (inject : Function.Injective mode) :
    let A := sectionMark mode m w h meas mom
    (1+A 0 0).det = ∏ i, (1+(wilsonPrincipal m w (mode i):ℂ)⁻¹ • wilsonFreeHop w (mode i) h).det ∧
    0 < (1+A 0 0).det.re := by
  intro A
  have hd : (1+A 0 0).det = ∏ i, (1+(wilsonPrincipal m w (mode i):ℂ)⁻¹ • wilsonFreeHop w (mode i) h).det := by
    rw [show A 0 0 = _ from section_zero mode m w h meas mom inject,←blockDiagonal_one,
      ←blockDiagonal_add,det_blockDiagonal]
    rfl
  refine ⟨hd,?_⟩
  rw [hd]
  simp_rw [wilson_free_relative_det hm hw]
  rw [←Complex.ofReal_prod,Complex.ofReal_re]
  apply Finset.prod_pos
  intro i _
  simpa only [wilson_free_relative_det hm hw,Complex.ofReal_re] using
    wilson_free_relative_det_pos hm hw (mode i) h

/-- Only the unmarked relative block contains the identity. -/
def relativeMark (n : ℕ) (e : ℝ) : Mat ι :=
  (if n=0 then 1 else 0) + sectionMark mode m w h meas mom n e

omit [Fintype ι] in
private theorem relative_deriv (n : ℕ) (e : ℝ) (row col : Idx ι) :
    let B := relativeMark mode m w h meas mom
    HasDerivAt (fun t => B n t row col) (B (n+1) e row col) e := by
  simpa only [relativeMark,Matrix.add_apply,Nat.succ_ne_zero,if_false,Matrix.zero_apply,zero_add] using
    (section_entry_deriv mode m w h meas mom n e row col).const_add
      ((if n=0 then (1:Mat ι) else 0) row col)

/-- Exact signed Wilson insertions in the ordinary relative determinant of
any finite Fourier-spin compression, to every order in the real charge. -/
theorem section_det_marks :
    let A := sectionMark mode m w h meas mom
    let B := relativeMark mode m w h meas mom
    ContDiff ℝ (⊤:ℕ∞) (fun t => (1+A 0 t).det) ∧
      ∀ n e, iteratedDeriv n (fun t => (1+A 0 t).det) e =
        determinantMarks (fun j => B j e) n := by
  have d := finite_determinant_marks _ (relative_deriv mode m w h meas mom)
  exact ⟨d.1,fun n e => congrFun (d.2 n) e⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem marked_entry_smooth (row col : Idx ι) :
    let A := sectionMark mode m w h meas mom
    ContDiff ℝ (⊤:ℕ∞) (fun t => A 0 t row col) := by
  intro A
  have d := fun n e => section_entry_deriv mode m w h meas mom n e row col
  have D (n : ℕ) : iteratedDeriv n (fun t => A 0 t row col) = fun t => A n t row col := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun e => (d n e).deriv
  apply contDiff_iff_iteratedDeriv.mpr
  constructor
  · intro n _; rw [D]; exact continuous_iff_continuousAt.mpr fun e => (d n e).continuousAt
  · intro n _; rw [D]; exact fun e => (d n e).differentiableAt

/-- At finite Fourier cutoff the restored weight is exp(a₁−Tr A) det(I+A).
Both first traces and the mode-mixing determinant vary in the same charge. -/
theorem section_restored_weight_smooth
    (meanMom : ∀ j b (n : ℕ),MemLp (fun x => |X j b x|^n) 1 M) :
    let A := sectionMark mode m w h meas mom
    let a₁ := fun e => wilsonFirstWeight m w h (fun j b x => phaseMark 0 e (X j b x))
    ContDiff ℝ (⊤:ℕ∞) (fun e => Complex.exp (a₁ e-(A 0 e).trace)*(1+A 0 e).det) := by
  intro A a₁
  have tr : ContDiff ℝ (⊤:ℕ∞) (fun t => (A 0 t).trace) :=
    ContDiff.sum fun i _ => marked_entry_smooth mode m w h meas mom i i
  have am : ContDiff ℝ (⊤:ℕ∞) a₁ := (restored_trace_smooth m w h X meas meanMom).1
  exact ((am.sub tr).cexp).mul (section_det_marks mode m w h meas mom).1

/-- In the cofactor determinant the fixed replacement row has no charge
marks. This also gives every unnormalized cofactor insertion. -/
theorem section_adjugate_marks (row col : Idx ι) :
    let D := fun e => 1+sectionMark mode m w h meas mom 0 e
    let C := fun n e => (relativeMark mode m w h meas mom n e).updateRow col
      (if n=0 then Pi.single row (1:ℂ) else 0)
    ContDiff ℝ (⊤:ℕ∞) (fun t => (D t).adjugate row col) ∧
      ∀ n e, iteratedDeriv n (fun t => (D t).adjugate row col) e =
        determinantMarks (fun j => C j e) n := by
  intro D C
  have step (k : ℕ) (e : ℝ) (i j : Idx ι) :
      HasDerivAt (fun t => C k t i j) (C (k+1) e i j) e := by
    by_cases eq : i=col
    · subst i
      simp only [C,updateRow_self,Nat.succ_ne_zero,if_false,Pi.zero_apply]
      exact hasDerivAt_const _ _
    · simp only [C,updateRow_ne eq]
      exact relative_deriv mode m w h meas mom k e i j
  have result := finite_determinant_marks C step
  have eq (e : ℝ) : (D e).adjugate row col = (C 0 e).det := adjugate_apply _ _ _
  simp_rw [eq]
  exact ⟨result.1,fun n e => congrFun (result.2 n) e⟩

theorem section_open_at (x : ℝ) (hn : (1+sectionMark mode m w h meas mom 0 x).det ≠ 0)
    (row col : Idx ι) :
    let A := sectionMark mode m w h meas mom
    ContDiffAt ℝ (⊤:ℕ∞) (fun e =>
      (1+A 0 e)⁻¹ row col * (wilsonPrincipal m w (mode col.2):ℂ)⁻¹) x := by
  intro A
  let D := fun e => 1+A 0 e
  have hd : ContDiff ℝ (⊤:ℕ∞) (fun e => (D e).det) := (section_det_marks mode m w h meas mom).1
  have adj := (section_adjugate_marks mode m w h meas mom row col).1
  change ContDiffAt ℝ (⊤:ℕ∞) (fun e => (D e)⁻¹ row col * _) x
  simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,smul_eq_mul]
  exact ((hd.contDiffAt.inv hn).mul adj.contDiffAt).mul contDiffAt_const

/-- For this same section, each open charged matrix element of
(I+A)⁻¹P⁻¹ is smooth at zero real charge. The free determinant supplies
the local nonvanishing from the physical mass gap. -/
theorem section_open_at_zero {m w : ℝ} (hm : 0<m) (hw : 0≤w) (inject : Function.Injective mode)
    (row col : Idx ι) :
    let A := sectionMark mode m w h meas mom
    ContDiffAt ℝ (⊤:ℕ∞) (fun e =>
      (1+A 0 e)⁻¹ row col * (wilsonPrincipal m w (mode col.2):ℂ)⁻¹) 0 := by
  intro A
  have hn : (1+A 0 0).det ≠ 0 := by
    intro eq
    have pos := (section_det_zero mode h meas mom hm hw inject).2
    change 0 < (1+A 0 0).det.re at pos
    rw [eq,Complex.zero_re] at pos
    exact (lt_irrefl _) pos
  exact section_open_at mode m w h meas mom 0 hn row col

end UV.WilsonCharge
