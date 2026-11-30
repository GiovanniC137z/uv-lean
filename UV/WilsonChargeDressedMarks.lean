import UV.WilsonChargeDressedDet
import UV.WilsonChargeFourierMarks

/-! The same zero-photon inverse is a bounded operation on full marked
Fourier matrices. Differentiating the dressed insertion marks the two
signed hop phases and leaves its common reference inverse fixed. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset MeasureTheory UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped Matrix.Norms.L2Operator
private abbrev Slot := FourierSpinSlot
private abbrev M := normalizedTorusVolume

variable {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ) (hh : ∀ j,1≤h j)

include hm hw hh in
private theorem dressed_matrix_budget (a : HSKernel Slot) :
    let G := applySpin (freeMultiplier m w h) (matrixEntry a)
    let f := fun p : Slot×Slot => ‖G p.1 p.2‖^2
    Summable f ∧ ∑' p,f p≤(inverseBound m w)^2*‖a‖^2 := by
  intro G f
  apply spin_square_of_cutoff
  intro s
  have sq := matrix_entry_square a
  have bd : squareSum (spinCut (matrixEntry a) s)≤‖a‖^2 := by
    rw [squareSum]
    apply (le_of_eq (spin_double_sum (fun q : Slot×Slot => ‖matrixEntry a q.1 q.2‖^2) s)).trans
    have normSq := lp.norm_rpow_eq_tsum (p:=2) (by norm_num) a
    rw [show ‖a‖^2=∑' p : Slot×Slot, ‖matrixEntry a p.1 p.2‖^2 by simpa [matrixEntry] using normSq]
    exact sq.sum_le_tsum _ fun _ _ => sq_nonneg _
  rw [show G=applySpin (freeMultiplier m w h) (matrixEntry a) from rfl,spin_left_section]
  apply (square_product_le ..).trans
  have rb := free_inverse_uniform hm hw h hh s
  dsimp only at rb
  rw [inv_eq_right_inv (free_section_right_inverse hm hw h s)] at rb
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) rb 2) bd
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

private def dressedLinear : HSKernel Slot →ₗ[ℂ] HSKernel Slot :=
  {
    toFun := fun a => ⟨fun p => applySpin (freeMultiplier m w h) (matrixEntry a) p.1 p.2,
      memℓp_gen (by simpa using (dressed_matrix_budget hm hw h hh a).1)⟩
    map_add' := fun a b => by ext p; simp [applySpin,matrixEntry,mul_add,sum_add_distrib]; rfl
    map_smul' := fun c a => by
      ext p
      change (∑ i, _* (c*a ((i,p.1.2),p.2)))=c*∑ i,_*a ((i,p.1.2),p.2)
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring }

private theorem dressed_linear_bound (a : HSKernel Slot) :
    ‖dressedLinear hm hw h hh a‖≤ inverseBound m w*‖a‖ := by
  have pos : 0 ≤ inverseBound m w := by unfold inverseBound; positivity
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg pos (norm_nonneg _))).mp
  rw [mul_pow]
  have eq := lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (dressedLinear hm hw h hh a)
  rw [show ‖dressedLinear hm hw h hh a‖^2=∑' p : Slot×Slot, ‖applySpin (freeMultiplier m w h) (matrixEntry a) p.1 p.2‖^2 by simpa using eq]
  exact (dressed_matrix_budget hm hw h hh a).2

def dressedMarkMap : HSKernel Slot →L[ℂ] HSKernel Slot :=
  (dressedLinear hm hw h hh).mkContinuous (inverseBound m w) (dressed_linear_bound hm hw h hh)

theorem dressed_mark_map_norm : ‖dressedMarkMap hm hw h hh‖≤ inverseBound m w :=
  LinearMap.mkContinuous_norm_le _ (by unfold inverseBound; positivity) (dressed_linear_bound hm hw h hh)

variable {X : Fin 4→Bool→Torus→ℝ} (meas : ∀ j b,Measurable (X j b))
  (mom : ∀ j b (n : ℕ),MemLp (fun x => |X j b x|^n) 2 M)

def undressedMark (n : ℕ) (e : ℝ) := physicalMarkHS m w h (fun j b => phaseLp (meas j b) (mom j b) n e)

def dressedMark (n : ℕ) (e : ℝ) := dressedMarkMap hm hw h hh
  (undressedMark (m:=m) (w:=w) h meas mom n e -
    if n=0 then undressedMark (m:=m) (w:=w) h meas mom 0 0 else 0)

theorem dressed_mark_deriv (n : ℕ) (e : ℝ) :
    HasDerivAt (dressedMark hm hw h hh meas mom n) (dressedMark hm hw h hh meas mom (n+1) e) e := by
  have dr := (full_charge_marks m w h meas mom).1 n e
  have der := dr.sub_const (if n=0 then undressedMark (m:=m) (w:=w) h meas mom 0 0 else 0)
  simpa only [dressedMark,Nat.succ_ne_zero,if_false,sub_zero] using
    ((dressedMarkMap hm hw h hh).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt e der

theorem dressed_unmarked_entry (e : ℝ) :
    matrixEntry (dressedMark hm hw h hh meas mom 0 e)=dressedKernel m w h (fun j b x => phaseMark 0 e (X j b x)) := by
  have entries (t : ℝ) : matrixEntry (undressedMark (m:=m) (w:=w) h meas mom 0 t)=
      sampleSection id m w h (fun j b x => phaseMark 0 t (X j b x)) := by
    rw [sample_section_mark id m w h meas mom t]
    exact funext fun i => funext fun j => full_mark_entry _ _ _ _ i j
  have on : (fun j b x => phaseMark 0 0 (X j b x))=fun _ _ _ => 1 := by funext j b x; simp [phaseMark]
  funext i j
  change applySpin _ (matrixEntry (undressedMark (m:=m) (w:=w) h meas mom 0 e -
    undressedMark (m:=m) (w:=w) h meas mom 0 0)) i j=_
  unfold dressedKernel differenceKernel applySpin
  apply sum_congr rfl
  intro u _
  change _*(matrixEntry (undressedMark (m:=m) (w:=w) h meas mom 0 e) _ _-
    matrixEntry (undressedMark (m:=m) (w:=w) h meas mom 0 0) _ _)=_
  rw [entries,entries,on]

theorem dressed_positive_mark (n : ℕ) (e : ℝ) :
    matrixEntry (dressedMark hm hw h hh meas mom (n+1) e)=applySpin (freeMultiplier m w h)
      (markedSection id m w h (fun j b => phaseLp (meas j b) (mom j b) (n+1) e)) := by
  funext i j
  simp only [dressedMark,Nat.succ_ne_zero,if_false,sub_zero]
  change (∑ u,_*matrixEntry (physicalMarkHS m w h _) (u,i.2) j)=_
  simp only [full_mark_entry,applySpin]

/-- A measurable representative can be defined directly from the signed
spatial Fourier integrals, including on samples outside the moment domain. -/
def sampleDressedMark (m w : ℝ) (h : Fin 4→ℝ) (X : Fin 4→Bool→Torus→ℝ) (q : ℕ) (e : ℝ) :=
  if q=0 then dressedKernel m w h (fun j b x => phaseMark 0 e (X j b x))
  else applySpin (freeMultiplier m w h) (sampleSection id m w h (fun j b x => phaseMark q e (X j b x)))

theorem sample_dressed_mark_entry (q : ℕ) (e : ℝ) :
    matrixEntry (dressedMark hm hw h hh meas mom q e)=sampleDressedMark m w h X q e := by
  cases q with
  | zero => exact dressed_unmarked_entry hm hw h hh meas mom e
  | succ q =>
    rw [dressed_positive_mark,sampleDressedMark,if_neg (Nat.succ_ne_zero q),sample_section_at_order id m w h meas mom]
    rfl

end UV.WilsonCharge
