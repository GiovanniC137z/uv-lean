import UV.WilsonChargeFactoredBlock

/-! The crossed trace and full Fredholm determinant after summing the
unmarked Wilson visits at physical visit coefficient one. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset Filter MeasureTheory UV.SectorPlane UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped Matrix.Norms.L2Operator Topology ComplexConjugate
private abbrev Slot := FourierSpinSlot
private abbrev Square (G : Slot→Slot→ℂ) := Summable (fun q : Slot×Slot => ‖G q.1 q.2‖^2)
private abbrev M := normalizedTorusVolume

private theorem difference_square {A B : Slot→Slot→ℂ} (ha : Square A) (hb : Square B) :
    Square (fun i j => A i j-B i j) := by
  apply ((ha.add hb).mul_left 2).of_nonneg_of_le (fun _ => sq_nonneg _)
  intro q
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ..) 2).trans
  change (‖A q.1 q.2‖+‖B q.1 q.2‖)^2 ≤ 2*(‖A q.1 q.2‖^2+‖B q.1 q.2‖^2)
  nlinarith only [sq_nonneg (‖A q.1 q.2‖-‖B q.1 q.2‖)]

theorem crossed_trace_summable {A B : Slot→Slot→ℂ} (ha : Square A) (hb : Square B) :
    Summable (fun q : Slot×Slot => A q.1 q.2 * B q.2 q.1) := by
  apply ((ha.add hb.prod_symm).mul_left (1/2)).of_norm_bounded
  intro q
  rw [norm_mul]
  change ‖A q.1 q.2‖*‖B q.2 q.1‖ ≤ 1/2*(‖A q.1 q.2‖^2+‖B q.2 q.1‖^2)
  nlinarith only [sq_nonneg (‖A q.1 q.2‖-‖B q.2 q.1‖)]

def crossedTrace (A B : Slot→Slot→ℂ) := ∑' q : Slot×Slot, A q.1 q.2*B q.2 q.1

theorem crossed_trace_limit {A B : Slot→Slot→ℂ} (ha : Square A) (hb : Square B) :
    Tendsto (fun s => ((spinCut A s)*(spinCut B s)).trace) atTop (𝓝 (crossedTrace A B)) := by
  simpa only [Matrix.trace,Matrix.diag,Matrix.mul_apply,spinCut,crossedTrace] using
    spin_double_limit (fun q : Slot×Slot => A q.1 q.2*B q.2 q.1) (crossed_trace_summable ha hb)

/-- The crossed product is nuclear on the original spinor Hilbert
space. Its Hilbert-basis trace is the absolutely convergent double sum. -/
theorem crossed_trace_nuclear {A B : Slot→Slot→ℂ} (ha : Square A) (hb : Square B) :
    let b := modeBasis Slot
    let U := fullMatrixOperator A ha
    let V := fullMatrixOperator B hb
    Summable (fun i => ‖U (b i)‖*‖V.adjoint (b i)‖) ∧
      (∀ x, HasSum (fun i => inner ℂ (V.adjoint (b i)) x • U (b i)) ((U*V) x)) ∧
      HasSum (fun i => inner ℂ (b i) ((U*V) (b i))) (crossedTrace A B) := by
  intro b U V
  have hu := full_matrix_hilbert_schmidt A ha
  have hv := SlabKernel.square_adjoint_columns b V (full_matrix_hilbert_schmidt B hb)
  constructor
  · apply ((hu.add hv).mul_left (1/2)).of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro i
    change ‖U (b i)‖*‖V.adjoint (b i)‖≤1/2*(‖U (b i)‖^2+‖V.adjoint (b i)‖^2)
    nlinarith only [sq_nonneg (‖U (b i)‖-‖V.adjoint (b i)‖)]
  constructor
  · intro x
    apply (U.hasSum (b.hasSum_repr (V x))).congr_fun
    intro i
    rw [map_smul,b.repr_apply_apply,ContinuousLinearMap.adjoint_inner_left]
  · apply (crossed_trace_summable ha hb).hasSum.prod_fiberwise
    intro i
    rw [ContinuousLinearMap.mul_apply,←ContinuousLinearMap.adjoint_inner_left]
    apply (b.hasSum_inner_mul_inner (U.adjoint (b i)) (V (b i))).congr_fun
    intro j
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact congrArg₂ (·*·) (full_matrix_entry A ha i j).symm (full_matrix_entry B hb j i).symm

private theorem free_inverse_uniform {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ)
    (hlen : ∀ j,1≤h j) (s : Finset TorusMode) :
    let A₀ := sampleSection (fun k : s => k.val) m w h (fun _ _ _ => 1)
    ‖(1+A₀)⁻¹‖ ≤ inverseBound m w := by
  let X := fun (_ : Fin 4) (_ : Bool) (_ : Torus) => (0:ℝ)
  have meas (j b) : Measurable (X j b) := measurable_const
  have moments (j b) (n : ℕ) : MemLp (fun x => |X j b x|^n) 2 M := memLp_const (|(0:ℝ)|^n)
  have rev (j x) : X j false x = -X j true (x-wilsonAxisDisplacement j (h j)) := by simp [X]
  have on : (fun j b x => phaseMark 0 0 (X j b x)) = fun _ _ _ => 1 := by funext j b x; simp [phaseMark]
  intro A₀
  change ‖(1+sampleSection (fun k : s => k.val) m w h (fun _ _ _ => 1))⁻¹‖ ≤ inverseBound m w
  rw [←on,sample_section_mark _ m w h meas moments 0]
  simpa only [Complex.ofReal_one,one_smul] using (relative_inverse_bound (fun k : s => k.val)
    Subtype.val_injective hm hw (g:=1) ⟨zero_le_one,le_rfl⟩ h hlen meas moments rev 0).2

theorem dressed_kernel_square {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ)
    (hh : ∀ j,1≤h j) (F : Fin 4→Bool→Torus→ℂ)
    (ha : Square (sampleSection id m w h F)) (h0 : Square (sampleSection id m w h (fun _ _ _ => 1))) :
    Square (dressedKernel m w h F) := by
  let D := differenceKernel m w h F
  have hd : Square D := difference_square ha h0
  let M₂ := ∑' q : Slot×Slot, ‖D q.1 q.2‖^2
  apply (spin_square_of_cutoff _ ((inverseBound m w)^2*M₂) ?_).1
  intro s
  have bb : squareSum (spinCut D s)≤M₂ := by
    rw [squareSum]
    exact (le_of_eq (spin_double_sum (fun q : Slot×Slot => ‖D q.1 q.2‖^2) s)).trans
      (hd.sum_le_tsum _ (fun _ _ => sq_nonneg _))
  have eq := (dressed_section hm hw h F s).1
  rw [eq]
  apply (square_product_le ..).trans
  apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (free_inverse_uniform hm hw h hh s) 2) bb
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

private theorem full_det (A : Slot→Slot→ℂ) (hA : Square A) :
    Tendsto (fun s => regularizedDet (spinCut A s)) atTop (𝓝 (fredholmWeight A hA)) :=
  spin_section_limit _ (full_fredholm_limit _ _)

/-- Exact trace-subtracted product after the physical free block has
been divided out. The double sum is absolutely convergent. -/
theorem dressed_fredholm_product {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ) (F : Fin 4→Bool→Torus→ℂ)
    (ha : Square (sampleSection id m w h F)) (hf : Square (sampleSection id m w h (fun _ _ _ => 1)))
    (hy : Square (dressedKernel m w h F)) :
    let A := sampleSection id m w h F
    let A₀ := sampleSection id m w h (fun _ _ _ => 1)
    let Y := dressedKernel m w h F
    fredholmWeight A₀ hf*fredholmWeight Y hy =
      fredholmWeight A ha*Complex.exp (crossedTrace A₀ Y) := by
  intro A A₀ Y
  apply tendsto_nhds_unique ((full_det _ hf).mul (full_det _ hy))
  apply ((full_det _ ha).mul ((Complex.continuous_exp.continuousAt.tendsto).comp (crossed_trace_limit hf hy))).congr
  intro s
  have eq := (dressed_section hm hw h F s).2
  change spinCut A s=spinCut A₀ s+spinCut Y s+spinCut A₀ s*spinCut Y s at eq
  change regularizedDet (spinCut A s)*Complex.exp ((spinCut A₀ s)*(spinCut Y s)).trace=_
  rw [eq]
  exact (regularized_det_product ..).symm

end UV.WilsonCharge
