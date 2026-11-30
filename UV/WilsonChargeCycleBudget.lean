import UV.WilsonChargeMarkedCycles
import UV.WilsonChargeDressedMarks
import UV.WilsonPhotonMarkBudget

/-! Absolute individual placements of labelled charge derivatives in a
closed charged loop. The budget stays integrable under a shared photon law. -/
noncomputable section
namespace UV.WilsonCharge
open Finset MeasureTheory Set UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
private abbrev M := normalizedTorusVolume
variable {J : Type*} [Fintype J] [DecidableEq J]

def absolutePlacements (W : J→ℕ→ℂ) : ℕ→(J→ℕ)→ℝ
  | 0,c => ∏ i,‖W i (c i)‖
  | p+1,c => ∑ i,absolutePlacements W p (Function.update c i (c i+1))

theorem place_marks_le_absolute (W : J→ℕ→ℂ) (c : J→ℕ) (p : ℕ) :
    ‖placeMarks W p c‖≤absolutePlacements W p c := by
  induction p generalizing c with
  | zero => simp [placeMarks,absolutePlacements,norm_prod]
  | succ p ih => exact (norm_sum_le ..).trans (sum_le_sum (fun i _ => ih (Function.update c i (c i+1))))

variable {I : Type*} {n : ℕ}

theorem absolute_placement_budget (a : ℕ→HSKernel I) (N : ℕ) (C : ℝ)
    (bound : ∀ q≤N,‖a q‖≤C) (p : ℕ) (c : Fin (n+2)→ℕ) (within : ∀ i,c i+p≤N) :
    let f := fun k : Fin (n+2)→I => absolutePlacements
      (fun i q => matrixEntry (a q) (k i) (k (i+1))) p c
    Summable f ∧ ∑' k,f k≤((n+2:ℕ):ℝ)^p*C^(n+2) := by
  intro f
  induction p generalizing c with
  | zero =>
    have h := mixed_visit_absolute (fun i => matrixEntry (a (c i))) (fun i => matrix_entry_square (a (c i)))
    have eq (k : Fin (n+2)→I) : f k=‖mixedVisitPath (fun i => matrixEntry (a (c i))) k‖ := by simp [f,absolutePlacements,mixedVisitPath]
    have mass (i : Fin (n+2)) : Real.sqrt (∑' q : I×I, ‖matrixEntry (a (c i)) q.1 q.2‖^2)=‖a (c i)‖ := by
      simpa [matrixEntry,Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt (lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (a (c i))).symm
    simp_rw [eq]
    refine ⟨h.1.congr (fun k => (eq k).symm),?_⟩
    apply h.2.trans
    simp_rw [mass]
    have b := prod_le_prod (s:=univ) (fun i _ => norm_nonneg (a (c i))) (fun i _ => bound (c i) (by simpa using within i))
    simpa using b
  | succ p ih =>
    let next := fun i => Function.update c i (c i+1)
    have step (i j) : next i j+p≤N := by
      by_cases e : j=i
      · subst j; simpa [next,Nat.add_assoc,Nat.add_comm 1] using within i
      · simp only [next,Function.update_of_ne e]; exact (Nat.le_succ _).trans (within j)
    have sh (i) := ih (next i) (step i)
    refine ⟨summable_sum (fun i _ => (sh i).1),?_⟩
    change (∑' k : Fin (n+2)→I,∑ i,absolutePlacements
      (fun j q => matrixEntry (a q) (k j) (k (j+1))) p (next i))≤_
    rw [Summable.tsum_finsetSum (fun i _ => (sh i).1)]
    apply (sum_le_sum (fun i _ => (sh i).2)).trans
    simp [pow_succ]
    ring_nf
    exact le_rfl

/-- Every order up through N is dominated by a common, charge-independent
function of the signed spatial intervals. The reference subtraction costs
at most the fixed zeroth-order budget. -/
theorem dressed_uniform_marks {m w : ℝ} (hm : 0<m) (hw : 0≤w) :
    ∃ C : ℝ,0≤C ∧ ∀ (h : Fin 4→ℝ) (hh : ∀ j,h j∈Icc (1:ℝ) 2)
      {X : Fin 4→Bool→Torus→ℝ} (meas : ∀ j b,Measurable (X j b))
      (mom : ∀ j b (p : ℕ),MemLp (fun x => |X j b x|^p) 2 M)
      (N q : ℕ), q≤N → ∀ e : ℝ,
      ‖dressedMark hm hw h (fun j => (hh j).1) meas mom q e‖≤C*(16+∑ i∈range (N+1),markSize X i) := by
  obtain ⟨K,hK,budget⟩ := mark_norm_budget m w 1
  have inv : 0 ≤ inverseBound m w := by unfold inverseBound; positivity
  refine ⟨inverseBound m w*K,mul_nonneg inv hK,?_⟩
  intro h hh X meas mom N q hq e
  let A := undressedMark (m:=m) (w:=w) h meas mom
  have ba (j t) : ‖A j t‖≤K*markSize X j := by
    have h₁ := (le_max_right ‖chargeTraceMark m w 1 h X j t‖ ‖chargeKernelMark m w 1 h meas mom j t‖).trans
      (budget h hh meas mom j t)
    simpa only [chargeKernelMark,Complex.ofReal_one,one_smul,A,undressedMark] using h₁
  let D := dressedMarkMap hm hw h (fun j => (hh j).1)
  have small : markSize X q≤∑ i∈range (N+1),markSize X i :=
    single_le_sum (fun i _ => mark_size_pos X i) (mem_range.mpr (by omega))
  have extra : ‖(if q=0 then A 0 0 else 0)‖≤K*16 := by
    split_ifs
    · simpa only [mark_size_zero] using ba 0 0
    · simp [hK]
  change ‖D (A q e-_)‖≤_
  apply (D.le_opNorm _).trans
  apply (mul_le_mul (dressed_mark_map_norm hm hw h (fun j => (hh j).1))
    (norm_sub_le (A q e) (if q=0 then A 0 0 else 0)) (norm_nonneg _) inv).trans
  have hb := add_le_add ((ba q e).trans (mul_le_mul_of_nonneg_left small hK)) extra
  exact (mul_le_mul_of_nonneg_left hb inv).trans_eq (by ring)

end UV.WilsonCharge
