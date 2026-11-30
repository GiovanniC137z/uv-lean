import UV.WilsonChargeCycleAverage

/-! The first allowed charge order of a connected, dressed Wilson cycle.
All permutations of the distinct visits give the same one-mark product. -/
noncomputable section
namespace UV.WilsonCharge
open Finset MeasureTheory UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
private abbrev Slot := FourierSpinSlot
variable {J : Type*} [Fintype J] [DecidableEq J]

private def unmarked (c : J→ℕ) := univ.filter (fun i => c i=0)

private theorem unmarked_step (c : J→ℕ) (i : J) :
    unmarked (Function.update c i (c i+1))=(unmarked c).erase i := by
  ext j
  by_cases h : j=i
  · subst j; simp [unmarked,Function.update_self]
  · simp [unmarked,h]

private theorem too_few (W : J→ℕ→ℂ) (zero : ∀ i,W i 0=0) (p : ℕ) (c : J→ℕ)
    (short : p<(unmarked c).card) : placeMarks W p c=0 := by
  induction p generalizing c with
  | zero =>
    have ⟨i,hi⟩ := card_pos.mp short
    apply prod_eq_zero (mem_univ i)
    rw [(mem_filter.mp hi).2,zero]
  | succ p ih =>
    apply sum_eq_zero
    intro i _
    apply ih
    rw [unmarked_step,card_erase_eq_ite]
    split <;> omega

private theorem completed_step (c : J→ℕ) {i : J} (hi : i∈unmarked c) (j : J) :
    max 1 (Function.update c i (c i+1) j)=max 1 (c j) := by
  by_cases h : j=i
  · subst j; simp [Function.update_self,(mem_filter.mp hi).2]
  · rw [Function.update_of_ne h]

private theorem first_placements (W : J→ℕ→ℂ) (zero : ∀ i,W i 0=0) (p : ℕ) (c : J→ℕ)
    (hp : (unmarked c).card=p) :
    placeMarks W p c=(p.factorial:ℂ)*∏ i,W i (max 1 (c i)) := by
  induction p generalizing c with
  | zero =>
    have pos (i) : 1≤c i := by
      by_contra! h
      have hi : i∈unmarked c := mem_filter.mpr ⟨mem_univ _,by omega⟩
      have emp := card_eq_zero.mp hp
      simp [emp] at hi
    simp [placeMarks,max_eq_right (pos _)]
  | succ p ih =>
    let B := (p.factorial:ℂ)*∏ j,W j (max 1 (c j))
    have each (i : J) : placeMarks W p (Function.update c i (c i+1))=if i∈unmarked c then B else 0 := by
      by_cases hi : i∈unmarked c
      · rw [if_pos hi,ih _ (by rw [unmarked_step,card_erase_of_mem hi,hp]; omega)]
        simp only [completed_step c hi,B]
      · rw [if_neg hi]
        apply too_few W zero
        rw [unmarked_step,erase_eq_of_notMem hi,hp]
        omega
    simp only [placeMarks,each]
    rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,hp,Nat.factorial_succ]
    push_cast
    ring

/-- With exactly r charge derivatives on an r-visit cycle at zero charge,
all r! labelled orders mark every visit exactly once. -/
theorem leading_charge_word (m w : ℝ) (h : Fin 4→ℝ) (X : Fin 4→Bool→Torus→ℝ) {n : ℕ}
    (k : Fin (n+2)→Slot) :
    sampledElectricWord m w h X k (n+2) 0 = ((n+2).factorial:ℂ)*
      closedVisitPath (sampleDressedMark m w h X 1 0) k := by
  let W := fun (i : Fin (n+2)) q => sampleDressedMark m w h X q 0 (k i) (k (i+1))
  have h0 (i) : W i 0=0 := by simp [W,sampleDressedMark,dressedKernel,applySpin,differenceKernel,phaseMark]
  exact first_placements W h0 (n+2) 0 (by simp [unmarked])

/-- Exact leading multiplicity after the full charged momentum sum and
common Gaussian and marked-return averages. -/
theorem leading_integrated_cycle {d m w : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w)
    (η : Measure (Fin 4→HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (hZ : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2))
    (marg : ∀ t : Unit→IntervalSlot, ν.map (fun z i => Z (t i) z)=
      (formCovariance PhotonHilbert).law (photonFeature ∘ t)) (n : ℕ) :
    let μ := ((normalizedReturn d).prod η).prod ν
    let h := fun (y : PreparedSample) j => ((y.1.2 j : HopLength):ℝ)
    let V := fun e => ∫ y,electricVisitSum m w (h y) (preparedInterval Z y) n e ∂μ
    iteratedDeriv (n+2) V 0=((n+2).factorial:ℂ)*
      ∑' k : Fin (n+2)→Slot,∫ y,closedVisitPath (sampleDressedMark m w (h y) (preparedInterval Z y) 1 0) k ∂μ := by
  intro μ h V
  rw [((marked_return_integrated_cycles hd hm hw η hZ marg n).2 (n+2) 0).2.1]
  simp_rw [leading_charge_word,integral_const_mul,tsum_mul_left]
  rfl

end UV.WilsonCharge
