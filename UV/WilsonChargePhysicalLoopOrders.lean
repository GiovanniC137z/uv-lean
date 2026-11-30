import UV.WilsonChargeMarkedCycles
import UV.WilsonChargeDressedMarks
import UV.WilsonPhotonSpatialMarks

/-! Electric Taylor orders of one complete dressed charged cycle, including
every repeated mark on each signed link and the full charged momentum sum. -/
noncomputable section
namespace UV.WilsonCharge
open Finset MeasureTheory UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
private abbrev Slot := FourierSpinSlot
private abbrev M := normalizedTorusVolume

private theorem not_enough_marks {J : Type*} [Fintype J] [DecidableEq J]
    (W : J→ℕ→ℂ) (zero : ∀ i,W i 0=0) (p : ℕ) (counts : J→ℕ)
    (small : (∑ i,counts i)+p<Fintype.card J) : placeMarks W p counts=0 := by
  induction p generalizing counts with
  | zero =>
    have empty : ∃ i,counts i=0 := by
      by_contra! ne
      have le := sum_le_sum (s:=univ) (fun i _ => Nat.one_le_iff_ne_zero.mpr (ne i))
      simp only [sum_const,card_univ,smul_eq_mul,mul_one] at le
      omega
    obtain ⟨i,hi⟩ := empty
    unfold placeMarks
    exact prod_eq_zero (mem_univ i) ((congrArg (W i) hi).trans (zero i))
  | succ p ih =>
    apply sum_eq_zero
    intro i _
    apply ih
    have inc : ∑ j,Function.update counts i (counts i+1) j=(∑ j,counts j)+1 := by
      rw [sum_update_of_mem (mem_univ i),sdiff_singleton_eq_erase]
      have total := sum_erase_add univ counts (mem_univ i)
      omega
    omega

variable {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ) (hh : ∀ j,1≤h j)
  {X : Fin 4→Bool→Torus→ℝ} (meas : ∀ j b,Measurable (X j b))
  (mom : ∀ j b (p : ℕ),MemLp (fun x => |X j b x|^p) 2 M)

/-- For each r≥2, differentiate the entire charged loop in the actual
real electric charge. The sum over all labelled mark placements and all
charged Fourier-spin slots is absolutely convergent at every finite order. -/
theorem physical_electric_loop_orders (n p : ℕ) (e : ℝ) :
    let a := dressedMark hm hw h hh meas mom
    let Y := fun t => dressedKernel m w h (fun j b x => phaseMark 0 t (X j b x))
    let loop := fun t => ∑' k : Fin (n+2)→Slot,closedVisitPath (Y t) k
    let word := fun (k : Fin (n+2)→Slot) t => placeMarks
      (fun i j => matrixEntry (a j t) (k i) (k (i+1))) p 0
    Summable (fun k => ‖word k e‖) ∧ iteratedDeriv p loop e=∑' k,word k e ∧
      (p<n+2 → iteratedDeriv p loop 0=0) := by
  intro a Y loop word
  have ident : loop=fun t => mixedVisitTrace Slot n (fun _ => a 0 t) := by
    funext t
    rw [mixed_visit_trace_paths]
    change (∑' k : Fin (n+2)→Slot,closedVisitPath (Y t) k) = ∑' k,closedVisitPath (matrixEntry (a 0 t)) k
    rw [dressed_unmarked_entry]
  have main (t : ℝ) := iterated_marked_loop a (dressed_mark_deriv hm hw h hh meas mom) (fun _ : Fin (n+2) => 0) p t
  rw [ident]
  refine ⟨(main e).1,(main e).2,?_⟩
  intro few
  rw [(main 0).2]
  have free : a 0 0=0 := by simp [a,dressedMark]
  calc
    _ = ∑' _ : Fin (n+2)→Slot, (0:ℂ) := tsum_congr fun k => not_enough_marks _ (fun i => by rw [free]; rfl)
      p 0 (by simpa using few)
    _ = 0 := tsum_zero

include hm hw hh meas mom in
theorem physical_electric_loop_smooth (n : ℕ) :
    ContDiff ℝ (⊤:ℕ∞) (fun t => ∑' k : Fin (n+2)→Slot,closedVisitPath
      (dressedKernel m w h (fun j b x => phaseMark 0 t (X j b x))) k) := by
  have eq : (fun t => ∑' k : Fin (n+2)→Slot,closedVisitPath
      (dressedKernel m w h (fun j b x => phaseMark 0 t (X j b x))) k) =
      fun t => mixedVisitTrace Slot n (fun _ => dressedMark hm hw h hh meas mom 0 t) := by
    funext t
    rw [mixed_visit_trace_paths]
    change _ = ∑' k : Fin (n+2)→Slot, closedVisitPath (matrixEntry (dressedMark hm hw h hh meas mom 0 t)) k
    rw [dressed_unmarked_entry]
  rw [eq]
  exact counted_loop_smooth _ (dressed_mark_deriv hm hw h hh meas mom) (fun _ : Fin (n+2) => 0)

/-- The hypothesis on powers of the real signed line integral holds on a
single full-measure set for the marked-return and Gaussian photon law, at
every charge, finite cycle length and derivative order simultaneously. -/
theorem prepared_electric_loop_orders {d m w : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w)
    (η : Measure (Fin 4→HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (hZ : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2))
    (marg : ∀ t : Unit→IntervalSlot, ν.map (fun z i => Z (t i) z)=
      (formCovariance PhotonHilbert).law (photonFeature ∘ t)) :
    ∀ᵐ y ∂((normalizedReturn d).prod η).prod ν,
      let h := fun j => ((y.1.2 j : HopLength):ℝ)
      let X := preparedInterval Z y
      ∃ (mx : ∀ j b,Measurable (X j b)) (hx : ∀ j b (p : ℕ),MemLp (fun x => |X j b x|^p) 2 M),
        ∀ n p : ℕ, ∀ e : ℝ,
        let a := dressedMark hm hw h (fun j => (y.1.2 j).property.1) mx hx
        let loop := fun t => ∑' k : Fin (n+2)→Slot,closedVisitPath (dressedKernel m w h (preparedPhase t Z y)) k
        let word := fun k : Fin (n+2)→Slot => placeMarks (fun i j => matrixEntry (a j e) (k i) (k (i+1))) p 0
        Summable (fun k => ‖word k‖) ∧ iteratedDeriv p loop e=∑' k,word k ∧ (p<n+2 → iteratedDeriv p loop 0=0) := by
  filter_upwards [(prepared_spatial_moments hd η hZ marg).2] with y hy
  intro h X
  have meas (j b) : Measurable (X j b) :=
    (prepared_interval_measurable hZ j b).comp (measurable_const.prodMk measurable_id)
  refine ⟨meas,hy,?_⟩
  intro n p e
  have eq (t : ℝ) : preparedPhase t Z y=fun j b x => phaseMark 0 t (X j b x) :=
    funext fun j => funext fun b => funext fun x => prepared_phase_readout t Z y j b x
  simp_rw [eq]
  exact physical_electric_loop_orders hm hw h (fun j => (y.1.2 j).property.1) meas hy n p e

end UV.WilsonCharge
