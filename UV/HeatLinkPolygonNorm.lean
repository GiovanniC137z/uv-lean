import UV.ZeroKuboLink

/-! Triangle estimates for the actual L² norm of the scalar current on a finite union of chords. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Polygon

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.ExtendCurvaturePotential UV.NextCurvatureLaw UV.CellSpectrum Periodic
variable {R : ℝ} {D : ChordFrame}


variable {μ : Measure V} {f g : V → ℝ} {C E : ℝ}

def Size (μ : Measure V) (f : V → ℝ) (C : ℝ) :=
  ∃ hf : MemLp f 2 μ, ‖hf.toLp f‖ ≤ C

theorem scalar_square (h : MemLp f 2 μ) : ‖h.toLp f‖^2 = ∫ x,f x^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x a
  rw [a,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem size_of_square (h : Continuous f) (i : Integrable (fun x => f x^2) μ)
    (p : 0 ≤ C) (b : (∫ x,f x^2 ∂μ) ≤ C^2) : Size μ f C := by
  have q := (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr i
  exact ⟨q,le_of_sq_le_sq ((scalar_square q).trans_le b) p⟩

theorem Size.bound (h : Size μ f C) : √(∫ x,f x^2 ∂μ) ≤ C := by
  obtain ⟨h,a⟩ := h
  rwa [←scalar_square h,sqrt_sq (norm_nonneg _)]

theorem Size.add (p : Size μ f C) (q : Size μ g E) : Size μ (f+g) (C+E) := by
  obtain ⟨h,b⟩ := p
  obtain ⟨k,c⟩ := q
  exact ⟨h.add k,by rw [MemLp.toLp_add h k]; exact (norm_add_le ..).trans (add_le_add b c)⟩

theorem size_zero (μ : Measure V) : Size μ 0 0 := by
  refine ⟨MemLp.zero,?_⟩
  rw [MemLp.toLp_zero,norm_zero]

theorem sizes {ι : Type} (s : Finset ι) {f : ι → V → ℝ} {c : ι → ℝ}
    (h : ∀ i,Size μ (f i) (c i)) : Size μ (∑ i∈s,f i) (∑ i∈s,c i) := by
  induction s using Finset.induction_on with
  | empty => simpa using size_zero μ
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih


end UV.SlabPhoton.Polygon
