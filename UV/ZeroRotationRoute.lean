import UV.ZeroRotationIntegral

/-! Integer flow conservation. Any scalar integer routing maps every chord lattice into the same grid without a divisibility requirement. A single nonzero chord coefficient suffices for properness. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open UV.MarkedRay UV.RelativeSoft UV.FurtherCurvatureShell UV.HeatLinkMarks.HeatSewing
open scoped Classical Topology Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.HeatRotation

set_option maxHeartbeats 1600000

open UV.EuclideanLattice
variable {h t : ℕ} {T : Fin t → Chord h →L[ℝ] K}
  {u : Fin t → K →L[ℝ] K} {A : Fin t → Fin h → ℤ} {b : Fin t → ℤ}

theorem grid_linear {ι : Type} [Fintype ι] (d : ℝ) (a : ι → ℤ) (j : ι → Index 4) :
    (∑ i,(a i:ℝ) • gridPoint d (j i)) = gridPoint d (fun x => ∑ i,a i*j i x) := by
  ext x
  change (EuclideanSpace.proj x : K →L[ℝ] ℝ) (∑ i,(a i:ℝ) • gridPoint d (j i)) = _
  rw [map_sum]
  change (∑ i,(a i:ℝ)*(d*(j i x:ℝ))) = d*((∑ i,a i*j i x:ℤ):ℝ)
  rw [Int.cast_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Int.cast_mul]; ring

theorem grid_route (hT : ∀ i z,T i z = ∑ j,(A i j:ℝ) • z j)
    (hu : ∀ i p,u i p=(b i:ℝ) • p) (d : ℝ) (n : Index 4) (j : Modes h) (i : Fin t) :
    ∃ k,T i (grid d j)+u i (gridPoint d n) = gridPoint d k := by
  refine ⟨fun x => (∑ l,A i l*j l x)+b i*n x,?_⟩
  rw [hT,hu]
  unfold grid
  rw [grid_linear]
  ext x
  change d*((∑ l,A i l*j l x:ℤ):ℝ) + (b i:ℝ)*(d*(n x:ℝ)) =
    d*(((∑ l,A i l*j l x)+b i*n x:ℤ):ℝ)
  rw [Int.cast_add,Int.cast_mul]
  ring

theorem grid_proper (hT : ∀ i z,T i z = ∑ j,(A i j:ℝ) • z j)
    (hp : ∀ i,∃ j,A i j≠0) : ∀ i,T i ≠ 0 := by
  intro i hi
  obtain ⟨j,hj⟩ := hp i
  have hv := hT i (Pi.single j (osAxis 0).val)
  rw [hi,ContinuousLinearMap.zero_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ j),
    Pi.single_eq_same] at hv
  · have hx := congrArg norm hv
    rw [norm_smul,(osAxis 0).property,mul_one,norm_zero] at hx
    exact hj (by exact_mod_cast norm_eq_zero.mp hx.symm)
  · intro k _ h
    rw [Pi.single_eq_of_ne h,smul_zero]

end UV.HeatRotation