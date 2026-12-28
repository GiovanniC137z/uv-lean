import UV.ParityFinishBoundary
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Analytic matrix trace logarithm through repeated eigenvalues.
The enumeration used to compute the trace need not vary continuously.
Instead use the closed projection of the compact space of all root lists
of bounded norm. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
variable {n : ℕ}

def Clear (A : Mat n) : Prop := ∀ i,eigen A i∈slitPlane

theorem clear_sign {A : Mat n} (h : Negative A ∨ Positive A) : Clear A := by
  intro i
  exact Or.inr (h.elim (fun ha => ((im_sign A i).1 ha).ne)
    (fun ha => ((im_sign A i).2 ha).ne'))

theorem trace_unordered {A : Mat n} {f : Fin n → ℂ}
    (h : roots f=A.charpoly.roots) : ∑ i,Complex.log (f i)=traceLog A := by
  have hs (g : Fin n → ℂ) :
      ((roots g).map Complex.log).sum=∑ i,Complex.log (g i) := by
    change ((List.ofFn g).map Complex.log).sum=_
    rw [List.map_ofFn,List.sum_ofFn]
    rfl
  rw [← hs,h,←roots_eigen,hs,traceLog]

theorem eigen_norm (A : Mat n) (i : Fin n) : ‖eigen A i‖ ≤ ‖A‖ := by
  letI : Nonempty (Fin n) := ⟨i⟩
  apply spectrum.norm_le_norm_of_mem
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
  exact (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp (in_roots A i)

theorem exp_traceLog {A : Mat n} (h : Clear A) : Complex.exp (traceLog A)=A.det := by
  rw [traceLog,Complex.exp_sum,Matrix.det_eq_prod_roots_charpoly,←roots_eigen]
  have hh (i : Fin n) (_ : i∈Finset.univ) : Complex.exp (Complex.log (eigen A i))=eigen A i :=
    Complex.exp_log (slitPlane_ne_zero (h i))
  rw [Finset.prod_congr rfl hh]
  change _=(List.ofFn (eigen A)).prod
  rw [List.prod_ofFn]

theorem clear_roots {A : Mat n} (h : Clear A) {f : Fin n → ℂ}
    (hf : roots f=A.charpoly.roots) (i : Fin n) : f i∈slitPlane := by
  have hh : f i∈roots (eigen A) := by rw [roots_eigen,←hf];simp [roots]
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp (show f i∈List.ofFn (eigen A) from hh)
  exact hj ▸ h j

theorem good_lists {U : Set ℂ} (hu : IsOpen U) :
    IsOpen {f : Fin n → ℂ | (∀ i,f i∈slitPlane) ∧ ∑ i,Complex.log (f i)∈U} := by
  rw [isOpen_iff_mem_nhds]
  intro f hf
  obtain ⟨h1,h2⟩ := hf
  have h : ContinuousAt (fun g : Fin n → ℂ => ∑ i,Complex.log (g i)) f :=
    tendsto_finset_sum (f:=fun i (g : Fin n → ℂ) => Complex.log (g i)) _ fun i _ =>
      ((Complex.differentiableAt_log (h1 i)).continuousAt.comp (f:=fun g : Fin n → ℂ => g i) (continuous_apply i).continuousAt)
  have hi : ∀ᶠ g : Fin n → ℂ in 𝓝 f,∀ i,g i∈slitPlane :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
      (isOpen_slitPlane.eventually_mem (h1 i))
  exact (hi.and (h.eventually (hu.eventually_mem h2)))

theorem trace_cont {A : Mat n} (ha : Clear A) : ContinuousAt traceLog A := by
  rw [ContinuousAt,tendsto_def]
  intro U hu
  obtain ⟨V,hv,ho,hA⟩ := mem_nhds_iff.mp hu
  let K := Metric.closedBall (0:ℂ) (‖A‖+1)
  haveI : CompactSpace (↥K) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let Y := fun z : Mat n × (Fin n → ↥K) => fun i => (z.2 i).val
  let bad : Set (Mat n × (Fin n → ↥K)) := {z |
    (∀ t,(Matrix.scalar _ t-z.1).det=∏ i,(t-Y z i)) ∧
    ¬((∀ i,Y z i∈slitPlane) ∧ ∑ i,Complex.log (Y z i)∈V)}
  have hb : IsClosed bad := by
    have hf : Continuous Y := by unfold Y;fun_prop
    simp only [bad,setOf_and]
    apply IsClosed.inter
    · simp only [setOf_forall]
      apply isClosed_iInter
      intro t
      apply isClosed_eq
      · exact (continuous_const.sub continuous_fst).matrix_det
      · exact continuous_finset_prod _ fun i _ => continuous_const.sub ((continuous_apply i).comp hf)
    exact (good_lists ho).isClosed_compl.preimage hf
  have hx : A∉Prod.fst '' bad := by
    rintro ⟨⟨B,f⟩,⟨hd,he⟩,hB⟩
    change B=A at hB
    subst B
    have hz := (det_eq_iff A (fun i => (f i).val)).mp hd
    exact he ⟨clear_roots ha hz,(trace_unordered hz).symm ▸ hA⟩
  have hlt : ∀ᶠ B in 𝓝 A,‖B‖<‖A‖+1 := (continuousAt_id (x:=A)).norm.eventually
    (gt_mem_nhds (by linarith : ‖A‖<‖A‖+1))
  filter_upwards [hlt,(isClosedMap_fst_of_compactSpace _ hb).isOpen_compl.mem_nhds hx] with B hB hh
  apply hv
  by_contra hn
  let f : Fin n → ↥K := fun i => ⟨eigen B i,by
    rw [show K=Metric.closedBall (0:ℂ) (‖A‖+1) by rfl,Metric.mem_closedBall,dist_zero_right]
    exact (eigen_norm B i).trans hB.le⟩
  exact hh ⟨(B,f),⟨(det_eq_iff B (eigen B)).mpr (roots_eigen B),fun h => hn h.2⟩,rfl⟩

end UV.ParityFinish
