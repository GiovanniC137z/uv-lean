import UV.PairDiracSpectral

/-! The source derivative of one resolvent. Only the value
at the evaluation point has to be Hermitian. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {J : Type} [Fintype J] [DecidableEq J]
    {B : Mat J} (h : IsHermitian B)

def gapUnit (z : Line) : (Mat J)ˣ :=
  ⟨blockGap z B,blockR z B,block_id h z,block_id' h z⟩

include h

theorem block_vary (z : Line) {P : ℝ → Mat J} {t : ℝ} {V : Mat J}
    (hp : HasDerivAt P V t) (he : P t=B) :
    HasDerivAt (fun r => blockR z (P r)) (blockR z B*V*blockR z B) t := by
  have hf : HasDerivAt (fun r => blockGap z (P r)) (-V) t := hp.const_sub _
  have hi := hasFDerivAt_ringInverse (𝕜:=ℝ) (gapUnit h z)
  have hg : (gapUnit h z).val=blockGap z (P t) := by rw [he];rfl
  rw [hg] at hi
  have hd := hi.comp_hasDerivAt t hf
  have heq : (fun r => blockR z (P r))=fun r => Ring.inverse (blockGap z (P r)) :=
    funext fun _ => Matrix.nonsing_inv_eq_ringInverse _
  rw [heq]
  convert hd using 1
  change _ = -(blockR z B*(-V)*blockR z B)
  rw [mul_neg,neg_mul,neg_neg]

theorem block_cont (s : Bool) : Continuous (fun x => blockR (x,s) B) := by
  have hf : Continuous (fun x => blockGap (x,s) B) := by
    cases s <;> simp [blockGap,param,rim,point] <;> fun_prop
  rw [continuous_iff_continuousAt]
  intro x
  have hu : IsUnit (blockGap (x,s) B) := ⟨gapUnit h (x,s),rfl⟩
  simp only [blockR,Matrix.nonsing_inv_eq_ringInverse]
  exact (differentiableAt_inverse (𝕜:=ℝ) hu).continuousAt.comp
    (f:=fun w => blockGap (w,s) B) (hf.continuousAt (x:=x))

end UV.PairPlane.Diagonal
