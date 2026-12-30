import UV.GaplessTransfer
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! The square map augmented by the compression onto the zero eigenspace has nonsingular differential on every nonnegative finite spectral block. -/

noncomputable section
open Real Set Filter MeasureTheory
open Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
namespace UV.VariationFinish
variable {ι : Type*} [Fintype ι] [DecidableEq ι]



def kernelProjection (y : ι → ℝ) : MatrixC ι :=
  diagonal (fun i => if y i=0 then 1 else 0)

def compression (y : ι → ℝ) : MatrixC ι →L[ℝ] MatrixC ι :=
  ((ContinuousLinearMap.mul ℝ (MatrixC ι)).flip (kernelProjection y)).comp
    (ContinuousLinearMap.mul ℝ (MatrixC ι) (kernelProjection y))

theorem compression_entry (y : ι → ℝ) (V : MatrixC ι) (i j : ι) :
    compression y V i j = if y i=0 ∧ y j=0 then V i j else 0 := by
  change (kernelProjection y * V * kernelProjection y) i j = _
  rw [kernelProjection,mul_diagonal,diagonal_mul]
  split_ifs <;> simp_all

theorem augmented_zero {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) (V : MatrixC ι)
    (he : diag y * V + V * diag y + compression y V = 0) : V=0 := by
  ext i j
  have h := congrArg (fun B : MatrixC ι => B i j) he
  simp only [Matrix.add_apply,compression_entry,diag,diagonal_mul,mul_diagonal,Matrix.zero_apply] at h
  split_ifs at h with h0
  · simp [h0.1,h0.2] at h
    exact h
  have hn : 0 < y i + y j := by
    by_contra! hn
    exact h0 ⟨by linarith [hy i,hy j],by linarith [hy i,hy j]⟩
  have e : (↑(y i + y j):ℂ)*V i j=0 := by
    rw [Complex.ofReal_add,add_mul,mul_comm (↑(y j):ℂ)]
    simpa only [add_zero] using h
  exact (mul_eq_zero.mp e).resolve_left (Complex.ofReal_ne_zero.mpr hn.ne')

theorem inverse_path {p : MatrixC ι → MatrixC ι} {A : ℝ → MatrixC ι} {t : ℝ}
    (h : ContinuousAt A t) {D : MatrixC ι →L[ℝ] MatrixC ι}
    (hp : HasStrictFDerivAt p D (A t)) (hi : ∀ V, D V=0 → V=0)
    (hd : DifferentiableAt ℝ (p ∘ A) t) : DifferentiableAt ℝ A t := by
  have hinj : Function.Injective D := by
    intro X Y hxy
    exact sub_eq_zero.mp (hi (X-Y) (by rw [map_sub,hxy,sub_self]))
  let e := (LinearEquiv.ofInjectiveEndo D.toLinearMap hinj).toContinuousLinearEquiv
  have he : HasStrictFDerivAt p (e : MatrixC ι →L[ℝ] MatrixC ι) (A t) := hp
  refine (he.to_localInverse.hasFDerivAt.differentiableAt.comp t hd).congr_of_eventuallyEq ?_
  exact (h.eventually he.eventually_left_inverse).mono fun _ h => h.symm

end UV.VariationFinish
