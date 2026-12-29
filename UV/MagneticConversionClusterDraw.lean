import UV.MagneticConversionClusterNoise

/-! Uniform polynomial moments and stability of the common Gaussian coupling. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]


structure Corr (A:Cov ι):Prop where
  pos:A.PosSemidef
  diag:∀ i,A i i=1

omit [DecidableEq ι] in
theorem vec_estimate (A:Cov ι) {a:ℝ} (h:0≤a) (e:∀ i j,|A i j|≤a) (z:Sample ι):
    ‖A *ᵥ z‖≤Fintype.card ι * a * ‖z‖:=by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  change ‖∑ j,A i j*z j‖≤_
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j:ι,a*‖z‖:=by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul (e i j) (norm_le_pi_norm z j) (norm_nonneg _) h
    _ = _:=by simp [mul_assoc]

theorem Corr.draw_norm {A:Cov ι} (h:Corr A) (z:Sample ι):‖draw A z‖≤Fintype.card ι*‖z‖:=by
  simpa [draw] using vec_estimate _ (by norm_num: (0:ℝ)≤1) (root_entry h.pos h.diag) z

theorem draw_diff {A B:Cov ι} (a:Corr A) (b:Corr B)
    {ε:ℝ} (p:0≤ε) (h:∀ i j,|A i j-B i j|≤ε^2) (z:Sample ι):
    ‖draw A z-draw B z‖≤Fintype.card ι*(1+Fintype.card ι:ℝ)*‖z‖*ε:=by
  unfold draw
  rw [←Matrix.sub_mulVec]
  have g:=vec_estimate (CFC.sqrt A-CFC.sqrt B) (by positivity:0≤(1+Fintype.card ι:ℝ)*ε)
    (root_holder a.pos b.pos p h) z
  exact g.trans_eq (by ring)


end Cluster
end UV.Conversion
