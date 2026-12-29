import UV.MagneticConversionClusterBlock

/-! After paying for magnetic numerators, every incidence retains as many polynomial powers as needed. This is a simultaneous estimate in independent relative centers and ordinary momenta. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.SectorPlane
local notation "S" => Spatial
namespace Block
variable (B:Block) (P:Depth)

theorem weight_step (N:ℕ) {t:ℝ} (a:0≤t):(1+t)*weight (N+1) t=weight N t:=by
  rw [weight,weight,pow_succ]
  field_simp

theorem payment (N:ℕ) (p:B.Slot→S) (x:B.Pos):
    ‖B.phaseProduct p x‖*‖∏ j:B.Slot,(weight (N+1) ‖p j‖:ℂ)‖≤
      (∏ j:B.Slot,(B.slot j).C)*(∏ j:B.Slot,weight N ‖p j‖):=by
  rw [phaseProduct,norm_prod,norm_prod,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _=>by positivity)
  intro j _
  have w:=weight_pos (N+1) (norm_nonneg (p j))
  rw [Complex.norm_real,Real.norm_of_nonneg w.le]
  refine (mul_le_mul_of_nonneg_right ((B.slot j).factor_le _ _) w.le).trans_eq ?_
  rw [mul_assoc,weight_step _ (norm_nonneg _)]

theorem priced (F:Field) (N:ℕ):
    ∃ K:ℝ,0≤K ∧ ∀ t p x,‖B.kernel P F t p x‖≤
      K*(∏ j:B.Slot,weight N ‖p j‖)*shape x:=by
  obtain ⟨D,d,h⟩:=anchored F (B.boosted_tameness P (N+1)) (B.boosted_local P (N+1))
  have q:0≤∏ j:B.Slot,(B.slot j).C:=Finset.prod_nonneg (fun j _=>(B.slot j).nn)
  refine ⟨(∏ j:B.Slot,(B.slot j).C)*D,mul_nonneg q d,fun t p x=>?_⟩
  rw [kernel,fieldLinks,B.remove_boost P (N+1),norm_mul,norm_mul,←mul_assoc]
  refine (mul_le_mul (B.payment _ _ _) (h p t x) (norm_nonneg _)
    (mul_nonneg q (Finset.prod_nonneg fun _ _=>(weight_pos _ (norm_nonneg _)).le))).trans_eq ?_
  ring

end Block
end Cluster
end UV.Conversion
