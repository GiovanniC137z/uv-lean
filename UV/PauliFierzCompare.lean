import UV.PauliFierzGraphCost

/-! Quantitative equivalence of graph norms at arbitrary pairs of real charges, at fixed positive boundary data. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

variable (b:ℝ)
def pconst (i:Fin 3):= 2*B.softNorm x i+√(gamma x.1 x.2)*(√(B.shift x e))⁻¹
theorem potential_le (z:D) (i:Fin 3): ‖B.potential x i z‖≤B.pconst x e i*‖B.feature x e z‖:=by
  rw [pconst,add_mul,mul_assoc (√(gamma ..))]
  exact (B.potential_control x i z).trans (add_le_add
    (mul_le_mul_of_nonneg_left (B.root_le x e z) (by unfold softNorm;positivity))
    (mul_le_mul_of_nonneg_left (B.particle_le x e z) (sqrt_nonneg _)))

theorem other_velocity (z:D) (i:Fin 3):
    ‖B.velocity x b i z‖≤((√B.scale)⁻¹+|e-b| * B.pconst x e i)*‖B.feature x e z‖:=by
  have p:B.velocity x b i z=B.velocity x e i z+(e-b) • B.potential x i z:=by
    simp only [velocity,LinearMap.sub_apply,LinearMap.smul_apply];module
  rw [p,add_mul,mul_assoc |e-b|]
  refine (norm_add_le ..).trans (add_le_add (B.velocity_le x e z i) ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (B.potential_le x e z i) (abs_nonneg _)

def constant : Row→ℝ
  | none=>√(B.shift x b)*(√(B.shift x e))⁻¹
  | some none=>1
  | some (some i)=>√B.scale*((√B.scale)⁻¹+|e-b| * B.pconst x e i)

theorem component_le (z:D) (i:Row):
    ‖B.feature x b z i‖ ≤ B.constant x e b i * ‖B.feature x e z‖:=by
  change ‖B.piece x b i z‖≤_
  rcases i with _|(_|j)
  · rw [piece,LinearMap.smul_apply,LinearMap.id_apply,norm_smul,
      Real.norm_of_nonneg (sqrt_nonneg _),constant,mul_assoc]
    exact mul_le_mul_of_nonneg_left (B.particle_le x e z) (sqrt_nonneg _)
  · rw [constant,one_mul];exact B.root_le x e z
  rw [piece,LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),constant,mul_assoc]
  exact mul_le_mul_of_nonneg_left (B.other_velocity x e b z j) (sqrt_nonneg _)

theorem compare_norm :
    ∃ C:ℝ,0≤C ∧ ∀ z:D,‖B.feature x b z‖≤C*‖B.feature x e z‖:=by
  refine ⟨√(∑ i,B.constant x e b i^2),sqrt_nonneg _,fun z=>?_⟩
  rw [PiLp.norm_eq_of_L2]
  have q:=Finset.sum_le_sum (s:=Finset.univ)
    (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (B.component_le x e b z i) 2)
  refine (sqrt_le_sqrt q).trans_eq ?_
  simp_rw [mul_pow,←Finset.sum_mul]
  rw [sqrt_mul (Finset.sum_nonneg fun _ _=>sq_nonneg _),sqrt_sq (norm_nonneg _)]

end Charge

end UV.PauliFierz
