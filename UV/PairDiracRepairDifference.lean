import UV.PairDiracRepairContact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Spatial endpoint phases act by exact finite differences. This gives one new unit direction and a separate chord variable even on a previously differentiated symbol. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {f : K → E}

def evalAt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (u : Directions n) :
    (K[×n]→L[ℝ] E) →L[ℝ] E :=
  LinearMap.mkContinuous
    ({ toFun := fun A => A (fun i => (u i).val)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (K[×n]→L[ℝ] E) →ₗ[ℝ] E) 1 (fun A => by
      have h := A.le_opNorm (fun i => (u i).val)
      have hu (i : Fin n) : ‖(u i).val‖ = 1 := (u i).property
      simp only [hu,Finset.prod_const_one,mul_one] at h
      rw [one_mul]
      exact h)

theorem mark_cont (hf : ContDiff ℝ ∞ f) (u : Directions n) :
    Continuous (mark f u) :=
  (evalAt E u).continuous.comp (hf.continuous_iteratedFDeriv (all_orders n))

theorem mark_step (hf : ContDiff ℝ ∞ f) (u : Directions n) (v : UnitVector Spatial)
    (k : K) (r t : ℝ) :
    HasDerivAt (fun a : ℝ => mark f u (k+a • (r • v.val)))
      (r • mark f (Fin.cons v u) (k+t • (r • v.val))) t := by
  have hd := hf.differentiable_iteratedFDeriv
    (m:=n) (lt_of_lt_of_le (show (n : WithTop ℕ∞) < (↑(n+1:ℕ) : WithTop ℕ∞) by
      exact_mod_cast Nat.lt_succ_self n) (all_orders (n+1)))
  have hk : HasDerivAt (fun a : ℝ => k+a • (r • v.val)) (r • v.val) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (r • v.val)).const_add k
  have hg := (evalAt E u).hasFDerivAt.comp_hasDerivAt t
    ((hd _).hasFDerivAt.comp_hasDerivAt t hk)
  rw [map_smul,map_smul] at hg
  have he : mark f (Fin.cons v u) (k+t • (r • v.val)) =
      (evalAt E u) (fderiv ℝ (iteratedFDeriv ℝ n f) (k+t • (r • v.val)) v.val) := by
    rw [mark,iteratedFDeriv_succ_apply_left]
    simp only [Fin.cons_zero,Fin.tail,Fin.cons_succ]
    rfl
  rw [he]
  exact hg

theorem endpoint_difference [CompleteSpace E] (hf : ContDiff ℝ ∞ f)
    (u : Directions n) (v : UnitVector Spatial) (k p : K) (hp : p = ‖p‖ • v.val) :
    mark f u (k+p) - mark f u k =
      ∫ t in (0:ℝ)..1, ‖p‖ • mark f (Fin.cons v u) (k+t • p) := by
  have hd (t : ℝ) : HasDerivAt (fun a : ℝ => mark f u (k+a • p))
      (‖p‖ • mark f (Fin.cons v u) (k+t • p)) t := by
    simpa only [← hp] using mark_step hf u v k ‖p‖ t
  have hc : Continuous (fun t : ℝ => ‖p‖ • mark f (Fin.cons v u) (k+t • p)) :=
    continuous_const.smul ((mark_cont hf _).comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hc.intervalIntegrable 0 1),one_smul,zero_smul,add_zero]

end UV.FixedShell
