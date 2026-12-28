import UV.PairDiracExponential
import UV.PairDiracSource

/-! The heat jet integrated over the whole positive time axis on a
finite Fourier section. The square-root factors are derivatives of
the dimensionless Dirac operator, including repeated directions. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι] {B : Mat J}
    (V : ι → Mat J) (S : Finset ι) (h : IsHermitian B)

omit [Fintype J] [DecidableEq J] in
theorem hermitian_scale (h : IsHermitian B) (r : ℝ) : IsHermitian (r • B) := by
  change star (r • B)=_
  rw [star_smul,star_trivial,show star B=B from h]

include h
theorem response_scale_cont (z : Line) (cs : List Bool) :
    Continuous (fun t : ℝ => response z (t • B) V cs S) := by
  induction cs,S using jet_induct with
  | start S => simp only [response];exact continuous_const
  | stepper c cs S ih jf =>
    have hc : Continuous (fun t : ℝ => blockR (chooseLine z c) (t • B)) := by
      rw [continuous_iff_continuousAt]
      intro t
      exact (block_vary (hermitian_scale h t) (chooseLine z c)
        ((hasDerivAt_id' t).smul_const B) rfl).continuousAt
    conv => arg 1;ext t;rw [response_cons]
    exact hc.mul (ih.add (continuous_finset_sum _ fun i hi => continuous_const.mul (jf i hi)))

variable [Nonempty J]
theorem closed_majorant (s : Bool) (w : ℝ) :
    ‖part .closed s B V S w‖≤costR w*costPacket V packet S := by
  simp only [part,mult,profile,base,zero_smul,ite_self,sub_zero,norm_smul]
  have hw : ‖weight (rim w s)‖ ≤ costR w := by
    simpa only [rim,point_re] using weight_bound _ (rim_mem w s)
  exact mul_le_mul hw (response_bound h V (w,s) packet S) (norm_nonneg _) (costR_pos _)

theorem closed_cont :
    Continuous (fun t : ℝ => coefficient .closed (t • B) V S) := by
  have hc (s) : Continuous (fun t : ℝ => ∫ w,part .closed s (t • B) V S w) := by
    rw [continuous_iff_continuousAt]
    intro t
    refine continuousAt_of_dominated (bound:=fun w => costR w*costPacket V packet S)
      (.of_forall fun r => (part_cont .closed (hermitian_scale h r) V S s).aestronglyMeasurable)
      (.of_forall fun r => ae_of_all _ (closed_majorant V S (hermitian_scale h r) s))
      (costR_int.mul_const _) (ae_of_all _ fun w => ?_)
    exact (continuous_const.smul ((response_scale_cont V S h (w,s) packet).sub
      continuous_const)).continuousAt
  exact continuous_const.add (continuous_const.smul ((hc false).sub (hc true)))

theorem closed_cost :
    ‖coefficient .closed B V S‖≤‖denomC⁻¹‖*
      (2*((∫ w,costR w)*costPacket V packet S)) := by
  have hs (s) : ‖∫ w,part .closed s B V S w‖ ≤ (∫ w,costR w)*costPacket V packet S := by
    rw [←integral_mul_const]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (part_int .closed h V S s).norm (costR_int.mul_const _)
        (closed_majorant V S h s))
  simp only [coefficient,origin,zero_smul,ite_self,zero_add,norm_smul]
  rw [two_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hs false) (hs true)))
    (norm_nonneg _)

end UV.PairPlane.Diagonal
