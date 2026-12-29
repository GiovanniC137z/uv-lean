import UV.LocalNormalHeatSquare

/-! Exact inverse powers three and five from scaling displacement in the scalar and single-derivative heat kernels respectively. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
namespace Jet
variable (j : Jet)

theorem dilate {w:ℝ} (p:0<w) (z:S):
    j.K (w • z) (w^2)=w⁻¹^(3+j.degree)*j.K z (1^2):=by
  cases j with
  | scalar=>exact self_scalar p z
  | partialD i=>
    rw [degree,gradient _ _ (by positivity),gradient _ z (by positivity),self_scalar p,
      PiLp.smul_apply,smul_eq_mul,one_pow,mul_one,inv_pow,inv_pow]
    norm_num
    field_simp

theorem l2_eq {w:ℝ} (p:0<w):
    j.l2 w=w⁻¹^(3+2*j.degree)*j.l2 1:=by
  have e:=Measure.integral_comp_smul_of_nonneg (volume:Measure S)
    (fun z=>j.K z (w^2)^2) w (hR:=p.le)
  simp only [Spatial,finrank_euclideanSpace_fin,smul_eq_mul] at e
  simp_rw [j.dilate p,mul_pow,integral_const_mul] at e
  change (w⁻¹^(3+j.degree))^2*j.l2 1=(w^3)⁻¹*j.l2 w at e
  rw [←mul_right_inj' (by positivity:(w^3)⁻¹≠0),←e,←pow_mul,←inv_pow,
    ←mul_assoc,←pow_add]
  ring_nf

def sqScale (P:Depth):ℝ:=P.L⁻¹^(3+2*j.degree)*j.l2 1
theorem sqScale_pos (P:Depth):0≤j.sqScale P:=by
  unfold sqScale;have :=P.length;have :=j.l2_nn 1;positivity

theorem sqScale_le (P:Depth) (x:ℝ):
    j.l2 (P.w x)≤j.sqScale P*qcost P x:=by
  rw [j.l2_eq (P.w_pos _),sqScale,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (inv_width P _ (by cases j <;> simp [degree])) (j.l2_nn _)

end Jet
end UV.LocalNormal
