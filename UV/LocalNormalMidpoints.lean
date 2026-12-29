import UV.LocalNormalExtensive
import UV.MagneticConversionClusterRouting

/-! The sampling positions are actual chord midpoints. The entire cost of translating the cluster bound back to endpoints is paid by the heat displacements. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
variable {n:ℕ}
local notation "V" => Fin (n+1)
local notation "Rel" => (Fin n→S)
variable {I:Type}
namespace Network
variable (G:Network n (n+1) I)
local notation "Y" => Sample (Fin (n+1))
local notation "Sl" => (Fin (n+1)→ℝ)
local notation "Z" => ((Fin (n+1)→ℝ) × (Fin n→S))

@[fun_prop] theorem shift_m {m:ℕ} (A:Network n m I) (i:Fin m):
    Measurable (fun x=>A.shift x i):=by unfold shift;fun_prop

def middle (x:Rel) (i:V):S:=anchor x i-(1/2:ℝ) • G.shift x i

theorem middle_exact (a:∀ i,G.src i=i) (x:Rel) (i:V):
    G.middle x i=(1/2:ℝ) • (anchor x i+anchor x (G.dst i)):=by
  rw [middle,shift,a];module

theorem middle_m:Measurable G.middle:=by
  apply measurable_pi_iff.mpr
  intro i;unfold middle;fun_prop

theorem middle_le (x:Rel) (i:V):‖G.middle x i-anchor x i‖≤‖G.shift x‖:=by
  rw [middle,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
    Real.norm_of_nonneg (by norm_num:(0:ℝ)≤1/2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (norm_le_pi_norm _ _)

theorem payment (x:Rel):
    (∏ i,weight (4+4*n) ‖G.shift x i‖)*(1+2*‖G.shift x‖)^(4*n)≤
    2^(4*n)*G.decayProduct x:=by
  have a (t:ℝ):weight (4+4*n) t=weight (4*n) t*weight 4 t:=by
    rw [weight,pow_add,mul_inv,mul_comm];rfl
  simp_rw [a]
  rw [Finset.prod_mul_distrib, mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _=>(weight_pos _ (norm_nonneg _)).le)
  refine (mul_le_mul_of_nonneg_right (weight_prod _ _) (by positivity)).trans ?_
  rw [weight,←div_eq_inv_mul,div_le_iff₀ (by positivity),←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

end Network
end UV.LocalNormal
