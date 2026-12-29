import UV.TransverseBasisProjection
import UV.MagneticConversionClusterIncidence

/-! Contract one annihilation leg with its creation leg in the actual spatial conversion rules. The real tensor is independent of the chosen transverse frame and has zero trace contribution at k = 0. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SliceFrame

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.PauliFierz UV.Conversion
local notation "S" => Spatial

def tensor (L:ℝ) (k:S) (i j:Fin 3):ℝ:=
  (‖k‖^2*(if i=j then 1 else 0)-k i*k j)/(2*L^2*‖k‖)

theorem zero_tensor (L:ℝ) (i j:Fin 3) : tensor L 0 i j=0:=by simp [tensor]

theorem scalar_product (L:ℝ) (k u v:S) (i j:Fin 3):
    magnet L k u i*conj (magnet L k v j)=
      ((rot i k u*rot j k v/(2*L^2*‖k‖):ℝ):ℂ):=by
  rw [magnet, magnet, map_div₀, map_mul, Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal,
    div_mul_div_comm,←Complex.ofReal_mul,←sq, mul_pow,Real.sq_sqrt (by positivity),Complex.ofReal_div,
    show L^2*(2*‖k‖)=2*L^2*‖k‖ by ring,Complex.ofReal_mul]
  congr 1
  rw [mul_mul_mul_comm, mul_neg,Complex.I_mul_I, neg_neg, one_mul, Complex.ofReal_mul]

theorem magnetic_sum (R:Polarization) (L:ℝ) (k:S) (i j:Fin 3) :
    (∑ r:Fin 2,magnet L k (R.vec k r) i*conj (magnet L k (R.vec k r) j))=
      (tensor L k i j:ℂ):=by
  simp only [scalar_product, ←Complex.ofReal_sum, ←Finset.sum_div,rot_contraction,tensor]

open Cluster

theorem sewn (P:Depth) (R:Polarization) (k x y:S) (i j:Fin 3) :
    (∑ r:Fin 2,(Leg.light P R i r false).factor k x*(Leg.light P R j r true).factor k y)=
      (osc k x*conj (osc k y))*(tensor P.L k i j:ℂ):=by
  rw [←magnetic_sum R,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _=>?_
  simp [Leg.factor,Leg.light]
  ring

theorem trace (L:ℝ) (k:S) :
    (∑ i:Fin 3,tensor L k i i)=‖k‖/L^2:=by
  have a:(∑ i:Fin 3,k i*k i)=‖k‖^2:=by
    rw [←real_inner_self_eq_norm_sq]
    simp [PiLp.inner_apply,RCLike.inner_apply]
  simp only [tensor,if_true,mul_one,←Finset.sum_div,Finset.sum_sub_distrib,a,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases h:k=0
  · simp [h]
  by_cases b:L=0
  · simp [b]
  have q:=norm_ne_zero_iff.mpr h
  field_simp
  ring


end UV.SliceFrame
