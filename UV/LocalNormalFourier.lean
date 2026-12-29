import UV.LocalNormalJetLine

/-! Positive phase spatial Fourier convention. The first derivative contributes minus i times the momentum projected onto the corresponding unit vector. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field


def fourier (k:S) (f:S→ℂ):ℂ:=∫ z,twoBandDisplacementWave k z*f z

namespace Jet
def axis (i:Fin 3):UnitVector S:=⟨EuclideanSpace.single i 1,by simp⟩

theorem axis_inner (x:S) (i:Fin 3):inner ℝ x (axis i).val=x i:=by
  simp [axis,EuclideanSpace.inner_single_right]

def symbol:Jet→S→ℂ
 | .scalar=>fun _=>1
 | .partialD i=>fun k=>-Complex.I*(k i)

theorem fst (k:S) (i:Fin 3) (w:ℝ):
    fderiv ℝ (twoBandSpatialHop 1 w) k (axis i).val=
    exp (-(w^2*‖k‖^2))*(-(w^2)*(2*k i)):=by
  have h:twoBandSpatialHop 1 w=fun x=>exp (-(w^2)*‖x‖^2):=by
    funext;simp [twoBandSpatialHop]
  have b:=((hasStrictFDerivAt_norm_sq k).hasFDerivAt.const_mul (-(w^2))).exp
  rw [h,b.fderiv]
  change exp (-(w^2)*‖k‖^2)*(-(w^2)*((2 • innerSL ℝ k) (axis i).val))=_
  rw [two_nsmul,ContinuousLinearMap.add_apply,innerSL_apply,axis_inner,two_mul,neg_mul]

theorem phase (i:Fin 3) {w:ℝ} (p:0<w) (k:S):
    fourier k (fun z=>((Jet.partialD i).K z (w^2):ℂ))=
    symbol (.partialD i) k*exp (-(w^2*‖k‖^2)):=by
  have e:=twoBand_displacement_fourier_derivative 1 p (fun _:Fin 1=>axis i) k
  simp only [iteratedFDeriv_one_apply,fst,Fin.prod_univ_one,axis_inner,Complex.ofReal_one,one_mul] at e
  let b:=Complex.I/(2*(w:ℂ)^2)
  refine Eq.trans ?_ ((congrArg (fun x=>b*x) e).trans ?_)
  · dsimp only
    rw [fourier,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [gradient _ _ (by positivity),physical p]
    unfold b;push_cast
    rw [show twoBandDisplacementWave k z*
      (-↑(z i)/(2*(w:ℂ)^2)*↑(twoBandDisplacementDensity w z))=
      (-1:ℂ)/(2*(w:ℂ)^2)*(twoBandDisplacementWave k z*((z i:ℂ)*twoBandDisplacementDensity w z))
      by ring]
    linear_combination (twoBandDisplacementWave k z*(z i:ℂ)*twoBandDisplacementDensity w z/
      (2*(w:ℂ)^2)) * (Complex.I_sq.symm)
  dsimp only [b,symbol]
  have u: (w:ℂ)≠0:=by exact_mod_cast p.ne'
  push_cast;field_simp

end Jet
end UV.LocalNormal
