import UV.PauliFierzPolarization
import UV.MagneticConversionPhoton
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! A Borel orthonormal frame on the fixed sector plane. At zero take the coordinate frame. The two transverse vectors stay unit there as well as on the punctured space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SliceFrame

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.PauliFierz UV.Conversion
local notation "S" => Spatial

def standard : OrthonormalBasis (Fin 3) ℝ Spatial :=
  EuclideanSpace.basisFun _ _

def normal (k:S) := if k=0 then standard 0 else ‖k‖⁻¹ • k

theorem normalized {k:S} (a:k≠0) : ‖‖k‖⁻¹ • k‖=1:=by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr a)]

theorem normal_unit (k:S) : ‖normal k‖=1:=by
  unfold normal
  split
  · exact standard.orthonormal.norm_eq_one _
  · exact normalized ‹_›

theorem normal_m : Measurable normal :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_id.norm.inv.smul measurable_id)

def chosen (k:S) : OrthonormalBasis (Fin 3) ℝ Spatial :=
  standard.map (Submodule.span ℝ {standard 0 - normal k})ᗮ.reflection

theorem zero_axis (k:S) : chosen k 0=normal k:=by
  rw [chosen,OrthonormalBasis.map_apply]
  exact Submodule.reflection_sub ((standard.orthonormal.norm_eq_one 0).trans (normal_unit k).symm)

theorem chosen_m (i:Fin 3) : Measurable (fun k=>chosen k i):=by
  have a:Measurable (fun k=>standard 0 - normal k):=measurable_const.sub normal_m
  simp only [chosen, OrthonormalBasis.map_apply, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  simp only [two_smul]
  have g:Continuous (fun x:S=>inner ℝ x (standard i)):=continuous_id.inner continuous_const
  have b:=((g.measurable.comp a).div (a.norm.pow_const 2)).smul a
  exact ((b.add b).sub measurable_const).neg

def fixed : Frame where
  basis:=chosen
  m:=chosen_m
  axis k a:=(zero_axis k).trans (if_neg a)

def pair (f:Frame) : Polarization where
  vec p i:=(f.ε (p,i)).val
  m:=measurable_pi_lambda _ fun i=>f.m i.succ
  unit _ _:=(f.ε _).property
  independent p:=(f.basis p).orthonormal.2 (show (0:Fin 2).succ≠(1:Fin 2).succ by decide)
  transverse p i:=f.transverse (p,i)

theorem borel_pair :
    ∃ R:Polarization,∀ k i,R.vec k i=chosen k i.succ ∧
      ‖R.vec k i‖=1 ∧ inner ℝ k (R.vec k i)=0:=
  ⟨pair fixed,fun k i=>⟨rfl,(pair fixed).unit k i,(pair fixed).transverse k i⟩⟩


end UV.SliceFrame
