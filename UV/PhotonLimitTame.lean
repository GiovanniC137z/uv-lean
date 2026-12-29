import UV.PhotonLimitCross

/-! Uniformly bounded dimensionless mode functions. Joint measurability is needed only for the version under the product integral. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
open Parameters Mesh
namespace Family
variable {P:Parameters} {C q:ℝ} (G:Family P C q)

set_option synthInstance.maxHeartbeats 120000


def Tame (K:Spatial→ℝ→ℝ):Prop:=
  (∃ M,∀ᵐ u:Spatial ∂volume,Continuous (K u) ∧ ∀ t,|K u t|≤M) ∧
    AEStronglyMeasurable (fun z:PairSpace×Spatial=>K z.2 (delay z.1)) (volume.prod volume)

theorem tame_free (v w:Spatial):Tame (fun u=>core u v w):=by
  refine ⟨⟨‖v‖*‖w‖,?_⟩,?_⟩
  · filter_upwards with u
    exact ⟨by unfold core;fun_prop,fun t=>core_abs u v w t⟩
  have a:Measurable (fun x:ℝ×Spatial=>core x.2 v w x.1):=by
    unfold core
    simp_rw [trans_formula]
    fun_prop
  have r:Measurable (fun z:PairSpace×Spatial=>(delay z.1,z.2)):=by unfold delay;fun_prop
  exact (a.comp r).aestronglyMeasurable

def dressed (K:Spatial→ℝ→ℝ) (z:PairSpace):=∫ u,fuel u*phase u z*K u (delay z)
def raw (K:Spatial→ℝ→ℝ) (f g:Profile) (u:Spatial):=Mesh.coeff*‖u‖⁻¹*cross (K u) u f g

def joined (K:Spatial→ℝ→ℝ) (f g:Profile) (z:PairSpace×Spatial):=
  fuel z.2*integrand (K z.2) z.2 f g z.1
variable {K:Spatial→ℝ→ℝ}
theorem Tame.joint (h:Tame K) (f g:Profile):
    Integrable (joined K f g) (volume.prod volume):=by
  obtain ⟨⟨M,b⟩,c⟩:=h
  have A:Measurable (fun z:PairSpace×Spatial=>phase z.2 z.1):=by unfold phase;fun_prop
  have B:Measurable (fun z:PairSpace×Spatial=>weight f g z.1):=(weight_ct f g).measurable.comp measurable_fst
  have D:Measurable (fun z:PairSpace×Spatial=>fuel z.2):=fuel_m.comp measurable_snd
  refine (((weight_int f g).norm.mul_prod fuel_int).mul_const M).mono'
    (D.aestronglyMeasurable.mul ((c.mul A.aestronglyMeasurable).mul B.aestronglyMeasurable)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae b] with z r
  simp only [joined,integrand,Real.norm_eq_abs,abs_mul,abs_of_nonneg (fuel_nn _)]
  have h':|K z.2 (delay z.1)*phase z.2 z.1|≤M:=by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (r.2 _)
  rw [abs_mul] at h'
  calc
    _≤fuel z.2*(M*|weight f g z.1|):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h' (abs_nonneg _)) (fuel_nn _)
    _=_:=by ring

end Family
end Cell
end UV.PhotonLimit
