import UV.OpticalEndpointFormSpin
import UV.OpticalEndpointFormCharacter

/-! Normalized matter waves in the active one- or two-dimensional spin subspace. The second family uses opposite momentum for the conjugate hole coordinate. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.OpticalMoment UV.SectorPlane
open UV.OpticalMoment.Model
namespace Band
variable {cal:Bool} (M:Model cal)

abbrev Mode (n:ℕ):=Fin n × Site
variable {n:ℕ} (u:SpinFrame n)
def modeFn (i:Mode n) (x:Mesh):=basisTone M i.2 x.1*u i.1 x.2
theorem mode_mem (i:Mode n):MemLp (modeFn M u i) 2 M.meshLaw:=by
  have a:Measurable (fun x:Mesh=>u i.1 x.2):=(measurable_of_finite (u i.1)).comp measurable_snd
  have b:Measurable (modeFn M u i):=
    (((M.placeWave_c i.2).measurable.comp measurable_fst).div_const _).mul a
  refine MemLp.of_bound b.aestronglyMeasurable
    (1/‖(√M.cellSize:ℂ)‖*(∑ j,‖u i.1 j‖)) (ae_of_all _ fun x=>?_)
  rw [modeFn,norm_mul,basisTone,norm_div,M.placeWave_unit]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f:=fun j=>‖u i.1 j‖) (fun _ _=>norm_nonneg _) (Finset.mem_univ _))
    (by positivity)

def modeVec (i:Mode n):Lp ℂ 2 M.meshLaw:=(mode_mem M u i).toLp _
theorem mode_on (h:unitFrame u):Orthonormal ℂ (modeVec M u):=by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [L2.inner_def]
  let f:=fun x=>basisTone M j.2 x*conj (basisTone M i.2 x)
  let g:=fun a=>u j.1 a*conj (u i.1 a)
  have z:∀ᵐ x ∂M.meshLaw,⟪modeVec M u i x,modeVec M u j x⟫=f x.1*g x.2:=by
    filter_upwards [(mode_mem M u i).coeFn_toLp,(mode_mem M u j).coeFn_toLp] with x e a
    rw [RCLike.inner_apply,modeVec,modeVec,e,a,modeFn,modeFn,map_mul]
    unfold f g
    ring
  rw [integral_congr_ae z,integral_prod_mul f g,integral_count]
  unfold f g
  rw [h,wave_inner]
  obtain ⟨a,k⟩:=i
  obtain ⟨b,l⟩:=j
  by_cases p:a=b <;> by_cases q:k=l <;> simp [p,q]

def opposite :Mode n≃Mode n:=Equiv.prodCongr (Equiv.refl _) (Equiv.neg _)
theorem opposite_on (h:unitFrame u):Orthonormal ℂ ((modeVec M u) ∘ opposite):=
  (mode_on M u h).comp opposite opposite.injective

end Band

end UV.WilsonForm
