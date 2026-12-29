import UV.OpticalEndpointLightAtoms

/-! The lower comparison follows from a supporting line to s ↦ 1/(x+s) and the exact mean. The upper comparison uses the absence of transitions below threshold. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

open UV.RadialPhoton
namespace Atoms
variable {I:Type} (s w:I→ℝ) {a b c:ℝ}
variable (p:∀ i,0≤w i) (h:HasSum w 1) (d:∀ i,w i≠0→a≤s i) (l:0≤a)

theorem tangent {x y b:ℝ} (o:0<x) (g:0≤y) (t:0≤b):
    (x+b)⁻¹+(b-y)*((x+b)⁻¹)^2≤(x+y)⁻¹:=by
  have u:=add_pos_of_pos_of_nonneg o t
  have v:=add_pos_of_pos_of_nonneg o g
  field_simp
  nlinarith only [sq_nonneg (b-y)]

include p h d l
theorem sandwich (t:0≤b) (m:HasSum (fun i=>s i*w i) c) (e:c≤b):
    PhotonSandwich (law s w) a b:=by
  intro x o
  have g:=inverse_sum s w p h d l x o
  constructor
  · have u:=(h.mul_right (x+b)⁻¹).add (((h.mul_left b).sub m).mul_right (((x+b)⁻¹)^2))
    rw [mul_one,one_mul] at u
    apply le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr e) (sq_nonneg ((x+b)⁻¹))))
    refine hasSum_le ?_ u g
    intro i
    by_cases q:w i=0
    · simp [q]
    convert mul_le_mul_of_nonneg_left (tangent o (l.trans (d i q)) t) (p i) using 1
    ring
  have v:=h.mul_right (x+a)⁻¹
  rw [one_mul] at v
  refine hasSum_le ?_ g v
  intro i
  by_cases q:w i=0
  · simp [q]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (add_pos_of_pos_of_nonneg o l) (add_le_add le_rfl (d i q))) (p i)

end Atoms

end UV.RadialLight
