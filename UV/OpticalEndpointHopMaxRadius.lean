import UV.OpticalEndpointHopMaxIntegral

/-! Two neighboring time cells suffice to control the change of a harmonic readout along the radial trajectory. The bound is uniform on the closed slab. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Hopping
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone
namespace Window
open Gap

variable {T:ℝ}
def holder (p:RadialHistory T) := 2*Gap.chain p+rough p

theorem holder_nn (p:RadialHistory T) : 0≤holder p :=
  add_nonneg (mul_nonneg (by norm_num) (chain_nn p)) (rough_nn p)

theorem two_cells {p:RadialHistory T} (h:Gap.envelope p≠⊤)
    {s t:ℝ} (a:s∈Icc 0 T) (b:t∈Icc 0 T) (o:s≤t)
    {n:ℕ} (v:t-s≤step T n) :
    |p.val s-p.val t|≤holder p*shrink^n := by
  obtain ⟨k,hk,u⟩:=grid_cover a n
  have e:=cell_modulus h hk u
  have z:0≤rough p*shrink^n:=mul_nonneg (rough_nn p) (pow_nonneg shrink_pos.le n)
  have left := abs_sub_le (p.val s) (p.val (grid T n k)) (p.val t)
  rw [abs_sub_comm (p.val (grid T n k))] at left
  by_cases q:t≤grid T n (k+1)
  · have r:=cell_modulus h hk (show t∈Icc (grid T n k) (grid T n (k+1)) from
      ⟨u.1.trans o,q⟩)
    unfold holder
    nlinarith only [e,left,r,z]
  have hk':k+1<2^n:=by
    by_contra! d
    have c:k+1=2^n:=by omega
    rw [c,grid_last] at q;exact q b.2
  have l:=grid_length T n (k+1)
  have r:=cell_modulus h hk' (show t∈Icc (grid T n (k+1)) (grid T n (k+1+1)) from
    ⟨le_of_not_ge q,by linarith [u.2]⟩)
  have w:=abs_sub_le (p.val t) (p.val (grid T n (k+1))) (p.val (grid T n k))
  unfold holder
  nlinarith only [w,rough_controls h hk,r,e,left]

theorem exp_change {A x y:ℝ} (a:A≤x) (b:A≤y) :
    |exp (-x)-exp (-y)|≤exp (-A)*|x-y| := by
  have e (u v:ℝ) (h:A≤u) : exp (-u)-exp (-v)≤exp (-A)*|u-v| := by
    have c:=mul_le_mul_of_nonneg_left (add_one_le_exp (u-v)) (exp_nonneg (-u))
    rw [←exp_add,show -u+(u-v)= -v by ring] at c
    refine le_trans (b:=exp (-u)*|u-v|) ?_
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg h)) (abs_nonneg _))
    have d:=mul_le_mul_of_nonneg_left (neg_le_abs (u-v)) (exp_nonneg (-u))
    linarith
  refine abs_sub_le_iff.mpr ⟨e x y a,?_⟩
  rw [abs_sub_comm x y]
  exact e y x b

theorem absorb_frequency {A x:ℝ} (a:0<A) :
    exp (-(A*x))*x≤2*A⁻¹*exp (-(A/2*x)) := by
  have e:=add_one_le_exp (A/2*x)
  have h : x≤2*A⁻¹*exp (A/2*x) := by
    field_simp
    ring_nf at e ⊢
    linarith
  have r:=mul_le_mul_of_nonneg_left h (exp_nonneg (-(A*x)))
  rw [mul_left_comm (exp _) (2*A⁻¹),←exp_add,show -(A*x)+A/2*x= -(A/2*x) by ring] at r
  exact r

end Window

end Hopping

end UV.OpticalMoment
