import UV.ContinueRelativeSoftTrace
import Mathlib.Tactic

/-! One massive vector on the reconstructed Euclidean sector plane. The projector
uses the normalized momentum and the conserved probe is a unit polarization. -/
noncomputable section
namespace UV.ProcaPlane
open UV.SectorPlane
open scoped RealInnerProductSpace

abbrev Momentum := EuclideanPlaneMomentum
abbrev Tensor := Module.End ℝ Momentum

def dyad (q k : Momentum) : Tensor := (innerSL ℝ k).toLinearMap.smulRight q

def transverse (q : Momentum) (hq : q≠0) : Tensor :=
  1 - (longitudinalProjection (euclideanMomentumUnit q hq)).toLinearMap

def projected (s : ℝ) (q : Momentum) (hq : q≠0) : Tensor :=
  (‖q‖^2+s)⁻¹ • transverse q hq

def proca (s : ℝ) (q : Momentum) : Tensor :=
  (‖q‖^2+s)⁻¹ • (1+s⁻¹ • dyad q q)

def kinetic (s : ℝ) (q : Momentum) : Tensor := (‖q‖^2+s) • 1-dyad q q

theorem dyad_mul (q k v w : Momentum) :
    dyad q k * dyad v w = ⟪k,v⟫ • dyad q w := by
  apply LinearMap.ext
  intro x
  change ⟪k,⟪w,x⟫ • v⟫ • q=⟪k,v⟫ • (⟪w,x⟫ • q)
  rw [real_inner_smul_right,smul_smul,mul_comm]

theorem proca_inverse {s : ℝ} (hs : 0<s) (q : Momentum) :
    kinetic s q * proca s q=1 ∧ proca s q * kinetic s q=1 := by
  have hx : 0<‖q‖^2+s := by positivity
  unfold kinetic proca
  simp only [sub_mul,mul_sub,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    dyad_mul,real_inner_self_eq_norm_sq,smul_smul,smul_add,smul_sub]
  constructor <;> match_scalars <;> field_simp <;> ring

/-- On the same momentum the mass difference reproduces the two-propagator
zero-transfer term used in the contact, including the longitudinal mode. -/
theorem same_momentum_resolvent {s r : ℝ} (hs : 0<s) (hr : 0<r) (q : Momentum) :
    proca s q-proca r q=(r-s) • (proca s q*proca r q) := by
  have diff : kinetic r q-kinetic s q=(r-s) • (1:Tensor) := by unfold kinetic; module
  calc _ = proca s q*(kinetic r q*proca r q)-(proca s q*kinetic s q)*proca r q := by
              rw [(proca_inverse hr q).1,(proca_inverse hs q).2,mul_one,one_mul]
       _ = proca s q*(kinetic r q-kinetic s q)*proca r q := by noncomm_ring
       _ = _ := by rw [diff,mul_smul_comm,mul_one,smul_mul_assoc]

theorem projector_pole {s : ℝ} (hs : 0<s) (q : Momentum) (hq : q≠0) :
    projected s q hq=proca s q-(s*‖q‖^2)⁻¹ • dyad q q := by
  have hn := norm_ne_zero_iff.mpr hq
  have hx : 0<‖q‖^2+s := by positivity
  have unit : (longitudinalProjection (euclideanMomentumUnit q hq)).toLinearMap =
      (‖q‖^2)⁻¹ • dyad q q := by
    apply LinearMap.ext; intro v
    change ⟪‖q‖⁻¹ • q,v⟫ • (‖q‖⁻¹ • q)=(‖q‖^2)⁻¹ • (⟪q,v⟫ • q)
    rw [real_inner_smul_left,smul_smul,smul_smul]; congr 1; ring
  simp only [projected,transverse,proca,unit,smul_sub,smul_add,smul_smul]
  match_scalars <;> field_simp
  ring

theorem conserved_readout {s : ℝ} (hs : 0<s) (q : Momentum) (hq : q≠0)
    (u : UnitVector Momentum) (h : ⟪q,u.val⟫=0) :
    projected s q hq u.val=proca s q u.val := by
  rw [projector_pole hs q hq]
  change proca s q u.val - (s*‖q‖^2)⁻¹ • (⟪q,u.val⟫ • q)=_
  rw [h,zero_smul,smul_zero,sub_zero]

private theorem proca_pair {s r : ℝ} (hs : 0<s) (hr : 0<r) (q k : Momentum) :
    LinearMap.trace ℝ Momentum (proca s q * proca r k) =
      (4+‖q‖^2/s+‖k‖^2/r+⟪q,k⟫^2/(s*r))/((‖q‖^2+s)*(‖k‖^2+r)) := by
  have hq : 0<‖q‖^2+s := by positivity
  have hk : 0<‖k‖^2+r := by positivity
  have tr (v w : Momentum) : LinearMap.trace ℝ Momentum (dyad v w)=⟪w,v⟫ := LinearMap.trace_smulRight _ _
  simp only [proca,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one,dyad_mul,
    map_smul,map_add,LinearMap.trace_one,UV.RelativeSoft.soft_momentum_finrank,
    tr,
    real_inner_self_eq_norm_sq,real_inner_comm k q,smul_eq_mul]
  push_cast
  field_simp
  ring

/-- Complete zero-transfer contact minus shifted bubble, traced over four
vector coordinates on the same plane. The two masses need not coincide. -/
theorem proca_cost {s r : ℝ} (hs : 0<s) (hr : 0<r) (q p : Momentum) :
    let x := ‖q‖^2
    let y := ‖q+p‖^2
    LinearMap.trace ℝ Momentum (proca s q * (proca r q-proca r (q+p))) =
      3/(x+s)*((x+r)⁻¹-(y+r)⁻¹)+(x*‖p‖^2-⟪q,p⟫^2)/(s*r*(x+s)*(y+r)) := by
  intro x y
  rw [mul_sub,map_sub,proca_pair hs hr,proca_pair hs hr,real_inner_self_eq_norm_sq,inner_add_right,real_inner_self_eq_norm_sq]
  have ypos : 0<y+r := by dsimp [y]; positivity
  have xp : 0<x+s := by dsimp [x]; positivity
  have xr : 0<x+r := by dsimp [x]; positivity
  have relation : y=x+2*⟪q,p⟫+‖p‖^2 := by exact norm_add_sq_real q p
  change (4+x/s+x/r+x^2/(s*r))/((x+s)*(x+r))-
    (4+x/s+y/r+(x+⟪q,p⟫)^2/(s*r))/((x+s)*(y+r))=_
  field_simp
  rw [relation]
  ring

end UV.ProcaPlane
