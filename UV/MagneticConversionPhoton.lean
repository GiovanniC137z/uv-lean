import UV.MagneticConversionSpin

/-! Two measurable orthonormal transverse polarizations. The magnetic coefficient has a removable zero at p = 0 and grows at most like √(2|p|)/L. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane
local notation "S" => Spatial

structure Polarization where
  vec:S→Fin 2→S
  m:Measurable vec
  unit:∀ k r,‖vec k r‖=1
  independent:∀ k,inner ℝ (vec k 0) (vec k 1)=0
  transverse:∀ k r,inner ℝ k (vec k r)=0

def rot (i:Fin 3) (p v:S):=p (i+1)*v (i+2)-p (i+2)*v (i+1)

theorem rot_bound (p v:S) (u:‖v‖=1) (i:Fin 3):‖rot i p v‖≤2*‖p‖:=by
  have m (j k:Fin 3):‖p j*v k‖≤‖p‖:=by
    have r:=mul_le_mul (PiLp.norm_apply_le p j) (PiLp.norm_apply_le v k) (norm_nonneg _) (norm_nonneg _)
    rwa [u,mul_one,←norm_mul] at r
  exact (norm_sub_le ..).trans ((add_le_add (m _ _) (m _ _)).trans_eq (two_mul _).symm)

def magnet (L:ℝ) (p v:S) (i:Fin 3):ℂ:=
  Complex.I * (rot i p v:ℂ) / ((L * √(2*‖p‖):ℝ):ℂ)

theorem magnet_bound {L:ℝ} (a:0<L) (p v:S) (u:‖v‖=1) (i:Fin 3):
    ‖magnet L p v i‖≤L⁻¹ * (1+‖p‖):=by
  rw [magnet,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (show 0≤L * √(2*‖p‖) by positivity)]
  have b:=mul_nonneg (show (0:ℝ)≤2 by norm_num) (norm_nonneg p)
  by_cases e:‖p‖=0
  · simp only [e,mul_zero,sqrt_zero,div_zero];positivity
  have q:0<‖p‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm e)
  rw [div_le_iff₀ (by positivity),mul_mul_mul_comm,inv_mul_cancel₀ a.ne',one_mul]
  refine (rot_bound p v u i).trans ?_
  have s:√(2*‖p‖)≤1+‖p‖:=(sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  exact (mul_self_sqrt b).symm.trans_le (mul_le_mul_of_nonneg_right s (sqrt_nonneg _))

theorem magnet_m (L:ℝ) (R:Polarization) (i:Fin 3):
    Measurable (fun x:S×Fin 2=>magnet L x.1 (R.vec x.1 x.2) i):=by
  have a:Measurable (fun x:S×Fin 2=>R.vec x.1 x.2):=by
    exact (measurable_from_prod_countable_left fun j=>(measurable_pi_apply j).comp R.m)
  have c (j:Fin 3):Measurable (fun x:S×Fin 2=>R.vec x.1 x.2 j):=
    (PiLp.continuous_apply 2 _ j).measurable.comp a
  unfold magnet rot
  fun_prop


end UV.Conversion
