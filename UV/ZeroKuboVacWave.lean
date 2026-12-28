import UV.ZeroKuboVacSpace
import Mathlib.Tactic.FinCases

/-! The physical reciprocal grid has exactly trivial character on every spatial period. Orthogonality follows by invariance under a change of origin. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R : ℝ}
def wind (R : ℝ) := repairTorusMomentum (side R) (side R) (side R)

theorem harmonic_cont (R : ℝ) (k : Mode) : Continuous (harmonic R k) := by
  unfold harmonic spatialWave
  fun_prop

theorem harmonic_unit (R : ℝ) (k : Mode) (x : Spatial) : ‖harmonic R k x‖=1 := by
  simp [harmonic,spatialWave,Complex.norm_exp,Complex.mul_re]

theorem harmonic_add (R : ℝ) (k : Mode) (x y : Spatial) :
    harmonic R k (x+y) = harmonic R k x*harmonic R k y := by
  simp only [harmonic,spatialWave,inner_add_right,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem harmonic_lip (R : ℝ) (k : Mode) (x y : Spatial) :
    ‖harmonic R k x-harmonic R k y‖≤freq R k * ‖x-y‖ :=
  (spatial_wave_difference _ _ _).trans (min_le_right ..)

variable (hr : 0<R)
include hr
theorem harmonic_period (k : Mode) (n : ℤ × ℤ × ℤ) : harmonic R k (wind R n)=1 := by
  let m := k.val 0*n.1+k.val 1*n.2.1+k.val 2*n.2.2
  have he : ⟪p R k,wind R n⟫=(m:ℝ)*(2*π) := by
    rw [PiLp.inner_apply,Fin.sum_univ_three]
    simp [wind,repairTorusMomentum,p,orderedTorusMomentum,side,RCLike.inner_apply,m]
    field_simp
  rw [harmonic,spatialWave,he,Complex.ofReal_mul,Complex.ofReal_intCast]
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,mul_comm, mul_assoc]
  exact Complex.exp_int_mul_two_pi_mul_I m

theorem harmonic_shift (k : Mode) (x : Spatial) (n : ℤ × ℤ × ℤ) :
    harmonic R k (x+wind R n)=harmonic R k x := by
  rw [harmonic_add,harmonic_period hr,mul_one]

theorem shift_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Spatial → E) (hf : Continuous f)
    (hp : ∀ x n,f (x+wind R n)=f x) (y : Spatial) :
    (∫ x,f (x+y) ∂box R) = ∫ x,f x ∂box R := by
  let L := side R
  have hm : MeasurePreserving (fun x => twoBandCellReduce L L L (x- -y)) (box R) (box R) :=
    twoBand_cell_origin_preserving (side_pos hr) (side_pos hr) (side_pos hr) (-y)
  have he (x : Spatial) : f (twoBandCellReduce L L L (x- -y))=f (x+y) := by
    rw [sub_neg_eq_add]
    exact hp _ _
  simp_rw [←he]
  rw [←integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable,hm.map_eq]

theorem p_injective : Function.Injective (p R) := by
  intro j k h
  apply Subtype.ext
  ext i
  have ht := congrArg (fun x : Spatial => x i) h
  have he := mul_left_cancel₀ (one_div_pos.mpr hr).ne'
    (show 1/R * (j.val i:ℝ)=1/R * (k.val i:ℝ) from ht)
  exact_mod_cast he

omit hr in
theorem pair_phase (R : ℝ) (j k : Mode) (x : Spatial) :
    harmonic R j x * conj (harmonic R k x)=spatialWave (p R j-p R k) x := by
  simp only [harmonic,spatialWave,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    ←Complex.exp_add,inner_sub_left,Complex.ofReal_sub]
  congr 1
  ring

theorem separate {j k : Mode} (h : j≠k) :
    ∃ x,harmonic R j x * conj (harmonic R k x)= -1 := by
  let d := p R j-p R k
  have hd : d≠0 := sub_ne_zero.mpr ((p_injective hr).ne h)
  have hn := norm_ne_zero_iff.mpr hd
  refine ⟨(π/‖d‖^2) • d,?_⟩
  have he : ⟪d,(π/‖d‖^2) • d⟫=π := by
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  rw [pair_phase]
  change Complex.exp (_*(⟪d,_⟫:ℂ))=_
  rw [he,mul_comm,Complex.exp_pi_mul_I]

end UV.SlabPhoton.Vacuum
