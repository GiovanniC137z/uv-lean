import UV.MagneticConversionHeat
import UV.MagneticConversionPhoton

/-! Curl divided by L√(2|p|), with the two transverse modes kept until the annihilation integral. The kernel envelope is uniform for small and large |p|. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane
local notation "S" => Spatial

def lightRule {L:ℝ} (p:0<L) (R:Polarization) (i:Fin 3):Channel helicityMeasure where
  d x:=L*‖x.1‖
  dm:=by fun_prop
  dn x:=mul_nonneg p.le (norm_nonneg _)
  hit x:=magnet L x.1 (R.vec x.1 x.2) i
  hm:=magnet_m L R i
  b _:=1
  mass:=memLp_const _
  C:=L⁻¹*(3+L⁻¹)^3
  cp:=by positivity
  major:=by
    rintro ⟨k,j⟩
    refine (magnet_bound p _ _ (R.unit k j) i).trans ?_
    dsimp only
    rw [norm_one,mul_one,tail,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),
      mul_assoc,←pow_succ',mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (pow_le_pow_left₀ (by positivity)
      ((show 1+‖k‖≤3+‖k‖ by linarith).trans (boost p (norm_nonneg k))) 3).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (le_add_of_nonneg_right (mul_nonneg p.le (norm_nonneg k))) (by decide)) (by positivity)


end UV.Conversion
