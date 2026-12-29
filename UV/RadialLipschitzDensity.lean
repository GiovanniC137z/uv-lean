import UV.RadialLipschitzDominated

/-! Undo the square-root chart when writing the literal manuscript density. The derivative is evaluated only inside (0,1). -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.Decay.Localization

set_option maxHeartbeats 1300000

open Band
open scoped NNReal

variable {S:Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (d:Chart) (u:Chart.Space S)

def radial (r:ℝ):S:=(√(d.f r))⁻¹ • u r

theorem original {r:ℝ} (a:r∈interval):√(d.f r) • radial d u r=u r:=by
  rw [radial,smul_inv_smul₀ (sqrt_pos.mpr (d.pos a)).ne']

theorem radial_norm {r:ℝ} (a:r∈interval):d.f r*‖radial d u r‖^2=‖u r‖^2:=by
  have z:=congrArg (fun x:S=>‖x‖^2) (original d u a)
  dsimp only at z
  rwa [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt (d.pos a).le] at z

def cost (w:ℝ→ℝ) (r:ℝ):ℝ:=d.f r * |deriv w r|^2 * ‖radial d u r‖^2

theorem density {w:ℝ→ℝ} {D:ℝ} (a:Bound (deriv w) D) :
    Integrable (cost d u w) dr ∧ mass (deriv w) u=∫ r,cost d u w r ∂dr:=by
  have g:(fun r=>deriv w r^2*‖u r‖^2)=ᵐ[dr] cost d u w:=by
    filter_upwards [radial_ae] with r hr
    rw [cost,←radial_norm d u hr,sq_abs]
    ring
  exact ⟨(a.integrable u).congr g,integral_congr_ae g⟩


end UV.WilsonForm.Decay.Localization
