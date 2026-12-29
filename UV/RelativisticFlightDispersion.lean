import UV.RelativisticFlightVisits

/-! The Gaussian characteristic deficit exactly integrates to the massive relativistic symbol. Integration is performed in the symmetric heat draw before summing the bins. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m T:ℝ}

def energy (m k:ℝ):=√(m^2+k^2)
def psi (m k:ℝ):=energy m k-m
theorem energy_pos (hm:0<m) (k:ℝ):0<energy m k:=by unfold energy;positivity
theorem energy_ge (m k:ℝ):m≤energy m k:=
  (le_abs_self _).trans (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg k) : m^2≤m^2+k^2))
theorem psi_pos (m k:ℝ):0≤psi m k:=sub_nonneg.mpr (energy_ge _ _)
theorem psi_bound (hm:0<m) {k:ℝ} (hk:0≤k):psi m k≤k:=by
  rw [psi,sub_le_iff_le_add,energy,Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith⟩
theorem psi_zero (hm:0<m):psi m 0=0:=by simp [psi,energy,Real.sqrt_sq hm.le]
theorem psi_even (m k:ℝ):psi m (-k)=psi m k:=by simp [psi,energy]

theorem speed_loss (m k v:ℝ):
    speed m v*loss k v=(loss (energy m k) v-loss m v)/√π:=by
  have h:survival (energy m k) v=survival m v*survival k v:=by
    unfold survival energy
    rw [←exp_add,div_pow,Real.sq_sqrt (by positivity),add_div,neg_add,div_pow,div_pow]
  unfold loss speed
  rw [h];ring

theorem loss_speed_int (m k:ℝ):Integrable (loss k) (speeds m):=by
  rw [speeds,integrable_withDensity_iff_integrable_smul₀'
    (speed_m m).ennreal_ofReal.aemeasurable (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (speed_pos m _).le,smul_eq_mul,speed_loss]
  exact ((loss_integrable (energy m k)).sub (loss_integrable m)).div_const _

theorem loss_speed_mass (hm:0<m) (k:ℝ):(∫ v,loss k v ∂speeds m)=psi m k:=by
  rw [speeds,integral_withDensity_eq_integral_toReal_smul (speed_m m).ennreal_ofReal
    (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (speed_pos m _).le,smul_eq_mul,speed_loss]
  rw [integral_div,integral_sub (loss_integrable _) (loss_integrable _),
    deficit (energy_pos hm k),deficit hm,←sub_mul,mul_div_cancel_right₀ _ (by positivity)]
  rfl

theorem symbol (p:S) (v:ℝ):
    (∫ z,twoBandDisplacementWave p (shift (v,z))-1 ∂heat)= -((loss ‖p‖ v:ℝ):ℂ):=by
  have e (z:S):twoBandDisplacementWave p (shift (v,z))=
      twoBandDisplacementWave (v⁻¹ • p) z:=by
    simp [twoBandDisplacementWave,shift,real_inner_smul_left,real_inner_smul_right]
  have i:Integrable (twoBandDisplacementWave (v⁻¹ • p)) heat:=
    (integrable_const (1:ℝ)).mono' (by unfold twoBandDisplacementWave;fun_prop)
      (.of_forall fun _=>(twoBand_displacement_wave_norm ..).le)
  simp_rw [e]
  rw [integral_sub i (integrable_const _),wave_mass,integral_const,show heat.real univ=1 from by simp,one_smul,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,loss,survival,div_pow,div_eq_mul_inv,
    mul_comm (v^2)⁻¹,Complex.ofReal_sub,Complex.ofReal_one,neg_sub]


end UV.Flight
