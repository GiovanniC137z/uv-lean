import UV.ZeroShellRadial

/-! Nonvanishing at every regular two-body mass and a uniform bound for applying the Poisson approximate identity. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

open UV.InvariantMass Real

def spatialAxis : Spatial := EuclideanSpace.single 0 1

theorem axis_unit : ‖spatialAxis‖=1 := by simp [spatialAxis]

theorem axis_profile (L : ℝ) {r : ℝ} (hr : 0≤r) :
    waveRad L r = profile L (r • spatialAxis) / √(profileNorm L) := by
  have h := wave_norm L (r • spatialAxis)
  rw [norm_smul,Real.norm_of_nonneg hr,axis_unit,mul_one] at h
  exact h

variable {L w : ℝ} (hL : 0<L)

include hL

theorem norm_pos_profile : 0 < profileNorm L := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) (profile_square_integrable hL)).2
  rw [show Function.support (fun p => profile L p^2) = univ from
    eq_univ_iff_forall.mpr (fun p => (sq_pos_of_pos (profile_pos L p)).ne')]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

theorem density_pos {m s : ℝ} (hs : 4*m^2<s) (hw : 0<w) :
    0 < massDensity L m w s := by
  have hr : 0 < radius m s := sqrt_pos.mpr (by linarith)
  rw [massDensity,axis_profile L hr.le]
  exact mul_pos (mul_pos (mul_pos hw surface_pos) (by positivity))
    (sq_pos_of_pos (div_pos (profile_pos _ _) (sqrt_pos.mpr (norm_pos_profile hL))))

theorem density_bound (m w : ℝ) :
    ∃ C : ℝ,∀ s, ‖massDensity L m w s‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := profile_decay hL
  refine ⟨‖w*surface‖*C/(8*profileNorm L),?_⟩
  intro s
  let r := radius m s
  let k := r • spatialAxis
  have hr : 0≤r := sqrt_nonneg _
  have hk : ‖k‖=r := by rw [show k=r • spatialAxis from rfl,norm_smul,
    Real.norm_of_nonneg hr,axis_unit,mul_one]
  have hp := profile_pos L k
  have hb : r*profile L k^2 ≤ C := by
    have hc := h k
    rw [le_div_iff₀ (by positivity),hk] at hc
    have h₁ : r ≤ (1+r)^15 :=
      (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith) (by norm_num))
    have h₂ : profile L k ^ 2 ≤ profile L k := by
      rw [sq];exact mul_le_of_le_one_right hp.le (profile_le_one L k)
    exact (mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)).trans
      ((mul_comm _ _).le.trans hc)
  have hn := norm_pos_profile hL
  change ‖w * surface * (r/8) * waveRad L r^2‖ ≤ _
  rw [axis_profile L hr,norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : 0≤r/8),
    Real.norm_of_nonneg (sq_nonneg _),div_pow,sq_sqrt hn.le]
  calc
    _ = ‖w*surface‖*(r*profile L k^2)/(8*profileNorm L) := by dsimp [k];ring
    _ ≤ _ := by gcongr

end UV.MassShell