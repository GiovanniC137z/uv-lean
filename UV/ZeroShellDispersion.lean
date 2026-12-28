import UV.ZeroMassOrbit
import UV.ZeroShellVolume

/-! The scalar frequency on the inverse spectrum is exactly the positive square root of the mass eigenvalue in spectral coordinates. Pairing this with a future unit velocity gives the positive shell dispersion. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

open Real

def Above (gap : ℝ) (k : W) := Future k ∧ gap ≤ form k k

theorem shell_square (v : Vel) (r : ℝ) : form (r • v.val) (r • v.val)=r^2 := by
  rw [form_scale,v.property.2,mul_one,sq]

theorem shell_above {gap r : ℝ} (hp : 0<gap) (v : Vel) (hr : √gap ≤ r) :
    Above gap (r • v.val) := by
  have hr' := (sqrt_pos.mpr hp).trans_le hr
  have h := (sq_le_sq₀ (sqrt_nonneg _) hr'.le).mpr hr
  rw [sq_sqrt hp.le] at h
  exact ⟨⟨mul_pos hr' v.property.1,by rw [shell_square];exact hp.trans_le h⟩,by rwa [shell_square]⟩

theorem dispersion {k : W} (hk : Future k) :
    k.1 = √(‖k.2‖^2+form k k) := by
  rw [form,real_inner_self_eq_norm_sq,←sq,show ‖k.2‖^2+(k.1^2-‖k.2‖^2)=k.1^2 by ring,sqrt_sq hk.1.le]

variable {gap : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] (D : Massive E gap)

theorem Massive.spectral_value (z : spectrum ℂ D.base) (hz : z.val≠0) :
    ((value z.val^2:ℝ):ℂ) * z.val = 1 := by
  have he : (z.val.re : ℂ) = z.val :=
    D.base_star.spectrumRestricts.rightInvOn z.property
  have hr : (z.val.re : ℂ) ∈ spectrum ℂ D.base := by rw [he];exact z.property
  have hs := D.bounds (D.base_star.coe_mem_spectrum_complex.mp hr)
  have hn : (‖z.val‖ : ℂ)=z.val := by
    have h := congrArg norm he
    rw [Complex.norm_real,Real.norm_of_nonneg hs.1] at h
    rw [←h,he]
  rw [value,inv_pow,sq_sqrt (norm_nonneg _),Complex.ofReal_inv,hn,inv_mul_cancel₀ hz]

theorem Massive.spectral_shell (z : spectrum ℂ D.base) (hz : z.val≠0) (v : Vel) :
    let k := value z.val • v.val
    Above gap k ∧ ((form k k:ℝ):ℂ)=z.val⁻¹ ∧
      k.1=√(‖k.2‖^2+value z.val^2) := by
  intro k
  have h := shell_above D.pos v (D.threshold z hz)
  have he : form k k=value z.val^2 := shell_square _ _
  exact ⟨h,by rw [he];exact eq_inv_of_mul_eq_one_left (D.spectral_value z hz),
    (dispersion h.1).trans (by rw [he])⟩

end UV.MassShell