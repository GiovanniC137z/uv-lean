import UV.ZeroCollarForm
import UV.ContinueCollarDirichletSpectrum

/-! Exact radial mass and action of any finite superposition. No ordering or simplicity of the Green eigenvalues is assumed. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

open private trialMap gram integral_gram gram_form gram_sq from UV.ContinueCollarDirichletSpectrum
variable {x : ℝ} (B : Tower x) {ι : Type} [Fintype ι] (j : ι ↪ B.index)

def waves : (ι → ℝ) →ₗ[ℝ] (ℝ → ℝ) :=
  trialMap (fun i => (B.mode (j i)).u)

def slopes : (ι → ℝ) →ₗ[ℝ] (ℝ → ℝ) :=
  trialMap (fun i => (B.mode (j i)).g)

variable (c : ι → ℝ)

theorem waves_cont : Continuous (waves B j c) :=
  continuous_finset_sum _ fun i _ => continuous_const.mul (B.mode (j i)).cont

theorem slopes_cont : Continuous (slopes B j c) :=
  continuous_finset_sum _ fun i _ => continuous_const.mul (B.mode (j i)).slope

theorem waves_deriv (r : ℝ) (hr : r∈Ioo (0:ℝ) 1) :
    HasDerivAt (waves B j c) (slopes B j c r) r :=
  HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    ((B.mode (j i)).first r hr).const_mul (c i)

theorem waves_boundary : waves B j c 0=0 ∧ waves B j c 1=0 := by
  simp [waves,trialMap,Solution.left,Solution.right]

theorem waves_mass : (∫ r in (0:ℝ)..1,(waves B j c r)^2)=∑ i,c i^2 := by
  classical
  let u := fun i => (B.mode (j i)).u
  have ho (i k) : (∫ r in (0:ℝ)..1,u i r*u k r)=if i=k then 1 else 0 := by
    rw [radial_inner (B.mode (j i)).rep (B.mode (j k)).rep,
      orthonormal_iff_ite.mp B.basis.orthonormal,j.injective.eq_iff]
  have h := (integral_gram (fun i k r => u i r*u k r) c (fun i k =>
    ((B.mode (j i)).cont.mul (B.mode (j k)).cont).intervalIntegrable 0 1)).2
  rw [gram_sq] at h
  simpa [ho,pow_two] using h

theorem waves_form :
    IntervalIntegrable (quad x (waves B j c) (slopes B j c)) volume 0 1 ∧
    (∫ r in (0:ℝ)..1,quad x (waves B j c) (slopes B j c) r)=
      ∑ i,c i^2*B.rate (j i) := by
  classical
  let u := fun i => (B.mode (j i)).u
  let g := fun i => (B.mode (j i)).g
  have ho (i k) : (∫ r in (0:ℝ)..1,cross x (u i) (g i) (u k) (g k) r)=
      if i=k then B.rate (j i) else 0 := by
    let W := B.mode (j k)
    rw [(B.mode (j i)).weak le_rfl zero_le_one le_rfl W.cont W.slope W.first W.left W.right,
      radial_inner (B.mode (j i)).rep W.rep,orthonormal_iff_ite.mp B.basis.orthonormal,
      j.injective.eq_iff,mul_ite,mul_zero,mul_one]
  have h := integral_gram (fun i k => cross x (u i) (g i) (u k) (g k)) c
    (fun i k => (B.mode (j i)).cross_integrable (B.mode (j k)).cont (B.mode (j k)).slope)
  simp_rw [ho] at h
  unfold cross at h
  rw [gram_form] at h
  exact ⟨h.1,by simpa [quad,pow_two] using h.2⟩

end UV.QuarticTrace