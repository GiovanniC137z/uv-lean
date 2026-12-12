import UV.TrialFourier

/-! Gauge multiplication on the fixed copy. The transformation of
the derivative is required on the common domain. No invariance of
an arbitrary spectral cutoff is presumed. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Matrix.Norms.Operator RealInnerProductSpace
namespace UV.SectorPlane.Trial
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

def connection (d B : Slots A) (e : ℝ) : Slots A := d + insertion e B

def gauge (g : Aˣ) : A →L[ℂ] A where
  toFun x := g.val * (x * (↑g⁻¹:A))
  map_add' x y := by simp [add_mul,mul_add]
  map_smul' c x := by simp
  cont := by fun_prop

variable (g : Aˣ)

@[simp] theorem gauge_one : gauge g (1:A) = 1 := by simp [gauge]

@[simp] theorem gauge_mul (x y : A) : gauge g (x*y) = gauge g x * gauge g y := by
  simp [gauge,mul_assoc]

theorem gauge_lap (D : Slots A) :
    gauge g (lap D) = lap (fun μ => gauge g (D μ)) := by
  simp [lap,map_sum]

theorem gauge_connection (d B G : Slots A) (e : ℝ)
    (hd : ∀ μ, d μ * g.val = g.val * d μ + insertion e G μ * g.val)
    (hb : ∀ μ, Commute g.val (B μ)) :
    connection d (B-G) e = fun μ => gauge g (connection d B e μ) := by
  funext μ
  apply (Units.mul_left_inj g).mp
  have h : ∀ x : A, gauge g x * g.val = g.val * x := by
    intro x
    simp [gauge,mul_assoc]
  rw [h]
  simp only [connection,Pi.add_apply,insertion,Pi.sub_apply,smul_sub,add_mul,sub_mul,
    hd,mul_add,smul_mul_assoc,mul_smul_comm,(hb μ).eq]
  abel

def uniform (ι : Type*) [DecidableEq ι] (B : DiracMomentum) : Slots (Modes ι) :=
  fun μ => (B μ:ℂ) • 1

theorem constant_shift {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → DiracMomentum)
    (B : DiracMomentum) (e : ℝ) :
    connection (free p) (uniform ι B) e = free (fun i => p i + e • B) := by
  funext μ
  ext i j
  by_cases h : i=j
  · subst j
    simp [connection,free,uniform,insertion,PiLp.add_apply,PiLp.smul_apply]
    ring
  · simp [connection,free,uniform,insertion,h]

end UV.SectorPlane.Trial
