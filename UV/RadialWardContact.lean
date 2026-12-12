import UV.RadialWardLocal

/-! Two Fourier modes of the infinitesimal conjugation law. The contact
and bubble are evaluated before integration on one common routing. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology Matrix.Norms.Elementwise RealInnerProductSpace
namespace UV.SectorPlane.RadialWard


abbrev Field := DiracMomentum → DiracMatrix

def comm (P : DiracMomentum) (D : Field → Field) (f : Field) (k : DiracMomentum) :=
  D f (k-P) - D (fun x => f (x-P)) k

def contact (D : Field) (e : ℝ) (P k : DiracMomentum) : DiracMatrix :=
  (-(e ^ 2) : ℂ) • comm P (comm (-P) (fun f x => D x * f x)) (fun _ => 1) k

theorem diagonal_contact (D : Field) (e : ℝ) (P k : DiracMomentum) :
    contact D e P k = ((e^2 : ℝ) : ℂ) • (D (k+P)+D (k-P)-(2:ℂ) • D k) := by
  simp only [contact,comm,Matrix.mul_one,sub_neg_eq_add,sub_add_cancel,Complex.ofReal_pow]
  module

def combined (G : Vertex) (a M m e : ℝ) (P k : DiracMomentum) : ℂ :=
  doubleWardBubble G a M m e P k +
    Matrix.trace (contact (dressedDiracSymbol a M m) e P k * dressedDiracPropagator a M m k)

variable {G : Vertex} {a M m : ℝ}

theorem combined_identity (hm : 0 < m) (hw : DressedWardCompatible a M m G)
    (e : ℝ) (P k : DiracMomentum) :
    combined G a M m e P k = (e:ℂ)^2 * Matrix.trace
      (dressedDiracSymbol a M m (k-P) * dressedDiracPropagator a M m k -
       dressedDiracSymbol a M m k * dressedDiracPropagator a M m (k+P)) := by
  rw [combined,doubleWardBubble_identity G a M e hm hw,diagonal_contact]
  simp only [smul_mul_assoc,sub_mul,add_mul,dressedDiracSymbol_mul_propagator a M hm,
    Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_add,smul_eq_mul,Complex.ofReal_pow]
  ring

def drift (m : ℝ) (P k : DiracMomentum) := ⟪k,P⟫ / energy m k ^ 2
def delta (M : ℝ) (P k : DiracMomentum) := energy M (k+P) - energy M k

theorem one_ratio (a M : ℝ) (hm : 0 < m) (P k : DiracMomentum) :
    Matrix.trace (dressedDiracSymbol a M m (k-P) * dressedDiracPropagator a M m k) =
      ((4 * (1-drift m P k) * exp (a * delta M (-P) k) : ℝ) : ℂ) := by
  rw [dressedDirac_mixed_trace,inner_sub_right,real_inner_self_eq_norm_sq,drift,energy_sq,
    delta,←sub_eq_add_neg,energy,energy,Complex.ofReal_inj]
  field_simp
  ring

theorem combined_real (hm : 0 < m) (hw : DressedWardCompatible a M m G)
    (e : ℝ) (P k : DiracMomentum) :
    (combined G a M m e P k).re = 4*e^2 *
      ((1-drift m P k)*exp (a * delta M (-P) k) -
       (1-drift m P (k+P))*exp (-a * delta M P k)) := by
  have h := one_ratio a M hm P (k+P)
  rw [add_sub_cancel_right,delta,←sub_eq_add_neg,add_sub_cancel_right,
    show a * (energy M k - energy M (k+P)) = -a * delta M P k by unfold delta; ring] at h
  rw [combined_identity hm hw,Matrix.trace_sub,h,one_ratio a M hm,←Complex.ofReal_sub,
    ←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
  ring

end UV.SectorPlane.RadialWard
