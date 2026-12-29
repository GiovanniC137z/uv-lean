import UV.PauliFierzKinetic

/-! Exact first and centered second vacuum moments of the full mobile-charge Hamiltonian. In particular the contact fluctuation survives at zero total spatial momentum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

def mean := B.M+‖B.P‖^2/(2*B.m)+e^2*(vacuumCost x.1 x.2+3*gamma x.1 x.2/(2*B.m))
def variance := e^2*gamma x.1 x.2*‖B.P‖^2/B.m^2 +
  3*e^4*gamma x.1 x.2^2/(2*B.m^2)
theorem expectation : ⟪v,B.H x e v⟫.re=B.mean x e:=by
  rw [H_vac]
  have h:=UV.MobilePhoton.vacuum_expectation (B.core x) B.P e B.m B.M
    (vacuumCost x.1 x.2) B.mass
  rw [UV.MobilePhoton.mean,B.norm_P] at h
  exact h

theorem centered : ‖B.H x e v - B.mean x e • v‖^2=B.variance x e:=by
  rw [H_vac]
  have h:=UV.MobilePhoton.vacuum_variance (B.core x) B.P e B.m B.M
    (vacuumCost x.1 x.2) B.mass
  rw [UV.MobilePhoton.mean,UV.MobilePhoton.variance,B.norm_P] at h
  exact h

theorem variance_strict (p:e≠0):0<B.variance x e:=by
  have g:=gamma_pos x.1.property x.2.property.le
  have m:=B.mass
  unfold variance
  positivity

end Charge

end UV.PauliFierz
