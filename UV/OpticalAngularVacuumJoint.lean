import UV.OpticalAngularVacuumDrives

/-! Pair each graph statement with the positive real-charge diagonal for the same angular module and preparation. The number of copies is fixed by the actual spin frame. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay FlightVacuum
open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff

def FiniteAt (D A:ℕ→Coeff) (m:ℕ):Prop:=
  let c:=sum (D 0)
  let Q:=quotient c A D
  0<c.re ∧ c.im=0 ∧ Good (D m) ∧ Good (A m) ∧ Good (Q m) ∧ Good (logarithm D m) ∧
    ‖sum (Q m)‖≤Coeff.weight (Q m) ∧ ‖sum (logarithm D m)‖≤Coeff.weight (logarithm D m) ∧
    c*sum (Q m)+(∑ i:Fin m,sum (D (m-i.val))*sum (Q i.val))=sum (A m) ∧
    ∀ R,Polynomial Q R→Good R ∧ ‖sum R‖≤Coeff.weight R

variable (M:Model false) (e:ℝ) {n:ℕ} {u:SpinFrame n} (h:unitFrame u)

def Conserved (d:Gap.Trace):Prop:=
  RealDiagonal M.unscaled e h nonzero (.inr zero_lt_one)
    (fun i k=>radialKet (d.col i k) n) (fun i=>‖d.col i‖^2) ∧
  ∀ vac tested:M.unscaled.MovingOrders,∀ m,
    FiniteAt (M.unscaled.retainedGraphs n d vac) (M.unscaled.movingGraphs n d tested) m

theorem conserved (d:Gap.Trace):Conserved M e h d:=
  ⟨bfv M e h d,M.unscaled.seam_moving_bfv n d⟩

theorem moving_bfv (d:Gap.Trace):
    (M.E.b=0 ∧ Active M.unscaled one_unit (fun _=>1) ∧ Conserved M e one_unit d) ∨
    (M.E.b=1 ∧ Active M.unscaled two_unit flipAt ∧ Conserved M e two_unit d):=by
  rcases M.E.slots with b|b
  · exact .inl ⟨b,scalar_active _ rfl b,conserved M e _ d⟩
  exact .inr ⟨b,spin_active _ rfl b,conserved M e _ d⟩

theorem moving_orbit (D:BundleGap) (d:D.Trace) (b:M.E.b=0) (s:2*|M.g|<M.m):
    let K:=M.unscaled
    Active K one_unit (fun _=>1) ∧
    RealDiagonal K e one_unit (orbit D) (.inr D.pos)
      (fun i k=>radialKet (d.col i k) 1) (fun i=>‖d.col i‖^2) ∧
    ∀ vac tested:K.GappedOrders,∀ m,
      FiniteAt (K.referenceOrbit b s D d vac) (K.orbitForms s D d tested) m:=by
  intro K
  exact ⟨scalar_active K rfl b,shifted_orbits M e _ D d,K.orbit_connected b s D d⟩

variable (K:Model) (l:ℤ) (p:Preparation)

def ThroughZero:Prop:=
  RealDiagonal (K.placed 0) e h (optical l) (.inl K.E.sub)
    (fun i j=>ket (p.v i) n j) (fun i=>‖p.v i‖^2) ∧
  ∀ vac tested:(K.placed 0).GraphOrders,∀ m,
    FiniteAt ((K.placed 0).vacuumGraphs l n p vac) ((K.placed 0).preparedGraphs l n p tested) m

theorem through:ThroughZero e h K l p:=
  ⟨optical_all e h K l p,(K.placed 0).seam_optical_shifts l n p⟩

theorem optical_shifts:
    (K.E.b=0 ∧ Active (K.placed 0) one_unit (fun _=>1) ∧ ThroughZero e one_unit K l p) ∨
    (K.E.b=1 ∧ Active (K.placed 0) two_unit flipAt ∧ ThroughZero e two_unit K l p):=by
  rcases K.E.slots with b|b
  · exact .inl ⟨b,scalar_active _ rfl b,through e _ K l p⟩
  exact .inr ⟨b,spin_active _ rfl b,through e _ K l p⟩

end UV.WilsonForm.AngularVacuum
