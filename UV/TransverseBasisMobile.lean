import UV.TransverseBasisComplete
import UV.PauliFierzResult

/-! The mobile transfer with the two supplied physical polarizations. No extension, choice of a third mode, or extra regularity of either direction is required from the caller. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SliceFrame

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.PauliFierz UV.Conversion
local notation "S" => Spatial

variable (P:S) {m M:ℝ} (a:0<m) (b:0<M)
    (R:Polarization) (x:Slot) (e:ℝ) (L:Law)

def particle : Charge where
  d:=frame R
  P:=P
  m:=m
  M:=M
  mass:=a
  rest:=b

theorem mobile_pair :
    let B:=particle P a b R
    (∀ i k r,B.g x i (k,r)=filterF x.1 x.2 ‖k‖ * R.vec k r i) ∧
    B.positiveLaw e (B.ρ x e) (B.transfer x e) ∧
    (∀ t,0≤t→(↑(∫ q,exp (-t*q) ∂B.ρ x e):ℂ)=⟪embed v,B.T x e t (embed v)⟫) ∧
    (∫ q,q ∂B.ρ x e)=M+‖P‖^2/(2*m)+e^2*(vacuumCost x.1 x.2+3*gamma x.1 x.2/(2*m)) ∧
    (∫ q,(q-B.mean x e)^2 ∂B.ρ x e)=e^2*gamma x.1 x.2*‖P‖^2/m^2+
      3*e^4*gamma x.1 x.2^2/(2*m^2) ∧
    B.positiveLaw e (B.mixed e L) (B.average e L) ∧
    ∀ j:ℕ,∀ t:ℝ,0≤t→
      Integrable (fun r=>B.coeff (L.slot r) j t vac) L.ν ∧
      ∃ c:ℝ,0≤c ∧ ∀ g:ℝ,|g|≤1→
        |B.average g L t - ∑ k∈Finset.range (j+1),g^k*B.coefficient L k t| ≤ c*|g|^(j+1):=by
  intro B
  obtain ⟨l,r,s,t⟩:=B.mobile_transfer x e L
  refine ⟨?_,l,fun _ h=>B.complex_laplace x e h,r,s,t⟩
  intro i k r
  change filterF _ _ ‖k‖ * ((frame R).ε (k,r)).val i=_
  rw [keeps_pair]


end UV.SliceFrame
