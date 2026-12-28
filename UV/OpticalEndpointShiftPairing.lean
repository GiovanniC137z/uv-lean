import UV.OpticalEndpointShiftLift

/-! The flat character glues by conjugation under reversal. Multiplying by that unit preserves all the lattice limits. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


variable (j:ℝ) (l:ℤ) (N:ℕ)
def twistedForm (v w:State) (q:M.History) := M.winding j q*M.amplitude l N v w q
def twistedPairing (v w:State) := ∫ q,M.twistedForm j l N v w q ∂M.geometry

theorem twisted_meas (v w:State) : Measurable (M.twistedForm j l N v w) :=
  (M.winding_m j).mul (M.amplitude_m l N v w)
theorem twisted_norm (v w:State) (q:M.History) :
    ‖M.twistedForm j l N v w q‖=‖M.amplitude l N v w q‖ := by
  rw [twistedForm,norm_mul,M.winding_unit,one_mul]
theorem twisted_bound :
    ∃ D:ℝ,0≤D ∧ ∀ v w:State,Integrable (M.twistedForm j l N v w) M.geometry ∧
      (∫ q,‖M.twistedForm j l N v w q‖ ∂M.geometry)≤‖v‖*(D*‖w‖) := by
  obtain ⟨D,d,b⟩:=M.amplitude_bound l N
  refine ⟨D,d,fun v w=>⟨(b v w).1.norm.mono' (M.twisted_meas j l N v w).aestronglyMeasurable
    (ae_of_all _ fun q=>(M.twisted_norm j l N v w q).le),?_⟩⟩
  simp only [M.twisted_norm]
  exact (b v w).2

def windArm (v:State) (q:M.History) := M.winding j q*M.halfAmp l N v q
theorem windArm_m (v:State) : Measurable (M.windArm j l N v) :=
  (M.winding_m j).mul (M.halfAmp_m l N v)
theorem twisted_arm (v w:State) (q:M.History) :
    M.windArm j l N v q*w (M.endAt M.T q)=M.twistedForm j l N v w q := mul_assoc ..

theorem wind_cut (f:M.half.History→ℂ) (q:M.History) :
    M.reflected (fun u=>M.half.winding j u*f u) q=M.winding j q*M.reflected f q := by
  rw [←M.wind_reflect j q]
  simp only [reflected,map_mul]
  ring

theorem wind_lattice (v:State) {A : Finset Site→M.History→ℂ} {g : M.History→ℂ}
    (m : ∀ s,Measurable (A s)) (mg : Measurable g)
    (b : ∃ C : ℝ,∀ s : Finset Site,∀ q : M.History,M.inside q.1→‖A s q‖≤M.roof v v C q)
    (h : ∀ q : M.History,M.inside q.1→Tendsto (fun s=>A s q) atTop (𝓝 (g q))) :
    (∀ s,Integrable (fun q=>M.winding j q*A s q) M.geometry) ∧
    Integrable (fun q=>M.winding j q*g q) M.geometry ∧
    Tendsto (fun s=>∫ q,M.winding j q*A s q ∂M.geometry) atTop
      (𝓝 (∫ q,M.winding j q*g q ∂M.geometry)) := by
  obtain ⟨C,b⟩:=b
  refine M.limit_integral v (fun s=>(M.winding_m j).mul (m s)) ((M.winding_m j).mul mg)
    ⟨C,fun s q hq=>?_⟩ (fun q hq=>tendsto_const_nhds.mul (h q hq))
  rw [norm_mul,M.winding_unit,one_mul]
  exact b s q hq

end Model

end UV.OpticalMoment
