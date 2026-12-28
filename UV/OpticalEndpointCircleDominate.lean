import UV.OpticalEndpointCircleLattice

/-! A single integrable majorant for the retained cut term, independent of the truncating spatial set. Both half costs use the same complete radial path. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary

variable (l : ℤ) (N : ℕ) (v : State)

def cutTerm (s : Finset Site) := M.retainedCut l (copies s N) (M.half.entrance v)
def wholeTerm (s : Finset Site) := M.sewn l (copies s N) (M.half.entrance v)

theorem cutTerm_m (s : Finset Site) : Measurable (M.cutTerm l N v s) :=
  M.retainedCut_m _ _ (M.half.entrance_m v)

theorem wholeTerm_m (s : Finset Site) : Measurable (M.wholeTerm l N v s) :=
  (M.reflected_m (M.half.entrance_m v)).mul (M.chainDet_m _ _)

theorem cutTerm_bound :
    ∃ C : ℝ,∀ s : Finset Site,∀ q : M.History,M.inside q.1→
      ‖M.cutTerm l N v s q‖≤M.roof v v C q := by
  obtain ⟨C,_,b⟩:=M.half.chain_bound l N
  refine ⟨C,fun s q h=>?_⟩
  let y:=M.half.chainDet l (copies s N)
  have e : M.cutTerm l N v s q=M.reflected (M.half.entrance v) q*M.reflected y q := by
    simp only [cutTerm,retainedCut,reflected,map_mul,y]
    ring
  rw [e,M.both_ends,entrance,norm_mul,norm_mul,Complex.norm_conj,roof,reflected,norm_mul,Complex.norm_conj]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [←M.B_halves q.1,mul_add,exp_add]
  exact mul_le_mul (b (M.segment false q) (M.cut_inside q.1 h false) s)
    (b (M.segment true q) (M.cut_inside q.1 h true) s) (norm_nonneg _) (exp_nonneg _)

theorem wholeTerm_bound :
    ∃ C : ℝ,∀ s : Finset Site,∀ q : M.History,M.inside q.1→
      ‖M.wholeTerm l N v s q‖≤M.roof v v C q := by
  obtain ⟨C,_,b⟩:=M.chain_bound l N
  refine ⟨C,fun s q h=>?_⟩
  rw [wholeTerm,sewn,M.both_ends,entrance,norm_mul,norm_mul,Complex.norm_conj,roof]
  exact mul_le_mul_of_nonneg_left (b q h s) (by positivity)

theorem wholeTerm_lim (q : M.History) (h : M.inside q.1) :
    Tendsto (fun s=>M.wholeTerm l N v s q) atTop (𝓝 (M.amplitude l N v v q)) := by
  simp only [wholeTerm,sewn,M.both_ends,amplitude,halfAmp]
  rw [mul_right_comm (M.entrance v q) (M.stock l N q)]
  exact tendsto_const_nhds.mul (M.stock_limit l N q h)

theorem cutTerm_lim (q : M.History) (h : M.inside q.1) :
    Tendsto (fun s=>M.cutTerm l N v s q) atTop
      (𝓝 (M.reflected (M.half.halfAmp l N v) q)) := by
  have t (r : Bool) := M.half.stock_limit l N (M.segment r q) (M.cut_inside q.1 h r)
  exact (tendsto_const_nhds.mul (t false)).mul
    (continuous_star.continuousAt.tendsto.comp (tendsto_const_nhds.mul (t true)))

theorem limit_integral {A : Finset Site→M.History→ℂ} {g : M.History→ℂ}
    (m : ∀ s,Measurable (A s)) (mg : Measurable g)
    (b : ∃ C : ℝ,∀ s : Finset Site,∀ q : M.History,M.inside q.1→‖A s q‖≤M.roof v v C q)
    (h : ∀ q : M.History,M.inside q.1→Tendsto (fun s=>A s q) atTop (𝓝 (g q))) :
    (∀ s, Integrable (A s) M.geometry) ∧ Integrable g M.geometry ∧
      Tendsto (fun s=>∫ q,A s q ∂M.geometry) atTop (𝓝 (∫ q,g q ∂M.geometry)) := by
  obtain ⟨C,c⟩:=b
  obtain ⟨_,_,a⟩:=M.roof_bound C
  have i:=(a v v).1
  have dom (s) : ∀ᵐ q ∂M.geometry,‖A s q‖≤M.roof v v C q :=
    M.good_geo.mono fun q hq=>c s q hq
  refine ⟨fun s=>i.mono' (m s).aestronglyMeasurable (dom s),?_,?_⟩
  · apply i.mono' mg.aestronglyMeasurable
    filter_upwards [M.good_geo] with q hq
    exact le_of_tendsto' (h q hq).norm fun s=>c s q hq
  · apply tendsto_integral_filter_of_dominated_convergence (M.roof v v C)
    · exact .of_forall fun s=>(m s).aestronglyMeasurable
    · exact .of_forall dom
    · exact i
    · exact M.good_geo.mono fun q hq=>h q hq

end Model

end UV.OpticalMoment
