import UV.OpticalEndpointCircleHalfCost

/-! Arbitrarily many identical copies of the spatial lattice. The finite occupation expansion and the absolute product estimate refer to exactly the same diagonal factors. -/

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

def copies (s : Finset Site) : ℕ→List Site
  | 0=>[]
  | n+1=>s.toList ++ copies s n

variable (l : ℤ) (N : ℕ)

theorem chainDet_eq (q : M.History) (s : List Site) :
    M.chainDet l s q=(s.map (M.factor q.1 (M.shift l q))).prod := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    rw [chainDet,ih,List.map_cons,List.prod_cons]
    rfl

theorem listed (s : Finset Site) (q : M.History) :
    M.chainDet l (copies s N) q=(∏ k∈s,M.factor q.1 (M.shift l q) k)^N := by
  rw [M.chainDet_eq]
  induction N with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies,List.map_append,List.prod_append,Finset.prod_map_toList,ih,pow_succ']

def stock (q : M.History) := M.relative N q.1 (M.shift l q)
theorem stock_m : Measurable (M.stock l N) :=
  M.relative_m N (p:=fun q : M.History=>q.1) (φ:=M.shift l) measurable_fst
    (M.shift_m l) (M.shift_c l) (M.shift_unit l)

theorem stock_limit (q : M.History) (h : M.inside q.1) :
    Tendsto (fun s : Finset Site=>M.chainDet l (copies s N) q) atTop (𝓝 (M.stock l N q)) := by
  obtain ⟨_,_,b⟩:=M.absolute_product
  have lim : Tendsto (fun s : Finset Site=>∏ k∈s,M.factor q.1 (M.shift l q) k)
      atTop (𝓝 (∏' k,M.factor q.1 (M.shift l q) k)) :=
    (b q.1 h _ (M.shift_c _ _) (M.shift_unit _ _)).2.1.hasProd
  simp only [M.listed,stock,relative,if_pos h,determinant]
  exact lim.pow N

theorem chain_bound :
    ∃ C : ℝ,0≤C ∧ ∀ q : M.History,M.inside q.1→∀ s : Finset Site,
      ‖M.chainDet l (copies s N) q‖≤exp (C*M.B q.1) := by
  obtain ⟨C,c,b⟩:=M.absolute_product
  refine ⟨(N:ℝ)*C,by positivity,fun q h s=>?_⟩
  rw [M.listed,norm_pow,mul_assoc,exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) ((b _ h _ (M.shift_c _ _) (M.shift_unit _ _)).2.2 s).2 N

theorem stock_bound :
    ∃ C : ℝ,0≤C ∧ ∀ q : M.History,M.inside q.1→‖M.stock l N q‖≤exp (C*M.B q.1) := by
  obtain ⟨C,c,b⟩:=M.chain_bound l N
  exact ⟨C,c,fun q h=>le_of_tendsto' (M.stock_limit l N q h).norm (b q h)⟩

def halfAmp (v : State) (q : M.History) := M.entrance v q*M.stock l N q
def amplitude (v w : State) (q : M.History) := M.halfAmp l N v q*w (M.endAt M.T q)
theorem halfAmp_m (v : State) : Measurable (M.halfAmp l N v) :=
  (M.entrance_m v).mul (M.stock_m l N)
theorem amplitude_m (v w : State) : Measurable (M.amplitude l N v w) :=
  (M.halfAmp_m l N v).mul ((state_m w).comp (M.end_m M.T))

theorem amplitude_bound :
    ∃ D : ℝ,0≤D ∧ ∀ v w : State, Integrable (M.amplitude l N v w) M.geometry ∧
      (∫ q,‖M.amplitude l N v w q‖ ∂M.geometry)≤‖v‖*(D*‖w‖) := by
  obtain ⟨C,_,c⟩:=M.stock_bound l N
  obtain ⟨D,d,b⟩:=M.roof_bound C
  refine ⟨D,d,fun v w=>?_⟩
  have h : ∀ᵐ q ∂M.geometry,‖M.amplitude l N v w q‖≤M.roof v w C q := by
    filter_upwards [M.good_geo] with q hq
    rw [amplitude,halfAmp,entrance,norm_mul,norm_mul,Complex.norm_conj,roof,mul_right_comm]
    exact mul_le_mul_of_nonneg_left (c q hq) (by positivity)
  have i := (b v w).1.mono' (M.amplitude_m l N v w).aestronglyMeasurable h
  exact ⟨i,(integral_mono_ae i.norm (b v w).1 h).trans (b v w).2⟩

end Model

end UV.OpticalMoment
