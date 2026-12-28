import UV.OpticalEndpointShiftPairing

/-! A positive lower bound at the half cut, retaining the vacuum component in each Fock fibre and the full winding on both arms. -/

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

theorem wind_comparison (v:State) :
    Integrable (M.reflected (M.half.windArm j l N v)) M.geometry ∧
    (∫ q,M.reflected (M.half.windArm j l N v) q ∂M.geometry).re≤(M.twistedPairing j l N v v).re ∧
    (M.twistedPairing j l N v v).im=0 := by
  let f:=fun q:M.half.History=>M.half.winding j q*M.half.entrance v q
  have m:Measurable f:=(M.half.winding_m j).mul (M.half.entrance_m v)
  have a (s:Finset Site) : M.retainedCut l (copies s N) f =
      fun q=>M.winding j q*M.cutTerm l N v s q := by
    ext1 q
    simp only [f,cutTerm,retainedCut,mul_assoc]
    exact M.wind_cut j _ q
  have b (s:Finset Site) : M.sewn l (copies s N) f =
      fun q=>M.winding j q*M.wholeTerm l N v s q := by
    ext1 q
    simp only [f,wholeTerm,sewn,M.wind_cut,mul_assoc]
  obtain ⟨hi,hj,ht⟩:=M.wind_lattice j v (M.cutTerm_m l N v)
    (M.reflected_m (M.half.halfAmp_m l N v)) (M.cutTerm_bound l N v) (M.cutTerm_lim l N v)
  obtain ⟨_,_,hu⟩:=M.wind_lattice j v (M.wholeTerm_m l N v)
    (M.amplitude_m l N v v) (M.wholeTerm_bound l N v) (M.wholeTerm_lim l N v)
  have c (s : Finset Site) := by
    have u:=(M.finite_reflection l (copies s N) f m (by rw [a];exact hi s)).2
    rw [a,b] at u
    exact u
  have e:M.reflected (M.half.windArm j l N v)=
      fun q=>M.winding j q*M.reflected (M.half.halfAmp l N v) q :=
    funext (M.wind_cut j _)
  rw [e]
  refine ⟨hj,?_,?_⟩
  · exact le_of_tendsto_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp ht)
      (Complex.continuous_re.continuousAt.tendsto.comp hu) (.of_forall fun s=>(c s).1)
  · exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hu)
      (tendsto_const_nhds.congr fun s=>(c s).2.symm)

theorem wind_nn (v : State) : 0≤(M.twistedPairing j l N v v).re :=
  (M.reflected_positive (M.half.windArm_m j l N v) (M.wind_comparison j l N v).1).1.trans
    (M.wind_comparison j l N v).2.1

theorem wind_halve {v : State} (h : (M.twistedPairing j l N v v).re=0) (w : State) :
    M.half.twistedPairing j l N v w=0 := by
  obtain ⟨i,k,_⟩:=M.wind_comparison j l N v
  have m:=M.half.windArm_m j l N v
  have a := (M.reflected_positive m i).1
  have b := M.null_center m i (le_antisymm (k.trans_eq h) a)
  obtain ⟨_,_,c⟩:=M.half.twisted_bound j l N
  have a:=M.half.null_pairing m b (state_m w) (by
    simp only [M.half.twisted_arm]
    exact (c v w).1)
  simp only [M.half.twisted_arm] at a
  exact a

end Model

end UV.OpticalMoment
