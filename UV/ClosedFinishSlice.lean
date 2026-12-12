import UV.ClosedFinishCost
/-! Fubini selection in the full weighted law. A purported absolutely
integrable mark must have a finite slice through the contractible sector,
a visible transverse mode and two separated interior windows. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff

variable {T d κ m : ℝ}

def earlyLate (T : ℝ) := Ioo (T/4) (5*T/16) ×ˢ Ioo (T/2) (3*T/4)

private theorem windows (hT : 0<T) :
    0<returnTimeLaw T (earlyLate T) ∧ ∀ p∈earlyLate T,
      p.1∈Icc 0 T ∧ p.2∈Icc 0 T ∧ T/8≤p.2-p.1 ∧ timeBump hT p.1=1 ∧ timeBump hT p.2=0 := by
  have sub : earlyLate T⊆returnTimes T := by
    rintro p ⟨⟨a,b⟩,c,e⟩;exact ⟨by linarith,by linarith,by linarith⟩
  constructor
  · rw [returnTimeLaw,Measure.restrict_apply' (return_times_meas T),
      inter_eq_left.mpr sub]
    exact (isOpen_Ioo.prod isOpen_Ioo).measure_pos volume
      ⟨(9*T/32,5*T/8),⟨by dsimp;linarith,by dsimp;linarith⟩,by dsimp;linarith,by dsimp;linarith⟩
  rintro p ⟨⟨a,b⟩,c,e⟩
  refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,?_,?_⟩
  · apply (timeBump hT).one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    change -(T/16)≤_ ∧ _≤T/16
    constructor <;> linarith
  · apply (timeBump hT).zero_of_le_dist
    rw [Real.dist_eq]
    exact (show T/8≤p.2-T/4 by linarith).trans (le_abs_self _)

private theorem visible (hd : 0<d) (b : TransverseMode d) :
    ∃ W:Set (Spatial × Spatial), 0<((returnCellLaw d).prod volume) W ∧
      ∀ q∈W,q∈probeRegion b ∧ ‖q.2‖≤2 := by
  obtain ⟨W,_,h,sub,bnd⟩ := bounded_probe_window b (by positivity : 0<π/d)
  refine ⟨W,?_,fun q hq => ⟨sub hq,(bnd q hq).2.le⟩⟩
  have inc : W ⊆ returnCell d ×ˢ univ := by
    intro q hq
    refine ⟨fun i => ?_,trivial⟩
    have bound := (PiLp.norm_apply_le q.1 i).trans_lt (bnd q hq).1
    rw [Real.norm_eq_abs,abs_lt] at bound
    exact ⟨bound.1.le,bound.2⟩
  rw [returnCellLaw,Measure.restrict_prod_eq_prod_univ,Measure.restrict_apply' ((return_cell_meas d).prod MeasurableSet.univ),
    inter_eq_left.mpr inc]
  exact h

theorem selected_return_slice (hT : 0<T) (hd : 0<d) (κ m : ℝ) (b : TransverseMode d)
    (F : ReturnHistory T → ℝ) (ok : Integrable F (returnLaw hT d κ m)) :
    ∃ x y : Spatial,(x,y)∈probeRegion b ∧ ‖y‖≤2 ∧ ∃ s t : ℝ,
      s∈Icc 0 T ∧ t∈Icc 0 T ∧ T/8≤t-s ∧ timeBump hT s=1 ∧ timeBump hT t=0 ∧
      Integrable (fun p:RadialHistory T =>
        let q:ReturnHistory T := (((s,t),p),(0,x,y))
        returnWeight κ m d q * F q) (neutralContinuousRadialLaw hT) := by
  letI := neutral_continuous_radial_probability hT
  have i := (integrable_withDensity_iff_integrable_smul'
    (return_weight_measurable κ m d).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)).mp ok
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (return_weight_nonneg ..),returnBase] at i
  obtain ⟨W,hp,reg⟩ := visible hd b
  have event : (Measure.count.prod ((returnCellLaw d).prod volume)) (({0}:Set OrderedHopWinding) ×ˢ W) ≠ 0 := by
    rw [Measure.prod_prod,Measure.count_singleton,one_mul];exact hp.ne'
  obtain ⟨⟨k,x,y⟩,⟨hk,hw⟩,j⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae event (ae_restrict_of_ae i.prod_left_ae)
  obtain ⟨a,b'⟩ := reg _ hw
  change k=0 at hk
  subst k
  obtain ⟨h,B⟩ := windows hT
  obtain ⟨⟨s,t⟩,h',f⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h.ne' (ae_restrict_of_ae j.prod_right_ae)
  obtain ⟨u,v,g,e,l⟩ := B _ h'
  exact ⟨x,y,a,b',s,t,u,v,g,e,l,f⟩

end UV.ClosedReturn
