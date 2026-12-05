import UV.NextThermalPairMatchingBits
import UV.ThermalPairPhotonCircle

/-! Grouping the sharp oscillator choices recovers the actual real
magnetic two-point trace before taking its Fourier series. -/

noncomputable section
namespace UV.ThermalPair.PhotonTrace
open Real Smeared
open scoped NNReal

private theorem heat_zero (d m : ℝ) : freeHeat (s:=0) le_rfl d m=1 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply lp.ext
  funext z
  simp [freeHeat_apply,CARTrace.boltzmann]

theorem readout_two_sharp_contractions (β d r : ℝ) (i j : MaxwellMode) (τ : ℝ≥0) :
    readoutWick β d r [(i,τ),(j,0)]=
      ((magneticAmplitude d r i:ℂ)*(magneticAmplitude d r j:ℂ))*
        ∑ a : Bool,∑ b : Bool,timedContraction β d ((a,i),τ) ((b,j),0) := by
  simp only [readoutWick,readoutScale,sharpWords,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,List.map_append,List.sum_cons,List.sum_nil,List.sum_append,
    List.append_nil,List.length_cons,List.length_nil,phases,duration,wickValue,partnerSum,
    heatPhase,NNReal.coe_zero,neg_zero,mul_one,
    timedContraction,thermalContraction,Fintype.sum_bool]
  push_cast
  ring

/-- Both sharp time orderings at the endpoints of one positional photon
pair give the same physical magnetic covariance used by the graph bound. -/
theorem grouped_magnetic_edge {β d m τ : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (hτ : 0≤τ) (ht : τ≤β) (r : ℝ) (i j : MaxwellMode) :
    ((magneticAmplitude d r i:ℂ)*(magneticAmplitude d r j:ℂ))*
      (∑ a : Bool,∑ b : Bool,timedContraction β d ((a,i),⟨τ,hτ⟩) ((b,j),0))=
        magneticTime hd β m r i j τ := by
  let w : List TimedReadout := [(i,⟨τ,hτ⟩),(j,0)]
  have hw : (readoutDuration w:ℝ)≤β := by simpa [w,readoutDuration] using ht
  have eq := (ordered_readout_wick hβ hd hm r w hw).2
  have hop : readoutWord hd m r w=
      magneticReadout hd r i*freeHeat hτ d m*magneticReadout hd r j := by
    simp [w,readoutWord,heat_zero,mul_assoc]
  have hh : freeHeat (sub_nonneg.mpr hw) d m=freeHeat (sub_nonneg.mpr ht) d m := by
    congr 1
    simp [w,readoutDuration]
  rw [hop,hh] at eq
  rw [←readout_two_sharp_contractions]
  unfold magneticTime
  rw [dif_pos ⟨hτ,ht⟩]
  exact eq.symm

/-- On the normalized circle this is the bounded real standing magnetic
line, whose complete Fourier coefficients are absolutely summable. -/
theorem grouped_magnetic_circle {β d m τ : ℝ} [hb : Fact (0<β)]
    (hd : 0<d) (hm : 0<m) (hτ : 0≤τ) (ht : τ≤β) (r : ℝ) (i : MaxwellMode) :
    ((magneticAmplitude d r i:ℂ)^2)*
      (∑ a : Bool,∑ b : Bool,timedContraction β d ((a,i),⟨τ,hτ⟩) ((b,i),0))=
        magneticCircle d r i (τ:AddCircle β) := by
  rw [sq,grouped_magnetic_edge hb.out hd hm hτ ht,
    magnetic_circle_trace hd hm r i ⟨hτ,ht⟩]

/-- The two endpoints of a sharp contraction may be translated together
before grouping them into a real standing magnetic line. -/
theorem timed_contraction_shift (β d : ℝ) (a b : Letter) (t s : ℝ≥0) (hs : s≤t) :
    timedContraction β d (a,t) (b,s)=timedContraction β d (a,t-s) (b,0) := by
  by_cases hz : delta a b=0
  · simp [timedContraction,thermalContraction,hz]
  have hm : a.2=b.2 := by
    by_contra h
    exact hz (by simp [delta,h])
  have hc : a.1≠b.1 := by
    intro h
    exact hz (by simp [delta,hm,h])
  have phase : heatPhase d a t*heatPhase d b s=heatPhase d a (((t-s:ℝ≥0):ℝ)) := by
    rcases a with ⟨a,i⟩
    rcases b with ⟨b,j⟩
    change i=j at hm
    subst j
    cases a <;> cases b <;> try exact (hc rfl).elim
    all_goals
      simp only [heatPhase,Bool.false_eq_true,if_false,if_true,NNReal.coe_sub hs]
      rw [←Complex.ofReal_mul,←Real.exp_add]
      congr 2
      ring
  unfold timedContraction
  rw [phase]
  simp [heatPhase]

theorem grouped_magnetic_edge_at_times {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (t s : ℝ≥0) (hs : s≤t) (ht : (t:ℝ)≤β) (r : ℝ) (i j : MaxwellMode) :
    ((magneticAmplitude d r i:ℂ)*(magneticAmplitude d r j:ℂ))*
      (∑ a : Bool,∑ b : Bool,timedContraction β d ((a,i),t) ((b,j),s))=
        magneticTime hd β m r i j ((t:ℝ)-s) := by
  simp_rw [timed_contraction_shift β d _ _ t s hs]
  have hp : 0≤((t-s:ℝ≥0):ℝ) := (t-s).property
  have hb : ((t-s:ℝ≥0):ℝ)≤β := by
    rw [NNReal.coe_sub hs]
    exact (sub_le_self (t:ℝ) s.property).trans ht
  have h := grouped_magnetic_edge hβ hd hm hp hb r i j
  change _=magneticTime hd β m r i j (((t-s:ℝ≥0):ℝ)) at h
  exact h.trans (congrArg (magneticTime hd β m r i j) (NNReal.coe_sub hs))

end UV.ThermalPair.PhotonTrace
