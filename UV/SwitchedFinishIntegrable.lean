import UV.SwitchedFinishCost
import UV.SwitchedProbeVariation

/-! Joint absolute integrability against the original two-hop measure.
All winding sectors, all positive dwell times and both radial endpoints
use one common majorant. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff

attribute [local instance] Real.fact_zero_lt_one

variable {T d κ m : ℝ} {ℓ:ℤ} {j:ℕ}

def switchKill (ℓ:ℤ) (q:ReturnHistory T) :=
  exp (-((ℓ:ℝ)^2*switchAction q.1.1.1 q.1.1.2 q.1.2))

def switchMark (hT:0<T) (d:ℝ) (B:Fin j→SlabProbe T) (q:ReturnHistory T) :=
  probeMarks (2*π/d) B (projIcc 0 T hT.le q.1.1.1) (projIcc 0 T hT.le q.1.1.2)
    (firstR q) (lastR q) q.2.2.1 (firstLift q) (lastLift d q)

theorem switch_mark_meas (hT:0<T) (d:ℝ) (B:Fin j→SlabProbe T) :
    Measurable (switchMark hT d B) := by
  apply probe_marks_measurable _ _ ((continuous_projIcc (h:=hT.le)).measurable.comp measurable_fst.fst.fst)
    ((continuous_projIcc (h:=hT.le)).measurable.comp measurable_fst.fst.snd)
    firstR_continuous.measurable lastR_continuous.measurable measurable_snd.snd.fst
    firstLift_continuous.measurable (lastLift_measurable d)

theorem switch_kill_meas (ℓ:ℤ) : Measurable (@switchKill T ℓ) := by
  have ev : Continuous (fun p:ReturnHistory T × ℝ => p.1.1.2.val p.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst.fst.snd).prodMk continuous_snd)
  have ms : MeasurableSet {p:ReturnHistory T × ℝ | p.2∈Ioc p.1.1.1.1 p.1.1.1.2} :=
    (measurableSet_lt measurable_fst.fst.fst.fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst.fst.snd)
  have mi := ((ev.measurable.inv.pow_const 8).indicator ms).stronglyMeasurable.integral_prod_right'
    (ν:=(volume : Measure ℝ))
  apply Measurable.exp
  apply Measurable.neg
  apply Measurable.const_mul
  convert mi.measurable using 1
  funext q
  exact (integral_indicator (μ:=volume) (s:=Ioc q.1.1.1 q.1.1.2)
    (f:=fun t => (q.1.2.val t)⁻¹^8) measurableSet_Ioc).symm

private theorem combine_majorants {W F R Y K M A D P U G H : ℝ}
    (n j:ℕ) (w:0≤W) (f:0≤F) (y:0≤Y) (k:0≤K)
    (p:0≤P) (g:0≤G) (d':0≤D)
    (mark:|M|≤P*A^j) (a:0≤A) (ab:A≤2*F) (cost:Y≤D*F^3*R^2)
    (heat:W*F^(3*n+j)≤G*U) (rad:U*(R^2)^n*K≤H) :
    ‖W*(K*Y^n*M)‖ ≤ D^n*P*2^j*(H*G) := by
  simp only [norm_mul,Real.norm_of_nonneg w,Real.norm_of_nonneg k,norm_pow,
    Real.norm_of_nonneg y,Real.norm_eq_abs]
  have bound := mark.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a ab j) p)
  calc
    _ ≤ W*(K*(D*F^3*R^2)^n*(P*(2*F)^j)) := by gcongr
    _ = D^n*P*2^j*((W*F^(3*n+j))*((R^2)^n*K)) := by ring
    _ ≤ D^n*P*2^j*((G*U)*((R^2)^n*K)) := by gcongr
    _ = D^n*P*2^j*(U*(R^2)^n*K*G) := by ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 1200000 in
theorem switched_moments (hT:0<T) (hd:0<d) (hk:0<κ) (hm:0<m)
    (hl:ℓ≠0) (n:ℕ) (B:Fin j→SlabProbe T) :
    Integrable (fun q=> switchKill ℓ q * returnCost d q ^ n * switchMark hT d B q)
      (returnLaw hT d κ m) := by
  letI := neutral_continuous_radial_probability hT
  have hl' : 0<(ℓ:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hl)
  obtain ⟨H,iH,rad⟩ := radial_majorant hT hl' n
  obtain ⟨G,iG,heat⟩ := heat_envelope (T:=T) hd hk hm (3*n+j)
  obtain ⟨D,hD,cost⟩ := switch_cost_bound (T:=T) hd
  let P := ∏ i,‖B i‖
  have pp : 0≤P := by unfold P;positivity
  apply (integrable_withDensity_iff_integrable_smul'
    (return_weight_measurable _ _ _).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (return_weight_nonneg ..)]
  apply ((iH.mul_prod iG).const_mul (D^n*P*2^j)).mono'
    (((return_weight_measurable _ _ _).mul (((switch_kill_meas ℓ).mul
      ((return_cost_data hd).1.pow_const n)).mul (switch_mark_meas hT d B))).aestronglyMeasurable)
  filter_upwards [history_support hT d,Measure.quasiMeasurePreserving_fst.ae rad] with q hist hq
  obtain ⟨slab,wall,R,ok,pay⟩ := hq
  obtain ⟨fg,len,c⟩ := cost q slab wall R ok
  obtain ⟨pg,ht⟩ := heat q hist.1 hist.2.1 hist.2.2
  have mark : |switchMark hT d B q| ≤ P*(‖firstLift q‖+‖lastLift d q‖)^j :=
    probe_marks_bound _ _ _ _ _ _ _ _ _
  exact combine_majorants n j (return_weight_nonneg ..) (zero_le_one.trans fg)
    ((return_cost_data hd).2 q) (exp_pos _).le pp pg hD.le
    mark (by positivity) len c ht pay

end UV.ClosedReturn
