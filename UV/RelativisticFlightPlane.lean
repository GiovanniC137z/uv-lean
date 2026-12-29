import UV.RelativisticFlightExponent

/-! Transport on the cover sampled at a sector-plane spatial momentum. The attenuation omitted from the probability law restores the rest mass in the Euclidean propagator. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m T:ℝ}

def step (D:Set ℝ) (p:S):ℝ→S:=D.indicator fun _=>p
theorem step_test {D:Set ℝ} (h:MeasurableSet D) (p:S):Test (step D p):=by
  refine ⟨measurable_const.indicator h,‖p‖,fun t=>?_⟩
  by_cases a:t∈D <;> simp [step,a]
theorem echo_step (hm:0<m) (T:ℝ) {D:Set ℝ} (h:MeasurableSet D) (p:S):
    echo (step D p)=ᵐ[law m T] fun w=>cis ⟪travel D w,p⟫:=by
  filter_upwards [travel_ae hm T h] with w b
  rw [echo,real_inner_comm]
  change cis _=cis (innerSL ℝ p (∑' s,segment (inside D) s w))
  rw [(innerSL ℝ p).map_tsum b]
  refine congrArg cis (tsum_congr fun s=>?_)
  change segment _ s w=⟪p,segment _ s w⟫
  rw [segment,segment,inner_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  by_cases a:time (s,i) w∈D <;> simp [impulse,inside,step,a,real_inner_comm]

theorem symbol_step (hm:0<m) (T:ℝ) {D:Set ℝ} (h:MeasurableSet D) (p:S):
    (∫ w,echo (step D p) w ∂law m T)=
    (exp (-(slab T).real D*psi m ‖p‖):ℂ):=by
  obtain ⟨q,_,b⟩:=step_test h p
  have e:(fun t=>psi m ‖step D p t‖)=D.indicator (fun _=>psi m ‖p‖):=by
    funext t
    by_cases a:t∈D <;> simp [step,a,psi_zero hm]
  unfold echo
  rw [characteristic hm T q b,e,integral_indicator h,setIntegral_const,smul_eq_mul,
    neg_mul,Complex.ofReal_exp,Complex.ofReal_neg]

theorem clock {s t:ℝ} (hs:0≤s) (a:s≤t) (ht:t≤T):(slab T).real (Ioc s t)=t-s:=by
  rw [Measure.real,slab,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc hs ht),Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr a)]

theorem free_transfer (hm:0<m) {s t:ℝ} (hs:0≤s) (a:s≤t) (ht:t≤T) (p:S):
    (exp (-m*(t-s)):ℂ)*(∫ w,cis ⟪travel (Ioc s t) w,p⟫ ∂law m T)=
    (exp (-(t-s)*energy m ‖p‖):ℂ):=by
  rw [←integral_congr_ae (echo_step hm T measurableSet_Ioc p),symbol_step hm T measurableSet_Ioc p,
    clock hs a ht,←Complex.ofReal_mul,←Real.exp_add,psi]
  congr 2
  ring

def Z (p:S) (t:ℝ) (w:Track):=cis ⟪path w t,p⟫
theorem Z_m (p:S) (t:ℝ):Measurable (Z p t):=
  cis_ct.measurable.comp (dot_m (travel_m measurableSet_Iic) measurable_const)
theorem Z_norm (p:S) (t:ℝ) (w:Track):‖Z p t w‖=1:=cis_norm _
theorem Z_step (hm:0<m) (T:ℝ) (p:S) (t:ℝ):
    echo (step (Iic t) p)=ᵐ[law m T] Z p t:=echo_step hm T measurableSet_Iic p

theorem advance (hm:0<m) (T:ℝ) (p:S) {s t:ℝ} (h:s≤t):
    (fun w=>Z p s w*echo (step (Ioc s t) p) w)=ᵐ[law m T] Z p t:=by
  have a:=echo_mul hm T (step_test (D:=Iic s) measurableSet_Iic p)
    (step_test (D:=Ioc s t) measurableSet_Ioc p)
  have e:(fun u=>step (Iic s) p u+step (Ioc s t) p u)=step (Iic t) p:=by
    funext u
    by_cases b:u≤s
    · simp [step,b,b.trans h,not_lt.mpr b]
    simp [step,Set.indicator,b,lt_of_not_ge b]
  rw [e] at a
  filter_upwards [a,Z_step hm T p s,Z_step hm T p t] with w b c d
  rw [←c,b,d]


end UV.Flight
