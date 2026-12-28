import UV.OpticalEndpointCircleDuo

/-! Reconstruct the joint law of the two restrictions on the continuous path space, by sampling a common sequence of dyadic grids at a dense sequence of times. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open ProbabilityTheory UV.NeutralTipCharge
namespace RadialCut
attribute [local instance] lawProb
variable {T : ℝ}

open private UV.OpticalPairVolume.nearbyIndex UV.OpticalPairVolume.near_le UV.OpticalPairVolume.nearNode
  UV.OpticalPairVolume.near_tendsto from UV.NeutralTipContinuousPath

def slice (hT : 0<T) (t : ℝ) : unitInterval :=
  ⟨cap T t/T,div_nonneg (cap_in hT t).1 hT.le,(div_le_one hT).mpr (cap_in hT t).2⟩

def pick (hT : 0<T) (d : ℕ→ℝ) (n i : ℕ) :=
  UV.OpticalPairVolume.nearbyIndex (slice hT (d i)) n

def sample (hT : 0<T) (d : ℕ→ℝ) (n : ℕ) (p : Table) : Table :=
  (p.1 ∘ pick hT d n,p.2 ∘ pick hT d n)

theorem sample_m (hT : 0<T) (d : ℕ→ℝ) (n : ℕ) : Measurable (sample hT d n) :=
  (measurable_pi_lambda _ fun _=>(measurable_pi_apply _).comp measurable_fst).prodMk
    (measurable_pi_lambda _ fun _=>(measurable_pi_apply _).comp measurable_snd)

theorem time_limit (hT : 0<T) (d : ℕ→ℝ) (i : ℕ) (p : RadialHistory T)
    (e : p.val (cap T (d i))=p.val (d i)) :
    Tendsto (fun n=>forward T n p (pick hT d n i)) atTop (𝓝 (p.val (d i))) := by
  let s := slice hT (d i)
  have g := ((continuous_const.mul continuous_subtype_val :
    Continuous (fun u : unitInterval=>T*(u:ℝ))).tendsto s).comp (UV.OpticalPairVolume.near_tendsto s)
  have v : T*(s:ℝ)=cap T (d i) := by
    change T*(cap T (d i)/T)=_
    field_simp
  rw [v] at g
  rw [←e]
  apply ((p.val.continuous.tendsto _).comp g).congr
  intro n
  have h : pick hT d n i ≤ 2^n := UV.OpticalPairVolume.near_le s n
  change p.val (T*((pick hT d n i:ℝ)/(2:ℝ)^n))=p.val (T*(min (pick hT d n i) (2^n):ℕ)/2^n)
  rw [min_eq_left h,mul_div_assoc]

theorem scans_cont (T : ℝ) (d : ℕ→ℝ) : Continuous (scans (T:=T) d) :=
  (continuous_pi fun _=>(continuous_eval_const _).comp (continuous_subtype_val.comp continuous_fst)).prodMk
    (continuous_pi fun _=>(continuous_eval_const _).comp (continuous_subtype_val.comp continuous_snd))

theorem convergence (hT : 0<T) {d : ℕ→ℝ} {q : Duo T} (hq : safe d q) :
    Tendsto (fun n=>sample hT d n (reg T n q)) atTop (𝓝 (scans d q)) :=
  (tendsto_pi_nhds.mpr fun i=>time_limit hT d i q.1 (hq.1 i)).prodMk_nhds
    (tendsto_pi_nhds.mpr fun i=>time_limit hT d i q.2 (hq.2 i))

theorem scan_limit (hT : 0<T) (d : ℕ→ℝ) {μ : Measure (Duo T)} [IsFiniteMeasure μ]
    (h : ∀ᵐ q ∂μ, safe d q) (f : BoundedContinuousFunction Table ℝ) :
    Tendsto (fun n=>∫ p, f (sample hT d n p) ∂μ.map (reg T n))
      atTop (𝓝 (∫ p,f p ∂μ.map (scans d))) := by
  rw [integral_map (scans_cont T d).measurable.aemeasurable f.continuous.aestronglyMeasurable]
  have e (n : ℕ) : (∫ p,f (sample hT d n p) ∂μ.map (reg T n)) =
      ∫ q,f (sample hT d n (reg T n q)) ∂μ :=
    integral_map (reg_m T n).aemeasurable
      (f.continuous.measurable.comp (sample_m hT d n)).aestronglyMeasurable
  simp_rw [e]
  apply tendsto_integral_of_dominated_convergence (fun _=>‖f‖)
  · exact fun n=>(f.continuous.measurable.comp ((sample_m hT d n).comp (reg_m T n))).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _=>ae_of_all _ fun _=>f.norm_coe_le_norm _
  · exact h.mono fun q hq=>(f.continuous.tendsto _).comp (convergence hT hq)

theorem bisection (hT : 0<T) :
    (neutralContinuousRadialLaw hT).map (pair hT)=double (half_pos hT) := by
  haveI := neutral_continuous_radial_probability hT
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq ℝ
  have inj : Function.Injective (scans (T:=T/2) d) := by
    intro x y e
    exact Prod.ext (Subtype.ext (ContinuousMap.ext fun t=>congrFun
      (hd.equalizer x.1.val.continuous y.1.val.continuous (congrArg Prod.fst e)) t))
      (Subtype.ext (ContinuousMap.ext fun t=>congrFun
      (hd.equalizer x.2.val.continuous y.2.val.continuous (congrArg Prod.snd e)) t))
  have emb := (scans_cont _ _).measurableEmbedding inj
  have he : ((neutralContinuousRadialLaw hT).map (pair hT)).map (scans d)=
      (double (half_pos hT)).map (scans d) := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have a := scan_limit (half_pos hT) d (pair_safe hT d) f
    have b := scan_limit (half_pos hT) d (double_safe (half_pos hT) d) f
    simp_rw [split_mesh hT] at a
    exact tendsto_nhds_unique a b
  exact (emb.comap_map _).symm.trans ((congrArg (Measure.comap _) he).trans (emb.comap_map _))

theorem first_half (hT : 0<T) :
    (neutralContinuousRadialLaw hT).map (portion hT false)=neutralContinuousRadialLaw (half_pos hT) := by
  rw [←double_left (half_pos hT),←bisection,Measure.map_map measurable_fst (pair_m _)]
  rfl
theorem second_half (hT : 0<T) :
    (neutralContinuousRadialLaw hT).map (portion hT true)=neutralContinuousRadialLaw (half_pos hT) := by
  rw [←double_right (half_pos hT),←bisection,Measure.map_map measurable_snd (pair_m _)]
  rfl

end RadialCut

end UV.OpticalMoment
