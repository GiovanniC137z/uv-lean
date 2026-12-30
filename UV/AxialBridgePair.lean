import UV.AxialBridgeHalf

/-! The full continuous loop is obtained by disintegrating the weighted half at its two endpoints and sewing two conditional copies in opposite orientations. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialBridge

open UV.OpticalPairVolume UV.NeutralTipCharge UV.OpticalCurrentCone UV.OpticalMoment.RadialCut
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open UV.OpticalMoment (law)
open ProbabilityTheory
local notation "μ" => radialMeasure
local notation "J" => Ioo (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩
attribute [local instance] lawProb
variable {r s h b t u T : ℝ}


theorem half_time (hh : 0<h) (ht : t∈Icc (0:ℝ) h) :
    (half hh).map (fun p => p.val t)=marginal (h+h) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (at_m h t).aemeasurable f.continuous.aestronglyMeasurable]
  let I (n : ℕ) := pick hh (fun _ =>t) n 0
  let A (n : ℕ) (p : RadialHistory h) := forward h n p (I n)
  have m (n) : Measurable (A n) := at_m _ _
  have e (n) : (∫ p,f (A n p) ∂half hh) = ∫ r,f r ∂marginal (h+h) := by
    rw [←grid_law hh n (I n)]
    exact (integral_map (m n).aemeasurable f.continuous.aestronglyMeasurable).symm
  have hl : Tendsto (fun n => ∫ p,f (A n p) ∂half hh)
      atTop (𝓝 (∫ p,f (p.val t) ∂half hh)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · exact fun n => (f.continuous.measurable.comp (m n)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun _ => ae_of_all _ fun _ => f.norm_coe_le_norm _
    exact ae_of_all _ fun p => (f.continuous.tendsto _).comp
      (time_limit hh (fun _ => t) 0 p (by rw [cap_val ht]))
  simp_rw [e] at hl
  exact tendsto_nhds_unique hl tendsto_const_nhds

def ends (p : RadialHistory h) := (p.val 0,p.val h)
theorem ends_m (h : ℝ) : Measurable (ends (h:=h)) := (at_m h 0).prodMk (at_m h h)

def segment (hh : 0<h) : Kernel (ℝ×ℝ) (RadialHistory h) :=
  condDistrib id ends (half hh)

instance segment_markov (hh : 0<h) : IsMarkovKernel (segment hh) := by unfold segment;infer_instance

def loops (hh : 0<h) := (segment hh ×ₖ segment hh) ∘ₘ (half hh).map ends

theorem disintegrate (hh : 0<h) : (segment hh) ∘ₘ (half hh).map ends=half hh := by
  rw [segment,condDistrib_comp_map (ends_m h).aemeasurable measurable_id.aemeasurable,Measure.map_id]

theorem left_half (hh : 0<h) : (loops hh).map Prod.fst=half hh := by
  rw [loops,Measure.map_comp _ _ measurable_fst]
  refine Eq.trans ?_ (disintegrate hh)
  apply Measure.bind_congr_right
  filter_upwards with r
  rw [Kernel.map_apply _ measurable_fst,Kernel.prod_apply]
  exact Measure.fst_prod

theorem right_half (hh : 0<h) : (loops hh).map Prod.snd=half hh := by
  rw [loops,Measure.map_comp _ _ measurable_snd]
  refine Eq.trans ?_ (disintegrate hh)
  apply Measure.bind_congr_right
  filter_upwards with r
  rw [Kernel.map_apply _ measurable_snd,Kernel.prod_apply]
  exact Measure.snd_prod

end UV.AxialBridge
