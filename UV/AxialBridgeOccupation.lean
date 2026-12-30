import UV.AxialBridgePaths
import UV.AxialBridgeContact

/-! Cyclic occupation for every nonnegative Borel observable on the actual neutral radial bridge. The inverse eighth moment is infinite at each positive duration. -/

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


theorem loop_marginal (hh : 0<h) (hs : s∈Icc (0:ℝ) (h+h)) :
    (loops hh).map (fun p => path p s)=marginal (h+h) := by
  by_cases he : s≤h
  · simp only [path,if_pos he]
    rw [←half_time hh (show s∈Icc (0:ℝ) h from ⟨hs.1,he⟩)]
    exact (Measure.map_map (at_m h s) measurable_fst).symm.trans
      (congrArg (Measure.map (fun p : RadialHistory h => p.val s)) (left_half hh))
  have hx : h+h-s ∈ Icc (0:ℝ) h := ⟨sub_nonneg.mpr hs.2,by linarith⟩
  simp only [path,if_neg he]
  rw [←half_time hh hx]
  exact (Measure.map_map (at_m h _) measurable_snd).symm.trans
    (congrArg (Measure.map (fun p : RadialHistory h => p.val (h+h-s))) (right_half hh))

def occupation (t : ℝ) (f : ℝ → ℝ≥0∞) (p : Duo (t/2)) :=
  ∫⁻ s in Ioc (0:ℝ) t,f (path p s)

theorem cyclic (ht : 0<t) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p,occupation t f p ∂loops (half_pos ht)) =
      ENNReal.ofReal t*∫⁻ r,f r ∂marginal t := by
  unfold occupation
  rw [lintegral_lintegral_swap (f:=fun p : Duo (t/2) => fun s => f (path p s)) (hf.comp (path_m (t/2))).aemeasurable]
  have he : (∫⁻ s in Ioc (0:ℝ) t, ∫⁻ p,f (path p s) ∂loops (half_pos ht)) =
      ∫⁻ _s in Ioc (0:ℝ) t,∫⁻ r,f r ∂marginal t := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hm : Measurable (fun p : Duo (t/2) => path p s) :=
      (path_m _).comp (measurable_id.prodMk measurable_const)
    have hx : s∈Icc (0:ℝ) (t/2+t/2) := by rw [add_halves];exact Ioc_subset_Icc_self hs
    rw [←lintegral_map hf hm,loop_marginal (half_pos ht) hx,add_halves]
  rw [he,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,mul_comm]

theorem infinite_occupation (ht : 0<t) :
    (∫⁻ p,occupation t insertion p ∂loops (half_pos ht)) =
      ENNReal.ofReal t*∫⁻ r,ENNReal.ofReal ((r^8)⁻¹*(neutralFriedrichsKernel t r r).re) ∂μ ∧
    (∫⁻ p,occupation t insertion p ∂loops (half_pos ht))=⊤ := by
  rw [cyclic ht insertion_m]
  constructor
  · congr 1
    rw [marginal,lintegral_withDensity_eq_lintegral_mul₀' (diag_ae t) insertion_m.aemeasurable]
    apply lintegral_congr
    intro r
    rw [Pi.mul_apply,diagonal,insertion,mul_comm,ENNReal.ofReal_mul (by positivity)]
  rw [infinite_contact ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht).ne']

end UV.AxialBridge
