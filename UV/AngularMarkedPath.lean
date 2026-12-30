import UV.AngularHeatConvolution

/-! Mark one interior vertex at arbitrary unequal time spacings.
The total duration on either side is a positive sum. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
open UV.ChargedSurvival UV.ExpandedNormalWord
namespace UV.AngularWord

local notation "R" => Ioc (0:ℝ) 1
local notation "μ" => radialMeasure
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

variable {ι : Type*} (d : RadialHeatData ι)

theorem pair_meas {X : Type*} [MeasurableSpace X] (u v : ℝ) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) {x y z : X → ℝ} (hx : Measurable x) (hy : Measurable y)
    (hz : Measurable z) :
    Measurable (fun a => f (z a)*(heat d u (x a) (z a)*heat d v (z a) (y a))) :=
  (hf.comp hz).mul ((heat_meas₂ d u hx hz).mul (heat_meas₂ d v hz hy))

theorem push_first (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    {t u x y : ℝ} (ht : 0<t) (hu : 0<u) (v : ℝ) (hx : x∈R) :
    (∫⁻ a, heat d t x a * (∫⁻ z,f z*(heat d u a z*heat d v z y) ∂μ) ∂μ) =
      ∫⁻ z,f z*(heat d (t+u) x z*heat d v z y) ∂μ := by
  let H := fun a z => heat d t x a * (f z*(heat d u a z*heat d v z y))
  have hH : Measurable (Function.uncurry H) :=
    (heat_meas₂ d t measurable_const measurable_fst).mul
      (pair_meas d u v f hf measurable_fst measurable_const measurable_snd)
  calc
    _ = ∫⁻ a, ∫⁻ z,H a z ∂μ ∂μ := by
      apply lintegral_congr
      intro a
      exact (lintegral_const_mul _ (pair_meas d u v f hf
        (measurable_const (a:=a)) (measurable_const (a:=y)) measurable_id)).symm
    _ = ∫⁻ z, ∫⁻ a,H a z ∂μ ∂μ := lintegral_lintegral_swap hH.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_interval] with z hz
      have h : Measurable (fun a => heat d t x a * heat d u a z) :=
        (heat_meas₂ d t measurable_const measurable_id).mul
          (heat_meas₂ d u measurable_id measurable_const)
      have he : (fun a => H a z) = fun a => (f z*heat d v z y) * (heat d t x a*heat d u a z) := by
        funext a; unfold H; ring
      change (∫⁻ a, H a z ∂μ) = _
      simp_rw [show ∀ a,H a z = _ from fun a => congrFun he a]
      rw [lintegral_const_mul _ h,convolution d ht hu hx hz]
      ring

theorem interior_cut {n : ℕ} (u : Fin (n+1) → ℝ) (hu : ∀ i,0<u i) (i : Fin n) :
    ∃ v w : ℝ, 0<v ∧ 0<w ∧ v+w=∑ a,u a ∧
      ∀ (f : ℝ → ℝ≥0∞), Measurable f → ∀ x∈R, ∀ y∈R,
        (∫⁻ z, f (z i)*path d u x y z ∂cube n) =
        ∫⁻ z, f z*(heat d v x z*heat d w z y) ∂μ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let p : Fin (n+1) → ℝ := fun a => u a.succ
    have hp : ∀ a, 0<p a := fun a => hu a.succ
    have hs : 0 < ∑ a,p a := Finset.sum_pos (fun a _ => hp a) Finset.univ_nonempty
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨u 0,∑ a,p a,hu 0,hs,(Fin.sum_univ_succ u).symm,?_⟩
      intro f hf x _ y hy
      rw [prepend_integral (fun z => f (z 0)*path d u x y z) ((hf.comp (measurable_pi_apply 0)).mul (path_meas d u x y))]
      apply lintegral_congr_ae
      filter_upwards [ae_interval] with a ha
      have h0 (z : Fin n → ℝ) : prepend a z 0 = a := Fin.cons_zero _ _
      simp only [h0,path_prepend]
      simp_rw [←mul_assoc]
      rw [lintegral_const_mul _ (path_meas d p a y),path_integral d p hp ha hy]
    obtain ⟨v,w,hv,hw,hvw,H⟩ := ih p hp j
    refine ⟨u 0+v,w,add_pos (hu 0) hv,hw,by rw [add_assoc,hvw,Fin.sum_univ_succ u],?_⟩
    intro f hf x hx y hy
    rw [prepend_integral (fun z => f (z j.succ)*path d u x y z) ((hf.comp (measurable_pi_apply j.succ)).mul (path_meas d u x y))]
    apply Eq.trans _ (push_first d f hf (hu 0) hv w hx)
    apply lintegral_congr_ae
    filter_upwards [ae_interval] with a ha
    have h1 (z : Fin n → ℝ) : prepend a z j.succ = z j := Fin.cons_succ _ _ _
    simp only [h1,path_prepend]
    simp_rw [mul_left_comm (f _) (heat d _ x a)]
    rw [lintegral_const_mul _ (show Measurable (fun z => f (z j)*path d p a y z) from (hf.comp (measurable_pi_apply j)).mul (path_meas d p a y)),
      H f hf a ha y hy]

end UV.AngularWord
