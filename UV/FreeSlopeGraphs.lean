import UV.FreeSlopeVacuum

/-! One normalization and all fixed finite electromagnetic orders on the
free-slope minimizing surface. The momentum sum is over the original
charged and photon labels of the action. -/
noncomputable section
open Filter MeasureTheory Real Set UV.WeightedRadial UV.WeightedRadialSource
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.CollarEigenmode (RealRadialL2)
open UV.HeatLinkGround UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.FreeSlopeTip
private instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,Real.volume_Ioc]⟩

def massDensity (b : NormalReciprocalBasis) (m κ : ℝ) (u : ℝ→ℝ) (r : ℝ) :=
  u r^2*bareWeight b m κ 0 r

private theorem integrable_weight (b : NormalReciprocalBasis) {m κ k B N : ℝ} (hm : 0<m) (hκ : 0<κ)
    (hk : 0<k) (hB : 0<B) (hN : 0≤N) {u : ℝ→ℝ} (hu : Continuous u)
    (bound : ∀ r∈Ioc (0:ℝ) 1,u r^2≤B*exp (-k/r^3)) :
    Integrable (fun r => u r^2*bareWeight b m κ N r) radialMeasure := by
  obtain ⟨a,d,ha,_,env⟩ := bareWeight_envelopes b hm hκ hN
  obtain ⟨M,hM,tame⟩ := UV.ExpandedRadialOperator.logWeight_subcubic_envelope ha hk
  have me : Measurable (bareWeight b m κ N) := by
    exact Real.measurable_exp.comp ((measurable_const.mul Real.measurable_log).add (radialVacuumLog_measurable b m κ))
  apply (integrable_const (μ:=radialMeasure) (B*M)).mono' ((hu.measurable.pow_const 2).mul me).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_of_nonneg (show 0≤u r^2*bareWeight b m κ N r from mul_nonneg (sq_nonneg _) (exp_pos _).le)]
  calc u r^2*bareWeight b m κ N r ≤ (B*exp (-k/r^3))*(M*exp (k/r^3)) :=
         mul_le_mul (bound _ hr) ((env _ hr).2.trans (tame _ hr)) (exp_pos _).le (by positivity)
       _ = B*M := by rw [neg_div,exp_neg]; field_simp

private theorem graph_integral (b : NormalReciprocalBasis) {m κ k B : ℝ} (hm : 0<m) (hκ : 0<κ)
    (hk : 0<k) (hB : 0<B) {u : ℝ→ℝ} (hu : Continuous u)
    (bound : ∀ r∈Ioc (0:ℝ) 1,u r^2≤B*exp (-k/r^3)) (p : ElectricOrders.Pattern b) :
    Integrable (fun r => massDensity b m κ u r * ∑' y,‖p.term m (sqrt (κ*r)) r y‖) radialMeasure := by
  obtain ⟨N,A,hA,cap⟩ := p.graph.collar_majorant hm hκ
  have hw := (integrable_weight b hm hκ hk hB (Nat.cast_nonneg N) hu bound).const_mul A
  have mea := (hu.measurable.pow_const 2).aestronglyMeasurable.mul (p.graph.measurable_collar hm hκ)
  have pos r : 0≤p.graph.collarDensity m κ r :=
    mul_nonneg (exp_pos _).le (tsum_nonneg fun _ => norm_nonneg _)
  have H : Integrable (fun r => u r^2*p.graph.collarDensity m κ r) radialMeasure := by
    apply hw.mono' mea
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    change ‖u r^2*p.graph.collarDensity m κ r‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg (u r)) (pos r))]
    exact (mul_le_mul_of_nonneg_left (cap _ hr) (sq_nonneg _)).trans_eq (by ring)
  apply (H.const_mul ‖p.scalar‖).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [(p.full_sum hm (sqrt_pos.mpr (mul_pos hκ hr.1)) hr.1).2]
  unfold massDensity ChordGraph.collarDensity
  ring

/-- The chosen charged Friedrichs ground vector, its positive vacuum mass,
and the full integrable absolute graph sum with that one free normalization. -/
theorem minimizing_graphs {f g : ℝ→ℝ} (D : SourceFiniteCurvatureProfile f g) {C : ℝ}
    (hC : 0<C) (param : ∀ t>0,f (depth C t)=profile C t)
    (J : UV.ChargedBridge.AngularCharge) (b : NormalReciprocalBasis) {m κ : ℝ} (hm : 0<m) (hκ : 0<κ) :
    let q := charge J
    let H := radialOperator D q (zero_lt_one.trans_le (charge_ge_one J))
    let G := green D q (zero_lt_one.trans_le (charge_ge_one J))
    ∃ (u : ℝ→ℝ) (w : H.domain), ‖(w:RealRadialL2)‖=1 ∧ H w=‖G‖⁻¹ • (w:RealRadialL2) ∧
      (∀ᵐ r ∂radialMeasure,(w:RealRadialL2) r=u r) ∧
      (∀ v : H.domain, ‖G‖⁻¹*‖(v:RealRadialL2)‖^2 ≤ inner ℝ (H v) (v:RealRadialL2)) ∧
      let ρ := massDensity b m κ u
      let Z := ∫ r,ρ r ∂radialMeasure
      0<Z ∧ Integrable ρ radialMeasure ∧ (∫ r,ρ r/Z ∂radialMeasure)=1 ∧
      ∀ p : ElectricOrders.Pattern b, Integrable (fun r => (ρ r/Z)*∑' y,‖p.term m (sqrt (κ*r)) r y‖) radialMeasure := by
  intro q H G
  obtain ⟨u,w,k,B,hu,hp,_,hw,he,rep,least,hk,hB,cap⟩ := ground_density D hC param J
  refine ⟨u,w,hw,he,rep,least,?_⟩
  intro ρ Z
  have hi : Integrable ρ radialMeasure := integrable_weight b hm hκ hk hB (le_refl 0) hu cap
  have hpZ : 0<Z := by
    apply (integral_pos_iff_support_of_nonneg (fun r => mul_nonneg (sq_nonneg _) (exp_pos _).le) hi).mpr
    have hs : Ioo (0:ℝ) 1 ⊆ Function.support ρ := fun r hr => (mul_pos (sq_pos_of_pos (hp _ hr)) (exp_pos _)).ne'
    apply lt_of_lt_of_le _ (measure_mono hs)
    simp [radialMeasure,Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr Ioo_subset_Ioc_self,Real.volume_Ioo]
  refine ⟨hpZ,hi,by rw [integral_div,div_self hpZ.ne'],fun p => ?_⟩
  convert (graph_integral b hm hκ hk hB hu cap p).div_const Z using 1
  ext r
  dsimp [ρ]
  ring

end UV.FreeSlopeTip
