import UV.ShapeMoments
import UV.OpenMoments
import UV.HeatLinkNormalizedGraph

/-! The charged radial equation supplies the fixed law and all integrability assumptions used in the expanding-box limit. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.FixedShape
local notation "V" => OSFourSpace
variable {a m δ σ : ℝ}



open UV.OpenRadial UV.HeatLinkGround
open UV.ContinueCollarHSIdentity (radialMeasure)
variable {D q E α : ℝ} {u g : ℝ → ℝ}

def base (u : ℝ → ℝ) := radialMeasure.withDensity (fun r => ENNReal.ofReal (u r ^2))

structure Charged (D q E : ℝ) (u g : ℝ → ℝ) : Prop where
  charge : 0<q
  cont : ContinuousOn u (Icc 0 1)
  zero : u 0=0
  pos : ∀ r ∈ Ioo 0 1, 0<u r
  du : ∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r
  dg : ∀ r ∈ Ioo 0 1, HasDerivAt g ((potential D q r-E)*u r) r
  normalized : (∫ r,u r^2 ∂radialMeasure)=1

variable (G : Charged D q E u g)
include G

theorem Charged.square : Integrable (fun r => u r ^2) radialMeasure :=
  (G.cont.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem Charged.probability : IsProbabilityMeasure (base u) := by
  refine ⟨?_⟩
  rw [base,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal G.square (Eventually.of_forall fun _ => sq_nonneg _),
    G.normalized,ENNReal.ofReal_one]

theorem Charged.band {η : ℝ} (h : η ∈ Ioo (0:ℝ) 1) : 0<(base u).real (Icc (η/2) η) := by
  let S := Icc (η/2) η
  have hsub : S ⊆ Ioo 0 1 := fun x hx =>
    ⟨lt_of_lt_of_le (by linarith [h.1]) hx.1,hx.2.trans_lt h.2⟩
  have hpos : 0 < ∫ x in S,u x^2 ∂radialMeasure := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) G.square.integrableOn).mpr
    apply lt_of_lt_of_le _ (measure_mono (show S ⊆ Function.support (fun x => u x^2)
      from fun x hx => (pow_pos (G.pos x (hsub hx)) 2).ne'))
    have hh : S ⊆ Ioc 0 1 := hsub.trans Ioo_subset_Ioc_self
    rw [Measure.restrict_apply measurableSet_Icc,inter_self,radialMeasure,
      Measure.restrict_apply measurableSet_Icc,inter_eq_self_of_subset_left hh,volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by linarith [h.1])
  rw [measureReal_def,base,withDensity_apply _ measurableSet_Icc,
    ←ofReal_integral_eq_lintegral_ofReal (G.square.integrableOn (s:=S))
      (Eventually.of_forall fun _ => sq_nonneg _), ENNReal.toReal_ofReal hpos.le]
  exact hpos

theorem Charged.tilt (b : NormalReciprocalBasis) (hm : 0<m) (ha : 0<α) (h : 2*α<D-1) :
    Integrable (freeWeight b m α) (base u) ∧
      ∀ N : ℝ, 0<N → Integrable (fun r => freeWeight b m α r * r^(-N)) (base u) := by
  have hi := (free_normalization_threshold b hm ha (by linarith : 1<D) G.charge
    u g G.cont G.zero G.pos G.du G.dg).1.mpr h
  have hm' := (positive_normalization b m α G.pos hi).1
  have he (f : ℝ → ℝ) :
      Integrable f (base u) ↔ Integrable (fun r => u r^2 * f r) radialMeasure := by
    rw [base,integrable_withDensity_iff_integrable_smul₀' G.square.aemeasurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  rw [he]
  constructor
  · unfold tiltedDensity at hi
    simpa only [IntegrableOn,freeWeight,zero_mul,sub_zero] using hi
  intro N hN
  rw [he]
  have ht := ground_tip b hm ha G.charge h u g G.cont G.zero G.pos G.du G.dg
  have hv := ht.moments (by linarith) (div_pos (by have := G.charge;positivity) (by linarith)) hN
  apply (hv.mul_const (∫ r,tiltedDensity b m α 0 u r ∂radialMeasure)).congr
  refine Eventually.of_forall fun x => ?_
  dsimp only [OpenRadial.normalize,unitBand,radialMeasure]
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hm'.ne']
  simp only [freeWeight,tiltedDensity,zero_mul,sub_zero,mul_assoc]

theorem Charged.common {ι : Type*} {l : Filter ι} {d : ι → ℝ}
    (b : NormalReciprocalBasis) (c : ι → NormalReciprocalBasis)
    (hd : Tendsto d l (𝓝[>] 0)) (hc : ∀ᶠ i in l, ∀ j,c i j=d i • b j)
    (hm : 0<m) (ha : 0<α) (h : 2*α<D-1) :
    Common (base u) m α b c d l := by
  refine ⟨hm,ha,hd,hc,fun _ he => G.band he,?_,fun i => (G.tilt (c i) hm ha h).1⟩
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hr using hr.1

end UV.FixedShape
