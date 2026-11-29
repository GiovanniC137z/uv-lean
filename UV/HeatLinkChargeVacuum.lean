import UV.HeatLinkBackgroundContinuity
import UV.HeatLinkNormalizedGraph

/-! The fluctuating-depth chiral vacuum is continuous in real charge
through the matched endpoint, with the quartic ground state realized. -/

noncomputable section
open MeasureTheory Real Set UV.SectorPlane UV.HeatLinkDeterminant UV.HeatLinkGround
attribute [local instance] Measure.Subtype.measureSpace
namespace UV.HeatLinkMarks

def vacuumDensity {Ω : Type*} (b : NormalReciprocalBasis) (α m : ℝ) (u : ℝ → ℝ)
    {A : DepthPoint × Ω → OSFourSpace → OSFourSpace} (cA : ∀ z, Continuous (A z))
    {I : Type} [DecidableEq I] (basis : HilbertBasis I ℂ (ChiralSpace b)) (e : ℝ) (z : DepthPoint × Ω) :=
  u z.1^2 * chiralVacuum (fun i => hopping false b (width_pos α z.1) e m (cA z) (basis i))

theorem vacuum_charge_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : NormalReciprocalBasis) {m α d q E : ℝ} (hm : 0<m) (hα : 0<α) (hd : 1<d) (hq : 0<q)
    (u g : ℝ → ℝ) (huc : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r∈Ioo 0 1, 0<u r)
    (hu : ∀ r∈Ioo 0 1, HasDerivAt u (g r) r) (hg : ∀ r∈Ioo 0 1, HasDerivAt g ((potential d q r-E)*u r) r)
    (hn : (∫ r in Ioc (0:ℝ) 1, u r^2)=1)
    (hregime : 3*α<d-1 ∨ (d-1=3*α ∧ volume.real (ZSpan.fundamentalDomain b)/(32*π^2*m^2)≤2*q/(d-1)))
    {A : DepthPoint × Ω → OSFourSpace → OSFourSpace} (hA : Measurable (Function.uncurry A))
    (cA : ∀ z, Continuous (A z)) (hper : ∀ z, LatticePeriodic b (A z))
    {I : Type} [DecidableEq I] (basis : HilbertBasis I ℂ (ChiralSpace b)) :
    let F := vacuumDensity b α m u cA basis
    (∀ e, Integrable (F e) (volume.prod P) ∧ 1≤∫ z, F e z ∂volume.prod P) ∧
      Continuous (fun e => ∫ z, F e z ∂volume.prod P) := by
  intro F
  letI : Countable I := chiral_index_countable basis
  have hv (e : ℝ) := joint_background_vacuum P b hm hα hd hq u g huc hz hp hu hg hn hregime e A hA cA hper basis
  refine ⟨hv,?_⟩
  obtain ⟨C,c,hC,hc,H⟩ := real_background_sections b
  let B := volume.real (ZSpan.fundamentalDomain b)/(32*π^2*m^2)
  have hB : 0≤B := by dsimp [B]; positivity
  obtain ⟨_,_,_,hi⟩ := background_radial_cap hd hq u g huc hz hp hu hg hB hC hc hregime
  let G := fun r : DepthPoint => u r^2*exp (backgroundCap α B C c r)
  have hG : Integrable G := (integrableOn_iff_comap_subtypeVal measurableSet_Ioc).mp hi
  apply continuous_of_dominated (bound := fun z => G z.1) (fun e => (hv e).1.aestronglyMeasurable) _ (hG.comp_fst P)
    (ae_of_all _ fun z => continuous_const.mul (fixed_vacuum_continuous b (width_pos α z.1) m (cA z) basis))
  intro e; refine ae_of_all _ fun z => ?_
  obtain ⟨h₁,h₂,_⟩ := H (width_pos α z.1) (width_le_one hα.le z.1) hm e (cA z) (hper z) basis basis
  change ‖u z.1^2*_‖ ≤ G z.1
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (zero_le_one.trans h₁))]
  exact mul_le_mul_of_nonneg_left (h₂.trans_eq (congrArg exp (cap_matches_width z.1.property.1))) (sq_nonneg _)

/-- The same strictly positive quartic ground mode works for all charges,
all admissible widths and every jointly measurable periodic readout. -/
theorem quartic_charge_vacuum (J : UV.ChargedBridge.AngularCharge) :
    let c := UV.ChargedBridge.angularScale J
    let E := ‖UV.CollarEigenmode.greenOperator (UV.ChargedBridge.angularScale_pos J)‖⁻¹
    ∃ u g : ℝ → ℝ, UV.CollarEigenmode.NormalizedDirichletMode (3*c) E u g ∧
      (∀ r∈Ioo (0:ℝ) 1, 0<u r) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (b : NormalReciprocalBasis) {m α : ℝ}, 0<m → 0<α →
      (α<1 ∨ (α=1 ∧ volume.real (ZSpan.fundamentalDomain b)/(32*π^2*m^2)≤2*c)) →
      ∀ {A : DepthPoint × Ω → OSFourSpace → OSFourSpace}, Measurable (Function.uncurry A) →
      ∀ (cA : ∀ z, Continuous (A z)), (∀ z, LatticePeriodic b (A z)) →
      ∀ {I : Type} [DecidableEq I] (basis : HilbertBasis I ℂ (ChiralSpace b)),
      let F := vacuumDensity b α m u cA basis
      (∀ e, Integrable (F e) (volume.prod P) ∧ 1≤∫ z, F e z ∂volume.prod P) ∧
        Continuous (fun e => ∫ z, F e z ∂volume.prod P) := by
  intro c E
  have hc := UV.ChargedBridge.angularScale_pos J
  obtain ⟨u,g,hU,hpos⟩ := UV.CollarEigenmode.lowest_positive_mode hc
  refine ⟨u,g,hU,hpos,?_⟩
  intro Ω _ P _ b m α hm hα hreg A hA cA hper I _ basis
  have hpot (r : ℝ) : potential 4 (3*c) r = UV.CollarEigenmode.potential (3*c) r := by
    unfold potential UV.CollarEigenmode.potential; norm_num only [rpow_ofNat]; ring
  apply vacuum_charge_law P b hm hα (d := 4) (by norm_num) (q := 3*c) (by dsimp [c]; positivity)
    u g hU.cont hU.zero hpos hU.first (fun r hr => hpot r ▸ hU.second r hr) hU.normalized _ hA cA hper basis
  rcases hreg with hl | ⟨rfl,hl⟩
  · left; linarith
  · right; constructor <;> linarith

end UV.HeatLinkMarks
