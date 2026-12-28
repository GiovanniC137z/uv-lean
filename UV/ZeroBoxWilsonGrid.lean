import UV.ZeroBoxWeighted
import UV.ZeroBoxWilsonJet

/-! Average the bound over the Wilson fractions. Every displacement and photon translation is unrestricted. Unit polarization vectors cost exactly one at each multilinear argument. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped SchwartzMap Matrix.Norms.L2Operator
variable {Q ι : Type*} [MeasurableSpace Q] [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel

theorem wilson_grid (w : RootWilsonRoute Q) (f : 𝓢(Spatial,Mat)) :
    ∃ A : ℝ,0≤A ∧ ∀ d : ℝ,0<d → d≤1 → ∀ (s : Q) (x : Spatial),
      Integrable (fun p => ‖w.value f s (floorAt d p+x)‖) ∧
        (∫ p,‖w.value f s (floorAt d p+x)‖)≤A := by
  obtain ⟨A,hA,h⟩ := shifted_jet f w.order
  refine ⟨A,hA,fun d hd hd' s x => ?_⟩
  let μ := twoBandPathFractions w.order
  let u := fun t : Fin w.order → ℝ => w.base s+∑ j,t j • w.photon j s
  have hu : Measurable u := by unfold u;fun_prop
  let F := fun z : Spatial × (Fin w.order → ℝ) =>
    jet f w.direction (floorAt d z.1+x+u z.2)
  have hm : Measurable F :=
    (jet_cont f w.direction).measurable.comp
      ((((floor_meas d).comp measurable_fst).add_const x).add (hu.comp measurable_snd))
  have ht (t) : Integrable (fun p => F (p,t)) ∧ (∫ p,‖F (p,t)‖) ≤ A := by
    obtain ⟨hi,hb⟩ := h d hd hd' (x+u t)
    have he (p) : ‖F (p,t)‖ ≤ ‖iteratedFDeriv ℝ w.order f (floorAt d p+(x+u t))‖ := by
      rw [←add_assoc]
      simpa only [fun j => (w.direction j).property,Finset.prod_const_one,mul_one] using
        (iteratedFDeriv ℝ w.order f (floorAt d p+x+u t)).le_opNorm (fun j => (w.direction j).val)
    have hh := hi.mono' (hm.comp
      (measurable_id.prodMk (measurable_const (a:=t)))).aestronglyMeasurable (ae_of_all _ he)
    exact ⟨hh,(integral_mono hh.norm hi he).trans hb⟩
  have hi : Integrable (fun t => ∫ p,‖F (p,t)‖) μ := by
    refine (integrable_const A).mono' hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (ht t).2
  have hj : Integrable F (volume.prod μ) :=
    (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun t => (ht t).1,hi⟩
  refine ⟨hj.integral_prod_left.norm,?_⟩
  apply (integral_mono hj.integral_prod_left.norm hj.integral_norm_prod_left
    (fun _ => norm_integral_le_integral_norm _)).trans
  rw [←integral_prod _ hj.norm,integral_prod_symm _ hj.norm]
  exact (integral_mono hi (integrable_const A) (fun t => (ht t).2)).trans_eq (by simp [μ])

end UV.BoxLimit