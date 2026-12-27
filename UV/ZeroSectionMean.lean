import UV.ZeroSectionMeas

/-! A single integrable majorant for every finite charged section
and every finite transverse readout. No sample dependence is moved
outside the Maxwell mean. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks
open UV.CellSpectrum UV.ChargeGrowth UV.WilsonCharge UV.BoundedHop UV.RelativeSoft
open UV.ResumeCurvatureDistributions UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped Topology ContDiff
namespace UV.HeatLinkMaxwell

set_option maxHeartbeats 1800000

variable {a : ℝ} (ha : 0 < a) (s m : ℝ) {n : ℕ} (v w : Fin n → SpinSpace periodBasis)
  (φ : Fin 4 → SchwartzTest) (k : ℕ) (t : ℂ) (l : ℕ)

def sectionMean (q : Finset WholeIndex) (r : Sample → Sample) :=
  ∫ X, response (cutSource ha s m v w q (r X)) l * insertion φ k t X ∂commonGaussian 4

theorem section_mean_limit {J : Type} {L : Filter J} [L.IsCountablyGenerated]
    {q : J → Finset WholeIndex} {r : J → Sample → Sample} (hr : ∀ j, Measurable (r j))
    (hw : ∀ j X, fieldWeight a s (r j X) ≤ fieldWeight a s X)
    {u : Sample → ℂ} (h : ∀ X, Tendsto
      (fun j => response (cutSource ha s m v w (q j) (r j X)) l) L (𝓝 (u X))) :
    Tendsto (fun j => sectionMean ha s m v w φ k t l (q j) (r j)) L
      (𝓝 (∫ X, u X * insertion φ k t X ∂commonGaussian 4)) := by
  let d := (l.factorial:ℂ)
  have hm (j : J) : AEStronglyMeasurable (fun X =>
      response (cutSource ha s m v w (q j) (r j X)) l * insertion φ k t X)
      (commonGaussian 4) := by
    have he : Jets (fieldWeight a s ∘ r j) (cutSource ha s m v w (q j) ∘ r j) := by
      have hj := cut_jets ha s m v w (q j)
      refine ⟨fun X => hj.smooth (r j X),fun p => ?_⟩
      obtain ⟨C,hc,b,hb⟩ := hj.bound p
      exact ⟨C,hc,b,fun X => hb (r j X)⟩
    have hg := weighted_meas (J:=insertion φ k t) he (fun e =>
      ((cut_meas ha s m v w (q j) e).comp (hr j)).aestronglyMeasurable.mul
        (photon_moment_integrable φ k t).aestronglyMeasurable) l 0
    simp only [response,div_mul_eq_mul_div]
    simp only [div_eq_mul_inv]
    exact hg.mul aestronglyMeasurable_const
  obtain ⟨C,hc,hb⟩ := cut_common_rate ha s m v w l
  unfold sectionMean
  apply tendsto_integral_filter_of_dominated_convergence
    (fun X => (C * (fieldWeight a s X ^ (l*l) * ‖insertion φ k t X‖)) / ‖d‖)
    (.of_forall hm) _ (((insertion_moments s φ a k t (l*l)).const_mul C).div_const _)
  · exact ae_of_all _ fun X => (h X).mul_const _
  · refine .of_forall fun j => ae_of_all _ fun X => ?_
    dsimp only
    rw [response,div_mul_eq_mul_div,norm_div,norm_mul,← mul_assoc]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right ((hb (q j) (r j X) 0).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (zero_le_one.trans (field_weight_one s a (r j X))) (hw j X) _) hc)) (norm_nonneg _)

variable {I : Type} [DecidableEq I] (d : HilbertBasis I ℂ (ChiralSpace periodBasis))
  {mass : ℝ} (hm : 0 < mass)

def electricNumerator (e : ℝ) :=
  ∫ X, fixedMinor d ha hm s e v w X * insertion φ k t X ∂commonGaussian 4

theorem charged_exhaustion :
    Tendsto (fun q => sectionMean ha s mass v w φ k t l q id) atTop
      (𝓝 (response (electricNumerator ha s v w φ k t d hm) l)) := by
  have he (X) : (fun e => fixedMinor d ha hm s e v w X) =
      fun e => (scalarDet maxwellFrame ha (fieldBound ha s X) mass e : ℂ) *
        openMinor ha hm e (field_smooth s ha X).continuous (field_periodic s a X) v w := by
    funext e
    rw [fixedMinor,basis_fixed_weight d ha s e (spinBasis maxwellFrame 2)]
    rfl
  unfold response electricNumerator
  rw [(numerator_jets d ha hm s v w φ k t).2 l,← integral_div]
  simp_rw [← div_mul_eq_mul_div]
  apply section_mean_limit ha s mass v w φ k t l (q:=id) (r:=fun _ => id)
    (fun _ => measurable_id) (fun _ _ => le_rfl)
  intro X
  rw [he]
  exact (open_jet_exhaustion maxwellFrame ha (fieldBound ha s X) (field_smooth s ha X)
    (field_periodic s a X) hm v w l 0).div_const _

end UV.HeatLinkMaxwell