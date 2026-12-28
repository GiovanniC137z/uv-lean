import UV.PairDiracRepairWaves

/-! One-dimensional angular Parseval in both orientations. The Fourier normalization is 2π per real carrier integral. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

def angular (T : ℝ) (f : ℝ → ℂ) (u : ℝ) :=
  ∫ x,f x * openingFourierWave u x ∂spanTime T

theorem angular_eq {T : ℝ} (ht : 0≤T) (f : ℝ → ℂ) :
    angular T f = intervalAmplitude 0 T f := by
  funext u
  rw [intervalAmplitude,intervalIntegral.integral_of_le ht]
  rfl

theorem angular_conj (T : ℝ) (f : ℝ → ℂ) (u : ℝ) :
    conj (angular T (fun t => conj (f t)) u) = angular T f (-u) := by
  rw [angular,angular,←integral_conj]
  simp only [map_mul,RCLike.conj_conj,opening_fourier_wave_conj]

theorem angular_square {T : ℝ} (ht : 0≤T) (f : ℝ → ℂ) (hf : Measurable f)
    (C : ℝ) (h : ∀ t, ‖f t‖ ≤ C) :
    Integrable (fun u => ‖angular T f u‖^2) ∧
      (∫ u, ‖angular T f u‖^2) = 2*π*(∫ t, ‖f t‖^2 ∂spanTime T) := by
  simpa only [angular_eq ht,spanTime,uIoc_of_le ht] using
    directed_interval_parseval 0 T f hf C h

theorem angular_reverse {T : ℝ} (ht : 0≤T) (f : ℝ → ℂ) (hf : Measurable f)
    (C : ℝ) (h : ∀ t, ‖f t‖ ≤ C) :
    Integrable (fun u => ‖angular T f (-u)‖^2) ∧
      (∫ u, ‖angular T f (-u)‖^2) = 2*π*(∫ t, ‖f t‖^2 ∂spanTime T) := by
  have hi := angular_square ht (fun t => conj (f t)) (Complex.continuous_conj.measurable.comp hf)
    C (fun t => by rw [RCLike.norm_conj]; exact h t)
  simp only [←angular_conj,RCLike.norm_conj]
  simpa only [RCLike.norm_conj] using hi

theorem wave_product {T : ℝ} (ht : 0<T) (f g : ℝ → ℂ)
    (hf : Measurable f) (hg : Measurable g)
    (C D : ℝ) (hc : ∀ t, ‖f t‖ ≤ C) (hd : ∀ t, ‖g t‖ ≤ D) :
    Integrable (fun u => angular T f (-u)*angular T g u) ∧
      (∫ u,angular T f (-u)*angular T g u) =
      ((2*π:ℝ):ℂ)*(∫ x,f x*g x ∂spanTime T) := by
  have h := charged_seam_trace ht f g hf hg C D hc hd
  rw [angular_eq ht.le,angular_eq ht.le]
  exact ⟨h.1,h.2.1⟩

theorem port_sq (T : ℝ) (hT : 0≤T) (A : Edge) (v : ℝ) :
    Integrable (fun u => ‖port T A u v‖^2) ∧
      (∫ u,‖port T A u v‖^2) = 2*π * (∫ x,‖tailWave T A v x‖^2 ∂spanTime T) := by
  simp_rw [port_swap]
  exact angular_square hT (tailWave T A v)
    ((tail_meas T A).comp (measurable_const.prodMk measurable_id)) _ (tail_bound hT A v)

theorem port_reverse (T : ℝ) (hT : 0≤T) (A : Edge) (u : ℝ) :
    Integrable (fun v => ‖port T A u v‖^2) ∧
      (∫ v,‖port T A u v‖^2) = 2*π * (∫ y,‖headWave T A u y‖^2 ∂spanTime T) :=
  angular_reverse hT (headWave T A u)
    ((head_meas T A).comp (measurable_const.prodMk measurable_id)) _ (head_bound hT A u)

end UV.FixedShell
