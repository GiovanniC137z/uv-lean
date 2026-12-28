import UV.OpticalEndpointVisit
import UV.MovingSeamTrace

/-! Absolute integration over an entire independent real carrier variable. The time endpoints are split only after the two Fourier transforms, and Parseval recovers the sewn value. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product

open UV.MovingChargedDepth

def port (T : ℝ) (f g : ℝ→ℂ) (ξ : ℝ) :=
  (intervalAmplitude 0 T f (-ξ)*intervalAmplitude 0 T g ξ)/((2*π:ℝ):ℂ)

def proper (f : ℝ→ℂ) := Measurable f ∧ ∃ C : ℝ, ∀ t, ‖f t‖≤C
abbrev times (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)

theorem proper_sq {f : ℝ→ℂ} (h : proper f) (T : ℝ) :
    Integrable (fun s=>‖f s‖^2) (times T) := by
  obtain ⟨m,C,b⟩ := h
  apply Integrable.of_bound (m.norm.pow_const (2:ℕ)).aestronglyMeasurable (C^2)
  exact ae_of_all _ fun s => (Real.norm_of_nonneg (sq_nonneg _)).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (b s) 2)

theorem square_real {f : ℝ→ℂ} (h : proper f) {T : ℝ} {a : ℝ→ℝ≥0∞}
    (b : ∀ᵐ s ∂times T, ‖f s‖ₑ^2 ≤ a s) :
    ENNReal.ofReal (∫ s,‖f s‖^2 ∂times T) ≤ ∫⁻ s,a s ∂times T := by
  rw [ofReal_integral_eq_lintegral_ofReal (proper_sq h T) (ae_of_all _ fun _=>sq_nonneg _)]
  apply lintegral_mono_ae
  filter_upwards [b] with s hs
  rwa [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]

theorem port_sewn {T : ℝ} (ht : 0<T) {f g : ℝ→ℂ} (p : proper f) (q : proper g) :
    Integrable (port T f g) ∧ (∫ ξ,port T f g ξ)=∫ s,f s*g s ∂times T := by
  obtain ⟨m,M,h⟩:=p
  obtain ⟨n,N,k⟩:=q
  obtain ⟨i,e,_⟩:=charged_seam_trace ht f g m n M N h k
  refine ⟨i.div_const _,?_⟩
  unfold port
  rw [integral_div,e,mul_div_cancel_left₀ _ (by exact_mod_cast (by positivity : (2*π:ℝ)≠0))]

theorem port_pay {T : ℝ} (ht : 0<T) {f g : ℝ→ℂ} (p : proper f) (q : proper g)
    {a b : ℝ→ℝ≥0∞} (h : ∀ᵐ s ∂times T, ‖f s‖ₑ^2≤a s) (k : ∀ᵐ s ∂times T, ‖g s‖ₑ^2≤b s) :
    (∫⁻ ξ,‖port T f g ξ‖ₑ)≤root ((∫⁻ s,a s ∂times T)*(∫⁻ s,b s ∂times T)) := by
  have ia:=square_real p h
  have ib:=square_real q k
  rw [←ofReal_integral_norm_eq_lintegral_enorm (port_sewn ht p q).1]
  apply root_le
  refine le_trans ?_ (mul_le_mul' ia ib)
  rw [←ENNReal.ofReal_pow (integral_nonneg (fun _=>norm_nonneg _)),←ENNReal.ofReal_mul
    (integral_nonneg fun _=>sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨m,M,u⟩:=p
  obtain ⟨n,N,v⟩:=q
  have bnd:= (charged_seam_trace ht f g m n M N u v).2.2
  have A : 0≤∫ s,‖f s‖^2 ∂times T := integral_nonneg fun _=>sq_nonneg _
  have B : 0≤∫ s,‖g s‖^2 ∂times T := integral_nonneg fun _=>sq_nonneg _
  have bound : (∫ ξ,‖port T f g ξ‖) ≤
      sqrt (∫ s,‖f s‖^2 ∂times T) * sqrt (∫ s,‖g s‖^2 ∂times T) := by
    simp_rw [port,norm_div,Complex.norm_real,Real.norm_of_nonneg
      (show 0≤2*π by positivity)]
    rw [integral_div]
    exact bnd
  exact (pow_le_pow_left₀ (integral_nonneg (fun _=>norm_nonneg _)) bound 2).trans_eq
    (by rw [mul_pow,sq_sqrt A,sq_sqrt B])

end Product

end UV.OpticalMoment
