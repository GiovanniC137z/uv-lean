import UV.LocalNormalSpectrumGaussian
import UV.LocalNormalSpectrumPacket

/-! Integrate over the two spatial packet centers and the physical momentum without changing the Schwinger variable. The packet contributes exactly the squared Fourier norm, including for sign-changing data. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal SchwartzMap Classical
namespace UV.LocalNormal.Spectrum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
open UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
local notation "R" => (Measure.restrict (volume : Measure ℝ) (Ioi 0))
variable {M t s : ℝ} {h : S → ℝ}

def linked (h : S → ℝ) (s : ℝ) (x : S) (z : S × S) (k : S) : ℂ :=
  (↑(h z.1*h z.2):ℂ) * (osc k (x+z.1-z.2) * (gaussian s k:ℂ))

theorem link_int (H : Packet h) (hs : 0 < s) (x : S) :
    Integrable (Function.uncurry (linked h s x)) ((volume : Measure (S × S)).prod mom) := by
  have hh := H.regular.continuous
  refine ((H.int.mul_prod H.int).norm.mul_prod (gaussian_int hs).norm).mono'
    (by unfold Function.uncurry linked osc phase gaussian; fun_prop) ?_
  filter_upwards with z
  simp only [Function.uncurry, linked, norm_mul,Complex.norm_real,osc_norm,one_mul,le_refl]

theorem link_slot (h : S → ℝ) (s : ℝ) (x k : S) :
    (∫ z : S × S, linked h s x z k) =
      osc k x * (↑(gaussian s k * ‖hat h k‖^2):ℂ) := by
  rw [Complex.ofReal_mul,←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,
    hat_star,hat_eq,←integral_prod_mul,←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [linked,sub_eq_add_neg,osc_plus,osc_plus,Complex.ofReal_mul]
  ring

theorem link_space (hs : 0 < s) (h : S → ℝ) (x : S) (z : S × S) :
    (∫ k, linked h s x z k ∂mom) =
      (↑(scale s * (h z.1*h z.2 * heat s 0 (x+z.1-z.2))):ℂ) := by
  simp only [linked,integral_const_mul,gaussian_back hs,heat,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,add_zero,Complex.ofReal_mul]
  ring

theorem transform (H : Packet h) (hs : 0 < s) (x : S) :
    (∫ k, osc k x * (↑(gaussian s k * ‖hat h k‖^2):ℂ) ∂mom) =
      (↑(scale s * smooth h s 0 x):ℂ) := by
  simp_rw [←link_slot h s x]
  rw [←integral_integral_swap (link_int H hs x)]
  simp only [link_space hs,smooth,integral_complex_ofReal,integral_const_mul]

end UV.LocalNormal.Spectrum
