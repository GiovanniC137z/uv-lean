import UV.ContinueOrderedCurrentTranslation
import UV.ContinueOrderedCurrentLogFourier

/-! A finite list of physical electromagnetic modes on a selected affine
sector plane. The vector in the ambient carrier pairing is the specified
unit pole vector. Every spatial polarization is its given unit vector. -/

noncomputable section

open MeasureTheory Finset
open scoped RealInnerProductSpace

namespace UV.SectorPlane.OrderedTwoBandPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ambientMarkWave (diamond : Plane E) (ν : ℝ) (p : Spatial) (t : ℝ) (x : Spatial) : ℂ :=
  Complex.exp (Complex.I * ((⟪ν • (diamond.poleUnit : E),(diamond.embedGTL t x).1⟫ + ⟪p,x⟫ : ℝ) : ℂ))

def ElectricMark.ambientCurrent (mk : ElectricMark) (diamond : Plane E) (P : OrderedTwoBandPath) : ℂ :=
  let wave := ambientMarkWave diamond mk.frequency mk.momentum
  match mk.polarization with
  | .density => ∑ j ∈ range P.hops, ∫ t in P.time j..P.time (j+1), wave t (P.position j)
  | .spatial u => ∑ j ∈ range P.hops, (⟪u.val,P.step j⟫ : ℂ) *
      ∫ s in (0:ℝ)..1, wave (P.time (j+1)) (P.position j + s • P.step j)

theorem ElectricMark.ambient_current (mk : ElectricMark) (diamond : Plane E) (P : OrderedTwoBandPath) :
    mk.ambientCurrent diamond P = Complex.exp (Complex.I * (mk.frequency:ℂ) * (diamond.b_s:ℂ)) * mk.current P := by
  rcases mk with ⟨ν,p,pol⟩
  cases pol with
  | density => exact P.locked_density diamond ν p
  | spatial u =>
    simp only [ambientCurrent,ambientMarkWave,locked_wave,ElectricMark.current,spatialCurrent,
      intervalIntegral.integral_const_mul,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [P.hop_chart]
    simp only [chartWave,intervalIntegral.integral_const_mul]
    ring

theorem ambient_marked_loop {M : ℕ} (mk : Fin M → ElectricMark) (diamond : Plane E) (P : OrderedTwoBandPath) :
    (∏ i, (mk i).ambientCurrent diamond P) =
      Complex.exp (Complex.I * ((∑ i, (mk i).frequency : ℝ):ℂ) * (diamond.b_s:ℂ)) *
        ∏ i, (mk i).current P := by
  simp only [ElectricMark.ambient_current,prod_mul_distrib,←Complex.exp_sum,
    ←Finset.sum_mul,←Finset.mul_sum,Complex.ofReal_sum]

theorem ambient_balanced_loop {M : ℕ} (mk : Fin M → ElectricMark) (h : (∑ i, (mk i).frequency) = 0)
    (diamond : Plane E) (P : OrderedTwoBandPath) :
    (∏ i, (mk i).ambientCurrent diamond P) = ∏ i, (mk i).current P := by
  simp only [ambient_marked_loop,h,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul]

/-- Fourier coefficient of the actual signed two-band log word read
in the original affine geometry. Nonconserved insertions retain the
offset character. The field and probe sectors stay fixed throughout. -/
theorem ambient_log_fourier_term {M : ℕ} (mk : Fin M → ElectricMark) (diamond : Plane E)
    {m σ : ℝ} (hm : 0<m) (hσ : 0<σ) (g : ℝ) (n : ℕ) :
    (∫ d : Fin n → OrderedHopStep, (∏ i, (mk i).ambientCurrent diamond (returnPath d)) *
      orderedHopLogWord m σ g (fun _ _ _ => 0) d) =
      Complex.exp (Complex.I * ((∑ i, (mk i).frequency : ℝ):ℂ) * (diamond.b_s:ℂ)) *
        markedLogFourier mk m σ g n := by
  simp_rw [ambient_marked_loop,mul_assoc]
  rw [integral_const_mul,marked_log_fourier_term mk hm hσ]

end UV.SectorPlane.OrderedTwoBandPath
