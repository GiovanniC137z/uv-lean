import UV.ExchangeDepthCommon
import UV.ExchangeDepthWords
import UV.ExchangeDepthInsertions

/-! The individual creation and adjoint factors are evaluated before taking the common transverse expectation and Gauss contraction. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

attribute [local instance] Real.fact_zero_lt_one

def factorAt (ℓ : ℤ) (θ : UnitAddCircle) (e b a : ℝ) (i : Fin 4) (v : ℝ) : ℂ :=
  let S := Complex.exp (↑(e*(b*a))*Complex.I)
  let Z := Complex.exp (↑(e*v)*Complex.I)
  if i=0 ∨ i=2 then fourier ℓ θ * S * Z
  else star (fourier ℓ θ * star S * star Z)

def wilson (ℓ : ℤ) (θ : UnitAddCircle) (e b : ℝ) (a v : Fin 4→ℝ) :=
  ∏ i,factorAt ℓ θ e b (a i) i (v i)

theorem wilson_character (ℓ : ℤ) (θ : UnitAddCircle) (e b : ℝ) (a v : Fin 4→ℝ) :
    wilson ℓ θ e b a v =
      Complex.exp (↑(e*(b*∑ i,a i))*Complex.I) * ∏ i,Complex.exp (↑(e*v i)*Complex.I) := by
  have h := (switched_character ℓ θ).2
  rw [fourier_zero] at h
  have c : fourier ℓ θ * star (fourier ℓ θ) = 1 := by rw [mul_comm];exact h
  have eq : Complex.exp (↑(e*(b*∑ i,a i))*Complex.I) =
      ∏ i,Complex.exp (↑(e*(b*a i))*Complex.I) := by
    rw [Finset.mul_sum,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  rw [eq]
  let S := fun i => Complex.exp (↑(e*(b*a i))*Complex.I)
  let Z := fun i => Complex.exp (↑(e*v i)*Complex.I)
  have per (i : Fin 4) : factorAt ℓ θ e b (a i) i (v i) =
      (if i=0 ∨ i=2 then fourier ℓ θ else star (fourier ℓ θ)) * S i * Z i := by
    unfold factorAt S Z
    split_ifs
    · rfl
    · rw [star_mul,star_mul,star_star,star_star]
      ring
  unfold wilson
  simp_rw [per]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  have u : ∏ i:Fin 4,(if i=0 ∨ i=2 then fourier ℓ θ else star (fourier ℓ θ)) = 1 := by
    rw [Fin.prod_univ_four]
    change fourier ℓ θ * star (fourier ℓ θ) * fourier ℓ θ * star (fourier ℓ θ) = 1
    rw [c,one_mul,c]
  rw [u,one_mul]

def wilsonRead (μ : Measure (Photon→ℝ)) (J : Fin 4→Photon) (ℓ : ℤ)
    (θ : UnitAddCircle) (w G e b : ℝ) (a : Fin 4→ℝ) :=
  (w:ℂ) * (exp (-(e^2*G)):ℂ) *
    ∫ X,wilson ℓ θ e b a (fun i => X (J i)) ∂μ

theorem four_link {μ : Measure (Photon→ℝ)} (hμ : common μ)
    {V : ℝ} (hd : 0<d) (hv : 0<V) (x z : Fin 4→Spatial)
    {u : Fin 4→ℝ} (hu : ∀ i,0<u i) (t : Fin 4→ℝ) (ℓ : ℤ) (θ : UnitAddCircle)
    (w G e b : ℝ) (a : Fin 4→ℝ) :
    wilsonRead μ (rays hd hv x z hu t) ℓ θ w G e b a =
      (w:ℂ) * (exp (-(e^2*(exchangeHalfVariance d V x z u t+G))):ℂ) *
        Complex.exp (↑(e*(b*∑ i,a i))*Complex.I) := by
  rw [wilsonRead,←shared_field hμ hd hv x z hu t]
  simp_rw [wilson_character]
  rw [integral_const_mul,amplitude]
  ring

end UV.BandExchange
