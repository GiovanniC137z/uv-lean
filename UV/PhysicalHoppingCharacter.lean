import UV.PhysicalHoppingOrdinary
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Spatial trace in the actual Fourier basis of the three-torus. Every
straight displacement is lifted to Euclidean space. Its endpoint is then
projected to the torus, so winding contributions are retained. Carrier
closure uses the continuous time variable. -/

noncomputable section
open MeasureTheory Finset UnitAddTorus
open scoped RealInnerProductSpace
namespace UV.SectorPlane.OrderedTwoBandPath

attribute [local instance] Real.fact_zero_lt_one
local instance instMeasureSpacePhysicalHoppingCharacter : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance instIsProbabilityMeasurePhysicalHoppingCharacter : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev HopTorus := UnitAddTorus (Fin 3)

def boxPoint (δ : Fin 3 → ℝ) (z : Spatial) : HopTorus :=
  fun i => ((δ i * z i / (2*Real.pi) : ℝ) : UnitAddCircle)

theorem box_wave (δ : Fin 3 → ℝ) (k : OrderedHopWinding) (z : Spatial) :
    mFourier k (boxPoint δ z) = orderedHopWave (orderedTorusMomentum δ k) z := by
  simp only [mFourier,ContinuousMap.coe_mk,boxPoint,fourier_coe_apply,orderedHopWave,PiLp.inner_apply,
    Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  apply prod_congr rfl
  intro i _
  rw [RCLike.inner_apply,conj_trivial]
  simp only [orderedTorusMomentum,PiLp.toLp_apply]
  push_cast
  field_simp

private theorem wave_add (k : OrderedHopWinding) (x y : HopTorus) :
    mFourier k (x+y) = mFourier k x * mFourier k y := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,smul_add,
    AddCircle.toCircle_add,Circle.coe_mul,prod_mul_distrib]

/-- This is the convolution on the spatial torus, expressed by integrating
over all lifted displacements. Its input is a function on the torus. -/
def boxConvolution {N : ℕ} (δ : Fin 3 → ℝ) (σ : ℝ) (S : Fin N → HoppingSpatialSlot)
    (u : HopTorus → ℂ) (x : HopTorus) : ℂ :=
  ∫ z : Fin N → Spatial, u (x + boxPoint δ (∑ j, z j)) * ∏ j, (S j).positionDensity σ (z j)

theorem boxConvolution_wave {N : ℕ} (δ : Fin 3 → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (S : Fin N → HoppingSpatialSlot) (k : OrderedHopWinding) (x : HopTorus) :
    boxConvolution δ σ S (mFourier k) x =
      mFourier k x * ∏ j, ((S j).value σ (orderedTorusMomentum δ k) : ℂ) := by
  let p := orderedTorusMomentum δ k
  have hw (z : Fin N → Spatial) : mFourier k (x + boxPoint δ (∑ j, z j)) *
      ∏ j, (S j).positionDensity σ (z j) =
      mFourier k x * ∏ j, orderedHopWave p (z j) * (S j).positionDensity σ (z j) := by
    rw [wave_add,box_wave,prod_mul_distrib]
    simp only [orderedHopWave,sum_inner,Complex.ofReal_sum,sum_mul,Complex.exp_sum,mul_assoc,p]
  unfold boxConvolution
  simp_rw [hw]
  rw [integral_const_mul,integral_fintype_prod_volume_eq_prod
    (fun j z => orderedHopWave p z * (S j).positionDensity σ z)]
  congr 1
  exact prod_congr rfl fun j _ => orderedHop_spatial_symbol 1 hσ (S j).direction (S j).shift (S j).marks _

theorem boxConvolution_diagonal {N : ℕ} (δ : Fin 3 → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (S : Fin N → HoppingSpatialSlot) (k : OrderedHopWinding) :
    mFourierCoeff (boxConvolution δ σ S (mFourier k)) k =
      ∏ j, ((S j).value σ (orderedTorusMomentum δ k) : ℂ) := by
  unfold mFourierCoeff
  simp only [boxConvolution_wave δ hσ,smul_eq_mul,←mul_assoc,←mFourier_add,
    neg_add_cancel,mFourier_zero,ContinuousMap.one_apply,one_mul]
  simp

def boxDiagonal {n : ℕ} (δ : Fin 3 → ℝ) (g σ : ℝ) (L : HoppingFourierLoop n)
    (k : OrderedHopWinding) : ℂ :=
  (g:ℂ)^(n+2) * ((∫ t : Fin (n+1) → ℝ,
    (L.time 0).positionDensity (-(∑ j, t j)) * ∏ j, (L.time j.succ).positionDensity (t j)) *
      mFourierCoeff (boxConvolution δ σ L.space (mFourier k)) k)

/-- The diagonal sum is over the entire orthonormal Fourier basis, including
the spatially constant charged mode. Only spatially constant photon modes
are omitted. The trace here is per unit time, before division by box volume. -/
theorem boxDiagonal_trace {n M : ℕ} (L : HoppingFourierLoop n)
    {m σ : ℝ} (hm : 0<m) (hσ : 0<σ) {δ : Fin 3 → ℝ} (hδ : ∀ i, 0<δ i)
    (g : ℝ) (hv : L.valid m M) :
    HasSum (boxDiagonal δ g σ L) ((2*Real.pi)⁻¹ •
      ∫ p : ℝ × OrderedHopWinding, L.word g σ (p.1,orderedTorusMomentum δ p.2)
        ∂volume.prod Measure.count) := by
  let F := fun p : ℝ × OrderedHopWinding => L.word g σ (p.1,orderedTorusMomentum δ p.2)
  have hi : Integrable F (volume.prod Measure.count) := (L.torus_cost hm hσ hδ g hv).1
  let H := fun k => ∫ t, F (t,k)
  have hH : Integrable H Measure.count := hi.integral_prod_right
  have ht (k) : boxDiagonal δ g σ L k = (2*Real.pi)⁻¹ • H k := by
    unfold boxDiagonal
    rw [boxConvolution_diagonal δ hσ,←orderedHop_carrier_closure hm L.time hv.1]
    simp only [H,F,HoppingFourierLoop.word,integral_const_mul,integral_mul_const,Complex.ofReal_prod,
      smul_mul_assoc,mul_smul_comm]
  have hs : HasSum H (∫ k, H k ∂Measure.count) := by
    rw [integral_countable' hH]
    simpa [Measure.real] using (integrable_count_iff.mp hH).of_norm.hasSum
  rw [integral_prod_symm _ hi]
  exact (funext ht).symm ▸ hs.const_smul ((2*Real.pi)⁻¹)

end UV.SectorPlane.OrderedTwoBandPath
