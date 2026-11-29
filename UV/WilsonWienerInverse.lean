import UV.WilsonWienerAlgebra
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Coefficient identification by Haar integration, and the Neumann inverse
with the first-order remainder estimated in the same coefficient norm. -/

noncomputable section
open UnitAddTorus AddCircle MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace UV.WilsonWiener

attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem character_integral (q k : Frequency) :
    (∫ x : LengthTorus, mFourier (-k) x * mFourier q x) = if k=q then 1 else 0 := by
  have H := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 4))) k q
  simpa only [mFourier_neg,ContinuousMap.inner_toLp,mul_comm] using H

/-- The budget controls the actual Haar Fourier coefficients, with the
operator norm on spin matrices. -/
theorem Represents.coefficient_bound {B : ℝ} {F : Symbol} (h : Represents B F) :
    Summable (fun q => ‖mFourierCoeff F q‖) ∧ (∑' q, ‖mFourierCoeff F q‖) ≤ B := by
  classical
  obtain ⟨a,ha,hb,he⟩ := h
  suffices coeff : mFourierCoeff F = a by simpa only [coeff] using And.intro ha hb
  funext k
  let b := fun q (x : LengthTorus) => (mFourier (-k) x * mFourier q x) • a q
  have hi (q : Frequency) : Integrable (b q) := by
    exact (((mFourier (-k)).continuous.mul (mFourier q).continuous).smul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : Summable (fun q => ∫ x : LengthTorus, ‖b q x‖) := by
    simpa only [b,norm_smul,norm_mul,norm_character,one_mul,integral_const,measureReal_univ_eq_one,one_smul] using ha
  change (∫ x : LengthTorus, mFourier (-k) x • F x) = a k
  calc
    _ = ∫ x : LengthTorus, ∑' q, b q x := by
      apply integral_congr_ae
      filter_upwards with x
      have ha' : Summable (fun q => mFourier q x • a q) := Summable.of_norm
        (by simpa only [norm_smul,norm_character,one_mul] using ha)
      rw [←he x,←ha'.tsum_const_smul]
      exact tsum_congr (fun q => smul_smul _ _ _)
    _ = ∑' q, ∫ x : LengthTorus, b q x := (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = a k := by
      simp only [b,integral_smul_const,character_integral]
      rw [tsum_eq_single k (fun q hq => by simp [Ne.symm hq])]
      simp

/-- The inverse and its difference from the reference inverse have
uniform Fourier budgets for p ≥ 2B, p>0. -/
theorem high_inverse {B p : ℝ} {T : Symbol} (ht : Represents B T)
    (hB : 0 ≤ B) (hp : 0 < p) (hcut : 2*B ≤ p) :
    let S : Symbol := fun x => ((p:ℂ) • (1:DiracMatrix)+T x)⁻¹
    Represents (2/p) S ∧ Represents (2*B/p^2) (fun x => S x - (p:ℂ)⁻¹ • 1) := by
  intro S
  let r := B/p
  let Z : Symbol := fun x => (-(p:ℂ)⁻¹) • T x
  have hr : 0 ≤ r := div_nonneg hB hp.le
  have hr' : r ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  have lt : r < 1 := by linarith
  have hnorm : ‖(p:ℂ)⁻¹‖ = p⁻¹ := by rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le]
  have hz : Represents r Z := by
    simpa only [Z,r,norm_neg,hnorm,div_eq_inv_mul] using ht.scale (-(p:ℂ)⁻¹)
  let G : Symbol := fun x => ∑' n : ℕ, Z x ^ n
  let D : Symbol := fun x => ∑' n : ℕ, Z x ^ (n+1)
  have geo := summable_geometric_of_lt_one hr lt
  have hG : Represents (1-r)⁻¹ G := by
    simpa only [tsum_geometric_of_lt_one hr lt,G] using represents_series hz.powers geo
  have hD : Represents ((1-r)⁻¹*r) D := by
    have g := represents_series (fun n => hz.powers (n+1)) ((summable_nat_add_iff 1).mpr geo)
    simpa only [D,pow_succ,geo.tsum_mul_right,tsum_geometric_of_lt_one hr lt] using g
  have inv (x) : S x = (p:ℂ)⁻¹ • G x := by
    apply Matrix.inv_eq_right_inv
    have hsmall := (hz.bound x).trans_lt lt
    have f : (p:ℂ) • (1-Z x) = (p:ℂ) • (1:DiracMatrix)+T x := by
      simp [Z,smul_smul,Complex.ofReal_ne_zero.mpr hp.ne']
    rw [← f,smul_mul_smul_comm,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'),one_smul]
    exact mul_neg_geom_series (Z x) hsmall
  have diff (x) : S x - (p:ℂ)⁻¹ • 1 = (p:ℂ)⁻¹ • D x := by
    have hsmall := (hz.bound x).trans_lt lt
    rw [inv,←smul_sub]
    congr 1
    dsimp only [G,D]
    rw [(summable_geometric_of_norm_lt_one hsmall).tsum_eq_zero_add,pow_zero]
    abel
  have hgeom : (1-r)⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  constructor
  · rw [show S = (fun x => (p:ℂ)⁻¹ • G x) from funext inv]
    apply (hG.scale _).weaken
    rw [hnorm,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hgeom (inv_nonneg.mpr hp.le)
  · rw [funext diff]
    apply (hD.scale _).weaken
    rw [hnorm]
    calc
      _ ≤ p⁻¹*(2*r) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom hr) (inv_nonneg.mpr hp.le)
      _ = _ := by dsimp [r]; ring

end UV.WilsonWiener
