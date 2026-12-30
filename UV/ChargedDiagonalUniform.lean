import UV.MovingAngularNovModes
import UV.ExpandedRadialOperatorHeatTrace

/-! The same Agmon constant works for the complete series and every
nonzero signed charge. No uniform eigenfunction prefactor is assumed. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
namespace UV.ChargedSurvival

open UV.MovingChargedDepth

theorem integer_floor (J : AngularCharge) : (1:ℝ) ≤ |((J:ℤ):ℝ)| := by
  exact_mod_cast Int.one_le_abs J.property

theorem energy_pos {J : AngularCharge} (b : ChargedBasis J) (i : b.index) : 0 < b.energy i := by
  linarith only [(b.classicalMode i).energy_floor,sq_nonneg ((J:ℤ):ℝ)]

def data {J : AngularCharge} (b : ChargedBasis J) :=
  chargedRadialHeatData (angularScale_pos J) b.basis (fun i => (b.energy i)⁻¹) b.eigen

theorem eigenfunction {J : AngularCharge} (b : ChargedBasis J) (i : b.index) :
    EqOn (greenEigenmode (angularScale J) (b.energy i)⁻¹ (b.basis i)) (b.u i) (Ioc 0 1) := by
  have h := greenEigenmode_coe (angularScale_pos J) (inv_ne_zero (energy_pos b i).ne')
    (b.basis i) (b.eigen i)
  exact Measure.eqOn_Ioc_of_ae_eq volume ((EventuallyEq.symm h).trans (b.represents i))
    (greenEigenmode_continuous (angularScale_pos J) _ _).continuousOn
    ((b.classicalMode i).cont.mono Ioc_subset_Icc_self)

theorem charged_diagonal {J : AngularCharge} (b : ChargedBasis J) {t : ℝ} (ht : 0<t)
    {r : ℝ} (hr : r ∈ Ioc 0 1) :
    (data b).heatKernel t r r = ∑' i, exp (-(t*b.energy i))*(b.u i r)^2 := by
  unfold data
  rw [charged_heatKernel_diagonal _ _ _ _ ht,spectralHeatDiagonal]
  exact tsum_congr fun i => by rw [inv_inv,eigenfunction b i hr]

theorem agmon_charge (J : AngularCharge) (b : ChargedBasis J) (i : b.index)
    {r : ℝ} (hr : r ∈ Ioc 0 1) :
    |b.u i r| ≤ b.energy i*exp (√(b.energy i)-|((J:ℤ):ℝ)|/512/r^3) := by
  let c := |((J:ℤ):ℝ)|/512
  let D := ((J:ℤ):ℝ)^2 - (3*c)^2
  let E := b.energy i
  have hj := integer_floor J
  have hc : 0<c := by dsimp [c]; linarith
  have hcD : c^2 ≤ D := by
    dsimp [D,c]; nlinarith only [sq_abs ((J:ℤ):ℝ),sq_nonneg ((J:ℤ):ℝ)]
  have hD : 0<D := (sq_pos_of_pos hc).trans_le hcD
  have hE : 0<E := energy_pos b i
  have hED : 1 ≤ E/D := (one_le_div hD).mpr (by
    dsimp [D,E]; linarith only [(b.classicalMode i).energy_floor,sq_nonneg (3*c)])
  have he : c*(E/D)^(3/8:ℝ) ≤ √E := by
    calc
      _ ≤ c*√(E/D) := mul_le_mul_of_nonneg_left
        (by rw [Real.sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le hED (by norm_num)) hc.le
      _ ≤ _ := by
        rw [←Real.sqrt_sq hc.le,←Real.sqrt_mul (sq_nonneg _)]
        apply Real.sqrt_le_sqrt
        rw [←mul_div_assoc,div_le_iff₀ hD,mul_comm (c^2)]
        exact mul_le_mul_of_nonneg_left hcD hE.le
  have hb : (6*angularScale J)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    dsimp [angularScale]; linarith only [hj])
  refine (charged_mode_agmon J b hc (sub_pos.mp hD) i r hr).trans ?_
  exact mul_le_mul (mul_le_of_le_one_right hE.le hb) (exp_le_exp.mpr (sub_le_sub_right he _))
    (exp_pos _).le hE.le


def timeCost (t : ℝ) := (24/(t/2)^4)*exp (2/t)

theorem energy_cost {t E : ℝ} (ht : 0<t) (hE : 0<E) :
    E^2 * exp (-(t*E) + 2*√E) ≤ timeCost t * E⁻¹^2 := by
  have he : -(t*E) + 2*√E ≤ -(t/2*E)+2/t := by
    rw [←sub_le_iff_le_add',le_div_iff₀ ht]
    have h0 : t^2*(√E)^2=t^2*E := by rw [sq_sqrt hE.le]
    nlinarith only [sq_nonneg (t*√E-2),h0]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (sq_nonneg E)).trans ?_
  rw [exp_add,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (heat_polynomial_bound (half_pos ht) hE)
    (exp_pos (2/t)).le).trans_eq (by unfold timeCost; ring)

theorem diagonal_uniform {t : ℝ} (ht : 0<t)
    (J : AngularCharge) (b : ChargedBasis J) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    (data b).heatKernel t r r ≤ timeCost t * exp (-|((J:ℤ):ℝ)|/(256*r^3)) := by
  let a := |((J:ℤ):ℝ)|/512/r^3
  let D := timeCost t*exp (-|((J:ℤ):ℝ)|/(256*r^3))
  have hD : 0 ≤ D := by unfold D timeCost; positivity
  have hb (i : b.index) :
      exp (-(t*b.energy i))*(b.u i r)^2 ≤ D*(b.energy i)⁻¹^2 := by
    let E := b.energy i
    have hE : 0<E := energy_pos b i
    calc
      _ ≤ exp (-(t*E))*(E*exp (√E-a))^2 := by
        rw [←sq_abs (b.u i r)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (agmon_charge J b i hr) 2)
          (exp_pos _).le
      _ = (E^2 * exp (-(t*E)+2*√E))*exp (-|((J:ℤ):ℝ)|/(256*r^3)) := by
        rw [mul_pow,←Real.exp_nat_mul,mul_left_comm,←exp_add,mul_assoc,←exp_add]
        congr 2
        dsimp [a]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (energy_cost ht hE) (exp_pos _).le).trans_eq
        (by dsimp [D,E]; ring)
  rw [charged_diagonal b ht hr]
  have hsum := (basis_square_trace J b).1.mul_left D
  have htrace : (∑' i, (b.energy i)⁻¹^2) ≤ 1 := by
    apply (basis_square_trace J b).2.trans
    have h1 := pow_le_pow_left₀ zero_le_one (integer_floor J) 2
    rw [sq_abs,one_pow] at h1
    linarith only [(div_le_one (zero_lt_one.trans_le h1)).mpr h1]
  have hs := Summable.of_nonneg_of_le (fun i => mul_nonneg (exp_pos _).le (sq_nonneg _)) hb hsum
  apply (hs.tsum_le_tsum hb hsum).trans
  rw [tsum_mul_left]
  exact mul_le_of_le_one_right hD htrace

end UV.ChargedSurvival
