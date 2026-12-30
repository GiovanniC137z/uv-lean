import UV.ChargedShortOperator
import UV.ExpandedRadialOperatorBumpEnergy

/-! The power of a shrinking interval is sharp for the same complex
operator, by Jensen on a normalized smooth bump approaching the tip. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
namespace UV.ChargedSurvival

open UV.AdvanceCollarResonanceBump
open private UV.CollarEigenmode.local_pairing from UV.ContinueCollarBumpOperator

variable {J : AngularCharge} (b : ChargedBasis J) {p t h : ℝ}
    {A : ComplexRadialL2 →L[ℂ] ComplexRadialL2}

theorem bump_floor (hp : 0<p) (ht : 0<t) (ha : Acts b p t A)
    (hh : 0<h) (h₂ : 2*h≤1) :
    (2*h)^(-p) * exp (-t*dirichletEnergy (3*angularScale J) (resonanceBump h)) ≤ ‖A‖ := by
  let v := radialBump h
  have hv : ‖v‖=1 := radialBump_norm hh h₂
  have hsum := actual_radialBump_spectral_energy (angularScale_pos J) b.basis
    (fun i => (b.energy i)⁻¹) b.eigen hh h₂
  simp only [inv_inv] at hsum
  have hact (i : b.index) : (complexRadialBasis b.basis).repr (flow b t v) i =
      (exp (-t*b.energy i):ℂ)*(complexRadialBasis b.basis).repr v i := by
    rw [flow,complexRadialHeat_repr,inv_inv,heatCoefficient_of_nonneg _ ht.le,neg_mul]
  have hspec := mode_heat_jensen (complexRadialBasis b.basis) (flow b t) b.energy ht.le
    (fun i => (energy_pos b i).le) v hv hact hsum.summable
  rw [hsum.tsum_eq] at hspec
  have hs : 0<(2*h)^(-p) := by positivity
  have hb := UV.CollarEigenmode.local_pairing (S:=Icc h (2*h)) measurableSet_Icc v
    (flow b t v) (A v) (z:=((2*h)^(-p))^2)
    (by filter_upwards [radialBump_coe h] with r hr
        intro hn
        rw [show v r=(resonanceBump h r : ℂ) from hr,
          resonance_bump_zero_off_support hh (fun h' => hn (Ioo_subset_Icc_self h'))]
        simp)
    (by filter_upwards [ha v] with r hr
        intro hx
        have hpos := hh.trans_le hx.1
        rw [hr,norm_mul,weight_norm p hpos,sqrt_sq hs.le]
        exact mul_le_mul_of_nonneg_right
          (rpow_le_rpow_of_nonpos hpos hx.2 (neg_nonpos.mpr hp.le)) (norm_nonneg _))
  rw [hv,one_mul,sqrt_sq hs.le] at hb
  exact (mul_le_mul_of_nonneg_left hspec hs.le).trans (hb.trans (by simpa [hv] using A.le_opNorm v))


theorem short_sharp (hp : 0<p) :
    ∃ c : ℝ, 0<c ∧ ∀ t : ℝ, 0<t → t*((J:ℤ):ℝ)^2 ≤ 1/256 →
      ∀ A, Acts b p t A → c * (t*((J:ℤ):ℝ)^2)^(-p/8) ≤ ‖A‖ := by
  let j := ((J:ℤ):ℝ)
  have hj : 0<j^2 := sq_pos_of_ne_zero (by unfold j;exact_mod_cast J.property)
  obtain ⟨C,_,hb⟩ := dirichlet_bump_energy (3*angularScale J)
  refine ⟨2^(-p)*exp (-(C/j^2)),by positivity,?_⟩
  intro t ht hsmall A ha
  let h := (t*j^2)^(1/8:ℝ)
  have hh : 0<h := rpow_pos_of_pos (mul_pos ht hj) _
  have h8 : h^8 = t*j^2 := by
    unfold h
    rw [←Real.rpow_mul_natCast (mul_pos ht hj).le]
    norm_num
  have h2 : 2*h≤1 := by
    by_contra! hbad
    have he := pow_lt_pow_left₀ hbad zero_le_one (show (8:ℕ)≠0 by decide)
    rw [mul_pow,h8] at he
    change t*j^2 ≤ _ at hsmall
    linarith only [he,hsmall]
  have hE := mul_le_mul_of_nonneg_left (hb h hh h2).2 ht.le
  rw [h8,show t*(C/(t*j^2))=C/j^2 by field_simp] at hE
  apply le_trans _ (bump_floor b hp ht ha hh h2)
  rw [mul_rpow (by norm_num : (0:ℝ)≤2) hh.le,neg_mul]
  have he : h^(-p)=(t*j^2)^(-p/8) := by
    unfold h
    rw [←Real.rpow_mul (mul_pos ht hj).le]
    congr 1; ring
  rw [he,mul_right_comm]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hE)) (by positivity)

theorem weighted_heat (hp : 0<p) :
    0<cost p ∧ ∃ c : ℝ, 0<c ∧ ∀ t : ℝ, 0<t →
      ∃ A, Acts b p t A ∧ ‖A‖ ≤ cost p * scales p J t ∧
        (t*((J:ℤ):ℝ)^2 ≤ 1/256 → c * (t*((J:ℤ):ℝ)^2)^(-p/8) ≤ ‖A‖) := by
  obtain ⟨c,hc,hl⟩ := short_sharp b hp
  refine ⟨cost_pos hp,c,hc,?_⟩
  intro t ht
  obtain ⟨A,ha,_⟩ := short_exists b hp ht
  exact ⟨A,ha,short_bound b hp ht ha,fun he => hl t ht he A ha⟩

end UV.ChargedSurvival
