import UV.ContinueOrderedTorusPhoton
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The smooth high/low carrier-frequency split for a measured temporal
gauge parameter, retaining both longitudinal spatial marks and open
endpoints. Estimates are made on the complete, nonharmonic torus. -/

noncomputable section
open Real MeasureTheory
open scoped ENNReal ContDiff

namespace UV.SectorPlane

structure GradedGaugeCutoff (v : ℝ) where
  theta : ℝ → ℝ
  smooth : ContDiff ℝ ∞ theta
  even : ∀ ν, theta (-ν) = theta ν
  range : ∀ ν, 0 ≤ theta ν ∧ theta ν ≤ 1
  low : ∀ ν, |ν| ≤ v → theta ν = 0
  high : ∀ ν, 2*v ≤ |ν| → theta ν = 1

/-- The cutoff exists at every positive splitting scale. -/
def gradedGaugeCutoff {v : ℝ} (hv : 0<v) : GradedGaugeCutoff v :=
  let f : ContDiffBump (0:ℝ) := ⟨v,2*v,hv,by linarith⟩
  { theta := fun ν => 1-f ν
    smooth := contDiff_const.sub f.contDiff
    even := fun ν => by rw [f.neg]
    range := fun ν => ⟨sub_nonneg.mpr f.le_one,sub_le_self _ f.nonneg⟩
    low := fun ν h => by rw [f.one_of_mem_closedBall (by simpa [Metric.mem_closedBall,Real.dist_eq,f] using h),sub_self]
    high := fun ν h => by rw [f.zero_of_le_dist (by simpa [Real.dist_eq,f] using h),sub_zero] }

/-- Temporal derivative of the primitive cancels precisely the high
piece. This includes zero carrier frequency and the transition region. -/
theorem GradedGaugeCutoff.primitive {v : ℝ} (c : GradedGaugeCutoff v) (hv : 0<v) (ν : ℝ) :
    ν*(c.theta ν/ν) = c.theta ν ∧ 1-ν*(c.theta ν/ν) = 1-c.theta ν := by
  have h : ν*(c.theta ν/ν)=c.theta ν := by
    by_cases hν : ν=0
    · subst ν; simp [c.low 0 (by simpa using hv.le)]
    · field_simp
  exact ⟨h,congrArg (1-·) h⟩

def GradedGaugeCutoff.scalarEnd {v : ℝ} (c : GradedGaugeCutoff v) (p ν : ℝ) : ℝ :=
  (1-c.theta ν)+(1+p)*|c.theta ν/ν|

theorem GradedGaugeCutoff.end_bound {v : ℝ} (c : GradedGaugeCutoff v) (hv : 0<v) {p : ℝ}
    (hp : 0≤p) (ν : ℝ) : 0 ≤ c.scalarEnd p ν ∧
    c.scalarEnd p ν ≤ ((1+2*v)+(1+v⁻¹))*(1+p)/(1+|ν|) := by
  have hlo : (1-c.theta ν)*(1+|ν|) ≤ 1+2*v := by
    by_cases h : 2*v ≤ |ν|
    · rw [c.high ν h,sub_self,zero_mul]; positivity
    · have h₁ := mul_le_mul_of_nonneg_right (sub_le_self 1 (c.range ν).1) (by positivity : 0 ≤ 1+|ν|)
      linarith
  have hhi : |c.theta ν/ν| *(1+|ν|) ≤ 1+v⁻¹ := by
    by_cases h : |ν| ≤ v
    · rw [c.low ν h,zero_div,abs_zero,zero_mul]; positivity
    have hx : 0 < |ν| := hv.trans (lt_of_not_ge h)
    rw [abs_div,abs_of_nonneg (c.range ν).1,div_mul_eq_mul_div,div_le_iff₀ hx]
    have hi := mul_le_mul_of_nonneg_left (lt_of_not_ge h).le (inv_nonneg.mpr hv.le)
    rw [inv_mul_cancel₀ hv.ne'] at hi
    have ht := mul_le_mul_of_nonneg_right (c.range ν).2 (by positivity : 0≤1+|ν|)
    linarith
  constructor
  · exact add_nonneg (sub_nonneg.mpr (c.range ν).2) (mul_nonneg (by positivity) (abs_nonneg _))
  rw [le_div_iff₀ (by positivity),scalarEnd,add_mul,mul_assoc]
  have ht := mul_le_mul_of_nonneg_left hhi (by positivity : 0≤1+p)
  nlinarith [mul_nonneg (show 0≤1+2*v by positivity) hp]

def GradedGaugeCutoff.coulomb {v : ℝ} (c : GradedGaugeCutoff v) (δ : Fin 3 → ℝ) (a : ℝ)
    (k : OrderedHopWinding) (ν : ℝ) : ℝ :=
  if k = 0 then 0 else
    (exp (-(a*‖orderedTorusMomentum δ k‖))*c.scalarEnd ‖orderedTorusMomentum δ k‖ ν)^2 / ‖orderedTorusMomentum δ k‖^2

private theorem graded_exp_absorption {r a : ℝ} (hr : 0<r) (ha : 2*r≤a) {p : ℝ}
    (hp : 0≤p) : exp (-(a*p))*(1+p) ≤ (1+r⁻¹)*exp (-(r*p)) := by
  have he := Real.add_one_le_exp (r*p)
  have h₁ : 1 ≤ exp (r*p) := Real.one_le_exp (by positivity)
  have hx : p ≤ r⁻¹ * exp (r*p) := by
    rw [le_inv_mul_iff₀ hr]
    linarith
  have hb : 1+p ≤ (1+r⁻¹)*exp (r*p) := by linarith
  have hh : exp (-(a*p)) ≤ exp (-((2*r)*p)) := exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right ha hp])
  apply (mul_le_mul hh hb (by positivity) (exp_nonneg _)).trans_eq
  rw [mul_left_comm,←exp_add]
  congr 2
  ring

theorem GradedGaugeCutoff.coulomb_domination {v r a : ℝ} (c : GradedGaugeCutoff v)
    (hv : 0<v) (hr : 0<r) (ha : 2*r≤a) (δ : Fin 3 → ℝ) (k : OrderedHopWinding) (ν : ℝ) :
    c.coulomb δ a k ν ≤ (((1+2*v)+(1+v⁻¹))*(1+r⁻¹))^2 * orderedTorusCoulomb δ r k ν := by
  by_cases hk : k=0
  · simp [hk,coulomb,orderedTorusCoulomb]
  let p := ‖orderedTorusMomentum δ k‖
  let L := (1+2*v)+(1+v⁻¹)
  let H := L*(1+r⁻¹)
  have hp : 0≤p := norm_nonneg _
  have he := c.end_bound hv hp ν
  have hh : exp (-(a*p))*c.scalarEnd p ν ≤ H*exp (-(r*p))/(1+|ν|) := by
    apply (mul_le_mul_of_nonneg_left he.2 (exp_nonneg _)).trans
    change _ ≤ _
    rw [mul_div_assoc',div_le_div_iff_of_pos_right (by positivity)]
    calc
      exp (-(a*p))*(L*(1+p)) = L*(exp (-(a*p))*(1+p)) := by ring
      _ ≤ L*((1+r⁻¹)*exp (-(r*p))) := mul_le_mul_of_nonneg_left (graded_exp_absorption hr ha hp) (by unfold L; positivity)
      _ = H*exp (-(r*p)) := by ring
  unfold coulomb orderedTorusCoulomb
  rw [if_neg hk,if_neg hk]
  change _ ≤ H^2 * (exp (-(2*r*p))/(p^2*(1+|ν|)^2))
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (exp_nonneg _) he.1) hh 2) (sq_nonneg p)).trans_eq
  rw [div_pow,mul_pow,←Real.exp_nat_mul]
  have harg : (2:ℝ)* -(r*p)= -(2*r*p) := by ring
  norm_num only [Nat.cast_ofNat]
  rw [harg]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Every scalar photon line coming from the completed temporal,
longitudinal and endpoint factors has finite chord mass and bounded
bridge values, for arbitrary positive readout and splitting scales. -/
theorem GradedGaugeCutoff.photon_costs {v a d : ℝ} (c : GradedGaugeCutoff v) (hv : 0<v)
    (ha : 0<a) (hd : 0<d) {δ : Fin 3 → ℝ} (hδ : ∀ i,d≤δ i) :
    (∑' k, ∫⁻ ν : ℝ, ENNReal.ofReal (c.coulomb δ a k ν)) < ⊤ ∧
      ∃ M : ℝ, ∀ k ν, c.coulomb δ a k ν ≤ M := by
  let r := min (a/2) 1
  have hr : 0<r := lt_min (half_pos ha) zero_lt_one
  have har : 2*r ≤ a := by linarith [min_le_left (a/2) (1:ℝ)]
  let K := (((1+2*v)+(1+v⁻¹))*(1+r⁻¹))^2
  have hK : 0≤K := sq_nonneg _
  have hle (k ν) := c.coulomb_domination hv hr har δ k ν
  obtain ⟨CT,CC,_,hC,hB⟩ := ordered_torus_integrated_chord_costs hd hδ
  constructor
  · have hline (k) : (∫⁻ ν : ℝ, ENNReal.ofReal (c.coulomb δ a k ν)) ≤
        ENNReal.ofReal K * ∫⁻ ν : ℝ, ENNReal.ofReal (orderedTorusCoulomb δ r k ν) := by
      rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono (fun ν => (ENNReal.ofReal_le_ofReal (hle k ν)).trans_eq (ENNReal.ofReal_mul hK))
    apply (ENNReal.tsum_le_tsum hline).trans_lt
    rw [ENNReal.tsum_mul_left]
    exact (mul_le_mul_left' (hB r hr (min_le_right _ _)).2 _).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top))
  · exact ⟨K*(d^2)⁻¹, fun k ν => (hle k ν).trans (mul_le_mul_of_nonneg_left (ordered_torus_bridge_bound hd hδ hr.le k ν).2 hK)⟩

end UV.SectorPlane
