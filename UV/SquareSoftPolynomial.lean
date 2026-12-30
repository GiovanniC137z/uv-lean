import UV.ContinueHeatMaxwellQuotient

/-! Leading radial moment and its unsigned majorant in the physical heat-link coefficient. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.SquareMaxwell
open UV.HeatMaxwell
variable {a m x u : ℝ}



def mon (n : ℕ) (u : ℝ) := u^n * exp (-4*u)
def poly (b u : ℝ) := 2*mon 4 u + b*mon 3 u + 2*mon 2 u + 2*mon 1 u

theorem mon_integral (n : ℕ) :
    IntegrableOn (mon n) (Ioi 0) ∧ (∫ u in Ioi 0, mon n u)=(4^(n+1):ℝ)⁻¹*n.factorial := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p:=1) (q:=(n:ℝ)) (b:=4) one_pos
    (by have hn := Nat.cast_nonneg (α:=ℝ) n; linarith) (by norm_num)
  simp only [div_one,mul_one,rpow_one,rpow_natCast,Gamma_nat_eq_factorial] at h
  refine ⟨?_,?_⟩
  · simpa only [mon,rpow_natCast,rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p:=1) (s:=(n:ℝ)) (b:=4) (by linarith only [Nat.cast_nonneg (α:=ℝ) n]) le_rfl (by norm_num)
  unfold mon
  rw [h,← Nat.cast_succ,rpow_neg (by norm_num),rpow_natCast]

theorem poly_integral (b : ℝ) : IntegrableOn (poly b) (Ioi 0) ∧
    (∫ u in Ioi 0,poly b u)=(30 + 3*b)/128 := by
  have h1 := (mon_integral 1).1.const_mul 2
  have h2 := (mon_integral 2).1.const_mul 2
  have h3 := (mon_integral 3).1.const_mul b
  have h4 := (mon_integral 4).1.const_mul 2
  refine ⟨((h4.add h3).add h2).add h1,?_⟩
  have h43 : IntegrableOn (fun u => 2*mon 4 u+b*mon 3 u) (Ioi 0) := h4.add h3
  have h432 : IntegrableOn (fun u => 2*mon 4 u+b*mon 3 u+2*mon 2 u) (Ioi 0) := h43.add h2
  unfold poly
  rw [integral_add h432 h1,integral_add h43 h2,integral_add h4 h3]
  simp_rw [integral_const_mul]
  rw [(mon_integral 4).2,(mon_integral 3).2,(mon_integral 2).2,(mon_integral 1).2]
  norm_num [Nat.factorial]
  ring

theorem unsigned (hu : 0<u) : |poly (-7) u|≤poly 7 u := by
  have hm (n : ℕ) : 0≤mon n u := by unfold mon; positivity
  unfold poly
  rw [abs_le]
  constructor <;> linarith [hm 4,hm 3,hm 2,hm 1]

theorem factor (x : ℝ) (hu : 0<u) :
    heatRadialIntegrand x u=poly (-7) u/(x+heatRadius u)^2 := by
  have he : exp (-4*u)=exp (-2*u)^2 := by rw [sq,←exp_add];ring_nf
  have hh : (heatRadius u)^2*signPolynomial u=poly (-7) u*u := by
    unfold heatRadius signPolynomial poly mon
    rw [he]
    ring
  rw [heatRadialIntegrand,div_pow,div_mul_eq_mul_div,hh]
  generalize (x+heatRadius u)^2 = d
  rw [mul_comm _ u,mul_div_assoc,mul_div_cancel_left₀ _ hu.ne']

theorem radius_half (u : ℝ) : 2*heatRadius u≤1 := by
  rw [heatRadius,neg_mul,exp_neg,←mul_assoc,←div_eq_mul_inv,div_le_one (exp_pos _)]
  linarith [add_one_le_exp (2*u)]

end UV.SquareMaxwell
