import UV.ThermalDuhamelRemainder

/-! Bounded heat regularization of an insertion controlled by the shifted
square-root energy graph norm on a complete spectral Hilbert space. -/
noncomputable section
namespace UV.ThermalPair.Duhamel
open Real Set
open scoped ComplexInnerProductSpace ENNReal
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem multiplier_bound {t β e B : ℝ} (ht : 0<t) (hb : t≤β) (hB : 0≤B) (he : 0≤e+B) :
    exp (-t*e)*sqrt (1+(e+B)) ≤ exp (β*B)*(1+(sqrt t)⁻¹) := by
  let s := e+B
  have hs : 0≤s := he
  have rt (x : ℝ) (hx : 0≤x) : sqrt x ≤ exp x := by
    exact (show sqrt x≤x+1 by nlinarith [sq_nonneg (sqrt x-1),sq_sqrt hx,sqrt_nonneg x]).trans
      (add_one_le_exp x)
  have sm : exp (-t*s)*sqrt s ≤ (sqrt t)⁻¹ := by
    rw [←one_div,le_div_iff₀ (sqrt_pos.mpr ht)]
    have h : sqrt t*sqrt s ≤ exp (t*s) := by rw [←sqrt_mul ht.le]; exact rt _ (mul_nonneg ht.le hs)
    have h' := mul_le_mul_of_nonneg_left h (exp_pos (-t*s)).le
    rw [←exp_add,show -t*s+t*s=0 by ring,exp_zero] at h'
    nlinarith only [h']
  have se : sqrt (1+s) ≤ 1+sqrt s := by
    nlinarith only [sq_sqrt (by linarith : 0≤1+s),sq_sqrt hs,sqrt_nonneg s,sqrt_nonneg (1+s)]
  have sil : exp (-t*s)*sqrt (1+s) ≤ 1+(sqrt t)⁻¹ := by
    apply (mul_le_mul_of_nonneg_left se (exp_pos _).le).trans
    rw [mul_add,mul_one]
    exact add_le_add (exp_le_one_iff.mpr (by nlinarith [mul_nonneg ht.le hs])) sm
  calc
    _ = exp (t*B)*(exp (-t*s)*sqrt (1+s)) := by rw [←mul_assoc,←exp_add]; dsimp [s]; congr 2; ring
    _ ≤ _ := mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb hB)) sil
      (mul_nonneg (exp_pos _).le (sqrt_nonneg _)) (exp_pos _).le

private theorem coeff_bound (D : ℝ) (_hD : 0≤D) (c : ι → ℝ) (hc : ∀ i, |c i| ≤ D)
    (x : lp (fun _ : ι => ℂ) 2) (S : Finset ι) :
    ∑ i ∈ S, ‖(c i:ℂ)*x i‖^2 ≤ (D*‖x‖)^2 := by
  have hsum (i) : ‖(c i:ℂ)*x i‖^2 ≤ D^2*‖x i‖^2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hc _) 2) (sq_nonneg _)
  apply (Finset.sum_le_sum (fun i _ => hsum i)).trans
  rw [←Finset.mul_sum,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [ENNReal.toReal_ofNat,rpow_two] using
    lp.sum_rpow_le_norm_rpow (by norm_num : 0<(2:ℝ≥0∞).toReal) x S

private def diagMap (D : ℝ) (hD : 0≤D) (c : ι → ℝ) (hc : ∀ i, |c i| ≤ D) :
    Op (lp (fun _ : ι => ℂ) 2) := by
  let T (x : lp (fun _ : ι => ℂ) 2) : lp (fun _ : ι => ℂ) 2 :=
    ⟨fun i => (c i:ℂ)*x i,memℓp_gen' (C := (D*‖x‖)^2) (fun S => by
      simpa only [ENNReal.toReal_ofNat,rpow_two] using coeff_bound D hD c hc x S)⟩
  let L : lp (fun _ : ι => ℂ) 2 →ₗ[ℂ] lp (fun _ : ι => ℂ) 2 :=
    { toFun := T
      map_add' := fun x y => lp.ext (funext fun i => mul_add _ _ _)
      map_smul' := fun z x => lp.ext (funext fun i => by
        change _*(z*x i)=z*(_*x i); ring) }
  exact L.mkContinuous D (fun x => lp.norm_le_of_forall_sum_le
    (by norm_num : 0<(2:ℝ≥0∞).toReal) (mul_nonneg hD (norm_nonneg _)) (fun S => by
      simpa only [ENNReal.toReal_ofNat,rpow_two] using coeff_bound D hD c hc x S))

/-- If K realizes W(1+H+B)⁻¹ᐟ², the heat-regularized insertion exists as a
bounded operator with the manuscript's inverse-square-root short-time
cost. The column identity specifies it on the complete spectral basis. -/
theorem graph_heat_extension (b : HilbertBasis ι ℂ H) (K : Op H) (E : ι → ℝ)
    {t β B : ℝ} (ht : 0<t) (hb : t≤β) (hB : 0≤B) (hE : ∀ i, 0≤E i+B) :
    ∃ T : Op H, (∀ i, T (b i) = (exp (-t*E i)*sqrt (1+(E i+B)):ℝ) • K (b i)) ∧
      ‖T‖ ≤ ‖K‖*exp (β*B)*(1+(sqrt t)⁻¹) := by
  let c := fun i => exp (-t*E i)*sqrt (1+(E i+B))
  let D := exp (β*B)*(1+(sqrt t)⁻¹)
  have hp : 0≤D := by dsimp [D]; positivity
  have hc (i) : |c i|≤D := by
    rw [abs_of_nonneg (show 0≤c i from mul_nonneg (exp_pos _).le (sqrt_nonneg _))]
    exact multiplier_bound ht hb hB (hE i)
  let A := diagMap D hp c hc
  let T := K.comp (b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (A.comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap))
  refine ⟨T,?_,?_⟩
  · intro i
    classical
    have ev : A (b.repr (b i)) = (c i:ℂ) • b.repr (b i) := by
      apply lp.ext; funext j
      change (c j:ℂ)*b.repr (b i) j=(c i:ℂ)*b.repr (b i) j
      rw [b.repr_self]
      by_cases he : j=i
      · subst j; rfl
      · rw [lp.single_apply_ne _ _ _ he]; simp
    change K (b.repr.symm (A (b.repr (b i))))=_
    rw [ev,b.repr.symm.map_smul,b.repr.symm_apply_apply,K.map_smul]
    exact Complex.coe_smul _ _
  · have normA : ‖A‖≤D := by
      apply A.opNorm_le_bound hp
      intro x
      apply lp.norm_le_of_forall_sum_le (by norm_num : 0<(2:ℝ≥0∞).toReal)
        (mul_nonneg hp (norm_nonneg _))
      intro S
      simpa only [ENNReal.toReal_ofNat,rpow_two] using coeff_bound D hp c hc x S
    apply T.opNorm_le_bound (by positivity)
    intro x
    change ‖K (b.repr.symm (A (b.repr x)))‖≤_
    have h := K.le_opNorm (b.repr.symm (A (b.repr x)))
    rw [b.repr.symm.norm_map] at h
    apply h.trans
    have hx := (A.le_opNorm (b.repr x)).trans (mul_le_mul_of_nonneg_right normA (norm_nonneg _))
    rw [b.repr.norm_map] at hx
    exact (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq (by dsimp [D]; ring)

end UV.ThermalPair.Duhamel
