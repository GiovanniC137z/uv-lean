import UV.DiracCrossedMark
import UV.ContinueFiveBallSharp

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

open DiracTransfer

def oldBracket (m D h : ℝ) :=
  (4*m^2/(3*D^3)+m^4/(3*D^4))*h^2 - 2*m^4/(3*D^4)*h
def repair (m D w : ℝ) := (1-w)/D + m^2*((1-w)/D)^2
def newBracket (m D h w : ℝ) :=
  m^4/(3*D^4)*((h-1)^2-1) + 4/3*h^2*(w/D^2+m^2*(2*w-w^2)/D^3)

/-- The coefficient −16 times 1/12 comes from the scalar two-mark trace. -/
theorem replacement (m D h w : ℝ) :
    oldBracket m D h - 16*h^2/(12*D)*(repair m D w - 1/D) = newBracket m D h w := by
  unfold oldBracket repair newBracket
  ring

theorem inv_int (n : ℕ) (hn : 2 ≤ n) :
    IntegrableOn (fun y : ℝ => (y^n)⁻¹) (Ioi 1) ∧
    (∫ y : ℝ in Ioi 1, (y^n)⁻¹) = 1/((n:ℝ)-1) := by
  have h : -(n:ℝ) < -1 := by exact_mod_cast (show -(n:ℤ) < -1 by omega)
  have eq : (fun y : ℝ => y^(-(n:ℝ))) =ᵐ[volume.restrict (Ioi 1)] (fun y => (y^n)⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.rpow_neg (by linarith [mem_Ioi.mp hy]),Real.rpow_natCast]
  refine ⟨(integrableOn_Ioi_rpow_of_lt h zero_lt_one).integrable.congr eq,?_⟩
  rw [← integral_congr_ae eq,integral_Ioi_rpow_of_lt h zero_lt_one,one_rpow,
    show -(n:ℝ)+1 = -(n-1:ℝ) by ring,neg_div_neg_eq]

def radialWeight (n : ℕ) (y : ℝ) := (y-1)/y^n

theorem radial_int (n : ℕ) (hn : 2 ≤ n) :
    IntegrableOn (radialWeight (n+1)) (Ioi 1) ∧
    (∫ y in Ioi (1:ℝ), radialWeight (n+1) y) = 1/((n:ℝ)-1)-1/n := by
  obtain ⟨hi,he⟩ := inv_int n hn
  obtain ⟨hi',he'⟩ := inv_int (n+1) (by omega)
  have h (y : ℝ) : radialWeight (n+1) y = (y^n)⁻¹ - (y^(n+1))⁻¹ := by
    by_cases hy : y=0
    · have hn' : n ≠ 0 := by omega
      simp [hy,radialWeight,zero_pow hn']
    unfold radialWeight
    rw [pow_succ]
    field_simp
  simp_rw [funext h]
  exact ⟨hi.sub hi',by rw [integral_sub hi hi',he,he']; push_cast; ring⟩

theorem bubble_mass :
    IntegrableOn (fun y => (y-1)*(4/(3*y^3)+1/(3*y^4))) (Ioi (1:ℝ)) ∧
    (∫ y in Ioi (1:ℝ), (y-1)*(4/(3*y^3)+1/(3*y^4))) = 13/18 := by
  obtain ⟨ha,ha'⟩ := radial_int 2 le_rfl
  obtain ⟨hb,hb'⟩ := radial_int 3 (by decide)
  have he : (fun y : ℝ => (y-1)*(4/(3*y^3)+1/(3*y^4))) =
      fun y => (4/3)*radialWeight (2+1) y + (1/3)*radialWeight (3+1) y := by funext y; unfold radialWeight; ring
  rw [he]
  exact ⟨(ha.integrable.const_mul _).add (hb.integrable.const_mul _),by
    rw [integral_add (ha.integrable.const_mul _) (hb.integrable.const_mul _),
      integral_const_mul,integral_const_mul,ha',hb']; norm_num⟩

def W248 (y : ℝ) := ballMark y ^ 2
def rest (y : ℝ) :=
  (y-1)*(W248 y/y^2+(2*W248 y-W248 y^2)/y^3)

@[fun_prop] theorem mark_cont : Continuous ballMark := by
  have h : Continuous fun y : ℝ => EuclideanSpace.single (0:Fin 248) y := by
    have e : (fun y : ℝ => EuclideanSpace.single (0:Fin 248) y) =
        fun y => y • EuclideanSpace.single (0:Fin 248) (1:ℝ) := by
      ext y i; simp [EuclideanSpace.single_apply]
    rw [e];fun_prop
  exact Complex.continuous_re.comp (normal_shell_characteristic_continuous.comp h)

theorem mark_range (y : ℝ) : |ballMark y| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (normal_shell_characteristic_le_one _)

theorem rest_int : IntegrableOn rest (Ioi 1) := by
  obtain ⟨C,hC,h⟩ := normal_shell_characteristic_decay (Fin 248) (by simp)
  apply ((radial_int 2 le_rfl).1.integrable.const_mul (C+2)).mono'
    (by apply Measurable.aestronglyMeasurable; unfold rest W248; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy' : 1 < y := hy
  have hp : 0 < y := by linarith
  have h0 : 0 ≤ W248 y := sq_nonneg _
  have h1 : W248 y ≤ |ballMark y| := by
    rw [W248,←sq_abs,sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (mark_range _)
  have h2 := h1.trans (mark_range y)
  have h3 := h (EuclideanSpace.single (0:Fin 248) y)
  rw [EuclideanSpace.norm_single,Real.norm_of_nonneg hp.le] at h3
  have hw : W248 y ≤ C/y := h1.trans ((Complex.abs_re_le_norm _).trans
    (h3.trans (div_le_div_of_nonneg_left hC.le hp (by nlinarith))))
  have hq : 0 ≤ 2*W248 y-W248 y^2 := by nlinarith
  have hy1 := sub_pos.mpr hy'
  unfold rest radialWeight
  rw [Real.norm_of_nonneg (by positivity)]
  apply le_trans (b:=(y-1)*(C/y/y^2+2/y^3))
  · have : 2*W248 y-W248 y^2 ≤ 2 := by nlinarith
    gcongr
  exact le_of_eq (by ring)


def reduced (z y : ℝ) :=
  (((z-1)^2-1)/3)*radialWeight 4 y + (4/3*z^2)*rest y

theorem scale_contact {m : ℝ} (hm : 0 < m) (h : ℝ → ℝ) :
    (∫ x in Ioi (0:ℝ), x*newBracket m (x+m^2) (h x) (W248 ((x+m^2)/m^2))) =
      ∫ y in Ioi (1:ℝ), reduced (h (m^2*(y-1))) y := by
  let g (x) := x*newBracket m (x+m^2) (h x) (W248 ((x+m^2)/m^2))
  have h1 := integral_comp_mul_left_Ioi g 0 (sq_pos_of_pos hm)
  rw [mul_zero,smul_eq_mul] at h1
  have sh : (fun y : ℝ => (Ioi (0:ℝ)).indicator (fun t => g (m^2*t)) (y-1)) =
      (Ioi (1:ℝ)).indicator (fun y => g (m^2*(y-1))) := by
    funext y
    simp [indicator]
  change (∫ x in Ioi (0:ℝ), g x) = _
  rw [←mul_inv_cancel_left₀ (sq_pos_of_pos hm).ne' (∫ x in Ioi (0:ℝ),g x),←h1,
    ←integral_indicator measurableSet_Ioi,← integral_sub_right_eq_self _ 1,sh,
    integral_indicator measurableSet_Ioi,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hp : 0 < y := zero_lt_one.trans hy
  unfold g newBracket reduced rest radialWeight
  rw [show m^2*(y-1)+m^2=m^2*y by ring,mul_div_cancel_left₀ _ (sq_pos_of_pos hm).ne']
  field_simp

theorem reduced_limit (h : ℝ → ℝ → ℝ) (hm : ∀ q, Measurable (h q))
    (hb : ∀ q y, |h q y| ≤ 1) (hl : ∀ y, Tendsto (fun q => h q y) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun q => ∫ y in Ioi (1:ℝ), reduced (h q y) y) (𝓝[>] 0)
      (𝓝 (-1/18 + 4/3 * ∫ y in Ioi (1:ℝ), rest y)) := by
  have hi : IntegrableOn (radialWeight 4) (Ioi 1) := (radial_int 3 (by decide)).1
  have H : Tendsto (fun q => ∫ y in Ioi (1:ℝ), reduced (h q y) y) (𝓝[>] 0)
      (𝓝 (∫ y in Ioi (1:ℝ), reduced 1 y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => ‖radialWeight 4 y‖ + 2*‖rest y‖) ?_ ?_
      (hi.integrable.norm.add (rest_int.integrable.norm.const_mul _)) ?_
    · exact .of_forall fun q => by
        apply Measurable.aestronglyMeasurable; unfold reduced rest radialWeight W248; fun_prop
    · apply Eventually.of_forall
      intro q
      apply ae_of_all
      intro y
      obtain ⟨ha,hc⟩ := abs_le.mp (hb q y)
      have h1 : ‖((h q y-1)^2-1)/3‖ ≤ 1 := by
        rw [Real.norm_eq_abs,abs_le]
        constructor <;> nlinarith [sq_nonneg (h q y-1)]
      have h2 : ‖4/3*(h q y)^2‖ ≤ 2 := by
        rw [Real.norm_of_nonneg (by positivity)]
        nlinarith
      unfold reduced
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) h1)
        (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    exact ae_of_all _ fun y => (show Continuous (fun z => reduced z y) by
      unfold reduced; fun_prop).continuousAt.tendsto.comp (hl y)
  have he : (∫ y in Ioi (1:ℝ), reduced 1 y) = -1/18 + 4/3 * ∫ y in Ioi (1:ℝ), rest y := by
    unfold reduced
    rw [integral_add (hi.integrable.const_mul _) (rest_int.integrable.const_mul _),
      integral_const_mul,integral_const_mul,(radial_int 3 (by decide)).2]
    norm_num
  rw [he] at H
  exact H

def mark (L m q x : ℝ) :=
  ballMark (L * √(q^2 * (1+q^2/(4*m^2)+((x+q^2/4+m^2)/m^2)^2)))

theorem contact_constant (L : ℝ) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun q => ∫ x in Ioi (0:ℝ), x*newBracket m (x+m^2)
      (mark L m q x) (W248 ((x+m^2)/m^2))) (𝓝[>] 0)
      (𝓝 (-1/18 + 4/3 * ∫ y in Ioi (1:ℝ), rest y)) := by
  simp_rw [scale_contact hm]
  apply reduced_limit (fun q y => mark L m q (m^2*(y-1)))
    (by intro q; unfold mark; fun_prop) (fun _ _ => mark_range _)
  intro y
  have hc : Continuous (fun q => mark L m q (m^2*(y-1))) := by unfold mark; fun_prop
  simpa [mark,ballMark_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))

theorem combination (e : ℝ) :
    e^2/(16*π^2)*(13/18 + -1/9) = 11*e^2/(288*π^2) := by ring

end UV.PairPlane
