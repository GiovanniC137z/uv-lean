import UV.DurationBoxMass

/-! Distribute a strict power budget in proportion to the duration exponents. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology
namespace UV.DurationCorner

variable {n : ℕ}

theorem model_product {β γ u : Fin (n+1) → ℝ} (hγ : ∀ i,0≤γ i)
    (hu : ∀ i,0<u i) :
    model β (∑ i,γ i) u ≤ power (fun i => β i-γ i) u := by
  have ht := Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
  rw [model,power,power,←Finset.sum_neg_distrib,rpow_sum_of_pos ht,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => rpow_nonneg ht.le _),←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro i hi
  rw [←ENNReal.ofReal_mul (rpow_nonneg ht.le _)]
  apply ENNReal.ofReal_le_ofReal
  rw [show β i-γ i-1= -γ i+(β i-1) by ring,rpow_add (hu i)]
  apply mul_le_mul_of_nonneg_right _ (rpow_nonneg (hu i).le _)
  exact rpow_le_rpow_of_nonpos (hu i) (Finset.single_le_sum (fun j _ => (hu j).le) hi)
    (neg_nonpos.mpr (hγ i))

theorem model_sufficient {β : Fin (n+1) → ℝ} (hβ : ∀ i,0<β i)
    {b d : ℝ} (hd : 0<d) (hb : 0≤b) (hb' : b < ∑ i,β i) :
    (∫⁻ u in box n d,model β b u)<⊤ := by
  let γ (i) := b/(∑ i,β i)*β i
  have hs := Finset.sum_pos (fun i _ => hβ i) Finset.univ_nonempty
  have hγ : ∀ i,0≤γ i := fun i => mul_nonneg (div_nonneg hb hs.le) (hβ i).le
  have he : ∑ i,γ i = b := by
    unfold γ
    rw [←Finset.mul_sum,div_mul_cancel₀ _ hs.ne']
  have hg : ∀ i,0<β i-γ i := fun i => sub_pos.mpr
    (mul_lt_of_lt_one_left (hβ i) ((div_lt_one hs).mpr hb'))
  rw [←he]
  have hle : (∫⁻ u in box n d,model β (∑ i,γ i) u) ≤
      ∫⁻ u in box n d,power (fun i => β i-γ i) u :=
    setLIntegral_mono' (box_meas _ _) (fun u hu => model_product hγ fun i => (mem_box.mp hu i).1)
  rw [power_mass hd hg] at hle
  exact hle.trans_lt ENNReal.ofReal_lt_top

end UV.DurationCorner
