import UV.RelativeOrbitBoxes
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology Classical
namespace UV.SectorPlane.RelativeOrbit
variable {ι : Type} [Fintype ι] (q : ι → P)

theorem sections (r : ℕ) :
    ∃ S : ℕ → Finset P, (∀ j, 0 < (S j).card) ∧
      ∀ l : List ι, l.length ≤ r →
      Tendsto (fun j => ((hits q (S j) l : ℝ) / (S j).card)) atTop (𝓝 1) := by
  let z := fun j : ℕ => 1 + ((j:ℝ)+1)⁻¹
  have hz (j) : 1 < z j := by unfold z; exact lt_add_of_pos_right _ (by positivity)
  choose n hn using fun j => slow_step q r (hz j)
  refine ⟨fun j => box q (n j+r),fun j => box_pos q _,fun l hl => ?_⟩
  have ht : Tendsto z atTop (𝓝 1) := by
    simpa [z] using (tendsto_const_nhds (x:=(1:ℝ))).add
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R:=ℝ))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun j => (z j)⁻¹) atTop (𝓝 1) by simpa using ht.inv₀ one_ne_zero)
    tendsto_const_nhds ?_ ?_
  · intro j
    have hp : 0 < ((box q (n j+r)).card : ℝ) := by exact_mod_cast box_pos q _
    rw [le_div_iff₀ hp,inv_mul_le_iff₀ (zero_lt_one.trans (hz j))]
    exact (hn j).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast
      (hits_bounds q (n j) r l hl).1) (zero_lt_one.trans (hz j)).le)
  · intro j
    have hp : 0 < ((box q (n j+r)).card : ℝ) := by exact_mod_cast box_pos q _
    rw [div_le_iff₀ hp,one_mul]
    exact_mod_cast (hits_bounds q (n j) r l hl).2

omit [Fintype ι] in
theorem density (F G : ι → P → B) (l : List ι) (S : ℕ → Finset P)
    (hS : Tendsto (fun j => (hits q (S j) l : ℝ) / (S j).card) atTop (𝓝 1))
    (hi : Integrable (fun x => (walk q F l x).trace - (walk q G l x).trace)) :
    let W := fun x => (walk q F l x).trace - (walk q G l x).trace
    let A := fun j x => (flatten (S j) (path q F (S j) x l)).trace -
      (flatten (S j) (path q G (S j) x l)).trace
    (∀ j, Integrable (A j)) ∧
    Tendsto (fun j => (∫ x, A j x) / ((S j).card:ℂ)) atTop
      (𝓝 (if shift q l = 0 then ∫ x, W x else 0)) := by
  intro W A
  have he (j x) : A j x =
      ∑ a : S j, if stays q (S j) l a then
        (if shift q l = 0 then W (x+a) else 0) else 0 := by
    simp only [A,path_trace,←sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    by_cases h : stays q (S j) l a <;> by_cases h' : shift q l = 0 <;> simp [W,h,h']
  have tr (a : P) : MeasurePreserving (fun x => x+a) volume volume :=
    (measurePreserving_add_right (volume : Measure ℝ) a.1).prod
      (measurePreserving_add_right (volume : Measure Spatial) a.2)
  have hj (a : P) : Integrable (fun x => W (x+a)) :=
    (tr a).integrable_comp_of_integrable hi
  have hterm (j) (a : S j) : Integrable (fun x =>
      if stays q (S j) l a then (if shift q l = 0 then W (x+a) else 0) else 0) := by
    split_ifs <;> first | exact hj a | exact integrable_zero _ _ _
  constructor
  · intro j
    rw [show A j = _ from funext (he j)]
    exact integrable_finset_sum _ (fun a _ => hterm j a)
  · let C := if shift q l = 0 then ∫ x, W x else 0
    have heq (j) : (∫ x, A j x) = (hits q (S j) l:ℂ)*C := by
      simp_rw [he]
      rw [integral_finset_sum _ (fun a _ => hterm j a)]
      have hw (a : P) : (∫ x, W (x+a)) = ∫ x, W x :=
        (tr a).integral_comp (Homeomorph.addRight a).measurableEmbedding _
      calc
        _ = ∑ a : S j, if stays q (S j) l a then C else 0 := by
          apply sum_congr rfl
          intro a _
          by_cases h : stays q (S j) l a <;> by_cases h' : shift q l = 0 <;> simp [C,h,h',hw]
        _ = _ := by rw [←sum_filter,sum_const,nsmul_eq_mul]; rfl
    simp_rw [heq,mul_div_right_comm]
    simpa [C] using ((Complex.continuous_ofReal.continuousAt.tendsto.comp hS).mul_const C)
end UV.SectorPlane.RelativeOrbit
