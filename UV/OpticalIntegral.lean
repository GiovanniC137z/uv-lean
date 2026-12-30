import UV.OpticalMinimum

noncomputable section
open Real Set MeasureTheory
namespace UV.OpticalCollar
variable {b k l L : ℝ} {P Q D h v : ℝ → ℝ}


theorem integrated_compare {u w : ℝ → ℝ} {c : ℝ}
    (hp : ∀ r∈Ioo 0 b, 0<P r) (hc : 0<c) (hk : 0<k)
    (hh : ContinuousOn h (Icc 0 b))
    (dh : ∀ r∈Ioo 0 b, HasDerivAt h ((P r)⁻¹*v r) r)
    (iv : ∀ x y : ℝ,0<x → x<y → y<b → v y-v x ≤ ∫ r in x..y,c*k^2*h r)
    (hu : dominates P (fun _ => c) b k u w)
    (ha : 0≤h 0+u 0) (hz : 0≤h b+u b) :
    ∀ r∈Icc 0 b,0≤h r+u r := by
  apply integrated_min (fun r => (P r)⁻¹) (fun r => h r+u r) (fun r => v r+w r)
    (fun r hr => inv_pos.mpr (hp r hr)) (hh.add hu.1) ha hz
    (fun r hr => by rw [mul_add];exact (dh r hr).add (hu.2 r hr).1)
  intro x y hx hxy hy hn
  let F := fun r => c*k^2*h r
  let H := fun t => (∫ r in x..t,F r)+w t
  have cf : ContinuousOn F (Ioo 0 b) := continuousOn_const.mul (hh.mono Ioo_subset_Icc_self)
  have neg (t : ℝ) (ht : t∈Icc x y) : ∃ z : ℝ, z<0 ∧ HasDerivAt H z t := by
    have ht' : t∈Ioo 0 b := ⟨hx.trans_le ht.1,ht.2.trans_lt hy⟩
    have sub : uIcc x t ⊆ Ioo 0 b := by
      rw [uIcc_of_le ht.1]
      exact fun r hr => ⟨hx.trans_le hr.1,hr.2.trans_lt ht'.2⟩
    have d := intervalIntegral.integral_hasDerivAt_right (cf.mono sub).intervalIntegrable
      (cf.stronglyMeasurableAtFilter isOpen_Ioo t ht') (cf.continuousAt (isOpen_Ioo.mem_nhds ht'))
    obtain ⟨z,dz,hz'⟩ := (hu.2 t ht').2
    refine ⟨_,?_,d.add dz⟩
    unfold F
    linarith [mul_neg_of_pos_of_neg (mul_pos hc (sq_pos_of_pos hk)) (hn t ht)]
  have anti : StrictAntiOn H (Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x y)
    · intro t ht
      obtain ⟨_,_,d⟩ := neg t ht
      exact d.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_,nn,d⟩ := neg t (interior_subset ht)
      rwa [d.deriv]
  have e := anti ⟨le_rfl,hxy.le⟩ ⟨hxy.le,le_rfl⟩ hxy
  simp only [H,F,intervalIntegral.integral_same,zero_add] at e
  linarith [iv x y hx hxy hy]

end UV.OpticalCollar
