import UV.OpticalPreparedVolume

/-! The finite occupation initial value problem determines the actual
vacuum coefficient uniquely. No endpoint differentiability is required. -/
noncomputable section
namespace UV.OpticalPairVolume.Tensor
open Real Set UV.SectorPlane

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m T : ℝ}

private def size (x : (ι → Occupation) → ℝ) := ∑ z, x z ^ 2

private theorem le_size (x : (ι → Occupation) → ℝ) (z : ι → Occupation) :
    x z^2 ≤ size x := Finset.single_le_sum (f:=fun w => x w^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ z)

private theorem local_bound (hm : 0<m) {b : ℝ} (hb : 0≤b) (x : (ι → Occupation) → ℝ)
    (z : ι → Occupation) (i : ι) :
    2*x z*localRate m b (fun o => x (Function.update z i o)) (z i) ≤ 2*b*size x := by
  have hop (o) : 2*x z*(b*x (Function.update z i o)) ≤ 2*b*size x := by
    have h : 2*x z*x (Function.update z i o) ≤ 2*size x := by
      nlinarith [le_size x z,le_size x (Function.update z i o),
        sq_nonneg (x z - x (Function.update z i o))]
    linarith only [mul_le_mul_of_nonneg_left h hb]
  have d : 0 ≤ m*x z^2 := by positivity
  have e : 0 ≤ 2*b*size x := mul_nonneg (by positivity) ((sq_nonneg (x z)).trans (le_size x z))
  cases h : z i with
  | empty => exact hop _
  | particle =>
    simp only [localRate,←h,Function.update_eq_self]
    linarith
  | hole =>
    simp only [localRate,←h,Function.update_eq_self]
    linarith
  | double =>
    simp only [localRate,←h,Function.update_eq_self]
    linarith only [hop Occupation.empty,d]

private theorem rate_sub (m : ℝ) (b : ι → ℝ → ℝ) (t : ℝ)
    (x y : (ι → Occupation) → ℝ) (z : ι → Occupation) :
    rate m b t x z - rate m b t y z = rate m b t (x-y) z := by
  unfold rate
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases z i <;> simp only [localRate,Pi.sub_apply] <;> ring

theorem unique_evolution (hm : 0<m) (b : ι → ℝ → ℝ)
    (hb : ∀ i, ContinuousOn (b i) (Icc 0 T)) (nb : ∀ i t, 0≤b i t)
    (x y : ℝ → (ι → Occupation) → ℝ) (initial : x 0 = y 0)
    (hx : ∀ z, ContinuousOn (fun t => x t z) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => x s z) (rate m b t (x t) z) t)
    (hy : ∀ z, ContinuousOn (fun t => y t z) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => y s z) (rate m b t (y t) z) t) :
    EqOn x y (Icc 0 T) := by
  let u := fun t => x t-y t
  let c := fun t => ∑ _ : ι → Occupation, ∑ i, 2*b i t
  have cc : ContinuousOn c (Icc 0 T) := continuousOn_finset_sum _ fun _ _ =>
    continuousOn_finset_sum _ fun i _ => continuousOn_const.mul (hb i)
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image cc
  let d := fun t => ∑ z, 2*u t z*rate m b t (u t) z
  have bound (t) (ht : t∈Icc 0 T) : d t ≤ C*size (u t) := by
    have hs : 0≤size (u t) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have he : c t ≤ C := hC (mem_image_of_mem _ ht)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he hs)
    unfold c
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [Finset.sum_mul,rate,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => local_bound hm (nb i t) (u t) z i
  have hd (t) (ht : t∈Ioo 0 T) : HasDerivAt (fun s => size (u s)) (d t) t := by
    apply HasDerivAt.fun_sum
    intro z _
    have h := ((hx z).2 t ht).sub ((hy z).2 t ht)
    rw [rate_sub] at h
    simpa [u] using h.fun_pow 2
  let F := fun t => exp (-C*t)*size (u t)
  have df (t) (ht : t∈Ioo 0 T) :
      HasDerivAt F (exp (-C*t)*(d t-C*size (u t))) t := by
    convert (((hasDerivAt_id t).const_mul (-C)).exp.mul (hd t ht)) using 1
    simp only [id_eq]
    ring
  have mon : AntitoneOn F (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    · exact (show Continuous (fun t => exp (-C*t)) by fun_prop).continuousOn.mul
        (continuousOn_finset_sum _ fun z _ => (((hx z).1.sub (hy z).1).pow 2))
    · rw [interior_Icc]
      exact fun t ht => (df t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(df t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_nonneg _) (sub_nonpos.mpr (bound t (Ioo_subset_Icc_self ht)))
  intro t ht
  have h := mon (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have h0 : F 0 = 0 := by simp [F,u,initial,size]
  rw [h0] at h
  have z := nonpos_of_mul_nonpos_right h (exp_pos _)
  funext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ((le_size (u t) i).trans z) (sq_nonneg _)))

theorem cutoff_identification (hm : 0<m) (hT : 0<T) (v κ α L : ℝ) (d N : ℕ)
    (s : Finset OrderedHopWinding) (r : RadialHistory T)
    (ψ : ℝ → ((Fin N × ↥s) → Occupation) → ℝ)
    (init : ∀ z, ψ 0 z = if z = fun _ => Occupation.empty then 1 else 0)
    (evol : ∀ z, ContinuousOn (fun t => ψ t z) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt (fun w => ψ w z)
        (rate m (fun i : Fin N × ↥s => hop v κ α L d r i.2.val) t (ψ t) z) t) :
    ψ T (fun _ => Occupation.empty) = cutoff m v κ α L d N s r := by
  obtain ⟨φ,h₀,h,e⟩ := cutoff_fock hT m v κ α L d N s r
  have a := unique_evolution hm _ (fun i : Fin N × ↥s => hop_cont v κ α L d r i.2.val)
    (by intro i t; unfold hop opticalHop; positivity) ψ φ
    (funext fun z => (init z).trans (h₀ z).symm) evol h
  rw [a (right_mem_Icc.mpr hT.le),e]

end UV.OpticalPairVolume.Tensor
