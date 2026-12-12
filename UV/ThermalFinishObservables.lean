import UV.ThermalFinishCovariance

/-! Fubini for the actual sampled interval observables. All finite
products of point fields at bounded times admit the Wick expansion
inside arbitrary finite integrations over their positions. In particular
the spatial Wilson integral exists almost surely on every fixed lift. -/
noncomputable section
open MeasureTheory Real Set
namespace UV.SectorPlane.Instantaneous

private theorem abs_sum {ι : Type*} {f g : ι → ℝ} (l : List ι) (h : ∀ i, |f i| ≤ g i) :
    |(l.map f).sum| ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i t ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (h i) ih)

private theorem wick_bound {ι : Type*} {K : ι → ι → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hK : ∀ i j, |K i j| ≤ B) (n : ℕ) (l : List ι) :
    |osWickMoment K n l| ≤ osWickMoment (fun _ _ => B) n l := by
  induction n generalizing l with
  | zero => cases l <;> simp [osWickMoment]
  | succ n ih =>
    cases l with
    | nil => simp [osWickMoment]
    | cons i t =>
      rw [osWickMoment,osWickMoment]
      apply abs_sum
      rintro ⟨j,k⟩
      rw [abs_mul]
      exact mul_le_mul (hK i j) (ih _) (abs_nonneg _) hB

variable {δ : Fin 3 → ℝ} {d b : ℝ} {hd : 0 < d} {hδ : ∀ i, d ≤ δ i} {hb : 0 ≤ b}

include hd hδ hb in
theorem covariance_budget (r : Depth) (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (i j : Port) (x y : TwoBandPoint), |x.1| ≤ T → |y.1| ≤ T →
      |∫ w, line δ b i j (r,x) (r,y) w ∂orderedTorusTransferMeasure| ≤ B := by
  let C := (Fintype.card Port:ℝ)*b*(2+T)^2
  let K := fun i w => C*(kind i).torusLine δ r w
  have hK (i) : Integrable (K i) orderedTorusTransferMeasure :=
    ((kind i).torusLine_integrable hd hδ r.2.1).const_mul C
  have hn (i) : 0 ≤ ∫ w, K i w ∂orderedTorusTransferMeasure := integral_nonneg fun w =>
    mul_nonneg (by unfold C; positivity) ((kind i).torusLine_nonneg _ _ _)
  refine ⟨∑ i, ∫ w, K i w ∂orderedTorusTransferMeasure,Finset.sum_nonneg fun i _ => hn i,?_⟩
  intro i j x y hx hy
  rw [←Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono
    (line_gram hd hδ hb i j (r,x) (r,y)).1.norm (hK i) (fun w => line_bound hb i j r x y w hx hy)).trans
      (Finset.single_le_sum (fun k _ => hn k) (Finset.mem_univ i)))

namespace ElectricLaw

variable (W : ElectricLaw hd hδ hb)

theorem integrated_wick {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsFiniteMeasure μ]
    {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι → Port) (r : Depth) (T : ℝ)
    (x : Θ → ι → TwoBandPoint) (hx : ∀ j, Measurable (fun θ => x θ j))
    (ht : ∀ θ j, |(x θ j).1| ≤ T) (l : List ι) :
    let f := fun θ j z => W.Z (i j) (r,x θ j) z
    let K := fun θ j k => ∫ w, line δ b (i j) (i k) (r,x θ j) (r,x θ k) w ∂orderedTorusTransferMeasure
    Integrable (fun p : Θ × Sample => osMonomial (f p.1) l p.2) (μ.prod W.ν) ∧
      (∫ z, ∫ θ, osMonomial (f θ) l z ∂μ ∂W.ν) =
        ∫ θ, osWickMoment (K θ) l.length l ∂μ := by
  intro f K
  obtain ⟨B,hB,hK⟩ := covariance_budget (hd:=hd) (hδ:=hδ) (hb:=hb) r T
  let F := fun p : Θ × Sample => osMonomial (f p.1) l p.2
  have hm : Measurable F := by
    induction l with
    | nil => exact measurable_const
    | cons a l ih =>
      have hz : Measurable (fun p : Θ × Sample => W.Z (i a) (r,x p.1 a) p.2) :=
        (W.measurable (i a)).comp ((measurable_const.prodMk ((hx a).comp measurable_fst)).prodMk measurable_snd)
      exact hz.mul ih
  have hw (θ) : OSWickMoments W.ν (f θ) (K θ) := W.wick hd hδ hb i (fun a => (r,x θ a))
  let C := osWickMoment (fun _ _ => B) l.length (l ++ l)
  have hi : Integrable F (μ.prod W.ν) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun θ => (hw θ).integrable l),?_⟩
    apply (integrable_const (μ:=μ) (1+C)).mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    apply ae_of_all
    intro θ
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have h1 := (hw θ).integrable l
    have h2 := (hw θ).integrable (l++l)
    apply (integral_mono h1.norm ((integrable_const 1).add h2) (fun z => ?_)).trans
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) h2,integral_const,(hw θ).moment l.length _ (by simp;omega)]
      simpa [Measure.real,C] using add_le_add_left
        ((le_abs_self _).trans (wick_bound hB (K:=K θ)
          (fun a c => hK (i a) (i c) _ _ (ht θ a) (ht θ c)) l.length (l++l))) (1:ℝ)
    · simp only [Pi.add_apply]
      rw [osMonomial_append,Real.norm_eq_abs]
      nlinarith [sq_nonneg (|osMonomial (f θ) l z|-1),sq_abs (osMonomial (f θ) l z)]
  refine ⟨hi,?_⟩
  apply (integral_integral_swap (f:=fun θ z => osMonomial (f θ) l z) hi).symm.trans
  exact integral_congr_ae (ae_of_all _ (fun θ => (hw θ).moment l.length _ (by omega)))

/-- For each fixed straight spatial lift the sampled field really is
integrable along that lift. This uses the complete mixed measure and
does not assume continuous Gaussian sample paths. -/
theorem wilson_integrable (r : Depth) (t : ℝ) (x u : Spatial) :
    Integrable (fun z : ℝ × Sample => W.A (r,z.2) (t,x+z.1 • u) u)
      ((volume.restrict (Ioc (0:ℝ) 1)).prod W.ν) ∧
      ∀ᵐ z ∂W.ν, IntervalIntegrable (fun a => W.A (r,z) (t,x+a • u) u) volume 0 1 := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have h (i : Fin 3) :
      Integrable (fun z : ℝ × Sample => W.Z (some i) (r,t,x+z.1 • u) z.2) (μ.prod W.ν) := by
    have h1 := W.integrated_wick μ (fun _ : Unit => some i) r |t|
      (fun s _ => (t,x+s • u)) (fun _ => by fun_prop) (fun _ _ => le_rfl) [()]
    simpa only [osMonomial,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using h1.1
  have hi : Integrable (fun z : ℝ × Sample => W.A (r,z.2) (t,x+z.1 • u) u) (μ.prod W.ν) := by
    simp only [A,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    exact integrable_finset_sum _ fun i _ => (h i).mul_const _
  refine ⟨hi,?_⟩
  filter_upwards [hi.prod_left_ae] with z hz
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hz

end ElectricLaw
end UV.SectorPlane.Instantaneous
