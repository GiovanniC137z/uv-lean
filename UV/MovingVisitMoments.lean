import UV.MovingDepthCost

/-! Uniform marked-visit bounds on the stationary charged slab. Visit
times can coincide or be integrated against any joint probability on the
time parameters. The same radial path appears in all factors. -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace UV.MovingChargedDepth

def inverseCost (s : ℝ) := s^(-(3/2):ℝ)

private theorem power_cost {s k : ℝ} (hs : 0<s) (hk : 0≤k) :
    s^(-k) ≤ exp ((2*k/3)*inverseCost s) := by
  have hl := (Real.log_le_sub_one_of_pos (rpow_pos_of_pos hs (-(3/2):ℝ))).trans (sub_le_self _ zero_le_one)
  rw [rpow_def_of_pos hs,exp_le_exp]
  change _ ≤ (2*k/3)*(s^(-(3/2):ℝ))
  calc log s * -k = (2*k/3)*log (s^(-(3/2):ℝ)) := by rw [log_rpow hs]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

def visitProduct {ι : Type*} [Fintype ι] (k w : ι → ℝ) := ∏ i, (1+(w i)^(-(k i)))

private theorem mark_bound {ι : Type*} [Fintype ι] (k w : ι → ℝ) (hk : ∀ i, 0≤k i) (hw : ∀ i, 0<w i) :
    visitProduct k w ^2 ≤ 4^(Fintype.card ι)*
      (1+∑ i, exp ((2*∑ j, 2*k j/3)*inverseCost (w i))) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => simp [visitProduct]
  | inr h =>
    obtain ⟨j,hj,he⟩ := Finset.exists_max_image Finset.univ (fun i => inverseCost (w i)) Finset.univ_nonempty
    let ψ := fun i => (2*k i/3)*inverseCost (w j)
    have hp (i) : 0≤ψ i := mul_nonneg (by have := hk i; positivity) (rpow_nonneg (hw j).le _)
    have fa (i) : 1+(w i)^(-(k i)) ≤ 2*exp (ψ i) := by
      have H := (power_cost (hw i) (hk i)).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (he i (Finset.mem_univ i)) (by have := hk i; positivity)))
      linarith only [H,one_le_exp (hp i)]
    have pr := Finset.prod_le_prod (s := Finset.univ) (f := fun i => 1+(w i)^(-(k i)))
      (g := fun i => 2*exp (ψ i)) (fun i _ => by have := hw i; positivity) (fun i _ => fa i)
    have hh := pow_le_pow_left₀ (Finset.prod_nonneg (s := Finset.univ) (f := fun i => 1+(w i)^(-(k i))) (fun i _ => by have := hw i; positivity)) pr 2
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,←exp_sum,mul_pow,←pow_mul,
      Nat.mul_comm, pow_mul,←exp_nat_mul] at hh
    have hs : (∑ i, ψ i)=(∑ i, 2*k i/3)*inverseCost (w j) := by simp only [ψ,Finset.sum_mul]
    rw [hs] at hh
    norm_num at hh
    have he' := Finset.single_le_sum (s := Finset.univ)
      (f := fun i => exp ((2*∑ l, 2*k l/3)*inverseCost (w i))) (fun i _ => (exp_pos _).le) hj
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [←mul_assoc]
    linarith only [he']

/-- The bound is independent of all visit times and their joint integration
measure. It also permits a finite number of visits at the same time. -/
theorem weighted_visits {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {T b : ℝ} (hT : 0<T) (hb : 0≤b)
    (u : ℝ → ℝ) (r : ℝ × Ω → ℝ) (hr : Measurable r) (hp : ∀ t X, 0<r (t,X))
    (hs : ∀ t ∈ Icc 0 T, P.map (fun X => r (t,X))=radialLaw u)
    (hmom : ∀ c : ℝ, 0≤c → Integrable (fun s => exp (c*inverseCost s)) (radialLaw u))
    (k : ι → ℝ) (hk : ∀ i, 0≤k i) :
    ∃ C : ℝ, ∀ {S : Type} [MeasurableSpace S] (τ : Measure S) [IsProbabilityMeasure τ]
      (t : ι → S → ℝ), (∀ i, Measurable (t i)) → (∀ i s, t i s ∈ Icc 0 T) →
      let A := fun z : S × Ω => exp (b*(∫ s in Ioc (0:ℝ) T, inverseCost (r (s,z.2)))) *
        visitProduct k (fun i => r (t i z.1,z.2))
      Integrable A (τ.prod P) ∧ (∫ z, A z ∂τ.prod P)≤C := by
  let W := fun X => exp (b*(∫ s in Ioc (0:ℝ) T, inverseCost (r (s,X))))
  let c := 2*∑ i, 2*k i/3
  have hc : 0≤c := by exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => by have := hk i; positivity)
  let f := fun s => exp (c*inverseCost s)
  have hf : Measurable f := by unfold f inverseCost; fun_prop
  have hw : Measurable W := by
    have H : Measurable (fun z : ℝ × Ω => inverseCost (r z)) := hr.pow_const _
    exact continuous_exp.measurable.comp (measurable_const.mul H.stronglyMeasurable.integral_prod_left'.measurable)
  have hw2 : Integrable (fun X => W X^2) P := by
    have H := (moving_cost P hT (show 0≤2*b by positivity) u r hr hs (fun t X => (hp t X).le)
      (hmom _ (by positivity))).1
    convert H using 1
    funext X; dsimp [W,inverseCost]
    rw [←exp_nat_mul]; congr 1; push_cast; ring
  let B := 4^Fintype.card ι*(1+(Fintype.card ι:ℝ)*(∫ s, f s ∂radialLaw u))
  refine ⟨(∫ X,W X^2 ∂P)+B,?_⟩
  intro S _ τ _ t ht htT
  let V := fun (z : S × Ω) i => r (t i z.1,z.2)
  have hv (i) : Measurable (fun z => V z i) := hr.comp ((ht i).comp measurable_fst |>.prodMk measurable_snd)
  let Y := fun z => visitProduct k (V z)
  have hy : Measurable Y := Finset.measurable_prod _ (fun i _ => measurable_const.add ((hv i).pow_const _))
  have hYn (z) : 0≤Y z := Finset.prod_nonneg (fun i _ => add_nonneg zero_le_one (rpow_nonneg (hp _ _).le _))
  have H (i) : Integrable (fun z : S × Ω => f (V z i)) (τ.prod P) ∧
      (∫ z, f (V z i) ∂τ.prod P)=∫ s,f s ∂radialLaw u := by
    have hs' (s : S) := hs (t i s) (htT i s)
    have hz (s : S) : Measurable (fun X => V (s,X) i) := by
      change Measurable (fun X => r (t i s,X))
      exact hr.comp (measurable_const.prodMk measurable_id)
    have hi (s) : Integrable (fun X => f (V (s,X) i)) P := (integrable_map_measure hf.aestronglyMeasurable (hz s).aemeasurable).mp (by rw [hs' s]; exact hmom c hc)
    have he (s) : (∫ X, f (V (s,X) i) ∂P)=∫ v,f v ∂radialLaw u := by rw [←hs' s,integral_map (hz s).aemeasurable hf.aestronglyMeasurable]
    have hn (z : S × Ω) : ‖f (V z i)‖=f (V z i) := Real.norm_of_nonneg (exp_pos _).le
    have hI : Integrable (fun z : S × Ω => f (V z i)) (τ.prod P) := by
      apply (integrable_prod_iff (hf.comp (hv i)).aestronglyMeasurable).mpr
      refine ⟨ae_of_all _ hi,?_⟩
      change Integrable (fun s => ∫ X, ‖f (V (s,X) i)‖ ∂P) τ
      simp only [hn,he]; exact integrable_const _
    refine ⟨hI,?_⟩
    rw [integral_prod _ hI]; simp [he]
  let L := fun z : S × Ω => (4:ℝ)^Fintype.card ι*(1+∑ i, f (V z i))
  have hl : Integrable L (τ.prod P) := ((integrable_const 1).add (integrable_finset_sum _ (fun i _ => (H i).1))).const_mul _
  have el : (∫ z,L z ∂τ.prod P)=B := by
    simp only [L,integral_const_mul,integral_add (integrable_const _) (integrable_finset_sum _ (fun i _ => (H i).1)),
      integral_finset_sum _ (fun i _ => (H i).1),fun i => (H i).2,integral_const,measureReal_univ_eq_one,
      one_smul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,B]
  have hm := (measurePreserving_snd (μ := τ) (ν := P)).integrable_comp_of_integrable hw2
  have hI := hm.add hl
  let A := fun z : S × Ω => W z.2 * Y z
  have hn (z : S × Ω) : 0≤A z := mul_nonneg (exp_pos _).le (hYn z)
  have hbnd (z : S × Ω) : A z≤W z.2^2+L z := by
    have h := mark_bound k (V z) hk (fun i => hp _ _)
    change Y z^2≤L z at h
    dsimp only [A]
    nlinarith only [h,sq_nonneg (W z.2-Y z),sq_nonneg (W z.2),sq_nonneg (Y z)]
  have hA : Integrable A (τ.prod P) := hI.mono' ((hw.comp measurable_snd).mul hy).aestronglyMeasurable
    (ae_of_all _ fun z => (Real.norm_of_nonneg (hn z)).le.trans (hbnd z))
  refine ⟨hA,(integral_mono hA hI hbnd).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hm hl,el]
  congr 1
  change (∫ z : S × Ω, W z.2^2 ∂τ.prod P)=_
  rw [←integral_map measurable_snd.aemeasurable (hw.pow_const 2).aestronglyMeasurable,(measurePreserving_snd (μ := τ) (ν := P)).map_eq]

end UV.MovingChargedDepth
