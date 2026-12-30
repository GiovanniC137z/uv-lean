import UV.DispersionNodes

/-! The positive Stieltjes transform fails the simultaneous zero test
for every finite subtraction degree. The finite cut measure is C(s) ds
on [4,∞), and the one band [5,6] suffices. -/
noncomputable section
open MeasureTheory Polynomial
namespace UV.DispersionNodes

theorem closed_zero_test {N : ℕ} (Y : Fin (N+1) → ℝ) (hi : Function.Injective Y)
    (hy : ∀ i, 0<Y i) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hs : ∀ᵐ s ∂ρ, 4≤s) (hb : 0<ρ.real (Set.Icc 5 6))
    (p : ℝ[X]) (hp : p.degree<N) :
    let F := fun x => ∫ s,(s+x)⁻¹ ∂ρ
    let I := ∫ s,(∏ i,(s+Y i))⁻¹ ∂ρ
    (-1:ℝ)^N * dd Y F = I ∧ 0<I ∧ ¬ ∀ i, F (Y i) + p.eval (Y i) = 0 := by
  intro F I
  have h0 : ∀ᵐ s ∂ρ,0≤s := hs.mono (fun _ h => by linarith)
  have h (i : Fin (N+1)) :
      Integrable (fun s => subtracted (fun _ => 0) s (Y i)) ρ := by
    simp only [subtracted,eval_zero,sub_zero]
    refine (integrable_const ((Y i)⁻¹)).mono' (by apply Measurable.aestronglyMeasurable;fun_prop) ?_
    filter_upwards [h0] with s hn
    have hu := hy i
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ hu (by linarith)
  have hzero : (0:ℝ[X]).degree < N := by rw [degree_zero];exact WithBot.bot_lt_coe _
  obtain ⟨hint,he⟩ := dispersion Y hi hy ρ h0 0 hzero (fun _ => 0)
    (.of_forall fun _ => hzero) h
  have hl := lower Y hy ρ h0 5 (b:=6) (by norm_num) hint
  have ht : (-1:ℝ)^N * dd Y F = I := by
    simpa only [subtracted,eval_zero,sub_zero,zero_add] using he
  have hpos : 0<I := lt_of_lt_of_le (div_pos hb
    (Finset.prod_pos (fun i _ => by linarith [hy i]))) hl
  refine ⟨ht,hpos,?_⟩
  intro hbad
  have ht' : dd Y F = -dd Y p.eval := by
    simp only [dd,←Finset.sum_neg_distrib,←mul_neg]
    exact Finset.sum_congr rfl (fun i _ => by rw [eq_neg_of_add_eq_zero_left (hbad i)])
  rw [ht', polynomial Y hi p hp,neg_zero,mul_zero] at ht
  exact hpos.ne ht

end UV.DispersionNodes
