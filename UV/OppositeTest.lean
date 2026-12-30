import UV.OppositeFullTrace

/-! Sharp criterion for the complete positive two-shift trace. Both exceptional starting modes and all nonzero starting sectors use the same joint density. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.OppositeShifts

open UV.ExpandedNormalWord UV.MixedReturn
open UV.DurationCorner (box mem_box box_meas power power_meas Above Below)
open UV.AngularWord (allCharged contribution cube)
variable {P α β u v r d l k t p q : ℝ}

variable {m : ℤ}

theorem exact_margins (hp : 0≤P) (ha : 0<α) (hb : 0<β) (hd : d∈Ioc (0:ℝ) 1) :
    max 1 ((P+3)/8)<α+β ∧ (∫⁻ w in box 1 d,score P α β w)<⊤ ∧
      (∫⁻ w in box 1 d,score P β α w)<⊤ ↔ Test P α β := by
  rw [test_iff]
  constructor
  · rintro ⟨h,h₁,h₂⟩
    obtain ⟨h₃,h₄⟩ := max_lt_iff.mp h
    exact ⟨h,⟨h₄,by linarith,weighted_endpoint ha hb hp hd.1 hd.2 h₁,
      crossover ha hb hp hd.1 h₁⟩,⟨by linarith,by linarith,weighted_endpoint hb ha hp hd.1 hd.2 h₂,
      crossover hb ha hp hd.1 h₂⟩⟩
  rintro ⟨h,h₁,h₂⟩
  exact ⟨h,integral_dominant ha hb hd.1 h₁,integral_dominant hb ha hd.1 h₂⟩

theorem charged_threshold (m : ℤ) (hp : 0≤p) (hq : 0≤q) :
    ∃ d₀ : ℝ,0<d₀ ∧ ∀ d∈Ioc 0 d₀,∀ (S : NormalWordSpectra) (α β : ℝ),0<α → 0<β →
      (DurationCorner.price S ![p,q] ![0,m] (power ![α,β]) d < ⊤ ↔
        max 1 ((p+q+3)/8)<α+β) := by
  have h : ∀ i : Fin 2, 0≤![p,q] i := Fin.forall_fin_two.mpr ⟨hp,hq⟩
  obtain ⟨d₀,h₀,H⟩ := DurationCorner.angular_duration_iff h ![0,m]
  refine ⟨d₀,h₀,fun d hd S α β ha hb => ?_⟩
  have hi : Above ![α,β] d (power ![α,β]) :=
    ⟨1,zero_lt_one,.of_forall fun _ => by simp⟩
  have lo : Below ![α,β] d (power ![α,β]) :=
    ⟨1,zero_lt_one,.of_forall fun _ => by simp⟩
  have h' := H d hd S _ (positive_pair ha hb) _ hi lo
  simpa only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] using h'

theorem opposite_shifts_iff (hm : m≠0) (hp : 0≤p) (hq : 0≤q) :
    ∃ d₀ : ℝ,0<d₀ ∧ ∀ d∈Ioc 0 d₀,∀ (S : NormalWordSpectra) (α β : ℝ),0<α → 0<β →
    ∀ ρ, Above ![α,β] d ρ → Below ![α,β] d ρ →
    (cost S p q m d ρ < ⊤ ↔ max 1 ((p+q+3)/8)<α+β ∧
      p+q<5+8*min α β ∧ (p+q)/2<min (4*α+β) (α+4*β)) := by
  obtain ⟨d₁,h₁,H₁⟩ := edge_price (-m) (neg_ne_zero.mpr hm) hp hq
  obtain ⟨d₂,h₂,H₂⟩ := edge_price m hm hq hp
  obtain ⟨d₃,h₃,H₃⟩ := charged_threshold m hp hq
  refine ⟨min (min d₁ d₂) (min d₃ 1),by positivity,fun d hd S α β ha hb ρ hi lo => ?_⟩
  have h := hd.2
  simp only [le_min_iff] at h
  have h₀ := H₂ d ⟨hd.1,h.1.2⟩ S β α
  rw [add_comm q p] at h₀
  rw [cost,density_iff _ (full_meas S p q m) hi lo,costs S hm,ENNReal.add_lt_top,
    ENNReal.add_lt_top,H₁ d ⟨hd.1,h.1.1⟩ S α β,h₀,H₃ d ⟨hd.1,h.2.1⟩ S α β ha hb,and_assoc]
  exact exact_margins (add_nonneg hp hq) ha hb ⟨hd.1,h.2.2⟩

end UV.OppositeShifts
