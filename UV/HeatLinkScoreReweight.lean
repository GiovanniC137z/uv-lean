import UV.HeatLinkScoreSquares

/-! Transfer moments to the limiting photon law. A uniform bound is needed only eventually along the filter of projections. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
open UV.PhotonLimit
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {I : Type} {l : Filter I} [l.IsCountablyGenerated]
  {P : I → Weight μ} {A : Weight μ} {K : ℝ}
  (b : ∀ i,∀ᵐ x ∂μ,‖(P i).f x‖ ≤ K)
  (h : ∀ᵐ x ∂μ,Tendsto (fun i => (P i).f x) l (𝓝 (A.f x)))

include b h

theorem masses : Tendsto (fun i => (P i).mass) l (𝓝 A.mass) :=
  PhotonLimit.mass_limit (fun i => (P i).meas.aestronglyMeasurable) b h

theorem bounded_mean {F : I → Ω → ℝ} {f : Ω → ℝ} {c : ℝ}
    (m : ∀ i, Measurable (F i)) (d : ∀ᶠ i in l,∀ x,‖F i x‖ ≤ c)
    (t : ∀ᵐ x ∂μ,Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Tendsto (fun i => ∫ x,F i x ∂(P i).lawMeasure) l (𝓝 (∫ x,f x ∂A.lawMeasure)) := by
  simp only [Weight.integral]
  apply Tendsto.div _ (masses b h) A.large.ne'
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => c*K)
    (Eventually.of_forall fun i => ((m i).mul (P i).meas).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · filter_upwards [d] with i di
    filter_upwards [b i] with x hx
    rw [norm_mul]
    exact mul_le_mul (di x) hx (norm_nonneg _) ((norm_nonneg _).trans (di x))
  filter_upwards [h,t] with x hx tx
  exact tx.mul hx

variable {Y : I → Ω → ℝ} {U : I → Lp ℝ 2 μ} {z : Lp ℝ 2 μ}
  (e : ∀ i,⇑(U i) =ᵐ[μ] Y i) (p : Tendsto U l (𝓝 z))
include e p

theorem linear_limit :
    Tendsto (fun i => ∫ x,Y i x ∂(P i).lawMeasure) l (𝓝 (∫ x,z x ∂A.lawMeasure)) := by
  simp only [Weight.integral]
  apply Tendsto.div _ (masses b h) A.large.ne'
  have v := first_limit (fun i => (P i).meas.aestronglyMeasurable) b h p
  simp only [testMoment,pow_one] at v
  exact v.congr (fun i => integral_congr_ae ((e i).mono fun _ c => by rw [c]))

theorem square_limit :
    Tendsto (fun i => ∫ x,(Y i x)^2 ∂(P i).lawMeasure) l (𝓝 (∫ x,(z x)^2 ∂A.lawMeasure)) := by
  simp only [Weight.integral]
  apply Tendsto.div _ (masses b h) A.large.ne'
  have v := Score.second_limit (fun i => (P i).meas.aestronglyMeasurable) b h p
  simp only [testMoment] at v
  exact v.congr (fun i => integral_congr_ae ((e i).mono fun _ c => by rw [c]))

theorem product_limit {F : I → Ω → ℝ} {f : Ω → ℝ} {c : ℝ}
    (m : ∀ i, Measurable (F i)) (d : ∀ᶠ i in l,∀ x,‖F i x‖ ≤ c)
    (t : ∀ᵐ x ∂μ,Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Tendsto (fun i => ∫ x,Y i x * F i x ∂(P i).lawMeasure) l
      (𝓝 (∫ x,z x * f x ∂A.lawMeasure)) := by
  simp only [Weight.integral,mul_assoc]
  apply Tendsto.div _ (masses b h) A.large.ne'
  let G (i : I) := if ∀ x,‖F i x‖ ≤ c then (fun x => F i x * (P i).f x) else fun _ => (0:ℝ)
  have gm (i) : AEStronglyMeasurable (G i) μ := by
    unfold G
    split
    · exact ((m i).mul (P i).meas).aestronglyMeasurable
    exact aestronglyMeasurable_const
  have gb (i) : ∀ᵐ x ∂μ, ‖G i x‖ ≤ max 0 (c*K) := by
    filter_upwards [b i] with x hx
    unfold G
    split
    · next w =>
        rw [norm_mul]
        exact (mul_le_mul (w x) hx (norm_nonneg _) ((norm_nonneg _).trans (w x))).trans
          (le_max_right ..)
    simp
  have gt : ∀ᵐ x ∂μ,Tendsto (fun i => G i x) l (𝓝 (f x*A.f x)) := by
    filter_upwards [t,h] with x hx hy
    refine (hx.mul hy).congr' ?_
    filter_upwards [d] with i hi
    simp only [G,if_pos hi]
  have w := first_limit gm gb gt p
  simp only [testMoment,pow_one] at w
  refine w.congr' ?_
  filter_upwards [d] with i hi
  apply integral_congr_ae
  filter_upwards [e i] with x hx
  simp only [G,if_pos hi,hx]


end UV.HeatBulk.Score
