import UV.ChargedWeightedHeat

/-! Sharp short-time cost for a growing multiplier on a fixed nonzero
angular sector. The input hypotheses are radial weight bounds. The
spectrum, heat maps, bump energy and operator-domain identifications
are obtained from the quartic Dirichlet form. -/

noncomputable section
open MeasureTheory Set Filter Real UV.CollarEigenmode UV.ResumeCollarSpectral
open UV.ContinueCollarHSIdentity (radialMeasure RadialL2)
open scoped InnerProductSpace Topology
namespace UV.ChargedBridge

theorem charged_collar_operators (J : AngularCharge) (b : ChargedBasis J)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (F : ℝ → ℝ) (hm : Measurable F)
    (hF : ∀ r, 0 ≤ F r) (hub : ∀ r ∈ Ioc 0 1, F r ≤ exp (logWeight a r))
    (hlb : ∀ r ∈ Ioc 0 1, exp (d/r^2*durationLog r^3) ≤ F r) :
    ∃ (B : HilbertBasis b.index ℂ RadialL2) (T A : ℝ → RadialL2 →L[ℂ] RadialL2),
      (∀ i, B i = radialComplexLift (b.basis i)) ∧
      (∀ t, 0<t → ∀ x i, B.repr (T t x) i = (exp (-t*b.energy i):ℂ)*B.repr x i) ∧
      (∀ t, 0<t → ∀ x, ∀ᵐ r ∂radialMeasure, A t x r = (sqrt (F r):ℂ)*T t x r) ∧
      (∀ t, 0<t → Summable (fun i => ‖A t (B i)‖^2)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0<t → t≤1 → log (∑' i, ‖A t (B i)‖^2) ≤ C*collarScale t) ∧
      (∃ c : ℝ, 0<c ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), 0<‖A t‖^2 ∧ c*collarScale t ≤ log (‖A t‖^2)) ∧
      ∀ t, 0<t → ∀ S : RadialL2 →L[ℂ] RadialL2, S ≠ 0 → Summable (fun i => ‖S (B i)‖^2) →
        Summable (fun i => ‖A t (S (B i))‖^2) ∧ 0 < ∑' i, ‖A t (S (B i))‖^2 ∧
        (∑' i, ‖A t (S (B i))‖^2) ≤ ‖A t‖^2*(∑' i, ‖S (B i)‖^2) := by
  classical
  obtain ⟨B,hB⟩ := charged_complex_basis J b
  choose U W hact _ hw hn hs hinj using fun t : Ioi (0:ℝ) =>
    charged_weighted_heat J b B hB ha F hm hF hub t.property
  let T := fun t : ℝ => if h : 0<t then U ⟨t,h⟩ else 0
  let A := fun t : ℝ => if h : 0<t then W ⟨t,h⟩ else 0
  have hT t (ht : 0<t) x i : B.repr (T t x) i = (exp (-t*b.energy i):ℂ)*B.repr x i := by
    simpa only [T,dif_pos ht] using hact ⟨t,ht⟩ x i
  have hA t (ht : 0<t) x : ∀ᵐ r ∂radialMeasure, A t x r = (sqrt (F r):ℂ)*T t x r := by
    simpa only [A,T,dif_pos ht] using hw ⟨t,ht⟩ x
  refine ⟨B,T,A,hB,hT,hA,fun t ht => by simpa only [A,dif_pos ht] using hs ⟨t,ht⟩,?_,?_,?_⟩
  · obtain ⟨C,hC,h⟩ := (charged_weighted_trace J b ha F hm hF hub).2.2
    refine ⟨C,hC,fun t ht ht₁ => ?_⟩
    simpa only [A,dif_pos ht,hn] using h t ht ht₁
  · exact weighted_heat_operator_lower B T A b.energy (J:ℤ) F hd
      (fun i => by linarith only [(b.classicalMode i).energy_floor,sq_nonneg ((J:ℤ):ℝ)])
      hlb hT hA (fun _ hh h₂ => charged_bump_spectral_energy J b B hB hh h₂)
  · intro t ht S hS hsq
    apply positive_preparation B S (A t) hS _ hsq
    simp only [A,dif_pos ht]
    apply hinj ⟨t,ht⟩
    filter_upwards [ae_restrict_mem (s := Ioc (0:ℝ) 1) measurableSet_Ioc] with r hr
    exact (exp_pos _).trans_le (hlb r hr)

end UV.ChargedBridge
