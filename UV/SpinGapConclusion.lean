import UV.SpinGapMeasurable
import UV.ExpandedTorusDeterminantEnvelope

/-! Heat suppression from normal spin transport, prop:normal-spin-gap-uv.
The heat is constructed by spectral resolution of the compact
resolvent of the form on each compactly supported Pauli core. The angular shift is
θ = η⊥ − q a₀, the magnetic parameter β = q B / 5. Summation is over the
complete Fourier and normal chirality indices with a common radial
Hilbert basis. The torus determinant is the actual convergent product. -/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff Topology

namespace UV.SpinGap
open UV.ContinueCollarHSIdentity (weightedCollarMultiplier weighted_collar_multiplier_norm_sq collarHSSq)
open UV.FurtherBoundaryCollar (stretched_exponential_absorbs_power stretched_exponential_integrableOn)
open scoped ENNReal
open UV.ExpandedTorusDeterminant (MomentumSpace torusWeight torusWeight_log_growth
  torusWeight_aestronglyMeasurable torusWeight_positive)

theorem finite_proper_time {C k : ℝ} (hC : 0 < C) (hk : 0 < k) (G : ℝ → ℝ≥0∞)
    (h : ∀ t ∈ Ioc (0:ℝ) 1, G t ≤ ENNReal.ofReal (C/t * exp (-k*t^(-3/5:ℝ)))) :
    (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (1/t) * G t) < ⊤ := by
  let g := fun t : ℝ => C * (t ^ (-(2:ℝ)) * exp (-k * t ^ (-3/5:ℝ)))
  have hi : IntegrableOn g (Ioc (0:ℝ) 1) := by
    simpa only [show (-(3/5):ℝ) = -3/5 by norm_num] using
      (stretched_exponential_integrableOn (a:=3/5) (T:=1) (by norm_num) hk 2).const_mul C
  have hn : ∀ᵐ t ∂(volume.restrict (Ioc 0 1)), 0 ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 := ht.1
    dsimp [g]
    positivity
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r:=∫ t in Ioc (0:ℝ) 1, g t))
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 := ht.1
  refine (mul_le_mul_of_nonneg_left (h _ ht) bot_le).trans ?_
  rw [←ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  unfold g
  rw [Real.rpow_neg ht0.le,Real.rpow_two]
  ring

theorem bounding_integer_holonomy (z : ℤ) :
    IsLeast (range (fun n : ℤ => |(n : ℝ) + (1/2-z)|)) (1/2:ℝ) := by
  constructor
  · exact ⟨z,by dsimp only;rw [show (z:ℝ)+(1/2-z)=1/2 by ring, abs_of_nonneg (by norm_num)]⟩
  · rintro _ ⟨n,rfl⟩
    apply UV.FurtherBoundaryCollar.trivial_holonomy_bounding_spin_gap.2
    exact ⟨n-z,by dsimp only;rw [Int.cast_sub];congr 1;ring⟩

abbrev NormalHeat := ℤ → Fin 2 → ℝ → RealRadialL2 →L[ℝ] RealRadialL2

def NormalPauliHeat (θ β M : ℝ) (H : NormalHeat) : Prop :=
  ∀ (n : ℤ) s, PauliHeat (n+θ) β (M-(n+θ)^2/8) s (H n s)

def Retained (F : ℝ → ℝ) (H : NormalHeat) (A : ℝ → ℤ → Fin 2 → ModeOperator) : Prop :=
  ∀ t ∈ Ioc (0:ℝ) 1, ∀ n s x, ∀ᵐ r ∂radialMeasure,
    A t n s x r = weightedCollarMultiplier F t r * complexify (H n s t) x r

/-- The parameter M fixes the common variational shift before any heat
family is chosen. It is removed in PauliHeat. No estimate on the
operator, its heat kernel, or the determinant is an input. -/
theorem normal_spin_gap {δ θ : ℝ} (hδ : 0 < δ) (hgap : ∀ n : ℤ, δ ≤ |(n:ℝ)+θ|)
    (β : ℝ) (B : MomentumSpace ≃L[ℝ] MomentumSpace)
    {κ : ℝ} (hκ : 0 < κ) (m N : ℝ) :
    ∃ M C k : ℝ, 0 ≤ M ∧ 0 < C ∧ 0 < k ∧
    ∃ (ι : Type) (b : HilbertBasis ι ℝ RealRadialL2),
    (∃ H : NormalHeat, NormalPauliHeat θ β M H ∧ (∀ n s, NonnegativeSpectralHeat (H n s)) ∧
      ∀ K, NormalPauliHeat θ β M K → ∀ n s t, 0 < t → K n s t = H n s t) ∧
    ∀ H : NormalHeat, NormalPauliHeat θ β M H →
    ∃ A : ℝ → ℤ → Fin 2 → ModeOperator,
      Retained (torusWeight B m κ N) H A ∧
      Measurable (fun t : ShortTime => jointTrace b (A t)) ∧
      (∀ t ∈ Ioc (0:ℝ) 1, jointTrace b (A t) ≤ ENNReal.ofReal
        (C/t * exp (-k * t ^ (-3/5 : ℝ)))) ∧
      (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (1/t) * jointTrace b (A t)) < ⊤ := by
  classical
  obtain ⟨c,M,hc,hM,hm⟩ := spin_shift_dominates hδ β
  obtain ⟨ι,b,e,he⟩ := greenOperator_eigenbasis hc
  let F := torusWeight B m κ N
  have hF := torusWeight_aestronglyMeasurable B m N hκ
  have hF0 : ∀ r ∈ Ioc 0 1, 0 ≤ F r := fun _ hr => (torusWeight_positive B hκ hr.1).le
  obtain ⟨L,hL,hFb⟩ := torusWeight_log_growth (m:=m) B hκ N
  obtain ⟨P,k,hP,hk,hdiag⟩ := actual_retained_diagonal_bound hc hL b e he F hF0 hFb
  obtain ⟨C,hC,hb⟩ := trace_envelope (M:=M) hP hk
  have hpos (n : ℤ) (s : Fin 2) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
      0 < shiftedPotential (n+θ) β (M-(n+θ)^2/8) s r := by
    apply lt_of_lt_of_le _ (hm _ (hgap n) s r hr)
    have hr0 := hr.1
    unfold potential
    positivity
  refine ⟨M,C,k/2,hM,hC,by positivity,ι,b,?_,?_⟩
  · choose H hH hS using fun (n : ℤ) (s : Fin 2) => pauli_heat_exists (hpos n s)
    exact ⟨H,hH,hS,fun K hK n s _ ht => pauli_heat_unique (hpos n s) (hK n s) (hH n s) ht⟩
  intro H hH
  choose T hT ht using fun (t : Ioc (0:ℝ) 1) (n : ℤ) (s : Fin 2) =>
    weighted_pauli_mode hc b e he t.property hM hP (hm _ (hgap n) s) (hH n s)
      F hF hF0 (hdiag _ t.property.1)
  let A : ℝ → ℤ → Fin 2 → ModeOperator := fun t => if h : t ∈ Ioc (0:ℝ) 1 then T ⟨t,h⟩ else 0
  have hsum (t : ℝ) (hr : t ∈ Ioc (0:ℝ) 1) :
      jointTrace b (A t) ≤ ENNReal.ofReal (C/t * exp (-(k/2) * t ^ (-3/5:ℝ))) := by
    rw [show A t = T ⟨t,hr⟩ by simp only [A,dif_pos hr]]
    have hD : 0 ≤ radialBound M P k t := by unfold radialBound;positivity
    exact (angular_trace_bound b _ hD hr (ht ⟨t,hr⟩)).trans (ENNReal.ofReal_le_ofReal (hb _ hr))
  have hret : Retained F H A := by
    intro t hr n s x
    rw [show A t = T ⟨t,hr⟩ by simp only [A,dif_pos hr]]
    exact hT ⟨t,hr⟩ n s x
  refine ⟨A,hret,?_,hsum,finite_proper_time hC (by positivity) _ hsum⟩
  letI := actual_green_index_countable hc b e he
  obtain ⟨S,hS,_,_⟩ := exists_actual_retained_collar hc hL zero_lt_one b e he F hF hF0 hFb
  unfold jointTrace
  apply Measurable.ennreal_tsum
  intro n
  apply Finset.measurable_sum
  intro s _
  exact measurable_mode_trace b F (H n s) (fun t => A t n s)
    (complexify_continuous (hpos n s) (hH n s)) (fun _ hr => hret _ hr n s)
    (retained_weighted_basis_memLp hc b e he F S hS)

end UV.SpinGap
