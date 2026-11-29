import UV.ContinueOrderedCurrentMatterMarks
import UV.ContinueOrderedHopBandTrace

/-! Fourier representation of the based two-band logarithm at zero
background. The two physical band assignments and the coefficient of
the logarithm are retained before summing over hop number. -/

noncomputable section

open MeasureTheory Finset
namespace UV.SectorPlane.OrderedTwoBandPath

open HoppingPlacement

def markedBandFourier {M : ℕ} (mk : Fin M → ElectricMark) (n : ℕ) (m σ : ℝ) (s : Bool) : ℂ :=
  let mass := fun j : Fin (n+2) => orderedHopSignedMass m (orderedHopBand s j)
  (∏ i, ((min 1 (mk i).routingRadius : ℝ):ℂ)) *
    ∑ a : Fin M → Fin (n+2), ∑ c : (i : Fin M) → EndpointChoice (a i),
      ∫ r, (combinedTerm mk a c r).coefficient *
        (((2*Real.pi)^4)⁻¹ • (∫ p, ((combinedTerm mk a c r).chargedLoop mass).word 1 σ p))
        ∂hoppingInterpolationCube M

/-- The index counts independent position displacements. An actual loop
has one additional closing hop. Every odd-length word vanishes. -/
def markedLogFourier {M : ℕ} (mk : Fin M → ElectricMark) (m σ g : ℝ) : ℕ → ℂ
  | 0 => 0
  | n+1 => if (n+2)%2 = 0 then
      (((-1:ℝ)^(n+1)*g^(n+2)/(n+2:ℝ)) : ℂ) * ∑ s : Bool, markedBandFourier mk n m σ s
    else 0

theorem marked_log_fourier_term {M : ℕ} (mk : Fin M → ElectricMark)
    {m σ : ℝ} (hm : 0<m) (hσ : 0<σ) (g : ℝ) (n : ℕ) :
    (∫ d : Fin n → OrderedHopStep, (∏ i, (mk i).current (returnPath d)) *
      orderedHopLogWord m σ g (fun _ _ _ => 0) d) = markedLogFourier mk m σ g n := by
  cases n with
  | zero => simp only [orderedHop_log_word_odd (n := 0) (by decide),mul_zero,integral_zero,markedLogFourier]
  | succ n =>
    by_cases h : (n+2)%2=0
    · let C : ℂ := ((-1:ℝ)^(n+1)*g^(n+2)/(n+2:ℝ))
      let F := fun (s : Bool) (d : Fin (n+1) → OrderedHopStep) =>
        (∏ i, (mk i).current (returnPath d))*∏ j : Fin (n+2),
          hoppingSlotDensity (barePair (orderedHopSignedMass m (orderedHopBand s j))) σ (orderedHopStepAt d j)
      have hI (s : Bool) : Integrable (F s) :=
        complete_loop_integrable mk hm hσ (fun _ => orderedHop_abs_signed_mass hm _)
      have hF (s : Bool) : (∫ d, F s d) = markedBandFourier mk n m σ s :=
        complete_loop_fourier mk hm hσ (fun _ => orderedHop_abs_signed_mass hm _)
      have hEq : (fun d : Fin (n+1) → OrderedHopStep => (∏ i, (mk i).current (returnPath d)) *
          orderedHopLogWord m σ g (fun _ _ _ => 0) d) =ᵐ[volume] fun d => C*∑ s : Bool, F s d := by
        filter_upwards [orderedHop_log_word_two_bands hm h σ g] with d hd
        rw [hd]
        simp only [F,←mul_sum]
        ring
      rw [integral_congr_ae hEq,integral_const_mul,integral_finset_sum _ (fun s _ => hI s)]
      simp only [hF,markedLogFourier,if_pos h,C]
    · have ho : ((n+1)+1)%2 = 1 := by omega
      simp only [orderedHop_log_word_odd ho,mul_zero,integral_zero,markedLogFourier,if_neg h]

def neutralMatterSeries {m σ g : ℝ} (hσ : 0<σ) (hg : 2*|g|<m) : MatterSeries where
  m := m
  σ := σ
  g := g
  hσ := hσ
  gap := hg
  φ := fun _ _ _ _ => 0
  measurable := fun _ _ _ => measurable_const

def markReadout {M : ℕ} (mk : Fin M → ElectricMark) (q a : ℝ) : ℂ :=
  (-Complex.I*(q:ℂ))^M * ∏ i, (Real.exp (-a*‖(mk i).momentum‖):ℂ)

private theorem neutral_phase (n : ℕ) {m σ g : ℝ} (hσ : 0<σ) (hg : 2*|g|<m) (q : ℝ) :
    backgroundPhases q ((neutralMatterSeries hσ hg).φ n) 0 = (fun _ _ _ => 0) := by
  funext j s d
  simp [neutralMatterSeries,backgroundPhases,stepConnection]

private theorem neutral_mark_integral {m σ g : ℝ} (hσ : 0<σ) (hg : 2*|g|<m)
    {M : ℕ} (mk : Fin M → ElectricMark) (a q : ℝ) (n : ℕ) :
    let S := neutralMatterSeries hσ hg
    let xs := List.ofFn mk
    (∫ d, ((-Complex.I*(q:ℂ))^xs.length *
      (xs.map (fun j => (Real.exp (-a*‖j.momentum‖):ℂ)*j.current (returnPath d))).prod) *
      orderedHopLogWord S.m S.σ S.g (backgroundPhases q (S.φ n) 0) d) =
      markReadout mk q a * markedLogFourier mk m σ g n := by
  intro S xs
  have hm : 0<m := lt_of_le_of_lt (by positivity : 0 ≤ 2*|g|) hg
  rw [neutral_phase,←marked_log_fourier_term mk hm hσ g n,←integral_const_mul]
  apply integral_congr_ae (ae_of_all _ fun d => ?_)
  simp only [xs,S,neutralMatterSeries,List.length_ofFn,List.map_ofFn,Fin.prod_ofFn,Function.comp_def,
    prod_mul_distrib,markReadout]
  ring

/-- The ordinary finite-order Fourier variations of the neutral based
logarithm are the sum of its charged Fourier coefficients, with the
electric coupling and the measured readout on every mark. -/
theorem neutral_logarithm_fourier {m σ g a : ℝ} (hσ : 0<σ) (hg : 2*|g|<m) (ha : 0≤a)
    {M : ℕ} (mk : Fin M → ElectricMark) (q : ℝ) :
    let S := neutralMatterSeries hσ hg
    mixedVariation ((List.ofFn mk).map fun j => j.tests a) (S.logarithm q) 0 =
      ∑' n, markReadout mk q a * markedLogFourier mk m σ g n := by
  intro S
  rw [S.marked_logarithm q ha]
  exact tsum_congr (neutral_mark_integral hσ hg mk a q)

theorem neutral_logarithm_fourier_summable {m σ g a : ℝ} (hσ : 0<σ) (hg : 2*|g|<m) (ha : 0≤a)
    {M : ℕ} (mk : Fin M → ElectricMark) (q : ℝ) :
    Summable (fun n => ‖markReadout mk q a * markedLogFourier mk m σ g n‖) := by
  have h := (neutralMatterSeries hσ hg).marked_logarithm_absolute q ha (List.ofFn mk) 0
  apply h.2.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  rw [←neutral_mark_integral hσ hg mk a q n]
  exact norm_integral_le_integral_norm _

end UV.SectorPlane.OrderedTwoBandPath
