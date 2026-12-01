import UV.ExchangeCurrentWindow

/-! Full nonzero-mode transverse half-variance of the signed four-link
exchange current, before averaging over shapes or over the radial law. -/
noncomputable section
namespace UV.ClosedReturn
open Real MeasureTheory Set UV.NeutralTipMaxwell UV.SectorPlane UV.RevisionSpectrum
open private exchange_spectral_bounds from UV.SwitchedExchangeWindow
open private cosine_full from UV.ClosedReturnFrequency

def exchangeFrequency (d : ℝ) (x z : Fin 4 → Spatial) (u t : Fin 4 → ℝ)
    (k : OrderedHopWinding) (ν : ℝ) : ℝ :=
  let p := orderedTorusMomentum (fun _ => d) k
  if k=0 then 0 else ‖exchangeCurrent p x z u t ν‖^2*(ν^2+‖p‖^2)⁻¹/(2*π)

def exchangeHalfVariance (d V : ℝ) (x z : Fin 4 → Spatial) (u t : Fin 4 → ℝ) :=
  (∑' k, ∫ ν,exchangeFrequency d x z u t k ν)/(2*V)

private theorem freq_nonneg (d : ℝ) (x z : Fin 4 → Spatial) (u t : Fin 4 → ℝ)
    (k : OrderedHopWinding) (ν : ℝ) : 0≤exchangeFrequency d x z u t k ν := by
  unfold exchangeFrequency; split <;> positivity

private theorem freq_measurable (d : ℝ) (x z : Fin 4 → Spatial) (u t : Fin 4 → ℝ)
    (k : OrderedHopWinding) : Measurable (exchangeFrequency d x z u t k) := by
  change Measurable (fun ν => exchangeFrequency d x z u t k ν)
  simp only [exchangeFrequency,exchangeCurrent,chordCurrent]; split <;> fun_prop

theorem exchange_frequency_mass {d b : ℝ} (hd : 0<d) (hb : 0<b)
    (x z : Fin 4 → Spatial) (u t : Fin 4 → ℝ) (depth : ∀ i,b≤u i) :
    let μ := (Measure.count : Measure OrderedHopWinding).prod (volume : Measure ℝ)
    let f := fun a : OrderedHopWinding×ℝ => exchangeFrequency d x z u t a.1 a.2
    Integrable f μ ∧ Summable (fun k => ∫ ν,f (k,ν)) ∧
      (∫ a,f a ∂μ) = ∑' k, ∫ ν,f (k,ν) := by
  intro μ f
  let δ := fun _ : Fin 3 => d
  let M := ∑ i,‖z i‖
  have mode (k : OrderedHopWinding) : Integrable (fun ν => f (k,ν)) ∧
      (∫ ν,f (k,ν))≤(M^2/2)*weight δ b k := by
    by_cases hk : k=0
    · subst k; simp [f,exchangeFrequency,weight]
    let p := orderedTorusMomentum δ k
    let G := fun ν : ℝ => (ν^2+‖p‖^2)⁻¹
    let K := (exp (-b*‖p‖)*M)^2/(2*π)
    have hp : 0<‖p‖ := hd.trans_le (ordered_torus_gap hd (fun _ => le_rfl) hk)
    have B (i) : exchangeEdgeSize p (z i) (u i)≤exp (-b*‖p‖)*‖z i‖ := by
      unfold exchangeEdgeSize
      apply mul_le_mul _ (transverse_norm_le ..) (norm_nonneg _) (exp_pos _).le
      exact (mul_le_of_le_one_right (exp_pos _).le (segment_norm_le _)).trans
        (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right (depth i) hp.le]))
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => B i)
    rw [←Finset.mul_sum] at sum
    have bd (ν) : f (k,ν)≤K*G ν := by
      have one := pow_le_pow_left₀ (norm_nonneg _) ((exchange_spectral_bounds p x z u t ν).2.trans sum) 2
      simp only [f,exchangeFrequency,if_neg hk]
      apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right one
        (by positivity : 0≤(ν^2+‖p‖^2)⁻¹)) (by positivity : 0≤2*π)).trans_eq
      dsimp only [K,G,M]; ring
    have ig : Integrable G := continueCauchy_integrable hp
    have fi := (ig.const_mul K).mono' (freq_measurable d x z u t k).aestronglyMeasurable
      (ae_of_all _ fun ν => (Real.norm_of_nonneg (freq_nonneg d x z u t k ν)).le.trans (bd ν))
    refine ⟨fi,(integral_mono fi (ig.const_mul K) bd).trans_eq ?_⟩
    have mass := cosine_full hp 0
    simp only [abs_zero,mul_zero,one_mul,cos_zero,exp_zero,mul_one] at mass
    change (∫ ν,G ν)=π/‖p‖ at mass
    rw [integral_const_mul,mass,weight,if_neg hk]
    dsimp only [K,M,p]; rw [mul_pow,←exp_nat_mul]; push_cast
    field_simp
  have nn (k) : 0≤∫ ν,f (k,ν) := integral_nonneg (freq_nonneg d x z u t k)
  have sm := ((weight_sum (δ:=δ) hd (fun _ => le_rfl) hb).1.mul_left (M^2/2)).of_nonneg_of_le nn (fun k => (mode k).2)
  have mf : Measurable f := measurable_from_prod_countable_right (freq_measurable d x z u t)
  have fi : Integrable f μ := (integrable_prod_iff mf.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun k => (mode k).1,integrable_count_iff.mpr (sm.congr fun k => by
      simp only [show ∀ ν,‖f (k,ν)‖=f (k,ν) from fun ν => Real.norm_of_nonneg (freq_nonneg d x z u t k ν),Real.norm_of_nonneg (nn k)])⟩
  refine ⟨fi,sm,?_⟩
  rw [integral_prod f fi,integral_countable' fi.integral_prod_left]
  simp only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul]

/-- The complete, absolutely integrated Maxwell half-variance costs at
least c/√r on the fixed positive-volume family of contractible quadrilaterals,
uniformly in all four visit times and all depths in [r/2,2r]. -/
theorem exchange_variance_floor {d V : ℝ} (hd : 0<d) (hV : 0<V) :
    ∃ r₀>0, ∃ c>0, ∀ r∈Ioc (0:ℝ) r₀, ∀ y∈exchangeWindow, ∀ x : Spatial,
    ∀ u t : Fin 4→ℝ, (∀ i,u i∈Icc (r/2) (2*r)) →
    let X := fun i => x+sqrt r • exchangeStarts y i
    let Z := fun i => sqrt r • exchangeEdges y i
    c/sqrt r≤exchangeHalfVariance d V X Z u t := by
  obtain ⟨R,hR,A,hA,patch⟩ := exchange_physical_patch hd
  refine ⟨R,hR,A*(exp (-4)/8)^2/(8*V),by positivity,?_⟩
  intro r hr y hy x u t depth X Z
  obtain ⟨S,count,good⟩ := patch r hr y hy
  have data := good u (fun i => ⟨(half_pos hr.1).le.trans (depth i).1,(depth i).2⟩)
  have lower := exchange_shell_sum hr.1 (by positivity : 0≤exp (-4)/8) hV (fun _ => d)
    S X Z u t count data
  have sm := (exchange_frequency_mass hd (half_pos hr.1) X Z u t (fun i => (depth i).1)).2.1
  have eqn : (∑ k∈S, let p:=orderedTorusMomentum (fun _ => d) k
      (∫ ν : ℝ, ‖exchangeCurrent p X Z u t ν‖^2*(ν^2+‖p‖^2)⁻¹)/(2*π)) =
      ∑ k∈S,∫ ν,exchangeFrequency d X Z u t k ν := by
    apply Finset.sum_congr rfl
    intro k hk
    have nonzero : k≠0 := by
      intro hz
      have pos := (data k hk).1
      simp [hz,orderedTorusMomentum] at pos
      exact pos rfl
    simp only [exchangeFrequency,if_neg nonzero,integral_div]
  rw [eqn] at lower
  rw [div_div]
  apply lower.trans
  exact div_le_div_of_nonneg_right (sm.sum_le_tsum S (fun k _ => integral_nonneg (freq_nonneg _ _ _ _ _ k))) (by positivity)

end UV.ClosedReturn
