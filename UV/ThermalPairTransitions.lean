import UV.ThermalPairPhotonWeight
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! The common thermal factor in the photon and current Lehmann measures.
Zero gaps contribute only to the static coefficient and are omitted. -/
noncomputable section
namespace UV.ThermalPair
open Real Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

abbrev Upward {ι : Type*} (E : ι → ℝ) := {ij : ι × ι // E ij.1 < E ij.2}

def gap {ι : Type*} {E : ι → ℝ} (ij : Upward E) := E ij.val.2 - E ij.val.1

/-- Gibbs weights for positive transitions of a Hermitian observable,
with spectral variable s=(E_high−E_low)². -/
def gibbsFactor {ι : Type*} {E : ι → ℝ} (β Z : ℝ) (ij : Upward E) :=
  2*gap ij*(exp (-β*E ij.val.1)-exp (-β*E ij.val.2))/Z

def gibbsSpectrum {ι : Type*} (β Z : ℝ) (E : ι → ℝ) (A : ι → ι → ℂ) : Measure ℝ :=
  Measure.sum fun ij : Upward E =>
    ENNReal.ofReal (gibbsFactor β Z ij * ‖A ij.val.1 ij.val.2‖^2) •
      Measure.dirac (gap ij^2)

theorem gibbs_factor_pos {ι : Type*} {β Z : ℝ} (hβ : 0<β) (hZ : 0<Z)
    {E : ι → ℝ} (ij : Upward E) : 0<gibbsFactor β Z ij := by
  have hg : 0<gap ij := sub_pos.mpr ij.property
  have h := exp_lt_exp.mpr (mul_lt_mul_of_neg_left ij.property (neg_neg_of_pos hβ))
  exact div_pos (mul_pos (by positivity) (sub_pos.mpr h)) hZ

private theorem weighted_atom (x : ℝ) (f : ℝ → ℝ≥0∞) :
    (Measure.dirac x).withDensity f = f x • Measure.dirac x := by
  classical
  ext s hs
  rw [withDensity_apply _ hs, setLIntegral_dirac _ s,Measure.smul_apply,dirac_apply' _ hs]
  by_cases hx : x∈s <;> simp [hx,Set.indicator]

/-- Matrix elements of the double oscillator commutator determine equality
of measures on *all* Borel energy windows, including atoms and coincidences. -/
theorem transition_measure_identity {ι : Type*} {β Z : ℝ} (hβ : 0<β) (hZ : 0<Z)
    (E : ι → ℝ) (k c : ℝ) (A J : ι → ι → ℂ)
    (h : ∀ ij : Upward E, (((gap ij)^2-k^2:ℝ):ℂ)*A ij.val.1 ij.val.2 =
        (c:ℂ)*J ij.val.1 ij.val.2) :
    (gibbsSpectrum β Z E A).withDensity (fun s => ENNReal.ofReal ((s-k^2)^2)) =
      ENNReal.ofReal (c^2) • gibbsSpectrum β Z E J := by
  have weight (ij : Upward E) :
      (gibbsFactor β Z ij*‖A ij.val.1 ij.val.2‖^2)*((gap ij)^2-k^2)^2 =
      c^2*(gibbsFactor β Z ij*‖J ij.val.1 ij.val.2‖^2) := by
    have normsq := congrArg (fun z : ℂ => ‖z‖^2) (h ij)
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at normsq
    linear_combination gibbsFactor β Z ij * normsq
  unfold gibbsSpectrum
  rw [withDensity_sum]
  ext s hs
  rw [Measure.smul_apply,Measure.sum_apply _ hs,Measure.sum_apply _ hs,smul_eq_mul,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro ij
  rw [withDensity_smul_measure,weighted_atom]
  simp only [Measure.smul_apply,smul_eq_mul,←mul_assoc]
  congr 1
  rw [←ENNReal.ofReal_mul (mul_nonneg (gibbs_factor_pos hβ hZ ij).le (sq_nonneg _)),
    ←ENNReal.ofReal_mul (sq_nonneg c),weight]

/-- A nonzero upward current matrix element forces positive photon mass
off the free shell at nonzero coupling. Degenerate eigenspaces and multiple
transitions with the same squared gap need no disjointness convention. -/
theorem photon_mass_off_shell {ι : Type*} {β Z c : ℝ} (hβ : 0<β) (hZ : 0<Z) (hc : c≠0)
    (E : ι → ℝ) (k : ℝ) (A J : ι → ι → ℂ)
    (h : ∀ ij : Upward E, (((gap ij)^2-k^2:ℝ):ℂ)*A ij.val.1 ij.val.2 =
        (c:ℂ)*J ij.val.1 ij.val.2) (ij : Upward E) (hj : J ij.val.1 ij.val.2≠0) :
    0 < gibbsSpectrum β Z E A (({k^2} : Set ℝ)ᶜ) := by
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) hj
  have hprod := (h ij).trans_ne hn
  have ha := right_ne_zero_of_mul hprod
  have hgap : gap ij^2≠k^2 := sub_ne_zero.mp (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hprod))
  let S := ({k^2} : Set ℝ)ᶜ
  have hs : MeasurableSet S := (measurableSet_singleton _).compl
  classical
  change 0 < (gibbsSpectrum β Z E A) S
  rw [gibbsSpectrum,Measure.sum_apply _ hs]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum ij)
  rw [Measure.smul_apply,dirac_apply' _ hs,Set.indicator_of_mem (show gap ij^2∈S from hgap),Pi.one_apply,smul_eq_mul,mul_one]
  exact ENNReal.ofReal_pos.mpr (mul_pos (gibbs_factor_pos hβ hZ _) (sq_pos_of_pos (norm_pos_iff.mpr ha)))

/-- The resolvent excess equals an integral of a nonnegative function under
the unit-mass and first-moment sum rules. No second moment is needed. -/
theorem centered_resolvent_identity {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {a x : ℝ}
    (hx : 0<x) (ha : 0≤a) (hs : ∀ᵐ s ∂ρ, 0≤s) (hi : Integrable (fun s : ℝ => s) ρ)
    (hm : ∫ s, s ∂ρ = a) :
    let G := ∫ s, (x+s)⁻¹ ∂ρ
    Integrable (fun s => (s-a)^2/(x+s)) ρ ∧
      (x+a)^2*(G-(x+a)⁻¹) = ∫ s, (s-a)^2/(x+s) ∂ρ := by
  intro G
  have hxa : 0<x+a := add_pos_of_pos_of_nonneg hx ha
  let f := fun s : ℝ => (s-a)^2/(x+s)
  let d := fun s : ℝ => (x+a)^2*(x+s)⁻¹+s-(x+2*a)
  have alg (s : ℝ) (hh : 0≤s) : f s = d s := by
    dsimp [f,d]; field_simp [(add_pos_of_pos_of_nonneg hx hh).ne']; ring
  have inv_int : Integrable (fun s : ℝ => (x+s)⁻¹) ρ := by
    apply (integrable_const (μ := ρ) (x⁻¹)).mono' ((measurable_const.add measurable_id).inv.aestronglyMeasurable)
    filter_upwards [hs] with s h
    change ‖(x+s)⁻¹‖ ≤ x⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (add_nonneg hx.le h))]
    exact inv_anti₀ hx (le_add_of_nonneg_right h)
  have dm := inv_int.const_mul ((x+a)^2)
  have di : Integrable d ρ := (dm.add hi).sub (integrable_const _)
  have feq : f =ᵐ[ρ] d := hs.mono alg
  have fi := di.congr feq.symm
  have val : (∫ s, f s ∂ρ) = (x+a)^2*(G-(x+a)⁻¹) := by
    rw [integral_congr_ae feq]
    dsimp only [d]
    rw [integral_sub (f := fun s => (x+a)^2*(x+s)⁻¹+s) (g := fun _ => x+2*a)
      (dm.add hi) (integrable_const _),integral_add dm hi,
      integral_const_mul,hm,integral_const]
    simp only [measureReal_univ_eq_one,one_smul]
    change (x+a)^2*G+a-(x+2*a) = _
    field_simp [hxa.ne']; ring
  exact ⟨fi,val.symm⟩

/-- Measured spectral mass at distance at least δ from the free squared
energy forces an explicit excess at each positive squared frequency.
A compact interval of upper endpoint U is a special case of the set I. -/
theorem separated_mass_resolvent_bound {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {a x δ U : ℝ}
    (hx : 0<x) (ha : 0≤a) (hδ : 0≤δ) (hU : 0≤U)
    (hs : ∀ᵐ s ∂ρ, 0≤s) (hi : Integrable (fun s : ℝ => s) ρ) (hm : ∫ s, s ∂ρ = a)
    {I : Set ℝ} (hI : MeasurableSet I) (sep : ∀ s∈I, δ ≤ |s-a|) (cap : ∀ s∈I, s≤U) :
    δ^2*ρ.real I / ((x+a)^2*(x+U)) ≤ (∫ s, (x+s)⁻¹ ∂ρ) - (x+a)⁻¹ := by
  obtain ⟨fi,eq⟩ := centered_resolvent_identity hx ha hs hi hm
  let c := δ^2/(x+U)
  have posU := add_pos_of_pos_of_nonneg hx hU
  have lower : I.indicator (fun _ => c) ≤ᵐ[ρ] fun s => (s-a)^2/(x+s) := by
    filter_upwards [hs] with s h
    by_cases mem : s∈I
    · rw [Set.indicator_of_mem mem]
      have sq : δ^2 ≤ (s-a)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hδ (sep s mem) 2
      exact (div_le_div_of_nonneg_right sq posU.le).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (add_pos_of_pos_of_nonneg hx h) (add_le_add_left (cap s mem) x))
    · rw [Set.indicator_of_notMem mem]
      exact div_nonneg (sq_nonneg _) (add_nonneg hx.le h)
  have bound := integral_mono_ae ((integrable_const c).indicator hI) fi lower
  rw [integral_indicator_const _ hI,smul_eq_mul,←eq] at bound
  have hxa := add_pos_of_pos_of_nonneg hx ha
  rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hxa) posU)]
  have mul := (div_le_iff₀ posU).mp (show ρ.real I*δ^2/(x+U) ≤ _ from by simpa only [c,mul_div_assoc] using bound)
  linarith only [mul]

/-- The Stieltjes covariance of a genuinely spread photon spectrum strictly
exceeds its single-shell value at every positive squared frequency. The
difference is exactly the resolvent-weighted squared displacement. -/
theorem spread_resolvent {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {k x : ℝ}
    (hx : 0<x) (hs : ∀ᵐ s ∂ρ, 0≤s) (hi : Integrable (fun s : ℝ => s) ρ)
    (hm : ∫ s, s ∂ρ = k^2) (hoff : 0<ρ (({k^2} : Set ℝ)ᶜ)) :
    let G := ∫ s, (x+s)⁻¹ ∂ρ
    (x+k^2)⁻¹ < G ∧
      (x+k^2)^2*(G-(x+k^2)⁻¹) = ∫ s, (s-k^2)^2/(x+s) ∂ρ := by
  intro G
  let a := k^2
  have hxa : 0<x+a := add_pos_of_pos_of_nonneg hx (sq_nonneg _)
  let f := fun s : ℝ => (s-a)^2/(x+s)
  obtain ⟨fi,val⟩ := centered_resolvent_identity hx (sq_nonneg k) hs hi hm
  have pos : 0<∫ s, f s ∂ρ := by
    apply (integral_pos_iff_support_of_nonneg_ae (hs.mono fun s hh =>
      div_nonneg (sq_nonneg _) (add_nonneg hx.le hh)) fi).mpr
    have hsupport : Function.support f =ᵐ[ρ] ({a} : Set ℝ)ᶜ := by
      filter_upwards [hs] with s hh
      apply propext
      change ((s-a)^2/(x+s)≠0) ↔ s≠a
      simp [(add_pos_of_pos_of_nonneg hx hh).ne',sub_ne_zero]
    rwa [measure_congr hsupport]
  refine ⟨?_,val⟩
  rw [←val] at pos
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (sq_pos_of_pos hxa)).mp pos)

/-- An off-shell transition and the two sum rules force actual spectral
mass on each side of the free energy. There may also be mass at the shell. -/
theorem mass_on_both_sides {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (a : ℝ)
    (hs : ∀ᵐ s ∂ρ, 0<s) (hi : Integrable (fun s : ℝ => s) ρ)
    (hm : ∫ s, s ∂ρ = a) (hoff : 0<ρ (({a} : Set ℝ)ᶜ)) :
    0<ρ (Ioo 0 a) ∧ 0<ρ (Ioi a) := by
  have spread : ¬ (∀ᵐ s ∂ρ, s=a) := by
    intro h
    apply hoff.ne'
    exact ae_iff.mp h
  have hleft : 0<ρ (Iio a) := by
    by_contra! h
    have above : ∀ᵐ s ∂ρ, a≤s := by
      rw [ae_iff]; simpa only [not_le] using le_antisymm h bot_le
    have zero : ∫ s, s-a ∂ρ = 0 := by simp [integral_sub hi (integrable_const a),hm]
    have eq := (integral_eq_zero_iff_of_nonneg_ae (above.mono (fun s hh => sub_nonneg.mpr hh))
      (hi.sub (integrable_const a))).mp zero
    exact spread (eq.mono fun s e => sub_eq_zero.mp e)
  have hright : 0<ρ (Ioi a) := by
    by_contra! h
    have below : ∀ᵐ s ∂ρ, s≤a := by
      rw [ae_iff]; simpa only [not_le] using le_antisymm h bot_le
    have zero : ∫ s, a-s ∂ρ = 0 := by simp [integral_sub (integrable_const a) hi,hm]
    have eq := (integral_eq_zero_iff_of_nonneg_ae (below.mono (fun s hh => sub_nonneg.mpr hh))
      ((integrable_const a).sub hi)).mp zero
    exact spread (eq.mono fun s e => (sub_eq_zero.mp e).symm)
  have heq : Ioo 0 a =ᵐ[ρ] Iio a := by
    filter_upwards [hs] with s h
    apply propext
    exact and_iff_right h
  exact ⟨(measure_congr heq).symm ▸ hleft,hright⟩

open scoped ComplexInnerProductSpace

/-- The common invariant domain can be an incomplete pre-Hilbert space.
Symmetry of its Hamiltonian and the eigenvector equations determine the
matrix elements of the commutator without a bounded-operator hypothesis. -/
theorem eigen_commutator {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    (H X : D →ₗ[ℂ] D) (hsym : H.IsSymmetric) {u v : D} {a b : ℝ}
    (hu : H u = (a:ℂ) • u) (hv : H v = (b:ℂ) • v) :
    ⟪u,(H.comp X-X.comp H) v⟫ = ((a-b:ℝ):ℂ)*⟪u,X v⟫ := by
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,inner_sub_right,←hsym u (X v),hu,hv,
    map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.ofReal_sub]
  ring

/-- The operator double commutator on the spectral core implies the exact
measure identity. A single nonzero upward current transition suffices for
the off-shell mass at nonzero coupling. -/
theorem oscillator_transition_spectrum {D ι : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    {β Z : ℝ} (hβ : 0<β) (hZ : 0<Z) (k c : ℝ)
    (H X J : D →ₗ[ℂ] D) (hsym : H.IsSymmetric) (u : ι → D) (E : ι → ℝ)
    (hu : ∀ i, H (u i) = (E i:ℂ) • u i)
    (hcomm : let Y := H.comp X-X.comp H
      H.comp Y-Y.comp H = ((k^2:ℝ):ℂ) • X + (c:ℂ) • J) :
    let x := fun i j => ⟪u i,X (u j)⟫
    let j := fun i l => ⟪u i,J (u l)⟫
    (gibbsSpectrum β Z E x).withDensity (fun s => ENNReal.ofReal ((s-k^2)^2)) =
        ENNReal.ofReal (c^2) • gibbsSpectrum β Z E j ∧
      (c≠0 → ∀ z : Upward E, j z.val.1 z.val.2≠0 →
        0 < gibbsSpectrum β Z E x (({k^2} : Set ℝ)ᶜ)) := by
  intro x j
  have entry (z : Upward E) : (((gap z)^2-k^2:ℝ):ℂ)*x z.val.1 z.val.2=(c:ℂ)*j z.val.1 z.val.2 := by
    let Y := H.comp X-X.comp H
    have h := eigen_commutator H Y hsym (hu z.val.1) (hu z.val.2)
    have e := eigen_commutator H X hsym (hu z.val.1) (hu z.val.2)
    change ⟪u z.val.1,Y (u z.val.2)⟫ = _ at e
    change H.comp Y-Y.comp H = _ at hcomm
    rw [hcomm,e] at h
    simp only [LinearMap.add_apply,LinearMap.smul_apply,inner_add_right,inner_smul_right,
      Complex.ofReal_sub,Complex.ofReal_pow] at h
    dsimp [gap,x,j]
    push_cast
    linear_combination -h
  exact ⟨transition_measure_identity hβ hZ E k c x j entry, fun hc z hj =>
    photon_mass_off_shell hβ hZ hc E k x j entry z hj⟩

end UV.ThermalPair
