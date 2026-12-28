import UV.ExchangeDepthCrossTerm

/-! The exact critical exponent. Two transverse insertions cost two powers of the radius and move the electric order from 110 to 120. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

attribute [local instance] Real.fact_zero_lt_one

def windowVol (ρ : ℝ) := ρ^5 * (ρ^24*(√ρ)^9)
def critical (j : ℕ) := 55+2*j

theorem windowVol_pos {ρ : ℝ} (p : 0<ρ) : 0<windowVol ρ := by unfold windowVol; positivity

theorem critical_identity {ρ : ℝ} (p : 0<ρ) (j : ℕ) (a b c d : ℝ) :
    a*b*c^critical j*d^j =
      ρ^5*ρ^24*a*(b/(√ρ)^3)*(c/√ρ)^critical j*(d*ρ)^j := by
  have h := Real.sqrt_pos.mpr p
  let s := √ρ
  have e : ρ=s^2 := (Real.sq_sqrt p.le).symm
  change _=ρ^5*ρ^24*a*(b/s^3)*(c/s)^critical j*(d*ρ)^j
  rw [e]
  simp only [critical,pow_add,pow_mul,mul_pow,div_pow]
  have ps : 0<s := h
  field_simp
  ring

theorem critical_cost {ρ a b c d A B C D : ℝ} (p : 0<ρ) (j : ℕ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (a' : a≤A) (b' : b/(√ρ)^3≤(√ρ)^9*B) (c' : c/√ρ≤C) (d' : d*ρ≤D) :
    a*b*c^critical j*d^j ≤ windowVol ρ * (A*B*C^critical j*D^j) := by
  rw [critical_identity p]
  have h1 := mul_le_mul_of_nonneg_left a' (by positivity : 0≤ρ^5*ρ^24)
  have h2 := mul_le_mul h1 b' (by positivity) (by have := ha.trans_le a'; positivity)
  have h3 := mul_le_mul h2 (pow_le_pow_left₀ (by positivity) c' (critical j)) (by positivity)
    ((show 0≤ρ^5*ρ^24*a*(b/(√ρ)^3) by positivity).trans h2)
  apply (mul_le_mul h3 (pow_le_pow_left₀ (by positivity) d' j) (by positivity)
    ((mul_nonneg (show 0≤ρ^5*ρ^24*a*(b/(√ρ)^3) by positivity)
      (pow_nonneg (show 0≤c/√ρ by positivity) _)).trans h3)).trans_eq
  unfold windowVol
  ring

theorem heat_patch {κ : ℝ} (hk : 0<κ) :
    ∃ b>0, ∀ {ρ : ℝ},0<ρ → ∀ y∈exchangeWindow, ∀ u : Fin 4→ℝ, (∀ i,u i∈Icc (ρ/2) (2*ρ)) →
    b/(√ρ)^3 ≤ (√ρ)^9 * ∏ i,twoBandDisplacementDensity (sqrt (κ*u i)) (√ρ • exchangeEdges y i) := by
  obtain ⟨b,hb,heat⟩ := exchange_heat_window hk 6
  refine ⟨b,hb,?_⟩
  intro ρ hρ y hy u depths
  have z := heat hρ (fun i => u i/ρ) (exchangeEdges y) (fun i =>
    ⟨(le_div_iff₀ hρ).mpr (by linarith [(depths i).1]),
      (div_le_iff₀ hρ).mpr (by linarith [(depths i).2])⟩) (exchange_length_bound hy)
  have cancel (i) : ρ*(u i/ρ)=u i := by field_simp
  simpa only [cancel] using z

theorem point_floor (hT : 0<T) {L : ℝ} (hL : 0<L) (hk : 0<κ) (hm : 0<m) (ℓ : ℤ) (j : ℕ) :
    ∃ R>0, ∃ C>0, ∀ ρ∈Ioc (0:ℝ) R, ∀ q : Cross T, q∈ordered T →
      wind q=0 → base q∈exchangeBaseWindow L →
      (∃ y∈exchangeWindow, shape q=√ρ • y) →
      stopAt q-beginAt q≤6*ρ^8 →
      (∀ v∈Icc (beginAt q) (stopAt q),(path q).val v∈Icc (ρ/2) (2*ρ)) →
      ∀ flip : Bool,C ≤ windowVol ρ *
        crossedTerm hT L κ m ℓ (exchangeSineProbe L T) flip (critical j) j q := by
  let δ := 2*π/L
  have hδ : 0<δ := by unfold δ; positivity
  obtain ⟨r₁,p₁,c,hc,variance⟩ := exchange_variance_floor hδ (pow_pos hL 3)
  obtain ⟨r₂,p₂,probe⟩ := exchange_probe_floor hL
  obtain ⟨b,hb,heat⟩ := heat_patch hk
  let a := exp (-(4*m*T))*exp (-6144*(ℓ:ℝ)^2)
  have ha : 0<a := by unfold a; positivity
  refine ⟨min r₁ r₂,lt_min p₁ p₂,a*b*c^critical j*(δ/4)^j,by positivity,?_⟩
  intro ρ hρ q hq w hx e short ok flip
  obtain ⟨y,hy,shape_eq⟩ := e
  have p := hρ.1
  have depths (i : Fin 4) : depth flip q i∈Icc (ρ/2) (2*ρ) :=
    ok _ (in_span hq flip i)
  apply critical_cost p j ha hb hc (by positivity)
  · exact mul_le_mul (mass_cap hq hm) (crossed_clock_floor hq p short ℓ ok) (exp_nonneg _) (exp_nonneg _)
  · rw [spatial,step_scale L w shape_eq]
    exact heat p y hy (depth flip q) depths
  · have v := variance ρ ⟨p,hρ.2.trans (min_le_left ..)⟩ y hy (base q)
      (depth flip q) (crossTime flip q) depths
    unfold crossedCost crossedPhoton
    rw [start_scale shape_eq,step_scale L w shape_eq]
    exact v.trans (le_add_of_nonneg_right (gaussAction_nn _ (pow_pos hL 3) ..))
  · unfold crossedProbe
    rw [start_scale shape_eq,step_scale L w shape_eq]
    exact probe ρ ⟨p,hρ.2.trans (min_le_right ..)⟩ y hy (base q) hx
      (boundedTime hT flip q) (depth flip q) (fun i => ⟨(half_pos p).le.trans (depths i).1,(depths i).2⟩)

end UV.BandExchange
