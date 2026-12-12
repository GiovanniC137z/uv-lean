import UV.ContinuationVectorialPole
import UV.AdditionalCarrierCalculus

/-! Complete products on one labelled plane. The two character
projections run through all factors, including any central phases.
Only the directed factors conjugate under a change of character. -/
noncomputable section
open UV.Carrier MeasureTheory
open scoped ComplexConjugate
namespace UV.SectorPlane

theorem Plane.carrier_units {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (diamond : Plane E) (h : Height) (n : ℕ) :
    diamond.poleUnit = diamond.Ghat ∧ ‖(diamond.poleUnit:E)‖ = 1 ∧
    ‖diamond.epsilonVector h‖⁻¹ • diamond.epsilonVector h = (diamond.Ghat:E) ∧
    poleRoot ^ (2*n) = 1 ∧ poleRoot ^ (2*n+1) = poleRoot ∧ directedUnit^2 = -1 := by
  have he : poleRoot ^ 2 = 1 := by
    apply quotientCharacterEquiv.injective
    simp [poleRoot,pow_two]
  have hn : poleRoot^(2*n) = 1 := by rw [pow_mul,he,one_pow]
  refine ⟨rfl,diamond.Ghat.property,diamond.epsilonVector_direction h,hn,by rw [pow_succ,hn,one_mul],?_⟩
  rw [directedUnit,mul_pow,he,mul_one,←map_pow,Complex.I_sq,map_neg,map_one]

theorem directed_iff (A : QuotientCarrier) :
    A = directed (quotientCharacterEquiv A).1 ↔
      (quotientCharacterEquiv A).2 = conj (quotientCharacterEquiv A).1 := by
  rw [←quotientCharacterEquiv.injective.eq_iff]
  simp [directed,Prod.ext_iff]

theorem quotient_parity (A : QuotientCarrier) :
    let p := (quotientCharacterEquiv A).1
    let n := (quotientCharacterEquiv A).2
    A = algebraMap ℂ QuotientCarrier ((p+n)/2) +
      algebraMap ℂ QuotientCarrier ((p-n)/2) * poleRoot := by
  intro p n
  apply quotientCharacterEquiv.injective
  rw [map_add,map_mul,AlgEquiv.commutes,AlgEquiv.commutes]
  change (p,n) = ((p+n)/2,(p+n)/2) + ((p-n)/2,(p-n)/2) * quotientCharacterEquiv poleRoot
  simp [poleRoot,generator,Prod.ext_iff]
  constructor <;> ring

theorem common_product {ι : Type*} (s : Finset ι) (f : ι → QuotientCarrier) :
    ∏ i ∈ s, f i = (∏ i ∈ s, (quotientCharacterEquiv (f i)).1) • projectorPlus +
      (∏ i ∈ s, (quotientCharacterEquiv (f i)).2) • projectorMinus := by
  rw [quotient_character_reconstruction (∏ i ∈ s, f i),map_prod]
  rw [Prod.fst_prod,Prod.snd_prod]

theorem integrated_characters {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g : X → QuotientCarrier} (hg : Integrable g μ) :
    let p := ∫ x, (quotientCharacterEquiv (g x)).1 ∂μ
    let n := ∫ x, (quotientCharacterEquiv (g x)).2 ∂μ
    ((∫ x, g x ∂μ) = directed p ↔ n = conj p) ∧
    ‖∫ x, g x ∂μ‖ = max ‖p‖ ‖n‖ ∧
    (∫ x, g x ∂μ) = algebraMap ℂ QuotientCarrier ((p+n)/2) +
      algebraMap ℂ QuotientCarrier ((p-n)/2) * poleRoot := by
  have he := quotient_character_integral_reconstruction hg
  have ha := directed_iff (∫ x, g x ∂μ)
  have hn := quotient_character_norm (∫ x, g x ∂μ)
  have hp := quotient_parity (∫ x, g x ∂μ)
  rw [he] at ha hn hp
  exact ⟨ha,hn,hp⟩

theorem phase_criterion {ι : Type*} (s : Finset ι) (f : ι → ℂ) (c : ℂ) :
    algebraMap ℂ QuotientCarrier c * (∏ i ∈ s, directed (f i)) =
      directed (c * ∏ i ∈ s, f i) ↔ (∏ i ∈ s, f i) = 0 ∨ c.im = 0 := by
  have hprod : (∏ i ∈ s, directed (f i)) = directed (∏ i ∈ s, f i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [directed_one]
    | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.prod_insert hi,ih,directed_mul]
  rw [hprod,← quotientCharacterEquiv.injective.eq_iff,map_mul,AlgEquiv.commutes]
  let z := ∏ i ∈ s, f i
  simp only [directed,AlgEquiv.apply_symm_apply,star_mul']
  change (c*z,c*star z) = (c*z,star c*star z) ↔ _
  rw [Prod.mk.injEq,and_iff_right rfl,←sub_eq_zero,←sub_mul,mul_eq_zero,sub_eq_zero]
  change c = conj c ∨ conj z = 0 ↔ z = 0 ∨ c.im = 0
  rw [eq_comm (a:=c),Complex.conj_eq_iff_im,map_eq_zero_iff _ (starRingEnd ℂ).injective,or_comm]

end UV.SectorPlane
