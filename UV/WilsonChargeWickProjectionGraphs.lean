import UV.WilsonChargeWickProjectionRemainders
import UV.WilsonChargeOpenJetsWiener

/-! A joint absolute estimate for the mixed closed/open Wilson Fourier
words from a fixed photon pairing and individual charge-jet placement. -/
noncomputable section
namespace UV.WilsonCharge
open Classical MeasureTheory Finset Set UnitAddTorus UV.WilsonWiener UV.FurtherCurvatureShell
open scoped ENNReal Matrix.Norms.L2Operator
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private theorem scale_family {P K : Type} {F : P→K→Chart→DiracMatrix}
    (hf : LengthSpinFamilyBound F) (z : ℂ) :
    LengthSpinFamilyBound (fun p k h => z • F p k h) := by
  obtain ⟨D,fin,f⟩ := hf
  refine ⟨ENNReal.ofReal ‖z‖*D,ENNReal.mul_lt_top ENNReal.ofReal_lt_top fin,fun p => ?_⟩
  obtain ⟨G,B,rep,total,read⟩ := f p
  refine ⟨fun k x => z • G k x,fun k => ‖z‖*B k,fun k => (rep k).scale z,?_,fun k h box => congrArg (z • ·) (read k h box)⟩
  simp_rw [ENNReal.ofReal_mul (norm_nonneg _)]
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_left' total _

/-- The principal one-visit translations in the length Fourier coefficient:
the dual test carries the opposite frequency to the signed incoming
charged phases in the integrand. -/
def principalCellPhase (r : Fin 4→ℕ) (dir : (j : Fin 4)→Fin (r j)→Bool)
    (k : (j : Fin 4)→Fin (r j)→Frequency) (off : Frequency) (h : Chart) : ℂ :=
  ∏ j,(∏ a,wilsonMarkCharacter (wilsonHopSign (dir j a)*(k j a j)) (h j))*wilsonMarkCharacter (off j) (h j)

theorem principal_translation_coefficient (F : Symbol) (r : Fin 4→ℕ) (dir : (j : Fin 4)→Fin (r j)→Bool)
    (k : (j : Fin 4)→Fin (r j)→Frequency) (off : Frequency) :
    mFourierCoeff F (fun j => signedFrequency j (fun a => !(dir j a)) (k j) (-(off j)))=
      ∫ x,principalCellPhase r dir k off (cellLength x) • F x := by
  unfold mFourierCoeff
  apply integral_congr_ae
  filter_upwards with x
  apply congrArg (· • F x)
  let z := fun j => signedFrequency j (fun a => !(dir j a)) (k j) (-(off j))
  change mFourier (-z) x=_
  calc
    _ = mFourier (-z) (lengthPoint (cellLength x)) := congrArg _ (cell_read x).2.symm
    _ = _ := by
      unfold mFourier principalCellPhase
      change (∏ j, fourier (-(z j)) (lengthPoint (cellLength x) j))=_
      apply prod_congr rfl; intro j _
      have sign (a : Fin (r j)) : -(if !(dir j a) then k j a j else -(k j a j))=
          wilsonHopSign (dir j a)*(k j a j) := by cases dir j a <;> simp [wilsonHopSign]
      have freq : -(z j)=(∑ a,wilsonHopSign (dir j a)*(k j a j))+off j := by
        simp only [z,signedFrequency,neg_add_rev,neg_neg,←sum_neg_distrib,sign,add_comm]
      have wave (a : ℤ) : fourier a (lengthPoint (cellLength x) j)=wilsonMarkCharacter a (cellLength x j) := by
        rw [wave_on_lengthPoint]; simp only [wilsonMarkCharacter,Complex.ofReal_mul,Complex.ofReal_intCast]
      rw [freq,wave,wilson_mark_character_add]
      simp only [wilsonMarkCharacter,Int.cast_sum,Finset.sum_mul,Complex.exp_sum]

/-- All circulations in one fixed term of the Wilson graph expansion.
Principal one-visit loops are labelled by their signed directions. The
other charged routes consist of long closed traces, the subtracted
one-visit traces and arbitrary finite open chains ending on square-
summable external packets. Every photon is contracted through its two
oriented segment factors and the physical transverse matrix. All terms
see one set of four lengths, one vacuum weight and one marked depth.
The boolean predicate can enforce the actual local momentum transfers. -/
theorem mixed_open_closed_wick_absolute {m w d : ℝ} (hm : 0<m) (hw : 0≤w) (hd : 0<d)
    (ρ : Fin 4→ℝ→ℝ) (sm : ∀ j,ContDiff ℝ (⊤:ℕ∞) (ρ j)) (hs : ∀ j,Function.support (ρ j)⊆Icc (1:ℝ) 2)
    {u v o b : ℕ} (n : Fin u→ℕ) (axis : (a : Fin u)→Fin (n a+2)→Fin 4) (dir : (a : Fin u)→Fin (n a+2)→Bool)
    (off cin : (Fin b→Frequency)→(a : Fin u)→Fin (n a+2)→TorusMode)
    (axisR : Fin v→Fin 4) (dirR : Fin v→Bool) (offR cinR : (Fin b→Frequency)→Fin v→TorusMode)
    (len : Fin o→ℕ) (U V : Fin o→ChargedSpace)
    (axisO : (a : Fin o)→Fin (len a)→Fin 4) (dirO : (a : Fin o)→Fin (len a)→Bool)
    (offO cinO : (a : Fin o)→(Fin b→Frequency)→Fin (len a)→TorusMode)
    (left right : (a : Fin o)→(Fin b→Frequency)→TorusMode)
    (r : Fin 4→ℕ) (σ : (j : Fin 4)→Fin (r j)→Bool) (i j : Fin b→Fin 4) (s t ε : Fin b→Bool)
    (q : (Fin b→Frequency)→(((Fin u→TorusMode)×(Fin v→TorusMode))×(Fin o→OpenRoute))→Frequency)
    (keep : (Fin b→Frequency)→(((Fin u→TorusMode)×(Fin v→TorusMode))×(Fin o→OpenRoute))→((a : Fin 4)→Fin (r a)→Frequency)→Bool) :
    let openWord := fun a p k h => cellOpenChain m w (U a) (V a) (axisO a) (dirO a) (offO a p) (cinO a p) (left a p) (right a p) k h
    let spin := fun p (k : ((Fin u→TorusMode)×(Fin v→TorusMode))×(Fin o→OpenRoute)) h =>
      (cellSpinTraces m w n axis dir (off p) (cin p) k.1.1 h*
        cellRemainderLoops m w axisR dirR (offR p) (cinR p) k.1.2 h)*(List.ofFn (fun a => openWord a p (k.2 a) h)).prod
    let jet := (-Complex.I)^(2*b)*(-2*(w:ℂ))^(∑ a,r a)
    let cell := fun H (p : Fin b→Frequency) k x => realSpin (preparedVacuum m w ρ x)*
      ((jet • spin p k (cellLength x))*
        ((∏ a,cellWickAmplitude H (cellLength x) (i a) (j a) (s a) (t a) (ε a) (p a)) • (1:DiracMatrix)))
    (∫⁻ H in Ioi (0:ℝ),∑' p,∑' k,∑' l : (a : Fin 4)→Fin (r a)→Frequency,
      if keep p k l then ENNReal.ofReal ‖∫ x, principalCellPhase r σ l (q p k) (cellLength x) • cell H p k x‖*
        ∏ a,∏ z,ENNReal.ofReal ((wilsonPrincipal m w (l a z))⁻¹) else 0 ∂wilsonNormalReturnMeasure d)<⊤ := by
  intro openWord spin jet cell
  have chains a : LengthSpinFamilyBound (openWord a) :=
    open_chain_length_family hm hw (U a) (V a) (axisO a) (dirO a) (offO a) (cinO a) (left a) (right a)
  have all : LengthSpinFamilyBound spin := long_remainder_spectator_family hm hw n axis dir off cin axisR dirR offR cinR
    (LengthSpinFamilyBound.ordered openWord chains)
  let negDir := fun j a => !(σ j a)
  let negOff := fun p k => -(q p k)
  have H := physical_family_wick_absolute hm hw hd ρ sm hs r i j s t ε _ (scale_family all jet) negDir negOff keep
  change (∫⁻ H in Ioi (0:ℝ),∑' p,∑' k,∑' l : (a : Fin 4)→Fin (r a)→Frequency,
    if keep p k l then ENNReal.ofReal ‖mFourierCoeff (cell H p k) (fun a => signedFrequency a (fun z => !(σ a z)) (l a) (-(q p k a)))‖*
      ∏ a,∏ z,ENNReal.ofReal ((wilsonPrincipal m w (l a z))⁻¹) else 0 ∂wilsonNormalReturnMeasure d)<⊤ at H
  simpa only [principal_translation_coefficient] using H

end UV.WilsonCharge
