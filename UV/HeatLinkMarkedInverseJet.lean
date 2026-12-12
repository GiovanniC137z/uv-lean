import UV.HeatLinkWardPhysicalReturn
import UV.ContinueWilsonPolygonVariations

/-! Square-free source jets of the continuum heat-link Dirac inverse. Each
basis index is a subset of the labelled external modes already inserted.
The strictly advancing part is nilpotent, at every mass and momentum. -/
noncomputable section

open MeasureTheory Real Set UV.SectorPlane
open scoped Classical Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks

variable {r : ℕ}

/-- Integral of one physical straight-link contact on a carrier plane wave.
A source derivative uses every label in S exactly once. -/
def markedSourceHop (σ : ℝ) (u : Fin r → UnitVector OSFourSpace) (p : Fin r → OSFourSpace)
    (S : Finset (Fin r)) (k : OSFourSpace) : DiracMatrix :=
  ∫ z, (phase k z * ∏ j ∈ S,chordLeg (u j) (p j) 0 z) • spinKernel σ z

private theorem link_deriv (c : ℂ) (M t : Fin r → ℂ) (i : Fin r) :
    HasDerivAt (fun b : ℂ => c * Complex.exp (∑ j, ((t + Pi.single i b : Fin r → ℂ) j) * M j))
      (M i*(c*Complex.exp (∑ j,t j*M j))) 0 := by
  have hs (b : ℂ) : (∑ j, (t + Pi.single i b : Fin r → ℂ) j * M j) = (∑ j,t j*M j) + b*M i := by
    simp [Pi.add_apply,add_mul,Finset.sum_add_distrib,Pi.single_apply,ite_mul]
  simp_rw [hs]
  have h := (((hasDerivAt_id (0:ℂ)).mul_const (M i)).const_add (∑ j,t j*M j)).cexp.const_mul c
  simpa only [id_eq,one_mul,zero_mul,mul_zero,add_zero,mul_assoc,mul_left_comm,mul_comm] using h

private theorem link_source_jet (u : Fin r → UnitVector OSFourSpace) (p : Fin r → OSFourSpace)
    (l : List (Fin r)) (x z : OSFourSpace) (t : Fin r → ℂ) :
    wilsonModeVariation l (fun a => planeWilson u p a x z 1) t =
      (l.map (fun j => chordLeg (u j) (p j) x z)).prod * planeWilson u p t x z 1 := by
  induction l generalizing t with
  | nil => simp [wilsonModeVariation]
  | cons i l ih =>
    simp only [wilsonModeVariation,ih,List.map_cons,List.prod_cons]
    unfold planeWilson
    simp only [Complex.ofReal_one,one_mul]
    rw [mul_assoc]
    exact (link_deriv _ (fun j => chordLeg (u j) (p j) x z) t i).deriv

/-- The entry kernel is obtained by mixed variation of the actual
unexpanded Wilson exponential before Fourier integration. -/
theorem markedSourceHop_variation (σ : ℝ) (u : Fin r → UnitVector OSFourSpace) (p : Fin r → OSFourSpace)
    (S : Finset (Fin r)) (k : OSFourSpace) :
    markedSourceHop σ u p S k = ∫ z, (phase k z *
      wilsonModeVariation S.toList (fun a => planeWilson u p a 0 z 1) 0) • spinKernel σ z := by
  simp only [link_source_jet]
  simp [markedSourceHop,planeWilson]

/-- Columns correspond to incoming modes after inserting the subset S.
Rows T contain the effect of inserting precisely the new labels T∖S. -/
abbrev SourceJetMatrix (r : ℕ) := Matrix (Finset (Fin r)) (Finset (Fin r)) DiracMatrix

def markedSourceFree (m σ : ℝ) (p : Fin r → OSFourSpace) (k : OSFourSpace) : SourceJetMatrix r :=
  Matrix.diagonal fun S => (m:ℂ) • (1:DiracMatrix) + kinetic σ (k+∑ j∈S,p j)

def markedSourceFreeInverse (m σ : ℝ) (p : Fin r → OSFourSpace) (k : OSFourSpace) : SourceJetMatrix r :=
  Matrix.diagonal fun S => propagator m σ (k+∑ j∈S,p j)

def markedSourcePerturbation (σ : ℝ) (u : Fin r → UnitVector OSFourSpace) (p : Fin r → OSFourSpace)
    (k : OSFourSpace) : SourceJetMatrix r :=
  fun T S => if S ⊂ T then markedSourceHop σ u p (T\S) (k+∑ j∈S,p j) else 0

theorem free_symbol_isUnit {m : ℝ} (hm : 0<m) (σ : ℝ) (k : OSFourSpace) :
    IsUnit ((m:ℂ) • (1:DiracMatrix) + kinetic σ k) := by
  let w := exp (-(σ^2*‖k‖^2)) • k
  have hs : (m:ℂ) • (1:DiracMatrix) + kinetic σ k = freeDiracSymbol m w := by
    change _ = compressedCliffordVertex w + (m:ℂ) • (1:DiracMatrix)
    rw [add_comm,kinetic]
    exact congrArg (· + (m:ℂ) • (1:DiracMatrix)) (map_smul compressedCliffordVertex _ _).symm
  rw [hs]
  exact Matrix.isUnit_of_right_inverse (freeDiracSymbol_mul_propagator hm w)

theorem free_blocks {m : ℝ} (hm : 0<m) (σ : ℝ) (p : Fin r → OSFourSpace) (k : OSFourSpace) :
    markedSourceFree m σ p k * markedSourceFreeInverse m σ p k = 1 ∧
    markedSourceFreeInverse m σ p k * markedSourceFree m σ p k = 1 := by
  unfold markedSourceFree markedSourceFreeInverse
  have hf (q : OSFourSpace) : ((m:ℂ) • (1:DiracMatrix) + kinetic σ q)*propagator m σ q = 1 ∧
      propagator m σ q*((m:ℂ) • (1:DiracMatrix) + kinetic σ q) = 1 := by
    have hu := free_symbol_isUnit hm σ q
    obtain ⟨v,hv⟩ := hu
    simp only [propagator, Matrix.nonsing_inv_eq_ringInverse, ←hv, Ring.inverse_unit, Units.mul_inv,
      Units.inv_mul,and_self]
  simp only [Matrix.diagonal_mul_diagonal,(hf _).1,(hf _).2,Matrix.diagonal_one,and_self]

/-- A sequence of j nonempty insertions increases the number of used
labels by at least j. This bounds the exact resolvent expansion by r. -/
private theorem strict_support (A : SourceJetMatrix r)
    (hs : ∀ T S, S.card ≥ T.card → A T S=0) (j : ℕ) :
    ∀ T S : Finset (Fin r), T.card < S.card+j → (A^j) T S = 0 := by
  induction j with
  | zero =>
    intro T S h
    have hn : T≠S := by intro e; subst T; omega
    simp [hn]
  | succ j ih =>
    intro T S h
    rw [pow_succ,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro U _
    by_cases hU : S.card≥U.card
    · rw [hs U S hU,mul_zero]
    · rw [ih T U (by omega),zero_mul]

/-- An exact finite geometric inverse of the jet matrix of the massive
continuum charged source. This is the mixed finite-order inverse, for
arbitrary physical polarizations and off-conservation external momenta. -/
theorem marked_source_inverse_unit {m : ℝ} (hm : 0<m) (σ : ℝ)
    (u : Fin r → UnitVector OSFourSpace) (p : Fin r → OSFourSpace) (k : OSFourSpace) :
    let D := markedSourceFree m σ p k
    let R := markedSourceFreeInverse m σ p k
    let H := markedSourcePerturbation σ u p k
    let X := -(R*H)
    X^(r+1)=0 ∧ IsUnit (D+H) ∧ Ring.inverse (D+H) = (∑ j ∈ Finset.range (r+1),X^j)*R := by
  intro D R H X
  have hDR : D*R=1 := (free_blocks hm σ p k).1
  have hRD : R*D=1 := (free_blocks hm σ p k).2
  have hs (T S : Finset (Fin r)) (h : S.card≥T.card) : X T S=0 := by
    have he : ¬ S ⊂ T := fun hss => (not_lt.mpr h) (Finset.card_lt_card hss)
    simp [X,R,H,markedSourceFreeInverse,markedSourcePerturbation,Matrix.diagonal_mul,he]
  have hx : X^(r+1)=0 := by
    apply Matrix.ext
    intro T S
    have hh := strict_support X hs (r+1) T S
    have hc : T.card≤r := by simpa using T.card_le_univ
    exact hh (by omega)
  let G := ∑ j ∈ Finset.range (r+1),X^j
  have hG : G*(1-X)=1 := by
    have h := geom_sum_mul X (r+1)
    rw [hx,zero_sub] at h
    change G*(X-1) = -1 at h
    rw [←neg_sub X 1,mul_neg,h,neg_neg]
  have hG' : (1-X)*G=1 := by
    have h := mul_geom_sum X (r+1)
    rw [hx,zero_sub] at h
    change (X-1)*G = -1 at h
    rw [←neg_sub X 1,neg_mul,h,neg_neg]
  have factor : D+H = D*(1-X) := by
    rw [mul_sub,mul_one,show X= -(R*H) from rfl,mul_neg,←mul_assoc,hDR,one_mul,sub_neg_eq_add]
  have l : (D+H)*(G*R)=1 := by rw [factor, mul_assoc D, ←mul_assoc (1-X), hG',one_mul,hDR]
  have rr : (G*R)*(D+H)=1 := by rw [factor, ←mul_assoc, mul_assoc G, hRD,mul_one,hG]
  let inv : (SourceJetMatrix r)ˣ := ⟨D+H,G*R,l,rr⟩
  exact ⟨hx,⟨inv,rfl⟩,Ring.inverse_unit inv⟩

end UV.HeatLinkMarks
