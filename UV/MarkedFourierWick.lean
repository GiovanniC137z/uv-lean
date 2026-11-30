import UV.MarkedActionFactors
import UV.ContinueCompressedModesFourierPhoton

/-! The two signs of a transverse Fourier mode use the same two real
Gaussian quadratures. Polynomial continuation gives their bilinear Wick
identity at every order, including multiple contractions between loops. -/
noncomputable section
open MeasureTheory Polynomial UV.SectorPlane

namespace UV.MarkedRoot.OrderedAction

def pairingSum {α R : Type*} [CommSemiring R] (K : α → α → R) (l : List α) : R :=
  ((CurvatureWick.matchings l.length l).map fun P => (P.map fun e => K e.1 e.2).prod).sum

private theorem map_pairingSum {α R S : Type*} [CommSemiring R] [CommSemiring S]
    (h : R →+* S) (K : α → α → R) (l : List α) :
    h (pairingSum K l) = pairingSum (fun i j => h (K i j)) l := by
  simp only [pairingSum,map_list_sum,List.map_map,Function.comp_def,map_list_prod]

variable {J α : Type*} [Fintype J] [DecidableEq J]

/-- The real coordinate moments are scalar coefficients of this polynomial
in the continuation parameter. A finite product expands, so no interchange
of infinite sums with a Gaussian average is involved. -/
private def momentPoly (v : J → ℝ) (w : α → J → ℝ[X]) (l : List α) : ℝ[X] :=
  ∑ a : Fin l.length → J,
    (∏ i, w (l.get i) (a i)) * C (∫ x : J → ℝ, ∏ i, x (a i) ∂MarkedPhoton.coordinateLaw v)

private def pairPoly (v : J → ℝ) (w : α → J → ℝ[X]) (i j : α) : ℝ[X] :=
  ∑ k, w i k*C (v k)*w j k

omit [DecidableEq J] in
private theorem moment_integral {K : Type*} [RCLike K] (z : K) (v : J → ℝ)
    (w : α → J → ℝ[X]) (l : List α) :
    let F := fun (i : α) (x : J → ℝ) => ∑ j, aeval z (w i j)*(x j:K)
    Integrable (fun x => (l.map fun i => F i x).prod) (MarkedPhoton.coordinateLaw v) ∧
      (∫ x, (l.map fun i => F i x).prod ∂MarkedPhoton.coordinateLaw v) = aeval z (momentPoly v w l) := by
  intro F
  let f := fun (a : Fin l.length → J) (x : J → ℝ) =>
    (∏ i, aeval z (w (l.get i) (a i))) * ((∏ i, x (a i):ℝ):K)
  have hpoint (x : J → ℝ) : (l.map fun i => F i x).prod = ∑ a, f a x := by
    conv_lhs => rw [←List.ofFn_get l,List.map_ofFn,List.prod_ofFn]
    simp only [F,Function.comp_apply,Fintype.prod_sum,Finset.prod_mul_distrib,f,RCLike.ofReal_prod]
  have hi (a : Fin l.length → J) : Integrable (f a) (MarkedPhoton.coordinateLaw v) := by
    apply Integrable.const_mul
    apply Integrable.ofReal
    simpa using MarkedPhoton.osPolynomial_integrable v (∏ i, MvPolynomial.X (a i))
  simp_rw [hpoint]
  refine ⟨integrable_finset_sum _ (fun a _ => hi a),?_⟩
  rw [integral_finset_sum _ (fun a _ => hi a)]
  simp only [momentPoly,map_sum,map_mul,map_prod,aeval_C,RCLike.algebraMap_eq_ofReal]
  apply Finset.sum_congr rfl
  intro a _
  rw [show (∫ x, f a x ∂MarkedPhoton.coordinateLaw v) = _ from integral_const_mul _ _,integral_ofReal]

private theorem moment_polynomial_identity (v : J → ℝ) (hv : ∀ j, 0 ≤ v j)
    (w : α → J → ℝ[X]) (l : List α) :
    momentPoly v w l = pairingSum (pairPoly v w) l := by
  apply Polynomial.funext
  intro t
  let weight := fun i j => (w i j).eval t
  let K := fun (i j : α) => ∑ k, weight i k*v k*weight j k
  have hw := MarkedPhoton.osLinearGaussian_wick v hv weight
  have hi := (moment_integral t v w l).2
  rw [←Polynomial.coe_aeval_eq_eval]
  rw [←hi]
  change (∫ x, osMonomial (fun b x => ∑ i, weight b i*x i) l x ∂MarkedPhoton.coordinateLaw v) = _
  rw [hw.moment l.length l (by omega)]
  have hp := CurvatureWick.wick_sum_over_matchings K id l.length l
  rw [List.map_id] at hp
  change osWickMoment K l.length l = _
  rw [hp]
  change pairingSum K l = Polynomial.aeval t (pairingSum (pairPoly v w) l)
  rw [show Polynomial.aeval t (pairingSum (pairPoly v w) l) =
      pairingSum (fun i j => Polynomial.aeval t (pairPoly v w i j)) l from
      map_pairingSum (Polynomial.aeval t).toRingHom _ _]
  congr 1
  funext i j
  simp [K,weight,pairPoly,Polynomial.coe_aeval_eq_eval]

/-- Isserlis' formula for bilinear products of complex linear observations
of one real Gaussian. It applies when the covariance is singular. -/
theorem complex_poly_wick (v : J → ℝ) (hv : ∀ j,0≤v j) (w : α → J → ℝ[X]) (l : List α) :
    let F := fun (i : α) (x : J → ℝ) => ∑ j, aeval Complex.I (w i j)*(x j:ℂ)
    let K := fun i j => ∑ k, aeval Complex.I (w i k)*(v k:ℂ)*aeval Complex.I (w j k)
    Integrable (fun x => (l.map fun i => F i x).prod) (MarkedPhoton.coordinateLaw v) ∧
      (∫ x, (l.map fun i => F i x).prod ∂MarkedPhoton.coordinateLaw v) = pairingSum K l := by
  refine ⟨(moment_integral Complex.I v w l).1,(moment_integral Complex.I v w l).2.trans ?_⟩
  rw [moment_polynomial_identity v hv]
  apply (map_pairingSum (aeval Complex.I).toRingHom _ _).trans
  simp [pairPoly]

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- A separate real cosine and sine quadrature for each mode pair
and each of the four Euclidean Maxwell components. -/
abbrev Coordinate (γ : Type*) := γ × Bool × Fin 4

def phasePoly (pos im : Bool) : ℝ[X] := if im then (if pos then X else -X) else 1

private theorem phasePoly_eval (pos im : Bool) : aeval Complex.I (phasePoly pos im) =
    compressedFourierPhase pos im := by cases pos <;> cases im <;> simp [phasePoly,compressedFourierPhase]

def fourierWeight (block : α → γ) (positive : α → Bool) (p : γ → OSFourSpace)
    (v : α → UnitVector OSFourSpace) (i : α) (j : Coordinate γ) : ℝ[X] :=
  if block i=j.1 then
    C (compressedMaxwellWeight (fun _ => 1) (p (block i)) (v i) j.2.2) * phasePoly (positive i) j.2.1
  else 0

def fourierField (p : γ → OSFourSpace) (g : γ) (pos : Bool) (v : UnitVector OSFourSpace)
    (x : Coordinate γ → ℝ) : ℂ :=
  ∑ j : Bool × Fin 4, compressedFourierPhase pos j.1 *
    (compressedMaxwellWeight (fun _ => 1) (p g) v j.2:ℂ)*(x (g,j):ℂ)

omit [Fintype γ] [DecidableEq γ] in
/-- Reality is a pointwise identity on the common sample space, before
any integration or Wick expansion. -/
theorem fourier_field_reality (p : γ → OSFourSpace) (g : γ) (v : UnitVector OSFourSpace)
    (x : Coordinate γ → ℝ) : fourierField p g false v x = star (fourierField p g true v x) := by
  simp only [fourierField,star_sum]
  apply Finset.sum_congr rfl
  rintro ⟨s,j⟩ _
  cases s <;> simp [compressedFourierPhase,mul_assoc]

private theorem fourier_field_eq (block : α → γ) (positive : α → Bool) (p : γ → OSFourSpace)
    (v : α → UnitVector OSFourSpace) (i : α) (x : Coordinate γ → ℝ) :
    (∑ j, aeval Complex.I (fourierWeight block positive p v i j)*(x j:ℂ)) =
      fourierField p (block i) (positive i) (v i) x := by
  classical
  rw [Fintype.sum_prod_type,Finset.sum_eq_single (block i)]
  · simp only [fourierWeight,ite_true,map_mul,aeval_C,phasePoly_eval,fourierField]
    apply Finset.sum_congr rfl
    intro j _
    simp [RCLike.algebraMap_eq_ofReal,mul_comm]
  · intro g _ hgi
    simp [fourierWeight,Ne.symm hgi]
  · simp

/-- Bilinear photon sewing imposes opposite signs in the same momentum
pair. The field at the opposite momentum is the conjugate of the first. -/
def pairCov (block : α → γ) (positive : α → Bool) (p : γ → OSFourSpace)
    (v : α → UnitVector OSFourSpace) (i j : α) : ℝ :=
  if block i=block j ∧ positive i≠positive j then
    wilsonTransverseEntry (v i) (v j) (p (block i))/‖p (block i)‖^2 else 0

private theorem fourier_pair_eval (block : α → γ) (positive : α → Bool) (p : γ → OSFourSpace)
    (v : α → UnitVector OSFourSpace) (i j : α) :
    (∑ k : Coordinate γ, aeval Complex.I (fourierWeight block positive p v i k)*
      (1/2:ℂ)*aeval Complex.I (fourierWeight block positive p v j k)) =
      (pairCov block positive p v i j:ℂ) := by
  classical
  rw [Fintype.sum_prod_type,Finset.sum_eq_single (block i)]
  · by_cases h : block j=block i
    · simp only [fourierWeight,h,ite_true,map_mul,aeval_C,phasePoly_eval,pairCov,true_and]
      have hgram := compressed_maxwell_gram (fun _ => (1:ℂ)) (p (block i)) (v i) (v j)
      have eg : (WilsonPhotonPolarizations.mk (v i) (v j)).maxwell (fun _ => (1:ℂ)) (p (block i)) =
          wilsonTransverseEntry (v i) (v j) (p (block i))/‖p (block i)‖^2 := by
        simp [WilsonPhotonPolarizations.maxwell,wilsonPhotonDensity,div_eq_mul_inv]
      rw [eg] at hgram
      rw [←hgram,Fintype.sum_prod_type,Fintype.sum_bool]
      cases hi : positive i <;> cases hj : positive j <;>
        simp only [compressedFourierPhase,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,ne_eq,
          not_true_eq_false,not_false_eq_true,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_zero,
          ←Finset.sum_add_distrib,mul_one]
      all_goals first | apply Finset.sum_congr rfl; intro a _ | apply Finset.sum_eq_zero; intro a _
      all_goals simp only [RCLike.algebraMap_eq_ofReal]; ring_nf; simp [Complex.I_sq] <;> ring
    · simp [fourierWeight,h,Ne.symm h,pairCov]
  · intro g _ hgi
    simp [fourierWeight,Ne.symm hgi]
  · simp

def fourierLaw (γ : Type*) [Fintype γ] : Measure (Coordinate γ → ℝ) :=
  MarkedPhoton.coordinateLaw (fun _ => (1/2:ℝ))

/-- Exact Gaussian integral of any word, including words with repeated
modes. Only opposite signs of the same mode pair can contract. -/
theorem fourier_word_wick (block : α → γ) (positive : α → Bool) (p : γ → OSFourSpace)
    (v : α → UnitVector OSFourSpace) (l : List α) :
    let F := fun i => fourierField p (block i) (positive i) (v i)
    Integrable (fun x => (l.map fun i => F i x).prod) (fourierLaw γ) ∧
      (∫ x, (l.map fun i => F i x).prod ∂fourierLaw γ) =
        ((pairingSum (pairCov block positive p v) l:ℝ):ℂ) := by
  intro F
  have hh := complex_poly_wick (fun _ : Coordinate γ => (1/2:ℝ)) (fun _ => by norm_num)
    (fourierWeight block positive p v) l
  simp only [fourier_field_eq,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,fourier_pair_eval] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  exact (map_pairingSum Complex.ofRealHom _ _).symm

variable {b : NormalReciprocalBasis}

/-- Arbitrary finite symmetric cutoff in the actual reciprocal lattice.
Only its harmonic mode is excluded, as prescribed in the source. -/
structure ModeCut (b : NormalReciprocalBasis) where
  modes : Finset (NormalReciprocalLattice b)
  closed_neg : ∀ k∈modes, -k∈modes
  zero_excluded : (0 : NormalReciprocalLattice b) ∉ modes

def ModeCut.reverse (S : ModeCut b) (k : S.modes) : S.modes :=
  ⟨-k.val,S.closed_neg _ k.property⟩

private theorem ModeCut.reverse_reverse (S : ModeCut b) (k : S.modes) :
    S.reverse (S.reverse k)=k := Subtype.ext (neg_neg _)

private theorem ModeCut.reverse_ne (S : ModeCut b) (k : S.modes) : S.reverse k≠k := by
  intro h
  have he : -(k.val:OSFourSpace)=(k.val:OSFourSpace) :=
    congrArg (fun i : S.modes => (i.val:OSFourSpace)) h
  have z : k.val=0 := by
    apply Subtype.ext
    ext i
    have hq := congrArg (fun p : OSFourSpace => p i) he
    change -(k.val:OSFourSpace) i=(k.val:OSFourSpace) i at hq
    change (k.val:OSFourSpace) i=0
    linarith
  exact S.zero_excluded (z ▸ k.property)

/-- A finite ordering only chooses which representative carries the positive
Fourier character. It never chooses a polarization or changes a momentum. -/
def ModeCut.positive (S : ModeCut b) (k : S.modes) : Bool :=
  decide ((Fintype.equivFin S.modes) k < (Fintype.equivFin S.modes) (S.reverse k))

def ModeCut.block (S : ModeCut b) (k : S.modes) : S.modes :=
  if S.positive k then k else S.reverse k

private theorem ModeCut.positive_reverse (S : ModeCut b) (k : S.modes) :
    S.positive (S.reverse k) = !(S.positive k) := by
  have hn := (Fintype.equivFin S.modes).injective.ne (S.reverse_ne k)
  simp only [ModeCut.positive,ModeCut.reverse_reverse]
  by_cases ht : (Fintype.equivFin S.modes) k < (Fintype.equivFin S.modes) (S.reverse k)
  · simp [ht,not_lt_of_gt ht]
  · simp [ht,lt_of_le_of_ne (le_of_not_gt ht) hn]

private theorem ModeCut.block_reverse (S : ModeCut b) (k : S.modes) : S.block (S.reverse k)=S.block k := by
  simp only [ModeCut.block,ModeCut.positive_reverse,ModeCut.reverse_reverse]
  cases S.positive k <;> rfl

theorem ModeCut.opposite_iff (S : ModeCut b) (i j : S.modes) :
    S.block i=S.block j ∧ S.positive i≠S.positive j ↔ i.val = -j.val := by
  constructor
  · rintro ⟨he,hs⟩
    unfold ModeCut.block at he
    cases hi : S.positive i <;> cases hj : S.positive j <;> simp [hi,hj] at hs he
    · have h := congrArg (fun g : S.modes => -g.val) he
      simpa [ModeCut.reverse] using h
    · exact congrArg Subtype.val he
  · intro he
    have h : i=S.reverse j := Subtype.ext he
    rw [h,S.block_reverse,S.positive_reverse]
    cases S.positive j <;> simp

private theorem transverse_neg (p : OSFourSpace) (u v : UnitVector OSFourSpace) :
    wilsonTransverseEntry u v (-p) = wilsonTransverseEntry u v p := by
  have h : (ℝ ∙ (-p))=ℝ ∙ p := by
    apply le_antisymm <;> rw [Submodule.span_singleton_le_iff_mem]
    · exact (ℝ ∙ p).neg_mem (Submodule.mem_span_singleton_self _)
    · simpa only [neg_neg] using (ℝ ∙ (-p)).neg_mem (Submodule.mem_span_singleton_self (-p))
  simp only [wilsonTransverseEntry,h]

/-- The normalized transverse kernel on the carrier lattice with the exact
Kronecker condition for a photon momentum and its opposite. -/
theorem ModeCut.signed_covariance (S : ModeCut b) (slot : α → S.modes)
    (v : α → UnitVector OSFourSpace) (i j : α) :
    pairCov (fun h => S.block (slot h)) (fun h => S.positive (slot h))
        (fun k : S.modes => (k.val:OSFourSpace)) v i j =
      if (slot i).val = -(slot j).val then
        wilsonTransverseEntry (v i) (v j) ((slot i).val:OSFourSpace)/‖((slot i).val:OSFourSpace)‖^2 else 0 := by
  unfold pairCov
  simp only [S.opposite_iff]
  split_ifs
  · cases h : S.positive (slot i) <;> simp [ModeCut.block,h,ModeCut.reverse,transverse_neg]
  · rfl

/-- The random Fourier field satisfies the reality constraint as a function
on a single shared Gaussian sample for *every* retained momentum. -/
def ModeCut.field (S : ModeCut b) (k : S.modes) (u : UnitVector OSFourSpace)
    (x : Coordinate S.modes → ℝ) :=
  fourierField (fun k : S.modes => (k.val:OSFourSpace)) (S.block k) (S.positive k) u x

theorem ModeCut.field_reverse (S : ModeCut b) (k : S.modes) (u : UnitVector OSFourSpace)
    (x : Coordinate S.modes → ℝ) : S.field (S.reverse k) u x = star (S.field k u x) := by
  simp only [ModeCut.field,S.block_reverse,S.positive_reverse]
  cases S.positive k
  · simpa only [Bool.not_false,star_star] using congrArg star (fourier_field_reality _ (S.block k) u x).symm
  · exact fourier_field_reality _ _ _ _

def complexPhotonEvaluation {ι : Type*} (z : ι → ℂ) : PhotonWords ι →ₐ[ℝ] ℂ :=
  MonoidAlgebra.lift ℝ _ ℂ (FreeMonoid.lift z)

/-- Complexification of the polynomial of the signed heat trace. Its
restriction to every real probe assignment is the original Hessian jet. -/
def fourierCoefficient {ι : Type*} [Fintype ι] (A : Probes b ι) (r : ℝ) (L : Loop b) (z : ι → ℂ) : ℂ :=
  complexPhotonEvaluation z (closedPhotonWords A r L)

theorem fourierCoefficient_real {ι : Type*} [Fintype ι] (A : Probes b ι) (r : ℝ)
    (L : Loop b) (z : ι → ℝ) :
    fourierCoefficient A r L (fun i => (z i:ℂ)) =
      (((closedJet (fieldProbes A z) L.holonomy r L.last L.gaps L.mode).coeff L.order:ℝ):ℂ) := by
  have he : photonEvaluation z (closedPhotonWords A r L) =
      (closedJet (fieldProbes A z) L.holonomy r L.last L.gaps L.mode).coeff L.order := by
    simp only [closedPhotonWords,closedJet_coeff,statistics,map_add,map_sub,map_smul,map_sum,photonRoutes_eval]
  have hr (w : FreeMonoid ι) : FreeMonoid.lift (fun i => (z i:ℂ)) w = ((FreeMonoid.lift z w:ℝ):ℂ) := by
    simp only [FreeMonoid.lift_apply]
    induction w.toList with
    | nil => simp
    | cons a l ih => simpa only [List.map_cons,List.prod_cons,Complex.ofReal_mul] using congrArg ((z a:ℂ)*·) ih
  rw [←he,fourierCoefficient,complexPhotonEvaluation,photonEvaluation,MonoidAlgebra.lift_apply',
    MonoidAlgebra.lift_apply']
  simp only [Finsupp.sum,Complex.ofReal_sum,Complex.ofReal_mul,hr]
  rfl

/-- Exact integral of products of closed root words on every finite symmetric
set of nonzero reciprocal momenta. All occurrence pairings are retained,
including contractions inside a contact or between distinct root loops. -/
theorem ModeCut.closed_fourier_wick {ι : Type*} [Fintype ι] (S : ModeCut b)
    (A : Probes b ι) (slot : ι → S.modes) (hs : ∀ i, (slot i).val=A.mode i) (r : ℝ) (loops : List (Loop b)) :
    let B := (loops.map (closedPhotonWords A r)).prod
    let G := fun x => (loops.map fun L => fourierCoefficient A r L
      (fun i => S.field (slot i) (A.axis i) x)).prod
    let K := fun i j => if A.mode i = -A.mode j then
      wilsonTransverseEntry (A.axis i) (A.axis j) (A.mode i)/‖(A.mode i:OSFourSpace)‖^2 else 0
    Integrable G (fourierLaw S.modes) ∧ (∫ x, G x ∂fourierLaw S.modes) =
      ((B.sum fun w c => c * pairingSum K w.toList:ℝ):ℂ) := by
  classical
  intro B G K
  let F := fun i x => S.field (slot i) (A.axis i) x
  let M := fun (w : FreeMonoid ι) x => (w.toList.map (fun i => F i x)).prod
  have h (w : FreeMonoid ι) : Integrable (M w) (fourierLaw S.modes) ∧
      (∫ x, M w x ∂fourierLaw S.modes) = ((pairingSum K w.toList:ℝ):ℂ) := by
    have hW := fourier_word_wick (fun i => S.block (slot i)) (fun i => S.positive (slot i))
      (fun k : S.modes => (k.val:OSFourSpace)) A.axis w.toList
    have hk : pairCov (fun i => S.block (slot i)) (fun i => S.positive (slot i))
        (fun k : S.modes => (k.val:OSFourSpace)) A.axis = K := by
      funext i j
      simpa only [hs,K] using S.signed_covariance slot A.axis i j
    simpa only [hk] using hW
  have hg (x) : G x = ∑ w ∈ B.support, (B w:ℂ)*M w x := by
    have he : G x = complexPhotonEvaluation (fun i => F i x) B := by
      simp only [G,B,F,fourierCoefficient,map_list_prod,List.map_map,Function.comp_def]
    rw [he,complexPhotonEvaluation,MonoidAlgebra.lift_apply']
    simp only [Finsupp.sum,M,FreeMonoid.lift_apply]
    rfl
  have hi (w : FreeMonoid ι) : Integrable (fun x => (B w:ℂ)*M w x) (fourierLaw S.modes) :=
    (h w).1.const_mul _
  simp_rw [funext hg]
  refine ⟨integrable_finset_sum _ (fun i _ => hi i),?_⟩
  rw [integral_finset_sum _ (fun i _ => hi i)]
  simp only [Finsupp.sum,Complex.ofReal_sum,Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).trans (congrArg (_*·) (h i).2)

/-- Inserting the two harmonic leg weights into one contracted pair
recovers the transverse edge on the actual signed lattice. -/
theorem ModeCut.sewn_fourier_pair {ι : Type*} (S : ModeCut b) (A : Probes b ι)
    (slot : ι → S.modes) (hs : ∀ i, (slot i).val=A.mode i) (r : ℝ) (i j : ι) :
    Real.exp (-r*‖(A.mode i:OSFourSpace)‖)*Real.exp (-r*‖(A.mode j:OSFourSpace)‖) *
      pairCov (fun h => S.block (slot h)) (fun h => S.positive (slot h))
        (fun k : S.modes => (k.val:OSFourSpace)) A.axis i j =
      if A.mode i= -A.mode j then sewnPhoton r (A.axis i) (A.axis j) (A.mode i) else 0 := by
  rw [S.signed_covariance]
  simp only [hs]
  split_ifs with he
  · have hn : ‖(A.mode j:OSFourSpace)‖=‖(A.mode i:OSFourSpace)‖ := by simp [he]
    rw [hn,←Real.exp_add,sewnPhoton,HeatLinkMarks.photon]
    rw [show -r*‖(A.mode i:OSFourSpace)‖ + -r*‖(A.mode i:OSFourSpace)‖ = -(2*r*‖(A.mode i:OSFourSpace)‖) by ring]
    ring
  · ring

end UV.MarkedRoot.OrderedAction
