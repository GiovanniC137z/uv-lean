import UV.WilsonChargeWickProjectionGraphs
import UV.WilsonChargeBoundaryTransfers

/-! Fixed external Fourier photons in the single common Wilson length
integral. Each external mixed leg keeps its signed segment, Hermitian
branch, transverse entry and harmonic boundary transfer. -/
noncomputable section
namespace UV.WilsonCharge
open Classical MeasureTheory Set Finset UnitAddTorus UV.WilsonWiener UV.FurtherCurvatureShell
open scoped ENNReal ComplexConjugate Matrix.Norms.L2Operator
local instance boundaryGraphCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- External data of one positional matching, retaining the absolute
Fourier mode, polarization and complex test coefficient of every port. -/
structure BoundaryGraphPorts (b c : ℕ) where
  probe : Fin b → FourierBoundaryPort
  axis : Fin b → Fin 4
  direction : Fin b → Bool
  branch : Fin b → Bool
  left : Fin c → FourierBoundaryPort
  right : Fin c → FourierBoundaryPort

variable {b c : ℕ}
def boundaryGramPair (u v : FourierBoundaryPort) : ℝ :=
  inner ℝ (boundaryFourierTest u.1 u.2.1 u.2.2) (boundaryFourierTest v.1 v.2.1 v.2.2)

def BoundaryGraphPorts.cell (B : BoundaryGraphPorts b c) (H : ℝ) (h : Chart) : ℂ :=
  ((∏ i,boundaryGramPair (B.left i) (B.right i):ℝ):ℂ) * ∏ i,hermitianChoice (B.branch i)
    (conj (B.probe i).2.2*wilsonSegmentMark ((B.probe i).1.val (B.axis i)) ((wilsonHopSign (B.direction i):ℝ)*h (B.axis i))*
      ((wilsonBoundaryTransfer H (modeEnergy (B.probe i).1)*
      wilsonTransverseEntry (osAxis (B.probe i).2.1) (osAxis (B.axis i)) (wilsonIntegerMomentum (B.probe i).1)/
        (2*modeEnergy (B.probe i).1):ℝ):ℂ))

/-- The physical cell is precisely the corresponding product in
boundaryMatchingRow on the actual WilsonGeometry. -/
theorem BoundaryGraphPorts.geometry_read (B : BoundaryGraphPorts b c) (g : WilsonGeometry) :
    B.cell g.1 (fun j => (g.2 j:ℝ)) =
      ((∏ i,boundaryGramPair (B.left i) (B.right i):ℝ):ℂ)*∏ i,hermitianChoice (B.branch i)
        (externalVisitAmplitude g (B.probe i).1 (B.probe i).2.1 (B.axis i) (B.probe i).2.2 (B.direction i)) := by
  unfold BoundaryGraphPorts.cell
  congr 1
  apply prod_congr rfl
  intro i _
  cases B.direction i <;> simp only [wilsonHopSign,externalVisitAmplitude,Int.cast_neg,
    Int.cast_one,neg_one_mul,one_mul,Bool.false_eq_true,if_false,if_true]

/-- Read the attachments directly from the split of a positional Wick
matching, preserving the labels of repeated mixed and boundary pairs. -/
def PortPairFamilies.boundaryGraphPorts {I : Type*} (Q : PortPairFamilies I) (axis : I→Fin 4)
    (dir : I→Bool) (s : Fin Q.mixed.length→Bool) : BoundaryGraphPorts Q.mixed.length Q.boundary.length where
  probe i := (Q.mixed.get i).1
  axis i := axis (Q.mixed.get i).2
  direction i := dir (Q.mixed.get i).2
  branch := s
  left i := (Q.boundary.get i).1
  right i := (Q.boundary.get i).2

/-- The routed fixed-matching row factors into one of these external
cells per Hermitian branch and the remaining signed visited-edge pairs.
The momentum-conservation predicate includes the external injection. -/
theorem boundary_matching_row_cells {V J : Type} [Fintype V] [DecidableEq V] {p : ℕ}
    (g : WilsonGeometry) (k l : V→TorusMode) (owner : Fin p→V) (axis : Fin p→Fin 4) (dir : Fin p→Bool)
    (tag : J→Fin p⊕FourierBoundaryPort) (P : List (J×J)) (q : Fin (splitPortPairs tag P).visits.length→TorusMode) :
    let Q := splitPortPairs tag P
    boundaryMatchingRow g k l owner axis dir tag P q =
      ∑ s : Fin Q.mixed.length→Bool, (Q.boundaryGraphPorts axis dir s).cell g.1 (fun j => (g.2 j:ℝ)) *
        ∑ e : Fin Q.visits.length→Bool,
          if ∀ v,k v-l v=edgeFlow (fun i => owner (Q.visits.get i).1) (fun i => owner (Q.visits.get i).2)
            (fun i => wickSignedMode (e i) (q i)) v+
            injectedMomentum (fun i => owner (Q.mixed.get i).2) (fun i => wickSignedMode (s i) (Q.mixed.get i).1.1) v then
            ∏ i,wickSignedAmplitude (e i) (pairAmplitude g (axis (Q.visits.get i).1) (axis (Q.visits.get i).2)
              (dir (Q.visits.get i).1) (dir (Q.visits.get i).2) (q i))
          else 0 := by
  classical
  intro Q
  unfold boundaryMatchingRow
  dsimp only
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  rw [BoundaryGraphPorts.geometry_read,←mul_assoc]
  rfl

private def chargeSlot {I B : Type*} : I⊕B→ℕ
  | .inl _ => 1
  | .inr _ => 0

private theorem split_visit_count {I J : Type*} (tag : J→I⊕FourierBoundaryPort) (P : List (J×J)) :
    ((CurvatureWick.endpoints P).map (fun j => chargeSlot (tag j))).sum =
      2*(splitPortPairs tag P).visits.length+(splitPortPairs tag P).mixed.length := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    rcases a with ⟨i,j⟩
    change chargeSlot (tag i)+(chargeSlot (tag j)+((CurvatureWick.endpoints P).map (fun j => chargeSlot (tag j))).sum) = _
    rw [ih]
    cases hi : tag i <;> cases hj : tag j <;>
      simp only [splitPortPairs,hi,hj,chargeSlot,List.length_cons] <;> omega

/-- A complete positional matching has precisely its original number
of charge derivatives: two per internal visit pair and one per mixed
boundary leg. Pure boundary Gram pairs carry no charge derivative. -/
theorem positional_charge_degree {p b : ℕ} (t : Fin b→FourierBoundaryPort)
    {P : List (Fin (p+b)×Fin (p+b))} (h : P ∈ wilsonWickPartnerLists (p+b)) :
    let Q := splitPortPairs (projectedPortTags (p:=p) t) P
    2*Q.visits.length+Q.mixed.length=p := by
  intro Q
  rw [←split_visit_count]
  have perm := CurvatureWick.matching_endpoints_perm h
  rw [(perm.map (fun j => chargeSlot (projectedPortTags (p:=p) t j))).sum_eq]
  rw [List.map_ofFn]
  have funEq : (fun j => chargeSlot (projectedPortTags (p:=p) t j)) =
      Fin.append (fun _ : Fin p => 1) (fun _ : Fin b => 0) := by
    funext j
    refine Fin.addCases ?_ ?_ j <;> intro a <;> simp [projectedPortTags,chargeSlot]
  change (List.ofFn (fun j => chargeSlot (projectedPortTags (p:=p) t j))).sum=p
  simp [funEq]

private def BoundaryGraphPorts.freq (B : BoundaryGraphPorts b c) (i : Fin b) : ℤ :=
  if B.branch i then (B.probe i).1.val (B.axis i) else -((B.probe i).1.val (B.axis i))

private def BoundaryGraphPorts.constant (B : BoundaryGraphPorts b c) : ℂ :=
  ((∏ i,boundaryGramPair (B.left i) (B.right i):ℝ):ℂ) * ∏ i,hermitianChoice (B.branch i)
    (conj (B.probe i).2.2*
      ((wilsonTransverseEntry (osAxis (B.probe i).2.1) (osAxis (B.axis i)) (wilsonIntegerMomentum (B.probe i).1)/
        (2*modeEnergy (B.probe i).1):ℝ):ℂ))

private def BoundaryGraphPorts.mark (B : BoundaryGraphPorts b c) (h : Chart) : ℂ :=
  ∏ i,wilsonSegmentMark (B.freq i) ((wilsonHopSign (B.direction i):ℝ)*h (B.axis i))

private def BoundaryGraphPorts.transfer (B : BoundaryGraphPorts b c) (H : ℝ) : ℂ :=
  ∏ i,((wilsonBoundaryTransfer H (modeEnergy (B.probe i).1):ℝ):ℂ)

private theorem negative_segment (k : ℤ) (a : ℝ) : wilsonSegmentMark (-k) a = conj (wilsonSegmentMark k a) := by
  by_cases h : k=0
  · simp [h,wilson_segment_zero]
  rw [wilson_segment_formula h,wilson_segment_formula (neg_ne_zero.mpr h)]
  simp [←Complex.exp_conj]

private theorem factor_external (H D : ℝ) (c : ℂ) (b : Bool) (k : ℤ) (t : ℝ) :
    hermitianChoice b (conj c*wilsonSegmentMark k t*((H*D:ℝ):ℂ)) =
      (H:ℂ)*(hermitianChoice b (conj c*(D:ℂ)))*wilsonSegmentMark (if b then k else -k) t := by
  cases b <;> simp [hermitianChoice,negative_segment] <;> ring

private theorem BoundaryGraphPorts.factor (B : BoundaryGraphPorts b c) (H : ℝ) (h : Chart) :
    B.cell H h = B.transfer H*(B.constant*B.mark h) := by
  unfold cell transfer constant mark freq
  simp_rw [mul_div_assoc,factor_external]
  simp only [prod_mul_distrib]
  ring

private theorem BoundaryGraphPorts.transfer_le (B : BoundaryGraphPorts b c) {H : ℝ} (hp : 0≤H) :
    ‖B.transfer H‖≤1 := by
  rw [transfer,norm_prod]
  apply prod_le_one (fun i _ => norm_nonneg _)
  intro i _
  have h := wilson_boundary_transfer_range hp (show 0≤modeEnergy (B.probe i).1 from sq_nonneg _)
  simpa only [Complex.norm_real,Real.norm_of_nonneg ((Real.exp_pos _).le.trans h.1)] using h.2

/-- Fixed external marks act within the length Wiener algebra. The
scale z may include the common charge-jet prefactor. -/
private theorem BoundaryGraphPorts.spectator {P K : Type} (B : BoundaryGraphPorts b c) (z : ℂ)
    {F : P→K→Chart→DiracMatrix} (hF : LengthSpinFamilyBound F) :
    LengthSpinFamilyBound (fun p k h => (B.constant*B.mark h*z) • F p k h) := by
  obtain ⟨L,cm,_,hl,hm,rep⟩ := segment_budget
  let m := fun i => axisMark L (B.axis i) (B.direction i) (B.freq i)
  let M := ∏ i,cm*WilsonWiener.markScale (B.freq i)
  have hM : 0≤M := prod_nonneg fun i _ => mul_nonneg hm.le (WilsonWiener.markScale_pos _).le
  have hmarks := scalar_word m (fun i => cm*WilsonWiener.markScale (B.freq i)) (fun i => rep ..)
  obtain ⟨D,hD,H⟩ := hF
  let Z := ‖B.constant*z‖*M
  have hZ : 0≤Z := mul_nonneg (norm_nonneg _) hM
  refine ⟨ENNReal.ofReal Z*D,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD,fun p => ?_⟩
  obtain ⟨G,K₀,hG,hK,read⟩ := H p
  refine ⟨fun k x => (B.constant*z) • (((∏ i,m i x) • (1:DiracMatrix))*G k x),fun k => Z*K₀ k,?_,?_,?_⟩
  · intro k
    exact ((hmarks.product (hG k)).scale (B.constant*z)).weaken (le_of_eq (by dsimp [Z,M]; ring))
  · simp_rw [ENNReal.ofReal_mul hZ,ENNReal.tsum_mul_left]
    exact mul_le_mul_left' hK _
  · intro k h box
    simp only [m,physical_mark hl _ _ _ h (box _),read k h box,Algebra.smul_mul_assoc,one_mul,smul_smul,mark]
    congr 1; ring

/-- External Fourier photons, including any pure boundary Gram pairs,
can be inserted before the common length integral and before the
absolute value. The charged spectator may contain all long, subtracted
and open chains covered by the joint family bound. -/
theorem boundary_family_wick_absolute {K : Type} {m w d : ℝ} (hm : 0<m) (hw : 0≤w) (hd : 0<d)
    (ρ : Fin 4→ℝ→ℝ) (sm : ∀ j,ContDiff ℝ (⊤:ℕ∞) (ρ j)) (hs : ∀ j,Function.support (ρ j)⊆Icc (1:ℝ) 2)
    (B : BoundaryGraphPorts b c) (z : ℂ) (r : Fin 4→ℕ) {e : ℕ} (i j : Fin e→Fin 4) (s t ε : Fin e→Bool)
    (F : (Fin e→Frequency)→K→Chart→DiracMatrix) (bound : LengthSpinFamilyBound F)
    (σ : (v : Fin 4)→Fin (r v)→Bool) (q : (Fin e→Frequency)→K→Frequency)
    (keep : (Fin e→Frequency)→K→((v : Fin 4)→Fin (r v)→Frequency)→Bool) :
    let cell := fun H (p : Fin e→Frequency) k x => realSpin (preparedVacuum m w ρ x)*
      ((z • F p k (cellLength x))*((∏ a,cellWickAmplitude H (cellLength x) (i a) (j a) (s a) (t a) (ε a) (p a)) • (1:DiracMatrix)))
    (∫⁻ H in Ioi (0:ℝ),∑' p,∑' k,∑' l : (a : Fin 4)→Fin (r a)→Frequency,
      if keep p k l then ENNReal.ofReal ‖∫ x,principalCellPhase r σ l (q p k) (cellLength x) •
          (B.cell H (cellLength x) • cell H p k x)‖*
        ∏ a,∏ j,ENNReal.ofReal ((wilsonPrincipal m w (l a j))⁻¹) else 0 ∂wilsonNormalReturnMeasure d)<⊤ := by
  intro cell
  let G := fun p k h => (B.constant*B.mark h*z) • F p k h
  let inside := fun H (p : Fin e→Frequency) k x => realSpin (preparedVacuum m w ρ x)*
    (G p k (cellLength x)*((∏ a,cellWickAmplitude H (cellLength x) (i a) (j a) (s a) (t a) (ε a) (p a)) • (1:DiracMatrix)))
  have orig := physical_family_wick_absolute hm hw hd ρ sm hs r i j s t ε G (B.spectator z bound)
    (fun a j => !(σ a j)) (fun p k => -(q p k)) keep
  have fin : (∫⁻ H in Ioi (0:ℝ),∑' p,∑' k,∑' l : (a : Fin 4)→Fin (r a)→Frequency,
    if keep p k l then ENNReal.ofReal ‖∫ x,principalCellPhase r σ l (q p k) (cellLength x) • inside H p k x‖*
      ∏ a,∏ j,ENNReal.ofReal ((wilsonPrincipal m w (l a j))⁻¹) else 0 ∂wilsonNormalReturnMeasure d)<⊤ := by
    change (∫⁻ H in Ioi (0:ℝ),∑' p,∑' k,∑' l : (a : Fin 4)→Fin (r a)→Frequency,
      if keep p k l then ENNReal.ofReal ‖mFourierCoeff (inside H p k) (fun a =>
        signedFrequency a (fun j => !(σ a j)) (l a) (-(q p k a)))‖*
        ∏ a,∏ j,ENNReal.ofReal ((wilsonPrincipal m w (l a j))⁻¹) else 0 ∂wilsonNormalReturnMeasure d)<⊤ at orig
    simpa only [principal_translation_coefficient] using orig
  apply (lintegral_mono_ae ?_).trans_lt fin
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with H hp
  apply ENNReal.tsum_le_tsum; intro p
  apply ENNReal.tsum_le_tsum; intro k
  apply ENNReal.tsum_le_tsum; intro l
  split_ifs
  · apply mul_le_mul_right'
    apply ENNReal.ofReal_le_ofReal
    let phase := fun x => principalCellPhase r σ l (q p k) (cellLength x)
    have eq (x) : phase x • (B.cell H (cellLength x) • cell H p k x) =
        B.transfer H • (phase x • inside H p k x) := by
      simp only [B.factor,cell,inside,G,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul]
      congr 1; ring
    change ‖∫ x,phase x • (B.cell H (cellLength x) • cell H p k x)‖≤_
    simp_rw [eq]
    rw [integral_smul,norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (B.transfer_le (le_of_lt hp))
  · exact le_rfl

/-- The mixed closed/open finite graph estimate with external boundary
photons in the same Fourier coefficient as the vacuum, principal
translations, subtracted traces and packet-tested open chains. -/
theorem mixed_open_closed_boundary_wick_absolute {a₀ b₀ : ℕ} (B : BoundaryGraphPorts a₀ b₀) {m w d : ℝ} (hm : 0<m) (hw : 0≤w) (hd : 0<d)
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
    let jet := (-Complex.I)^(2*b+a₀)*(-2*(w:ℂ))^(∑ a,r a)
    let cell := fun H (p : Fin b→Frequency) k x => realSpin (preparedVacuum m w ρ x)*
      ((jet • spin p k (cellLength x))*
        ((∏ a,cellWickAmplitude H (cellLength x) (i a) (j a) (s a) (t a) (ε a) (p a)) • (1:DiracMatrix)))
    (∫⁻ H in Ioi (0:ℝ),∑' p,∑' k,∑' l : (a : Fin 4)→Fin (r a)→Frequency,
      if keep p k l then ENNReal.ofReal ‖∫ x, principalCellPhase r σ l (q p k) (cellLength x) • (B.cell H (cellLength x) • cell H p k x)‖*
        ∏ a,∏ z,ENNReal.ofReal ((wilsonPrincipal m w (l a z))⁻¹) else 0 ∂wilsonNormalReturnMeasure d)<⊤ := by
  intro openWord spin jet cell
  have chains a : LengthSpinFamilyBound (openWord a) :=
    open_chain_length_family hm hw (U a) (V a) (axisO a) (dirO a) (offO a) (cinO a) (left a) (right a)
  have all : LengthSpinFamilyBound spin := long_remainder_spectator_family hm hw n axis dir off cin axisR dirR offR cinR
    (LengthSpinFamilyBound.ordered openWord chains)
  exact boundary_family_wick_absolute hm hw hd ρ sm hs B jet r i j s t ε spin all σ q keep

end UV.WilsonCharge
