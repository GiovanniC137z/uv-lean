import UV.OpenRadiativeUniform

/-! The transverse flat endpoint on a finite ordered jet of radiation waves.
Each step of the jet adjoins the next labelled photon; summing all orderings
extracts the multilinear tree coefficient for commuting external waves. -/

noncomputable section
namespace UV.OpenRadiativeFlatAction
open UV.SectorPlane UV.OpenRadiativeMany UV.FurtherOptical MeasureTheory Real
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

abbrev Jet (n : ℕ) := Fin (n+1) → DiracMatrix

private def chargedH (m : ℝ) (q : Spatial) := diracSlash (thinSpatialPoint m q)

private theorem chargedH_sq (m : ℝ) (q : Spatial) :
    chargedH m q * chargedH m q = ((m^2+‖q‖^2:ℝ):ℂ) • (1:DiracMatrix) := by
  rw [chargedH,diracSlash_sq,thinSpatialPoint_norm_sq]

private theorem positive_band {m : ℝ} (hm : 0<m) (p : Spatial) :
    chargedH m p * seaEnergyBand true m p = (chargedEnergy m p:ℂ) • seaEnergyBand true m p := by
  let w := coefficients m 0 p
  have E0 := (energy_pos hm p).ne'
  have diag : diagonal m 0 p=m := by
    simp [diagonal,energy_sq,attenuation,sqrt_sq hm.le]
  have eq : chargedH m p=(energy m p:ℂ) • diracSlash w := by
    rw [←diracSlash_real_smul]
    apply congrArg diracSlash
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change m=energy m p*(diagonal m 0 p/energy m p)
      rw [diag]; field_simp
    · change p j=energy m p*(attenuation 0 p*p j/energy m p)
      simp [attenuation]; field_simp
  have sq : diracSlash w*diracSlash w=1 := by
    rw [diracSlash_sq,coefficients_norm_sq hm (le_refl (0:ℝ)),Complex.ofReal_one,one_smul]
  rw [eq,smul_mul_assoc]
  apply congrArg ((energy m p:ℂ) • ·)
  change diracSlash w * (1-(1/2:ℂ) • (1-diracSlash w))=1-(1/2:ℂ) • (1-diracSlash w)
  rw [mul_sub,mul_one,mul_smul_comm,mul_sub,mul_one,sq]
  module

private def inverseDirac (a m : ℝ) (q : Spatial) :=
  (a:ℂ) • (1:DiracMatrix) - chargedH m q

private theorem numerator_cancellation (a m : ℝ) (q : Spatial) :
    inverseDirac a m q*((a:ℂ) • (1:DiracMatrix)+chargedH m q) =
      ((a^2-‖q‖^2-m^2:ℝ):ℂ) • (1:DiracMatrix) := by
  unfold inverseDirac
  rw [sub_mul,mul_add,mul_add,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,
    chargedH_sq,smul_mul_assoc,one_mul,smul_smul]
  push_cast
  module

private def prefixSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) := (Finset.Iic j).map σ.toEmbedding

/-- Propagator and vertex for the specified complex photon amplitude. Using
constant amplitude e gives the original exclusive tree; multiplying each
wave by r/(m+r) gives the IR-tested one. -/
def leg {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E) (ε : Evolution)
    (c : Bool) (m : ℝ) (p : Spatial) (r : Fin n → ℝ) (b : Fin n → ℂ)
    (u v : Fin n → UnitVector Spatial) (S : Finset (Fin n)) (i : Fin n) :=
  let a := chargedEnergy m p + ∑ j ∈ S, r j
  let q := p + ∑ j ∈ S,r j • (u j).val
  (b i * pole plane ε none c (virtuality m p r u S)) •
    (((a:ℂ) • (1:DiracMatrix) + chargedH m q) * diracSlash (NextOpticalRadial.spinCoefficients 0 1 (v i)))

def word {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E) (ε : Evolution)
    (c : Bool) (m : ℝ) (p : Spatial) (r : Fin n → ℝ) (b : Fin n → ℂ)
    (u v : Fin n → UnitVector Spatial) (σ : Equiv.Perm (Fin n)) :=
  (List.ofFn (fun j => leg plane ε c m p r b u v (prefixSet σ j) (σ j))).reverse.prod

def bareRow (Q : SpinTest) {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E) (ε : Evolution)
    (c : Bool) (m : ℝ) (p : Spatial) (r : Fin n → ℝ) (b : Fin n → ℂ) (u v : Fin n → UnitVector Spatial) :=
  Q.val*(∑ σ : Equiv.Perm (Fin n), word plane ε c m p r b u v σ)*seaEnergyBand true m p

/-- The boundary solution through layer k uses the first k of the selected
ordering, propagated from the positive charged external spinor. -/
def solution {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E) (ε : Evolution)
    (c : Bool) (m : ℝ) (p : Spatial) (r : Fin n → ℝ) (b : Fin n → ℂ) (u v : Fin n → UnitVector Spatial)
    (σ : Equiv.Perm (Fin n)) (k : Fin (n+1)) : DiracMatrix :=
  let A := fun j => leg plane ε c m p r b u v (prefixSet σ j) (σ j)
  ((List.ofFn A).take k.val).reverse.prod * seaEnergyBand true m p

private theorem solution_step {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E) (ε : Evolution)
    (c : Bool) (m : ℝ) (p : Spatial) (r : Fin n → ℝ) (b : Fin n → ℂ) (u v : Fin n → UnitVector Spatial)
    (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    solution plane ε c m p r b u v σ j.succ =
    leg plane ε c m p r b u v (prefixSet σ j) (σ j) *
      solution plane ε c m p r b u v σ j.castSucc := by
  let A := fun j => leg plane ε c m p r b u v (prefixSet σ j) (σ j)
  have hl : j.val<(List.ofFn A).length := by simp
  change ((List.ofFn A).take (j.val+1)).reverse.prod*_ = A j*(((List.ofFn A).take j.val).reverse.prod*_)
  rw [List.take_succ_eq_append_getElem hl,List.reverse_append,List.reverse_singleton,List.prod_append]
  simp [mul_assoc]

/-- L = a-H₀-α·A acting on these ordered radiation coefficients. On layer
zero there is no photon from an earlier layer. -/
def diracEquation {n : ℕ} (m : ℝ) (p : Spatial) (r : Fin n → ℝ) (b : Fin n → ℂ) (u v : Fin n → UnitVector Spatial)
    (σ : Equiv.Perm (Fin n)) (X : Jet n) (k : Fin (n+1)) : DiracMatrix :=
  Fin.cases (inverseDirac (chargedEnergy m p) m p * X 0)
    (fun j =>
      let S := prefixSet σ j
      let i := σ j
      inverseDirac (chargedEnergy m p+∑ a ∈ S,r a) m (p+∑ a ∈ S,r a • (u a).val) * X j.succ -
        b i • (diracSlash (NextOpticalRadial.spinCoefficients 0 1 (v i))*X j.castSucc)) k

/-- The free-shell spin projection and every intermediate resolvent together
solve the background Dirac equation on the ordered jet. -/
theorem equation_on_solution {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E) (ε : Evolution)
    (c : Bool) {m : ℝ} (hm : 0<m) (p : Spatial) (r : Fin n → ℝ) (hr : ∀ i, 0<r i) (b : Fin n → ℂ)
    (u v : Fin n → UnitVector Spatial) (σ : Equiv.Perm (Fin n)) :
    diracEquation m p r b u v σ (solution plane ε c m p r b u v σ) = 0 := by
  ext1 k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [diracEquation,solution,inverseDirac,sub_mul,positive_band hm p]
  · let S := prefixSet σ j
    let i := σ j
    let a := chargedEnergy m p+∑ i ∈ S,r i
    let q := p+∑ i ∈ S,r i • (u i).val
    let D := virtuality m p r u S
    let X := solution plane ε c m p r b u v σ
    let J := diracSlash (NextOpticalRadial.spinCoefficients 0 1 (v i))
    let t := b i
    have hi : i∈S := Finset.mem_map.mpr ⟨j,Finset.mem_Iic.mpr le_rfl,rfl⟩
    have hsum := (hr i).trans_le (Finset.single_le_sum (fun k (_ : k∈S) => (hr k).le) hi)
    have W0 : 0<totalEnergy m p r := by
      apply add_pos_of_pos_of_nonneg (sqrt_pos.mpr (by positivity)) (Finset.sum_nonneg (fun i _ => (hr i).le))
    have dp : 0<D := (mul_pos (div_pos (sq_pos_of_pos hm) W0) hsum).trans_le
      (subset_virtuality hm p r (fun i => (hr i).le) u S)
    change inverseDirac a m q*X j.succ-t • (J*X j.castSucc)=0
    rw [show X j.succ = leg plane ε c m p r b u v S i*X j.castSucc from solution_step ..]
    change inverseDirac a m q*((t*(D:ℂ)⁻¹) • (((a:ℂ) • 1+chargedH m q)*J)*X j.castSucc)-
      t • (J*X j.castSucc)=0
    rw [←mul_assoc,mul_smul_comm,←mul_assoc,numerator_cancellation]
    simp only [smul_mul_assoc,one_mul,smul_smul]
    change ((t*(D:ℂ)⁻¹)*(D:ℂ)) • _-_=0
    rw [mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr dp.ne'),mul_one,sub_self]

private theorem equation_smul {n : ℕ} (m : ℝ) (p : Spatial) (r : Fin n → ℝ) (b : Fin n → ℂ)
    (u v : Fin n → UnitVector Spatial) (σ : Equiv.Perm (Fin n)) (a : ℂ) (X : Jet n) :
    diracEquation m p r b u v σ (a • X)=a • diracEquation m p r b u v σ X := by
  ext1 k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [diracEquation]
  · simp only [diracEquation,Fin.cases_succ,Pi.smul_apply,mul_smul_comm,smul_sub]
    rw [smul_comm a]

/-- On the same jet β times the Hamiltonian Dirac equation is (γ·π-m). -/
def slashPi {n : ℕ} (m : ℝ) (p : Spatial) (r : Fin n → ℝ) (b : Fin n → ℂ) (u v : Fin n → UnitVector Spatial)
    (σ : Equiv.Perm (Fin n)) (X : Jet n) (k : Fin (n+1)) : DiracMatrix :=
  diracSlash massAxis * diracEquation m p r b u v σ X k + (m:ℂ) • X k

/-- The squared Dirac endpoint operator preserves all its ordered background
insertions when it acts twice. -/
def diracMass {n : ℕ} (m : ℝ) (p : Spatial) (r : Fin n → ℝ) (b : Fin n → ℂ) (u v : Fin n → UnitVector Spatial)
    (σ : Equiv.Perm (Fin n)) (X : Jet n) :=
  slashPi m p r b u v σ (slashPi m p r b u v σ X) - ((m^2:ℝ):ℂ) • X

private theorem slash_smul {n : ℕ} (m : ℝ) (p : Spatial) (r : Fin n → ℝ) (b : Fin n → ℂ)
    (u v : Fin n → UnitVector Spatial) (σ : Equiv.Perm (Fin n)) (a : ℂ) (X : Jet n) :
    slashPi m p r b u v σ (a • X)=a • slashPi m p r b u v σ X := by
  ext1 i
  simp only [slashPi,equation_smul,Pi.smul_apply,mul_smul_comm,smul_add]
  rw [smul_comm a]

private theorem diracMass_zero {n : ℕ} (m : ℝ) (p : Spatial) (r : Fin n → ℝ) (b : Fin n → ℂ)
    (u v : Fin n → UnitVector Spatial) (σ : Equiv.Perm (Fin n)) :
    diracMass m p r b u v σ (0 : Jet n)=0 := by
  have hz := slash_smul m p r b u v σ (0:ℂ) (0 : Jet n)
  simp only [zero_smul] at hz
  simp [diracMass,hz]

theorem mass_on_solution {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E) (ε : Evolution)
    (c : Bool) {m : ℝ} (hm : 0<m) (p : Spatial) (r : Fin n → ℝ) (hr : ∀ i, 0<r i) (b : Fin n → ℂ)
    (u v : Fin n → UnitVector Spatial) (σ : Equiv.Perm (Fin n)) :
    diracMass m p r b u v σ (solution plane ε c m p r b u v σ)=0 := by
  let X := solution plane ε c m p r b u v σ
  have E0 : diracEquation m p r b u v σ X=0 := equation_on_solution plane ε c hm p r hr b u v σ
  have eigen : slashPi m p r b u v σ X=(m:ℂ) • X := by
    ext1 k
    simp [slashPi,E0]
  change slashPi m p r b u v σ (slashPi m p r b u v σ X)-_ = _
  rw [eigen,slash_smul,eigen,smul_smul,Complex.ofReal_pow,pow_two,sub_self]

/-- Spatial Gauss primitive divided by the nonzero spatial Laplacian,
with the Fourier factor i accounted for. -/
def primitive (r : ℝ) (u v : UnitVector Spatial) : ℂ :=
  -(Complex.I*(⟪r • u.val,v.val⟫:ℝ))/(r^2:ℝ)

private theorem transverse_primitive {r : ℝ} (u v : UnitVector Spatial) (h : ⟪u.val,v.val⟫=0) :
    primitive r u v=0 := by simp [primitive,inner_smul_left,h]

/-- Multiplication by a single background wave increases the jet layer. -/
def gaugeShift {n : ℕ} (a : Fin n → ℂ) (X : Jet n) (k : Fin (n+1)) : DiracMatrix :=
  Fin.cases 0 (fun j => a j • X j.castSucc) k

private theorem shift_zero {n : ℕ} (X : Jet n) : gaugeShift (fun _ => 0) X=0 := by
  ext1 i
  exact Fin.cases rfl (fun j => by simp [gaugeShift]) i

/-- Taylor expansion of the Abelian gauge conjugation on n labelled waves.
Only powers through n can contribute on this jet. -/
def gaugePhase {n : ℕ} (a : Fin n → ℂ) (X : Jet n) : Jet n :=
  ∑ j ∈ Finset.range (n+1), (Complex.I^j/(j.factorial:ℂ)) • ((gaugeShift a)^[j] X)

/-- Every application increases the number of inserted waves. Thus the finite
gauge polynomial is the full exponential on the ordered jet. -/
theorem shift_nilpotent {n : ℕ} (a : Fin n → ℂ) (X : Jet n) {j : ℕ} (hj : n<j) :
    (gaugeShift a)^[j] X=0 := by
  have beyond (h : ℕ) : ∀ k : Fin (n+1), k.val<h → ((gaugeShift a)^[h] X) k=0 := by
    induction h with
    | zero => intro k hk; omega
    | succ h ih =>
      intro k
      refine Fin.cases (fun _ => ?_) (fun i hi => ?_) k
      · rw [Function.iterate_succ_apply',gaugeShift,Fin.cases_zero]
      · rw [Function.iterate_succ_apply',gaugeShift,Fin.cases_succ,ih i.castSucc (by
          change i.val+1<h+1 at hi
          exact Nat.lt_of_succ_lt_succ hi),smul_zero]
  ext1 k
  exact beyond j k (lt_of_le_of_lt (Nat.le_of_lt_succ k.isLt) hj)

theorem gaugePhase_exponential {n : ℕ} (a : Fin n → ℂ) (X : Jet n) :
    (∑' j : ℕ, (Complex.I^j/(j.factorial:ℂ)) • ((gaugeShift a)^[j] X))=gaugePhase a X := by
  apply tsum_eq_sum (s:=Finset.range (n+1))
  intro j hj
  rw [shift_nilpotent a X (by simpa [Finset.mem_range] using hj),smul_zero]

private theorem phase_zero {n : ℕ} (X : Jet n) : gaugePhase (fun _ => 0) X=X := by
  unfold gaugePhase
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [Function.iterate_succ_apply',shift_zero,smul_zero]
  · simp

def layerVirtuality {n : ℕ} (m : ℝ) (p : Spatial) (r : Fin n → ℝ)
    (u : Fin n → UnitVector Spatial) (σ : Equiv.Perm (Fin n)) (k : Fin (n+1)) : ℝ :=
  Fin.cases 0 (fun j => virtuality m p r u (prefixSet σ j)) k

private def flatFree {n : ℕ} (D : Fin (n+1) → ℝ) (X : Jet n) (k : Fin (n+1)) :=
  (D k:ℂ) • X k

/-- The scalar flat covariant Laplacian is gauge conjugate to the free one.
On each transverse wave its Gauss primitive vanishes exactly. -/
def flatMass {n : ℕ} (m : ℝ) (p : Spatial) (r : Fin n → ℝ) (b : Fin n → ℂ)
    (u v : Fin n → UnitVector Spatial) (σ : Equiv.Perm (Fin n)) (X : Jet n) : Jet n :=
  let a j := b (σ j) * primitive (r (σ j)) (u (σ j)) (v (σ j))
  gaugePhase a (flatFree (layerVirtuality m p r u σ) (gaugePhase (fun j => -a j) X))

private theorem flat_transverse {n : ℕ} (m : ℝ) (p : Spatial) (r : Fin n → ℝ) (b : Fin n → ℂ)
    (u v : Fin n → UnitVector Spatial) (ht : ∀ i, ⟪(u i).val,(v i).val⟫=0)
    (σ : Equiv.Perm (Fin n)) : flatMass m p r b u v σ=flatFree (layerVirtuality m p r u σ) := by
  ext1 X
  simp [flatMass,transverse_primitive _ _ (ht _),phase_zero]

/-- The ball functional calculus evaluated on the actual ordered solution.
The Fourier exponential uses the entire power series of the finite jet
operator. The variable y is integrated against the boundary preparation. -/
def transfer {n : ℕ} (μ : Measure Ball) (L : ℝ) (d : UnitVector Ball)
    (A : Jet n → Jet n) (X : Jet n) (k : Fin (n+1)) : DiracMatrix :=
  ∫ y, ∑' j : ℕ, ((Complex.I*((L^2*⟪d.val,y⟫:ℝ):ℂ))^j/(j.factorial:ℂ)) • ((A^[j] X) k) ∂μ

def char (μ : Measure Ball) (L : ℝ) (d : UnitVector Ball) (D : ℝ) : ℂ :=
  ∫ y, Complex.exp (Complex.I*((L^2*D*⟪d.val,y⟫:ℝ):ℂ)) ∂μ

private theorem transfer_null {n : ℕ} (μ : Measure Ball) [IsProbabilityMeasure μ] (L : ℝ) (d : UnitVector Ball)
    (A : Jet n → Jet n) (X : Jet n) (hA : A X=0) (h0 : A 0=0) (k : Fin (n+1)) :
    transfer μ L d A X k = X k := by
  have hk (j : ℕ) : A^[j+1] X=0 := by
    induction j with
    | zero => simpa using hA
    | succ j ih => rw [Function.iterate_succ_apply',ih,h0]
  unfold transfer
  have hsum (y : Ball) : (∑' j : ℕ, ((Complex.I*((L^2*⟪d.val,y⟫:ℝ):ℂ))^j/(j.factorial:ℂ)) • ((A^[j] X) k))=X k := by
    rw [tsum_eq_single 0]
    · simp
    · intro j hj
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [hk]
      simp
  simp only [hsum,integral_const,measureReal_univ_eq_one,one_smul]

private theorem transfer_diagonal {n : ℕ} (μ : Measure Ball) (L : ℝ) (d : UnitVector Ball)
    (D : Fin (n+1) → ℝ) (X : Jet n) (k : Fin (n+1)) :
    transfer μ L d (flatFree D) X k=char μ L d (D k) • X k := by
  have power (j : ℕ) : ((flatFree D)^[j] X) k=(D k:ℂ)^j • X k := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',flatFree,ih,smul_smul,pow_succ']
  unfold transfer char
  rw [←integral_smul_const]
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  let a : ℂ := Complex.I*((L^2*D k*⟪d.val,y⟫:ℝ):ℂ)
  have hs := (NormedSpace.expSeries_div_hasSum_exp ℂ a).smul_const (X k)
  rw [←Complex.exp_eq_exp_ℂ] at hs
  rw [←hs.tsum_eq]
  apply tsum_congr
  intro j
  rw [power,smul_smul]
  apply congrArg (· • X k)
  dsimp [a]
  push_cast
  rw [div_mul_eq_mul_div,←mul_pow]
  congr 2
  ring

private theorem last_mass {n : ℕ} (m : ℝ) (p : Spatial) (r : Fin n → ℝ)
    (u : Fin n → UnitVector Spatial) (σ : Equiv.Perm (Fin n)) :
    layerVirtuality m p r u σ (Fin.last n)=virtuality m p r u Finset.univ := by
  cases n with
  | zero =>
    simp [layerVirtuality,virtuality,chargedEnergy,sq_sqrt (by positivity : 0≤m^2+‖p‖^2)]
  | succ n =>
    have hi : prefixSet σ (Fin.last n)=Finset.univ := by
      ext i
      simp only [prefixSet,Finset.mem_map,Finset.mem_Iic,Finset.mem_univ,iff_true]
      exact ⟨σ.symm i, Fin.le_last _, σ.apply_symm_apply _⟩
    rw [←Fin.succ_last,layerVirtuality,Fin.cases_succ,hi]

/-- On every ordered jet, evaluating I + g(H_flat) - g(H_D) at its last
layer replaces its bare spin row by the ball characteristic at the total
invariant. Both background operators are evaluated on the same solution. -/
theorem ordered_endpoint {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E) (ε : Evolution)
    (c : Bool) {m : ℝ} (hm : 0<m) (p : Spatial) (r : Fin n → ℝ) (hr : ∀ i, 0<r i) (b : Fin n → ℂ)
    (u v : Fin n → UnitVector Spatial) (ht : ∀ i, ⟪(u i).val,(v i).val⟫=0)
    (σ : Equiv.Perm (Fin n)) (μ : Measure Ball) [IsProbabilityMeasure μ] (L : ℝ) (d : UnitVector Ball) :
    let X := solution plane ε c m p r b u v σ
    let k := Fin.last n
    X k+transfer μ L d (flatMass m p r b u v σ) X k-transfer μ L d (diracMass m p r b u v σ) X k =
      char μ L d (virtuality m p r u Finset.univ) • (word plane ε c m p r b u v σ * seaEnergyBand true m p) := by
  intro X k
  rw [flat_transverse m p r b u v ht σ,transfer_diagonal,
    transfer_null μ L d _ X (mass_on_solution plane ε c hm p r hr b u v σ) (diracMass_zero ..)]
  change X k + char μ L d (layerVirtuality m p r u σ (Fin.last n)) • X k - X k = _
  rw [add_sub_cancel_left,last_mass]
  have full (f : Fin n → DiracMatrix) : (List.ofFn f).take n=List.ofFn f :=
    List.take_of_length_le (by simp)
  simp [X,k,solution,word,prefixSet,full]

/-- Full multilinear response of the flat endpoint in the real transverse
test, summed over commuting photon labels. -/
def flatRow (Q : SpinTest) {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E) (ε : Evolution)
    (c : Bool) (m : ℝ) (p : Spatial) (r : Fin n → ℝ) (b : Fin n → ℂ)
    (u v : Fin n → UnitVector Spatial) (μ : Measure Ball) (L : ℝ) (d : UnitVector Ball) :=
  Q.val * ∑ σ : Equiv.Perm (Fin n),
    let X := solution plane ε c m p r b u v σ
    let k := Fin.last n
    X k+transfer μ L d (flatMass m p r b u v σ) X k-transfer μ L d (diracMass m p r b u v σ) X k

theorem flat_row_eq (Q : SpinTest) {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E) (ε : Evolution)
    (c : Bool) {m : ℝ} (hm : 0<m) (p : Spatial) (r : Fin n → ℝ) (hr : ∀ i, 0<r i) (b : Fin n → ℂ)
    (u v : Fin n → UnitVector Spatial) (ht : ∀ i, ⟪(u i).val,(v i).val⟫=0)
    (μ : Measure Ball) [IsProbabilityMeasure μ] (L : ℝ) (d : UnitVector Ball) :
    flatRow Q plane ε c m p r b u v μ L d =
      char μ L d (virtuality m p r u Finset.univ) • bareRow Q plane ε c m p r b u v := by
  unfold flatRow bareRow
  have H := ordered_endpoint plane ε c hm p r hr b u v ht
  simp only [H,←Finset.smul_sum,←Finset.sum_mul,mul_smul_comm,mul_assoc]

/-- With the identity left test this is the unsmeared four-component
radiation row before any positive-rest projection; all orderings are included
and the outgoing charged on-shell band is retained. -/
theorem unprojected_row_eq {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E) (ε : Evolution)
    (c : Bool) {m : ℝ} (hm : 0<m) (p : Spatial) (r : Fin n → ℝ) (hr : ∀ i, 0<r i) (b : Fin n → ℂ)
    (u v : Fin n → UnitVector Spatial) (ht : ∀ i, ⟪(u i).val,(v i).val⟫=0)
    (μ : Measure Ball) [IsProbabilityMeasure μ] (L : ℝ) (d : UnitVector Ball) :
    flatRow identityTest plane ε c m p r b u v μ L d =
      char μ L d (virtuality m p r u Finset.univ) •
        ((∑ σ : Equiv.Perm (Fin n), word plane ε c m p r b u v σ) * seaEnergyBand true m p) := by
  simpa [bareRow,identityTest] using flat_row_eq identityTest plane ε c hm p r hr b u v ht μ L d

theorem original_char (L : ℝ) (d : UnitVector Ball) (D : ℝ) :
    char (wilsonBallMeasure (Fin 248)) L d D =
      normalShellCharacteristic ((L^2*D) • d.val) := by
  unfold char normalShellCharacteristic
  simp [inner_smul_left]

/-- The smooth compactly supported probability preparation has density
exp(-2/(1-‖y‖²))/Z inside the same ball. -/
def smoothLaw : Measure Ball :=
  (ENNReal.ofReal normalization)⁻¹ • volume.withDensity (fun x : Ball => ENNReal.ofReal (weight x))

private theorem weight_int : Integrable weight (volume : Measure Ball) :=
  Integrable.of_integral_ne_zero normalization_pos.ne'

instance : IsProbabilityMeasure smoothLaw := by
  constructor
  change (ENNReal.ofReal normalization)⁻¹ * (volume.withDensity _ Set.univ)=1
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal weight_int (ae_of_all _ (fun x => (sq_nonneg _ : 0≤weight x)))]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr normalization_pos).ne' ENNReal.ofReal_ne_top

theorem smooth_char (L : ℝ) (d : UnitVector Ball) (D : ℝ) :
    char smoothLaw L d D=mark ((L^2*D) • d.val) := by
  unfold char smoothLaw
  rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal normalization_pos.le,
    integral_withDensity_eq_integral_toReal_smul₀ weight_int.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  change normalization⁻¹ • _ = (∫ y : Ball, Complex.exp (((⟪(L^2*D) • d.val,y⟫:ℝ):ℂ)*Complex.I)*(weight y:ℂ)) /
    (normalization:ℂ)
  simp only [Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul]
  congr 1
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [inner_smul_left,mul_comm,weight,ENNReal.toReal_ofReal (sq_nonneg (expNegInvGlue (1-‖y‖^2)))]

/-- Original radial domain, both unit transverse polarizations and strictly
positive photon energies as used by the exclusive cut. -/
def physical {n : ℕ} : Set (Directions n × (Fin n → ℝ)) :=
  {z | ∀ i, ⟪(z.1.1 i).val,(z.1.2 i).val⟫=0 ∧ 0<z.2 i}

private theorem physical_measurable (n : ℕ) : MeasurableSet (@physical n) := by
  unfold physical
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.inter
  · exact measurableSet_eq_fun (by fun_prop) measurable_const
  · exact measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_snd)

def measuredCut (Q : SpinTest) {n : ℕ} {E : Type*} [NormedAddCommGroup E] (plane : Plane E)
    (ε : Evolution) (c : Bool) (m L : ℝ) (d : UnitVector Ball) (μ : Measure Ball)
    (z : Directions n × (Fin n → ℝ)) :=
  let u := z.1.1
  let v := z.1.2
  let r := z.2
  let p := -(∑ i,r i • (u i).val)
  (∏ i, r i) * ‖flatRow Q plane ε c m p r (fun i => ↑(r i/(m+r i))) u v μ L d‖^2

private theorem measured_eq (Q : SpinTest) {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E)
    (ε : Evolution) (c : Bool) {m : ℝ} (hm : 0<m) (L : ℝ) (d : UnitVector Ball)
    (μ : Measure Ball) [IsProbabilityMeasure μ] (F : Ball → ℂ)
    (hF : ∀ D : ℝ, char μ L d D=F ((L^2*D) • d.val))
    (z : Directions n × (Fin n → ℝ)) (hz : z∈physical) :
    measuredCut Q plane ε c m L d μ z=cutWith F Q plane ε none c m L d z := by
  have hr (i) := (hz i).2
  have ht (i) := (hz i).1
  let p := -(∑ i,z.2 i • (z.1.1 i).val)
  have v : virtuality m p z.2 z.1.1 Finset.univ=(restEnergy m z.1.1 z.2)^2-m^2 := by
    simp [p,virtuality,restEnergy,totalEnergy,abs_of_pos (hr _)]
  dsimp only [p] at v
  simp only [measuredCut,flat_row_eq Q plane ε c hm _ z.2 hr _ _ _ ht μ L d,v,hF,
    cutWith,abs_of_pos (hr _)]
  rfl

/-- The absolute integral of the actual flat endpoint response at every fixed
multiplicity for the smooth squared-state preparation, and through 124
photons for the original unweighted ball. -/
theorem physical_cuts (Q : SpinTest) {E : Type*} [NormedAddCommGroup E] {n : ℕ} (plane : Plane E)
    (ε : Evolution) (c : Bool) {m L : ℝ} (hm : 0<m) (hL : 0<L)
    (d : UnitVector Ball) (μ : Measure (Directions n)) [IsFiniteMeasure μ] :
    IntegrableOn (measuredCut Q plane ε c m L d smoothLaw) physical (μ.prod volume) ∧
    (n≤124 → IntegrableOn (measuredCut Q plane ε c m L d (wilsonBallMeasure (Fin 248))) physical (μ.prod volume)) := by
  constructor
  · exact (treeCut_integrable Q plane ε none c hm hL d μ).integrableOn.congr_fun
      (fun z hz => (measured_eq Q plane ε c hm L d smoothLaw mark (smooth_char L d) z hz).symm)
      (physical_measurable n)
  · intro hn
    exact (OpenRadiativeUniform.original_cut_integrable Q hn plane ε none c hm hL d μ).integrableOn.congr_fun
      (fun z hz => (measured_eq Q plane ε c hm L d _ normalShellCharacteristic (original_char L d) z hz).symm)
      (physical_measurable n)

end UV.OpenRadiativeFlatAction
