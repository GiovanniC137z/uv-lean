import UV.ThermalPairModes
import UV.ThermalPairOccupationSign
import UV.ThermalFockTrace

/-! Operator-norm smearing of fermionic modes and the heat-normalized
equal-position canonical anticommutator on the spatial torus. -/

noncomputable section
namespace UV.ThermalPair.Smeared
open Filter Real UV.SectorPlane ContinuousLinearMap
open scoped Topology ComplexConjugate ComplexInnerProductSpace

variable {ι H : Type*} [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Distinct momentum modes of one spin/species slot on the same Hilbert space. -/
def MixedCAR (A : ι → H →L[ℂ] H) : Prop :=
  ∀ i j, star (A i)*A j+A j*star (A i) = if i=j then 1 else 0

def truncate (A : ι → H →L[ℂ] H) (f : ι → ℂ) (S : Finset ι) := ∑ i ∈ S, f i • A i

/-- The finite anticommutator is sesquilinear, including all off-diagonal
momentum pairs before cancellation. -/
theorem finite_mixed {A : ι → H →L[ℂ] H} (hA : MixedCAR A) (f g : ι → ℂ) (S : Finset ι) :
    star (truncate A f S)*truncate A g S + truncate A g S*star (truncate A f S) =
      (∑ i ∈ S, conj (f i)*g i) • 1 := by
  simp only [truncate,star_sum,star_smul,Finset.sum_mul,Finset.mul_sum,smul_mul_smul_comm]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [←Finset.sum_add_distrib,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [←Finset.sum_add_distrib]
  calc
    _ = ∑ j ∈ S, (conj (f j)*g i) • (star (A j)*A i + A i*star (A j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_add,mul_comm (g i) (star (f j))]
      rfl
    _ = _ := by
      have elem (j : ι) := hA j i
      simp_rw [elem]
      simp [smul_ite,hi]

private theorem finite_square {A : ι → H →L[ℂ] H} (hA : MixedCAR A) (f : ι → ℂ) (S : Finset ι) :
    star (truncate A f S)*truncate A f S + truncate A f S*star (truncate A f S) =
      ((∑ i ∈ S, ‖f i‖^2 : ℝ):ℂ) • 1 := by
  simpa only [Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow] using finite_mixed hA f f S

/-- Square-summability of coefficients gives unconditional convergence in
operator norm over finite momentum sets. -/
theorem smear_summable {A : ι → H →L[ℂ] H} (hA : MixedCAR A) {f : ι → ℂ}
    (hf : Summable (fun i => ‖f i‖^2)) : Summable (fun i => f i • A i) := by
  apply summable_iff_vanishing_norm.mpr
  intro ε hε
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp hf (ε^2) (sq_pos_of_pos hε)
  refine ⟨S,fun T ht => ?_⟩
  have hcap := (car_field_norm (truncate A f T) (Finset.sum_nonneg fun i _ => sq_nonneg ‖f i‖)
    (finite_square hA f T)).1
  apply hcap.trans_lt ((sqrt_lt' hε).mpr ?_)
  exact (le_abs_self _).trans_lt (hS T ht)

def field (A : ι → H →L[ℂ] H) (f : ι → ℂ) := ∑' i, f i • A i

/-- The norm limit has the same scalar anticommutator as the finite
fields, with complex inner product coefficients for differing smearings. -/
theorem field_mixed {A : ι → H →L[ℂ] H} (hA : MixedCAR A) {f g : ι → ℂ}
    (hf : Summable (fun i => ‖f i‖^2)) (hg : Summable (fun i => ‖g i‖^2))
    {z : ℂ} (hz : HasSum (fun i => conj (f i)*g i) z) :
    star (field A f)*field A g + field A g*star (field A f) = z • 1 := by
  have F : Tendsto (truncate A f) atTop (𝓝 (field A f)) := (smear_summable hA hf).hasSum
  have G : Tendsto (truncate A g) atTop (𝓝 (field A g)) := (smear_summable hA hg).hasSum
  apply tendsto_nhds_unique ((F.star.mul G).add (G.mul F.star))
  simpa only [finite_mixed hA] using (show Tendsto (fun S : Finset ι => (∑ i ∈ S, conj (f i)*g i) • (1:H →L[ℂ] H)) atTop _ from Filter.Tendsto.smul hz tendsto_const_nhds)

theorem field_square {A : ι → H →L[ℂ] H} (hA : MixedCAR A) {f : ι → ℂ}
    (hf : Summable (fun i => ‖f i‖^2)) :
    (field A f).adjoint.comp (field A f)+(field A f).comp (field A f).adjoint =
      ((∑' i, ‖f i‖^2 : ℝ):ℂ) • ContinuousLinearMap.id ℂ H := by
  apply field_mixed hA hf hf
  simpa only [Complex.conj_mul',Complex.ofRealCLM_apply,Complex.ofReal_pow] using (Complex.ofRealCLM.hasSum hf.hasSum)

/-- One spin/species field in the spatial chart, with its complete unit
complex Fourier phase and its V⁻¹ᐟ² heat coefficient. -/
def heatCoefficient (d V κ r : ℝ) (x : ChargeSpatialMomentum) (k : OrderedHopWinding) : ℂ :=
  ((exp (-(κ*r)*‖orderedTorusMomentum (fun _ => d) k‖^2)/sqrt V:ℝ):ℂ)*
    Complex.exp (Complex.I*(inner ℝ (orderedTorusMomentum (fun _ => d) k) x:ℂ))

theorem heatCoefficient_square {V : ℝ} (hV : 0<V) (d κ r : ℝ) (x : ChargeSpatialMomentum) (k : OrderedHopWinding) :
    ‖heatCoefficient d V κ r x k‖^2 =
      exp (-(2*κ*r)*‖orderedTorusMomentum (fun _ => d) k‖^2)/V := by
  simp only [heatCoefficient,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.I_re,zero_mul,
    Complex.ofReal_im,mul_zero,sub_zero,exp_zero,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,sq_sqrt hV.le]
  rw [sq,←Real.exp_add]
  congr 2
  ring

/-- The exact same-slot CAR for each positive lapse, with a momentum-mode
zero contribution included and independent of the insertion position. -/
theorem heat_field_car {A : OrderedHopWinding → H →L[ℂ] H} (hA : MixedCAR A)
    {d V κ r : ℝ} (hd : 0<d) (hV : 0<V) (ht : 0<κ*r) (x : ChargeSpatialMomentum) :
    let B := field A (heatCoefficient d V κ r x)
    B.adjoint.comp B+B.comp B.adjoint = (heatCAR d V κ r:ℂ) • ContinuousLinearMap.id ℂ H := by
  obtain ⟨_,_,bound⟩ := ordered_torus_gaussian_shift (δ := fun _ => d) (fun _ => hd) (a := 2*κ*r) (by linarith)
  have hg := (bound 1 (by norm_num) le_rfl 0).1
  simp only [mul_one,add_zero] at hg
  have hs : Summable (fun i => ‖heatCoefficient d V κ r x i‖^2) := by
    simpa only [heatCoefficient_square hV] using hg.div_const V
  simpa only [heatCoefficient_square hV,tsum_div_const,heatCAR] using field_square hA hs


/-- The mixed CAR for arbitrary Hilbert-space smearings has the exact
one-particle inner product on the right. -/
theorem field_inner {A : ι → H →L[ℂ] H} (hA : MixedCAR A) (f g : ℓ²(ι,ℂ)) :
    star (field A f)*field A g+field A g*star (field A f) = ⟪f,g⟫ • 1 := by
  apply field_mixed hA
  · simpa using (lp.hasSum_norm (p:=2) (by norm_num) f).summable
  · simpa using (lp.hasSum_norm (p:=2) (by norm_num) g).summable
  · simpa only [RCLike.inner_apply,mul_comm] using lp.hasSum_inner f g

/-- The other CAR passes through the same norm limit. Taking adjoints
likewise yields anticommutation of two creation operators. -/
theorem field_anticommutes {A : ι → H →L[ℂ] H} (hA : MixedCAR A)
    (ha : ∀ i j, A i*A j+A j*A i=0) (f g : ℓ²(ι,ℂ)) :
    field A f*field A g+field A g*field A f=0 := by
  have F : Tendsto (truncate A f) atTop (𝓝 (field A f)) :=
    (smear_summable hA (by simpa using (lp.hasSum_norm (p:=2) (by norm_num) f).summable)).hasSum
  have G : Tendsto (truncate A g) atTop (𝓝 (field A g)) :=
    (smear_summable hA (by simpa using (lp.hasSum_norm (p:=2) (by norm_num) g).summable)).hasSum
  have eq (S : Finset ι) : truncate A f S*truncate A g S+truncate A g S*truncate A f S=0 := by
    simp only [truncate,Finset.sum_mul,Finset.mul_sum,smul_mul_smul_comm]
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    rw [mul_comm (g i) (f j),←smul_add,ha,smul_zero]
  apply tendsto_nhds_unique ((F.mul G).add (G.mul F))
  simpa only [eq] using (tendsto_const_nhds : Tendsto (fun _ : Finset ι => (0:H →L[ℂ] H)) atTop _)

section Occupations

variable {α : Type*}

private theorem weighted_norm (e : α ≃ α) (w : α → ℂ) (hw : ∀ i, ‖w i‖≤1)
    (v : ℓ²(α,ℂ)) (i : α) :
    ‖w i*v (e i)‖^2≤‖v (e i)‖^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw i)

private theorem weighted_summable (e : α ≃ α) (w : α → ℂ) (hw : ∀ i, ‖w i‖≤1)
    (v : ℓ²(α,ℂ)) : Summable (fun i => ‖w i*v (e i)‖^2) := by
  have hv : Summable (fun i => ‖v i‖^2) := by simpa using (lp.hasSum_norm (p:=2) (by norm_num) v).summable
  exact (e.summable_iff.mpr hv).of_nonneg_of_le (fun _ => sq_nonneg _) (weighted_norm e w hw v)

private def weightedLinear (e : α ≃ α) (w : α → ℂ) (hw : ∀ i, ‖w i‖≤1) :
    ℓ²(α,ℂ) →ₗ[ℂ] ℓ²(α,ℂ) where
  toFun v := ⟨fun i => w i*v (e i), memℓp_gen (by simpa using weighted_summable e w hw v)⟩
  map_add' v u := lp.ext <| funext fun i => mul_add _ _ _
  map_smul' c v := lp.ext <| funext fun i => by change w i*(c*v (e i)) = c*(w i*v (e i)); ring

private theorem weighted_bound (e : α ≃ α) (w : α → ℂ) (hw : ∀ i, ‖w i‖≤1) (v : ℓ²(α,ℂ)) :
    ‖weightedLinear e w hw v‖≤1*‖v‖ := by
  have hv : HasSum (fun i => ‖v i‖^2) (‖v‖^2) := by simpa using lp.hasSum_norm (p:=2) (by norm_num) v
  have ev : Summable (fun i => ‖v (e i)‖^2) := (e.summable_iff (f:=fun i => ‖v i‖^2)).mpr hv.summable
  have sq : (∑' i, ‖w i*v (e i)‖^2) ≤ ‖v‖^2 := calc
    _ ≤ ∑' i, ‖v (e i)‖^2 := (weighted_summable e w hw v).tsum_le_tsum (weighted_norm e w hw v) ev
    _ = ∑' i, ‖v i‖^2 := e.tsum_eq (fun i => ‖v i‖^2)
    _ = _ := hv.tsum_eq
  rw [one_mul]
  apply lp.norm_le_of_tsum_le (p:=2) (by norm_num : 0<(2:ENNReal).toReal) (norm_nonneg v)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  exact sq

/-- A bounded weighted permutation of the normalized occupation basis. -/
private def weighted (e : α ≃ α) (w : α → ℂ) (hw : ∀ i, ‖w i‖≤1) :
    ℓ²(α,ℂ) →L[ℂ] ℓ²(α,ℂ) := (weightedLinear e w hw).mkContinuous 1 (weighted_bound e w hw)

private theorem weighted_apply (e : α ≃ α) (w : α → ℂ) (hw : ∀ i, ‖w i‖≤1)
    (v : ℓ²(α,ℂ)) (i : α) : weighted e w hw v i=w i*v (e i) := rfl

private theorem weighted_adjoint (e : α ≃ α) (w z : α → ℂ) (hw : ∀ i, ‖w i‖≤1) (hz : ∀ i, ‖z i‖≤1)
    (hc : ∀ i, conj (w (e.symm i))=z i) :
    (weighted e w hw).adjoint = weighted e.symm z hz := by
  symm
  apply (eq_adjoint_iff ..).mpr
  intro v u
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum,←e.tsum_eq (fun i => inner ℂ (weighted e.symm z hz v i) (u i))]
  apply tsum_congr
  intro i
  simp only [weighted_apply,RCLike.inner_apply, map_mul,e.symm_apply_apply,←hc,Complex.conj_conj]
  ring

variable {K Γ : Type*} [LinearOrder K]
open Occupation

/-- Finite fermion occupation sets with an optional spectator label. All
square-summable superpositions of configurations are allowed. -/
abbrev Fock (K Γ : Type*) := ℓ²(Finset K × Γ,ℂ)

private def flip (i : K) : (Finset K × Γ) ≃ (Finset K × Γ) where
  toFun z := (toggle i z.1,z.2)
  invFun z := (toggle i z.1,z.2)
  left_inv z := by simp
  right_inv z := by simp

def annihilator (i : K) : Fock K Γ →L[ℂ] Fock K Γ :=
  weighted (flip i) (fun z => if i∈z.1 then 0 else sign i z.1)
    (fun z => by by_cases hi : i∈z.1 <;> simp [hi])

def creator (i : K) : Fock K Γ →L[ℂ] Fock K Γ :=
  weighted (flip i).symm (fun z => if i∈z.1 then sign i z.1 else 0)
    (fun z => by by_cases hi : i∈z.1 <;> simp [hi])

theorem annihilator_apply (i : K) (v : Fock K Γ) (S : Finset K) (γ : Γ) :
    annihilator i v (S,γ)=(if i∈S then 0 else sign i S)*v (toggle i S,γ) := rfl

theorem creator_apply (i : K) (v : Fock K Γ) (S : Finset K) (γ : Γ) :
    creator i v (S,γ)=(if i∈S then sign i S else 0)*v (toggle i S,γ) := rfl

theorem occupation_adjoint (i : K) : (annihilator (Γ:=Γ) i).adjoint=creator i := by
  apply weighted_adjoint
  rintro ⟨S,γ⟩
  change conj (if i ∈ toggle i S then (0:ℂ) else sign i (toggle i S)) = _
  by_cases h : i∈S <;> simp [h,Occupation.sign]

/-- Exact mixed CAR on the full occupation Hilbert space, including the
sign between distinct spin/species slots and vacuum boundary configurations. -/
theorem occupation_mixed : MixedCAR (annihilator (K:=K) (Γ:=Γ)) := by
  intro i j
  rw [star_eq_adjoint,occupation_adjoint]
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext z
  obtain ⟨S,γ⟩ := z
  by_cases hij : i=j
  · subst j
    rw [if_pos rfl]
    change creator i (annihilator i v) (S,γ)+annihilator i (creator i v) (S,γ)=v (S,γ)
    by_cases h : i∈S <;> simp [annihilator_apply,creator_apply,h,←mul_assoc,Occupation.sign,←Complex.ofReal_mul]
  · rw [if_neg hij]
    change creator i (annihilator j v) (S,γ)+annihilator j (creator i v) (S,γ)=0
    by_cases hi : i∈S <;> by_cases hj : j∈S <;>
      simp [annihilator_apply,creator_apply,mem_toggle_other hij,mem_toggle_other (Ne.symm hij),hi,hj,←mul_assoc]
    rw [sign_toggle_comm hij,toggle_comm j i]; ring

/-- Pure annihilators anticommute, including nilpotence of each mode. -/
theorem occupation_anticommutes (i j : K) :
    annihilator (Γ:=Γ) i*annihilator j+annihilator j*annihilator i=0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext ⟨S,γ⟩
  change annihilator i (annihilator j v) (S,γ)+annihilator j (annihilator i v) (S,γ)=0
  by_cases hij : i=j
  · subst j
    by_cases h : i∈S <;> simp [annihilator_apply,h]
  · by_cases hi : i∈S <;> by_cases hj : j∈S <;>
      simp [annihilator_apply,mem_toggle_other hij,mem_toggle_other (Ne.symm hij),hi,hj,←mul_assoc]
    rw [sign_toggle_comm hij,toggle_comm j i]; ring

end Occupations

section Torus

/-- A fixed enumeration determines only the occupation basis signs. -/
private noncomputable local instance : LinearOrder PairFermionMode :=
  let embedding := Countable.exists_injective_nat PairFermionMode
  LinearOrder.lift' embedding.choose embedding.choose_spec

abbrev MatterOccupation := Fock PairFermionMode (MaxwellMode →₀ ℕ)

/-- The occupation basis here is exactly the configuration space of the
free comparison trace: matter occupations are zero or one and photon
occupations are arbitrary nonnegative integers of finite support. -/
def freeOccupationEquiv : (Finset PairFermionMode × (MaxwellMode →₀ ℕ)) ≃ FreeOccupation where
  toFun z := ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm (Finsupp.indicator z.1 (fun _ _ => 1),z.2),
    fun i => by simp only [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl,Finsupp.indicator_apply]; split <;> decide⟩
  invFun a := ((Finsupp.sumFinsuppEquivProdFinsupp a.val).1.support,(Finsupp.sumFinsuppEquivProdFinsupp a.val).2)
  left_inv z := by
    simp only [Equiv.apply_symm_apply]
    congr 1
    ext i
    simp [Finsupp.mem_support_iff]
  right_inv a := by
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    cases i with
    | inl j =>
      simp only [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl,Finsupp.indicator_apply,Finsupp.mem_support_iff,
        Finsupp.fst_sumFinsuppEquivProdFinsupp]
      have le := a.property j
      split <;> omega
    | inr j => exact Finsupp.snd_sumFinsuppEquivProdFinsupp a.val j

def torusMode (a : Fin 4) (k : OrderedHopWinding) : MatterOccupation →L[ℂ] MatterOccupation :=
  annihilator (a,k)

theorem torus_mode_car (a : Fin 4) : MixedCAR (torusMode a) := by
  intro k l
  simpa only [torusMode,Prod.mk.injEq,true_and] using
    occupation_mixed (K:=PairFermionMode) (Γ:=MaxwellMode →₀ ℕ) (a,k) (a,l)

/-- All four physical spin/species slots act on one occupation Hilbert
space. The Maxwell occupations are carried through each fermion insertion. -/
def torusField (a : Fin 4) (d V κ r : ℝ) (x : ChargeSpatialMomentum) :
    MatterOccupation →L[ℂ] MatterOccupation := field (torusMode a) (heatCoefficient d V κ r x)

theorem torus_field_car (a : Fin 4) {d V κ r : ℝ} (hd : 0<d) (hV : 0<V)
    (hr : 0<κ*r) (x : ChargeSpatialMomentum) :
    let A := torusField a d V κ r x
    A.adjoint.comp A+A.comp A.adjoint = (heatCAR d V κ r:ℂ) • ContinuousLinearMap.id ℂ MatterOccupation :=
  heat_field_car (torus_mode_car a) hd hV hr x

/-- At positive heat width the operator-valued Fourier series is continuous
in position; its absolute majorant is the single-lapse torus heat sum. -/
theorem torus_field_continuous (a : Fin 4) {d V κ r : ℝ} (hd : 0<d) (hV : 0<V)
    (hr : 0<κ*r) : Continuous (torusField a d V κ r) := by
  obtain ⟨_,_,budget⟩ := ordered_torus_gaussian_shift (δ := fun _ => d) (fun _ => hd) hr
  have hs := (budget 1 (by norm_num) le_rfl 0).1
  simp only [mul_one,add_zero] at hs
  apply continuous_tsum (u := fun k => exp (-(κ*r)*‖orderedTorusMomentum (fun _ => d) k‖^2)/sqrt V)
  · intro k
    unfold heatCoefficient
    fun_prop
  · exact hs.div_const _
  · intro k x
    have ha : ‖torusMode a k‖≤1 := by
      have eq := torus_mode_car a k k
      rw [if_pos rfl] at eq
      have norm := (car_field_norm (torusMode a k) (s:=1) zero_le_one (by simpa using eq)).1
      simpa using norm
    rw [norm_smul]
    apply (mul_le_of_le_one_right (norm_nonneg _) ha).trans_eq
    simp only [heatCoefficient,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.I_re,zero_mul,
      Complex.ofReal_im,mul_zero,sub_zero,exp_zero,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (exp_pos _).le (sqrt_pos.mpr hV).le)]

def torusCurrent (d V κ r : ℝ) (x : ChargeSpatialMomentum) (dir : UnitVector ChargeSpatialMomentum) :
    MatterOccupation →L[ℂ] MatterOccupation :=
  pairCreation dir (fun a => torusField (a.castAdd 2) d V κ r x)
    (fun a => torusField (Fin.natAdd 2 a) d V κ r x)

private theorem spin_continuous (i j : Fin 2) : Continuous (fun u : UnitVector ChargeSpatialMomentum => spinPair u i j) := by
  have coord (k : Fin 3) : Continuous (fun u : UnitVector ChargeSpatialMomentum => (u.val k:ℂ)) :=
    Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp continuous_subtype_val)
  fin_cases i <;> fin_cases j <;> simp [spinPair] <;> fun_prop

theorem torus_current_continuous {d V κ r : ℝ} (hd : 0<d) (hV : 0<V) (hr : 0<κ*r) :
    Continuous (fun z : ChargeSpatialMomentum × UnitVector ChargeSpatialMomentum => torusCurrent d V κ r z.1 z.2) := by
  unfold torusCurrent pairCreation
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  exact ((spin_continuous i j).comp continuous_snd).smul
    (((adjoint.continuous.comp ((torus_field_continuous _ hd hV hr).comp continuous_fst))).clm_comp
      (adjoint.continuous.comp ((torus_field_continuous _ hd hV hr).comp continuous_fst)))

open MeasureTheory
variable {X ν : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The magnetic form estimate for the concrete occupation fields. The two
species use disjoint spin slots in the same Hilbert space. A measurable
position and unit direction suffice for the current-row measurability. -/
theorem projected_fock_form (u : ν → Lp ℂ 2 μ) (hu : Orthonormal ℂ u) {d V κ : ℝ} (hd : 0<d) (hV : 0<V) (hκ : 0<κ) :
    ∃ C : ℝ, 0≤C ∧ ∀ r∈Set.Ioc (0:ℝ) 1, ∀ (ψ : MatterOccupation), ‖ψ‖=1 →
      ∀ (pos : X → ChargeSpatialMomentum) (dir : X → UnitVector ChargeSpatialMomentum),
      Measurable pos → Measurable dir →
      let J := fun x => torusCurrent d V κ r (pos x) (dir x)
      let f := fun x => (J x+(J x).adjoint) ψ
      ∀ (k : ν → ℝ) (a : ν → MatterOccupation) (g : ℝ), (∀ i, 0≤k i) →
      Summable (fun i => k i*‖a i‖^2) →
      let W := fun i => sqrt 2*g*exp (-r*k i)*sqrt (k i)*(⟪a i,currentMode (u i) f⟫).re
      Summable (fun i => |W i|) ∧
        (∑' i,k i*‖a i‖^2)/2-g^2*μ.real Set.univ*C/r^3 ≤ (∑' i,k i*‖a i‖^2)+∑' i,W i := by
  let basis : HilbertBasis (Finset PairFermionMode × (MaxwellMode →₀ ℕ)) ℂ MatterOccupation :=
    ⟨LinearIsometryEquiv.refl ℂ _⟩
  obtain ⟨C,hC,budget⟩ := projected_car_form basis u hu hd hV hκ
  refine ⟨C,hC,?_⟩
  intro r hr ψ hψ pos dir hp hd' J f
  have ht := mul_pos hκ hr.1
  apply budget r hr ψ hψ dir (fun x a => torusField (a.castAdd 2) d V κ r (pos x))
    (fun x a => torusField (Fin.natAdd 2 a) d V κ r (pos x))
    (fun x _ => torus_field_car _ hd hV ht (pos x)) (fun x _ => torus_field_car _ hd hV ht (pos x))
  have hJ := torus_current_continuous hd hV ht
  letI : SecondCountableTopology (UnitVector ChargeSpatialMomentum) :=
    TopologicalSpace.Subtype.secondCountableTopology {v : ChargeSpatialMomentum | ‖v‖ = 1}
  have hc := (hJ.add (adjoint.continuous.comp hJ)).clm_apply (continuous_const (y := ψ))
  exact hc.stronglyMeasurable.comp_measurable (hp.prodMk hd') |>.aestronglyMeasurable

end Torus

end UV.ThermalPair.Smeared
