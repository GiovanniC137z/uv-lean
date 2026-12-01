import UV.WilsonChargeOpenMass
import UV.WilsonChargeDressedMarks
import UV.WilsonPhotonSpatialMarks

/-! Ordered charge marks for the full physical open Wilson line. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Filter UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexInnerProductSpace ComplexConjugate Topology

section MatrixAction
variable {I : Type*}
private abbrev H (I : Type*) := ℓ²(I,ℂ)
private abbrev Op (I : Type*) := H I →L[ℂ] H I

private theorem matrix_operator_ext {A B : Op I} (eq : ∀ i j,
    ⟪modeBasis I i,A (modeBasis I j)⟫=⟪modeBasis I i,B (modeBasis I j)⟫) : A=B := by
  let b := modeBasis I
  have cols (j) : A (b j)=B (b j) := by
    apply b.repr.injective
    ext i
    exact (b.repr_apply_apply _ _).trans ((eq i j).trans (b.repr_apply_apply _ _).symm)
  ext x : 1
  apply (A.hasSum (b.hasSum_repr x)).unique
  apply (B.hasSum (b.hasSum_repr x)).congr_fun
  intro j
  simp only [map_smul,cols]

private def action (a : HSKernel I) := fullMatrixOperator (matrixEntry a) (matrix_entry_square a)

private theorem action_bound (a : HSKernel I) : ‖action a‖≤‖a‖ := by
  let r (i : I) : H I := ⟨fun j => conj (a (i,j)), memℓp_gen (by simpa [matrixEntry] using (matrix_entry_square a).prod_factor i)⟩
  have row (i) : ‖r i‖^2=∑' j,‖a (i,j)‖^2 := by
    simpa [r] using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (r i)
  have sq : ‖a‖^2=∑' p : I×I,‖a p‖^2 := by simpa using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) a
  unfold action fullMatrixOperator
  apply (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _).trans
  change Real.sqrt (∑' i,‖r i‖^2)≤‖a‖
  simp_rw [row]
  have tot : Summable (fun p : I×I => ‖a p‖^2) := matrix_entry_square a
  rw [←tot.tsum_prod,←sq,Real.sqrt_sq (norm_nonneg _)]

/-- The full Fourier matrix acts continuously from Hilbert–Schmidt norm
to operator norm. The same action is used for every differentiated hop. -/
def chargeMatrixAction (I : Type*) : HSKernel I →L[ℂ] Op I :=
  let A : HSKernel I→ₗ[ℂ] Op I := {
    toFun := action
    map_add' := fun a b => matrix_operator_ext fun i j => by
      simp only [action,ContinuousLinearMap.add_apply,inner_add_right,full_matrix_entry]; rfl
    map_smul' := fun c a => matrix_operator_ext fun i j => by
      simp only [action,ContinuousLinearMap.smul_apply,inner_smul_right,full_matrix_entry]; rfl }
  A.mkContinuous 1 (fun a => by simpa only [one_mul] using action_bound a)
end MatrixAction

/-- A further labelled derivative either creates a new marked visit in a gap
or increments the order at an existing visit. Repeated lists record distinct
placements and their multiplicities. -/
def openMarkStep : List ℕ → List (List ℕ)
  | [] => [[1]]
  | j::tail => (1::j::tail)::((j+1)::tail)::(openMarkStep tail).map (List.cons j)

def openMarkWords : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (openMarkWords n).flatMap openMarkStep

private theorem step_degree {w u : List ℕ} (hu : u∈openMarkStep w) :
    u.sum=w.sum+1 ∧ ((∀ j∈w,0<j) → ∀ j∈u,0<j) := by
  induction w generalizing u with
  | nil =>
    simp [openMarkStep] at hu
    subst u
    simp
  | cons k w ih =>
    simp only [openMarkStep,List.mem_cons,List.mem_map] at hu
    rcases hu with rfl | rfl | ⟨v,hv,rfl⟩
    · simp [Nat.add_comm]
    · constructor
      · simp only [List.sum_cons]; omega
      · intro h j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Nat.zero_lt_succ _
        · exact h _ (List.mem_cons_of_mem _ hj)
    · obtain ⟨hd,hpos⟩ := ih hv
      constructor
      · simp only [List.sum_cons]; omega
      · intro h j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact h _ List.mem_cons_self
        · exact hpos (fun t ht => h _ (List.mem_cons_of_mem _ ht)) _ hj

/-- Every visited slot carries at least one derivative, and the sum of its
orders is exactly the Taylor order, even when several marks coincide. -/
theorem open_mark_degree {p : ℕ} {u : List ℕ} (hu : u∈openMarkWords p) :
    u.sum=p ∧ ∀ j∈u,0<j := by
  induction p generalizing u with
  | zero =>
    simp [openMarkWords] at hu
    subst u
    simp
  | succ p ih =>
    obtain ⟨v,hv,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨hd,hpos⟩ := ih hv
    exact ⟨(step_degree hu).1.trans (congrArg (·+1) hd),(step_degree hu).2 hpos⟩

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

/-- One minus sign per visited vertex, with the free or interacting inverse
to the left of each marked hop and the principal division on the source. -/
def openMarkedWord (R : E) (A : ℕ→E) (D : E) : List ℕ→E
  | [] => R*D
  | j::tail => (-R*A j)*openMarkedWord R A D tail

private theorem step_deriv (R : ℝ→E) (A : ℕ→ℝ→E) (D : E)
    (hR : ∀ e,HasDerivAt R (-(R e*A 1 e*R e)) e)
    (hA : ∀ j e,HasDerivAt (A j) (A (j+1) e) e) (w : List ℕ) (e : ℝ) :
    let word := fun t => openMarkedWord (R t) (fun j => A j t) D
    HasDerivAt (fun t => word t w) (((openMarkStep w).map (word e)).sum) e := by
  intro word
  induction w with
  | nil =>
    apply ((hR e).mul_const D).congr_deriv
    change -(R e*A 1 e*R e)*D=_
    simp [word,openMarkStep,openMarkedWord,mul_assoc]
  | cons j w ih =>
    apply (((hR e).neg.mul (hA j e)).mul ih).congr_deriv
    simp only [word,openMarkStep,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
      openMarkedWord,Pi.mul_apply,Pi.neg_apply,neg_neg,List.sum_map_mul_left]
    noncomm_ring

private theorem list_deriv {α : Type*} (w : α→ℝ→E) (d : α→E) (e : ℝ)
    (hd : ∀ i,HasDerivAt (w i) (d i) e) (s : List α) :
    HasDerivAt (fun t => (s.map (fun i => w i t)).sum) ((s.map d).sum) e := by
  induction s with
  | nil => simpa using hasDerivAt_const e (0:E)
  | cons i s ih => exact (hd i).add ih

omit [NormedAlgebra ℝ E] in
private theorem flatten_sum {α β : Type*} (f : α→List β) (w : β→E) (s : List α) :
    ((s.flatMap f).map w).sum=(s.map fun a => ((f a).map w).sum).sum := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [ih]

theorem ordered_inverse_derivatives (R : ℝ→E) (A : ℕ→ℝ→E) (D : E)
    (hR : ∀ e,HasDerivAt R (-(R e*A 1 e*R e)) e)
    (hA : ∀ j e,HasDerivAt (A j) (A (j+1) e) e) (p : ℕ) :
    iteratedDeriv p (fun t => R t * D)=fun e =>
      ((openMarkWords p).map (openMarkedWord (R e) (fun j => A j e) D)).sum := by
  induction p with
  | zero => simp [openMarkWords,openMarkedWord]
  | succ p ih =>
    rw [iteratedDeriv_succ,ih]
    funext e
    rw [openMarkWords,flatten_sum]
    exact (list_deriv _ _ e (fun w => step_deriv R A D hR hA w e) (openMarkWords p)).deriv

section Physical
private abbrev Slot := FourierSpinSlot
private abbrev M := normalizedTorusVolume
variable {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ) (hh : ∀ j,1≤h j)
    {X : Fin 4→Bool→Torus→ℝ} (meas : ∀ j b,Measurable (X j b))
    (mom : ∀ j b (n : ℕ),MemLp (fun x => |X j b x|^n) 2 M)
    (rev : ∀ j x,X j false x= -X j true (x-wilsonAxisDisplacement j (h j)))

def openHopMark (q : ℕ) (e : ℝ) := chargeMatrixAction Slot (undressedMark (m:=m) (w:=w) h meas mom q e)

def openRelativeInverse (e : ℝ) := Ring.inverse (1+openHopMark (m:=m) (w:=w) h meas mom 0 e)

private theorem hop_derivative (q : ℕ) (e : ℝ) :
    HasDerivAt (openHopMark (m:=m) (w:=w) h meas mom q) (openHopMark (m:=m) (w:=w) h meas mom (q+1) e) e :=
  ((chargeMatrixAction Slot).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt e ((full_charge_marks m w h meas mom).1 q e)

theorem open_hop_matrix_entry (q : ℕ) (e : ℝ) (i j : Slot) :
    ⟪modeBasis Slot i,openHopMark (m:=m) (w:=w) h meas mom q e (modeBasis Slot j)⟫=
      sampleSection id m w h (fun j b x => phaseMark q e (X j b x)) i j := by
  rw [sample_section_at_order id m w h meas mom]
  change ⟪modeBasis Slot i,fullMatrixOperator _ _ (modeBasis Slot j)⟫=_
  rw [full_matrix_entry]
  exact full_mark_entry m w h _ i j

include meas in
private theorem phase_meas (e : ℝ) (j : Fin 4) (b : Bool) :
    Measurable (fun x => phaseMark 0 e (X j b x)) := by
  change Measurable (fun x => (-Complex.I*(X j b x:ℂ))^0*Complex.exp ((e:ℂ)*(-Complex.I*(X j b x:ℂ))))
  fun_prop (disch := exact meas j b)

include rev in
private theorem phase_rev (e : ℝ) (j : Fin 4) (x : Torus) :
    phaseMark 0 e (X j false x)=conj (phaseMark 0 e (X j true (x-wilsonAxisDisplacement j (h j)))) := by
  rw [rev,phase_mark_zero_conj]

theorem open_block_eq (e : ℝ) :
    let F := fun j b x => phaseMark 0 e (X j b x)
    let hs := measured_kernel_square hm hw 1 h hh F (fun j => phase_meas meas e j true)
      (fun _ _ => by simp [F,phase_mark_norm]) (phase_rev h rev e)
    1+openHopMark (m:=m) (w:=w) h meas mom 0 e=relativeBlock hs := by
  intro F hs
  apply congrArg (1+·)
  apply matrix_operator_ext
  intro i j
  simp only [full_matrix_entry,chargedKernel,Complex.ofReal_one,one_mul]
  exact open_hop_matrix_entry h meas mom 0 e i j

include hh rev in
/-- This inverse in the ordered open words is the one from physical Fourier
exhaustion. Including the principal division gives the source normalization. -/
theorem ordered_open_propagator (e : ℝ) :
    let R := openRelativeInverse (m:=m) (w:=w) h meas mom e
    let T := 1+openHopMark (m:=m) (w:=w) h meas mom 0 e
    let F := fun j b x => phaseMark 0 e (X j b x)
    let b := modeBasis Slot
    R*T=1 ∧ T*R=1 ∧ ‖R*principalDivision hm hw‖≤m⁻¹ ∧
      ∀ x : ChargedSpace, Tendsto (fun s => UV.SectorPlane.schurWrite b (spinBox s)
        (Matrix.toEuclideanCLM (n:=spinBox s) (𝕜:=ℂ)
          (((measuredMatrix s m w 1 h F)⁻¹*principalWeight s m w).submatrix
            (spinBoxEquiv s).symm (spinBoxEquiv s).symm) (UV.SectorPlane.schurRead b (spinBox s) x)))
        atTop (𝓝 ((R*principalDivision hm hw) x)) := by
  intro R T F b
  have fac := open_block_eq hm hw h hh meas mom rev e
  obtain ⟨B,left,right,norm,lim⟩ := measured_open_propagator hm hw (g:=1) ⟨zero_le_one,le_rfl⟩
    h hh F (fun j => phase_meas meas e j true) (fun _ _ => by simp [F,phase_mark_norm]) (phase_rev h rev e)
  rw [←fac] at left right
  let u : (ChargedSpace→L[ℂ]ChargedSpace)ˣ := ⟨T,B,right,left⟩
  have id : R=B := Ring.inverse_unit u
  rw [id]
  exact ⟨left,right,norm,lim⟩

include hm hw hh rev in
theorem open_inverse_uniform (e : ℝ) :
    ‖openRelativeInverse (m:=m) (w:=w) h meas mom e‖ ≤ inverseBound m w := by
  let F := fun j b x => phaseMark 0 e (X j b x)
  obtain ⟨B,left,right,bd,_⟩ := measured_relative_resolvent hm hw (g:=1) ⟨zero_le_one,le_rfl⟩
    h hh F (fun j => phase_meas meas e j true) (fun _ _ => by simp [F,phase_mark_norm]) (phase_rev h rev e)
  rw [←open_block_eq hm hw h hh meas mom rev e] at left right
  let u : (ChargedSpace→L[ℂ]ChargedSpace)ˣ := ⟨_,B,right,left⟩
  exact (show openRelativeInverse (m:=m) (w:=w) h meas mom e=B from Ring.inverse_unit u) ▸ bd

include hh rev in
/-- All iterated real-charge derivatives of the cutoff-free open propagator,
including at zero where R is the physical free relative inverse. The list
enumeration retains ordering, inverse signs and repeated marks. -/
theorem physical_open_ordered_jets (p : ℕ) (e : ℝ) :
    let A := openHopMark (m:=m) (w:=w) h meas mom
    let R := openRelativeInverse (m:=m) (w:=w) h meas mom
    let D := principalDivision hm hw
    iteratedDeriv p (fun t => R t*D) e=
      ((openMarkWords p).map (openMarkedWord (R e) (fun j => A j e) D)).sum := by
  intro A R D
  have dR (t : ℝ) : HasDerivAt R (-(R t*A 1 t*R t)) t := by
    obtain ⟨left,right,_⟩ := ordered_open_propagator hm hw h hh meas mom rev t
    let u : (ChargedSpace→L[ℂ]ChargedSpace)ˣ := ⟨1+A 0 t,R t,right,left⟩
    have dT := (hop_derivative (m:=m) (w:=w) h meas mom 0 t).const_add (1:ChargedSpace→L[ℂ]ChargedSpace)
    exact ((hasFDerivAt_ringInverse (𝕜:=ℝ) u).comp_hasDerivAt t dT).congr_deriv (by
      simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.mulLeftRight_apply]; rfl)
  exact congrFun (ordered_inverse_derivatives R A D dR (hop_derivative h meas mom) p) e

include hh rev in
/-- The entire physical open charged propagator is smooth as a real curve in
operator norm on the full Fourier-spin Hilbert space. -/
theorem physical_open_operator_smooth :
    ContDiff ℝ (⊤:ℕ∞) (fun t => openRelativeInverse (m:=m) (w:=w) h meas mom t*principalDivision hm hw) := by
  let A := openHopMark (m:=m) (w:=w) h meas mom
  have smooth : ContDiff ℝ (⊤:ℕ∞) (A 0) :=
    ((chargeMatrixAction Slot).restrictScalars ℝ).contDiff.comp ((full_charge_marks m w h meas mom).2.1)
  apply ContDiff.mul _ contDiff_const
  apply contDiff_iff_contDiffAt.mpr
  intro t
  obtain ⟨left,right,_⟩ := ordered_open_propagator hm hw h hh meas mom rev t
  let u : (ChargedSpace→L[ℂ]ChargedSpace)ˣ :=
    ⟨1+A 0 t,openRelativeInverse (m:=m) (w:=w) h meas mom t,right,left⟩
  exact (contDiffAt_ringInverse ℝ u).comp t (contDiffAt_const.add smooth.contDiffAt)

end Physical

/-- For one common full-measure set of prepared geometries and photon samples,
all orders and all real charges have the same physical ordered expansion. -/
theorem prepared_open_ordered_jets {d m w : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w)
    (η : Measure (Fin 4→HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (hZ : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2))
    (marg : ∀ t : Unit→IntervalSlot, ν.map (fun z i => Z (t i) z)=
      (formCovariance PhotonHilbert).law (photonFeature ∘ t)) :
    ∀ᵐ y ∂(((normalizedReturn d).prod η).prod ν),
      let X := preparedInterval Z y
      let h := fun j => (y.1.2 j : ℝ)
      ∃ (meas : ∀ j b, Measurable (X j b)) (mom : ∀ j b (n : ℕ),
        MemLp (fun x => |X j b x|^n) 2 normalizedTorusVolume),
        let A := openHopMark (m:=m) (w:=w) h meas mom
        let R := openRelativeInverse (m:=m) (w:=w) h meas mom
        let D := principalDivision hm hw
        ∀ p e, iteratedDeriv p (fun t => R t*D) e=
          ((openMarkWords p).map (openMarkedWord (R e) (fun j => A j e) D)).sum := by
  filter_upwards [(prepared_spatial_moments hd η hZ marg).2] with y mom
  let meas (j b) : Measurable (preparedInterval Z y j b) :=
    (prepared_interval_measurable hZ j b).comp (measurable_const.prodMk measurable_id)
  refine ⟨meas,mom,?_⟩
  apply physical_open_ordered_jets hm hw (fun j => (y.1.2 j : ℝ)) (fun j => (y.1.2 j).2.1) meas mom
  intro j x
  simp [preparedInterval,preparedSlot]

end UV.WilsonCharge
