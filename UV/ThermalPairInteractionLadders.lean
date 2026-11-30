import UV.ThermalPairInteractionFibers

/-! Weak commutators with one selected photon oscillator in the full
infinite sum, first on finite joint occupations. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction
open Real UV.SectorPlane ContinuousLinearMap
open scoped ComplexInnerProductSpace ComplexConjugate

def FiniteSupport (ψ : MatterOccupation) : Prop :=
  ∃ S : Finset JointOccupation, ∀ z ∉ S, ψ z=0

theorem finiteSupport_of_set {ψ : MatterOccupation} (h : {z | ψ z≠0}.Finite) : FiniteSupport ψ :=
  ⟨h.toFinset,fun _ hz => by_contra fun hneq => hz (h.mem_toFinset.mpr hneq)⟩

theorem domain_of_support (d : ℝ) {ψ : MatterOccupation} (h : FiniteSupport ψ) : FinitePhotonEnergy d ψ :=
  h.elim (finitePhotonEnergy_of_finite_support d ψ)

private theorem annihilation_support {d : ℝ} (hd : 0<d) (v : domain d) (hv : FiniteSupport v.val) (j : MaxwellMode) :
    FiniteSupport (photonAnnihilationRow hd v v.property j) := by
  obtain ⟨S,hS⟩ := hv
  refine ⟨S.image (lower j),fun z hz => ?_⟩
  have hn : raise j z∉S := fun h => hz (Finset.mem_image.mpr ⟨raise j z,h,lower_raise j z⟩)
  change (sqrt ((z.2 j:ℝ)+1):ℂ)*v.val (raise j z)=0
  rw [hS _ hn,mul_zero]

private theorem creation_support {d : ℝ} (hd : 0<d) (v : domain d) (hv : FiniteSupport v.val) (j : MaxwellMode) :
    FiniteSupport (creation hd v v.property j) := by
  obtain ⟨S,hS⟩ := hv
  refine ⟨S.image (raise j),fun z hz => ?_⟩
  change (sqrt (z.2 j:ℝ):ℂ)*v.val (lower j z)=0
  by_cases n : z.2 j=0
  · simp [n]
  · have hn : lower j z∉S := fun h => hz (Finset.mem_image.mpr ⟨lower j z,h,raise_lower j z n⟩)
    rw [hS _ hn,mul_zero]

def ann {d : ℝ} (hd : 0<d) (v : domain d) (hv : FiniteSupport v.val) (j : MaxwellMode) : domain d :=
  ⟨photonAnnihilationRow hd v v.property j,domain_of_support d (annihilation_support hd v hv j)⟩

def cre {d : ℝ} (hd : 0<d) (v : domain d) (hv : FiniteSupport v.val) (j : MaxwellMode) : domain d :=
  ⟨creation hd v v.property j,domain_of_support d (creation_support hd v hv j)⟩

private theorem create_at {d : ℝ} (hd : 0<d) (ψ : MatterOccupation) (hψ : FinitePhotonEnergy d ψ) (j : MaxwellMode)
    (s : Finset PairFermionMode) (n : MaxwellMode →₀ ℕ) :
    creation hd ψ hψ j (s,n)=(sqrt (n j:ℝ):ℂ)*ψ (s,n-Finsupp.single j 1) := rfl

private theorem commute_shift {i j : MaxwellMode} (hij : i≠j) (n : MaxwellMode →₀ ℕ) :
    (n+Finsupp.single i 1)-Finsupp.single j 1=(n-Finsupp.single j 1)+Finsupp.single i 1 := by
  ext k
  by_cases h : k=i
  · subst k; simp [Finsupp.single_eq_of_ne hij]
  · simp [Finsupp.single_eq_of_ne h]

private theorem ann_ann {d : ℝ} (hd : 0<d) (v : domain d) (hv : FiniteSupport v.val) (i j : MaxwellMode) :
    photonAnnihilationRow hd (ann hd v hv j) (ann hd v hv j).property i =
    photonAnnihilationRow hd (ann hd v hv i) (ann hd v hv i).property j := by
  apply lp.ext; funext ⟨S,n⟩
  simp only [photonAnnihilationRow_apply,ann]
  by_cases h : i=j
  · subst j; rfl
  · simp [Finsupp.single_eq_of_ne h,Finsupp.single_eq_of_ne (Ne.symm h),add_right_comm,
      mul_left_comm]

private theorem ann_cre {d : ℝ} (hd : 0<d) (v : domain d) (hv : FiniteSupport v.val) (i j : MaxwellMode) :
    photonAnnihilationRow hd (cre hd v hv j) (cre hd v hv j).property i =
    creation hd (ann hd v hv i) (ann hd v hv i).property j+(if i=j then v.val else 0) := by
  apply lp.ext; funext ⟨S,n⟩
  change _ = creation hd (ann hd v hv i) (ann hd v hv i).property j (S,n)+(if i=j then v.val else 0) (S,n)
  simp only [photonAnnihilationRow_apply,ann,create_at,cre]
  by_cases h : i=j
  · subst j
    have left (a : ℕ) : (sqrt ((a:ℝ)+1):ℂ)*(sqrt ((a:ℝ)+1):ℂ)=((a:ℝ)+1:ℝ) := by
      rw [←Complex.ofReal_mul,mul_self_sqrt (by positivity)]
    have right (a : ℕ) : (sqrt (a:ℝ):ℂ)*(sqrt (a:ℝ):ℂ)=(a:ℂ) := by
      rw [←Complex.ofReal_mul,mul_self_sqrt (by positivity)]; norm_cast
    simp only [if_true,Finsupp.coe_add,Pi.add_apply,Finsupp.single_eq_same,Nat.cast_add,Nat.cast_one,
      add_tsub_cancel_right,←mul_assoc,left]
    by_cases hn : n i=0
    · simp [hn]
    · have he := congrArg Prod.snd (raise_lower i (S,n) hn)
      change n-Finsupp.single i 1+Finsupp.single i 1=n at he
      have occ : (((n-Finsupp.single i 1 : MaxwellMode →₀ ℕ) i):ℝ)+1=(n i:ℝ) := by
        rw [Finsupp.tsub_apply,Finsupp.single_eq_same,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn),Nat.cast_one]
        ring
      rw [he,occ,right]
      push_cast; ring
  · simp [h,Finsupp.single_eq_of_ne (Ne.symm h),Finsupp.single_eq_of_ne h,commute_shift h,mul_left_comm]

/-- Weak annihilation commutator of one untruncated interaction summand,
with the full creation coefficient of the same mode when i=j. -/
private theorem term_ann {d : ℝ} (hd : 0<d) (r g : ℝ) (J : MaxwellMode → EndOp)
    (fib : ∀ j,Fiber (J j) ∧ Fiber (star (J j))) (x y : domain d) (hy : FiniteSupport y.val) (i j : MaxwellMode) :
    ⟪creation hd x x.property i,term hd r g J y j⟫-⟪x.val,term hd r g J (ann hd y hy i) j⟫=
      if i=j then ((g/sqrt 2*exp (-r*photonFrequency d i)*sqrt (photonFrequency d i):ℝ):ℂ)*⟪x.val,J i y.val⟫ else 0 := by
  have hc := fiber_pairing hd (fib j).1 x (cre hd y hy j) i
  have ha := fiber_pairing hd (fib j).2 x (ann hd y hy j) i
  change ⟪creation hd x x.property i,J j (creation hd y y.property j)⟫=_ at hc
  change ⟪creation hd x x.property i,(J j).adjoint (photonAnnihilationRow hd y y.property j)⟫=_ at ha
  simp only [term,inner_smul_right,inner_add_right,hc,ha,ann_ann hd y hy i j,ann_cre hd y hy i j,map_add,star_eq_adjoint]
  by_cases h : i=j
  · subst j; simp; ring
  · simp [h]

/-- The exact weak commutator for the full infinite-mode magnetic
interaction. The test state needs only finite photon energy; the finite
input occupations justify composing two sharp photon ladders. -/
theorem annihilation_commutator {d r : ℝ} (hd : 0<d) (hr : 0<r) (g : ℝ) (J : MaxwellMode → EndOp)
    {M : ℝ} (hM : 0≤M) (hj : ∀ j,‖J j‖≤M) (fib : ∀ j,Fiber (J j) ∧ Fiber (star (J j)))
    (x y : domain d) (hy : FiniteSupport y.val) (i : MaxwellMode) :
    let W := operator hd hr g J hM hj
    ⟪creation hd x x.property i,W y⟫-⟪x.val,W (ann hd y hy i)⟫=
      ((g/sqrt 2*exp (-r*photonFrequency d i)*sqrt (photonFrequency d i):ℝ):ℂ)*⟪x.val,J i y.val⟫ := by
  intro W
  let c := ((g/sqrt 2*exp (-r*photonFrequency d i)*sqrt (photonFrequency d i):ℝ):ℂ)*⟪x.val,J i y.val⟫
  have a := (innerSL ℂ (creation hd x x.property i)).hasSum (term_absolute hd hr g J hM hj y).of_norm.hasSum
  have b := (innerSL ℂ x.val).hasSum (term_absolute hd hr g J hM hj (ann hd y hy i)).of_norm.hasSum
  have delta : HasSum (fun j : MaxwellMode => if j=i then c else 0) c := hasSum_ite_eq i c
  have same (j : MaxwellMode) : ⟪creation hd x x.property i,term hd r g J y j⟫-
      ⟪x.val,term hd r g J (ann hd y hy i) j⟫=(if j=i then c else 0) := by
    have hh := term_ann hd r g J fib x y hy i j
    by_cases h : i=j
    · subst j; exact hh
    · simpa only [if_neg h,if_neg (Ne.symm h)] using hh
  have t : HasSum (fun j => (⟪creation hd x x.property i,term hd r g J y j⟫-⟪x.val,term hd r g J (ann hd y hy i) j⟫)) c :=
    delta.congr_fun same
  exact (a.sub b).unique t

theorem creation_commutator {d r : ℝ} (hd : 0<d) (hr : 0<r) (g : ℝ) (J : MaxwellMode → EndOp)
    {M : ℝ} (hM : 0≤M) (hj : ∀ j,‖J j‖≤M) (fib : ∀ j,Fiber (J j) ∧ Fiber (star (J j)))
    (x y : domain d) (hx : FiniteSupport x.val) (hy : FiniteSupport y.val) (i : MaxwellMode) :
    let W := operator hd hr g J hM hj
    ⟪photonAnnihilationRow hd x x.property i,W y⟫-⟪x.val,W (cre hd y hy i)⟫=
      -((g/sqrt 2*exp (-r*photonFrequency d i)*sqrt (photonFrequency d i):ℝ):ℂ)*⟪x.val,(J i).adjoint y.val⟫ := by
  intro W
  have H := congrArg conj (annihilation_commutator hd hr g J hM hj fib y x hx i)
  simp only [map_sub,map_mul,inner_conj_symm,Complex.conj_ofReal] at H
  have sy := operator_symmetric hd hr g J hM hj fib x (cre hd y hy i)
  have sx := operator_symmetric hd hr g J hM hj fib (ann hd x hx i) y
  change ⟪W x,creation hd y y.property i⟫=⟪x.val,W (cre hd y hy i)⟫ at sy
  change ⟪W (ann hd x hx i),y.val⟫=⟪photonAnnihilationRow hd x x.property i,W y⟫ at sx
  change ⟪W x,creation hd y y.property i⟫-⟪W (ann hd x hx i),y.val⟫=_ at H
  rw [sy,sx] at H
  rw [adjoint_inner_right]
  linear_combination -H

/-- Weak commutator in the graph-coordinate orientation, without applying
the unbounded selected ladder to the output of the interaction. -/
theorem weak_annihilation {d r : ℝ} (hd : 0<d) (hr : 0<r) (g : ℝ) (J : MaxwellMode → EndOp)
    {M : ℝ} (hM : 0≤M) (hj : ∀ j,‖J j‖≤M) (fib : ∀ j,Fiber (J j) ∧ Fiber (star (J j)))
    (x y : domain d) (hy : FiniteSupport y.val) (i : MaxwellMode) :
    let W := operator hd hr g J hM hj
    ⟪W x,photonAnnihilationRow hd y y.property i⟫-⟪creation hd x x.property i,W y⟫=
      -((g/sqrt 2*exp (-r*photonFrequency d i)*sqrt (photonFrequency d i):ℝ):ℂ)*⟪x.val,J i y.val⟫ := by
  intro W
  have ho := operator_symmetric hd hr g J hM hj fib x (ann hd y hy i)
  change ⟪W x,photonAnnihilationRow hd y y.property i⟫=⟪x.val,W (ann hd y hy i)⟫ at ho
  rw [ho]
  linear_combination -(annihilation_commutator hd hr g J hM hj fib x y hy i)

theorem weak_creation {d r : ℝ} (hd : 0<d) (hr : 0<r) (g : ℝ) (J : MaxwellMode → EndOp)
    {M : ℝ} (hM : 0≤M) (hj : ∀ j,‖J j‖≤M) (fib : ∀ j,Fiber (J j) ∧ Fiber (star (J j)))
    (x y : domain d) (hx : FiniteSupport x.val) (hy : FiniteSupport y.val) (i : MaxwellMode) :
    let W := operator hd hr g J hM hj
    ⟪W x,creation hd y y.property i⟫-⟪photonAnnihilationRow hd x x.property i,W y⟫=
      ((g/sqrt 2*exp (-r*photonFrequency d i)*sqrt (photonFrequency d i):ℝ):ℂ)*⟪x.val,(J i).adjoint y.val⟫ := by
  intro W
  have ho := operator_symmetric hd hr g J hM hj fib x (cre hd y hy i)
  change ⟪W x,creation hd y y.property i⟫=⟪x.val,W (cre hd y hy i)⟫ at ho
  rw [ho]
  linear_combination -(creation_commutator hd hr g J hM hj fib x y hx hy i)

end UV.ThermalPair.Smeared.Interaction
