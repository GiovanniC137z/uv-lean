import UV.EditionMoment

/-! The forward vacuum-subtracted CAR commutator, for momentum transfers
on an arbitrary spatial unit direction of a fixed reconstructed plane.
Normal-ordering constants cancel before the external spin projection. -/
noncomputable section
namespace UV.EditionMoment
open UV.SectorPlane UV.FurtherOptical Matrix
open scoped Matrix RealInnerProductSpace ComplexConjugate

variable {m : ℝ} (n : UnitVector Spatial)

def band (m p : ℝ) := seaEnergyBand true m (p • n.val)

private theorem idem (hm : 0 < m) (p : ℝ) :
    band n m p * band n m p = band n m p := by
  let N := projector (coefficients m 0 (p • n.val))
  have sq : N*N=N := projector_idempotent _ (coefficients_norm_sq hm (by norm_num) _)
  change (1-N)*(1-N)=1-N
  simp only [sub_mul,mul_sub,one_mul,mul_one,sq,sub_self,sub_zero]

private theorem self (m p : ℝ) : (band n m p)ᴴ=band n m p := by
  simp [band,seaEnergyBand,projector_adjoint]

private theorem opposite (hm : 0<m) (p k : ℝ) :
    let P := band n m p
    P * (1-band n m k) * P = (((1-ratio m p k)/2 : ℝ):ℂ) • P := by
  have inner : ⟪p • n.val,k • n.val⟫ = p*k := by
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,n.property,one_pow,mul_one]
  have mag (z : ℝ) : energy m (z • n.val) = ω m z := by
    simp [energy,ω,norm_smul,n.property,Real.norm_eq_abs]
  have cmp := DiracTransfer.negative_sandwich hm (p • n.val) (k • n.val)
  dsimp only at cmp
  rw [inner,mag,mag] at cmp
  have c : 1 - band n m k = seaEnergyBand false m (k • n.val) := by simp [band,seaEnergyBand]
  rw [c]
  exact cmp

/-- Both same-band transitions carry the elastic mark and both crossed
transitions carry the pair mark. -/
def density (h : ℝ → ℝ) (m p k : ℝ) : DiracMatrix :=
  let P := band n m p
  let Q := band n m k
  (h (elastic m p k) : ℂ) • (Q*P+(1-Q)*(1-P)) +
    (h (pair m p k) : ℂ) • ((1-Q)*P+Q*(1-P))

theorem density_adjoint (h : ℝ → ℝ) (m p k : ℝ) :
    (density n h m p k)ᴴ = density n h m k p := by
  have em : elastic m p k = elastic m k p := by unfold elastic; ring
  have pp : pair m p k = pair m k p := by unfold pair; ring
  simp only [density,conjTranspose_add,conjTranspose_mul,conjTranspose_smul,conjTranspose_sub,
    conjTranspose_one,self,Complex.star_def,Complex.conj_ofReal,em,pp]
  rw [add_comm (band n m p * (1-band n m k))]

theorem weighted_return (hm : 0 < m) (h : ℝ → ℝ) (p k : ℝ) :
    let P := band n m p
    P * (density n h m k p * density n h m p k) * P =
      (B (fun s => (h s : ℂ)) m p k : ℂ) • P := by
  intro P
  let Q := band n m k
  let N := 1-Q
  let a : ℂ := h (elastic m p k)
  let b : ℂ := h (pair m p k)
  let E := a • Q + b • N
  have hp : P*P=P := idem n hm p
  have hq : Q*Q=Q := idem n hm k
  have np : (1-P)*P=0 := by rw [sub_mul,one_mul,hp,sub_self]
  have pn : P*(1-P)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have right : density n h m p k*P=E*P := by
    change (a • (Q*P+(1-Q)*(1-P)) + b • ((1-Q)*P+Q*(1-P))) * P = _
    simp only [add_mul,smul_mul_assoc,mul_assoc,hp,np,mul_zero,add_zero,E,N]
  have left : P*density n h m k p=P*E := by
    have em : elastic m k p = elastic m p k := by unfold elastic; ring
    have pp : pair m k p = pair m p k := by unfold pair; ring
    simp only [density, em, pp]
    change P*(a • (P*Q+(1-P)*(1-Q)) + b • ((1-P)*Q+P*(1-Q))) = _
    simp only [mul_add,mul_smul_comm,←mul_assoc,hp,pn,zero_mul,zero_add,add_zero,E,N]
  have nq : N*Q=0 := by change (1-Q)*Q=0; rw [sub_mul,one_mul,hq,sub_self]
  have qn : Q*N=0 := by change Q*(1-Q)=0; rw [mul_sub,mul_one,hq,sub_self]
  have nn : N*N=N := by change N*(1-Q)=N; rw [mul_sub,mul_one,nq,sub_zero]
  have ee : E*E=a^2 • Q + b^2 • N := by
    simp only [E,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hq,nq,qn,nn,
      smul_zero,zero_add,add_zero,smul_smul,pow_two]
  have opp : P*N*P=(((1-ratio m p k)/2:ℝ):ℂ) • P := opposite n hm p k
  have same : P*Q*P=P-P*N*P := by rw [show N=1-Q from rfl,mul_sub,mul_one,sub_mul,hp,sub_sub_cancel]
  calc
    _ = (P*density n h m k p)*(density n h m p k*P) := by simp [mul_assoc]
    _ = P*(E*E)*P := by rw [left,right]; simp [mul_assoc]
    _ = _ := by
      rw [ee,mul_add,mul_smul_comm,mul_smul_comm,add_mul,smul_mul_assoc,smul_mul_assoc,same,opp]
      simp only [B,Complex.norm_real,Real.norm_eq_abs,sq_abs,a,b]
      push_cast
      module


/-- Ordered product on the full spin space, restricted at the end to
the incoming positive band. -/
theorem ordered (hm : 0<m) (h : ℝ → ℝ) (p q : ℝ) :
    let P := band n m p
    P * (density n h m (p-q) p * density n h m p (p-q) -
         density n h m (p+q) p * density n h m p (p+q)) * P =
      (C (fun s => (h s : ℂ)) m p q : ℂ) • P := by
  intro P
  rw [mul_sub,sub_mul,weighted_return n hm,weighted_return n hm,C,Complex.ofReal_sub,sub_smul]

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The creation and annihilation relations needed for a forward matrix
element at fixed spatial momentum. -/
structure Modes (R : Type*) [Ring R] [Algebra ℂ R] where
  c : ℝ → Fin 4 → R
  b : ℝ → Fin 4 → R
  cc : ∀ p i r j, c p i*c r j + c r j*c p i = 0
  bc : ∀ p i r j, b p i*c r j + c r j*b p i =
    if p=r ∧ i=j then 1 else 0

variable (a : Modes R)

def creation (p : ℝ) (X : DiracMatrix) (j : Fin 4) :=
  ∑ i, X i j • a.c p i

def annihilation (p : ℝ) (X : DiracMatrix) (i : Fin 4) :=
  ∑ j, X i j • a.b p j

def bracket (x y : R) := x*y-y*x

theorem contraction (p : ℝ) (X Y : DiracMatrix) (i j : Fin 4) :
    annihilation a p X i * creation a p Y j +
    creation a p Y j * annihilation a p X i =
      (X*Y) i j • (1:R) := by
  have aux (r s : Fin 4) :
      (X i r • a.b p r)*(Y s j • a.c p s) +
      (Y s j • a.c p s)*(X i r • a.b p r) =
        (X i r * Y s j) • (if r=s then (1:R) else 0) := by
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (Y s j) (X i r),
      ←smul_add,a.bc,true_and]
  simp only [annihilation,creation,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun s r => (X i r • a.b p r)*(Y s j • a.c p s)),
    ←Finset.sum_add_distrib]
  simp only [←Finset.sum_add_distrib,aux,smul_ite,smul_zero]
  simp [Matrix.mul_apply,Finset.sum_smul]

private theorem bilinear (p r q : ℝ) (i j k : Fin 4) :
    bracket (a.c (r+q) i * a.b r j) (a.c p k) =
      if r=p ∧ j=k then a.c (r+q) i else 0 := by
  calc
    _ = a.c (r+q) i*(a.b r j*a.c p k+a.c p k*a.b r j) -
      (a.c (r+q) i*a.c p k+a.c p k*a.c (r+q) i)*a.b r j := by
        unfold bracket
        noncomm_ring
    _ = _ := by rw [a.cc,a.bc]; split <;> simp

/-- A finite transfer sum with an arbitrary normal ordering scalar. Only
its source momentum at the creator contributes to the commutator. -/
def current (S : Finset ℝ) (D : ℝ → DiracMatrix) (q : ℝ) (v : ℂ) :=
  (∑ r ∈ S, ∑ i, ∑ j, D r i j • (a.c (r+q) i * a.b r j)) + v • (1:R)

private theorem bare_action (S : Finset ℝ) (D : ℝ → DiracMatrix) (q : ℝ) (v : ℂ)
    {p : ℝ} (hp : p ∈ S) (k : Fin 4) :
    bracket (current a S D q v) (a.c p k) = creation a (p+q) (D p) k := by
  have aux (r : ℝ) (i j : Fin 4) :
      D r i j • (a.c (r+q) i * a.b r j * a.c p k) -
      D r i j • (a.c p k * (a.c (r+q) i * a.b r j)) =
        D r i j • (if r=p ∧ j=k then a.c (r+q) i else 0) := by
    rw [←smul_sub,←bilinear]
    rfl
  simp only [bracket,current,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,
    add_sub_add_right_eq_sub,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib,aux]
  rw [Finset.sum_eq_single p]
  · simp [creation]
  · intro r _ hr; simp [hr]
  · exact fun hn => (hn hp).elim


theorem transfer_action (S : Finset ℝ) (D : ℝ → DiracMatrix) (q : ℝ) (v : ℂ)
    {p : ℝ} (hp : p ∈ S) (X : DiracMatrix) (k : Fin 4) :
    bracket (current a S D q v) (creation a p X k) = creation a (p+q) (D p*X) k := by
  let J := current a S D q v
  calc
    _ = ∑ i, X i k • bracket J (a.c p i) := by
      simp only [bracket,creation,J, Finset.mul_sum,Finset.sum_mul,mul_smul_comm,
        smul_mul_assoc,←Finset.sum_sub_distrib,smul_sub]
    _ = ∑ i, X i k • creation a (p+q) (D p) i := by simp only [J,bare_action a S D q v hp]
    _ = _ := by
      simp only [creation, Matrix.mul_apply, Finset.sum_smul,Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm]

def J (S : Finset ℝ) (h : ℝ → ℝ) (m q : ℝ) (v : ℂ) :=
  current a S (fun p => density n h m p (p+q)) q v

def orderedKernel (h : ℝ → ℝ) (m p q : ℝ) :=
  density n h m (p-q) p * density n h m p (p-q) -
  density n h m (p+q) p * density n h m p (p+q)

theorem commutator_action (S : Finset ℝ) (h : ℝ → ℝ) (m q : ℝ) (v z : ℂ)
    {p : ℝ} (hp : p ∈ S) (hl : p-q ∈ S) (hr : p+q ∈ S) (X : DiracMatrix) (j : Fin 4) :
    bracket (bracket (J n a S h m q v) (J n a S h m (-q) z)) (creation a p X j) =
      creation a p (orderedKernel n h m p q * X) j := by
  have jac (x y u : R) :
      bracket (bracket x y) u = bracket x (bracket y u) - bracket y (bracket x u) := by
    unfold bracket
    noncomm_ring
  have hl' : p + -q ∈ S := by rwa [←sub_eq_add_neg]
  rw [jac]
  unfold J
  rw [transfer_action a _ _ _ _ hp,transfer_action a _ _ _ _ hp,
    transfer_action a _ _ _ _ hl', transfer_action a _ _ _ _ hr]
  simp only [←sub_eq_add_neg, sub_add_cancel,add_sub_cancel_right,orderedKernel,sub_mul,mul_assoc]
  simp only [creation,sub_apply,sub_smul,Finset.sum_sub_distrib]

/-- The normal ordered equal-time forward density commutator after vacuum
subtraction, as a matrix on the incoming spin space. Any finite source set
containing the three routed momenta gives the same answer, independently
of all other modes or subtraction constants. -/
theorem forward_commutator (hm : 0<m) (h : ℝ → ℝ) (p q : ℝ)
    (S : Finset ℝ) (hp : p ∈ S) (hl : p-q ∈ S) (hr : p+q ∈ S) (v z : ℂ)
    (V : R →ₗ[ℂ] ℂ) (unit : V 1 = 1)
    (ket : ∀ i T, V (T * annihilation a p (band n m p) i) = 0)
    (bra : ∀ j T, V (creation a p (band n m p) j * T) = 0)
    (i j : Fin 4) :
    let P := band n m p
    let K := bracket (J n a S h m q v) (J n a S h m (-q) z)
    V (annihilation a p P i * K * creation a p P j) - P i j * V K =
      (C (fun s => (h s : ℂ)) m p q : ℂ) * P i j := by
  intro P K
  let b := annihilation a p P i
  let d := creation a p P j
  let U := orderedKernel n h m p q
  let Y := creation a p (U*P) j
  have hp2 : P*P=P := idem n hm p
  have e : bracket K d=Y := commutator_action n a S h m q v z hp hl hr P j
  have mult : b*d + d*b = P i j • (1:R) := by
    simpa only [hp2] using contraction a p P P i j
  have first : V (b*Y) = (P*(U*P)) i j := by
    have c := congrArg V (contraction a p P (U*P) i j)
    rw [map_add,ket,map_smul,unit,smul_eq_mul,mul_one,add_zero] at c
    exact c
  have second : V (b*d*K) = P i j * V K := by
    rw [show b*d=P i j • (1:R)-d*b by exact eq_sub_of_add_eq mult,
      sub_mul,smul_mul_assoc,one_mul,mul_assoc,map_sub,map_smul,smul_eq_mul]
    rw [show V (d*(b*K))=0 from bra _ _,sub_zero]
  have u : P*(U*P)= (C (fun s => (h s : ℂ)) m p q : ℂ) • P := by
    rw [←mul_assoc]
    exact ordered n hm h p q
  have r : b*K*d = b*Y+b*d*K := by rw [←e]; unfold bracket; noncomm_ring
  change V (b*K*d) - P i j * V K = _
  rw [r,map_add,first,second,add_sub_cancel_right,u,smul_apply,smul_eq_mul]


open Filter
open scoped Topology

/-- Exact stabilization for the directed net of all finite restrictions
on the charged momentum sum. No UV bound or convergence hypothesis is
imposed on the individual currents or their normal ordering constants. -/
theorem stabilized_commutator (hm : 0<m) (h : ℝ → ℝ) (p q : ℝ)
    (v z : Finset ℝ → ℂ) (V : R →ₗ[ℂ] ℂ) (unit : V 1 = 1)
    (ket : ∀ i T, V (T * annihilation a p (band n m p) i) = 0)
    (bra : ∀ j T, V (creation a p (band n m p) j * T) = 0)
    (i j : Fin 4) :
    let P := band n m p
    Tendsto (fun S : Finset ℝ =>
      let K := bracket (J n a S h m q (v S)) (J n a S h m (-q) (z S))
      V (annihilation a p P i * K * creation a p P j) - P i j * V K)
      atTop (𝓝 ((C (fun s => (h s : ℂ)) m p q : ℂ) * P i j)) := by
  intro P
  refine tendsto_const_nhds.congr' ?_
  have ev (x : ℝ) : ∀ᶠ S : Finset ℝ in atTop, x ∈ S := by
    filter_upwards [eventually_ge_atTop ({x} : Finset ℝ)] with S hS
    exact hS (Finset.mem_singleton_self x)
  filter_upwards [ev p,ev (p-q),ev (p+q)] with S hp hl hr
  exact (forward_commutator n a hm h p q S hp hl hr (v S) (z S) V unit ket bra i j).symm

end UV.EditionMoment
