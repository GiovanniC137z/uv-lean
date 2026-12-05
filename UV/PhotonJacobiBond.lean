import UV.ContinueSourceReviewSchurResolvent
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-! The rank-two Jacobi bond of the measured photon on one transverse
polarization. The two Jacobi coordinates have the unit coordinate vectors.
The third slot is the full Hilbert space of the tail, with its operator domain. -/

noncomputable section
open scoped InnerProductSpace
open UV.SectorPlane Matrix
namespace UV.PhotonJacobi

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {T : H →ₗ.[ℂ] H} {X : ℂ}

/-- The shifted mass operator on its original domain. Here A=X+a₀, B=X+a₁,
b=b₀ and λ is the actual bond strength, either gb₁ or gf(X)b₁. -/
def shift (T : H →ₗ.[ℂ] H) (X A B b lam : ℂ) (w : H) (v : ℂ × ℂ × T.domain) :
    ℂ × ℂ × H :=
  (A*v.1+b*v.2.1, b*v.1+B*v.2.1+lam*inner ℂ w (v.2.2:H),
    X • (v.2.2:H)+T v.2.2+(lam*v.2.1) • w)

def freeColumn (R : ClosingUnboundedResolvent T X) (A B b : ℂ) (v : ℂ × ℂ × H) :
    ℂ × ℂ × T.domain :=
  ((B*v.1-b*v.2.1)/(A*B-b^2), (A*v.2.1-b*v.1)/(A*B-b^2),
    ⟨R.map v.2.2,R.inDomain v.2.2⟩)

theorem free_inverse (R : ClosingUnboundedResolvent T X) {A B b : ℂ} (hp : A*B-b^2≠0)
    (w : H) (v : ℂ × ℂ × H) (y : ℂ × ℂ × T.domain) :
    shift T X A B b 0 w (freeColumn R A B b v)=v ∧
    freeColumn R A B b (shift T X A B b 0 w y)=y := by
  rcases v with ⟨v₀,v₁,v₂⟩
  rcases y with ⟨y₀,y₁,y₂⟩
  simp only [freeColumn,shift,zero_mul,zero_smul,add_zero,R.rightInverse]
  generalize ep : A*B-b^2=p at hp ⊢
  constructor <;> refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals dsimp only [Prod.fst,Prod.snd]
  all_goals first | rfl | exact Subtype.ext (R.leftInverse _) | (field_simp [hp]; subst p; ring)

/-- Inject the two unit bond directions into the resolved Hilbert space. -/
def ports (w : H) (z : Fin 2 → ℂ) : ℂ × ℂ × H := (0,z 0,z 1 • w)

theorem ports_coordinates (w : H) (hw : ‖w‖=1) (z : Fin 2 → ℂ) :
    ![(ports w z).2.1,inner ℂ w (ports w z).2.2]=z := by
  ext i
  fin_cases i <;> simp [ports,inner_smul_right,inner_self_eq_norm_sq_to_K,hw]

/-- Coordinates of the change of (X+M_λ)(X+M₀)⁻¹ on an arbitrary vector. -/
def bondRow (R : ClosingUnboundedResolvent T X) (A B b lam : ℂ) (w : H)
    (v : ℂ × ℂ × H) : Fin 2 → ℂ :=
  ![lam*inner ℂ w (R.map v.2.2),lam*(freeColumn R A B b v).2.1]

theorem relative_factorization (R : ClosingUnboundedResolvent T X) {A B b : ℂ}
    (hp : A*B-b^2≠0) (lam : ℂ) (w : H) (v : ℂ × ℂ × H) :
    shift T X A B b lam w (freeColumn R A B b v)=v+ports w (bondRow R A B b lam w v) := by
  have h := (free_inverse R hp w v 0).1
  have h₀ := congrArg Prod.fst h
  have h₁ := congrArg (fun q : ℂ × ℂ × H => q.2.1) h
  simp only [shift,zero_mul,add_zero] at h₀ h₁
  apply Prod.ext
  · simpa [shift,ports] using h₀
  · apply Prod.ext
    · simpa [shift,ports,bondRow,freeColumn] using congrArg (·+lam*inner ℂ w (R.map v.2.2)) h₁
    · simp [shift,ports,bondRow,freeColumn,R.rightInverse]

/-- Compute the relative operator on the invariant bond span using its own
columns. All vectors in the quotient by this span are fixed. -/
def bondMatrix (R : ClosingUnboundedResolvent T X) (A B b lam : ℂ) (w : H) :
    Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
  let v := shift T X A B b lam w (freeColumn R A B b (ports w (Pi.single j 1)))
  ![v.2.1,inner ℂ w v.2.2] i

theorem resolved_det (R : ClosingUnboundedResolvent T X) {A B b : ℂ} (hp : A*B-b^2≠0)
    (lam : ℂ) (w : H) (hw : ‖w‖=1) :
    (bondMatrix R A B b lam w).det =
      1-lam^2*(A/(A*B-b^2))*inner ℂ w (R.map w) := by
  have entries : bondMatrix R A B b lam w =
      !![1,lam*inner ℂ w (R.map w);lam*(A/(A*B-b^2)),1] := by
    ext i j
    simp only [bondMatrix,relative_factorization R hp]
    fin_cases i <;> fin_cases j <;>
      simp [ports,bondRow,freeColumn,inner_smul_right,
        inner_self_eq_norm_sq_to_K,hw]
  rw [entries,Matrix.det_fin_two_of]
  ring

/-- Independence of the finite-rank determinant from any additional finite
directions in the determinant test, including nonzero off-diagonal entries.
The relative factorization above gives the identity quotient block. -/
theorem resolved_det_extension {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ClosingUnboundedResolvent T X) {A B b : ℂ} (hp : A*B-b^2≠0)
    (lam : ℂ) (w : H) (hw : ‖w‖=1) (extra : Matrix (Fin 2) ι ℂ) :
    (Matrix.fromBlocks (bondMatrix R A B b lam w) extra 0 (1 : Matrix ι ι ℂ)).det =
      1-lam^2*(A/(A*B-b^2))*inner ℂ w (R.map w) := by
  rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one,resolved_det R hp lam w hw]

/-- Elimination in the actual inverse column of the mass operator at the
photon source. Invertibility of the interacting operator implies the Schur
denominator is nonzero, even for a momentum-dependent bond. -/
theorem photon_identity (R : ClosingUnboundedResolvent T X) {A B b lam : ℂ}
    (hp : A*B-b^2≠0) (hb : b≠0) (w : H) (v : ℂ × ℂ × T.domain)
    (hv : shift T X A B b lam w v=(1,0,0)) :
    let p := A*B-b^2
    let t := inner ℂ w (R.map w)
    let a := A/p
    1-lam^2*a*t≠0 ∧
      p^2*(v.1-(freeColumn R A B b (1,0,0)).1)=lam^2*b^2*t/(1-lam^2*a*t) := by
  intro p t a
  rcases v with ⟨v₀,v₁,v₂⟩
  change (A*v₀+b*v₁,b*v₀+B*v₁+lam*inner ℂ w (v₂:H),
    X • (v₂:H)+T v₂+(lam*v₁) • w)=(1,0,0) at hv
  obtain ⟨eq₀,eq₁,eq₂⟩ := Prod.mk.inj hv |>.imp_right Prod.mk.inj
  have tail : (v₂:H)=-(lam*v₁) • R.map w := by
    rw [←R.leftInverse v₂,eq_neg_of_add_eq_zero_left eq₂,map_neg,map_smul,neg_smul]
  have first : b*v₀+(B-lam^2*t)*v₁=0 := by
    rw [tail,inner_smul_right] at eq₁
    dsimp [t]; linear_combination eq₁
  have second : (p-A*lam^2*t)*v₁= -b := by
    dsimp [p]; linear_combination A*first - b*eq₀
  have nonzero : p-A*lam^2*t≠0 := by
    intro hz; rw [hz,zero_mul] at second; exact hb (by linear_combination second)
  have factor : p*(1-lam^2*a*t)=p-A*lam^2*t := by
    dsimp only [a]; field_simp [show p≠0 from hp]
  have hd : 1-lam^2*a*t≠0 := fun h => nonzero (by rw [←factor,h,mul_zero])
  refine ⟨hd,?_⟩
  have numerator : (p-A*lam^2*t)*v₀=B-lam^2*t := by
    dsimp [p]; linear_combination (B-lam^2*t)*eq₀-b*first
  change p^2*(v₀-(B*1-b*0)/p)=_
  simp only [mul_one,mul_zero,sub_zero]
  apply (eq_div_iff hd).mpr
  have hp' : p≠0 := hp
  calc p^2*(v₀-B/p)*(1-lam^2*a*t) = (p*v₀-B)*(p-A*lam^2*t) := by
         rw [←factor]; field_simp
       _ = p*((p-A*lam^2*t)*v₀)-B*(p-A*lam^2*t) := by ring
       _ = _ := by rw [numerator]; dsimp [p]; ring

end UV.PhotonJacobi
