import UV.HeatLinkSourceMatching

/-! Factorization of a whole Wick pairing into the internal photons,
the unpaired harmonic ends, and boundary covariance constants. -/
noncomputable section
open Classical Finset Real UV.SectorPlane
namespace UV.HeatLinkMarks.ElectricOrders
open SourceIncidence
variable {A T : Type} {e : ℕ} {b : NormalReciprocalBasis} (E : (Fin e×Bool) ≃ A⊕T)

def testValue (test : T→NormalReciprocalLattice b) (v : Fin e×Bool) :=
  match E v with
  | .inr j => test j
  | .inl _ => -Sum.elim (fun _ => 0) test (E (opposite v))

theorem test_read (test : T→NormalReciprocalLattice b) (q : Fin e×Bool→NormalReciprocalLattice b)
    (hq : ∀ i,q (i,false)= -q (i,true)) (ht : ∀ p j,E p=.inr j → q p=test j)
    (i : Fin e) (hn : ¬internalPair E i) (s : Bool) : q (i,s)=testValue E test (i,s) := by
  cases eq : E (i,s) with
  | inr j => simpa only [testValue,eq] using ht (i,s) j eq
  | inl v =>
    have left : (E (i,s)).isLeft=true := by simp [eq]
    let h : External E := ⟨(i,s),left,hn⟩
    have oppositeTest : E (opposite (i,s))= .inr (boundaryTest E h) := by
      apply (Sum.getRight_eq_iff _).mp
      rfl
    simpa only [testValue,eq,oppositeTest,Sum.elim_inr] using external_momentum E q test hq ht h

def testCov (v : A⊕T→UnitVector OSFourSpace) (test : T→NormalReciprocalLattice b) (i : Fin e) :=
  covariance (v (E (i,true))) (v (E (i,false))) (testValue E test (i,true)) (testValue E test (i,false))

theorem all_pairs (r : ℝ) (axis : A⊕T→UnitVector OSFourSpace) (test : T→NormalReciprocalLattice b)
    (q : Fin e×Bool→NormalReciprocalLattice b) (hq : ∀ i,q (i,false)= -q (i,true))
    (ht : ∀ p j,E p=.inr j → q p=test j) :
    let leg := fun w : Fin e×Bool => height r (E w).isLeft (q w)
    let pair := fun i => covariance (axis (E (i,true))) (axis (E (i,false))) (q (i,true)) (q (i,false))
    (∏ i,leg (i,true)*leg (i,false)*pair i)=
    (∏ i : Internal E,wilsonTransverseEntry (axis (E (i.val,true))) (axis (E (i.val,false)))
      (q (i.val,true))*photon r (q (i.val,true))) *
    exp (-r*∑ j : External E,‖(test (boundaryTest E j):OSFourSpace)‖) *
    ∏ j : {i : Fin e // ¬internalPair E i},testCov E axis test j.val := by
  classical
  intro leg pair
  let w := fun z : Fin e×Bool => if (E z).isLeft=true ∧ ¬internalPair E z.1 then exp (-(r*‖(q z:OSFourSpace)‖)) else 1
  let core := fun i => if h : internalPair E i then
    wilsonTransverseEntry (axis (E (i,true))) (axis (E (i,false))) (q (i,true))*photon r (q (i,true))
    else testCov E axis test i
  have point i : leg (i,true)*leg (i,false)*pair i=core i*(∏ s,w (i,s)) := by
    rw [Fintype.prod_bool]
    by_cases h : internalPair E i
    · simp only [core,dif_pos h,w,not_true_eq_false, h,and_false,if_false,mul_one]
      dsimp only [leg,pair]
      rw [h true,h false,hq]
      exact (pair_types r _ _ _).1
    · have K : pair i=testCov E axis test i := by
        dsimp only [pair,testCov]
        rw [test_read E test q hq ht i h true,test_read E test q hq ht i h false]
      have read (s : Bool) : w (i,s)=leg (i,s) := by simp [w,leg,height,h]
      rw [K,read,read]
      simp [core,h,mul_comm]
  have csplit := Fintype.prod_subtype_mul_prod_subtype (internalPair E) core
  have wsplit := Fintype.prod_subtype_mul_prod_subtype (fun w : Fin e×Bool => (E w).isLeft=true ∧ ¬internalPair E w.1) w
  have extr (v : External E) : w v.val=exp ((-r)*‖(test (boundaryTest E v):OSFourSpace)‖) := by
    simp only [w,if_pos v.property,external_momentum E q test hq ht v,Submodule.coe_neg,norm_neg,neg_mul]
  have other (v : {w : Fin e×Bool // ¬((E w).isLeft=true ∧ ¬internalPair E w.1)}) : w v.val=1 := if_neg v.property
  have wh : (∏ i : Fin e,∏ s,w (i,s))=exp (-r*∑ j : External E,‖(test (boundaryTest E j):OSFourSpace)‖) := by
    rw [←Fintype.prod_prod_type,←wsplit]
    simp_rw [other,extr]
    rw [prod_const_one,mul_one,←Real.exp_sum,Finset.mul_sum]
  simp_rw [point]
  rw [prod_mul_distrib,wh,←csplit]
  have hi (i : Internal E) : core i.val=wilsonTransverseEntry (axis (E (i.val,true))) (axis (E (i.val,false))) (q (i.val,true))*photon r (q (i.val,true)) := dif_pos i.property
  have ho (j : {i : Fin e // ¬internalPair E i}) : core j.val=testCov E axis test j.val := dif_neg j.property
  simp_rw [hi,ho]
  ring

end UV.HeatLinkMarks.ElectricOrders
