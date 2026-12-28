import UV.PairDiracExtensional

/-! The finite Ward identity inserts one longitudinal displacement in
all possible positions, including the boundaries between consecutive
resolvents. No differentiation of momentum conservation is involved. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {ι : Type} [DecidableEq ι] {S M : Finset ι} {a : ι}
    {u q r : ι → Momentum} {z : Line} {cs : List Bool} {t : ℝ}

theorem shift_walk {A B : Momentum → Spin} (i : ι) (v : Momentum)
    (e : ∀ k,A (k+v)-A k=t • B k) (he : q i=r i) (k : Momentum) :
    walk M q i A (k+v)-walk M q i A k=t • walk M r i B k := by
  unfold walk
  by_cases h : i∈M
  · rw [if_pos h,if_pos h,if_pos h,←he,show k+v+q i=k+q i+v by abel,
      sub_sub_sub_comm,e,e,smul_sub]
  · rw [if_neg h,if_neg h,if_neg h,←he,show k+v+q i=k+q i+v by abel,e]

theorem shift_gap (w : Line) (v k : Momentum) (A B : Spin) :
    gap w k*(A-B)=gap w (k+v)*A-gap w k*B+diracSlash v*A := by
  have h : gap w (k+v)=gap w k-diracSlash v := by
    rw [gap,gap,diracSlash_add,sub_sub]
  rw [mul_sub,h,sub_mul]
  abel

theorem shift_insert (hm : a∉M) (ha : a∉S)
    (hr : ∀ i,i≠a → q i=r i) (hv : r a=t • u a) (k : Momentum) :
    jet z u q M cs S (k+t • u a)-jet z u q M cs S k=
      t • jet z u r M cs (insert a S) k := by
  induction cs,S using jet_induct generalizing k with
  | start S => simp [jet]
  | stepper c cs S ih jf =>
    have hs : ∀ i∈S,i≠a := fun i hi => by rintro rfl;contradiction
    apply_fun (fun T => gap (chooseLine z c) k*T) using
      Function.LeftInverse.injective (g:=fun T => kernel (chooseLine z c) k*T)
        (by intro T;dsimp;rw [←mul_assoc,kernel_gap,one_mul])
    dsimp only
    rw [shift_gap,step,step,mul_smul_comm,step,Finset.sum_insert ha,
      Finset.erase_insert ha,empty_walk _ _ _ hm,hv,jet_omit ha hr (u:=u) (z:=z)
        (M:=M) (cs:=c::cs),diracSlash_real_smul,real_spin,smul_mul_assoc,
      add_sub_add_comm,ih ha,←Finset.sum_sub_distrib,smul_add,smul_add,Finset.smul_sum]
    have eq (i) (hi : i∈S) :
        diracSlash (u i) * walk M q i (jet z u q M (c::cs) (S.erase i)) (k+t • u a) -
        diracSlash (u i) * walk M q i (jet z u q M (c::cs) (S.erase i)) k =
        t • (diracSlash (u i) * walk M r i
          (jet z u r M (c::cs) ((insert a S).erase i)) k) := by
      have hh : a∉S.erase i := fun h => ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne (hs i hi).symm,←mul_sub,
        shift_walk i _ (jf i hi hh) (hr i (hs i hi)),mul_smul_comm]
    rw [Finset.sum_congr rfl eq]
    abel

end UV.PairPlane.Diagonal
