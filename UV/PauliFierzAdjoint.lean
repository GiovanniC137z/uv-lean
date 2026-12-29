import UV.PauliFierzAnnihilation
import UV.PauliFierzPair

/-! Adjointness is proved with the actual measures. The integral over the active mode and all spectators is absolutely convergent before the selected slot is inserted. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

variable {N:ℕ} {a b C D:ℝ} {f g:Wave} {u v:Mode→ℝ}

theorem Test.uniform (q:Test f) : ∃C:ℝ,0≤C ∧ ∀ x,‖f x‖≤C:=by
  obtain ⟨_,_,_,_,C,a,h⟩:=q
  refine ⟨C,h.nn,fun x=>(h.bd x).trans (mul_le_of_le_one_right h.nn ?_)⟩
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a.le) (E_nn x))

theorem pick_conjugate (F:Place→ℂ) (x:Config) (z:ℂ) :
    z*conj (pick F x)=pick (fun p=>z*conj (F p)) x := by
  induction x generalizing F with
  | nil=>simp [pick]
  | cons k x ih=>simp only [pick,map_add,mul_add,ih]

def crossed (u:Mode→ℝ) (f g:Wave) (z:Place) :=
  (u z.1:ℂ)*g (z.1::z.2)*conj (f z.2)

theorem crossed_m (p:Smear u) (l:Test f) (r:Test g) : Measurable (crossed u f g) :=
  (((p.m.comp measurable_fst).complex_ofReal).mul (r.1.comp push_m)).mul
    (Complex.continuous_conj.measurable.comp (l.1.comp measurable_snd))

theorem crossed_int (p:Smear u) (l:Test f) (r:Test g) :
    Integrable (crossed u f g) (photon.prod fock) := by
  obtain ⟨C,_,d⟩:=r.uniform
  refine (p.int.norm.mul_prod l.integrable.norm).const_mul C |>.mono'
    (crossed_m p l r).aestronglyMeasurable (.of_forall fun z=>?_ )
  simp only [crossed,norm_mul,Complex.norm_conj,Complex.norm_real]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (d (z.1::z.2)) (norm_nonneg (u z.1))) (norm_nonneg _)).trans_eq (by ring)

theorem creation_adjoint (p:Smear u) (l:Test f) (r:Test g) :
    ⟪vec (create u f),vec g⟫=⟪vec f,vec (ann u g)⟫ := by
  have a:=crossed_int p l r
  rw [(l.create p).ip r,l.ip (r.ann p)]
  refine Eq.trans ?_ ((pick_complex (crossed_m p l r) a).2.trans ?_)
  · apply integral_congr_ae
    refine .of_forall fun x=>?_
    dsimp only [create]
    rw [pick_conjugate]
    apply pick_congr
    rintro ⟨k,y⟩ e
    simp only [crossed,map_mul,Complex.conj_ofReal,r.2.1 e]
    ring
  rw [integral_prod_symm _ a]
  exact integral_congr_ae (.of_forall fun x=>integral_mul_const (conj (f x)) (fun k=>(u k:ℂ)*g (k::x)))

theorem field_symm (p:Smear u) (l:Test f) (r:Test g) :
    ⟪vec (field u f),vec g⟫=⟪vec f,vec (field u g)⟫ := by
  rw [field,field,(l.ann p).plus (l.create p),(r.ann p).plus (r.create p),
    inner_add_left,inner_add_right,creation_adjoint p l r,add_comm,
    ←inner_conj_symm (𝕜:=ℂ) (vec (ann u f)) (vec g),←creation_adjoint p r l,inner_conj_symm]

end UV.PauliFierz
