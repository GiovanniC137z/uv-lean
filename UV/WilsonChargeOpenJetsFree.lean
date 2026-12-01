import UV.WilsonChargeOpenJetsPaths

/-! Free spinor factors of the actual zero-charge open Taylor words. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Filter Matrix Finset UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexInnerProductSpace ComplexConjugate Topology Matrix
private abbrev I := FourierSpinSlot
private abbrev b := modeBasis I

variable {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ) (hh : ∀ j,1≤h j)
    {X : Fin 4→Bool→Torus→ℝ} (meas : ∀ j o,Measurable (X j o))
    (mom : ∀ j o (n : ℕ),MemLp (fun x => |X j o x|^n) 2 normalizedTorusVolume)
    (rev : ∀ j x,X j false x= -X j true (x-wilsonAxisDisplacement j (h j)))

private theorem free_hop_apply (x : ChargedSpace) (i : I) :
    openHopMark (m:=m) (w:=w) h meas mom 0 0 x i=
      (referenceHop m w h i.2 *ᵥ (fun u => x (u,i.2))) i.1 := by
  let A := openHopMark (m:=m) (w:=w) h meas mom 0 0
  have on : (fun j o z => phaseMark 0 0 (X j o z))=fun _ _ _ => (1:ℂ) := by
    funext j o z
    simp [phaseMark]
  have eq (l : I) : openEntry A i l=if i.2=l.2 then referenceHop m w h i.2 i.1 l.1 else 0 := by
    rw [openEntry,open_hop_matrix_entry,on,sample_free_section id Function.injective_id,blockDiagonal_apply]
    rfl
  have ss := (open_entry_apply A x i).summable
  rw [←(open_entry_apply A x i).tsum_eq,ss.tsum_prod]
  simp only [eq,ite_mul,zero_mul]
  rw [tsum_fintype (L:=SummationFilter.unconditional (Fin 4))]
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro u _
  exact tsum_eq_single i.2 (fun t ht => if_neg (Ne.symm ht)) |>.trans (if_pos rfl)

include hm hw hh rev in
/-- The relative inverse at zero real charge acts by the exact four-spin
inverse of the free Wilson block at each unaltered reciprocal momentum. -/
theorem open_zero_spin (x : ChargedSpace) (k : TorusMode) :
    let R := openRelativeInverse (m:=m) (w:=w) h meas mom 0
    (fun u => (R x) (u,k))=freeMultiplier m w h k *ᵥ (fun u => x (u,k)) := by
  intro R
  let A := openHopMark (m:=m) (w:=w) h meas mom 0 0
  let P := referenceHop m w h k
  have inv := (ordered_open_propagator hm hw h hh meas mom rev 0).2.1
  have eq : (1+P)*ᵥ(fun u => R x (u,k))=fun u => x (u,k) := by
    ext u
    have val := congrArg (fun T : ChargedSpace→L[ℂ]ChargedSpace => T x (u,k)) inv
    change (R x) (u,k)+A (R x) (u,k)=x (u,k) at val
    rw [free_hop_apply] at val
    simpa only [Matrix.add_mulVec,Matrix.one_mulVec,Pi.add_apply] using val
  rw [←eq,Matrix.mulVec_mulVec,freeMultiplier,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (free_block_unit hm hw h k)),Matrix.one_mulVec]

include hm hw hh rev in
/-- Every signed vertex in a physical zero-charge open word retains the
actual four-dimensional spin insertion and the original transfer momentum. -/
theorem open_zero_signed_vertex (j : ℕ) (i k : I) :
    let R := openRelativeInverse (m:=m) (w:=w) h meas mom 0
    let A := openHopMark (m:=m) (w:=w) h meas mom j 0
    openEntry (-R*A) i k= -applySpin (freeMultiplier m w h)
      (sampleSection id m w h (fun t o x => phaseMark j 0 (X t o x))) i k := by
  intro R A
  have eq (t : I) : A (b k) t=sampleSection id m w h (fun j' o x => phaseMark j 0 (X j' o x)) t k :=
    (b.repr_apply_apply (A (b k)) t).trans (open_hop_matrix_entry (m:=m) (w:=w) h meas mom j 0 t k)
  have spin := congrFun (open_zero_spin hm hw h hh meas mom rev (A (b k)) i.2) i.1
  rw [neg_mul,openEntry,ContinuousLinearMap.neg_apply,inner_neg_right,←b.repr_apply_apply]
  exact congrArg Neg.neg (spin.trans (by simp only [Matrix.mulVec,dotProduct,applySpin,eq]))

include hm hw in
/-- Each zero-charge differentiated open vertex is the sum of its eight
oriented physical hop insertions. The principal denominator cancels at
the outgoing momentum before the spin sum. -/
theorem signed_vertex_hop_decomposition (F : Fin 4→Bool→Torus→ℂ) (i k : I) :
    let S := ((wilsonPrincipal m w i.2:ℂ) • (1:DiracMatrix)+wilsonFreeHop w i.2 h)⁻¹
    (-applySpin (freeMultiplier m w h) (sampleSection id m w h F) i k)=
      -(∑ j,∑ o : Bool,sampleHop i.2 k.2 j (if o then h j else -h j) (F j o)*
          (S*wilsonVisitSpin j (if o then 1 else -1) (h j) w) i.1 k.1) := by
  intro S
  let P := (wilsonPrincipal m w i.2:ℂ)
  have hp : P≠0 := Complex.ofReal_ne_zero.mpr (show 0<wilsonPrincipal m w i.2 by unfold wilsonPrincipal; positivity).ne'
  have mult : freeMultiplier m w h i.2=P • S := by
    dsimp only [P,S]
    rw [free_multiplier_physical hm hw,wilson_free_exact_inverse hm hw]
  apply congrArg Neg.neg
  simp only [applySpin,sampleSection,Matrix.mul_apply,id_eq,mult,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum,
    Fintype.sum_bool,Bool.false_eq_true,if_false,if_true]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro u _
  dsimp only [P] at hp ⊢
  field_simp [hp]

include hh rev in
/-- The unmarked endpoint on a wave packet is the exact free Dirac
propagator, after the principal denominator cancels. -/
theorem open_zero_dirac (x : ChargedSpace) (i : I) :
    let R := openRelativeInverse (m:=m) (w:=w) h meas mom 0
    (R*principalDivision hm hw) x i=∑ u,freeDiracPropagator
      (wilsonCosineMass m w i.2 h) (wilsonSineMomentum i.2 h) i.1 u*x (u,i.2) := by
  intro R
  have row := congrFun (open_zero_spin hm hw h hh meas mom rev (principalDivision hm hw x) i.2) i.1
  apply row.trans
  rw [free_multiplier_physical hm hw]
  simp only [Matrix.mulVec,dotProduct,Matrix.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro u _
  let p := (wilsonPrincipal m w i.2:ℂ)
  have hp : p≠0 := Complex.ofReal_ne_zero.mpr (show 0<wilsonPrincipal m w i.2 by unfold wilsonPrincipal; positivity).ne'
  change (p*_)*(p⁻¹*x (u,i.2))=_
  field_simp [hp]

include hh rev in
/-- Exact zero-charge derivatives on the original spin-momentum slots.
Each visited factor has a negative free spin block followed by its
oriented marked hop, and the incoming packet carries the free Dirac block. -/
theorem physical_open_zero_jet_paths (v : ChargedSpace) (p : ℕ) (i : I) :
    let R := openRelativeInverse (m:=m) (w:=w) h meas mom
    let B := fun j i k => -applySpin (freeMultiplier m w h)
      (sampleSection id m w h (fun t o x => phaseMark j 0 (X t o x))) i k
    let src := fun i : I => ∑ u,freeDiracPropagator (wilsonCosineMass m w i.2 h)
      (wilsonSineMomentum i.2 h) i.1 u*v (u,i.2)
    (iteratedDeriv p (fun t => R t*principalDivision hm hw) 0) v i=
      ((openMarkWords p).map (fun marks => ∑' q,openPathWeight B src marks i q)).sum := by
  intro R B src
  rw [physical_open_jet_path_sum hm hw h hh meas mom rev]
  have signed : (fun j => openEntry (-R 0*openHopMark (m:=m) (w:=w) h meas mom j 0))=B :=
    funext (fun j => funext (fun i => funext (open_zero_signed_vertex hm hw h hh meas mom rev j i)))
  have readout : (⇑((R 0*principalDivision hm hw) v))=src := funext (open_zero_dirac hm hw h hh meas mom rev v)
  rw [signed,readout]

end UV.WilsonCharge
