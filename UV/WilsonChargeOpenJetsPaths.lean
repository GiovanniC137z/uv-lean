import UV.WilsonChargeOpenJets

/-! Unrestricted Fourier-spin sums for the ordered open charged words. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Filter UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexInnerProductSpace ComplexConjugate Topology
universe u
variable {I : Type u}
private abbrev H (I : Type*) := ℓ²(I,ℂ)
private abbrev Op (I : Type*) := H I→L[ℂ]H I

/-- One intermediate Fourier-spin slot for each marked visit. -/
def OpenSlots (I : Type u) : ℕ→Type u
  | 0 => PUnit
  | n+1 => I×OpenSlots I n

/-- Each factor carries a genuine matrix element of its specified visit.
The initial output slot is fixed, and the source packet closes the right end. -/
def openPathWeight (B : ℕ→I→I→ℂ) (x : I→ℂ) :
    (w : List ℕ)→ I → OpenSlots I w.length → ℂ
  | [],i,_ => x i
  | j::w,i,(k,tail) => B j i k*openPathWeight B x w k tail

def openChain (B : ℕ→Op I) (x : H I) : List ℕ→H I
  | [] => x
  | j::w => B j (openChain B x w)

/-- Matrix entries in the fixed spin and reciprocal-momentum basis. -/
def openEntry (T : Op I) (i j : I) : ℂ := ⟪modeBasis I i,T (modeBasis I j)⟫

theorem open_entry_apply (T : Op I) (x : H I) (i : I) :
    HasSum (fun j => openEntry T i j*x j) ((T x) i) := by
  let b := modeBasis I
  have h := b.hasSum_inner_mul_inner (T.adjoint (b i)) x
  rw [ContinuousLinearMap.adjoint_inner_left,←b.repr_apply_apply] at h
  apply h.congr_fun
  intro j
  rw [ContinuousLinearMap.adjoint_inner_left,←b.repr_apply_apply x j]
  rfl

private def absVector (x : H I) : H I :=
  ⟨fun i => (‖x i‖:ℂ),memℓp_gen (by
    simpa using (lp.hasSum_norm (p:=2) (by norm_num) x).summable)⟩

private theorem abs_square (T : Op I) (hs : Summable (fun q : I×I => ‖openEntry T q.1 q.2‖^2)) :
    Summable (fun q : I×I => ‖(‖openEntry T q.1 q.2‖:ℂ)‖^2) := by simpa using hs

private def absAction (T : Op I) (hs : Summable (fun q : I×I => ‖openEntry T q.1 q.2‖^2)) :=
  fullMatrixOperator (fun i j => (‖openEntry T i j‖:ℂ)) (abs_square T hs)

private theorem prefix_absolute {J : Type*} (c : I→ℝ) (g : I→J→ℂ)
    (hc : ∀ k,0≤c k) (hg : ∀ k,Summable (fun l => ‖g k l‖))
    (ht : Summable (fun k => c k*∑' l,‖g k l‖)) :
    Summable (fun q : I×J => c q.1*‖g q.1 q.2‖) := by
  have row (k : I) : Summable (fun l => c k*‖g k l‖) := (hg k).mul_left (c k)
  apply (summable_prod_of_nonneg (f := fun q : I×J => c q.1*‖g q.1 q.2‖)
    (fun q => mul_nonneg (hc q.1) (norm_nonneg _))).mpr
  refine ⟨row,?_⟩
  simpa only [tsum_mul_left] using ht

private theorem abs_chain (B : ℕ→Op I) (hs : ∀ j,Summable (fun q : I×I => ‖openEntry (B j) q.1 q.2‖^2))
    (x : H I) (w : List ℕ) (i : I) :
    let f := openPathWeight (fun j => openEntry (B j)) x w i
    let a := openChain (fun j => absAction (B j) (hs j)) (absVector x) w
    Summable (fun k => ‖f k‖) ∧ a i=((∑' k, ‖f k‖:ℝ):ℂ) := by
  induction w generalizing i with
  | nil =>
    intro f a
    change Summable (fun _ : PUnit => ‖x i‖) ∧ (‖x i‖:ℂ)=((∑' _ : PUnit, ‖x i‖:ℝ):ℂ)
    exact ⟨(hasSum_fintype _).summable,by simp⟩
  | cons j w ih =>
    intro f a
    let v := openChain (fun j => absAction (B j) (hs j)) (absVector x) w
    let g := openPathWeight (fun t => openEntry (B t)) x w
    let c := fun k => ‖openEntry (B j) i k‖
    have upper := open_entry_apply (absAction (B j) (hs j)) v i
    have hv (k : I) : v k=((∑' l, ‖g k l‖:ℝ):ℂ) := (ih k).2
    have hs₁ : HasSum (fun k => ((c k*(∑' l, ‖g k l‖):ℝ):ℂ)) (a i) := by
      apply upper.congr_fun
      intro k
      simp only [openEntry,absAction,full_matrix_entry,hv,Complex.ofReal_mul,c]
    have pos : Summable (fun k => c k*(∑' l, ‖g k l‖)) := by
      simpa only [Complex.ofReal_re] using (Complex.hasSum_re hs₁).summable
    have total := prefix_absolute c g (fun k => norm_nonneg _) (fun k => (ih k).1) pos
    have ent (q : I×OpenSlots I w.length) : ‖f q‖=c q.1*‖g q.1 q.2‖ := norm_mul _ _
    constructor
    · simpa only [ent] using total
    · simp only [ent]
      change a i=((∑' k : I×OpenSlots I w.length, c k.1*‖g k.1 k.2‖:ℝ):ℂ)
      rw [total.tsum_prod]
      simp only [tsum_mul_left]
      exact hs₁.tsum_eq.symm.trans (by rw [Complex.ofReal_tsum])

/-- Absolute summability and identification with the actual ordered operator
product hold with every intermediate Fourier-spin slot unrestricted. -/
theorem open_chain_path_sum (B : ℕ→Op I) (hs : ∀ j,Summable (fun q : I×I => ‖openEntry (B j) q.1 q.2‖^2))
    (x : H I) (w : List ℕ) (i : I) :
    let f := openPathWeight (fun j => openEntry (B j)) x w i
    Summable (fun k => ‖f k‖) ∧ HasSum f ((openChain B x w) i) := by
  induction w generalizing i with
  | nil =>
    intro f
    change Summable (fun _ : PUnit => ‖x i‖) ∧ HasSum (fun _ : PUnit => x i) (x i)
    exact ⟨(hasSum_fintype _).summable,by simp⟩
  | cons j w ih =>
    intro f
    have a := (abs_chain B hs x (j::w) i).1
    refine ⟨a,?_⟩
    apply a.of_norm.hasSum_iff.mpr
    change (∑' q : I×OpenSlots I w.length, openEntry (B j) i q.1*
      openPathWeight (fun t => openEntry (B t)) x w q.1 q.2)=_
    have su : Summable (fun q : I×OpenSlots I w.length => openEntry (B j) i q.1*
        openPathWeight (fun t => openEntry (B t)) x w q.1 q.2) := a.of_norm
    rw [su.tsum_prod]
    simp only [tsum_mul_left,fun k => (ih k).2.tsum_eq]
    exact (open_entry_apply (B j) _ i).tsum_eq

/-- Both endpoint spin-momentum packets may be arbitrary square-summable
vectors. All initial and intermediate slot sums converge absolutely before
the packet contraction is evaluated. -/
theorem open_chain_packet_sum (B : ℕ→Op I) (hs : ∀ j,Summable (fun q : I×I => ‖openEntry (B j) q.1 q.2‖^2))
    (u x : H I) (w : List ℕ) :
    let g := openPathWeight (fun j => openEntry (B j)) x w
    let f := fun q : I×OpenSlots I w.length => conj (u q.1)*g q.1 q.2
    Summable (fun q => ‖f q‖) ∧ HasSum f ⟪u,openChain B x w⟫ := by
  intro g f
  let V := openChain (fun j => absAction (B j) (hs j)) (absVector x) w
  have ac (i : I) : V i=((∑' q,‖g i q‖:ℝ):ℂ) := (abs_chain B hs x w i).2
  have upper : HasSum (fun i => ((‖u i‖*(∑' q,‖g i q‖):ℝ):ℂ)) ⟪absVector u,V⟫ := by
    apply (lp.hasSum_inner (𝕜:=ℂ) (absVector u) V).congr_fun
    intro i
    change ((‖u i‖*(∑' q,‖g i q‖):ℝ):ℂ)=inner ℂ (‖u i‖:ℂ) (V i)
    rw [ac]
    simp [RCLike.inner_apply,mul_comm]
  have pos : Summable (fun i => ‖u i‖*(∑' q,‖g i q‖)) := by
    simpa only [Complex.ofReal_re] using (Complex.hasSum_re upper).summable
  have ab : Summable (fun q => ‖f q‖) := by
    simpa only [f,norm_mul,Complex.norm_conj] using prefix_absolute (fun i => ‖u i‖) g
      (fun i => norm_nonneg _) (fun i => (abs_chain B hs x w i).1) pos
  refine ⟨ab,ab.of_norm.hasSum_iff.mpr ?_⟩
  rw [ab.of_norm.tsum_prod]
  simp only [f,g,tsum_mul_left,fun i => (open_chain_path_sum B hs x w i).2.tsum_eq]
  have h := (lp.hasSum_inner (𝕜:=ℂ) u (openChain B x w)).tsum_eq
  simpa only [RCLike.inner_apply,mul_comm] using h


private theorem product_entries_square (R A : Op I) (hc : Summable (fun i => ‖A (modeBasis I i)‖^2)) :
    Summable (fun q : I×I => ‖openEntry (R*A) q.1 q.2‖^2) := by
  have col (j : I) : HasSum (fun i => ‖openEntry (R*A) i j‖^2) (‖R (A (modeBasis I j))‖^2) := by
    let y := R (A (modeBasis I j))
    have eq (i : I) : openEntry (R*A) i j=y i := ((modeBasis I).repr_apply_apply y i).symm
    simpa only [eq,ENNReal.toReal_ofNat,Real.rpow_two] using
      (lp.hasSum_norm (p:=2) (by norm_num) y)
  have sq : Summable (fun j => ‖R (A (modeBasis I j))‖^2) := by
    apply (hc.mul_left (‖R‖^2)).of_nonneg_of_le (fun _ => sq_nonneg _)
    intro j
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm _) _
  apply Summable.prod_symm (f:=fun q : I×I => ‖openEntry (R*A) q.2 q.1‖^2)
  apply (summable_prod_of_nonneg (fun p => sq_nonneg _)).mpr
  exact ⟨fun i => (col i).summable,by simpa only [fun i => (col i).tsum_eq] using sq⟩

private theorem abs_action_mark_norm (R : Op I) (a : HSKernel I) :
    let A := chargeMatrixAction I a
    let hs := product_entries_square R A (full_matrix_hilbert_schmidt _ _)
    ‖absAction (R*A) hs‖ ≤ ‖R‖*‖a‖ := by
  intro A hs
  apply (full_matrix_op_norm _ _).trans
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_norm]
  apply (Real.sqrt_le_iff.mpr ⟨mul_nonneg (norm_nonneg _) (norm_nonneg _),?_⟩)
  let b := modeBasis I
  have col (T : Op I) (j : I) : (∑' i,‖openEntry T i j‖^2)=‖T (b j)‖^2 := by
    have entry (i : I) : openEntry T i j=T (b j) i := (b.repr_apply_apply _ _).symm
    simp only [entry]
    simpa using (lp.hasSum_norm (p:=2) (by norm_num) (T (b j))).tsum_eq
  have ae (i j : I) : openEntry A i j=a (i,j) := full_matrix_entry _ _ i j
  have sa : Summable (fun q : I×I => ‖a q‖^2) := matrix_entry_square a
  have ss : Summable (fun q : I×I => ‖a (q.2,q.1)‖^2) := sa.prod_symm
  have total : (∑' j,‖A (b j)‖^2)=‖a‖^2 := by
    simp_rw [←col A,ae]
    rw [←ss.tsum_prod]
    have sw : (∑' q : I×I,‖a (q.2,q.1)‖^2)=∑' q : I×I,‖a q‖^2 :=
      Equiv.tsum_eq (Equiv.prodComm I I) (fun q : I×I => ‖a q‖^2)
    rw [sw]
    simpa using (lp.hasSum_norm (p:=2) (by norm_num) a).tsum_eq
  have swap (T : Op I) : (∑' q : I×I,‖openEntry T q.1 q.2‖^2)=
      ∑' q : I×I,‖openEntry T q.2 q.1‖^2 :=
    (Equiv.tsum_eq (Equiv.prodComm I I) _).symm
  have rev : Summable (fun q : I×I => ‖openEntry (R*A) q.2 q.1‖^2) := hs.prod_symm
  rw [swap,rev.tsum_prod]
  simp_rw [col]
  rw [mul_pow,←total,←tsum_mul_left]
  apply (rev.prod.congr (fun j => col _ j)).tsum_le_tsum _
    ((full_matrix_hilbert_schmidt _ _ : Summable (fun j => ‖A (b j)‖^2)).mul_left _)
  intro j
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm _) _

private theorem abs_vector_norm (x : H I) : ‖absVector x‖=‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have eq (v : H I) : ‖v‖^2=∑' i,‖v i‖^2 := by simpa using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) v
  simp [eq,absVector]

/-- Quantitative open path budget. Each marked hop costs at most the
Hilbert–Schmidt norm of its original kernel times the physical inverse bound. -/
theorem open_path_mass_budget (R : Op I) (a : ℕ→HSKernel I) (x : H I)
    (marks : List ℕ) (i : I) :
    let B := fun j => -R*chargeMatrixAction I (a j)
    (∑' k,‖openPathWeight (fun j => openEntry (B j)) x marks i k‖)≤
      (marks.map (fun j => ‖R‖*‖a j‖)).prod*‖x‖ := by
  intro B
  let hs j := product_entries_square (-R) (chargeMatrixAction I (a j)) (full_matrix_hilbert_schmidt _ _)
  let V (t : List ℕ) := openChain (fun j => absAction (B j) (hs j)) (absVector x) t
  have bd : ‖V marks‖≤(marks.map (fun j => ‖R‖*‖a j‖)).prod*‖x‖ := by
    induction marks with
    | nil => simp [V,openChain,abs_vector_norm]
    | cons j t ih =>
      have hb : ‖absAction (B j) (hs j)‖≤‖R‖*‖a j‖ := by simpa only [norm_neg] using abs_action_mark_norm (-R) (a j)
      apply ((absAction (B j) (hs j)).le_opNorm (V t)).trans
      apply (mul_le_mul hb ih (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
      simp only [List.map_cons,List.prod_cons,mul_assoc]
  have normed := congrArg (‖·‖) (abs_chain B hs x marks i).2
  dsimp only at normed
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)] at normed
  exact normed.symm.le.trans ((lp.norm_apply_le_norm (by norm_num) (V marks) i).trans bd)

private theorem open_word_action (R : Op I) (A : ℕ→Op I) (D : Op I)
    (x : H I) (w : List ℕ) :
    openMarkedWord R A D w x=openChain (fun j => -R*A j) ((R*D) x) w := by
  induction w with
  | nil => rfl
  | cons j w ih => simp only [openMarkedWord,openChain,ContinuousLinearMap.mul_apply,ih]

/-- At each real charge every open Taylor word acts on an arbitrary square-
summable source by its absolutely convergent Fourier-spin path series.
At zero charge the inverse factors are the physical free inverse. -/
theorem physical_open_word_paths {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (h : Fin 4→ℝ) {X : Fin 4→Bool→Torus→ℝ} (meas : ∀ j b,Measurable (X j b))
    (mom : ∀ j b (n : ℕ),MemLp (fun x => |X j b x|^n) 2 normalizedTorusVolume)
    (e : ℝ) (v : ChargedSpace) (marks : List ℕ) (i : FourierSpinSlot) :
    let A := openHopMark (m:=m) (w:=w) h meas mom
    let R := openRelativeInverse (m:=m) (w:=w) h meas mom e
    let D := principalDivision hm hw
    let f := openPathWeight (fun j => openEntry (-R*A j e)) ((R*D) v) marks i
    Summable (fun q => ‖f q‖) ∧ HasSum f (openMarkedWord R (fun j => A j e) D marks v i) := by
  intro A R D f
  rw [open_word_action]
  apply open_chain_path_sum
  intro j
  apply product_entries_square
  exact full_matrix_hilbert_schmidt _ _

/-- The ordered physical open word itself admits the unrestricted two-
packet Fourier-spin path sum, with all absolute values summable. -/
theorem physical_open_two_packet_paths {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (h : Fin 4→ℝ) {X : Fin 4→Bool→Torus→ℝ} (meas : ∀ j o,Measurable (X j o))
    (mom : ∀ j o (n : ℕ),MemLp (fun x => |X j o x|^n) 2 normalizedTorusVolume)
    (e : ℝ) (u v : ChargedSpace) (marks : List ℕ) :
    let A := openHopMark (m:=m) (w:=w) h meas mom
    let R := openRelativeInverse (m:=m) (w:=w) h meas mom e
    let D := principalDivision hm hw
    let g := openPathWeight (fun j => openEntry (-R*A j e)) ((R*D) v) marks
    let f := fun q : FourierSpinSlot×OpenSlots FourierSpinSlot marks.length => conj (u q.1)*g q.1 q.2
    Summable (fun q => ‖f q‖) ∧ HasSum f ⟪u,openMarkedWord R (fun j => A j e) D marks v⟫ := by
  intro A R D g f
  rw [open_word_action]
  apply open_chain_packet_sum
  intro j
  exact product_entries_square _ _ (full_matrix_hilbert_schmidt _ _)

/-- The actual charge derivative read on a wave packet is the finite
placement sum of the unrestricted Fourier-spin series for its open lines. -/
theorem physical_open_jet_path_sum {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (h : Fin 4→ℝ) (hh : ∀ j,1≤h j) {X : Fin 4→Bool→Torus→ℝ}
    (meas : ∀ j b,Measurable (X j b))
    (mom : ∀ j b (n : ℕ),MemLp (fun x => |X j b x|^n) 2 normalizedTorusVolume)
    (rev : ∀ j x,X j false x= -X j true (x-wilsonAxisDisplacement j (h j)))
    (e : ℝ) (v : ChargedSpace) (p : ℕ) (i : FourierSpinSlot) :
    let A := openHopMark (m:=m) (w:=w) h meas mom
    let R := openRelativeInverse (m:=m) (w:=w) h meas mom
    let D := principalDivision hm hw
    (iteratedDeriv p (fun t => R t*D) e) v i=
      ((openMarkWords p).map (fun marks => ∑' k,
        openPathWeight (fun j => openEntry (-R e*A j e)) ((R e*D) v) marks i k)).sum := by
  intro A R D
  rw [physical_open_ordered_jets hm hw h hh meas mom rev]
  induction openMarkWords p with
  | nil => rfl
  | cons marks tail ih =>
    simp only [List.map_cons,List.sum_cons,ContinuousLinearMap.add_apply,lp.coeFn_add,Pi.add_apply]
    rw [ih,(physical_open_word_paths hm hw h meas mom e v marks i).2.tsum_eq]

end UV.WilsonCharge
