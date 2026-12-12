import UV.WilsonSmoothClosed
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-! Every open word ends in the full free inverse. Its initial spinor
and all intermediate slots are summed together, even for two nontrivial
packets. No uniform bound on the number of probe slots is required. -/
noncomputable section
namespace UV.WilsonCharge.Bare
open Classical Finset MeasureTheory Filter UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexConjugate ComplexInnerProductSpace Matrix.Norms.L2Operator
open private UV.WilsonCharge.absAction UV.WilsonCharge.absVector
  UV.WilsonCharge.abs_chain UV.WilsonCharge.abs_vector_norm
  UV.WilsonCharge.abs_action_mark_norm UV.WilsonCharge.product_entries_square
  from UV.WilsonChargeOpenJetsPaths

private instance count_slots (n : ℕ) : Countable (OpenSlots Slot n) := by
  induction n with
  | zero => rw [OpenSlots]; infer_instance
  | succ n ih => rw [OpenSlots]; infer_instance

private abbrev Op := ChargedSpace→L[ℂ]ChargedSpace

private theorem packet_bound (R : Op) (a : ℕ→HSKernel Slot) (u x : ChargedSpace)
    (marks : List ℕ) :
    let B := fun j => -R*chargeMatrixAction Slot (a j)
    let g := openPathWeight (fun j => openEntry (B j)) x marks
    (∑' q : Slot×OpenSlots Slot marks.length,‖conj (u q.1)*g q.1 q.2‖) ≤
      ‖u‖*((marks.map (fun j => ‖R‖*‖a j‖)).prod*‖x‖) := by
  intro B g
  let hs j := UV.WilsonCharge.product_entries_square (-R) (chargeMatrixAction Slot (a j))
    (full_matrix_hilbert_schmidt _ _)
  let V (t : List ℕ) := openChain (fun j => UV.WilsonCharge.absAction (B j) (hs j))
    (UV.WilsonCharge.absVector x) t
  have bd : ‖V marks‖≤(marks.map (fun j => ‖R‖*‖a j‖)).prod*‖x‖ := by
    induction marks with
    | nil => simp [V,openChain,UV.WilsonCharge.abs_vector_norm]
    | cons j t ih =>
      have hb : ‖UV.WilsonCharge.absAction (B j) (hs j)‖≤‖R‖*‖a j‖ := by
        simpa only [norm_neg] using UV.WilsonCharge.abs_action_mark_norm (-R) (a j)
      apply ((UV.WilsonCharge.absAction (B j) (hs j)).le_opNorm (V t)).trans
      apply (mul_le_mul hb ih (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
      simp only [List.map_cons,List.prod_cons,mul_assoc]
  have ac (i : Slot) : V marks i=((∑' q,‖g i q‖:ℝ):ℂ) :=
    (UV.WilsonCharge.abs_chain B hs x marks i).2
  have upper : HasSum (fun i => ((‖u i‖*(∑' q,‖g i q‖):ℝ):ℂ))
      ⟪UV.WilsonCharge.absVector u,V marks⟫ := by
    apply (lp.hasSum_inner (𝕜:=ℂ) (UV.WilsonCharge.absVector u) (V marks)).congr_fun
    intro i
    change ((‖u i‖*(∑' q,‖g i q‖):ℝ):ℂ)=inner ℂ (‖u i‖:ℂ) (V marks i)
    rw [ac]
    simp [RCLike.inner_apply,mul_comm]
  have cap := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ)
    (UV.WilsonCharge.absVector u) (V marks))
  rw [UV.WilsonCharge.abs_vector_norm] at cap
  rw [(open_chain_packet_sum B hs u x marks).1.tsum_prod]
  simpa only [Complex.ofReal_re,norm_mul,Complex.norm_conj,tsum_mul_left] using
    (Complex.hasSum_re upper).tsum_eq.trans_le (cap.trans (mul_le_mul_of_nonneg_left bd (norm_nonneg _)))

def tailSpin (m w : ℝ) (v : ChargedSpace) (i : Slot) (g : WilsonGeometry) :=
  ∑ t, ((wilsonPrincipal m w i.2:ℂ) • (1:DiracMatrix)+wilsonFreeHop w i.2 (lengths g))⁻¹ i.1 t*v (t,i.2)

variable (L : Law) {m w : ℝ} (hm : 0<m) (hw : 0≤w)
include hm hw in
theorem tail_bounded (v : ChargedSpace) (i : Slot) : Bounded (tailSpin m w v i) := by
  let T := fun g => (wilsonPrincipal m w i.2:ℂ) • (1:DiracMatrix) + wilsonFreeHop w i.2 (lengths g)
  have me (a b : Fin 4) : Measurable (fun g => T g a b) := by
    simp only [T,Matrix.add_apply,wilsonFreeHop,Matrix.sum_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,lengths]
    fun_prop
  refine ⟨Finset.measurable_sum _ (fun t _ => (measurable_inverse_entry me _ t).mul measurable_const),
    ∑ t, ((m+4*w)/m / wilsonPrincipal m w i.2)*‖v (t,i.2)‖,fun g => ?_⟩
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro t _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((wilson_matrix_entry_le_opnorm ..).trans
    (wilson_physical_free_bound hm hw i.2 (lengths g))) (norm_nonneg _)

def openPath (m w : ℝ) (v : ChargedSpace) :
    (t : List ℕ) → Slot → OpenSlots Slot t.length → Poly
  | [],i,_ => Poly.coeff (tailSpin m w v i)
  | j::t,i,(k,q) => ((Poly.constant (-1)).mul (vertex m w i k j)).mul (openPath m w v t k q)

include hm hw in
private theorem path_regular (v : ChargedSpace) (t : List ℕ) (i : Slot) (q : OpenSlots Slot t.length) :
    (openPath m w v t i q).regular := by
  induction t generalizing i with
  | nil => exact Poly.regular.coeff (tail_bounded hm hw v i)
  | cons j t ih =>
    obtain ⟨k,q⟩ := q
    exact ((Poly.regular.const (-1)).mul (vertex_regular hm hw i k j)).mul (ih k q)

def word (m w : ℝ) (u v : ChargedSpace) (t : List ℕ) : Series :=
  { idx := Slot × OpenSlots Slot t.length, route := fun q =>
    (Poly.constant (conj (u q.1))).mul (openPath m w v t q.1 q.2) }

abbrev R (L : Law) (m w : ℝ) (y : PreparedSample) (a : Good L y) :=
  openRelativeInverse (m:=m) (w:=w) (h y) (meas L y) a 0
abbrev H (L : Law) (m w : ℝ) (y : PreparedSample) (a : Good L y) (j : ℕ) :=
  openHopMark (m:=m) (w:=w) (h y) (meas L y) a j 0

private theorem path_read (v : ChargedSpace) (t : List ℕ) (ht : ∀ j∈t,0<j)
    (i : Slot) (q : OpenSlots Slot t.length) (y : PreparedSample) (a : Good L y) :
    (openPath m w v t i q).read L.Z y =
      openPathWeight (fun j => openEntry (-R L m w y a * H L m w y a j))
        ((R L m w y a*principalDivision hm hw) v) t i q := by
  induction t generalizing i with
  | nil =>
    rw [openPath,Poly.coeff_read,openPathWeight,tailSpin,wilson_free_exact_inverse hm hw]
    exact (open_zero_dirac hm hw _ (lo y) (meas L y) a (rev L y) v i).symm
  | cons j t ih =>
    obtain ⟨k,q⟩ := q
    rw [openPath,Poly.mul_read,Poly.mul_read,Poly.constant_read,neg_one_mul,vertex_read L hm hw _ _ _ y a,
      sample_dressed_mark_entry,sampleDressedMark,if_neg (ht j List.mem_cons_self).ne',openPathWeight,
      ih (fun j hj => ht j (List.mem_cons_of_mem _ hj))]
    exact congrArg (· * _) (open_zero_signed_vertex hm hw _ (lo y) (meas L y) a (rev L y) j i k).symm

theorem Moments.list {b : ℕ→PreparedSample→ℝ} (hb : ∀ j,Moments L (b j)) (t : List ℕ) :
    Moments L (fun y => (t.map fun j => b j y).prod) := by
  induction t with
  | nil => exact Moments.const _ _
  | cons j t ih => exact (hb j).mul ih

private theorem list_bound (t : List ℕ) (f b : ℕ→ℝ) (lo : ∀ j,0≤f j) (cap : ∀ j,f j≤b j) :
    (t.map f).prod ≤ (t.map b).prod := by
  induction t with
  | nil => exact le_rfl
  | cons j t ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    exact mul_le_mul (cap j) ih (List.prod_nonneg (fun i hi => by
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi; exact lo k)) ((lo j).trans (cap j))

theorem word_sound (u v : ChargedSpace) (t : List ℕ) (ht : ∀ j∈t,0<j) :
    Series.sound L (word m w u v t) (readOn L fun y a =>
      ⟪u,openMarkedWord (R L m w y a) (H L m w y a) (principalDivision hm hw) t v⟫) := by
  obtain ⟨C,hC,cap⟩ := mark_norm_budget m w 1
  let budget := fun j y => inverseBound m w * (C * markSize (X L y) j)
  have bm (j) : Moments L (budget j) :=
    (Moments.const L _).mul ((Moments.const L _).mul (size_moments L j))
  refine ⟨fun i => (Poly.regular.const _).mul (path_regular hm hw v t i.1 i.2),
    _,(Moments.const L ‖u‖).mul ((Moments.list L bm t).mul (Moments.const L (m⁻¹*‖v‖))),?_⟩
  filter_upwards [good L] with y a
  simp only [word,Series.term,Poly.mul_read,Poly.constant_read,path_read L hm hw v t ht _ _ y a,readOn,dif_pos a]
  let K j := undressedMark (m:=m) (w:=w) (h y) (meas L y) a j 0
  have mass := physical_open_two_packet_paths hm hw (h y) (meas L y) a 0 u v t
  refine ⟨mass.1,?_,mass.2⟩
  have ir : 0 ≤ inverseBound m w := by unfold inverseBound; positivity
  have rb := open_inverse_uniform hm hw _ (lo y) (meas L y) a (rev L y) 0
  have ub (j) : ‖R L m w y a‖*‖K j‖ ≤ budget j y := by
    apply mul_le_mul rb _ (norm_nonneg _) ir
    have bound := (le_max_right ‖chargeTraceMark m w 1 (h y) (X L y) j 0‖
        ‖chargeKernelMark m w 1 (h y) (meas L y) a j 0‖).trans (cap _ (box y) (meas L y) a j 0)
    simpa only [chargeKernelMark,Complex.ofReal_one,one_smul,K,undressedMark] using bound
  have src := ((R L m w y a*principalDivision hm hw).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    (ordered_open_propagator hm hw _ (lo y) (meas L y) a (rev L y) 0).2.2.1 (norm_nonneg _))
  apply (packet_bound (R L m w y a) K u ((R L m w y a*principalDivision hm hw) v) t).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact mul_le_mul (list_bound t _ _ (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) ub) src
    (norm_nonneg _) (List.prod_nonneg (fun i hi => by
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
      exact mul_nonneg ir (mul_nonneg hC (mark_size_pos ..))))

end UV.WilsonCharge.Bare
