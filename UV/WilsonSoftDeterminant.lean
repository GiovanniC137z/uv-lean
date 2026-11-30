import Mathlib.Analysis.SpecialFunctions.Exponential
import UV.ContinueTwoBandDeterminantSeries
import UV.WilsonSoftClosure
import Mathlib.Data.Matrix.Composition

/-! Two-probe differentiation of the ordinary relative determinant on a finite
Fourier-spin section. All three variations come from the same matrix pencil. -/

noncomputable section
open Matrix Set Filter Polynomial
open scoped Topology Matrix.Norms.L2Operator Polynomial
namespace UV.WilsonSoft

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev Mat := Matrix ι ι ℂ

private theorem jacobi_along {D V : Mat (ι := ι)} (hD : IsUnit D) :
    HasDerivAt (fun z : ℂ => (D+z • V).det) (D.det*(Ring.inverse D*V).trace) 0 := by
  let C := Ring.inverse D*V
  let P := (1+(X : ℂ[X]) • C.map Polynomial.C).det
  have eq (z : ℂ) : P.eval z=(1+z • C).det := by
    simp [P,eval_det,←smul_eq_mul_diagonal]
  have deriv := P.hasDerivAt (0:ℂ)
  rw [show P.derivative.eval 0 = _ from Matrix.derivative_det_one_add_X_smul C] at deriv
  have factor (z : ℂ) : (D+z • V).det = D.det*P.eval z := by
    rw [eq,←Matrix.det_mul,mul_add,mul_one,Matrix.mul_smul]
    dsimp only [C]
    rw [←mul_assoc,Ring.mul_inverse_cancel _ hD,one_mul]
  simpa only [factor,C] using deriv.const_mul D.det

private theorem det_differentiable : Differentiable ℂ (fun A : Mat (ι := ι) => A.det) := by
  simp only [Matrix.det_apply']
  fun_prop

private theorem curve_det {P : ℂ → Mat (ι := ι)} {z : ℂ} {V : Mat (ι := ι)}
    (hd : HasDerivAt P V z) (unit : IsUnit (P z)) :
    HasDerivAt (fun t => (P t).det) ((P z).det*(Ring.inverse (P z)*V).trace) z := by
  have hf := (det_differentiable (P z)).hasFDerivAt
  have tangent : HasDerivAt (fun t : ℂ => P z+t • V) V 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const V).const_add (P z)
  have jac := jacobi_along (V := V) unit
  have hd0 : HasDerivAt (fun s : ℂ => (P z+s • V).det) ((fderiv ℂ (fun A : Mat (ι:=ι) => A.det) (P z)) V) 0 := by
    exact (show HasFDerivAt (fun A : Mat (ι:=ι) => A.det) _ (P z+(0:ℂ) • V) by simpa using hf).comp_hasDerivAt 0 tangent
  rw [←hd0.unique jac]
  exact hf.comp_hasDerivAt z hd

/-- Local determinant normalized at zero. The linear, mixed and reverse
derivative of the two-variable finite section may be arbitrary. The derivative
formula retains both inverse factors in the exchange word. -/
theorem finite_mixed_relative {D : ℂ → ℂ → Mat (ι := ι)} {U V W : Mat (ι := ι)}
    (unit : IsUnit (D 0 0)) (first : HasDerivAt (fun x => D x 0) U 0)
    (second : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ (D x) 0)
    (mixed : HasDerivAt (fun x => deriv (D x) 0) W 0)
    (atZero : deriv (D 0) 0=V) :
    let S := Ring.inverse (D 0 0)
    deriv (fun x : ℂ => deriv (fun y : ℂ => -Complex.log ((D x y).det/(D 0 0).det)) 0) 0 =
      (S*U*S*V).trace-(S*W).trace := by
  intro S
  have d0 : (D 0 0).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp unit)
  have cont := (det_differentiable _).continuousAt.comp first.continuousAt
  have neigh : ∀ᶠ x in 𝓝 0, (D x 0).det/(D 0 0).det ∈ Complex.slitPlane := by
    apply (cont.div_const (D 0 0).det).preimage_mem_nhds
    simpa [d0] using Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
  have reduce : (fun x : ℂ => deriv (fun y : ℂ => -Complex.log ((D x y).det/(D 0 0).det)) 0)
      =ᶠ[𝓝 0] (fun x => -(Ring.inverse (D x 0)*deriv (D x) 0).trace) := by
    filter_upwards [second,neigh] with x dx region
    have d := (div_ne_zero_iff.mp (Complex.slitPlane_ne_zero region)).1
    have u := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr d)
    have h := (((curve_det dx.hasDerivAt u).div_const ((D 0 0).det)).clog region).neg.deriv
    refine h.trans ?_
    change -(((D x 0).det*_/(D 0 0).det)/((D x 0).det/(D 0 0).det))=_
    field_simp
  have inv := hasFDerivAt_ringInverse (𝕜 := ℂ) unit.unit
  have dinv : HasDerivAt (fun x => Ring.inverse (D x 0)) (-(S*U*S)) 0 := by
    have h := (show HasFDerivAt Ring.inverse _ (D 0 0) by simpa only [unit.unit_spec] using inv).comp_hasDerivAt (f := fun x : ℂ => D x 0) 0 first
    simpa [S,←Ring.inverse_unit unit.unit,unit.unit_spec,mul_assoc] using h
  let tr := (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap
  have out := ((tr.hasFDerivAt.comp_hasDerivAt 0 (dinv.mul mixed)).neg).deriv
  rw [reduce.deriv_eq]
  refine out.trans ?_
  simp only [atZero,tr,LinearMap.coe_toContinuousLinearMap',Matrix.traceLinearMap_apply,
    neg_mul,Matrix.trace_add,Matrix.trace_neg]
  change -(-(S*U*S*V).trace+(S*W).trace)=_
  ring

private abbrev Mode := Fin 4 → ℤ

/-- Compression of one oriented marked Fourier insertion to a finite set.
A translated mode outside the set is genuinely lost in the compression. -/
def shiftedSection (s : Finset Mode) (q : Mode) (A : Mode → DiracMatrix) :
    Matrix s s DiracMatrix :=
  fun k l => if (l:Mode)=k.val+q then A k.val else 0

private def flatten {s : Finset Mode} := Matrix.compRingEquiv s (Fin 4) ℂ

private theorem section_trace {s : Finset Mode} (B : Matrix s s DiracMatrix) :
    (flatten B).trace=∑ k : s, (B k k).trace := by
  change (∑ i : s × Fin 4, B i.1 i.1 i.2 i.2)=_
  rw [Fintype.sum_prod_type]
  rfl

private theorem exchange_trace {s : Finset Mode} (q : Mode) (A B : Mode → DiracMatrix) :
    (flatten (shiftedSection s q A)*flatten (shiftedSection s (-q) B)).trace =
      ∑ k : s, if (k.val+q)∈s then (A k.val*B (k.val+q)).trace else 0 := by
  rw [←map_mul,section_trace]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_apply]
  by_cases hk : k.val+q ∈ s
  · let l : s := ⟨k.val+q,hk⟩
    rw [if_pos hk,Finset.sum_eq_single l]
    · change ((if l.val=k.val+q then A k.val else (0:DiracMatrix))*(if k.val=l.val+-q then B l.val else (0:DiracMatrix))).trace=_
      simp [l]
    · intro z _ hne
      have neq : z.val≠k.val+q := fun h => hne (Subtype.ext h)
      simp [shiftedSection,neq]
    · simp
  · rw [if_neg hk]
    have eq (l : s) : l.val≠k.val+q := fun he => hk (he ▸ l.property)
    simp [shiftedSection,eq]

private theorem diagonal_trace {s : Finset Mode} (C : Mode → DiracMatrix) :
    (flatten (shiftedSection s 0 C)).trace = ∑ k : s, (C k.val).trace := by
  rw [section_trace]
  simp [shiftedSection]

/-- Multiaffine two-probe Taylor matrix. The zeroth block is the identity
after multiplying by the free inverse. -/
def probeJet {κ : Type*} [Fintype κ] [DecidableEq κ] (U V W : Matrix κ κ ℂ)
    (x y : ℂ) := (1+x • U)+y • (V+x • W)

theorem finite_section_log_jet (s : Finset Mode) (q : Mode) (A B C : Mode → DiracMatrix) :
    let D := probeJet (flatten (shiftedSection s q A)) (flatten (shiftedSection s (-q) B))
      (flatten (shiftedSection s 0 C))
    deriv (fun x : ℂ => deriv (fun y : ℂ => -Complex.log (D x y).det) 0) 0 =
      (∑ k : s, if k.val+q∈s then (A k.val*B (k.val+q)).trace else 0) -
        ∑ k : s, (C k.val).trace := by
  intro D
  let U := flatten (shiftedSection s q A)
  let V := flatten (shiftedSection s (-q) B)
  let W := flatten (shiftedSection s 0 C)
  have d (x : ℂ) : HasDerivAt (D x) (V+x • W) 0 := by
    change HasDerivAt (fun y : ℂ => (1+x • U)+y • (V+x • W)) (V+x • W) 0
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℂ)).smul_const (V+x • W)).const_add (1+x • U)
  have d0 : D 0 0=1 := by simp [D,probeJet]
  have dx : HasDerivAt (fun x => D x 0) U 0 := by
    simpa [D,probeJet,U] using ((hasDerivAt_id (0:ℂ)).smul_const U).const_add 1
  have mix : HasDerivAt (fun x => deriv (D x) 0) W 0 := by
    simp_rw [(d _).deriv]
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const W).const_add V
  have rule := finite_mixed_relative (D:=D) (V:=V) (d0 ▸ isUnit_one) dx
    (Eventually.of_forall fun x => (d x).differentiableAt) mix (by simpa using (d 0).deriv)
  simpa only [d0,Matrix.det_one,div_one,Ring.inverse_one,one_mul,mul_one, U,V,W,exchange_trace,diagonal_trace]
    using rule


/-- The exchange trace at a mode cutoff keeps only terms whose two charged
momenta are both present. These actual compressed supports exhaust the
lattice in the filter of all finite sections. -/
theorem exchange_exhaustion (q : Mode) :
    Tendsto (fun s : Finset Mode => s.filter (fun k => k+q∈s)) atTop atTop := by
  classical
  apply tendsto_atTop.mpr
  intro t
  filter_upwards [eventually_ge_atTop (t ∪ t.image (fun k => k+q))] with s hs
  intro k hk
  exact Finset.mem_filter.mpr ⟨hs (Finset.mem_union_left _ hk),
    hs (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))⟩

/-- In a transverse mode compression the principal contact is subtracted
once, and its prescribed off-diagonal heat trace is restored separately.
Both individually absolutely summable remainders then have their full
lattice limit. The statement is for differences of genuine mixed
finite-matrix determinant derivatives. -/
theorem compressed_response_limit (q : Mode) (A B C P : Mode → DiracMatrix)
    (he : Summable (fun k => (A k*B (k+q)).trace))
    (hc : Summable (fun k => (C k-P k).trace)) :
    let response := fun s : Finset Mode =>
      let D := probeJet (flatten (shiftedSection s q A)) (flatten (shiftedSection s (-q) B))
        (flatten (shiftedSection s 0 C))
      (deriv (fun x : ℂ => deriv (fun y : ℂ => -Complex.log (D x y).det) 0) 0) +
        ∑ k ∈ s, (P k).trace
    Tendsto response atTop (𝓝 (∑' k, ((A k*B (k+q)).trace-(C k-P k).trace))) := by
  classical
  intro response
  let x := fun k => (A k*B (k+q)).trace
  let y := fun k => (C k-P k).trace
  have xe : Tendsto (fun s : Finset Mode => ∑ k ∈ s.filter (fun k => k+q∈s), x k) atTop
      (𝓝 (∑' k, x k)) := he.hasSum.comp (exchange_exhaustion q)
  have yc : Tendsto (fun s : Finset Mode => ∑ k ∈ s, y k) atTop (𝓝 (∑' k,y k)) := hc.hasSum
  rw [he.tsum_sub hc]
  apply (xe.sub yc).congr
  intro s
  dsimp only [response]
  rw [finite_section_log_jet,Finset.sum_filter]
  rw [Finset.sum_coe_sort s (fun k => if k+q∈s then (A k*B (k+q)).trace else 0),
    Finset.sum_coe_sort s (fun k => (C k).trace)]
  simp only [Finset.sum_sub_distrib,Matrix.trace_sub,y,x]
  ring


/-- Removing all mode cutoffs in the normalized two-source Wilson Taylor
matrix, with its prescribed restored first trace, gives the actual routed
response. The finite determinant is differentiated before the cutoff limit. -/
theorem wilson_section_limit {R M w : ℝ} (hR : 1≤R) (hw : 0≤w) (hm : 8*(1+w)≤M)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ i, h i∈Icc (1:ℝ) 2) (j : Fin 4) (q : Mode) :
    let S := boxLine R M w h
    let T := fun n (k : Mode) => linkMode j w ((k j:ℝ)/R) (h j) e n
    let A := fun k => S k*T 1 k
    let C := fun k => S k*T 2 k
    let P := fun k => (((referenceLine R k/M:ℝ):ℂ) • (1:DiracMatrix))*T 2 k
    let D := fun s : Finset Mode => probeJet (flatten (shiftedSection s q A))
      (flatten (shiftedSection s (-q) A)) (flatten (shiftedSection s 0 C))
    Tendsto (fun s : Finset Mode => -(4*e^2*w*(h j)^2/M)*boxKernel R (h j) +
      ((deriv (fun x : ℂ => deriv (fun y : ℂ => -Complex.log (D s x y).det) 0) 0) +
        ∑ k ∈ s, (P k).trace).re/(2*Real.pi*R)^4) atTop (𝓝 (routedResponse R M w e h j q)) := by
  intro S T A C P D
  have hM : 0<M := by linarith
  obtain ⟨_,_,budget⟩ := reference_exchange_budget
  let a := referenceLine R
  let c := 4*(1+w)*|e|/M
  have cn : 0≤c := by dsimp [c]; positivity
  have an (k : Mode) : 0≤a k := by dsimp [a,referenceLine]; positivity
  have hop (k : Mode) : ‖A k‖≤c*a k := by
    have b := (norm_mul_le (S k) (T 1 k)).trans (mul_le_mul (boxLine_bounds (R:=R) hM hw hm h hh k).1
      (linkMode_bound j hw (hh j) e ((k j:ℝ)/R) 1) (norm_nonneg _) (by exact div_nonneg (mul_nonneg (by norm_num) (an k)) hM.le))
    apply b.trans_eq
    dsimp [c,a]
    ring
  have x : Summable (fun k => ((A k)*(A (k+q))).trace) := by
    apply ((budget hR q).1.mul_left (4*c^2)).of_norm_bounded
    intro k
    apply (wilson_trace_le_opnorm _).trans
    apply (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul (hop k) (hop (k+q)) (norm_nonneg _) (mul_nonneg cn (an k)))) (by norm_num : (0:ℝ)≤4)).trans_eq
    dsimp [a]
    ring
  have eq (k : Mode) : (A k*A (k+q)).trace-(C k-P k).trace=remainderTerms R M w e h j q k := by
    dsimp only [A,C,P,S,T,remainderTerms]
    rw [←sub_mul]
    simp only [Matrix.mul_assoc]
  obtain ⟨K,_,ub⟩ := actual_remainder_budget hw
  have u := (ub hR hm e h hh j q).1.of_norm
  have csum : Summable (fun k => (C k-P k).trace) := by
    apply (x.sub u).congr
    intro k
    rw [←eq]
    abel
  have limit := compressed_response_limit q A A C P x csum
  have re := Complex.continuous_re.continuousAt.tendsto.comp limit
  have out := ((re.div_const ((2*Real.pi*R)^4)).const_add (-(4*e^2*w*(h j)^2/M)*boxKernel R (h j)))
  simpa only [eq,Function.comp_def] using out


/-- The finite-section subtraction is precisely the ordinary determinant
of the correcting operator exponential, including for nonnormal matrices. -/
theorem determinant_exponential (A : Mat (ι:=ι)) :
    (NormedSpace.exp ℂ A).det = Complex.exp A.trace := by
  let E := fun z : ℂ => NormedSpace.exp ℂ (z • A)
  let f := fun z : ℂ => (E z).det*Complex.exp (-(z*A.trace))
  have deriv (z : ℂ) : HasDerivAt f 0 z := by
    have un : IsUnit (E z) := NormedSpace.isUnit_exp _ _
    have hd := curve_det (hasDerivAt_exp_smul_const A z) un
    have inv : Ring.inverse (E z)*(E z*A)=A := by
      rw [←mul_assoc,Ring.inverse_mul_cancel _ un,one_mul]
    change HasDerivAt (fun t => (E t).det) ((E z).det*(Ring.inverse (E z)*(E z*A)).trace) z at hd
    rw [inv] at hd
    have ex := (((hasDerivAt_id z).mul_const A.trace).neg).cexp
    convert hd.mul ex using 1
    ring
  have const := isOpen_univ.is_const_of_deriv_eq_zero (isPreconnected_univ (α:=ℂ))
    (fun z _ => (deriv z).differentiableAt.differentiableWithinAt) (fun z _ => (deriv z).deriv)
    (x:=(1:ℂ)) (y:=(0:ℂ)) (Set.mem_univ _) (Set.mem_univ _)
  have eq : (NormedSpace.exp ℂ A).det * (Complex.exp A.trace)⁻¹ = 1 := by
    simpa [f,E,Complex.exp_neg] using const
  exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).mp eq


end UV.WilsonSoft
