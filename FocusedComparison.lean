import UV.ParityFinishBoundary
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Analytic matrix trace logarithm through repeated eigenvalues.
The enumeration used to compute the trace need not vary continuously.
Instead use the closed projection of the compact space of all root lists
of bounded norm. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
variable {n : ℕ}

def Clear (A : Mat n) : Prop := ∀ i,eigen A i∈slitPlane

theorem clear_sign {A : Mat n} (h : Negative A ∨ Positive A) : Clear A := by
  intro i
  exact Or.inr (h.elim (fun ha => ((im_sign A i).1 ha).ne)
    (fun ha => ((im_sign A i).2 ha).ne'))

theorem trace_unordered {A : Mat n} {f : Fin n → ℂ}
    (h : roots f=A.charpoly.roots) : ∑ i,Complex.log (f i)=traceLog A := by
  have hs (g : Fin n → ℂ) :
      ((roots g).map Complex.log).sum=∑ i,Complex.log (g i) := by
    change ((List.ofFn g).map Complex.log).sum=_
    rw [List.map_ofFn,List.sum_ofFn]
    rfl
  rw [← hs,h,←roots_eigen,hs,traceLog]

theorem eigen_norm (A : Mat n) (i : Fin n) : ‖eigen A i‖ ≤ ‖A‖ := by
  letI : Nonempty (Fin n) := ⟨i⟩
  apply spectrum.norm_le_norm_of_mem
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
  exact (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp (in_roots A i)

theorem exp_traceLog {A : Mat n} (h : Clear A) : Complex.exp (traceLog A)=A.det := by
  rw [traceLog,Complex.exp_sum,Matrix.det_eq_prod_roots_charpoly,←roots_eigen]
  have hh (i : Fin n) (_ : i∈Finset.univ) : Complex.exp (Complex.log (eigen A i))=eigen A i :=
    Complex.exp_log (slitPlane_ne_zero (h i))
  rw [Finset.prod_congr rfl hh]
  change _=(List.ofFn (eigen A)).prod
  rw [List.prod_ofFn]

theorem clear_roots {A : Mat n} (h : Clear A) {f : Fin n → ℂ}
    (hf : roots f=A.charpoly.roots) (i : Fin n) : f i∈slitPlane := by
  have hh : f i∈roots (eigen A) := by rw [roots_eigen,←hf];simp [roots]
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp (show f i∈List.ofFn (eigen A) from hh)
  exact hj ▸ h j

theorem good_lists {U : Set ℂ} (hu : IsOpen U) :
    IsOpen {f : Fin n → ℂ | (∀ i,f i∈slitPlane) ∧ ∑ i,Complex.log (f i)∈U} := by
  rw [isOpen_iff_mem_nhds]
  intro f hf
  obtain ⟨h1,h2⟩ := hf
  have h : ContinuousAt (fun g : Fin n → ℂ => ∑ i,Complex.log (g i)) f :=
    continuousAt_finset_sum _ fun i _ =>
      ((Complex.differentiableAt_log (h1 i)).continuousAt.comp (continuous_apply i).continuousAt)
  have hi : ∀ᶠ g : Fin n → ℂ in 𝓝 f,∀ i,g i∈slitPlane :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
      (isOpen_slitPlane.eventually_mem (h1 i))
  exact (hi.and (h.eventually (hu.eventually_mem h2)))

theorem trace_cont {A : Mat n} (ha : Clear A) : ContinuousAt traceLog A := by
  rw [ContinuousAt,tendsto_def]
  intro U hu
  obtain ⟨V,hv,ho,hA⟩ := mem_nhds_iff.mp hu
  let K := Metric.closedBall (0:ℂ) (‖A‖+1)
  haveI : CompactSpace (↥K) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let Y := fun z : Mat n × (Fin n → ↥K) => fun i => (z.2 i).val
  let bad : Set (Mat n × (Fin n → ↥K)) := {z |
    (∀ t,(Matrix.scalar _ t-z.1).det=∏ i,t-Y z i) ∧
    ¬((∀ i,Y z i∈slitPlane) ∧ ∑ i,Complex.log (Y z i)∈V)}
  have hb : IsClosed bad := by
    have hf : Continuous Y := by unfold Y;fun_prop
    apply IsClosed.inter
    · simp only [setOf_forall]
      apply isClosed_iInter
      intro t
      apply isClosed_eq
      · exact (continuous_const.sub continuous_fst).matrix_det
      · fun_prop
    exact (good_lists ho).isClosed_compl.preimage hf
  have hx : A∉Prod.fst '' bad := by
    rintro ⟨⟨B,f⟩,⟨hd,he⟩,rfl⟩
    have hz := (det_eq_iff B (fun i => (f i).val)).mp hd
    exact he ⟨clear_roots ha hz,by rw [trace_unordered hz];exact hA⟩
  have hlt : ∀ᶠ B in 𝓝 A,‖B‖<‖A‖+1 := continuousAt_id.norm.eventually
    (gt_mem_nhds (by linarith : ‖A‖<‖A‖+1))
  filter_upwards [hlt,(isClosedMap_fst_of_compactSpace _ hb).isOpen_compl.mem_nhds hx] with B hB hh
  apply hv
  by_contra hn
  let f : Fin n → ↥K := fun i => ⟨eigen B i,by
    rw [show K=Metric.closedBall (0:ℂ) (‖A‖+1) by rfl,Metric.mem_closedBall,dist_zero_right]
    exact (eigen_norm B i).trans hB.le⟩
  exact hh ⟨(B,f),⟨(det_eq_iff B (eigen B)).mpr (roots_eigen B),fun h => hn h.2⟩,rfl⟩

end UV.ParityFinish

end

/-! The local trace logarithm is holomorphic as a function of the
entries, even when distinct flavor matrices fail to commute. Its
exponential and its adjoint branch are determined without an
eigenvector basis. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {n : ℕ} {A : ℂ → Mat n} {x : ℂ}

theorem trace_reflect (M : Mat n) (hm : Negative M) :
    traceLog Mᴴ=conj (traceLog M) := by
  let g := fun i => conj (eigen M i)
  have hr : roots g=Mᴴ.charpoly.roots := by
    apply (det_eq_iff _ _).mp
    intro z
    have hs : (Matrix.scalar (Fin n) (conj z))ᴴ=Matrix.scalar (Fin n) z := by
      ext i j
      by_cases h : i=j
      · subst j;simp [Matrix.scalar_apply]
      simp [Matrix.scalar_apply,Matrix.diagonal_apply,h,h.symm]
    have he := congrArg (conj : ℂ → ℂ) ((det_eq_iff _ _).mpr (roots_eigen M) (conj z))
    change star (Matrix.scalar (Fin n) (conj z)-M).det=_ at he
    rw [← Matrix.det_conjTranspose,Matrix.conjTranspose_sub,hs] at he
    simpa only [map_prod,map_sub,starRingEnd_self_apply,g] using he
  rw [←trace_unordered hr,traceLog,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Complex.log_conj _ (ne_of_lt ((Complex.arg_neg_iff.mpr
    ((im_sign M i).1 hm)).trans Real.pi_pos))

theorem det_diff (h : ∀ i j,DifferentiableAt ℂ (fun z => A z i j) x) :
    DifferentiableAt ℂ (fun z => (A z).det) x := by
  simp_rw [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  apply DifferentiableAt.mul (differentiableAt_const _)
  exact DifferentiableAt.fun_finset_prod fun i _ => h _ _

theorem lift_exp_diff {f : ℂ → ℂ} (hf : ContinuousAt f x)
    (he : DifferentiableAt ℂ (fun z => Complex.exp (f z)) x) : DifferentiableAt ℂ f x := by
  let w := fun z => f z-f x
  have hw : w x=0 := sub_self _
  have hc : ContinuousAt w x := hf.sub continuousAt_const
  have hb : ∀ᶠ z in 𝓝 x,(w z).im∈Ioo (-Real.pi) Real.pi :=
    (Complex.continuous_im.continuousAt.comp hc).eventually
      (Ioo_mem_nhds (by simp [hw,Real.pi_pos]) (by simp [hw,Real.pi_pos]))
  have hd : DifferentiableAt ℂ (fun z => Complex.exp (w z)) x := by
    simp only [w,Complex.exp_sub]
    exact he.div_const _
  have hh := hd.clog (by simp [hw,Complex.one_mem_slitPlane])
  apply (hh.add_const (f x)).congr_of_eventuallyEq
  filter_upwards [hb] with z hz
  rw [Complex.log_exp hz.1 hz.2.le]
  exact (sub_add_cancel _ _).symm

theorem trace_diff (hc : ContinuousAt A x)
    (h : ∀ i j,DifferentiableAt ℂ (fun z => A z i j) x)
    (hn : ∀ᶠ z in 𝓝 x,Clear (A z)) :
    DifferentiableAt ℂ (fun z => traceLog (A z)) x :=
  lift_exp_diff ((trace_cont hn.self_of_nhds).comp hc)
    ((det_diff h).congr_of_eventuallyEq (hn.mono fun _ hz => exp_traceLog hz))

end UV.ParityFinish

end

/-! The analytic sheet on the upper half-plane uses exactly the
fourth-quadrant root of the parity-even spectral variable. The sign
of the pole prescription on the charged sector plane is untouched. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

def sheet (z : ℂ) := root (-z.re) z.im

theorem sheet_cont : Continuous sheet := by
  have he (z : ℂ) : sheet z =
      (rootReal (-z.re) z.im:ℂ) - (rootReal z.re z.im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [sheet,root]
  rw [show sheet=_ from funext he]
  unfold rootReal
  fun_prop

theorem sheet_below {z : ℂ} (h : 0<z.im) : (sheet z).im<0 :=
  (root_quadrant _ h).2

theorem sheet_square {z : ℂ} (h : 0<z.im) : -(sheet z ^ 2)=z := by
  rw [sheet,root_square _ h]
  simp

theorem above {z : ℂ} (h : 0<z.im) : ∀ᶠ w in 𝓝 z,0<w.im :=
  Complex.continuous_im.continuousAt.eventually (lt_mem_nhds h)

theorem below {z : ℂ} (h : z.im<0) : ∀ᶠ w in 𝓝 z,w.im<0 :=
  Complex.continuous_im.continuousAt.eventually (gt_mem_nhds h)

theorem sheet_diff {z : ℂ} (hz : 0<z.im) : DifferentiableAt ℂ sheet z := by
  have hne {w : ℂ} (hw : 0<w.im) : sheet w+sheet z≠0 := by
    intro h
    have hh := congrArg Complex.im h
    rw [Complex.add_im,Complex.zero_im] at hh
    linarith [sheet_below hz,sheet_below hw]
  have h : HasDerivAt sheet (-(sheet z+sheet z)⁻¹) z := by
    rw [hasDerivAt_iff_tendsto_slope]
    have ht : Tendsto (fun w => -(sheet w+sheet z)⁻¹) (𝓝[≠] z) (𝓝 (-(sheet z+sheet z)⁻¹)) :=
      (((sheet_cont.continuousAt.add continuousAt_const).inv₀ (hne hz)).neg).continuousWithinAt
    refine ht.congr' ?_
    filter_upwards [(above hz).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw h
    have h0 : w-z≠0 := sub_ne_zero.mpr h
    have hs : sheet w+sheet z≠0 := hne hw
    rw [slope_def_field]
    field_simp
    linear_combination (sheet_square hw) - (sheet_square hz)
  exact h.differentiableAt

def Holomorphic {n : ℕ} (G : Covariance n) : Prop :=
  ∀ z : ℂ,0<z.im → ∀ i j,DifferentiableAt ℂ (fun t => G.G t i j) z

variable {n : ℕ} (G : Covariance n)

theorem lower_branch {z : ℂ} (h : z.im<0) : G.G z=(G.G (conj z))ᴴ := by
  simpa using G.reflect (conj z) (by simpa using h)

theorem upper_cont {z : ℂ} (h : 0<z.im) : ContinuousAt G.G z :=
  (G.upper.continuousAt (above h))

theorem lower_cont {z : ℂ} (h : z.im<0) : ContinuousAt G.G z := by
  have he : G.G =ᶠ[𝓝 z] fun t => (G.G (conj t))ᴴ := (below h).mono fun _ ht => lower_branch G ht
  exact (((continuous_id (X:=Mat n)).matrix_conjTranspose.continuousAt.comp
    ((upper_cont G (z:=conj z) (by simpa using h)).comp
      Complex.continuous_conj.continuousAt))).congr_of_eventuallyEq he.symm

theorem upper_log (ha : Holomorphic G) {z : ℂ} (h : 0<z.im) :
    DifferentiableAt ℂ (fun w => traceLog (G.G w)) z :=
  trace_diff (upper_cont G h) (ha z h)
    ((above h).mono fun w hw => clear_sign (.inl (G.sign w hw)))

theorem lower_log (ha : Holomorphic G) {z : ℂ} (h : z.im<0) :
    DifferentiableAt ℂ (fun w => traceLog (G.G w)) z := by
  have hu := (upper_log G ha (z:=conj z) (by simpa using h)).conj_conj
  rw [starRingEnd_self_apply] at hu
  apply hu.congr_of_eventuallyEq
  filter_upwards [below h] with w hw
  rw [lower_branch G hw,trace_reflect _ (G.sign (conj w) (by simpa using hw))]
  rfl

def paritySymbol (z : ℂ) := G.psi (-z.re) z.im

theorem symbol_diff (ha : Holomorphic G) {z : ℂ} (hz : 0<z.im) :
    DifferentiableAt ℂ (paritySymbol G) z := by
  have h := sheet_diff hz
  have hh : 0<(-sheet z).im := by simpa using sheet_below hz
  exact (((lower_log G ha (sheet_below hz)).comp z h).add
    ((upper_log G ha hh).comp z h.neg)).div_const 2

theorem parity_bound {z : ℂ} (h : 0<z.im) :
    |(-2)*(paritySymbol G z).im/Real.pi|≤n := G.interior_bound _ h

end UV.ParityFinish

end

