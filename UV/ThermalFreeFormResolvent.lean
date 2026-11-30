import UV.ThermalFreeDiagonal
import UV.ContinueSourceReviewSchur

/-! Exact free-form estimates on the range of the diagonal resolvent.
Using the same occupation coordinate for kinetic and interaction forms
retains the unbounded operator domain through removal of the shift. -/
noncomputable section
namespace UV.ThermalPair
open Real UV.SectorPlane
open scoped ComplexInnerProductSpace ComplexConjugate Topology

variable {ι : Type*} (E : ι → ℝ) (hE : ∀ i, 0≤E i)

theorem shifted_diagonal_form {a : ℝ} (ha : 0<a) (x : OccupationHilbert ι) :
    let D := shiftedDiagonal E hE ha
    let w := fun i => (a+E i)*‖D x i‖^2
    Summable w ∧ (∑' i,w i) = (⟪D x,x⟫).re ∧
      a*‖D x‖^2 ≤ (⟪D x,x⟫).re ∧ (⟪D x,x⟫).re ≤ a⁻¹*‖x‖^2 := by
  intro D w
  have eq (i : ι) : w i = (star (D x i)*x i).re := by
    have gram : x i = ((a+E i:ℝ):ℂ)*D x i := by
      change x i = ((a+E i:ℝ):ℂ)*shiftedDiagonal E hE ha x i
      rw [shiftedDiagonal_apply,←mul_assoc,←Complex.ofReal_mul,
        mul_inv_cancel₀ (add_pos_of_pos_of_nonneg ha (hE i)).ne',Complex.ofReal_one,one_mul]
    rw [show star (D x i)*x i = ((a+E i:ℝ):ℂ)*(star (D x i)*D x i) by
      conv_lhs => arg 2; rw [gram]
      ring,Complex.re_ofReal_mul]
    rw [mul_comm (star (D x i)),show star (D x i)=conj (D x i) from rfl,Complex.mul_conj,Complex.ofReal_re]
    simp [w,Complex.sq_norm]
  have sm := lp.summable_inner (𝕜 := ℂ) (D x) x
  have mapped := Complex.hasSum_re sm.hasSum
  have ss : HasSum w (⟪D x,x⟫).re := by
    rw [lp.inner_eq_tsum]
    apply mapped.congr_fun
    intro i
    rw [RCLike.inner_apply, mul_comm]
    exact eq i
  refine ⟨ss.summable,ss.tsum_eq,?_,?_⟩
  · rw [←ss.tsum_eq]
    have su : HasSum (fun i => ‖D x i‖^2) (‖D x‖^2) := by
      simpa using lp.hasSum_norm (p := 2) (by norm_num) (D x)
    rw [←su.tsum_eq,←tsum_mul_left]
    exact (su.summable.mul_left a).tsum_le_tsum (fun i =>
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hE i)) (sq_nonneg _)) ss.summable
  · exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans
      ((norm_inner_le_norm ..).trans
        ((mul_le_mul_of_nonneg_right ((D.le_opNorm x).trans (mul_le_mul_of_nonneg_right
        (occupationDiagonal_norm _ (inv_nonneg.mpr ha.le) (reciprocal_bound E hE ha))
        (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring)))

/-- For each free resolvent vector the two graph weights differ by the
exact shift term. In particular the form domain contains its range. -/
theorem shifted_diagonal_unshifted_form {a : ℝ} (ha : 0<a) (x : OccupationHilbert ι) :
    let D := shiftedDiagonal E hE ha
    Summable (fun i => E i*‖D x i‖^2) ∧
      (∑' i,E i*‖D x i‖^2) + a*‖D x‖^2 = (⟪D x,x⟫).re := by
  intro D
  obtain ⟨s,e,_,_⟩ := shifted_diagonal_form E hE ha x
  have nn (i) : 0≤E i*‖D x i‖^2 := mul_nonneg (hE i) (sq_nonneg _)
  have ss := s.of_nonneg_of_le nn
    (fun i => mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) (sq_nonneg _))
  have su : HasSum (fun i => ‖D x i‖^2) (‖D x‖^2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) (D x)
  refine ⟨ss,?_⟩
  have sum := ss.hasSum.add (su.mul_left a)
  exact sum.tsum_eq.symm.trans ((tsum_congr (fun i => by ring)).trans e)

/-- The relative free-diagonal perturbation is a contraction at any
shift larger than the square of its half-energy bound. -/
theorem free_relative_shift_bound {a C : ℝ} (ha : 0<a) (hC : 0≤C) (large : C < sqrt a)
    (B : OccupationHilbert ι →L[ℂ] OccupationHilbert ι)
    (bound : ∀ x, ‖B x‖ ≤ C*sqrt ((⟪shiftedDiagonal E hE ha x,x⟫).re)) :
    ‖B‖ < 1 ∧ ∀ x, 0 ≤ (⟪shiftedDiagonal E hE ha x,x+B x⟫).re := by
  let D := shiftedDiagonal E hE ha
  have ac := sqrt_pos.2 ha
  have ab : 0≤C/sqrt a := div_nonneg hC ac.le
  have less : C/sqrt a<1 := (div_lt_one ac).2 large
  constructor
  · apply lt_of_le_of_lt _ less
    apply B.opNorm_le_bound ab
    intro x
    have up := (shifted_diagonal_form E hE ha x).2.2.2
    have sq : sqrt (a⁻¹*‖x‖^2)=‖x‖/sqrt a := by
      rw [sqrt_mul (inv_nonneg.mpr ha.le),sqrt_inv,sqrt_sq (norm_nonneg _),div_eq_mul_inv,mul_comm]
    apply (bound x).trans
    calc
      _ ≤ C*sqrt (a⁻¹*‖x‖^2) := mul_le_mul_of_nonneg_left (sqrt_le_sqrt up) hC
      _ = _ := by rw [sq]; ring
  · intro x
    let q := (⟪D x,x⟫).re
    have lo : a*‖D x‖^2 ≤ q := (shifted_diagonal_form E hE ha x).2.2.1
    have q0 : 0≤q := (mul_nonneg ha.le (sq_nonneg _)).trans lo
    have dx : ‖D x‖ ≤ sqrt q/sqrt a := by
      apply (le_div_iff₀ ac).2
      apply (le_sqrt (mul_nonneg (norm_nonneg _) ac.le) q0).2
      rw [mul_pow,sq_sqrt ha.le]
      simpa only [mul_comm a] using lo
    have cap : |(⟪D x,B x⟫).re| ≤ (C/sqrt a)*q := calc
      _ ≤ ‖D x‖*‖B x‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm ..)
      _ ≤ (sqrt q/sqrt a)*(C*sqrt q) := mul_le_mul dx (bound x) (norm_nonneg _) (div_nonneg (sqrt_nonneg _) ac.le)
      _ = _ := by
        calc
          _ = (C/sqrt a)*(sqrt q)^2 := by ring
          _ = _ := by rw [sq_sqrt q0]
    change 0 ≤ (⟪D x,x+B x⟫).re
    rw [inner_add_right,Complex.add_re]
    have hc := mul_le_mul_of_nonneg_right less.le q0
    linarith only [(abs_le.mp cap).1,hc]

/-- The explicit perturbation has a lower quadratic form bound before
its realization as an unbounded operator. -/
theorem free_relative_unshifted_lower {a C : ℝ} (ha : 0<a)
    (B : OccupationHilbert ι →L[ℂ] OccupationHilbert ι) (x : OccupationHilbert ι)
    (bound : ‖B x‖ ≤ C*sqrt ((⟪shiftedDiagonal E hE ha x,x⟫).re)) :
    let v := shiftedDiagonal E hE ha x
    (∑' i,E i*‖v i‖^2)/2-((C^2+a)/2)*‖v‖^2 ≤ (⟪v,x+B x-(a:ℂ) • v⟫).re := by
  intro v
  have ef := (shifted_diagonal_unshifted_form E hE ha x).2
  let q := (⟪v,x⟫).re
  have q0 : 0≤q := (mul_nonneg ha.le (sq_nonneg _)).trans ((shifted_diagonal_form E hE ha x).2.2.1)
  have cap := (Complex.abs_re_le_norm (⟪v,B x⟫)).trans (norm_inner_le_norm ..)
  have cross := cap.trans (mul_le_mul_of_nonneg_left bound (norm_nonneg _))
  have neg := (abs_le.mp cross).1
  have young : ‖v‖*(C*sqrt q) ≤ (q+C^2*‖v‖^2)/2 := by
    nlinarith only [sq_sqrt q0,sq_nonneg (sqrt q-C*‖v‖)]
  rw [inner_sub_right,inner_add_right,inner_smul_right,Complex.sub_re,Complex.add_re,Complex.re_ofReal_mul]
  have hs : (⟪v,v⟫).re=‖v‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [hs]
  change _ + a*‖v‖^2 = q at ef
  change -(‖v‖*(C*sqrt q)) ≤ _ at neg
  change _ ≤ q + _ - a*‖v‖^2
  linarith only [ef,neg,young]

/-- The finite-occupation graph is dense in the exact shifted-perturbation
graph. The cut applies to the input of the free reciprocal diagonal, so
both the vectors and their interacting energies converge in Hilbert norm. -/
theorem occupation_graph_approximation {a : ℝ} (ha : 0<a)
    (B : OccupationHilbert ι →L[ℂ] OccupationHilbert ι)
    (H : OccupationHilbert ι →ₗ.[ℂ] OccupationHilbert ι)
    (domain : H.domain = LinearMap.range (shiftedDiagonal E hE ha).toLinearMap)
    (action : ∀ x : OccupationHilbert ι, ∃ hx : shiftedDiagonal E hE ha x ∈ H.domain,
      H ⟨shiftedDiagonal E hE ha x,hx⟩=x+B x-(a:ℂ) • shiftedDiagonal E hE ha x)
    (v : H.domain) :
    ∃ u : Finset ι → H.domain, (∀ s i, i∉s → (u s : OccupationHilbert ι) i=0) ∧
      Filter.Tendsto (fun s => ((u s : OccupationHilbert ι), H (u s))) Filter.atTop
        (nhds ((v:OccupationHilbert ι),H v)) := by
  classical
  let D := shiftedDiagonal E hE ha
  have h : (v:OccupationHilbert ι) ∈ LinearMap.range D.toLinearMap := domain ▸ v.property
  obtain ⟨x,hx⟩ := h
  change D x=(v:OccupationHilbert ι) at hx
  let cut (s : Finset ι) := ∑ i ∈ s, lp.single 2 i (x i)
  have lim : Filter.Tendsto cut Filter.atTop (nhds x) := lp.hasSum_single (by norm_num) x
  choose hd he using action
  let u (s : Finset ι) : H.domain := ⟨D (cut s),hd (cut s)⟩
  refine ⟨u,?_,?_⟩
  · intro s i hi
    have zero : cut s i=0 := by
      simp only [cut,lp.coeFn_sum,Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro j hj
      have ne : j ≠ i := fun e => hi (e ▸ hj)
      exact lp.single_apply_ne (E := fun _ : ι => ℂ) 2 j (x j) ne.symm
    change D (cut s) i=0
    rw [shiftedDiagonal_apply,zero,mul_zero]
  · have hlim := D.continuous.continuousAt.tendsto.comp lim
    have out := (lim.add (B.continuous.continuousAt.tendsto.comp lim)).sub
      (tendsto_const_nhds.smul hlim : Filter.Tendsto (fun s => (a:ℂ) • D (cut s)) Filter.atTop
        (nhds ((a:ℂ) • D x)))
    have ev : H v=x+B x-(a:ℂ) • D x := by
      have e : (⟨D x,hd x⟩ : H.domain)=v := Subtype.ext hx
      rw [←e]
      exact he x
    rw [←hx,ev]
    exact hlim.prodMk_nhds (out.congr (fun s => (he (cut s)).symm))

end UV.ThermalPair
