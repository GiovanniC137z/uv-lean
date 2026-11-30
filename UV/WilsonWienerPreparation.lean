import UV.WilsonWienerVacuumWeight

/-! Periodization of the manuscript's compactly supported real length
preparations on their actual physical fundamental cell. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus AddCircle
open scoped FourierTransform Matrix.Norms.L2Operator
attribute [local instance] Real.fact_zero_lt_one

def preparedLength (u : ℝ → ℝ) (j : Fin 4) (x : LengthTorus) : ℝ := u (2*π*chartRep x j)

theorem length_density {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤:ℕ∞) u) (hs : Function.support u ⊆ Icc (1:ℝ) 2)
    (j : Fin 4) : ∃ C : ℝ, Represents C (fun x => realSpin (preparedLength u j x)) := by
  let f := fun t : ℝ => (u (2*π*t) : ℂ)
  have smooth : ContDiff ℝ (⊤:ℕ∞) f := Complex.ofRealCLM.contDiff.comp (hu.comp (contDiff_const.mul contDiff_id))
  have zero (t : ℝ) (out : t≤0 ∨ 1≤t) : f t=0 := by
    apply Complex.ofReal_eq_zero.mpr
    apply Function.notMem_support.mp; intro member
    have b := hs member
    rcases out with bad|bad
    · exact (not_le_of_gt (by linarith only [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤2*π) bad] : 2*π*t<1)) b.1
    · have big := mul_le_mul_of_nonneg_left bad (by positivity : 0≤2*π)
      linarith [b.2,pi_gt_three]
  have compact : HasCompactSupport f := HasCompactSupport.intro isCompact_Icc (K:=Icc (0:ℝ) 1) (fun t ht => by
    apply zero; by_contra! a; exact ht ⟨a.1.le,a.2.le⟩)
  let g := compact.toSchwartzMap smooth
  let F := SchwartzMap.fourierTransformCLM ℝ g
  let c := fun n : ℤ => F (n:ℝ)
  have decay := (F.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite
  have sc : Summable c := summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2)) decay
  let A := fun n => c n • (1 : DiracMatrix)
  have sm : Summable (fun n => ‖A n‖) := by simpa only [A,norm_smul,norm_one,mul_one] using sc.norm
  refine ⟨∑' n,‖A n‖,?_⟩
  have ha := of_atoms (fun n : ℤ => (Pi.single j n : Frequency)) A sm le_rfl
  convert ha using 1
  funext x; symm
  let t := chartRep x j
  have bounds : t∈Ioc (0:ℝ) 1 := by
    simpa only [zero_add] using (AddCircle.equivIoc (1:ℝ) 0 (x j)).2
  have on (n : ℤ) (hn : n≠0) : g (t+n)=0 := by
    apply zero
    rcases lt_or_gt_of_ne hn with neg|pos
    · left; have hn' : (n:ℝ)≤ -1 := by exact_mod_cast (show n≤ -1 by omega)
      linarith [bounds.2]
    · right; have hn' : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
      linarith [bounds.1]
  have ps := g.tsum_eq_tsum_fourierIntegral t
  rw [tsum_eq_single 0 on,Int.cast_zero,add_zero] at ps
  have hx : (t:UnitAddCircle)=x j := congrFun (chart_rep x) j
  have hsum : Summable (fun n => c n*fourier n (x j)) := Summable.of_norm (by
    simpa only [norm_mul,fourier_apply,Circle.norm_coe,mul_one] using sc.norm)
  have sum : HasSum (fun n => c n*fourier n (x j)) (f t) := by
    rw [←hx]; change HasSum _ (g t)
    rw [ps]; exact hx.symm ▸ hsum.hasSum
  convert (sum.smul_const (1:DiracMatrix)).tsum_eq using 1
  apply tsum_congr; intro n
  simp only [length_axis_character,A,smul_smul,mul_comm]

theorem length_in_cell (h : Chart) (j : Fin 4) (cell : h j∈Ioc (0:ℝ) (2*π)) :
    2*π*chartRep (lengthPoint h) j=h j := by
  have pos : 0<2*π := by positivity
  let t := h j/(2*π)
  have ht : t∈Ioc (0:ℝ) (0+1) := ⟨div_pos cell.1 pos,by simpa only [zero_add] using (div_le_one pos).mpr cell.2⟩
  have E := (AddCircle.equivIoc (1:ℝ) 0).apply_symm_apply ⟨t,ht⟩
  have v : chartRep (lengthPoint h) j=t := congrArg Subtype.val E
  rw [v]; dsimp only [t]; field_simp

/-- On the full physical period cell the series represents exactly the
original four length densities times the full zero-photon determinant.
All points outside the preparation box have zero weight. -/
theorem physical_density_weight {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (ρ : Fin 4 → ℝ → ℝ) (smooth : ∀ j,ContDiff ℝ (⊤:ℕ∞) (ρ j))
    (support : ∀ j,Function.support (ρ j) ⊆ Icc (1:ℝ) 2) :
    ∃ (F : LengthTorus → ℝ) (C : ℝ), Represents C (fun x => realSpin (F x)) ∧
      ∀ h, (∀ j,h j∈Ioc (0:ℝ) (2*π)) → F (lengthPoint h)=(∏ j,ρ j (h j))*wilsonZeroPhotonWeight m w h := by
  classical
  choose B b using fun j => length_density (smooth j) (support j) j
  let get := fun j => preparedLength (ρ j) j
  have prod (S : Finset (Fin 4)) :
      Represents (∏ j∈S,B j) (fun x => realSpin (∏ j∈S,get j x)) := by
    induction S using Finset.induction_on with
    | empty => simpa [realSpin] using represents_one
    | insert j S hj ih =>
      simp only [prod_insert hj]
      exact (b j).real_product ih
  obtain ⟨W,A,wiener,_,read⟩ := physical_weight hm hw
  refine ⟨fun x => (∏ j,get j x)*W x,_,(prod univ).real_product wiener,fun h cell => ?_⟩
  simp only [get,preparedLength,length_in_cell h _ (cell _)]
  by_cases inside : ∀ j,h j∈Icc (1:ℝ) 2
  · rw [read h inside]
  · obtain ⟨j,out⟩ := not_forall.mp inside
    have z : ρ j (h j)=0 := Function.notMem_support.mp (fun hh => out (support j hh))
    rw [Finset.prod_eq_zero (mem_univ j) z]; simp

end UV.WilsonWiener
