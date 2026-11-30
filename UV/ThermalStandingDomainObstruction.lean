import UV.ThermalPairStandingCore

/-! Nonzero displacement of a single normalized standing oscillator rules
out finite occupation support for every eigenvector. -/
noncomputable section
namespace UV.ThermalPair.Oscillator

/-- With scalar spectators R=0 and J=1 the top occupied component n sends
exactly c√(n+1)/√(2k) times its amplitude into component n+1.
The quadratic position and momentum terms cancel there. -/
theorem displaced_above_top (k c : ℝ) (v : Core ℂ) (n : ℕ)
    (above : ∀ j, n<j → v j=0) :
    (coefficientsEquiv.symm (finiteStandingHamiltonian 0 1 k c (coefficientsEquiv v))) (n+1) =
      (c:ℂ)*(Real.sqrt (2*k):ℂ)⁻¹*rootN (n+1)*v n := by
  have tr (T : Module.End ℂ (Core ℂ)) (x : Core ℂ) :
      onFiniteDomain T (coefficientsEquiv x)=coefficientsEquiv (T x) := onFiniteDomain_coeff T x
  simp only [finiteStandingHamiltonian,standingHamiltonian,LinearMap.add_apply,LinearMap.smul_apply,
    pow_two,Module.End.mul_apply,tr,←map_add,←map_smul,LinearEquiv.symm_apply_apply]
  have j1 : spectator (1:Module.End ℂ ℂ) v=v := by ext j; rfl
  have j0 : spectator (0:Module.End ℂ ℂ) v=0 := by ext j; rfl
  simp only [map_smul,j1,j0]
  simp only [momentum,position,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,map_smul,
    Finsupp.add_apply,Finsupp.smul_apply,Finsupp.sub_apply,Finsupp.zero_apply,smul_eq_mul,
    raise_succ,lower_apply]
  cases n with
  | zero =>
    simp only [raise_zero,above 1 (by decide),above 2 (by decide),above 3 (by decide),mul_zero,zero_add,
      add_zero,sub_zero,Complex.ofReal_mul]
    ring
  | succ n =>
    simp only [raise_succ,smul_eq_mul,above (n+1+1) (by omega),above (n+1+1+1) (by omega),above (n+1+1+1+1) (by omega),
      mul_zero,add_zero,sub_zero,Complex.ofReal_mul]
    ring_nf
    simp [Complex.I_sq]

/-- Every nonzero finitely supported input has an occupied final slot and
a nonzero Hamiltonian output one level beyond it. -/
theorem displaced_raises_top {k c : ℝ} (hk : 0<k) (hc : c≠0) (v : Core ℂ) (hv : v≠0) :
    ∃ n, v n≠0 ∧ (∀ j,n<j → v j=0) ∧
      (coefficientsEquiv.symm (finiteStandingHamiltonian 0 1 k c (coefficientsEquiv v))) (n+1)≠0 := by
  classical
  have hn := Finsupp.support_nonempty_iff.mpr hv
  let n := v.support.max' hn
  have top : v n≠0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
  have above (j : ℕ) (hj : n<j) : v j=0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hmem
    exact hj.not_ge (Finset.le_max' _ _ hmem)
  refine ⟨n,top,above,?_⟩
  rw [displaced_above_top k c v n above]
  have hnroot : rootN (n+1)≠0 := by
    unfold rootN; exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0<((n+1:ℕ):ℝ))).ne'
  have hkroot : (Real.sqrt (2*k):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0<2*k)).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) (inv_ne_zero hkroot)) hnroot) top

/-- Every actual eigenvector on this finite-support invariant domain must
vanish. A spectral basis for the interacting Hilbert operator therefore
requires a larger domain when the displacement is nonzero. -/
theorem displaced_core_no_eigenvector {k c : ℝ} (hk : 0<k) (hc : c≠0)
    {w : finiteDomain ℂ} {E : ℂ} (eig : finiteStandingHamiltonian 0 1 k c w=E • w) : w=0 := by
  classical
  obtain ⟨v,rfl⟩ := coefficientsEquiv.surjective w
  by_contra h
  have hv : v≠0 := fun z => h (by simp [z])
  obtain ⟨n,_,above,beyond⟩ := displaced_raises_top hk hc v hv
  rw [eig,map_smul,LinearEquiv.symm_apply_apply,Finsupp.smul_apply,above (n+1) (by omega),smul_zero] at beyond
  exact beyond rfl

end UV.ThermalPair.Oscillator
