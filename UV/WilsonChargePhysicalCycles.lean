import UV.WilsonChargeVisitPaths

/-! Cyclic multiplicities of the full physical Wilson determinant at a fixed
gauge sample. The visit-counting variable does not rescale the charge. -/
noncomputable section
namespace UV.WilsonCharge
open UV.FurtherCurvatureShell UV.ExtendCurvaturePotential MeasureTheory
open scoped ComplexConjugate

private abbrev Slot := FourierSpinSlot

/-- Setting the auxiliary visit parameter to one gives the exact normalized
physical Fredholm weight. At its origin, the first logarithmic derivative
is the restored displaced trace. Every higher Taylor coefficient is the
signed cyclic factor times the absolutely summed dressed Fourier-spin loop. -/
theorem physical_connected_cycles {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ)
    (hh : ∀ j,1≤h j) (F : Fin 4→Bool→Torus→ℂ) (hF : ∀ j b,Measurable (F j b))
    (unit : ∀ j b x,‖F j b x‖=1)
    (rev : ∀ j x,F j false x=conj (F j true (x-wilsonAxisDisplacement j (h j)))) :
    let A := sampleSection id m w h F
    let A₀ := sampleSection id m w h (fun _ _ _ => 1)
    let Y := dressedKernel m w h F
    let c := wilsonFirstWeight m w h (fun j b x => F j b x-1)-crossedTrace A₀ Y
    ∃ (ha : Summable (fun p : Slot×Slot => ‖A p.1 p.2‖^2))
      (hy : Summable (fun p : Slot×Slot => ‖Y p.1 p.2‖^2)),
      let Z := connectedVisitWeight (modeBasis Slot) (fullMatrixOperator Y hy) c
      Z 1=Complex.exp (wilsonFirstWeight m w h F)*fredholmWeight A ha/(wilsonZeroPhotonWeight m w h:ℂ) ∧
      deriv (fun z => Complex.log (Z z)) 0=c ∧
      ∀ n : ℕ, Summable (fun k : Fin (n+2)→Slot => ‖closedVisitPath Y k‖) ∧
        iteratedDeriv (n+2) (fun z => Complex.log (Z z)) 0/((n+2).factorial:ℂ)=
          -(-1:ℂ)^(n+2)*(∑' k : Fin (n+2)→Slot,closedVisitPath Y k)/((n:ℂ)+2) := by
  intro A A₀ Y c
  obtain ⟨ha,hy,ident⟩ := physical_determinant_factor hm hw h hh F hF unit rev
  refine ⟨ha,hy,?_,?_,?_⟩
  · simpa only [connectedVisitWeight,one_mul,neg_one_smul,fredholmWeight,c,A,A₀,Y] using ident.symm
  · simpa only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,one_mul,connectedVisitCoefficient] using
      connected_visit_derivative (modeBasis Slot) _ (full_matrix_hilbert_schmidt Y hy) c 1
  · intro n
    refine ⟨(closed_visit_absolute Y hy n).1,?_⟩
    rw [connected_visit_derivative _ _ (full_matrix_hilbert_schmidt Y hy),connectedVisitCoefficient,
      closed_visit_trace]
    exact mul_div_cancel_left₀ _ (show ((n+2).factorial:ℂ)≠0 by exact_mod_cast (n+2).factorial_ne_zero)

end UV.WilsonCharge
