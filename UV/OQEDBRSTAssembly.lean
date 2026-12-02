import UV.ConcreteGaugeBRST

/-! The literal Abelian source convention, with charge i e and the opposite
charge for the conjugate species.  Every generator square and the ordered
mass/covariant-derivative identities are instantiated without assuming a
closed BRST structure. -/

noncomputable section

namespace UV

variable {A : Type*} [Ring A] [Algebra ℚ A] [Algebra ℂ A]
  {σ : GradingInvolution A}

def oqedBRSTCharge (e : ℝ) : A := algebraMap ℂ A (Complex.I * (e : ℂ))

theorem oqed_brst_generator_nilpotence
    (hA : SupercommutativeGrading σ) (s : GradedDerivative σ true)
    (d : GradedDerivative σ false) (e : ℝ)
    (a c ψ ψbar ψConj ψConjBar antighost B : A)
    (hc : σ.parity c = -c)
    (hscalar : ∀ z : ℂ, s.d (algebraMap ℂ A z) = 0)
    (hparity : ∀ z : ℂ, σ.parity (algebraMap ℂ A z) = algebraMap ℂ A z)
    (hsa : s.d a = -d.d c) (hsc : s.d c = 0)
    (hsψ : s.d ψ = oqedBRSTCharge e * c * ψ)
    (hsψbar : s.d ψbar = oqedBRSTCharge e * ψbar * c)
    (hsψConj : s.d ψConj = -oqedBRSTCharge e * c * ψConj)
    (hsψConjBar : s.d ψConjBar = -oqedBRSTCharge e * ψConjBar * c)
    (hsbar : s.d antighost = B) (hsB : s.d B = 0)
    (hsd : s.d (d.d c) = d.d (s.d c)) :
    s.d (s.d a) = 0 ∧ s.d (s.d c) = 0 ∧
      s.d (s.d ψ) = 0 ∧ s.d (s.d ψbar) = 0 ∧
      s.d (s.d ψConj) = 0 ∧ s.d (s.d ψConjBar) = 0 ∧
      s.d (s.d antighost) = 0 ∧ s.d (s.d B) = 0 := by
  have hq : s.d (oqedBRSTCharge (A := A) e) = 0 := hscalar _
  have hqe : σ.parity (oqedBRSTCharge (A := A) e) = oqedBRSTCharge e := hparity _
  have hqc : c * oqedBRSTCharge (A := A) e = oqedBRSTCharge e * c :=
    (Algebra.commutes (Complex.I * (e : ℂ)) c).symm
  have hcc := abelian_ghost_square_zero hA hc
  have hqm : s.d (-oqedBRSTCharge (A := A) e) = 0 := by rw [map_neg, hq, neg_zero]
  have hqme : σ.parity (-oqedBRSTCharge (A := A) e) = -oqedBRSTCharge e := by rw [map_neg, hqe]
  have hqmc : c * (-oqedBRSTCharge (A := A) e) = (-oqedBRSTCharge e) * c := by
    rw [mul_neg, neg_mul, hqc]
  exact ⟨abelian_connection_nilpotent s d a c hsa hsc hsd,
    by rw [hsc, map_zero],
    abelian_left_matter_nilpotent s _ c ψ hq hqe hc hsc hqc hcc hsψ,
    abelian_right_matter_nilpotent s _ c ψbar hq hqe hsc hcc hsψbar,
    abelian_left_matter_nilpotent s _ c ψConj hqm hqme hc hsc hqmc hcc hsψConj,
    abelian_right_matter_nilpotent s _ c ψConjBar hqm hqme hsc hcc hsψConjBar,
    (brst_doublet_nilpotent s antighost B hsbar hsB).1,
    (brst_doublet_nilpotent s antighost B hsbar hsB).2⟩

theorem oqed_brst_ordered_mass_invariant
    (s : GradedDerivative σ true) (e : ℝ) (c ψbar ψ : A)
    (hbar : σ.parity ψbar = -ψbar)
    (hsψ : s.d ψ = oqedBRSTCharge e * c * ψ)
    (hsbar : s.d ψbar = oqedBRSTCharge e * ψbar * c) :
    s.d (ψbar * ψ) = 0 := by
  exact abelian_mass_bilinear_invariant s _ c ψbar ψ hbar
    (Algebra.commutes (Complex.I * (e : ℂ)) ψbar).symm hsψ hsbar

theorem oqed_brst_covariant_derivative
    (hA : SupercommutativeGrading σ)
    (s : GradedDerivative σ true) (d : GradedDerivative σ false)
    (e : ℝ) (a c ψ : A) (ha : σ.parity a = a)
    (hscalar : ∀ z : ℂ, s.d (algebraMap ℂ A z) = 0)
    (hdscalar : ∀ z : ℂ, d.d (algebraMap ℂ A z) = 0)
    (hparity : ∀ z : ℂ, σ.parity (algebraMap ℂ A z) = algebraMap ℂ A z)
    (hsa : s.d a = -d.d c) (hsψ : s.d ψ = oqedBRSTCharge e * c * ψ)
    (hsd : s.d (d.d ψ) = d.d (s.d ψ)) :
    s.d (d.d ψ + oqedBRSTCharge e * a * ψ) =
      oqedBRSTCharge e * c * (d.d ψ + oqedBRSTCharge e * a * ψ) := by
  have hac : a * c = c * a := by
    simpa only [Bool.false_eq_true, ite_false] using
      hA.commute false a (by simpa [koszulSign] using ha) c
  exact abelian_covariant_derivative_transforms s d _ a c ψ (hscalar _) (hdscalar _)
    (hparity _) ha (Algebra.commutes (Complex.I * (e : ℂ)) a).symm
    (Algebra.commutes (Complex.I * (e : ℂ)) c).symm hac hsa hsψ hsd

omit [Algebra ℂ A] in
theorem oqed_brst_curvature
    (s : GradedDerivative σ true) (dμ dν : GradedDerivative σ false)
    (aμ aν c : A)
    (haμ : s.d aμ = -dμ.d c) (haν : s.d aν = -dν.d c)
    (hμ : s.d (dμ.d aν) = dμ.d (s.d aν))
    (hν : s.d (dν.d aμ) = dν.d (s.d aμ))
    (hpartials : dμ.d (dν.d c) = dν.d (dμ.d c)) :
    s.d (dμ.d aν - dν.d aμ) = 0 :=
  abelian_curvature_invariant s dμ dν aμ aν c haμ haν hμ hν hpartials

end UV
