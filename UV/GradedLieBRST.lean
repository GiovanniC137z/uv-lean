import UV.ConcreteGaugeBRST

/-! The non-Abelian BRST calculation in an arbitrary real Lie superalgebra
and an arbitrary declared graded representation.  Real coupling constants
are retained, and no associative matrix representation or faithful embedding
is needed.  Only the standard graded skew/Jacobi and representation laws
are inputs; the ghost, connection and matter squares are conclusions. -/

noncomputable section

namespace UV

def realKoszulSign (p : Bool) : ℝ := if p then -1 else 1

structure SourceGradedLie (G : Type*) [AddCommGroup G] [Module ℝ G] where
  parity : G →ₗ[ℝ] G
  involutive : Function.Involutive parity
  bracket : G →ₗ[ℝ] G →ₗ[ℝ] G
  bracket_parity : ∀ p q x y,
    parity x = realKoszulSign p • x → parity y = realKoszulSign q • y →
    parity (bracket x y) = realKoszulSign (Bool.xor p q) • bracket x y
  skew : ∀ p q x y,
    parity x = realKoszulSign p • x → parity y = realKoszulSign q • y →
    bracket x y = -realKoszulSign (p && q) • bracket y x
  jacobi : ∀ p q x y z,
    parity x = realKoszulSign p • x → parity y = realKoszulSign q • y →
    bracket x (bracket y z) = bracket (bracket x y) z +
      realKoszulSign (p && q) • bracket y (bracket x z)

structure SourceGradedLieDerivative {G : Type*} [AddCommGroup G] [Module ℝ G]
    (L : SourceGradedLie G) (p : Bool) where
  d : G →ₗ[ℝ] G
  homogeneous : ∀ x, d (L.parity x) = realKoszulSign p • L.parity (d x)
  leibniz : ∀ q x y, L.parity x = realKoszulSign q • x →
    d (L.bracket x y) = L.bracket (d x) y +
      realKoszulSign (p && q) • L.bracket x (d y)

variable {G : Type*} [AddCommGroup G] [Module ℝ G]

theorem graded_lie_odd_jacobi (L : SourceGradedLie G) (c : G)
    (hc : L.parity c = -c) : L.bracket c (L.bracket c c) = 0 := by
  have hc' : L.parity c = realKoszulSign true • c := by simpa [realKoszulSign] using hc
  have hcc := L.bracket_parity true true c c hc' hc'
  have hs := L.skew false true (L.bracket c c) c
    (by simpa [realKoszulSign] using hcc) hc'
  have hj := L.jacobi true true c c c hc' hc'
  simp [realKoszulSign] at hs hj
  rw [hs] at hj
  have hz : (3 : ℝ) • L.bracket c (L.bracket c c) = 0 := by
    calc
      (3 : ℝ) • L.bracket c (L.bracket c c) =
          L.bracket c (L.bracket c c) + L.bracket c (L.bracket c c) +
            L.bracket c (L.bracket c c) := by module
      _ = 0 := by nth_rw 1 [hj]; abel
  have h := congrArg (fun x : G => (1 / 3 : ℝ) • x) hz
  simpa only [smul_smul, show (1 / 3 : ℝ) * 3 = 1 by norm_num, one_smul, smul_zero] using h

theorem graded_lie_ghost_nilpotence
    (L : SourceGradedLie G) (s : SourceGradedLieDerivative L true)
    (g : ℝ) (c : G) (hc : L.parity c = -c)
    (hsc : s.d c = -(g / 2) • L.bracket c c) : s.d (s.d c) = 0 := by
  have hc' : L.parity c = realKoszulSign true • c := by simpa [realKoszulSign] using hc
  have hcc := L.bracket_parity true true c c hc' hc'
  have hz := graded_lie_odd_jacobi L c hc
  have hs := L.skew false true (L.bracket c c) c
    (by simpa [realKoszulSign] using hcc) hc'
  have hz' : L.bracket (L.bracket c c) c = 0 := by simpa [realKoszulSign, hz] using hs
  rw [hsc, map_smul, s.leibniz true c c hc', hsc]
  simp only [map_smul, LinearMap.smul_apply, hz, hz', smul_zero, add_zero]

theorem even_covariant_derivative_ghost_bracket
    (L : SourceGradedLie G) (d : SourceGradedLieDerivative L false)
    (c : G) (hc : L.parity c = -c) :
    d.d (L.bracket c c) = (2 : ℝ) • L.bracket (d.d c) c := by
  have hc' : L.parity c = realKoszulSign true • c := by simpa [realKoszulSign] using hc
  have hd := d.homogeneous c
  simp only [hc, map_neg, realKoszulSign, Bool.false_eq_true, ite_false, one_smul] at hd
  have hs := L.skew true true c (d.d c) hc'
    (by simpa [realKoszulSign] using hd.symm)
  rw [d.leibniz true c c hc', hs]
  simp only [Bool.false_and, Bool.true_and, realKoszulSign, Bool.false_eq_true,
    ite_false, ite_true, neg_neg, one_smul, two_smul]

theorem graded_lie_connection_jacobi
    (L : SourceGradedLie G) (A c : G) (hA : L.parity A = A) (hc : L.parity c = -c) :
    L.bracket A (L.bracket c c) = (2 : ℝ) • L.bracket (L.bracket A c) c := by
  have hA' : L.parity A = realKoszulSign false • A := by simpa [realKoszulSign] using hA
  have hc' : L.parity c = realKoszulSign true • c := by simpa [realKoszulSign] using hc
  have hac := L.bracket_parity false true A c hA' hc'
  have hs := L.skew true true c (L.bracket A c) hc'
    (by simpa [realKoszulSign] using hac)
  rw [L.jacobi false true A c c hA' hc', hs]
  simp only [Bool.false_and, Bool.true_and, realKoszulSign, Bool.false_eq_true,
    ite_false, ite_true, neg_neg, one_smul, two_smul]

/-- The covariant derivative is expanded from the actual connection and
spacetime derivative.  Its BRST variation is computed by Leibniz. -/
theorem graded_lie_connection_nilpotence
    (L : SourceGradedLie G) (s : SourceGradedLieDerivative L true)
    (d : SourceGradedLieDerivative L false) (g : ℝ) (A c : G)
    (hA : L.parity A = A) (hc : L.parity c = -c)
    (hsc : s.d c = -(g / 2) • L.bracket c c)
    (hsA : s.d A = d.d c + g • L.bracket A c)
    (hsd : s.d (d.d c) = d.d (s.d c)) :
    s.d (s.d A) = 0 := by
  have hA' : L.parity A = realKoszulSign false • A := by simpa [realKoszulSign] using hA
  rw [hsA, map_add, map_smul, hsd, hsc, map_smul,
    even_covariant_derivative_ghost_bracket L d c hc,
    s.leibniz false A c hA', hsA, hsc]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Bool.true_and, realKoszulSign, Bool.false_eq_true, ite_false, one_smul]
  rw [graded_lie_connection_jacobi L A c hA hc]
  module

/-- The exact displayed covariant cancellation, independent of a choice of
matrix representation for the colour Lie algebra. -/
theorem graded_lie_covariant_nilpotence_display
    (L : SourceGradedLie G) (D : SourceGradedLieDerivative L false)
    (g : ℝ) (c : G) (hc : L.parity c = -c) :
    D.d (-(g / 2) • L.bracket c c) + g • L.bracket (D.d c) c = 0 := by
  rw [map_smul, even_covariant_derivative_ghost_bracket L D c hc]
  module

/-- The usual graded representation identity supplies the matter version;
the matter carrier can be any real vector space. -/
theorem graded_lie_matter_nilpotence
    {M : Type*} [AddCommGroup M] [Module ℝ M]
    (L : SourceGradedLie G) (sG : G →ₗ[ℝ] G) (sM : M →ₗ[ℝ] M)
    (act : G →ₗ[ℝ] M →ₗ[ℝ] M)
    (hrepresentation : ∀ p q x y ψ,
      L.parity x = realKoszulSign p • x → L.parity y = realKoszulSign q • y →
      act (L.bracket x y) ψ = act x (act y ψ) -
        realKoszulSign (p && q) • act y (act x ψ))
    (hvariation : ∀ p x ψ, L.parity x = realKoszulSign p • x →
      sM (act x ψ) = act (sG x) ψ + realKoszulSign p • act x (sM ψ))
    (g : ℝ) (c : G) (ψ : M) (hc : L.parity c = -c)
    (hsc : sG c = -(g / 2) • L.bracket c c)
    (hsψ : sM ψ = -g • act c ψ) : sM (sM ψ) = 0 := by
  have hc' : L.parity c = realKoszulSign true • c := by simpa [realKoszulSign] using hc
  have hr := hrepresentation true true c c ψ hc' hc'
  rw [hsψ, map_smul, hvariation true c ψ hc', hsc, hsψ]
  simp only [map_smul, LinearMap.smul_apply, realKoszulSign, ite_true, neg_one_smul]
  rw [hr]
  simp only [Bool.true_and, realKoszulSign, ite_true, neg_one_smul, sub_neg_eq_add]
  module

end UV
