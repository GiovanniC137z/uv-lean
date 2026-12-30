import UV.VariationFinishBRST

/-! Kinetic one-photon insertion on a common operator core.  The
matrix element is evaluated between arbitrary free momentum labels.
No finite momentum truncation or differentiability of the unbounded
operator in operator norm is needed for this coefficient identity. -/
noncomputable section
namespace UV.KineticInsertion
open UV.VariationFinish
variable {R : Type*} [Ring R]

/-- A is the signed smeared connection, so its first-order insertion
is ae times the readout and the incident polarization component.
The left and right evaluation rules are free momentum eigenvalue
equations at the zero field. Taking the three basis polarizations
recovers the vector vertex. -/
theorem linear (d : CoreVariation R) (el : R →+ ℂ)
    (K Z : R) (P A : Fin 3 → R) (p k : Fin 3 → ℝ) (ε : Fin 3 → ℂ)
    (a e h : ℂ) (E E' : ℝ) (hp : 0 < E) (hp' : 0 < E')
    (hs : K*K = (∑ j, (P j - A j)*(P j - A j)) + Z)
    (hz : d.d Z = 0) (hf : ∀ j, d.d (P j) = 0)
    (hA : ∀ j, el (d.d (A j)) = a*e*h*ε j)
    (hl : ∀ X, el (K*X) = E'*el X) (hr : ∀ X, el (X*K) = el X*E)
    (hlp : ∀ j X, el ((P j - A j)*X) = ((p+k) j:ℂ)*el X)
    (hrp : ∀ j X, el (X*(P j - A j)) = el X*p j) :
    el (d.d K) = -a*e*h*(∑ j, (((p+k) j:ℂ)+p j)*ε j) / ((E':ℂ)+E) := by
  have he := congrArg el (square_on_core d d K _ Z hs hz).1
  simp only [map_add,hl,hr,map_sum,d.product,map_sub,hf,zero_sub,hlp,hrp,map_neg,hA] at he
  have hn : (E':ℂ)+E ≠ 0 := by exact_mod_cast (add_pos hp' hp).ne'
  rw [eq_div_iff hn,mul_add,mul_comm _ (E':ℂ),he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros j _
  ring

end UV.KineticInsertion
