import UV.RestShellWardVertex
import UV.LorentzCurrentTrace

/-! Physical spinor matrix elements and the two characters of the same
vectorial displacement on the fixed carrier. The energy sign of the
spinor and the choice of sector/evolution are independent. -/
noncomputable section
namespace UV.RestShell
open UV.SectorPlane UV.Carrier Matrix Filter
open scoped Matrix Topology ComplexConjugate

def components (p : Momentum) : Fin 4 → ℝ := Fin.cases p.1 (fun j => p.2 j)
def physicalSlash (p : Momentum) := minkowskiSlash (components p)

private theorem components_add (k p : Momentum) :
    components (k+p)=components k + components p := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  rfl

private theorem components_sub (k p : Momentum) :
    components (k-p)=components k - components p := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  rfl

private theorem physicalSlash_add (k p : Momentum) : physicalSlash (k+p)=physicalSlash k+physicalSlash p := by
  simp only [physicalSlash,components_add,minkowskiSlash,Pi.add_apply,Complex.ofReal_add,
    mul_add,add_smul,Finset.sum_add_distrib]

private theorem physicalSlash_sub (k p : Momentum) : physicalSlash (k-p)=physicalSlash k-physicalSlash p := by
  simp only [physicalSlash,components_sub,minkowskiSlash,Pi.sub_apply,Complex.ofReal_sub,
    mul_sub,sub_smul,Finset.sum_sub_distrib]

abbrev Spinor := Fin 4 → ℂ

/-- With l the outgoing Dirac covector, the free Dirac equations imply
conservation both for elastic scattering and for a particle-antiparticle pair. -/
theorem spinor_ward (m : ℝ) (k p Q : Momentum) (l r : Spinor)
    (hl : l ᵥ* physicalSlash k=(m : ℂ) • l)
    (route : (Q=k-p ∧ physicalSlash p *ᵥ r=(m : ℂ) • r) ∨
      (Q=k+p ∧ physicalSlash p *ᵥ r=-(m : ℂ) • r)) :
    l ⬝ᵥ (physicalSlash Q *ᵥ r)=0 := by
  have left : l ⬝ᵥ (physicalSlash k *ᵥ r)=(m:ℂ)*(l ⬝ᵥ r) := by
    rw [dotProduct_mulVec,hl,smul_dotProduct,smul_eq_mul]
  rcases route with ⟨rfl,hr⟩ | ⟨rfl,hr⟩
  · rw [physicalSlash_sub,sub_mulVec,dotProduct_sub,left,hr,dotProduct_smul,smul_eq_mul,sub_self]
  · rw [physicalSlash_add,add_mulVec,dotProduct_add,left,hr,dotProduct_smul,smul_eq_mul,neg_mul,add_neg_cancel]

/-- The longitudinal matrix drops out on the physical spinors even when
the coefficient of that matrix is nonzero. The remaining vertex is the
marked Dirac current, with no Pauli term. -/
theorem on_shell_vertex (L : ℝ) {m : ℝ} (hm : 0<m) (k p Q : Momentum) (l r : Spinor)
    (hl : l ᵥ* physicalSlash k=(m : ℂ) • l)
    (route : (Q=k-p ∧ physicalSlash p *ᵥ r=(m : ℂ) • r) ∨
      (Q=k+p ∧ physicalSlash p *ᵥ r=-(m : ℂ) • r))
    (ray : dot Q Q≤0 ∨ 4*m^2≤dot Q Q) (b : ℂ) (i : Fin 4) :
    let Z : ℂ := virtuality m (-dot Q Q)
    l ⬝ᵥ ((minkowskiGamma i + wardQuotient L Z • (Z • minkowskiGamma i -
      b • physicalSlash Q)) *ᵥ r) =
      (chargedFactor L m (dot Q Q/(4*m^2)) : ℂ) * (l ⬝ᵥ (minkowskiGamma i *ᵥ r)) := by
  intro Z
  simp only [add_mulVec,sub_mulVec,smul_mulVec,dotProduct_add,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,spinor_ward m k p Q l r hl route,mul_zero,sub_zero]
  rw [←five_coordinate_continuation L hm (dot Q Q) ray]
  change _=squaredMark L Z*_
  rw [←mul_assoc,mul_comm (wardQuotient L Z),(wardQuotient_spec L Z).2]; ring

/-- Directly from positive-energy massive external legs and the
appropriate free spinor equations, including both physical thresholds. -/
theorem massive_spinor_readout (L : ℝ) {m : ℝ} (hm : 0<m) (k p Q : Momentum) (l r : Spinor)
    (hk : dot k k=m^2) (hp : dot p p=m^2) (htk : 0<k.1) (htp : 0<p.1)
    (hl : l ᵥ* physicalSlash k=(m : ℂ) • l)
    (route : (Q=k-p ∧ physicalSlash p *ᵥ r=(m : ℂ) • r) ∨
      (Q=k+p ∧ physicalSlash p *ᵥ r=-(m : ℂ) • r)) (b : ℂ) (i : Fin 4) :
    let Z : ℂ := virtuality m (-dot Q Q)
    l ⬝ᵥ ((minkowskiGamma i + wardQuotient L Z • (Z • minkowskiGamma i -
      b • physicalSlash Q)) *ᵥ r) =
      (chargedFactor L m (dot Q Q/(4*m^2)) : ℂ) * (l ⬝ᵥ (minkowskiGamma i *ᵥ r)) := by
  apply on_shell_vertex L hm k p Q l r hl route
  have shells := massive_routing p k hm hp hk htp htk
  rcases route with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact Or.inl shells.1.1
  · exact Or.inr shells.2.1

/-- The complex Euclidean mark evaluated at the continued invariant. -/
def continued (L m : ℝ) (z : ℂ) := squaredMark L (z+z^2/(4*(m:ℂ)^2))

theorem continued_entire (L m : ℝ) : Differentiable ℂ (continued L m) :=
  (squaredMark_entire L).comp (by fun_prop)

theorem continued_on_shell (L : ℝ) {m : ℝ} (hm : 0<m) (S : ℝ)
    (hS : S≤0 ∨ 4*m^2≤S) : continued L m (-S)=chargedFactor L m (S/(4*m^2)) := by
  simpa [continued,virtuality] using five_coordinate_continuation L hm S hS

/-- Evaluation at the two characters of the original vectorial pole.
Both converge to the real physical mark along every positive-height net. -/
theorem directed_shell_limit {E ι : Type*} [NormedAddCommGroup E] (diamond : Plane E)
    (ε : Evolution) (L : ℝ) {m : ℝ} (hm : 0<m) (S : ℝ) (hS : S≤0 ∨ 4*m^2≤S)
    {l : Filter ι} (height : ι → Height) (hlim : Tendsto (fun i => (height i : ℝ)) l (𝓝 0)) :
    let z := fun i => quotientCharacterEquiv (diamond.poleDenominator ε (height i) S)
    Tendsto (fun i => continued L m (-(z i).1)) l (𝓝 (chargedFactor L m (S/(4*m^2)) : ℂ)) ∧
    Tendsto (fun i => continued L m (-(z i).2)) l (𝓝 (chargedFactor L m (S/(4*m^2)) : ℂ)) := by
  intro z
  have c : Continuous (fun h : ℝ => (S:ℂ)+Complex.I*((diamond.eta ε*h:ℝ):ℂ)) := by fun_prop
  have first : Tendsto (fun i => (z i).1) l (𝓝 (S:ℂ)) := by
    simpa [z,Plane.poleDenominator,directed,Function.comp_def] using (c.tendsto 0).comp hlim
  have second : Tendsto (fun i => (z i).2) l (𝓝 (S:ℂ)) := by
    simpa [z,Plane.poleDenominator,directed,Function.comp_def] using
      (Complex.continuous_conj.tendsto (S:ℂ)).comp first
  rw [←continued_on_shell L hm S hS]
  exact ⟨((continued_entire L m).continuous.tendsto _).comp first.neg,
    ((continued_entire L m).continuous.tendsto _).comp second.neg⟩

end UV.RestShell
