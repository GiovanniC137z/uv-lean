import UV.NextFWContraction
/-! Covariant positive spin sums and the two distinguishable currents. -/
noncomputable section
namespace UV.SectorPlane.Elastic
open Matrix
open scoped Matrix ComplexConjugate
local notation "γ" => minkowskiGamma
local notation "G" => lorentzMetricDiagonal
abbrev Spinor := Fin 4 → ℂ
abbrev States := Fin 2 → Spinor
def bar (u:Spinor) := star u ᵥ* γ 0
def current (u v:Spinor) (i:Fin 4) := (bar u ᵥ* γ i) ⬝ᵥ v

/-- The stipulated positive-energy completeness relation. -/
def Complete (m:ℝ) (p:P4) (U:States) :=
  ∑ h, vecMulVec (U h) (bar (U h)) = minkowskiSlash p + (m:ℂ) • 1

private theorem herm (i:Fin 4) : (γ 0 * γ i)ᴴ = γ 0 * γ i := by
  have he (j:Fin 4) : (euclideanGamma j)ᴴ=euclideanGamma j := by
    ext a b
    fin_cases a <;> fin_cases b <;> fin_cases j <;> norm_num [euclideanGamma]
  by_cases hi:i=0
  · rw [hi,minkowskiGamma_square];simp [lorentzMetricDiagonal]
  have h := (eq_neg_of_add_eq_zero_left (minkowskiGamma_anticomm hi))
  simp only [minkowskiGamma,hi,↓reduceIte,conjTranspose_mul,conjTranspose_smul,he,
    Complex.star_def,Complex.conj_I,neg_smul,neg_mul] at h ⊢
  rw [h,neg_neg]

theorem current_star (u v:Spinor) (i:Fin 4) : star (current u v i)=current v u i := by
  unfold current bar
  rw [vecMul_vecMul,vecMul_vecMul,←dotProduct_mulVec,←Matrix.star_dotProduct,
    star_mulVec,herm]

abbrev Pair := Fin 2 × Fin 2
def J (U V:States) (s:Pair) := current (U s.1) (V s.2)

theorem spin_sum {m:ℝ} {p q:P4} {U V:States} (hu:Complete m p U) (hv:Complete m q V)
    (i j:Fin 4) :
    ∑ s,J U V s i * star (J U V s j) = spinTrace m p q i j := by
  unfold Complete at hu hv
  rw [spinTrace,←hu,←hv,Fintype.sum_prod_type]
  simp only [Matrix.sum_mul,trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mul_sum,Matrix.sum_mul,trace_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold J
  rw [current_star]
  rw [vecMulVec_mul,vecMulVec_mul_vecMulVec,vecMulVec_mul,smul_vecMul,
    trace_vecMulVec,dotProduct_smul,smul_eq_mul]
  exact congrArg (_ * ·) (dotProduct_comm _ _).symm

def amp (e F t:ℝ) (U V W X:States) (a b:Pair) :=
  ((e^2*F/t:ℝ):ℂ) * ∑ i,G i*J U V a i*J W X b i

private theorem conj_metric (i:Fin 4) : star (G i) = G i := by
  simp [lorentzMetricDiagonal];split <;> simp

/-- Average over the two spins of each incoming particle and sum both
outgoing spin labels. -/
def avg (e F t:ℝ) (U V W X:States) :=
  (∑ a,∑ b,Complex.normSq (amp e F t U V W X a b))/4

theorem average_spin {m M:ℝ} {p q k l:P4} {U V W X:States}
    (hu:Complete m p U) (hv:Complete m q V) (hw:Complete M k W) (hx:Complete M l X)
    (e F t:ℝ) :
    (avg e F t U V W X:ℂ) = ((e^2*F/t:ℝ):ℂ)^2 * contract (spinTrace m p q) (spinTrace M k l) / 4 := by
  let c : ℂ := (e^2*F/t:ℝ)
  let R (a b:Pair) (i j:Fin 4) :=
    c^2*(G i*G j*(J U V a i*star (J U V a j))*(J W X b i*star (J W X b j)))
  have point (a b) : (Complex.normSq (amp e F t U V W X a b):ℂ) = ∑ i,∑ j,R a b i j := by
    rw [Complex.normSq_eq_conj_mul_self,mul_comm]
    change _ * star (amp e F t U V W X a b) = _
    have hc : star c=c := Complex.conj_ofReal _
    change (c*_)*star (c*_)=_
    rw [StarMul.star_mul,hc,star_sum]
    rw [show ∀ x y:ℂ,c*x*(y*c)=c^2*(x*y) from fun _ _=>by ring,Finset.sum_mul_sum]
    simp only [Finset.mul_sum,StarMul.star_mul,conj_metric]
    unfold R
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold avg
  rw [Complex.ofReal_div,Complex.ofReal_sum]
  norm_num only [Complex.ofReal_ofNat]
  simp_rw [Complex.ofReal_sum,point]
  have reorder : (∑ a,∑ b,∑ i,∑ j,R a b i j) = ∑ i,∑ j,∑ a,∑ b,R a b i j := by
    rw [← Fintype.sum_prod_type' (f:=fun a b=>∑ i,∑ j,R a b i j)]
    simp_rw [←Fintype.sum_prod_type' (f:=fun i j=>R _ _ i j)]
    rw [Finset.sum_comm]
    simp [Fintype.sum_prod_type]
  rw [reorder]
  congr 1
  unfold contract
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [←spin_sum hu hv,←spin_sum hw hx]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem elastic_average {m M:ℝ} {p q k l:P4} {U V W X:States}
    (hp:inv p=m^2) (hq:inv q=m^2) (hk:inv k=M^2) (hl:inv l=M^2)
    (cons:p+k=q+l) (hu:Complete m q U) (hv:Complete m p V)
    (hw:Complete M l W) (hx:Complete M k X) (e F:ℝ) :
    let t := inv (q-p)
    avg e F t U V W X = 2*e^4*F^2/t^2 * box m M (inv (p+k)) t (inv (p-l)) := by
  intro t
  apply Complex.ofReal_injective
  rw [average_spin hu hv hw hx,elastic_contraction p q k l m M hp hq hk hl cons]
  unfold t
  push_cast
  ring

theorem elastic_profile_ratio (e F t:ℝ) (U V W X:States) :
    avg e F t U V W X = F^2 * avg e 1 t U V W X := by
  have fact (a b) : amp e F t U V W X a b=(F:ℂ)*amp e 1 t U V W X a b := by
    unfold amp;push_cast;ring
  simp only [avg,fact,map_mul,Complex.normSq_ofReal,←Finset.mul_sum]
  ring

end UV.SectorPlane.Elastic
