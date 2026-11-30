import UV.ThermalPairCARPairFourier
import UV.ThermalPairPhotonFourier

/-! Both orientations of the charged, even pair vertex on the physical thermal circle. -/
noncomputable section
namespace UV.ThermalPair.CARTrace
open Real Set UV.SectorPlane
open scoped ComplexConjugate NNReal

/-- The annihilation row has the reverse slot order of its adjoint. -/
def pairRow (create : Bool) (i j : PairFermionMode) : Op :=
  if create then mode true i * mode true j else mode false j * mode false i

/-- The two distinct charged species have independent thermal vacancy factors. -/
def pairKernel (β d m : ℝ) (i j : PairFermionMode) (τ : ℝ) : ℝ :=
  exp (-τ * (energy d m i + energy d m j)) /
    ((1 + exp (-β * energy d m i)) * (1 + exp (-β * energy d m j)))

private theorem four_trace {β τ d m : ℝ} (hβ : 0 < β) (hd : 0 < d) (hm : 0 < m)
    (hτ : 0 ≤ τ) (ht : τ ≤ β) (a b c e : Letter) :
    let w : List Timed := [(a,0),(b,⟨τ,hτ⟩),(c,0),(e,0)]
    splitTrace hτ ht d m (operator a * operator b) (operator c * operator e) =
      phases d m w * wickValue β d m w.length (w.map Prod.fst) := by
  intro w
  have zeroHeat : freeHeat (s := 0) le_rfl d m = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext z
    simp [boltzmann]
  have dur : (duration w : ℝ) = τ := by simp [w,duration]
  have time := dur.trans_le ht
  have lead : freeHeat (sub_nonneg.mpr time) d m = freeHeat (sub_nonneg.mpr ht) d m := by
    congr 1
    rw [dur]
  have op : operatorWord d m w =
      (operator a * operator b) * freeHeat hτ d m * (operator c * operator e) := by
    simp [operatorWord,w,zeroHeat,mul_assoc]
  have eq := ordered_word_wick hβ hd hm w time
  rw [lead,op,←mul_assoc] at eq
  exact eq

private theorem vacancy {β τ d m : ℝ} (hβ : 0 < β) (hd : 0 < d) (hm : 0 < m)
    (hτ : 0 ≤ τ) (ht : τ ≤ β) (i : PairFermionMode) :
    forwardTime β d m i i τ = ((exp (-τ*energy d m i) / (1+exp (-β*energy d m i)) : ℝ) : ℂ) := by
  rw [forwardTime,dif_pos (And.intro hτ ht),(ordered_rows hβ hd hm hτ ht i i).1]
  push_cast
  simp

private theorem forward_product {β τ d m : ℝ} (hβ : 0 < β) (hd : 0 < d) (hm : 0 < m)
    (hτ : 0 ≤ τ) (ht : τ ≤ β) (i j : PairFermionMode) :
    forwardTime β d m i i τ * forwardTime β d m j j τ = (pairKernel β d m i j τ : ℂ) := by
  rw [vacancy hβ hd hm hτ ht,vacancy hβ hd hm hτ ht,←Complex.ofReal_mul,pairKernel,
    div_mul_div_comm,←exp_add,←mul_add]

/-- A split pair trace vanishes unless the directions are opposite and both species'
labels match. The two surviving rows are related by thermal time reflection. -/
theorem pair_rows {β τ d m : ℝ} (hβ : 0 < β) (hd : 0 < d) (hm : 0 < m)
    (hτ : 0 ≤ τ) (ht : τ ≤ β) (a b : Bool) (i j k l : PairFermionMode)
    (il : i ≠ l) (jk : j ≠ k) :
    splitTrace hτ ht d m (pairRow a i j) (pairRow b k l) =
      if a ≠ b ∧ i = k ∧ j = l then (pairKernel β d m i j (if a then β-τ else τ) : ℂ)
      else 0 := by
  have h4 (w x y z : Letter) := four_trace hβ hd hm hτ ht w x y z
  cases a <;> cases b
  · change splitTrace _ _ _ _ (operator (false,j)*operator (false,i))
      (operator (false,l)*operator (false,k)) = _
    rw [h4]
    simp [phases,wickValue,partnerSum,delta]
  · by_cases hi : i = k <;> by_cases hj : j = l
    · subst k; subst l
      simpa [pairRow,forward_product hβ hd hm hτ ht] using
        forward_pair_trace hβ hd hm hτ ht i j il
    all_goals
      change splitTrace _ _ _ _ (operator (false,j)*operator (false,i))
        (operator (true,k)*operator (true,l)) = _
      rw [h4]
      simp [wickValue,partnerSum,delta,hi,hj,il,jk]
  · by_cases hi : i = k <;> by_cases hj : j = l
    · subst k; subst l
      change splitTrace _ _ _ _ (operator (true,i)*operator (true,j))
        (operator (false,j)*operator (false,i)) = _
      rw [h4]
      simp only [Bool.true_eq_false,not_false_eq_true,ne_eq,and_self,if_true]
      let E := energy d m i
      let D := energy d m j
      have thermal (x : ℝ) : ((1:ℂ) + (exp (-β*x):ℂ)⁻¹)⁻¹ =
          (exp (-β*x):ℂ)/(1+(exp (-β*x):ℂ)) := by
        have nz : (exp (-β*x):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
        have pos : (1+(exp (-β*x):ℂ)) ≠ 0 := by exact_mod_cast (add_pos zero_lt_one (exp_pos _)).ne'
        rw [inv_eq_one_div]
        field_simp [nz,pos]
        ring
      have exponential :
          exp (τ*E) * exp (τ*D) * (exp (-β*E) * exp (-β*D)) = exp (-(β-τ)*(E+D)) := by
        simp only [←exp_add]
        congr 1
        ring
      simp [phases,heatPhase,duration,wickValue,partnerSum,delta,rotation,pairKernel,il,jk,
        -Complex.ofReal_exp,div_eq_mul_inv]
      norm_num only [Int.reduceNeg,Odd.neg_one_pow (by decide : Odd 3),neg_one_mul,sub_neg_eq_add]
      simp only [neg_mul] at thermal exponential
      have ec := congrArg Complex.ofReal exponential
      simp only [Complex.ofReal_mul] at ec
      dsimp only [E,D] at ec
      rw [thermal,thermal,show τ-β= -(β-τ) by ring,neg_mul,←ec]
      ring
    all_goals
      change splitTrace _ _ _ _ (operator (true,i)*operator (true,j))
        (operator (false,l)*operator (false,k)) = _
      rw [h4]
      simp [wickValue,partnerSum,delta,hi,hj,il,jk]
  · change splitTrace _ _ _ _ (operator (true,i)*operator (true,j))
      (operator (true,k)*operator (true,l)) = _
    rw [h4]
    simp [wickValue,partnerSum,delta]

def carrierPhase (β : ℝ) (q : ℤ) (τ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2*π/β*(q:ℝ) : ℝ) : ℂ) * (τ : ℂ))

theorem carrierPhase_reflect {β : ℝ} (hβ : 0 < β) (q : ℤ) (τ : ℝ) :
    carrierPhase β q (β-τ) = carrierPhase β (-q) τ := by
  unfold carrierPhase
  have angle : Complex.I * ((2*π/β*(q:ℝ) : ℝ) : ℂ) * ((β-τ : ℝ) : ℂ) =
      Complex.I * ((2*π/β*(q:ℝ) : ℝ) : ℂ) * (β : ℂ) +
      Complex.I * ((2*π/β*((-q:ℤ):ℝ) : ℝ) : ℂ) * (τ : ℂ) := by push_cast; ring
  rw [angle,Complex.exp_add,PhotonTrace.boson_phase hβ,one_mul]

theorem reflected_integral {β : ℝ} (hβ : 0 < β) (q : ℤ) (f : ℝ → ℂ) :
    (∫ τ in (0:ℝ)..β, carrierPhase β q τ * f (β-τ)) =
      ∫ τ in (0:ℝ)..β, carrierPhase β (-q) τ * f τ := by
  have eq (τ : ℝ) : carrierPhase β q τ * f (β-τ) =
      (fun x => carrierPhase β (-q) x * f x) (β-τ) := by
    simp [carrierPhase_reflect hβ]
  simp_rw [eq]
  simpa using intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := β)
    (fun x => carrierPhase β (-q) x * f x) β

/-- The physical split trace for a sharp pair and its adjoint, oriented
by the left vertex. Values outside the ordered thermal interval are zero. -/
def pairTime (β d m : ℝ) (a : Bool) (i j : PairFermionMode) (τ : ℝ) : ℂ :=
  if h : 0 ≤ τ ∧ τ ≤ β then splitTrace h.1 h.2 d m (pairRow a i j) (pairRow (!a) i j)
  else 0

theorem pairTime_on {β τ d m : ℝ} (hβ : 0 < β) (hd : 0 < d) (hm : 0 < m)
    (hτ : 0 ≤ τ) (ht : τ ≤ β) (a : Bool) (i j : PairFermionMode) (hij : i ≠ j) :
    pairTime β d m a i j τ = (pairKernel β d m i j (if a then β-τ else τ) : ℂ) := by
  rw [pairTime,dif_pos ⟨hτ,ht⟩,pair_rows hβ hd hm hτ ht _ _ _ _ _ _ hij hij.symm]
  cases a <;> simp

/-- This term includes both heat endpoints of each charged line. It
has the normalization of Fourier coefficients in probability Haar measure. -/
def pairFrequencyTerm (β d u m : ℝ) (i j : PairFermionMode) (q n : ℤ) : ℂ :=
  conj ((β : ℂ)⁻¹ * Graph.chargedLine (2*π/β) d u m (-n,i.2)) *
    ((β : ℂ)⁻¹ * Graph.chargedLine (2*π/β) d u m (q-n,j.2))

/-- Both orders of the actual two-species trace have an absolutely
convergent two-line Matsubara sum. Thermal reflection reverses the external transfer. -/
theorem oriented_pair_fourier {β d m : ℝ} (hβ : 0 < β) (hd : 0 < d) (hm : 0 < m)
    (i j : PairFermionMode) (hij : i ≠ j) (a : Bool) (q : ℤ) (u : ℝ) :
    let C := pairFrequencyTerm β d u m i j (if a then -q else q)
    let W : ℂ := (Graph.heat d u i.2 : ℂ) * (Graph.heat d u j.2 : ℂ)
    Summable (fun n => ‖C n‖) ∧
      W * ((β : ℂ)⁻¹ * ∫ τ in (0:ℝ)..β, carrierPhase β q τ * pairTime β d m a i j τ) =
        ∑' n, C n := by
  intro C W
  have fwd (n : ℤ) := smeared_pair_trace_fourier hβ hd hm i j hij n u
  cases a
  · exact fwd q
  · refine ⟨(fwd (-q)).1,?_⟩
    have reflect (τ : ℝ) : pairTime β d m true i j τ = pairTime β d m false i j (β-τ) := by
      by_cases h : 0 ≤ τ ∧ τ ≤ β
      · have ht : 0 ≤ β-τ ∧ β-τ ≤ β := ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
        simp only [pairTime_on hβ hd hm h.1 h.2 _ i j hij,
          pairTime_on hβ hd hm ht.1 ht.2 _ i j hij,if_true,Bool.false_eq_true,if_false]
      · have ht : ¬ (0 ≤ β-τ ∧ β-τ ≤ β) := by
          intro z
          exact h ⟨by linarith [z.2],sub_nonneg.mp z.1⟩
        simp only [pairTime,dif_neg h,dif_neg ht]
    simp_rw [reflect]
    rw [reflected_integral hβ]
    exact (fwd (-q)).2

end UV.ThermalPair.CARTrace
