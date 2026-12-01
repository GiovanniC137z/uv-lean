import UV.WilsonChargeWickProjectionMixed

/-! The square-decaying parts of marginal one-visit loops on the same
four physical lengths. -/
noncomputable section
namespace UV.WilsonCharge
open Classical MeasureTheory Finset Real Set UnitAddTorus UV.WilsonWiener UV.FurtherCurvatureShell
open scoped ENNReal Matrix.Norms.L2Operator

/-- Exact free propagator with the principal inverse removed, at one
oriented spin vertex in a marginal loop. -/
def cellRemainderVertex (m w : ℝ) (j : Fin 4) (s : Bool) (q l : TorusMode) (h : Chart) : ℂ :=
  wilsonMarkCharacter (wilsonHopSign s*l j) (h j)*
    (((((wilsonPrincipal m w q:ℂ) • (1:DiracMatrix)+wilsonFreeHop w q h)⁻¹-
       (wilsonPrincipal m w q:ℂ)⁻¹ • 1)*wilsonVisitSpin j (if s then 1 else -1) (h j) w).trace)

def cellRemainderLoops {v : ℕ} (m w : ℝ) (axis : Fin v→Fin 4) (dir : Fin v→Bool)
    (off cin k : Fin v→TorusMode) (h : Chart) : DiracMatrix :=
  (∏ a,cellRemainderVertex m w (axis a) (dir a) (k a+off a) (k a+cin a) h) • (1:DiracMatrix)

theorem physical_remainder_loop_family {P : Type} {m w : ℝ} (hm : 0<m) (hw : 0≤w) {v : ℕ}
    (axis : Fin v→Fin 4) (dir : Fin v→Bool) (off cin : P→Fin v→TorusMode) :
    LengthSpinFamilyBound (fun p => cellRemainderLoops m w axis dir (off p) (cin p)) := by
  classical
  obtain ⟨R,C,_,_,hC,free⟩ := all_mode_wiener hm hw
  obtain ⟨U,L,D,E,ru,rl,hD,_,vertex⟩ := marked_vertex_budget w
  let S := fun k (x : LengthTorus) => ((wilsonPrincipal m w k:ℂ) • (1:DiracMatrix)+extensionHop R w k x)⁻¹-
      (wilsonPrincipal m w k:ℂ)⁻¹ • 1
  let V := fun j b k => markedVertex U L w j b k (fun i : Fin 0 => i.elim0)
  have vv j b k : Represents D (V j b k) := by simpa [V] using vertex j b k (fun i : Fin 0 => i.elim0)
  let F := fun (p : P) a k x => (S (k+off p a) x*V (axis a) (dir a) (k+cin p a) x).trace
  let T := 4*(C*D)
  let b := fun p a k => T*((wilsonPrincipal m w (k+off p a))⁻¹)^2
  have rep p a k : Represents (b p a k) (fun x => F p a k x • (1:DiracMatrix)) := by
    have H := trace_spin_symbol (((free (k+off p a)).2.2).product (vv (axis a) (dir a) (k+cin p a)))
    convert H using 1
    dsimp [b,T]; ring
  let c := ENNReal.ofReal T * ENNReal.ofReal (∑' k,((wilsonPrincipal m w k)⁻¹)^2)
  have bound p a : (∑' k,ENNReal.ofReal (b p a k))≤c := by
    simp_rw [b,ENNReal.ofReal_mul (by dsimp [T]; positivity : 0≤T)]
    rw [ENNReal.tsum_mul_left]
    apply mul_le_mul_left'
    have shift : (∑' k,ENNReal.ofReal (((wilsonPrincipal m w (k+off p a))⁻¹)^2))=∑' k,ENNReal.ofReal (((wilsonPrincipal m w k)⁻¹)^2) :=
      (Equiv.addRight (off p a)).tsum_eq (fun k : TorusMode => ENNReal.ofReal (((wilsonPrincipal m w k)⁻¹)^2))
    rw [shift,ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (principal_square_summable m w)]
  refine ⟨c^v,ENNReal.pow_lt_top (by dsimp [c]; finiteness),fun p => ?_⟩
  refine ⟨fun k x => (∏ a,F p a (k a) x) • (1:DiracMatrix),fun k => ∏ a,b p a (k a),
    fun k => scalar_word _ _ (fun a => rep p a (k a)),?_,?_⟩
  · have nb a k := (norm_nonneg _).trans ((rep p a k).bound 0)
    simp_rw [ENNReal.ofReal_prod_of_nonneg (fun a _ => nb a _)]
    rw [wilson_independent_sums (fun a k => ENNReal.ofReal (b p a k))]
    exact (prod_le_prod' (s:=univ) (fun a _ => bound p a)).trans_eq (by simp)
  · intro k h box
    apply congrArg (fun z : ℂ => z • (1:DiracMatrix))
    apply prod_congr rfl; intro a _
    dsimp only [F,S,V,cellRemainderVertex]
    have inv := (free (k a+off p a)).1 h box
    dsimp only at inv
    rw [inv,marked_vertex_on_box ru rl _ _ _ _ _ h (box _)]
    simp only [pow_zero,one_mul,Finset.univ_eq_empty,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
    cases dir a <;> simp [wilsonHopSign]


/-- The unsubtracted single-visit traces expand into precisely the
principal and square-decaying contributions, including each signed
incoming character and the scalar spin trace `-2*w`. -/
theorem full_single_visit_splits {v : ℕ} (m w : ℝ) (axis : Fin v→Fin 4) (dir : Fin v→Bool)
    (mom cin : Fin v→TorusMode) (h : Chart) :
    let phase := fun a => wilsonMarkCharacter (wilsonHopSign (dir a)*(cin a (axis a))) (h (axis a))
    let S := fun a => ((wilsonPrincipal m w (mom a):ℂ) • (1:DiracMatrix)+wilsonFreeHop w (mom a) h)⁻¹
    let spin := fun a => wilsonVisitSpin (axis a) (if dir a then 1 else -1) (h (axis a)) w
    (∏ a,phase a*(S a*spin a).trace) = ∑ T : Finset (Fin v),
      (∏ a∈T,phase a*((wilsonPrincipal m w (mom a):ℂ)⁻¹*(-2*(w:ℂ))))*
        ∏ a∈Tᶜ,cellRemainderVertex m w (axis a) (dir a) (mom a) (cin a) h := by
  classical
  intro phase S spin
  let f := fun a => phase a*((wilsonPrincipal m w (mom a):ℂ)⁻¹*(-2*(w:ℂ)))
  let g := fun a => cellRemainderVertex m w (axis a) (dir a) (mom a) (cin a) h
  have per a : phase a*(S a*spin a).trace=f a+g a := by
    change _=f a + phase a*((S a-(wilsonPrincipal m w (mom a):ℂ)⁻¹ • 1)*spin a).trace
    simp only [f,sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,
      spin,wilson_visit_spin_trace]
    ring
  calc
    _ = ∏ a,(f a+g a) := prod_congr rfl (fun a _ => per a)
    _ = _ := Fintype.prod_add f g

/-- Insert closed long loops and subtracted single-visit loops together
with any charge-summable physical spin family. -/
theorem long_remainder_spectator_family {P K : Type} {m w : ℝ} (hm : 0<m) (hw : 0≤w) {u v : ℕ}
    (n : Fin u→ℕ) (axis : (a : Fin u)→Fin (n a+2)→Fin 4) (dir : (a : Fin u)→Fin (n a+2)→Bool)
    (off cin : P→(a : Fin u)→Fin (n a+2)→TorusMode)
    (axisR : Fin v→Fin 4) (dirR : Fin v→Bool) (offR cinR : P→Fin v→TorusMode)
    {openSpin : P→K→Chart→DiracMatrix} (hop : LengthSpinFamilyBound openSpin) :
    LengthSpinFamilyBound (fun p (k : ((Fin u→TorusMode)×(Fin v→TorusMode))×K) h =>
      (cellSpinTraces m w n axis dir (off p) (cin p) k.1.1 h*
        cellRemainderLoops m w axisR dirR (offR p) (cinR p) k.1.2 h)*openSpin p k.2 h) :=
  ((physical_long_loop_family hm hw n axis dir off cin).mul
    (physical_remainder_loop_family hm hw axisR dirR offR cinR)).mul hop

end UV.WilsonCharge
