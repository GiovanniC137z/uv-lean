import UV.WilsonChargeWickProjectionFamilies
import UV.WilsonWienerChargedLines
import UV.WilsonChargeOpenJetsFree

/-! Uniform length Fourier budget for an arbitrary routed open spinor chain
between square-summable charged packets. -/
noncomputable section
namespace UV.WilsonCharge
open Classical MeasureTheory Finset Real Set UnitAddTorus UV.WilsonWiener UV.FurtherCurvatureShell
open scoped ENNReal ComplexConjugate Matrix.Norms.L2Operator

/-- Two external spin indices and one independent charged momentum. -/
abbrev OpenRoute := (Fin 4×Fin 4)×TorusMode

private def packetAmplitude (n : ℕ) (u v : ChargedSpace) (left right : TorusMode) (k : OpenRoute) : ℂ :=
  (-1:ℂ)^n*conj (u (k.1.1,k.2+left))*v (k.1.2,k.2+right)

private theorem entry_symbol {B : ℝ} {F : Symbol} (H : Represents B F) (i j : Fin 4) :
    Represents B (fun x => (F x i j) • (1:DiracMatrix)) := by
  obtain ⟨a,ha,hb,read⟩ := H
  let c := fun k => (a k i j) • (1:DiracMatrix)
  have cost (k) : ‖c k‖≤‖a k‖ := by simpa [c] using wilson_matrix_entry_le_opnorm (a k) i j
  have sc := ha.of_nonneg_of_le (fun k => norm_nonneg (c k)) cost
  refine ⟨c,sc,(sc.tsum_le_tsum cost ha).trans hb,fun x => ?_⟩
  let L := (Matrix.entryLinearMap ℂ ℂ i j : DiracMatrix→ₗ[ℂ]ℂ).toContinuousLinearMap
  have sx : Summable (fun k => mFourier k x • a k) :=
    Summable.of_norm (by simpa only [norm_smul,norm_character,one_mul] using ha)
  have word := (L.hasSum sx.hasSum).smul_const (1:DiracMatrix)
  simpa only [L,ContinuousLinearMap.coe_coe,LinearMap.coe_toContinuousLinearMap',Matrix.entryLinearMap_apply,
    Matrix.smul_apply,smul_eq_mul,mul_smul,read x,c] using word.tsum_eq

private theorem shifted_packet_sq (v : ChargedSpace) (i : Fin 4) (a : TorusMode) :
    (∑' k,ENNReal.ofReal (‖v (i,k+a)‖^2))≤ENNReal.ofReal (‖v‖^2) := by
  have hs : Summable (fun q : FourierSpinSlot => ‖v q‖^2) := by
    simpa using (lp.hasSum_norm (p:=2) (by norm_num) v).summable
  have shift : (∑' k,ENNReal.ofReal (‖v (i,k+a)‖^2))=∑' k,ENNReal.ofReal (‖v (i,k)‖^2) :=
    (Equiv.addRight a).tsum_eq (fun k => ENNReal.ofReal (‖v (i,k)‖^2))
  rw [shift,←ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hs.prod_factor i)]
  apply ENNReal.ofReal_le_ofReal
  have all := hs.prod
  apply (all.le_tsum i (fun j _ => tsum_nonneg fun _ => sq_nonneg _)).trans_eq
  rw [←hs.tsum_prod]
  simpa using (lp.hasSum_norm (p:=2) (by norm_num) v).tsum_eq

private theorem packet_cost (n : ℕ) (u v : ChargedSpace) (left right : TorusMode) :
    (∑' k : OpenRoute,ENNReal.ofReal ‖packetAmplitude n u v left right k‖)≤
      ∑ _ : Fin 4×Fin 4, (ENNReal.ofReal (‖u‖^2)+ENNReal.ofReal (‖v‖^2)) := by
  rw [ENNReal.tsum_prod',tsum_fintype]
  apply sum_le_sum
  intro s _
  have point (k : TorusMode) : ENNReal.ofReal ‖packetAmplitude n u v left right (s,k)‖≤
      ENNReal.ofReal (‖u (s.1,k+left)‖^2)+ENNReal.ofReal (‖v (s.2,k+right)‖^2) := by
    rw [←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simp only [packetAmplitude,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_conj]
    nlinarith only [sq_nonneg (‖u (s.1,k+left)‖-‖v (s.2,k+right)‖),sq_nonneg ‖u (s.1,k+left)‖,sq_nonneg ‖v (s.2,k+right)‖]
  apply (ENNReal.tsum_le_tsum point).trans
  rw [ENNReal.tsum_add]
  exact add_le_add (shifted_packet_sq u s.1 left) (shifted_packet_sq v s.2 right)

/-- One open chain on the actual length cell. Every visited spin block
contains its orientation and incoming translation. The two packet modes and
the terminal free propagator retain their routed charged momenta. -/
def cellOpenChain {n : ℕ} (m w : ℝ) (u v : ChargedSpace) (axis : Fin n→Fin 4) (dir : Fin n→Bool)
    (off cin : Fin n→TorusMode) (left right : TorusMode) (k : OpenRoute) (h : Chart) : DiracMatrix :=
  let S (a : TorusMode) := ((wilsonPrincipal m w a:ℂ) • (1:DiracMatrix)+wilsonFreeHop w a h)⁻¹
  let visit := fun j => wilsonMarkCharacter (wilsonHopSign (dir j)*((k.2+cin j) (axis j))) (h (axis j)) •
    (S (k.2+off j)*wilsonVisitSpin (axis j) (if dir j then 1 else -1) (h (axis j)) w)
  (packetAmplitude n u v left right k*((List.ofFn visit).prod*S (k.2+right)) k.1.1 k.1.2) • (1:DiracMatrix)

/-- The common length Fourier multiplier for a routed physical open line,
including the empty word, has a budget uniform in every external routing.
Its internal spin indices are matrix-contracted in visit order. Its two
external spin indices and overall charged momentum are absolutely summed. -/
theorem open_chain_length_family {P : Type} {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    {n : ℕ} (u v : ChargedSpace) (axis : Fin n→Fin 4) (dir : Fin n→Bool)
    (off cin : P→Fin n→TorusMode) (left right : P→TorusMode) :
    LengthSpinFamilyBound (fun p k h => cellOpenChain m w u v axis dir (off p) (cin p) (left p) (right p) k h) := by
  obtain ⟨R,C,_,_,hc,free⟩ := all_mode_wiener hm hw
  obtain ⟨U,L,D,E,ru,rl,hD,_,vertex⟩ := marked_vertex_budget w
  let S := fun k (x : LengthTorus) => ((wilsonPrincipal m w k:ℂ) • (1:DiracMatrix)+extensionHop R w k x)⁻¹
  let V := fun j o k => markedVertex U L w j o k (fun i : Fin 0 => i.elim0)
  have hv j o k : Represents D (V j o k) := by simpa [V] using vertex j o k (fun i : Fin 0 => i.elim0)
  let M := C/(m+4*w)
  have hm0 : 0<m+4*w := by linarith
  have mp : 0≤M := div_nonneg hc.le hm0.le
  have hs (k) : Represents M (S k) := by
    apply (free k).2.1.weaken
    apply div_le_div_of_nonneg_left hc.le hm0
    have base : 1≤(1+∑ j,(k j:ℝ)^2)^2 := one_le_pow₀ (le_add_of_nonneg_right (sum_nonneg (fun j _ => sq_nonneg _)))
    simpa only [wilsonPrincipal,mul_one] using mul_le_mul_of_nonneg_left base hm0.le
  let T := (M*D)^n*M
  have hT : 0≤T := mul_nonneg (pow_nonneg (mul_nonneg mp hD) _) mp
  let cap := ∑ _ : Fin 4×Fin 4, (ENNReal.ofReal (‖u‖^2)+ENNReal.ofReal (‖v‖^2))
  have cf : cap<⊤ := ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩)
  refine ⟨cap*ENNReal.ofReal T,ENNReal.mul_lt_top cf ENNReal.ofReal_lt_top,fun p => ?_⟩
  let W := fun (k : OpenRoute) (x : LengthTorus) =>
    (List.ofFn (fun j => S (k.2+off p j) x*V (axis j) (dir j) (k.2+cin p j) x)).prod*S (k.2+right p) x
  have word (k) : Represents T (W k) := by
    have t := (ordered_word _ _ fun j : Fin n => (hs (k.2+off p j)).product (hv (axis j) (dir j) (k.2+cin p j))).product (hs (k.2+right p))
    simpa only [prod_const,card_univ,Fintype.card_fin] using t
  let c := packetAmplitude n u v (left p) (right p)
  refine ⟨fun k x => c k • ((W k x k.1.1 k.1.2) • (1:DiracMatrix)),fun k => ‖c k‖*T,
    fun k => (entry_symbol (word k) _ _).scale _,?_,?_⟩
  · simp_rw [ENNReal.ofReal_mul (norm_nonneg _)]
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_right' (packet_cost n u v (left p) (right p)) _
  · intro k h box
    have visit (j : Fin n) : S (k.2+off p j) (lengthPoint h)*
      V (axis j) (dir j) (k.2+cin p j) (lengthPoint h)=
      wilsonMarkCharacter (wilsonHopSign (dir j)*((k.2+cin p j) (axis j))) (h (axis j)) •
        (((wilsonPrincipal m w (k.2+off p j):ℂ) • (1:DiracMatrix)+wilsonFreeHop w (k.2+off p j) h)⁻¹*
          wilsonVisitSpin (axis j) (if dir j then 1 else -1) (h (axis j)) w) := by
      rw [show S _ (lengthPoint h)=_ from (free _).1 h box]
      dsimp only [V]
      rw [marked_vertex_on_box ru rl _ _ _ _ _ h (box _)]
      simp only [pow_zero,one_mul,Finset.univ_eq_empty,Matrix.mul_smul]
      cases dir j <;> simp [wilsonHopSign]
    have endpt : S (k.2+right p) (lengthPoint h)=_ := (free _).1 h box
    simp only [cellOpenChain,W,visit,endpt,c,smul_smul]

end UV.WilsonCharge
