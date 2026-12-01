import UV.WilsonPhotonAveragedWick

/-! Fourier projection of every signed interval pairing onto charged transfers
on the compact sector plane. Each visit integrates its own Haar position. -/
noncomputable section
namespace UV.WilsonCharge
open Classical MeasureTheory Finset UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open UV.ContinueCurvatureModes (torusCharacter_add torusCharacter_neg torus_character_integral)
open scoped ComplexConjugate

private abbrev M := normalizedTorusVolume
private theorem char_zero (x : Torus) : torusCharacter 0 x=1 := by
  have h := torusCharacter_add (0:TorusMode) 0 x
  simp only [zero_add] at h
  have hn : torusCharacter 0 x≠0 := norm_ne_zero_iff.mp (by rw [torusCharacter_point_norm]; norm_num)
  exact (mul_eq_left₀ hn).mp (by simpa only [mul_comm] using h.symm)

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Incoming charged momentum subtracted from outgoing momentum at every visit. -/
def chargedProjection (k l : V→TorusMode) (x : V→Torus) :=
  ∏ v,conj (torusCharacter (k v-l v) (x v))

def edgeFlow (src dst : E→V) (q : E→TorusMode) (v : V) : TorusMode :=
  ∑ e, ((if src e=v then -q e else 0)+(if dst e=v then q e else 0))

private theorem char_sum {I : Type*} [Fintype I] (q : I→TorusMode) (x : Torus) :
    torusCharacter (∑ i,q i) x=∏ i,torusCharacter (q i) x := by
  classical
  generalize (univ : Finset I)=s
  induction s using Finset.induction_on with
  | empty => simp [char_zero]
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,torusCharacter_add,ih]

private theorem edge_char (src dst : E→V) (q : E→TorusMode) (x : V→Torus) :
    (∏ e,conj (torusCharacter (q e) (x (src e)))*torusCharacter (q e) (x (dst e)))=
      ∏ v,torusCharacter (edgeFlow src dst q v) (x v) := by
  classical
  simp only [edgeFlow,char_sum,torusCharacter_add]
  rw [prod_comm]
  apply prod_congr rfl
  intro e _
  rw [prod_mul_distrib]
  have single (a : V) (m : TorusMode) : (∏ v,torusCharacter (if a=v then m else 0) (x v))=torusCharacter m (x a) := by
    rw [prod_eq_single a]
    · simp
    · intro b _ h; rw [if_neg h.symm,char_zero]
    · simp
  rw [single,single,torusCharacter_neg]

theorem charged_flow_projection (k l : V→TorusMode) (src dst : E→V) (q : E→TorusMode) :
    (∫ x,chargedProjection k l x*(∏ e,conj (torusCharacter (q e) (x (src e)))*
      torusCharacter (q e) (x (dst e))) ∂Measure.pi (fun _ => M))=
      if ∀ v,k v-l v=edgeFlow src dst q v then 1 else 0 := by
  classical
  simp_rw [edge_char src dst q,chargedProjection,←prod_mul_distrib,←torusCharacter_neg,←torusCharacter_add]
  rw [integral_fintype_prod_eq_prod (fun v x => torusCharacter (-(k v-l v)+edgeFlow src dst q v) x)]
  simp_rw [torus_character_integral]
  by_cases eq : ∀ v,k v-l v=edgeFlow src dst q v
  · simp [eq]
  · rw [if_neg eq]
    push_neg at eq
    obtain ⟨v,hv⟩ := eq
    apply prod_eq_zero (mem_univ v)
    exact if_neg (fun z => hv (neg_add_eq_zero.mp z))

private def hopLengthSigned (g : WilsonGeometry) (j : Fin 4) (b : Bool) : ℝ :=
  if b then g.2 j else -(g.2 j : ℝ)

private theorem oriented_segment (g : WilsonGeometry) (p : TorusMode) (j : Fin 4) (b : Bool) (x : Torus) :
    let s := orientedPortSlot g (j,b,x)
    (portSign b:ℂ)*segmentCharacter p j s.2.2.1 s.2.2.2=
      torusCharacter p x * wilsonSegmentMark (p j) (hopLengthSigned g j b) := by
  cases b
  · simpa [orientedPortSlot,preparedSlot,portSign,hopLengthSigned] using
      (segment_character_reverse p j (g.2 j) x).symm
  · simp [orientedPortSlot,preparedSlot,portSign,hopLengthSigned,segmentCharacter]

/-- Complex axial and transverse factor of an edge, with the spatial
characters removed. Negative orientations use the translated reverse link. -/
def pairAmplitude (g : WilsonGeometry) (j j' : Fin 4) (b b' : Bool) (p : TorusMode) : ℂ :=
  if p=0 then 0 else conj (wilsonSegmentMark (p j) (hopLengthSigned g j b))*
    wilsonVisitedMatrix g.1 p j j'*wilsonSegmentMark (p j') (hopLengthSigned g j' b')

private theorem pair_real (g : WilsonGeometry) (j j' : Fin 4) (b b' : Bool) (x x' : Torus) (p : TorusMode) :
    intervalPairMode g (j,b,x) (j',b',x') p=(pairAmplitude g j j' b b' p *
      (conj (torusCharacter p x)*torusCharacter p x')).re := by
  rw [interval_pair_mode_symbol]
  by_cases hp : p=0
  · simp [hp,pairAmplitude]
  rw [if_neg hp,pairAmplitude,if_neg hp]
  let a := orientedPortSlot g (j,b,x)
  let a' := orientedPortSlot g (j',b',x')
  change (portSign b*portSign b')*(conj (segmentCharacter p j a.2.2.1 a.2.2.2)*_*
    segmentCharacter p j' a'.2.2.1 a'.2.2.2).re=_
  rw [←Complex.re_ofReal_mul,Complex.ofReal_mul]
  apply congrArg Complex.re
  have left := congrArg (starRingEnd ℂ) (oriented_segment g p j b x)
  change conj ((portSign b:ℂ)*segmentCharacter p j a.2.2.1 a.2.2.2)=_ at left
  rw [map_mul,map_mul,Complex.conj_ofReal] at left
  have right := oriented_segment g p j' b' x'
  change (portSign b':ℂ)*segmentCharacter p j' a'.2.2.1 a'.2.2.2=_ at right
  linear_combination (norm := ring) (portSign b':ℂ)*wilsonVisitedMatrix g.1 p j j'*
    segmentCharacter p j' a'.2.2.1 a'.2.2.2*left +
    (conj (torusCharacter p x)*conj (wilsonSegmentMark (p j) (hopLengthSigned g j b)))*
    wilsonVisitedMatrix g.1 p j j'*right

def wickSignedMode (ε : Bool) (p : TorusMode) := if ε then p else -p
def wickSignedAmplitude (ε : Bool) (c : ℂ) := (if ε then c else conj c)/2

private theorem pair_sign_sum (g : WilsonGeometry) (j j' : Fin 4) (b b' : Bool) (x x' : Torus) (p : TorusMode) :
    (intervalPairMode g (j,b,x) (j',b',x') p:ℂ)=∑ ε : Bool,wickSignedAmplitude ε (pairAmplitude g j j' b b' p)*
      (conj (torusCharacter (wickSignedMode ε p) x)*torusCharacter (wickSignedMode ε p) x') := by
  rw [pair_real,Fintype.sum_bool,Complex.re_eq_add_conj]
  simp [wickSignedMode,wickSignedAmplitude,torusCharacter_neg]
  ring


/-- Projection of one labelled pairing at all charged vertex positions.
The two real Fourier quadratures give the finite choices of signs. For
each choice Haar integration enforces every local conservation equation
simultaneously, including self-edges and empty vertices. -/
theorem wick_pair_projection {p : ℕ} (g : WilsonGeometry) (k l : V→TorusMode)
    (owner : Fin p→V) (axis : Fin p→Fin 4) (dir : Fin p→Bool) (P : List (Fin p×Fin p))
    (q : Fin P.length→TorusMode) :
    let src := fun i => owner (P.get i).1
    let dst := fun i => owner (P.get i).2
    let coeff := fun i => pairAmplitude g (axis (P.get i).1) (axis (P.get i).2)
      (dir (P.get i).1) (dir (P.get i).2) (q i)
    (∫ x,chargedProjection k l x*(intervalPairRows g (fun i => (axis i,dir i,x (owner i))) P q:ℂ)
      ∂Measure.pi (fun _ => M))=
      ∑ ε : Fin P.length→Bool, if ∀ v,k v-l v=edgeFlow src dst (fun i => wickSignedMode (ε i) (q i)) v
        then ∏ i,wickSignedAmplitude (ε i) (coeff i) else 0 := by
  classical
  intro src dst coeff
  let mode := fun (ε : Fin P.length→Bool) i => wickSignedMode (ε i) (q i)
  let c := fun (ε : Fin P.length→Bool) => ∏ i,wickSignedAmplitude (ε i) (coeff i)
  let chars := fun ε (x : V→Torus) => (∏ e,conj (torusCharacter (mode ε e) (x (src e)))*
    torusCharacter (mode ε e) (x (dst e)))
  let F := fun ε x => c ε*(chargedProjection k l x*chars ε x)
  have point (x) : chargedProjection k l x*(intervalPairRows g (fun i => (axis i,dir i,x (owner i))) P q:ℂ)=
      ∑ ε,F ε x := by
    simp only [intervalPairRows,Complex.ofReal_prod,pair_sign_sum,Fintype.prod_sum,prod_mul_distrib,mul_sum]
    apply sum_congr rfl; intro ε _; dsimp only [F,c,chars,mode,coeff,src,dst]; rw [prod_mul_distrib]; ring
  have cont ε : Continuous (F ε) := by
    dsimp [F,chargedProjection,chars]
    fun_prop
  have hi ε : Integrable (F ε) (Measure.pi fun _ => M) :=
    (BoundedContinuousFunction.mkOfCompact ⟨_,cont ε⟩).integrable _
  simp_rw [point]
  rw [integral_finset_sum _ (fun ε _ => hi ε)]
  apply sum_congr rfl
  intro ε _
  change (∫ x,c ε*(chargedProjection k l x*chars ε x) ∂Measure.pi (fun _ => M))=_
  rw [integral_const_mul,charged_flow_projection k l src dst (mode ε)]
  split_ifs <;> simp [c]

/-- For a single charged hop each incident signed photon mode contributes
its actual oriented segment integral and the incoming charged translation.
Multiple marks share one vertex position. -/
theorem sampleHop_segment_projection {I : Type*} [Fintype I] (k l : TorusMode) (j : Fin 4) (a : ℝ)
    (q : I→TorusMode) :
    sampleHop k l j a (fun x => ∏ i,segmentCharacter (q i) j a x)=
      if k-l=∑ i,q i then Complex.exp ((((l j:ℝ)*a:ℝ):ℂ)*Complex.I)*
        ∏ i,wilsonSegmentMark (q i j) a else 0 := by
  classical
  simp only [sampleHop,segmentCharacter,prod_mul_distrib,←char_sum,←torusCharacter_neg,←mul_assoc,
    ←torusCharacter_add,integral_mul_const,torus_character_integral]
  simp only [neg_add_eq_zero]
  split_ifs <;> simp

end UV.WilsonCharge
