import UV.WilsonPhotonBoundaryWick
import UV.WilsonChargeWickProjectionRouting
import UV.WilsonChargeBoundaryHopProjection

/-! Fourier projection of paired visited and boundary photons at the
actual charged vertices of the fixed sector-plane torus. -/
noncomputable section
namespace UV.WilsonCharge
open Classical MeasureTheory Finset UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open UV.ContinueCurvatureModes (torusCharacter_add torusCharacter_neg)
open scoped ComplexConjugate RealInnerProductSpace

/-- Amplitude of the positive momentum of a real boundary probe
contracted into one signed charged hop; the conjugate branch carries
the opposite momentum. -/
def externalVisitAmplitude (g : WilsonGeometry) (p : TorusMode) (u j : Fin 4) (c : ℂ) (b : Bool) : ℂ :=
  conj c * wilsonSegmentMark (p j) (if b then (g.2 j:ℝ) else -(g.2 j:ℝ)) *
    ((wilsonBoundaryTransfer g.1 (modeEnergy p)*
       wilsonTransverseEntry (osAxis u) (osAxis j) (wilsonIntegerMomentum p)/(2*modeEnergy p):ℝ):ℂ)

private theorem opposite_transverse (p : TorusMode) (u j : Fin 4) :
    wilsonTransverseEntry (osAxis u) (osAxis j) (wilsonIntegerMomentum (-p))=
      wilsonTransverseEntry (osAxis u) (osAxis j) (wilsonIntegerMomentum p) := by
  have neg : wilsonIntegerMomentum (-p) = -wilsonIntegerMomentum p := by
    ext a
    change ((-p a:ℤ):ℝ) = -(p a:ℝ)
    push_cast; rfl
  have span : (ℝ ∙ (-wilsonIntegerMomentum p))=ℝ ∙ wilsonIntegerMomentum p := by
    apply le_antisymm <;> rw [Submodule.span_singleton_le_iff_mem]
    · exact (ℝ ∙ wilsonIntegerMomentum p).neg_mem (Submodule.mem_span_singleton_self _)
    · simpa only [neg_neg] using (ℝ ∙ (-wilsonIntegerMomentum p)).neg_mem (Submodule.mem_span_singleton_self _)
  simp only [wilsonTransverseEntry,neg,span]

private theorem opposite_segment (q : ℤ) (a : ℝ) : wilsonSegmentMark (-q) a=conj (wilsonSegmentMark q a) := by
  by_cases zero : q=0
  · simp [zero,wilson_segment_zero]
  rw [wilson_segment_formula zero,wilson_segment_formula (neg_ne_zero.mpr zero)]
  simp [←Complex.exp_conj]

private theorem external_opposite (g : WilsonGeometry) (p : TorusMode) (u j : Fin 4) (c : ℂ) (b : Bool) :
    externalVisitAmplitude g (-p) u j (conj c) b = conj (externalVisitAmplitude g p u j c b) := by
  simp only [externalVisitAmplitude,mode_energy_neg,opposite_transverse,Pi.neg_apply,opposite_segment,map_mul,Complex.conj_ofReal]

private theorem boundary_mode_read (g : WilsonGeometry) (p : TorusMode) (u j : Fin 4) (c : ℂ) (b : Bool) (x : Torus) :
    portSign b*boundaryVisitMode g p u c (j,b,x)=(externalVisitAmplitude g p u j c b*torusCharacter p x).re := by
  let t := orientedPortSlot g (j,b,x)
  have seg : (portSign b:ℂ)*segmentCharacter p j t.2.2.1 t.2.2.2=
      torusCharacter p x*wilsonSegmentMark (p j) (if b then (g.2 j:ℝ) else -(g.2 j:ℝ)) := by
    cases b
    · simpa [t,orientedPortSlot,preparedSlot,portSign] using (segment_character_reverse p j (g.2 j) x).symm
    · simp [t,orientedPortSlot,preparedSlot,portSign,segmentCharacter]
  dsimp only [boundaryVisitMode]
  rw [←Complex.re_ofReal_mul]
  apply congrArg Complex.re
  let D : ℂ := ((wilsonBoundaryTransfer g.1 (modeEnergy p)*wilsonTransverseEntry (osAxis u) (osAxis j) (wilsonIntegerMomentum p)/(2*modeEnergy p):ℝ):ℂ)
  change (portSign b:ℂ)*(conj c*segmentCharacter p j t.2.2.1 t.2.2.2*D)=
    (conj c*wilsonSegmentMark (p j) (if b then (g.2 j:ℝ) else -(g.2 j:ℝ))*D)*torusCharacter p x
  linear_combination (norm := ring) conj c*D*seg

def hermitianChoice (e : Bool) (c : ℂ) := if e then c else conj c

/-- Exactly two branches for a real boundary probe. The two real parts
in the Gaussian covariance restore the conjugate pair, with no extra
factor of a half. The sign of the hop is included in its segment. -/
theorem boundary_visit_branches (g : WilsonGeometry) (t : FourierBoundaryPort) (j : Fin 4) (b : Bool) (x : Torus) :
    (jointPortCovariance g (.inr t) (.inl (j,b,x)):ℂ)=
      ∑ e : Bool,hermitianChoice e (externalVisitAmplitude g t.1 t.2.1 j t.2.2 b)*
        torusCharacter (wickSignedMode e t.1) x := by
  rw [joint_mixed_covariance,mul_add,boundary_mode_read,boundary_mode_read,external_opposite,
    torusCharacter_neg,←map_mul,Complex.conj_re]
  simp only [Complex.ofReal_add,Complex.re_eq_add_conj,Fintype.sum_bool,hermitianChoice,wickSignedMode,
    Bool.false_eq_true,if_false,if_true,torusCharacter_neg,map_mul]
  ring

theorem joint_port_covariance_symmetric (g : WilsonGeometry) (u v : BoundaryIntervalPort) :
    jointPortCovariance g u v=jointPortCovariance g v u := by
  unfold jointPortCovariance
  rw [real_inner_comm]
  ring

private theorem single_boundary_symbol (p q : TorusMode) (u j : Fin 4) (a b : ℂ) :
    inner ℝ (singleBoundary p u a) (singleBoundary q j b)=
      if p=q then (conj a*b*((wilsonTransverseEntry (osAxis u) (osAxis j) (wilsonIntegerMomentum p)/
        (2*modeEnergy p):ℝ):ℂ)).re else 0 := by
  by_cases h : p=q
  · subst q; simp only [if_true,single_boundary_gram]
  · rw [if_neg h,single_boundary_orthogonal p q h]

/-- Fourier symbol of an edge with both endpoints on the boundary, including
both real-probe branches and the unit-polarization transverse projector. -/
theorem boundary_boundary_branches (g : WilsonGeometry) (u v : FourierBoundaryPort) :
    jointPortCovariance g (.inr u) (.inr v)=
      ∑ e : Bool,∑ f : Bool,
        let p := wickSignedMode e u.1
        if p=wickSignedMode f v.1 then
          (conj (hermitianChoice e u.2.2)*hermitianChoice f v.2.2*
            ((wilsonTransverseEntry (osAxis u.2.1) (osAxis v.2.1) (wilsonIntegerMomentum p)/(2*modeEnergy p):ℝ):ℂ)).re
        else 0 := by
  rw [joint_boundary_covariance]
  simp only [boundaryFourierTest,inner_add_left,inner_add_right,single_boundary_symbol,
    Fintype.sum_bool,wickSignedMode,hermitianChoice,Bool.false_eq_true,if_true,if_false]
  abel

/-- Orthogonality follows from the signed four-momenta themselves,
even when two distinct pairs of opposite modes have the same energy. -/
theorem boundary_boundary_off_support (g : WilsonGeometry) (u v : FourierBoundaryPort)
    (h : u.1.val≠v.1.val) (hn : u.1.val≠-v.1.val) : jointPortCovariance g (.inr u) (.inr v)=0 := by
  rw [boundary_boundary_branches]
  apply sum_eq_zero
  intro e _
  apply sum_eq_zero
  intro f _
  apply if_neg
  cases e <;> cases f <;> simp [wickSignedMode,h,hn,neg_eq_iff_eq_neg]

/-- Net transferred momentum from the boundary photons terminating at
vertex `v`. Multiplicity is retained when probes share a vertex. -/
def injectedMomentum {V B : Type*} [Fintype B] [DecidableEq V]
    (owner : B→V) (p : B→TorusMode) (v : V) : TorusMode := ∑ a∈univ.filter (fun a => owner a=v),p a

private theorem sum_chars {I : Type*} (t : Finset I) (m : I→TorusMode) (x : Torus) :
    torusCharacter (∑ a∈t,m a) x=∏ a∈t,torusCharacter (m a) x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h := torusCharacter_add (0:TorusMode) 0 x
    simp only [zero_add] at h
    have hn : torusCharacter 0 x≠0 := norm_ne_zero_iff.mp (by rw [torusCharacter_point_norm]; norm_num)
    simpa using (mul_eq_left₀ hn).mp (by simpa only [mul_comm] using h.symm)
  | insert a t h ih => rw [sum_insert h,prod_insert h,torusCharacter_add,ih]

private theorem with_injections {V B : Type*} [Fintype V] [Fintype B] [DecidableEq V]
    (k l : V→TorusMode) (owner : B→V) (m : B→TorusMode) (x : V→Torus) :
    chargedProjection k l x*(∏ a,torusCharacter (m a) (x (owner a)))=
      chargedProjection k (fun v => l v+injectedMomentum owner m v) x := by
  classical
  have grp : (∏ a,torusCharacter (m a) (x (owner a)))=
      ∏ v,torusCharacter (injectedMomentum owner m v) (x v) := by
    simp only [injectedMomentum,sum_chars]
    rw [←prod_fiberwise univ owner (fun a => torusCharacter (m a) (x (owner a)))]
    apply prod_congr rfl; intro v _
    apply prod_congr rfl; intro a ha
    rw [(mem_filter.mp ha).2]
  simp only [grp,chargedProjection,←prod_mul_distrib,←torusCharacter_neg,←torusCharacter_add]
  apply prod_congr rfl; intro v _
  apply congrArg (fun q => torusCharacter q (x v))
  abel



private theorem port_mode_continuous {V : Type*} (g : WilsonGeometry) (a b : V) (i j : Fin 4)
    (r s : Bool) (p : TorusMode) :
    Continuous (fun x : V→Torus => intervalPairMode g (i,r,x a) (j,s,x b) p) := by
  simp_rw [interval_pair_mode_symbol]
  by_cases z : p=0
  · simp only [if_pos z]; exact continuous_const
  simp only [if_neg z]
  have χ : Continuous (fun y : Torus => torusCharacter p y) := (torusCharacter p).continuous
  cases r <;> cases s <;> simp only [orientedPortSlot,preparedSlot,segmentCharacter,Bool.false_eq_true,if_true,if_false] <;> fun_prop

/-- Projection of all three edge families of a fixed Wick pairing. The
visited internal edges carry independent momenta; each mixed edge injects
one of the two Hermitian modes of its nonzero boundary probe. Distinct
mixed edges may share a visit or the same probe. Boundary-boundary pairs
carry the exact Gram factor and no charged transfer. -/
theorem boundary_wick_projection {V B T : Type} [Fintype V] [Fintype B] [Fintype T] [DecidableEq V]
    {p : ℕ} (g : WilsonGeometry) (k l : V→TorusMode)
    (owner : Fin p→V) (axis : Fin p→Fin 4) (dir : Fin p→Bool) (P : List (Fin p×Fin p))
    (q : Fin P.length→TorusMode) (target : B→V) (extAxis : B→Fin 4) (extDir : B→Bool)
    (ext : B→FourierBoundaryPort) (vacL vacR : T→FourierBoundaryPort) :
    let innerRow := fun x : V→Torus => intervalPairRows g (fun i => (axis i,dir i,x (owner i))) P q
    let mixedRow := fun x : V→Torus => ∏ a,jointPortCovariance g (.inr (ext a)) (.inl (extAxis a,extDir a,x (target a)))
    let vacuum := ∏ a,jointPortCovariance g (.inr (vacL a)) (.inr (vacR a))
    let boundaryGram := ∏ a,inner ℝ (boundaryFourierTest (vacL a).1 (vacL a).2.1 (vacL a).2.2)
      (boundaryFourierTest (vacR a).1 (vacR a).2.1 (vacR a).2.2)
    let extMode := fun (s : B→Bool) a => wickSignedMode (s a) (ext a).1
    let extCoeff := fun (s : B→Bool) => ∏ a,hermitianChoice (s a)
      (externalVisitAmplitude g (ext a).1 (ext a).2.1 (extAxis a) (ext a).2.2 (extDir a))
    let src := fun i => owner (P.get i).1
    let dst := fun i => owner (P.get i).2
    let coeff := fun i => pairAmplitude g (axis (P.get i).1) (axis (P.get i).2)
      (dir (P.get i).1) (dir (P.get i).2) (q i)
    (∫ x,chargedProjection k l x*((innerRow x*mixedRow x*vacuum:ℝ):ℂ)
      ∂Measure.pi fun _ : V => normalizedTorusVolume)=
      (boundaryGram:ℂ)*∑ s : B→Bool,extCoeff s*∑ e : Fin P.length→Bool,
        if ∀ v,k v-l v=edgeFlow src dst (fun i => wickSignedMode (e i) (q i)) v+injectedMomentum target (extMode s) v
        then ∏ i,wickSignedAmplitude (e i) (coeff i) else 0 := by
  classical
  intro innerRow mixedRow vacuum boundaryGram extMode extCoeff src dst coeff
  let M := Measure.pi fun _ : V => normalizedTorusVolume
  let incoming := fun s v => l v+injectedMomentum target (extMode s) v
  let F := fun s (x : V→Torus) => extCoeff s*(chargedProjection k (incoming s) x*(innerRow x:ℂ))
  have vac : vacuum=boundaryGram := prod_congr rfl (fun i _ => joint_boundary_covariance g (vacL i) (vacR i))
  have mixed x : (mixedRow x:ℂ)=∑ s : B→Bool,extCoeff s*∏ a,torusCharacter (extMode s a) (x (target a)) := by
    simp only [mixedRow,Complex.ofReal_prod,boundary_visit_branches,Fintype.prod_sum,prod_mul_distrib,extCoeff,extMode]
  have point x : chargedProjection k l x*((innerRow x*mixedRow x*vacuum:ℝ):ℂ)=(boundaryGram:ℂ)*∑ s,F s x := by
    simp only [vac,Complex.ofReal_mul,mixed,mul_sum,sum_mul]
    apply sum_congr rfl; intro s _
    have read := with_injections k l target (extMode s) x
    dsimp [F,incoming]
    rw [←read]
    ring
  have cr : Continuous (fun x => (innerRow x:ℂ)) := by
    apply Complex.continuous_ofReal.comp
    exact continuous_finset_prod _ (fun a _ => port_mode_continuous g _ _ _ _ _ _ _)
  have cf s : Continuous (F s) := by
    dsimp only [F,chargedProjection]
    fun_prop
  have ig s : Integrable (F s) M := (BoundedContinuousFunction.mkOfCompact ⟨_,cf s⟩).integrable _
  simp_rw [point]
  rw [integral_const_mul,integral_finset_sum _ (fun s _ => ig s)]
  apply congrArg ((boundaryGram:ℂ)*·)
  apply sum_congr rfl; intro s _
  change (∫ x,extCoeff s*(chargedProjection k (incoming s) x*(innerRow x:ℂ)) ∂M)=_
  rw [integral_const_mul]
  apply congrArg (extCoeff s*·)
  have proj := wick_pair_projection g k (incoming s) owner axis dir P q
  change (∫ x,chargedProjection k (incoming s) x*(innerRow x:ℂ) ∂M)=_ at proj
  apply proj.trans
  apply sum_congr rfl; intro e _
  have matching (v) : k v-incoming s v=edgeFlow src dst (fun i => wickSignedMode (e i) (q i)) v ↔
      k v-l v=edgeFlow src dst (fun i => wickSignedMode (e i) (q i)) v+injectedMomentum target (extMode s) v := by
    dsimp [incoming]; rw [←sub_sub,sub_eq_iff_eq_add]
  change (if ∀ v,k v-incoming s v=edgeFlow src dst (fun i => wickSignedMode (e i) (q i)) v
    then ∏ i,wickSignedAmplitude (e i) (coeff i) else 0)=_
  simp only [matching]


/-- Preserve the order and multiplicity of the visited, mixed, and pure
boundary edges of a positional Gaussian pairing. A reversed mixed edge
is recorded with the boundary port first. -/
structure PortPairFamilies (I : Type*) where
  visits : List (I×I)
  mixed : List (FourierBoundaryPort×I)
  boundary : List (FourierBoundaryPort×FourierBoundaryPort)

def splitPortPairs {I J : Type*} (tag : J→I⊕FourierBoundaryPort) : List (J×J)→PortPairFamilies I
  | [] => ⟨[],[],[]⟩
  | (u,v)::P =>
    let tail := splitPortPairs tag P
    match tag u,tag v with
    | .inl i,.inl j => {tail with visits := (i,j)::tail.visits}
    | .inl i,.inr t | .inr t,.inl i => {tail with mixed := (t,i)::tail.mixed}
    | .inr a,.inr b => {tail with boundary := (a,b)::tail.boundary}

def prepareTaggedPort {I : Type*} (visit : I→IntervalPort) : I⊕FourierBoundaryPort→BoundaryIntervalPort
  | .inl i => .inl (visit i)
  | .inr t => .inr t

private theorem classify_pairs {I J : Type*} (g : WilsonGeometry) (tag : J→I⊕FourierBoundaryPort)
    (visit : I→IntervalPort) (P : List (J×J)) :
    let Q := splitPortPairs tag P
    CurvatureWick.matchingWeight (fun i j => jointPortCovariance g (prepareTaggedPort visit (tag i))
        (prepareTaggedPort visit (tag j))) P=
      CurvatureWick.matchingWeight (fun i j => jointPortCovariance g (.inl (visit i)) (.inl (visit j))) Q.visits*
      (Q.mixed.map fun e => jointPortCovariance g (.inr e.1) (.inl (visit e.2))).prod*
      (Q.boundary.map fun e => jointPortCovariance g (.inr e.1) (.inr e.2)).prod := by
  induction P with
  | nil => simp [splitPortPairs,CurvatureWick.matchingWeight]
  | cons e P ih =>
    rcases e with ⟨i,j⟩
    simp only [CurvatureWick.matchingWeight] at ih ⊢
    simp only [List.map_cons,List.prod_cons,ih]
    cases hi : tag i <;> cases hj : tag j <;> simp only [splitPortPairs,hi,hj,prepareTaggedPort,
      List.map_cons,List.prod_cons] <;> try ac_rfl
    rw [joint_port_covariance_symmetric g (.inl _) (.inr _)]
    ac_rfl

private theorem list_map_product {A : Type*} (l : List A) (f : A→ℝ) : (l.map f).prod=∏ i : Fin l.length,f (l.get i) := by
  conv_lhs => rw [←List.ofFn_get l,List.map_ofFn,List.prod_ofFn]
  rfl

/-- Evaluate the actual matching weight produced by the joint Gaussian
Wick law, with the original positional list as input. Every visited pair
has its independent summation index, each mixed pair has its fixed
boundary momentum and each boundary-boundary pair its exact Gram. -/
theorem classified_wick_matching {I J : Type*} (g : WilsonGeometry) (tag : J→I⊕FourierBoundaryPort)
    (visit : I→IntervalPort) (P : List (J×J)) :
    let Q := splitPortPairs tag P
    CurvatureWick.matchingWeight (fun i j => jointPortCovariance g (prepareTaggedPort visit (tag i))
        (prepareTaggedPort visit (tag j))) P=
      (∑' q,intervalPairRows g visit Q.visits q)*
      (∏ a : Fin Q.mixed.length,jointPortCovariance g (.inr (Q.mixed.get a).1) (.inl (visit (Q.mixed.get a).2)))*
      (∏ a : Fin Q.boundary.length,inner ℝ (boundaryFourierTest (Q.boundary.get a).1.1 (Q.boundary.get a).1.2.1 (Q.boundary.get a).1.2.2)
        (boundaryFourierTest (Q.boundary.get a).2.1 (Q.boundary.get a).2.2.1 (Q.boundary.get a).2.2.2)) := by
  intro Q
  have pair (i j) : jointPortCovariance g (.inl (visit i)) (.inl (visit j))=∑' p,intervalPairMode g (visit i) (visit j) p :=
    (joint_interval_covariance g _ _).tsum_eq.symm
  rw [classify_pairs g tag visit P]
  change CurvatureWick.matchingWeight _ Q.visits *_*_=_
  simp only [pair,joint_boundary_covariance,list_map_product,(interval_pairing_absolute g visit Q.visits).2.2]
  rfl


private theorem torus_mode_exchange {V : Type} [Fintype V] {p : ℕ}
    (g : WilsonGeometry) (owner : Fin p→V) (axis : Fin p→Fin 4) (dir : Fin p→Bool) (P : List (Fin p×Fin p))
    (B : (V→Torus)→ℂ) (hb : Continuous B) :
    let row := fun q (x : V→Torus) => intervalPairRows g (fun i => (axis i,dir i,x (owner i))) P q
    let M := Measure.pi fun _ : V => normalizedTorusVolume
    Integrable (fun x => B x*((∑' q,row q x:ℝ):ℂ)) M ∧
    (∫ x,B x*((∑' q,row q x:ℝ):ℂ) ∂M)=∑' q,∫ x,B x*(row q x:ℂ) ∂M := by
  classical
  intro row M
  have cr q : Continuous (row q) := continuous_finset_prod _ (fun _ _ => port_mode_continuous g _ _ _ _ _ _ _)
  have cm q : Measurable (fun x => B x*(row q x:ℂ)) := hb.measurable.mul (Complex.measurable_ofReal.comp (cr q).measurable)
  let b := BoundedContinuousFunction.mkOfCompact ⟨B,hb⟩
  have maj (x : V→Torus) : (∑' q,‖B x*(row q x:ℂ)‖ₑ) ≤ ENNReal.ofReal ‖b‖*ENNReal.ofReal ((intervalVarianceCap g.1)^P.length) := by
    have H := interval_pairing_absolute g (fun i => (axis i,dir i,x (owner i))) P
    simp_rw [←ofReal_norm_eq_enorm,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      ENNReal.ofReal_mul (norm_nonneg (B x)),ENNReal.tsum_mul_left]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) H.1]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (b.norm_coe_le_norm x)) (ENNReal.ofReal_le_ofReal H.2.1)
  have finite : (∑' q,∫⁻ x,‖B x*(row q x:ℂ)‖ₑ ∂M)<⊤ := by
    rw [←lintegral_tsum (fun q => (cm q).enorm.aemeasurable)]
    apply (lintegral_mono maj).trans_lt
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) (measure_lt_top M _)
  simp_rw [Complex.ofReal_tsum,←tsum_mul_left]
  refine ⟨⟨?_,?_⟩,integral_tsum (fun q => (cm q).aestronglyMeasurable) finite.ne⟩
  · apply aestronglyMeasurable_of_tendsto_ae (u:=Filter.atTop) (f:=fun (t : Finset (Fin P.length→TorusMode)) x =>
        ∑ q∈t,B x*(row q x:ℂ))
    · exact fun t => (Finset.measurable_sum t (fun q _ => cm q)).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro x
      have H := interval_pairing_absolute g (fun i => (axis i,dir i,x (owner i))) P
      have hs : Summable (fun q => row q x) := (show Summable (fun q => ‖row q x‖) from H.1).of_norm
      have hc : Summable (fun q => B x*(row q x:ℂ)) := ((Complex.ofRealCLM.hasSum hs.hasSum).mul_left (B x)).summable
      exact hc.hasSum
  · exact (lintegral_mono (fun x => (enorm_tsum_le_tsum_enorm (f:=fun q => B x*(row q x:ℂ))).trans (maj x))).trans_lt (by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) (measure_lt_top M _))

/-- Momentum-conserving row for one complete positional matching, with
one free momentum per visited-visited edge. -/
def boundaryMatchingRow {V J : Type} [Fintype V] [DecidableEq V] {p : ℕ}
    (g : WilsonGeometry) (k l : V→TorusMode) (owner : Fin p→V) (axis : Fin p→Fin 4) (dir : Fin p→Bool)
    (tag : J→Fin p⊕FourierBoundaryPort) (P : List (J×J)) (q : Fin (splitPortPairs tag P).visits.length→TorusMode) : ℂ :=
  let Q := splitPortPairs tag P
  let t := fun i => (Q.mixed.get i).1
  let a := fun i => (Q.mixed.get i).2
  let gram := ∏ i : Fin Q.boundary.length,inner ℝ
    (boundaryFourierTest (Q.boundary.get i).1.1 (Q.boundary.get i).1.2.1 (Q.boundary.get i).1.2.2)
    (boundaryFourierTest (Q.boundary.get i).2.1 (Q.boundary.get i).2.2.1 (Q.boundary.get i).2.2.2)
  (gram:ℂ)*∑ s : Fin Q.mixed.length→Bool,
    (∏ i,hermitianChoice (s i) (externalVisitAmplitude g (t i).1 (t i).2.1 (axis (a i)) (t i).2.2 (dir (a i))))*
    ∑ e : Fin Q.visits.length→Bool,
      if ∀ v,k v-l v=edgeFlow (fun i => owner (Q.visits.get i).1) (fun i => owner (Q.visits.get i).2)
          (fun i => wickSignedMode (e i) (q i)) v+
        injectedMomentum (fun i => owner (a i)) (fun i => wickSignedMode (s i) (t i).1) v then
        ∏ i,wickSignedAmplitude (e i) (pairAmplitude g (axis (Q.visits.get i).1) (axis (Q.visits.get i).2)
          (dir (Q.visits.get i).1) (dir (Q.visits.get i).2) (q i))
      else 0

/-- Charged Haar integral of any positional pairing of actual boundary
observables and signed visited intervals. No list of edge types, Wick
normalization or independent momentum summability is assumed. -/
theorem charged_boundary_matching_projection {V J : Type} [Fintype V] [DecidableEq V] {p : ℕ}
    (g : WilsonGeometry) (k l : V→TorusMode) (owner : Fin p→V) (axis : Fin p→Fin 4) (dir : Fin p→Bool)
    (tag : J→Fin p⊕FourierBoundaryPort) (P : List (J×J)) :
    let visit := fun (x : V→Torus) i => (axis i,dir i,x (owner i))
    let weight := fun x => chargedProjection k l x*((CurvatureWick.matchingWeight (fun i j => jointPortCovariance g
      (prepareTaggedPort (visit x) (tag i)) (prepareTaggedPort (visit x) (tag j))) P:ℝ):ℂ)
    let M := Measure.pi fun _ : V => normalizedTorusVolume
    Integrable weight M ∧ (∫ x,weight x ∂M)=∑' q,boundaryMatchingRow g k l owner axis dir tag P q := by
  classical
  intro visit weight M
  let Q := splitPortPairs tag P
  let t := fun i => (Q.mixed.get i).1
  let a := fun i => (Q.mixed.get i).2
  let vacL := fun i => (Q.boundary.get i).1
  let vacR := fun i => (Q.boundary.get i).2
  let vac := ∏ i : Fin Q.boundary.length,jointPortCovariance g (.inr (vacL i)) (.inr (vacR i))
  let mixed := fun x => ∏ i : Fin Q.mixed.length,jointPortCovariance g (.inr (t i)) (.inl (visit x (a i)))
  let row := fun q x => intervalPairRows g (visit x) Q.visits q
  let B := fun x => chargedProjection k l x*(mixed x:ℂ)*(vac:ℂ)
  have cB : Continuous B := by
    have c (i : Fin Q.mixed.length) : Continuous (fun x => (jointPortCovariance g (.inr (t i)) (.inl (visit x (a i))):ℂ)) := by
      simp_rw [show (fun x => (jointPortCovariance g (.inr (t i)) (.inl (visit x (a i))):ℂ))=_
        from funext (fun x => boundary_visit_branches g (t i) (axis (a i)) (dir (a i)) (x (owner (a i))))]
      fun_prop
    dsimp only [B,mixed]
    simp only [Complex.ofReal_prod]
    exact ((by unfold chargedProjection; fun_prop : Continuous (chargedProjection k l)).mul
      (continuous_finset_prod _ (fun i _ => c i))).mul continuous_const
  have eq (x) : chargedProjection k l x*((CurvatureWick.matchingWeight (fun i j => jointPortCovariance g
      (prepareTaggedPort (visit x) (tag i)) (prepareTaggedPort (visit x) (tag j))) P:ℝ):ℂ)=B x*((∑' q,row q x:ℝ):ℂ) := by
    rw [classified_wick_matching]
    dsimp only [B,mixed,vac,vacL,vacR,t,a,row,Q]
    simp only [joint_boundary_covariance,Complex.ofReal_mul]
    ring
  have hw : weight=fun x => B x*((∑' q,row q x:ℝ):ℂ) := funext eq
  rw [hw]
  have modes := torus_mode_exchange g owner axis dir Q.visits B cB
  refine ⟨modes.1,modes.2.trans ?_⟩
  apply tsum_congr
  intro q
  have proj := boundary_wick_projection g k l owner axis dir Q.visits q (fun i => owner (a i))
    (fun i => axis (a i)) (fun i => dir (a i)) t vacL vacR
  calc
    _ = ∫ x,chargedProjection k l x*((row q x*mixed x*vac:ℝ):ℂ) ∂M := by
      apply integral_congr_ae
      filter_upwards with x
      change B x*(row q x:ℂ)=chargedProjection k l x*((row q x*mixed x*vac:ℝ):ℂ)
      dsimp only [B]; push_cast; ring
    _ = _ := by
      dsimp only [boundaryMatchingRow,M,row,visit,mixed,vac,vacL,vacR,t,a,Q] at proj ⊢
      convert proj using 2
      congr
      apply Subsingleton.elim


/-- Positions in the actual ordered Gaussian word: charged marks first,
then the finite list of tested boundary quadratures. -/
def projectedPortTags {p b : ℕ} (t : Fin b→FourierBoundaryPort) : Fin (p+b)→Fin p⊕FourierBoundaryPort :=
  Fin.append Sum.inl (fun i => .inr (t i))

def positionalBoundaryTransfers {V : Type} [Fintype V] [DecidableEq V] {p b : ℕ}
    (owner : Fin p→V) (axis : V→Fin 4) (dir : V→Bool) (k l : V→TorusMode)
    (t : Fin b→FourierBoundaryPort) (g : WilsonGeometry) : ℂ :=
  ((wilsonWickPartnerLists (p+b)).map (fun P =>
    ∑' q,boundaryMatchingRow g k l owner (axis ∘ owner) (dir ∘ owner) (projectedPortTags t) P q)).sum

/-- The vertex-position integral of the complete two-copy Gaussian Wick
sum. Each listed matching retains its multiplicity, both Hermitian
external transfers, and the exact charge conservation at every owner. -/
theorem positional_boundary_wick_transfers {V : Type} [Fintype V] [DecidableEq V] {p b : ℕ}
    (owner : Fin p→V) (axis : V→Fin 4) (dir : V→Bool) (k l : V→TorusMode)
    (t : Fin b→FourierBoundaryPort) (g : WilsonGeometry) :
    (∫ x,chargedProjection k l x*(positionalBoundaryWick owner axis dir t g x:ℂ)
      ∂Measure.pi fun _ : V => normalizedTorusVolume)=positionalBoundaryTransfers owner axis dir k l t g := by
  classical
  let M := Measure.pi fun _ : V => normalizedTorusVolume
  let tag := projectedPortTags (p:=p) t
  let C := fun (P : List (Fin (p+b)×Fin (p+b))) x => CurvatureWick.matchingWeight
    (fun i j => jointPortCovariance g (projectedPorts owner axis dir t x i) (projectedPorts owner axis dir t x j)) P
  let R := fun P => ∑' q,boundaryMatchingRow g k l owner (axis ∘ owner) (dir ∘ owner) tag P q
  have read x i : prepareTaggedPort (fun a => ((axis ∘ owner) a,(dir ∘ owner) a,x (owner a))) (tag i)=
      projectedPorts owner axis dir t x i := by
    refine Fin.addCases ?_ ?_ i <;> intro a
    · simp only [tag,projectedPortTags,Fin.append_left,projectedPorts,prepareTaggedPort,Function.comp_apply]
    · simp only [tag,projectedPortTags,Fin.append_right,projectedPorts,prepareTaggedPort]
  have per P : Integrable (fun x => chargedProjection k l x*(C P x:ℂ)) M ∧
      (∫ x,chargedProjection k l x*(C P x:ℂ) ∂M)=R P := by
    have h := charged_boundary_matching_projection g k l owner (axis ∘ owner) (dir ∘ owner) tag P
    simpa only [read] using h
  have cols (L : List (List (Fin (p+b)×Fin (p+b)))) :
      Integrable (fun x => chargedProjection k l x*(((L.map (fun P => C P x)).sum:ℝ):ℂ)) M ∧
      (∫ x,chargedProjection k l x*(((L.map (fun P => C P x)).sum:ℝ):ℂ) ∂M)=(L.map R).sum := by
    induction L with
    | nil => simp
    | cons P L ih =>
      simp only [List.map_cons,List.sum_cons,Complex.ofReal_add,mul_add]
      exact ⟨(per P).1.add ih.1,(integral_add (per P).1 ih.1).trans (congrArg₂ (·+·) (per P).2 ih.2)⟩
  exact (cols (wilsonWickPartnerLists (p+b))).2

/-- Summing the charged conservation laws cancels every internal edge,
including self-edges, and counts each external mixed leg exactly once. -/
theorem total_boundary_charge {V E B : Type*} [Fintype V] [Fintype E] [Fintype B] [DecidableEq V]
    (k l : V→TorusMode) (src dst : E→V) (q : E→TorusMode) (owner : B→V) (p : B→TorusMode)
    (localLaw : ∀ v,k v-l v=edgeFlow src dst q v+injectedMomentum owner p v) :
    (∑ v,k v)-(∑ v,l v)=∑ a,p a := by
  classical
  rw [←sum_sub_distrib]
  simp_rw [localLaw, sum_add_distrib, edgeFlow_total, zero_add, injectedMomentum]
  exact sum_fiberwise univ owner p

/-- If no Hermitian choice of the tested mixed photons can supply the net
charged transfer then the entire matching row vanishes for every choice
of its internal loop momenta. -/
theorem boundaryMatchingRow_eq_zero_of_transfer {V J : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (g : WilsonGeometry) (k l : V→TorusMode) (owner : Fin n→V) (axis : Fin n→Fin 4) (dir : Fin n→Bool)
    (tag : J→Fin n⊕FourierBoundaryPort) (P : List (J×J))
    (mismatch : ∀ s : Fin (splitPortPairs tag P).mixed.length→Bool,
      (∑ v,k v)-(∑ v,l v)≠∑ i,wickSignedMode (s i) ((splitPortPairs tag P).mixed.get i).1.1)
    (q : Fin (splitPortPairs tag P).visits.length→TorusMode) :
    boundaryMatchingRow g k l owner axis dir tag P q = 0 := by
  classical
  unfold boundaryMatchingRow
  dsimp only
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro s _
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro e _
  apply if_neg
  intro h
  exact mismatch s (total_boundary_charge k l _ _ _ _ _ h)

end UV.WilsonCharge
