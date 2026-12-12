import CannasHarness.Chapter05SlitOppositeChordBalance
import CannasHarness.Chapter05SimpleLoopCircleEmbedding

/-! Real parameters on the three literal joined arcs. An orientation
preserving interval reparametrization of two simple paths traversing
the same ordered arc is constructed from their compact range
homeomorphisms, instead of being an extra dynamical premise. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05CyclicArcRealParameters
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle
  Ch05OrderedChordAngle Ch05SimpleLoopCircleEmbedding

def firstHalfTime (t : I) : I :=
  ⟨(t:ℝ)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩

def secondHalfTime (t : I) : I :=
  ⟨(1+(t:ℝ))/2,by constructor <;> linarith [t.2.1,t.2.2]⟩

theorem continuous_firstHalfTime : Continuous firstHalfTime :=
  (continuous_subtype_val.div_const _).subtype_mk _

theorem continuous_secondHalfTime : Continuous secondHalfTime :=
  ((continuous_const.add continuous_subtype_val).div_const _).subtype_mk _

theorem firstHalfTime_zero : firstHalfTime 0 = 0 := by
  apply Subtype.ext
  change (0:ℝ)/2=0
  ring

theorem secondHalfTime_one : secondHalfTime 1 = 1 := by
  apply Subtype.ext
  change (1+(1:ℝ))/2=1
  ring

theorem halves_match : firstHalfTime 1 = secondHalfTime 0 := by
  apply Subtype.ext
  change (1:ℝ)/2=(1+0)/2
  ring

theorem firstHalfTime_strictMono : StrictMono firstHalfTime := by
  intro s t h
  change (s:ℝ)/2 < (t:ℝ)/2
  change (s:ℝ)<(t:ℝ) at h
  linarith

theorem secondHalfTime_strictMono : StrictMono secondHalfTime := by
  intro s t h
  change (1+(s:ℝ))/2 < (1+(t:ℝ))/2
  change (s:ℝ)<(t:ℝ) at h
  linarith

theorem path_trans_firstHalf {X : Type*} [TopologicalSpace X]
    {a b c : X} (P : Path a b) (Q : Path b c) (t : I) :
    (P.trans Q) (firstHalfTime t) = P t := by
  calc
    _ = (P.trans Q).extend (firstHalfTime t : ℝ) :=
      ((P.trans Q).extend_extends' (firstHalfTime t)).symm
    _ = P.extend (2*(firstHalfTime t : ℝ)) :=
      Path.extend_trans_of_le_half P Q (by change (t:ℝ)/2 ≤ 1/2;linarith [t.2.2])
    _ = P t := by
      rw [show 2*(firstHalfTime t : ℝ)=(t:ℝ) by change 2*((t:ℝ)/2)=(t:ℝ);ring]
      exact P.extend_extends' t

theorem path_trans_secondHalf {X : Type*} [TopologicalSpace X]
    {a b c : X} (P : Path a b) (Q : Path b c) (t : I) :
    (P.trans Q) (secondHalfTime t) = Q t := by
  calc
    _ = (P.trans Q).extend (secondHalfTime t : ℝ) :=
      ((P.trans Q).extend_extends' (secondHalfTime t)).symm
    _ = Q.extend (2*(secondHalfTime t : ℝ)-1) :=
      Path.extend_trans_of_half_le P Q (by change 1/2 ≤ (1+(t:ℝ))/2;linarith [t.2.1])
    _ = Q t := by
      rw [show 2*(secondHalfTime t : ℝ)-1=(t:ℝ) by change 2*((1+(t:ℝ))/2)-1=(t:ℝ);ring]
      exact Q.extend_extends' t

theorem time_has_a_half (t : I) :
    (∃ u : I, t = firstHalfTime u) ∨ (∃ u : I, t = secondHalfTime u) := by
  by_cases h : (t:ℝ) ≤ 1/2
  · left
    refine ⟨⟨2*(t:ℝ),by constructor <;> linarith [t.2.1]⟩,Subtype.ext ?_⟩
    change (t:ℝ)=2*(t:ℝ)/2
    ring
  · right
    refine ⟨⟨2*(t:ℝ)-1,by constructor <;> linarith [not_le.mp h,t.2.2]⟩,Subtype.ext ?_⟩
    change (t:ℝ)=(1+(2*(t:ℝ)-1))/2
    ring

def pathRangeHomeo {X : Type*} [TopologicalSpace X] [T2Space X] {a b : X}
    (P : Path a b) (hP : Injective P) : I ≃ₜ range P :=
  (Equiv.ofInjective P hP).toHomeomorphOfContinuousClosed
    (P.continuous.subtype_mk fun t => mem_range_self t)
    (P.continuous.subtype_mk (fun t => mem_range_self t)).isClosedMap

theorem pathRangeHomeo_value {X : Type*} [TopologicalSpace X] [T2Space X] {a b : X}
    (P : Path a b) (hP : Injective P) (t : I) : (pathRangeHomeo P hP t).val = P t := rfl

theorem ordered_path_reparametrization_to_same_range
    {X : Type*} [TopologicalSpace X] [T2Space X] {a b : X}
    (P Q : Path a b) (hP : Injective P) (hQ : Injective Q) (hR : range P = range Q) :
    ∃ ρ : I ≃ₜ I, StrictMono ρ ∧ ρ 0 = 0 ∧ ρ 1 = 1 ∧ ∀ t,P (ρ t) = Q t := by
  let U := pathRangeHomeo P hP
  let V := pathRangeHomeo Q hQ
  let C := Homeomorph.setCongr hR.symm
  let ρ := (V.trans C).trans U.symm
  have h (t : I) : P (ρ t) = Q t := by
    change (U (U.symm (C (V t)))).val = (V t).val
    rw [U.apply_symm_apply]
    rfl
  have h0 : ρ 0 = 0 := hP ((h 0).trans (Q.source.trans P.source.symm))
  have h1 : ρ 1 = 1 := hP ((h 1).trans (Q.target.trans P.target.symm))
  refine ⟨ρ,?_ ,h0,h1,h⟩
  exact ρ.continuous.strictMono_of_inj_boundedOrder (by
    change ρ 0 ≤ ρ 1
    rw [h0,h1]
    exact unitInterval.nonneg _) ρ.injective

def straightRealPath (a b : ℝ) : Path a b where
  toFun t := realInterpolate a b t
  continuous_toFun := continuous_realInterpolate continuous_id continuous_const continuous_const
  source' := realInterpolate_zero a b
  target' := realInterpolate_one a b

theorem straightRealPath_val (a b : ℝ) (t : I) :
    straightRealPath a b t = a + (b-a)*(t:ℝ) := by
  change realInterpolate a b t = _
  unfold realInterpolate
  ring

def chronologicalTailTime : Path (1/4:ℝ) 1 :=
  (straightRealPath (1/4) (1/2)).trans (straightRealPath (1/2) 1)

theorem chronologicalTailTime_bounds (t : I) :
    (1/4 : ℝ) ≤ chronologicalTailTime t ∧ chronologicalTailTime t ≤ 1 := by
  rcases time_has_a_half t with ⟨s,rfl⟩ | ⟨s,rfl⟩
  · change (1/4 : ℝ) ≤ ((straightRealPath (1/4) (1/2)).trans (straightRealPath (1/2) 1))
      (firstHalfTime s) ∧ _ 
    simp only [chronologicalTailTime,path_trans_firstHalf,straightRealPath_val]
    constructor <;> linarith [s.2.1,s.2.2]
  · simp only [chronologicalTailTime,path_trans_secondHalf,straightRealPath_val]
    constructor <;> linarith [s.2.1,s.2.2]

theorem loop_circle_on_three_first {X : Type*} [TopologicalSpace X] {a b c : X}
    (P : Path a b) (T : Path b c) (E : Path c a) (t : I) :
    circleOfSimpleLoop ((P.trans T).trans E) (((t:ℝ)/4 : ℝ) : TurnCircle) = P t := by
  rw [show (t:ℝ)/4 = (firstHalfTime (firstHalfTime t) : ℝ) by change (t:ℝ)/4=(t:ℝ)/2/2;ring,
    circleOfSimpleLoop_coe,path_trans_firstHalf,path_trans_firstHalf]

theorem loop_circle_on_three_middle {X : Type*} [TopologicalSpace X] {a b c : X}
    (P : Path a b) (T : Path b c) (E : Path c a) (t : I) :
    circleOfSimpleLoop ((P.trans T).trans E) ((((1+(t:ℝ))/4) : ℝ) : TurnCircle) = T t := by
  rw [show (1+(t:ℝ))/4 = (firstHalfTime (secondHalfTime t) : ℝ) by
    change (1+(t:ℝ))/4=(1+(t:ℝ))/2/2;ring,
    circleOfSimpleLoop_coe,path_trans_firstHalf,path_trans_secondHalf]

theorem loop_circle_on_three_prefix {X : Type*} [TopologicalSpace X] {a b c : X}
    (P : Path a b) (T : Path b c) (E : Path c a) (t : I) :
    circleOfSimpleLoop ((P.trans T).trans E) (((t:ℝ)/2 : ℝ) : TurnCircle) = (P.trans T) t := by
  change circleOfSimpleLoop ((P.trans T).trans E) ((firstHalfTime t : ℝ) : TurnCircle) = _
  rw [circleOfSimpleLoop_coe,path_trans_firstHalf]

theorem loop_circle_on_three_terminal {X : Type*} [TopologicalSpace X] {a b c : X}
    (P : Path a b) (T : Path b c) (E : Path c a) (t : I) :
    circleOfSimpleLoop ((P.trans T).trans E) ((((1+(t:ℝ))/2) : ℝ) : TurnCircle) = E t := by
  change circleOfSimpleLoop ((P.trans T).trans E) ((secondHalfTime t : ℝ) : TurnCircle) = _
  rw [circleOfSimpleLoop_coe,path_trans_secondHalf]

theorem loop_circle_on_three_tail {X : Type*} [TopologicalSpace X] {a b c : X}
    (P : Path a b) (T : Path b c) (E : Path c a) (t : I) :
    circleOfSimpleLoop ((P.trans T).trans E) (chronologicalTailTime t : TurnCircle) = (T.trans E) t := by
  rcases time_has_a_half t with ⟨s,rfl⟩ | ⟨s,rfl⟩
  · simp only [chronologicalTailTime,path_trans_firstHalf,straightRealPath_val]
    rw [show (1/4:ℝ)+(1/2-1/4)*(s:ℝ)=(1+(s:ℝ))/4 by ring]
    exact loop_circle_on_three_middle P T E s
  · simp only [chronologicalTailTime,path_trans_secondHalf,straightRealPath_val]
    rw [show (1/2:ℝ)+(1-1/2)*(s:ℝ)=(1+(s:ℝ))/2 by ring]
    exact loop_circle_on_three_terminal P T E s

#print axioms path_trans_secondHalf
#print axioms ordered_path_reparametrization_to_same_range
#print axioms loop_circle_on_three_tail
end CannasHarness.Ch05CyclicArcRealParameters
