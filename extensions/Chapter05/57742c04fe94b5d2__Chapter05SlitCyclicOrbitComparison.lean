import CannasHarness.Chapter05CyclicArcRealParameters

/-! Compare the true image of the last edge and the first edge
in a cyclic Jordan orbit, using only their common straight slit.
The actual paths are compared relative to both endpoints, not
replaced by an assumed homeomorphism of a Jordan disk. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
namespace CannasHarness.Ch05SlitCyclicOrbitComparison
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle
  Ch05OrderedChordAngle Ch05LiteralSlitPolar Ch05NativeSlitPathHomotopy Ch05SlitOppositeChordBalance
  Ch05SimpleLoopCircleEmbedding Ch05CyclicArcRealParameters

def slitLoop {b : VectorPlane} (P : Path east b) (T : Path b west) (E : Path west east) :
    C(TurnCircle,VectorPlane) := circleOfSimpleLoop ((P.trans T).trans E)

def terminalImagePath (g : VectorPlane ≃ₜ VectorPlane) {b : VectorPlane}
    (hgW : g west = east) (hgE : g east = b) (E : Path west east) : Path east b :=
  (E.map g.continuous).cast hgW.symm hgE.symm

theorem terminalImagePath_apply (g : VectorPlane ≃ₜ VectorPlane) {b : VectorPlane}
    (hgW : g west = east) (hgE : g east = b) (E : Path west east) (t : I) :
    terminalImagePath g hgW hgE E t = g (E t) := rfl

theorem prefix_image_has_actual_order {b : VectorPlane}
    (P : Path east b) (T : Path b west) (E : Path west east)
    (g : VectorPlane ≃ₜ VectorPlane) (hgW : g west = east) (hgE : g east = b)
    (hP : Injective (P.trans T)) (hT : Injective (T.trans E))
    (hR : g '' range (P.trans T) = range (T.trans E)) :
    ∃ ρ : I ≃ₜ I, StrictMono ρ ∧ ρ 0 = 0 ∧ ρ 1 = 1 ∧
      ∀ t, g ((P.trans T) (ρ t)) = (T.trans E) t := by
  let S : Path b east := ((P.trans T).map g.continuous).cast hgE.symm hgW.symm
  have hS : Injective S := g.injective.comp hP
  have hSR : range S = range (T.trans E) := by
    change range ((g : VectorPlane → VectorPlane) ∘ (P.trans T)) = _
    rw [range_comp]
    exact hR
  obtain ⟨ρ,hm,h0,h1,hρ⟩ := ordered_path_reparametrization_to_same_range S (T.trans E) hS hT hSR
  exact ⟨ρ,hm,h0,h1,hρ⟩

theorem tail_join_exterior {b : VectorPlane} (R : Path east b) (T : Path b west)
    (hR : ∀ t,t ≠ 0 → R t ∉ axisSlit) (hT : ∀ t,t ≠ 1 → T t ∉ axisSlit) :
    ∀ t,t ≠ 0 → t ≠ 1 → (R.trans T) t ∉ axisSlit := by
  intro t h0 h1
  rcases time_has_a_half t with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · rw [path_trans_firstHalf]
    exact hR u (fun e => h0 (e ▸ firstHalfTime_zero))
  · rw [path_trans_secondHalf]
    exact hT u (fun e => h1 (e ▸ secondHalfTime_one))

theorem exterior_prefix_ne_zero {b : VectorPlane} (R : Path east b)
    (hR : ∀ t,t ≠ 0 → R t ∉ axisSlit) (t : I) : R t ≠ 0 := by
  intro h
  by_cases ht : t=0
  · subst t
    rw [R.source] at h
    have e := congrArg slitRadius h
    rw [east_radius] at e
    simp [slitRadius] at e
  · exact hR t ht (h ▸ zero_in_axisSlit)

theorem exterior_tail_ne_zero {b : VectorPlane} (T : Path b west)
    (hT : ∀ t,t ≠ 1 → T t ∉ axisSlit) (t : I) : T t ≠ 0 := by
  intro h
  by_cases ht : t=1
  · subst t
    rw [T.target] at h
    have e := congrArg slitRadius h
    rw [west_radius] at e
    simp [slitRadius] at e
  · exact hT t ht (h ▸ zero_in_axisSlit)

/-- The actual last-edge image and the actual first edge have a
relative homotopy avoiding the last edge, except for their common
start tip. The order inputs on the two simple arcs are derived, not
supplied as equality of winding numbers. -/
theorem cyclic_terminal_image_homotopic_to_first_outside_slit {b : VectorPlane}
    (P : Path east b) (T : Path b west) (E : Path west east)
    (g : VectorPlane ≃ₜ VectorPlane) (hgW : g west = east) (hgE : g east = b)
    (H : I → VectorPlane ≃ₜ VectorPlane)
    (hH : Continuous (fun p : I × VectorPlane => H p.1 p.2))
    (hH0 : ∀ x,H 0 x=x) (hH1 : ∀ x,H 1 x=g x)
    (hJ : Injective (slitLoop P T E))
    (hP : ∀ t,t ≠ 0 → P t ∉ axisSlit)
    (hT : ∀ t,t ≠ 1 → T t ∉ axisSlit)
    (hE : ∀ t,E t ∈ axisSlit)
    (hQ : ∀ t,t ≠ 0 → terminalImagePath g hgW hgE E t ∉ axisSlit)
    (ρ : I ≃ₜ I) (hρm : StrictMono ρ) (hρ0 : ρ 0=0) (hρ1 : ρ 1=1)
    (hρ : ∀ t,g ((P.trans T) (ρ t)) = (T.trans E) t) :
    ∃ F : C(I × I,VectorPlane),
      (∀ w t : I, F (w,t) = east ∨ F (w,t) ∉ axisSlit) ∧
      (∀ t : I, F (0,t) = g (E t)) ∧ (∀ t : I, F (1,t) = P t) ∧
      (∀ w : I, F (w,0) = east) ∧ (∀ w : I, F (w,1) = b) := by
  let J := slitLoop P T E
  let Q := terminalImagePath g hgW hgE E
  let l : C(I,ℝ) := ⟨fun t => (secondHalfTime t : ℝ),continuous_subtype_val.comp continuous_secondHalfTime⟩
  let r : C(I,ℝ) := ⟨fun t => 1+(firstHalfTime t : ℝ),
    continuous_const.add (continuous_subtype_val.comp continuous_firstHalfTime)⟩
  let l' : C(I,ℝ) := ⟨fun t => (firstHalfTime (ρ (secondHalfTime t)) : ℝ),
    continuous_subtype_val.comp (continuous_firstHalfTime.comp (ρ.continuous.comp continuous_secondHalfTime))⟩
  let mx : ℝ := l' 0
  let R' : Path (1/2:ℝ) (mx + 1) :=
    (straightRealPath (1/2) 1).trans
      {toFun := fun t => 1+(firstHalfTime (ρ (firstHalfTime t)) : ℝ)
       continuous_toFun := continuous_const.add
        (continuous_subtype_val.comp (continuous_firstHalfTime.comp
          (ρ.continuous.comp continuous_firstHalfTime)))
       source' := by rw [firstHalfTime_zero,hρ0,firstHalfTime_zero];exact add_zero (1:ℝ)
       target' := by
         change 1+(firstHalfTime (ρ (firstHalfTime 1)) : ℝ) =
            (firstHalfTime (ρ (secondHalfTime 0)) : ℝ)+1
         rw [halves_match];ring}
  let r' := R'.toContinuousMap
  have hm : StrictMono l' :=
    fun s t hst => firstHalfTime_strictMono (hρm (secondHalfTime_strictMono hst))
  have hmx : 0 < mx := by
    change (0:ℝ) < (ρ (secondHalfTime 0) : ℝ)/2
    have h : (0:I) < secondHalfTime 0 := by change (0:ℝ)<(1+0)/2;norm_num
    have hh := hρm h
    rw [hρ0] at hh
    exact half_pos hh
  have hL1 : l' 1 = 1/2 := by
    change (firstHalfTime (ρ (secondHalfTime 1)) : ℝ)=1/2
    rw [secondHalfTime_one,hρ1]
    rfl
  have hr1 (u : I) : r' (firstHalfTime u) = (secondHalfTime u : ℝ) := by
    change R' (firstHalfTime u) = _
    rw [show R' (firstHalfTime u) = straightRealPath (1/2) 1 u from path_trans_firstHalf _ _ u,
      straightRealPath_val]
    change (1/2:ℝ)+(1-1/2)*(u:ℝ)=(1+(u:ℝ))/2
    ring
  have hr2 (u : I) : r' (secondHalfTime u) = 1+(firstHalfTime (ρ (firstHalfTime u)) : ℝ) :=
    path_trans_secondHalf _ _ u
  have hGap (t : I) : 0 < r t - l t ∧ r t - l t < 1 := by
    change 0 < 1+(t:ℝ)/2-(1+(t:ℝ))/2 ∧ 1+(t:ℝ)/2-(1+(t:ℝ))/2 < 1
    constructor <;> linarith
  have hGap' (t : I) : 0 < r' t - l' t ∧ r' t - l' t < 1 := by
    have htl : l' t ≤ 1/2 := (hm.monotone (unitInterval.le_one t)).trans_eq hL1
    have htr : mx ≤ l' t := hm.monotone (unitInterval.nonneg t)
    rcases time_has_a_half t with ⟨u,hu⟩ | ⟨u,hu⟩
    · have h : t ≠ 1 := by
        intro ht
        have hh : (1:ℝ) = (u:ℝ)/2 := congrArg Subtype.val (ht.symm.trans hu)
        linarith [u.2.2]
      have hh := hm (lt_of_le_of_ne (unitInterval.le_one t) h)
      rw [hL1] at hh
      rw [hu,hr1]
      rw [hu] at hh htr
      change 0 < (1+(u:ℝ))/2-l' (firstHalfTime u) ∧
        (1+(u:ℝ))/2-l' (firstHalfTime u) < 1
      constructor <;> linarith [u.2.1,u.2.2]
    · have h : (0:I) < t := by
        rw [hu]
        change (0:ℝ)<(1+(u:ℝ))/2
        linarith [u.2.1]
      have hlt : mx < l' t := hm h
      have hrb : (firstHalfTime (ρ (firstHalfTime u)) : ℝ) ≤ mx := by
        change (firstHalfTime (ρ (firstHalfTime u)) : ℝ) ≤
          (firstHalfTime (ρ (secondHalfTime 0)) : ℝ)
        have he : firstHalfTime u ≤ secondHalfTime 0 := by
          change (u:ℝ)/2 ≤ (1+0)/2
          linarith [u.2.2]
        exact firstHalfTime_strictMono.monotone (hρm.monotone he)
      have hnon : 0 ≤ (firstHalfTime (ρ (firstHalfTime u)) : ℝ) :=
        (firstHalfTime (ρ (firstHalfTime u))).2.1
      rw [hu,hr2]
      rw [hu] at htl hlt
      constructor <;> linarith
  have hJE (t : I) : J (l t : TurnCircle) = E t := loop_circle_on_three_terminal P T E t
  have hJS (t : I) : J (r t : TurnCircle) = (P.trans T) t := by
    change J ((1+(t:ℝ)/2 : ℝ) : TurnCircle) = _
    rw [add_comm,period_one_points]
    exact loop_circle_on_three_prefix P T E t
  have hJE' (t : I) : g (J (l' t : TurnCircle)) = E t := by
    change g (J ((((ρ (secondHalfTime t) : I) : ℝ)/2 : ℝ) : TurnCircle)) = E t
    rw [show J ((((ρ (secondHalfTime t) : I) : ℝ)/2 : ℝ) : TurnCircle) =
      (P.trans T) (ρ (secondHalfTime t)) from loop_circle_on_three_prefix P T E _,
      hρ,path_trans_secondHalf]
  have hJS' (t : I) : g (J (r' t : TurnCircle)) = (Q.trans T) t := by
    rcases time_has_a_half t with ⟨u,rfl⟩ | ⟨u,rfl⟩
    · rw [hr1,path_trans_firstHalf]
      exact congrArg g (loop_circle_on_three_terminal P T E u)
    · rw [hr2,add_comm,period_one_points,path_trans_secondHalf]
      change g (J ((((ρ (firstHalfTime u) : I) : ℝ)/2 : ℝ) : TurnCircle)) = T u
      rw [show J ((((ρ (firstHalfTime u) : I) : ℝ)/2 : ℝ) : TurnCircle) =
        (P.trans T) (ρ (firstHalfTime u)) from loop_circle_on_three_prefix P T E _,
        hρ,path_trans_firstHalf]
  have h₁ : l 1 = r 0 := by change (1+(1:ℝ))/2=1+0/2;ring
  have h₂ : r 1 = l 0+1 := by change 1+(1:ℝ)/2=(1+0)/2+1;ring
  have h₃ : l' 1 = r' 0 := hL1.trans R'.source.symm
  have h₄ : r' 1 = l' 0+1 := R'.target
  let hST := tail_join_exterior P T hP hT
  let hQT := tail_join_exterior Q T hQ hT
  have hBalance := common_slit_order_implies_equal_exterior_angle J hJ g H hH hH0 hH1 E
    (P.trans T) (Q.trans T) hE hST hQT l r l' r' hGap hGap' h₁ h₂ h₃ h₄ hJE hJS hJE' hJS'
  rw [angularVariation_position_trans P T (exterior_prefix_ne_zero P hP) (exterior_tail_ne_zero T hT),
    angularVariation_position_trans Q T (exterior_prefix_ne_zero Q hQ) (exterior_tail_ne_zero T hT)] at hBalance
  have hv := add_right_cancel hBalance
  have hb : b ∉ axisSlit := by
    have he := hP 1 one_ne_zero
    rwa [P.target] at he
  exact angular_variation_equal_gives_slit_relative_homotopy Q P east_radius hb hQ hP hv.symm

#print axioms prefix_image_has_actual_order
#print axioms cyclic_terminal_image_homotopic_to_first_outside_slit
end CannasHarness.Ch05SlitCyclicOrbitComparison
