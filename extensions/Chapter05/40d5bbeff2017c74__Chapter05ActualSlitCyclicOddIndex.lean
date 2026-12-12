import CannasHarness.Chapter05SlitCyclicOrbitComparison
import CannasHarness.Chapter05OddOrderedChordWinding

/-! Actual nonzero displacement variation for a cyclic Jordan orbit
having its terminal edge in slit coordinates. Only the exact ordered
arc incidences and the native orientation path enter. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
namespace CannasHarness.Ch05ActualSlitCyclicOddIndex
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle
  Ch05OrderedChordAngle Ch05LiteralSlitPolar Ch05NativeSlitPathHomotopy Ch05SlitOppositeChordBalance
  Ch05CyclicArcRealParameters Ch05SlitCyclicOrbitComparison Ch05OddOrderedChordWinding
  Ch05SimpleLoopCircleEmbedding

theorem angularVariation_pair_trans
    {a b c a' b' c' : VectorPlane} (P : Path a b) (Q : Path b c)
    (P' : Path a' b') (Q' : Path b' c')
    (hP : ∀ t,P' t ≠ P t) (hQ : ∀ t,Q' t ≠ Q t)
    (hPQ : ∀ t,(P'.trans Q') t ≠ (P.trans Q) t) :
    angularVariation (pairAngle (P.trans Q).toContinuousMap (P'.trans Q').toContinuousMap hPQ) =
      angularVariation (pairAngle P.toContinuousMap P'.toContinuousMap hP) +
      angularVariation (pairAngle Q.toContinuousMap Q'.toContinuousMap hQ) := by
  let A := pairAngle P.toContinuousMap P'.toContinuousMap hP
  let B := pairAngle Q.toContinuousMap Q'.toContinuousMap hQ
  have hAB : A 1 = B 0 := by
    apply congrArg planeAngle
    apply Subtype.ext
    change P' 1-P 1=Q' 0-Q 0
    rw [P.target,Q.source,P'.target,Q'.source]
  let U : Path (A 0) (A 1) :=
    {toFun := A,continuous_toFun := A.continuous,source' := rfl,target' := rfl}
  let V : Path (A 1) (B 1) :=
    {toFun := B,continuous_toFun := B.continuous,source' := hAB.symm,target' := rfl}
  have h : pairAngle (P.trans Q).toContinuousMap (P'.trans Q').toContinuousMap hPQ =
      pathCM (U.trans V) := by
    ext t
    rcases time_has_a_half t with ⟨s,rfl⟩ | ⟨s,rfl⟩
    · rw [show pathCM (U.trans V) (firstHalfTime s)=U s from path_trans_firstHalf _ _ _]
      apply congrArg planeAngle
      apply Subtype.ext
      change (P'.trans Q') (firstHalfTime s) - (P.trans Q) (firstHalfTime s) = P' s-P s
      rw [path_trans_firstHalf,path_trans_firstHalf]
    · rw [show pathCM (U.trans V) (secondHalfTime s)=V s from path_trans_secondHalf _ _ _]
      apply congrArg planeAngle
      apply Subtype.ext
      change (P'.trans Q') (secondHalfTime s) - (P.trans Q) (secondHalfTime s) = Q' s-Q s
      rw [path_trans_secondHalf,path_trans_secondHalf]
  rw [h,angularVariation_trans]
  rfl

theorem east_in_axisSlit : east ∈ axisSlit :=
  ⟨rfl,east_radius.le⟩

theorem terminal_displacement_comparison {b : VectorPlane}
    (E : Path west east) (Q P : Path east b)
    (hE : ∀ t,E t ∈ axisSlit) (hEi : Injective E) (hb : b ∉ axisSlit)
    (F : C(I × I,VectorPlane))
    (hF : ∀ w t : I,F (w,t)=east ∨ F (w,t) ∉ axisSlit)
    (hF0 : ∀ t : I,F (0,t)=Q t) (hF1 : ∀ t : I,F (1,t)=P t)
    (hFa : ∀ w : I,F (w,0)=east) (hFb : ∀ w : I,F (w,1)=b)
    (hQ : ∀ t,Q t ≠ E t) (hP : ∀ t,P t ≠ E t) :
    angularVariation (pairAngle E.toContinuousMap Q.toContinuousMap hQ) =
      angularVariation (pairAngle E.toContinuousMap P.toContinuousMap hP) := by
  let L : C(I × I,VectorPlane) := ⟨fun t => E t.2,E.continuous.comp continuous_snd⟩
  have hN (p : I × I) : F p ≠ L p := by
    obtain ⟨w,t⟩ := p
    change F (w,t) ≠ E t
    intro h
    rcases hF w t with h' | h'
    · have ht : t=1 := hEi (h.symm.trans (h'.trans E.target.symm))
      subst t
      rw [hFb,E.target] at h
      exact hb (h ▸ east_in_axisSlit)
    · exact h' (h ▸ hE t)
  let C := pairAngleFamily L F hN
  have hEnds (t : I) : C (t,1)-C (t,0) = C (0,1)-C (0,0) := by
    have h₁ : C (t,1)=C (0,1) := by
      apply congrArg planeAngle
      apply Subtype.ext
      change F (t,1)-E 1 = F (0,1)-E 1
      rw [hFb,hFb]
    have h₀ : C (t,0)=C (0,0) := by
      apply congrArg planeAngle
      apply Subtype.ext
      change F (t,0)-E 0=F (0,0)-E 0
      rw [hFa,hFa]
    rw [h₁,h₀]
  have hV := angularVariation_family_constant_difference C hEnds 0 1
  have h0 : angularSlice C 0 = pairAngle E.toContinuousMap Q.toContinuousMap hQ := by
    ext t
    apply congrArg planeAngle
    apply Subtype.ext
    change F (0,t)-E t=Q t-E t
    rw [hF0]
  have h1 : angularSlice C 1 = pairAngle E.toContinuousMap P.toContinuousMap hP := by
    ext t
    apply congrArg planeAngle
    apply Subtype.ext
    change F (1,t)-E t=P t-E t
    rw [hF1]
  rwa [h0,h1] at hV

/-- Native odd, therefore nonzero, variation for the actual slit
orbit, without a round-disk or Jordan–Schönflies premise. -/
theorem actual_slit_cyclic_displacement_variation_odd {b : VectorPlane}
    (P : Path east b) (T : Path b west) (E : Path west east)
    (g : VectorPlane ≃ₜ VectorPlane) (hgW : g west = east) (hgE : g east = b)
    (H : I → VectorPlane ≃ₜ VectorPlane)
    (hH : Continuous (fun p : I × VectorPlane => H p.1 p.2))
    (hH0 : ∀ x,H 0 x=x) (hH1 : ∀ x,H 1 x=g x)
    (hJ : Injective (slitLoop P T E))
    (hSi : Injective (P.trans T)) (hTi : Injective (T.trans E))
    (hR : g '' range (P.trans T) = range (T.trans E))
    (hP : ∀ t,t ≠ 0 → P t ∉ axisSlit)
    (hT : ∀ t,t ≠ 1 → T t ∉ axisSlit)
    (hEi : Injective E) (hE : ∀ t,E t ∈ axisSlit)
    (hQ : ∀ t,t ≠ 0 → terminalImagePath g hgW hgE E t ∉ axisSlit)
    (hfix : ∀ t,g (((P.trans T).trans E) t) ≠ ((P.trans T).trans E) t) :
    ∃ k : ℤ,
      angularVariation (pairAngle ((P.trans T).trans E).toContinuousMap
        (((P.trans T).trans E).map g.continuous).toContinuousMap hfix) = 2*(k:ℝ)+1 := by
  let J := slitLoop P T E
  let S := P.trans T
  let Z := terminalImagePath g hgW hgE E
  let U : Path b east := (S.map g.continuous).cast hgE.symm hgW.symm
  obtain ⟨ρ,hm,h0,h1,hρ⟩ :=
    prefix_image_has_actual_order P T E g hgW hgE hSi hTi hR
  obtain ⟨F,hF,hF0,hF1,hFa,hFb⟩ :=
    cyclic_terminal_image_homotopic_to_first_outside_slit P T E g hgW hgE H hH hH0 hH1
      hJ hP hT hE hQ ρ hm h0 h1 hρ
  have hb : b ∉ axisSlit := by
    have h := hP 1 one_ne_zero
    rwa [P.target] at h
  have hUn (t : I) : U t ≠ S t := by
    have h := hfix (firstHalfTime t)
    rwa [path_trans_firstHalf] at h
  have hZn (t : I) : Z t ≠ E t := by
    have h := hfix (secondHalfTime t)
    rwa [path_trans_secondHalf] at h
  have hPn (t : I) : P t ≠ E t := by
    intro h
    by_cases ht : t = 0
    · subst t; rw [P.source,E.source] at h; exact west_ne_east h.symm
    · exact hP t ht (h ▸ hE t)
  have hEVar := terminal_displacement_comparison E Z P hE hEi hb
    F hF hF0 hF1 hFa hFb hZn hPn
  have hrho_inv0 : ρ.symm 0 = 0 := ρ.injective ((ρ.apply_symm_apply _).trans h0.symm)
  have hrho_inv1 : ρ.symm 1 = 1 := ρ.injective ((ρ.apply_symm_apply _).trans h1.symm)
  let τ : Path (1/4:ℝ) 1 :=
    {toFun := fun t => chronologicalTailTime (ρ.symm t)
     continuous_toFun := chronologicalTailTime.continuous.comp ρ.symm.continuous
     source' := by rw [hrho_inv0,Path.source]
     target' := by rw [hrho_inv1,Path.target]}
  let R : Path (1/4:ℝ) (1/4+1) := τ.trans (straightRealPath 1 (1/4+1))
  let r := R.toContinuousMap
  have hτ (t : I) : J (τ t : TurnCircle) = U t := by
    change J (chronologicalTailTime (ρ.symm t) : TurnCircle)=g (S t)
    rw [show J (chronologicalTailTime (ρ.symm t) : TurnCircle)=(T.trans E) (ρ.symm t) from
      loop_circle_on_three_tail P T E _,← hρ,ρ.apply_symm_apply]
  have hrP (t : I) : J (r (secondHalfTime t) : TurnCircle) = P t := by
    change J (R (secondHalfTime t) : TurnCircle) = P t
    rw [show R (secondHalfTime t) = straightRealPath 1 (1/4+1) t from path_trans_secondHalf _ _ t,
      straightRealPath_val,show (1:ℝ)+(1/4+1-1)*(t:ℝ)=(t:ℝ)/4+1 by ring,
      period_one_points]
    exact loop_circle_on_three_first P T E t
  let Δ : C(I,ℝ) := ⟨fun t => τ t-(t:ℝ)/2,τ.continuous.sub (continuous_subtype_val.div_const _)⟩
  have hΔ0 : Δ 0 = 1/4 := by
    change τ 0-(0:ℝ)/2=1/4
    rw [τ.source];ring
  have hΔn (t : I) : Δ t ≠ 0 := by
    intro he
    have h := sub_eq_zero.mp he
    apply hUn t
    calc
      U t = J (τ t : TurnCircle) := (hτ t).symm
      _ = J (((t:ℝ)/2 : ℝ) : TurnCircle) := by rw [h]
      _ = S t := loop_circle_on_three_prefix P T E t
  have hΔp (t : I) : 0 < Δ t := by
    by_contra! he
    have hh : (0:ℝ) ∈ Icc (Δ t) (Δ 0) := ⟨he,by rw [hΔ0];norm_num⟩
    obtain ⟨u,_,hu⟩ := intermediate_value_Icc' (f := (Δ : I → ℝ)) (show (0:I) ≤ t from unitInterval.nonneg t)
      Δ.continuous.continuousOn hh
    exact hΔn u hu
  have hGap (t : I) : 0 < r t-fullChordLeft t ∧ r t-fullChordLeft t < 1 := by
    rcases time_has_a_half t with ⟨s,rfl⟩ | ⟨s,rfl⟩
    · change 0 < R (firstHalfTime s) - (s:ℝ)/2 ∧ R (firstHalfTime s) - (s:ℝ)/2 < 1
      rw [show R (firstHalfTime s)=τ s from path_trans_firstHalf _ _ s]
      refine ⟨hΔp s,?_⟩
      by_cases hs : s = 0
      · subst s; rw [τ.source];norm_num
      · have h : 0<(s:ℝ) := lt_of_le_of_ne s.2.1 (fun e => hs (Subtype.ext e.symm))
        have hh := (chronologicalTailTime_bounds (ρ.symm s)).2
        change τ s ≤ 1 at hh
        linarith
    · change 0 < R (secondHalfTime s) - (1+(s:ℝ))/2 ∧
        R (secondHalfTime s) - (1+(s:ℝ))/2 < 1
      rw [show R (secondHalfTime s)=straightRealPath 1 (1/4+1) s from path_trans_secondHalf _ _ s,
        straightRealPath_val]
      constructor <;> linarith [s.2.1,s.2.2]
  have hCmpN (t : I) : (U.trans P) t ≠ (S.trans E) t := by
    rcases time_has_a_half t with ⟨s,rfl⟩ | ⟨s,rfl⟩
    · rw [path_trans_firstHalf,path_trans_firstHalf];exact hUn s
    · rw [path_trans_secondHalf,path_trans_secondHalf];exact hPn s
  have hActN (t : I) : (U.trans Z) t ≠ (S.trans E) t := by
    rcases time_has_a_half t with ⟨s,rfl⟩ | ⟨s,rfl⟩
    · rw [path_trans_firstHalf,path_trans_firstHalf];exact hUn s
    · rw [path_trans_secondHalf,path_trans_secondHalf];exact hZn s
  have hA : pairAngle (S.trans E).toContinuousMap ((S.trans E).map g.continuous).toContinuousMap hfix =
      pairAngle (S.trans E).toContinuousMap (U.trans Z).toContinuousMap hActN := by
    ext t
    apply congrArg planeAngle
    apply Subtype.ext
    change g ((S.trans E) t)-(S.trans E) t=(U.trans Z) t-(S.trans E) t
    rcases time_has_a_half t with ⟨s,rfl⟩ | ⟨s,rfl⟩
    · rw [path_trans_firstHalf,path_trans_firstHalf]; rfl
    · rw [path_trans_secondHalf,path_trans_secondHalf]; rfl
  have hB : orderedChord J hJ fullChordLeft r hGap =
      pairAngle (S.trans E).toContinuousMap (U.trans P).toContinuousMap hCmpN := by
    ext t
    apply congrArg planeAngle
    apply Subtype.ext
    change J (r t : TurnCircle)-J ((t:ℝ):TurnCircle)=(U.trans P) t-(S.trans E) t
    have hJt : J ((t:ℝ):TurnCircle) = (S.trans E) t := circleOfSimpleLoop_coe _ t
    rw [hJt]
    congr 1
    rcases time_has_a_half t with ⟨s,rfl⟩ | ⟨s,rfl⟩
    · rw [show r (firstHalfTime s)=τ s from path_trans_firstHalf _ _ s,hτ,path_trans_firstHalf]
    · rw [hrP,path_trans_secondHalf]
  have hOdd := forward_chord_angular_variation_odd J hJ fullChordLeft r hGap (by change (1:ℝ)=0+1;ring)
    (R.target.trans (congrArg (fun x : ℝ => x+1) R.source.symm))
  obtain ⟨k,hk⟩ := hOdd
  rw [hB,angularVariation_pair_trans S E U P hUn hPn hCmpN] at hk
  refine ⟨k,?_⟩
  rw [hA,angularVariation_pair_trans S E U Z hUn hZn hActN,hEVar,hk]

#print axioms terminal_displacement_comparison
#print axioms actual_slit_cyclic_displacement_variation_odd
end CannasHarness.Ch05ActualSlitCyclicOddIndex
