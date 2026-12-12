import CannasHarness.Chapter05ActualTerminalSlitChart
import CannasHarness.Chapter05ActualSlitCyclicOddIndex
import CannasHarness.Chapter05ArbitraryConjugacyZeroWinding

/-! The same earliest-contact Jordan curve has nonzero displacement
variation for the original map. Only the real terminal arc is
straightened; the slit comparison constructs the relevant homotopy
rather than assuming any ambient straightening of the Jordan disk. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace CannasHarness.Ch05NativeBrownFinalComparison
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle
  Ch05OrderedChordAngle Ch05LiteralSlitPolar Ch05SlitOppositeChordBalance Ch05CyclicArcRealParameters
  Ch05SlitCyclicOrbitComparison Ch05ActualSlitCyclicOddIndex Ch05SimpleLoopCircleEmbedding
  Ch05LiteralStripPlaneExtension Ch05NativeTranslationArcAtPeriodicPoint
  Ch05FirstContactTranslationArc Ch05IteratedTranslationArcIncidence
  Ch05ActualBrownFirstCrop Ch05ActualBrownFinalCrop Ch05ActualBrownCyclicJordanBoundary
  Ch05NativeRadialArcStraightening Ch05ActualBrownThreeArcOrder Ch05ActualTerminalSlitChart
  Ch05OriginalLiftAllLoopWindingZero Ch05ArbitraryConjugacyZeroWinding Ch05AxisChartSupportedArcSurgery

private theorem positive_parameter_gap_excludes_equal
    (J : C(TurnCircle,Plane)) (hJ : Injective J) {s t : ℝ} (h : 0 < t-s ∧ t-s < 1) :
    J (t : TurnCircle) ≠ J (s : TurnCircle) :=
  fun he => positive_turn_gap_distinct h.1 h.2 (hJ he)

theorem native_slit_incidence_from_exact_cycle {b : Plane}
    (P : Path east b) (T : Path b west) (E : Path west east)
    (g : Plane ≃ₜ Plane) (hgW : g west = east) (hgE : g east = b)
    (hJ : Injective (slitLoop P T E)) (hE : range E = axisSlit)
    (hR : g '' range (P.trans T) = range (T.trans E)) :
    (∀ t,t ≠ 0 → P t ∉ axisSlit) ∧
    (∀ t,t ≠ 1 → T t ∉ axisSlit) ∧
    (∀ t,t ≠ 0 → terminalImagePath g hgW hgE E t ∉ axisSlit) := by
  let J := slitLoop P T E
  have hP (t : I) (ht : t ≠ 0) : P t ∉ axisSlit := by
    rw [← hE]
    rintro ⟨u,he⟩
    have htp : 0 < (t:ℝ) := lt_of_le_of_ne t.2.1 (fun e => ht (Subtype.ext e.symm))
    have hpn := positive_parameter_gap_excludes_equal J hJ
      (s := (t:ℝ)/4) (t := (1+(u:ℝ))/2)
      ⟨by linarith [t.2.2,u.2.1],by linarith [u.2.2]⟩
    apply hpn
    exact (loop_circle_on_three_terminal P T E u).trans
      (he.trans (loop_circle_on_three_first P T E t).symm)
  have hT (t : I) (ht : t ≠ 1) : T t ∉ axisSlit := by
    rw [← hE]
    rintro ⟨u,he⟩
    have htp : (t:ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun e => ht (Subtype.ext e))
    have hpn := positive_parameter_gap_excludes_equal J hJ
      (s := (1+(t:ℝ))/4) (t := (1+(u:ℝ))/2)
      ⟨by linarith [u.2.1],by linarith [t.2.1,u.2.2]⟩
    apply hpn
    exact (loop_circle_on_three_terminal P T E u).trans
      (he.trans (loop_circle_on_three_middle P T E t).symm)
  refine ⟨hP,hT,?_⟩
  intro t ht hx
  have h0 : g (E t) ∈ range E := by
    rw [hE]
    exact hx
  have h1 : g (E t) ∈ g '' range (P.trans T) := by
    rw [hR,Path.trans_range]
    exact Or.inr h0
  obtain ⟨w,⟨s,rfl⟩,hw⟩ := h1
  have he := g.injective hw
  by_cases ht1 : t=1
  · subst t
    have hb := hP 1 one_ne_zero
    rw [P.target] at hb
    change g (E 1) ∈ axisSlit at hx
    rw [E.target,hgE] at hx
    exact hb hx
  have htp : 0 < (t:ℝ) := lt_of_le_of_ne t.2.1 (fun e => ht (Subtype.ext e.symm))
  have htq : (t:ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun e => ht1 (Subtype.ext e))
  have hn := positive_parameter_gap_excludes_equal J hJ (s := (s:ℝ)/2) (t := (1+(t:ℝ))/2)
    ⟨by linarith [s.2.2],by linarith [s.2.1]⟩
  apply hn
  exact (loop_circle_on_three_terminal P T E t).trans
    (he.symm.trans (loop_circle_on_three_prefix P T E s).symm)

def transportArc (C : Plane ≃ₜ Plane) {a b a' b' : Plane}
    (P : Path a b) (ha : C a=a') (hb : C b=b') : Path a' b' :=
  (P.map C.continuous).cast ha.symm hb.symm

theorem transportArc_apply (C : Plane ≃ₜ Plane) {a b a' b' : Plane}
    (P : Path a b) (ha : C a=a') (hb : C b=b') (t : I) :
    transportArc C P ha hb t = C (P t) := rfl

theorem transportArc_range (C : Plane ≃ₜ Plane) {a b a' b' : Plane}
    (P : Path a b) (ha : C a=a') (hb : C b=b') :
    range (transportArc C P ha hb) = C '' range P := by
  change range ((C : Plane → Plane) ∘ P) = _
  exact range_comp C P

theorem three_arc_union_is_old_cyclic_jordan
    {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
    {F : FirstArcContact g α} {B : FirstBrownCrop F} (D : FinalBrownCrop B) :
    range (((trueFirst B).trans (trueMiddle F)).trans (trueTerminal B)) =
      (⋃ i ∈ Finset.range (F.iterate + 1), (D.doubleModified : Plane → Plane)^[i] '' B.cropped) := by
  let f := D.doubleModified
  have hN := F.iterate_ge_two
  ext x
  rw [Path.trans_range,Path.trans_range,Set.mem_union,Set.mem_union,
    trueFirst_range,trueMiddle_range,trueTerminal_range]
  constructor
  · rintro ((hx|⟨i,hi,hj,hx⟩)|hx)
    · refine mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
      simpa only [Function.iterate_zero,Set.image_id] using hx
    · refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
      rwa [D.double_modified_retains_intermediate_images hi hj]
    · refine mem_iUnion.mpr ⟨F.iterate,mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
      rwa [D.double_modified_last_iterate_recropped]
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨hn,hx⟩ := mem_iUnion.mp hi
    have hni := Finset.mem_range.mp hn
    by_cases h₀ : i=0
    · subst i
      left;left
      simpa only [Function.iterate_zero,Set.image_id] using hx
    by_cases h₁ : i=F.iterate
    · subst i
      right
      rwa [D.double_modified_last_iterate_recropped] at hx
    · left;right
      refine ⟨i,by omega,by omega,?_⟩
      rwa [D.double_modified_retains_intermediate_images (by omega) (by omega)] at hx

/-- The compared loop is the actual first-contact Jordan curve and
has nonzero variation for the pre-crop map. Neither the loop nor
its displacement is replaced by a toy model in this theorem. -/
theorem original_long_brown_curve_has_nonzero_displacement_variation
    {g : Plane ≃ₜ Plane} {m p : Plane} {α : Path p (g p)}
    (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p) {F : FirstArcContact g α}
    {B : FirstBrownCrop F} (D : FinalBrownCrop B) (A : OrderedAxisChart α)
    (H : I → Plane ≃ₜ Plane) (hH : Continuous (fun z : I × Plane => H z.1 z.2))
    (h0 : ∀ x,H 0 x=x) (h1 : ∀ x,H 1 x=g x) :
    let L := ((trueFirst B).trans (trueMiddle F)).trans (trueTerminal B)
    ∃ hN : ∀ t,g (L t) ≠ L t,
      angularVariation (planeLoopAngle g g.continuous L.toContinuousMap hN) ≠ 0 := by
  let P₀ := trueFirst B
  let T₀ := trueMiddle F
  let E₀ := trueTerminal B
  let L₀ := (P₀.trans T₀).trans E₀
  let f := D.doubleModified
  have hL₀ : L₀ 0 = L₀ 1 := L₀.source.trans L₀.target.symm
  obtain ⟨hPi,hTi,hEi,hSi,hTti,hLi⟩ := trueThreeArcs_ordered hα h2 B
  obtain ⟨L,_,hL,hfL,_,_,_⟩ := doubly_cropped_arc_orbit_is_exact_first_contact_jordan hα h2 D
  have hLf : range L₀ = range L := (three_arc_union_is_old_cyclic_jordan D).trans hL.symm
  have hfix₀ (t : I) : f (L₀ t) ≠ L₀ t := by
    apply hfL
    rw [← hLf]
    exact mem_range_self _
  have hfixg (t : I) : g (L₀ t) ≠ L₀ t := fun he =>
    hfix₀ t ((D.both_modifications_preserve_original_fixed_points (L₀ t)).mpr he)
  refine ⟨hfixg,?_⟩
  intro hz
  have hz' : angularVariation (planeLoopAngle f f.continuous L₀.toContinuousMap hfix₀) = 0 :=
    (D.both_modifications_preserve_every_loop_variation L₀.toContinuousMap hL₀ hfixg hfix₀).symm.trans hz
  obtain ⟨C,hCW,hCE,hCR⟩ := true_terminal_arc_has_actual_slit_chart hα h2 B A
  let b := C (g p)
  let P := transportArc C P₀ hCE (rfl : C (g p) = b)
  let T := transportArc C T₀ (rfl : C (g p) = b) hCW
  let E := transportArc C E₀ hCW hCE
  let L' := (P.trans T).trans E
  let G := (C.symm.trans f).trans C
  have hSP (t : I) : (P.trans T) t = C ((P₀.trans T₀) t) := by
    rcases time_has_a_half t with ⟨s,rfl⟩|⟨s,rfl⟩ <;>
      first | rw [path_trans_firstHalf,path_trans_firstHalf];rfl
            | rw [path_trans_secondHalf,path_trans_secondHalf];rfl
  have hST (t : I) : (T.trans E) t = C ((T₀.trans E₀) t) := by
    rcases time_has_a_half t with ⟨s,rfl⟩|⟨s,rfl⟩ <;>
      first | rw [path_trans_firstHalf,path_trans_firstHalf];rfl
            | rw [path_trans_secondHalf,path_trans_secondHalf];rfl
  have hL' (t : I) : L' t = C (L₀ t) := by
    rcases time_has_a_half t with ⟨s,rfl⟩|⟨s,rfl⟩
    · change ((P.trans T).trans E) (firstHalfTime s) = C (((P₀.trans T₀).trans E₀) (firstHalfTime s))
      rw [path_trans_firstHalf,path_trans_firstHalf,hSP]
    · change ((P.trans T).trans E) (secondHalfTime s) = C (((P₀.trans T₀).trans E₀) (secondHalfTime s))
      rw [path_trans_secondHalf,path_trans_secondHalf]
      rfl
  have hJ : Injective (slitLoop P T E) :=
    circleOfSimpleLoop_injective L' (fun t ht u hu he => hLi ht hu (C.injective
      ((hL' t).symm.trans (he.trans (hL' u)))))
  have hPG : G east = b := by
    change C (f (C.symm east))=C (g p)
    rw [← hCE,C.symm_apply_apply,D.double_modified_first_cut_endpoint]
  have hWG : G west = east := by
    change C (f (C.symm west))=east
    rw [← hCW,C.symm_apply_apply,doubleModified_terminal_start D,hCE]
  have hE_R : range E = axisSlit := (transportArc_range C E₀ hCW hCE).trans hCR
  have hE_i : Injective E := C.injective.comp hEi
  have hS_i : Injective (P.trans T) := fun u v he => hSi (C.injective
    ((hSP u).symm.trans (he.trans (hSP v))))
  have hT_i : Injective (T.trans E) := fun u v he => hTti (C.injective
    ((hST u).symm.trans (he.trans (hST v))))
  have hS_R : range (P.trans T) = C '' range (P₀.trans T₀) := by
    rw [← range_comp]
    exact congrArg range (funext hSP)
  have hT_R : range (T.trans E) = C '' range (T₀.trans E₀) := by
    rw [← range_comp]
    exact congrArg range (funext hST)
  have hGR : G '' range (P.trans T) = range (T.trans E) := by
    rw [hS_R,hT_R,Set.image_image]
    have hGC : (G : Plane → Plane) ∘ C = C ∘ f := by
      funext x
      change C (f (C.symm (C x)))=C (f x)
      rw [C.symm_apply_apply]
    change ((G : Plane → Plane) ∘ C) '' range (P₀.trans T₀) = C '' range (T₀.trans E₀)
    rw [hGC,Set.image_comp,doubleModified_on_three_arcs D]
  obtain ⟨hPe,hTe,hQe⟩ := native_slit_incidence_from_exact_cycle P T E G hWG hPG hJ hE_R hGR
  let H' : I → Plane ≃ₜ Plane :=
    fun t => ((C.symm.trans (B.iso.family t)).trans (H t)).trans ((D.iso.family t).trans C)
  have hH' : Continuous (fun p : I × Plane => H' p.1 p.2) := by
    have hA := B.iso.forward_continuous.comp
      (continuous_fst.prodMk (C.symm.continuous.comp continuous_snd))
    have hB := hH.comp (continuous_fst.prodMk hA)
    have hD := D.iso.forward_continuous.comp (continuous_fst.prodMk hB)
    exact C.continuous.comp hD
  have hH'₀ (x : Plane) : H' 0 x=x := by
    change C (D.iso.family 0 (H 0 (B.iso.family 0 (C.symm x))))=x
    rw [B.iso.at_zero,h0,D.iso.at_zero,C.apply_symm_apply]
  have hH'₁ (x : Plane) : H' 1 x=G x := by
    change C (D.iso.family 1 (H 1 (B.iso.family 1 (C.symm x)))) =
      C (D.iso.family 1 (g (B.iso.family 1 (C.symm x))))
    rw [h1]
  have hGfix (t : I) : G (L' t) ≠ L' t := by
    intro he
    apply hfix₀ t
    apply C.injective
    rw [hL'] at he
    change C (f (C.symm (C (L₀ t))))=C (L₀ t) at he
    rwa [C.symm_apply_apply] at he
  obtain ⟨k,hk⟩ := actual_slit_cyclic_displacement_variation_odd
    P T E G hWG hPG H' hH' hH'₀ hH'₁ hJ hS_i hT_i hGR hPe hTe hE_i
    (fun t => hE_R ▸ mem_range_self t) hQe hGfix
  let Q : C(I,Plane) := ⟨fun t => C (L₀ t),C.continuous.comp L₀.continuous⟩
  have hQ (t : I) : G (Q t) ≠ Q t := by
    change G (C (L₀ t)) ≠ C (L₀ t)
    rw [← hL']
    exact hGfix t
  have hv := planeLoop_zero_under_arbitrary_conjugacy C f L₀.toContinuousMap hL₀ hfix₀ hz' hQ
  have he : planeLoopAngle G G.continuous Q hQ =
      pairAngle L'.toContinuousMap (L'.map G.continuous).toContinuousMap hGfix := by
    ext t
    apply congrArg planeAngle
    apply Subtype.ext
    change G (C (L₀ t)) - C (L₀ t) = G (L' t) - L' t
    rw [hL']
  change angularVariation (planeLoopAngle G G.continuous Q hQ) = 0 at hv
  rw [he,hk] at hv
  have hh : (2*k+1 : ℤ)=0 := by exact_mod_cast hv
  omega

#print axioms native_slit_incidence_from_exact_cycle
#print axioms three_arc_union_is_old_cyclic_jordan
#print axioms original_long_brown_curve_has_nonzero_displacement_variation
end CannasHarness.Ch05NativeBrownFinalComparison
