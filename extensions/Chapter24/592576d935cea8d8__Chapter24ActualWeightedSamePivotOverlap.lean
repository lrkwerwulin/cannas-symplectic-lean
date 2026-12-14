import CannasHarness.Chapter24ActualWeightedChosenQuotientOverlap

/-! Cannas da Silva §24.5. The genuine same-pivot transition at an
arbitrary common point of independently chosen separating balls.
The representative map is precisely a literal finite ambient rotation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 330000

noncomputable section
open Set Function Topology
open scoped ContDiff

namespace CannasHarness.Chapter24ActualWeightedSamePivotOverlap

open Chapter24WeightedActualProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24ActualWeightedResidualBall Chapter24ActualWeightedPivotTransitions
  Chapter24ActualWeightedPivotInverse Chapter24ActualWeightedChosenPivotOverlap

variable {n : ℕ}

private theorem centeredRoot_pivot_one (k : ℕ) : centeredRoot k (1 : ℂ) 1 = 1 := by
  simp [centeredRoot]

private theorem samePivotUnitRoot (w : Fin n → ℕ) (i : Fin n) (a : Transverse i) :
    actualWeightedCrossPivotByRoot w i i 1 a = a := by
  funext t
  change (1 : ℂ)⁻¹ ^ w t.val * (sliceVector i a).val t.val = a t
  rw [inv_one,one_pow,one_mul,sliceVector_transverse i a t.val t.property]

theorem actualWeightedPivotForward_same (w : Fin n → ℕ) (i : Fin n)
    (x a : Transverse i) : actualWeightedPivotForward w i i x a = a := by
  unfold actualWeightedPivotForward actualWeightedPivotForwardRoot
  rw [sliceVector_pivot,sliceVector_pivot,centeredRoot_pivot_one,samePivotUnitRoot]

theorem actualWeightedPivotReverse_same (w : Fin n → ℕ) (i : Fin n)
    (x b : Transverse i) : actualWeightedPivotReverse w i i x b = b := by
  have hcenter : actualWeightedPivotReverseCenter w i i x = 1 := sliceVector_pivot i _
  have hphase : actualWeightedPivotReversePhase w i i x = 1 := by
    unfold actualWeightedPivotReversePhase actualWeightedPivotForwardRoot
    simp only [hcenter,sliceVector_pivot,centeredRoot_pivot_one,mul_one,inv_one]
  unfold actualWeightedPivotReverse actualWeightedPivotReverseRoot
  rw [hphase,hcenter,sliceVector_pivot,centeredRoot_pivot_one,mul_one,samePivotUnitRoot]

private def samePivotPhaseIsometry (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (g : Residual w i) : Transverse i ≃ᵢ Transverse i :=
  letI := residualAction w i
  letI : SMul (Residual w i) (Transverse i) := (residualAction w i).toSMul
  ⟨MulAction.toPerm g,actualWeightedResidual_isometry w i hi g⟩

private theorem samePivotRotation_commutes (w : Fin n → ℕ) (i : Fin n)
    (g h : Residual w i) (a : Transverse i) :
    residualScale w i g (residualScale w i h a) =
      residualScale w i h (residualScale w i g a) := by
  letI := residualAction w i
  letI : SMul (Residual w i) (Transverse i) := (residualAction w i).toSMul
  change g • (h • a) = h • (g • a)
  rw [← mul_smul,← mul_smul,mul_comm g h]

private theorem samePivotRotation_smooth (w : Fin n → ℕ) (i : Fin n) (g : Residual w i) :
    ContDiff ℂ ∞ (residualScale w i g) := by
  apply contDiff_pi.2
  intro t
  exact contDiff_const.mul (contDiff_apply ℂ ℂ t)

/-- The set of phases taking the specified same-pivot representative
to the other is the exact coset determined by its actual stabilizer. -/
theorem actualWeightedSamePivot_phase_iff {w : Fin n → ℕ} {i : Fin n}
    {x y : Transverse i} {g : Residual w i} (hg : residualScale w i g x = y)
    (h : Residual w i) :
    residualScale w i h x = y ↔ h*g⁻¹ ∈ actualWeightedAffineStabilizer w i y := by
  letI := residualAction w i
  letI : SMul (Residual w i) (Transverse i) := (residualAction w i).toSMul
  have hgy : g • x = y := hg
  rw [actualWeightedAffineStabilizer_mem]
  change h • x = y ↔ (h*g⁻¹) • y = y
  have hh : (h*g⁻¹) • y = h • x := by rw [mul_smul,← hgy,inv_smul_smul]
  rw [hh]

/-- The exact same-pivot rotations restrict to the actual matched
sets. For the local equivalence, each transition is clipped by both
given old balls and by genuine separating balls about x and y. -/
theorem actualWeightedChosenPivotOverlap_same_exists (w : Fin n → ℕ) (i : Fin n)
    (hi : 0 < w i) (v u : Transverse i) (r s : ℝ)
    (hC : ActualWeightedResidualBallSeparates w i v r)
    (hD : ActualWeightedResidualBallSeparates w i u s)
    (x y : Transverse i) (hx : x ∈ Metric.ball v r) (hy : y ∈ Metric.ball u s)
    (hq : complexQuotientMk w (sliceVector i x) = complexQuotientMk w (sliceVector i y)) :
    ∃ (r₀ s₀ : ℝ) (m : ActualWeightedChosenPivotOverlap w i i v u r s x y),
      0 < r₀ ∧ 0 < s₀ ∧
      ActualWeightedResidualBallSeparates w i x r₀ ∧
      ActualWeightedResidualBallSeparates w i y s₀ ∧
      (∀ a, m.map a = residualScale w i m.phase a) ∧
      (∀ b, m.map.symm b = residualScale w i m.phase⁻¹ b) ∧
      m.map.source = (Metric.ball v r ∩ Metric.ball x r₀) ∩
        residualScale w i m.phase ⁻¹' (Metric.ball u s ∩ Metric.ball y s₀) ∧
      m.map.target = residualScale w i m.phase '' m.map.source := by
  have hS : slicePoint w i y = slicePoint w i x := Subtype.ext hq.symm
  obtain ⟨g,hg⟩ := (slicePoint_eq_iff w i y x).1 hS
  obtain ⟨r₀,hr₀,hX⟩ := actualWeightedResidualBall_exists w i hi x
  obtain ⟨s₀,hs₀,hY⟩ := actualWeightedResidualBall_exists w i hi y
  let A := (samePivotPhaseIsometry w i hi g).toHomeomorph
  have hA : A x = y := hg
  have hGroup : actualWeightedAffineStabilizer w i x = actualWeightedAffineStabilizer w i y := by
    apply SetLike.ext
    intro h
    rw [actualWeightedAffineStabilizer_mem,actualWeightedAffineStabilizer_mem,← hg,
      samePivotRotation_commutes w i h g x]
    exact A.injective.eq_iff.symm
  let E := MulEquiv.subgroupCongr hGroup
  have hEval (k : actualWeightedAffineStabilizer w i x) : (E k).val = k.val := rfl
  have hiLe := actualWeightedAffineStabilizer_le_of_mem_ball w i v r hC x hx
  have hjLe := actualWeightedAffineStabilizer_le_of_mem_ball w i u s hD y hy
  let U := (Metric.ball v r ∩ Metric.ball x r₀) ∩ A ⁻¹' (Metric.ball u s ∩ Metric.ball y s₀)
  have hU : IsOpen U := (Metric.isOpen_ball.inter Metric.isOpen_ball).inter
    ((Metric.isOpen_ball.inter Metric.isOpen_ball).preimage A.continuous)
  have hxU : x ∈ U := by
    refine ⟨⟨hx,Metric.mem_ball_self hr₀⟩,?_⟩
    change A x ∈ Metric.ball u s ∩ Metric.ball y s₀
    rw [hA]
    exact ⟨hy,Metric.mem_ball_self hs₀⟩
  let f := (OpenPartialHomeomorph.ofSet U hU).transHomeomorph A
  have hSrc : f.source = U := rfl
  have hTgt : f.target = residualScale w i g '' f.source := f.image_source_eq_target.symm
  have hfA (a : Transverse i) : f a = residualScale w i g a := rfl
  have hfR (b : Transverse i) : f.symm b = residualScale w i g⁻¹ b := rfl
  have hTgtB : f.target ⊆ Metric.ball u s ∩ Metric.ball y s₀ := by
    intro b hb
    rw [hTgt] at hb
    obtain ⟨a,ha,rfl⟩ := hb
    exact (hSrc ▸ ha : a ∈ U).2
  have hSrcI : ∀ k : actualWeightedAffineStabilizer w i x,
      MapsTo (residualScale w i k.val) f.source f.source := by
    rw [hSrc]
    intro k a ha
    refine ⟨⟨actualWeightedResidualBall_stabilizer_mapsTo w i hi v r
      ⟨k.val,hiLe k.property⟩ ha.1.1,
      actualWeightedResidualBall_stabilizer_mapsTo w i hi x r₀ k ha.1.2⟩,?_⟩
    change residualScale w i g (residualScale w i k.val a) ∈ Metric.ball u s ∩ Metric.ball y s₀
    rw [samePivotRotation_commutes]
    have hk : (E k).val = k.val := hEval k
    rw [← hk]
    exact ⟨actualWeightedResidualBall_stabilizer_mapsTo w i hi u s
      ⟨(E k).val,hjLe (E k).property⟩ ha.2.1,
      actualWeightedResidualBall_stabilizer_mapsTo w i hi y s₀ (E k) ha.2.2⟩
  have hCov (k : actualWeightedAffineStabilizer w i x) (a : Transverse i) :
      f (residualScale w i k.val a) = residualScale w i (E k).val (f a) := by
    rw [hfA,hfA,hEval]
    exact samePivotRotation_commutes w i g k.val a
  have hRev (h : actualWeightedAffineStabilizer w i y) (b : Transverse i) (hb : b ∈ f.target) :
      residualScale w i h.val b ∈ f.target ∧
      f.symm (residualScale w i h.val b) = residualScale w i (E.symm h).val (f.symm b) := by
    let a := f.symm b
    have ha : a ∈ f.source := f.map_target hb
    have hka := hSrcI (E.symm h) ha
    have hF : f (residualScale w i (E.symm h).val a) = residualScale w i h.val b := by
      rw [hCov,E.apply_symm_apply h,f.right_inv hb]
    exact ⟨hF ▸ f.map_source hka,by rw [← hF,f.left_inv hka]⟩
  let m : ActualWeightedChosenPivotOverlap w i i v u r s x y :=
    { map := f
      phase := g
      groupEquiv := E
      groupEquiv_units := fun k => congrArg Subtype.val (hEval k)
      left_stabilizer_le := hiLe
      right_stabilizer_le := hjLe
      source_point := hSrc.symm ▸ hxU
      target_point_eq := hA
      source_ball := fun a ha => (hSrc ▸ ha : a ∈ U).1.1
      target_ball := fun _ hb => (hTgtB hb).1
      forward_eq := fun a => by rw [actualWeightedPivotForward_same]; exact hfA a
      reverse_eq := fun b => by rw [actualWeightedPivotReverse_same]; exact hfR b
      forward_smooth := (samePivotRotation_smooth w i g).contDiffOn
      reverse_smooth := (samePivotRotation_smooth w i g⁻¹).contDiffOn
      invariant_source := hSrcI
      invariant_target := fun h b hb => (hRev h b hb).1
      equivariant_forward := hCov
      equivariant_reverse := fun h b hb => (hRev h b hb).2
      source_orbit_separates := fun k a ha hka =>
        hX k a (hSrc ▸ ha : a ∈ U).1.2 (hSrc ▸ hka : residualScale w i k a ∈ U).1.2
      target_orbit_separates := fun h b hb hhb => hY h b (hTgtB hb).2 (hTgtB hhb).2
      same_projective := fun a _ => congrArg Subtype.val
        ((slicePoint_eq_iff w i (f a) a).2 ⟨g,(hfA a).symm⟩).symm }
  exact ⟨r₀,s₀,m,hr₀,hs₀,hX,hY,hfA,hfR,hSrc,hTgt⟩

/-- Arbitrary independently centered ball charts now admit this actual
representative equivalence both for equal and for unequal pivots. -/
theorem actualWeightedChosenPivotOverlap_exists_any_pivots (w : Fin n → ℕ) (i j : Fin n)
    (hi : 0 < w i) (hj : 0 < w j)
    (v : Transverse i) (u : Transverse j) (r s : ℝ)
    (hC : ActualWeightedResidualBallSeparates w i v r)
    (hD : ActualWeightedResidualBallSeparates w j u s)
    (x : Transverse i) (y : Transverse j)
    (hx : x ∈ Metric.ball v r) (hy : y ∈ Metric.ball u s)
    (hq : complexQuotientMk w (sliceVector i x) = complexQuotientMk w (sliceVector j y)) :
    Nonempty (ActualWeightedChosenPivotOverlap w i j v u r s x y) := by
  by_cases h : j = i
  · subst j
    obtain ⟨_,_,m,_,_,_,_,_,_,_,_⟩ :=
      actualWeightedChosenPivotOverlap_same_exists w i hi v u r s hC hD x y hx hy hq
    exact ⟨m⟩
  · exact actualWeightedChosenPivotOverlap_exists w i j h hi hj v u r s hC hD x y hx hy hq

#print axioms actualWeightedPivotForward_same
#print axioms actualWeightedPivotReverse_same
#print axioms actualWeightedSamePivot_phase_iff
#print axioms actualWeightedChosenPivotOverlap_same_exists
#print axioms actualWeightedChosenPivotOverlap_exists_any_pivots

end CannasHarness.Chapter24ActualWeightedSamePivotOverlap
