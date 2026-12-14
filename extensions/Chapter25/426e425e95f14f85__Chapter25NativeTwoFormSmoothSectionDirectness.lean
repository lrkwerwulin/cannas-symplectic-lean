import CannasHarness.Chapter25NativeTwoFormSplittingSmooth

/-! Actual smooth chart fields have a unique decomposition in the three
native degree-two summands. Compatibility of the summands on a transition
is in `Chapter25NativeTwoFormThreeWayNaturality`. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Smooth.Ch25NativeDirectSum
variable {X E W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "Two" => E [⋀^Fin 2]→L[ℝ] W
local notation "End" => E →L[ℝ] E
local notation "Fld" => X → Two

theorem nativeTwoForm_uniqueSmoothChartDecomposition {s : Set X} {a : Fld} {P : X → End}
    (ha : ContDiffOn ℝ ∞ a s) (hp : ContDiffOn ℝ ∞ P s)
    (hP : ∀ x, (P x).comp (P x) = P x) :
    ∃! t : Fld × Fld × Fld,
      ContDiffOn ℝ ∞ t.1 s ∧ ContDiffOn ℝ ∞ t.2.1 s ∧ ContDiffOn ℝ ∞ t.2.2 s ∧
      (∀ x, vertTwoProjection (P x) (t.1 x) = t.1 x) ∧
      (∀ x, mixedTwoProjection (P x) (t.2.1 x) = t.2.1 x) ∧
      (∀ x, horizTwoProjection (P x) (t.2.2 x) = t.2.2 x) ∧
      ∀ x, t.1 x + t.2.1 x + t.2.2 x = a x := by
  let v (x : X) := vertTwoProjection (P x) (a x)
  let m (x : X) := mixedTwoProjection (P x) (a x)
  let h (x : X) := horizTwoProjection (P x) (a x)
  obtain ⟨hv,hm,hh⟩ := nativeTwoForm_threeProjections_smoothOn ha hp
  refine ⟨(v,m,h),⟨hv,hm,hh,
    fun x => vertTwoProjection_idempotent (P x) (hP x) (a x),
    fun x => mixedTwoProjection_idempotent (P x) (hP x) (a x),
    fun x => horizTwoProjection_idempotent (P x) (hP x) (a x),?_⟩,?_⟩
  · intro x
    exact (nativeTwoFormThreeWayEquiv (P x) (hP x)).symm_apply_apply (a x)
  · rintro ⟨V,U,H⟩ ⟨_,_,_,hV,hU,hH,hall⟩
    have hx (x : X) :
        V x = v x ∧ U x = m x ∧ H x = h x := by
      let T := nativeTwoFormThreeWayEquiv (W:=W) (P x) (hP x)
      let z : LinearMap.range (vertTwoProjection (W:=W) (P x)) ×
          LinearMap.range (mixedTwoProjection (W:=W) (P x)) × LinearMap.range (horizTwoProjection (W:=W) (P x)) :=
        (⟨V x,⟨V x,hV x⟩⟩,⟨U x,⟨U x,hU x⟩⟩,⟨H x,⟨H x,hH x⟩⟩)
      have hz : T.symm z = a x := hall x
      have he : z = T (a x) := T.symm.injective (hz.trans (T.symm_apply_apply (a x)).symm)
      exact ⟨congrArg (fun t => t.1.val) he,congrArg (fun t => t.2.1.val) he,
        congrArg (fun t => t.2.2.val) he⟩
    exact Prod.ext (funext fun x => (hx x).1)
      (Prod.ext (funext fun x => (hx x).2.1) (funext fun x => (hx x).2.2))

#print axioms nativeTwoForm_uniqueSmoothChartDecomposition
end CannasHarness.Smooth.Ch25NativeDirectSum
