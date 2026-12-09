import CannasHarness.CodexAIGCChapter30NativeCartanComplexRetract
import CannasHarness.CodexAIGCChapter30NativeCartanLeibnizRealCohomology

/-! Honest graded deformation of the actual real invariant form complex,
transporting the already verified divided difference through the
actual principal-connection splitting. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxSynthPendingDepth 5
set_option maxHeartbeats 2200000
noncomputable section
open scoped Manifold ContDiff
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {E F M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]
  {a : NativeCircleAction E M}

variable (P : NativeCircleProjection (F := F) a B) (H : P.SectionsSmoothOnOpen)
  (θ : NativeCircleConnection a)

/-- Actual real Cartan deformation, not merely an isomorphism of
abstract cohomology modules. -/
def nativeRealCartanRetraction :
    NativeGradeRetract (R := ℝ) (V := RealFormFamily F B) (J := PolyCoeff (InvariantRealFormFamily a))
      (realFormsGrade F B) (nativeRealCartanGrade (a := a))
      (realFormFamilyD (E := F) (M := B)) (nativeRealCartanD (a := a)) := by
  let d : RealFormFamily F B →ₗ[ℝ] RealFormFamily F B := realFormFamilyD
  let K := realPrincipalCurvature P H θ
  let hK := realPrincipalCurvature_commutes P H θ
  let C := nativeRealCartanD (a := a)
  let T := nativeRealCartanSplitEquiv P H θ
  let D := splitD d K
  let hT : ∀ q : SplitCartan (RealFormFamily F B), C (T q) = T (D q) :=
    nativeRealCartanSplit_chain P H θ
  let inL : RealFormFamily F B →ₗ[ℝ] SplitCartan (RealFormFamily F B) := splitIncl
  let outL := splitEval K
  let homL := splitHomotopy K
  have BQ (q : SplitCartan (RealFormFamily F B)) (j : ℤ) :
      T q ∈ nativeRealCartanGrade (a := a) j ↔ q ∈ splitGrade (realFormsGrade F B) j :=
    nativeRealCartanSplit_grade_iff P H θ q j
  refine ⟨T.toLinearMap.comp inL, outL.comp T.symm.toLinearMap,
    T.toLinearMap.comp (homL.comp T.symm.toLinearMap), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change C (T (inL x)) = T (inL (d x))
    rw [hT]
    exact congrArg T (splitIncl_chain d K x)
  · intro u
    obtain ⟨q,rfl⟩ := T.surjective u
    change d (outL (T.symm (T q))) = outL (T.symm (C (T q)))
    rw [hT,T.symm_apply_apply,T.symm_apply_apply]
    exact (splitEval_chain d K hK q).symm
  · intro x
    change outL (T.symm (T (inL x))) = x
    rw [T.symm_apply_apply]
    exact splitEval_incl K x
  · intro u
    obtain ⟨q,rfl⟩ := T.surjective u
    change C (T (homL (T.symm (T q)))) + T (homL (T.symm (C (T q)))) =
      T q - T (inL (outL (T.symm (T q))))
    rw [T.symm_apply_apply,hT (homL q),hT q,T.symm_apply_apply,← map_add,← map_sub]
    exact congrArg T (split_deformation d K hK q)
  · intro j x hx
    change T (inL x) ∈ nativeRealCartanGrade (a := a) j
    exact (BQ _ _).mpr (splitIncl_pres_grade _ _ hx)
  · intro j u hu
    obtain ⟨q,rfl⟩ := T.surjective u
    change outL (T.symm (T q)) ∈ realFormsGrade F B j
    rw [T.symm_apply_apply]
    exact splitEval_pres_grade _ K (realPrincipalCurvature_raises P H θ) j ((BQ _ _).mp hu)
  · intro j u hu
    obtain ⟨q,rfl⟩ := T.surjective u
    change T (homL (T.symm (T q))) ∈ nativeRealCartanGrade (a := a) (j-1)
    rw [T.symm_apply_apply]
    exact (BQ _ _).mpr (splitH_lowers_grade _ K (realPrincipalCurvature_raises P H θ) j
      ((BQ _ _).mp hu))

theorem nativeRealCartanRetraction_inc (x : RealFormFamily F B) :
    (nativeRealCartanRetraction P H θ).inc x =
      Finsupp.single 0 (nativeRealSplitFamily P H θ (x,0)) :=
  nativeRealCartan_inclusion_constant P H θ x

end CannasHarness.Smooth.Ch30CartanPrincipal
