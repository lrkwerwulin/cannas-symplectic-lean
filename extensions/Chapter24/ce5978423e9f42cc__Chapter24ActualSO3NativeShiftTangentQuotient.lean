import CannasHarness.Chapter24ActualSO3NativeShiftRadical
import Mathlib.Analysis.Normed.Group.Quotient

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
The pointwise reduced alternating form on the actual tangent-vector quotient.
This does not construct a manifold quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000

noncomputable section
open Function Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftTangentQuotient

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter22ActualSO3AxialRiesz
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3SmoothKks
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3NativeShiftRegular
  Chapter24ActualSO3NativeShiftLevelAction Chapter24ActualSO3NativeShiftOrbitImmersionJet
  Chapter24ActualSO3NativeShiftRadical

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

variable {x : Position} {hx : x ≠ 0}
local notation "VShift" => (ActualShiftTangent x)

local instance shiftKernelNormed (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftSpace x) : NormedAddCommGroup (ActualShiftLevelKernel A z) :=
  Submodule.normedAddCommGroup (actualNativeShiftDifferential A z).ker
local instance shiftKernelSpace (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftSpace x) : NormedSpace ℝ (ActualShiftLevelKernel A z) :=
  Submodule.normedSpace (actualNativeShiftDifferential A z).ker

private theorem orbitDerivative_mem_levelKernel (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftSpace x) (hz : actualNativeShiftMoment z = 0) (B : Skew) :
    actualShiftLevelOrbitDerivative A z 1 B ∈ (actualNativeShiftDifferential A z).ker := by
  have h : actualShiftLevelOrbitDerivative A z 1 B ∈
      (actualShiftLevelOrbitDerivative A z 1).toLinearMap.range := ⟨B,rfl⟩
  rw [← actualShiftLevelRadical_ambient_eq_orbit_range A z hz] at h
  obtain ⟨v,_,hv⟩ := h
  change (v : VShift) = actualShiftLevelOrbitDerivative A z 1 B at hv
  rw [← hv]
  exact v.property

/-- The derivative of the actual orbit map, with its value in the true
shifted-level tangent kernel. -/
def actualShiftLevelOrbitInTangent (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftSpace x) (hz : actualNativeShiftMoment z = 0) :
    Skew →ₗ[ℝ] ActualShiftLevelKernel A z :=
  (actualShiftLevelOrbitDerivative A z 1).toLinearMap.codRestrict
    (actualNativeShiftDifferential A z).ker (orbitDerivative_mem_levelKernel A z hz)

theorem actualShiftLevelOrbitInTangent_range_eq_radical
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (hz : actualNativeShiftMoment z = 0) :
    (actualShiftLevelOrbitInTangent A z hz).range = actualShiftLevelRadical A z := by
  ext v
  rw [actualShiftLevelRadical_iff_orbit_generator A z hz v]
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨B,congrArg Subtype.val hB⟩
  · rintro ⟨B,hB⟩
    exact ⟨B,Subtype.ext hB⟩

/-- The actual tangent vector quotient by the genuine orbit directions. -/
abbrev ActualShiftReducedTangent (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (hz : actualNativeShiftMoment z = 0) :=
  ActualShiftLevelKernel A z ⧸ (actualShiftLevelOrbitInTangent A z hz).range

local instance actualOrbitRangeClosed (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (hz : actualNativeShiftMoment z = 0) :
    IsClosed ((actualShiftLevelOrbitInTangent A z hz).range : Set (ActualShiftLevelKernel A z)) :=
  Submodule.closed_of_finiteDimensional _

private theorem twoForm_add_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E [⋀^Fin 2]→L[ℝ] ℝ) (u v w : E) :
    F ![u+v,w] = F ![u,w] + F ![v,w] := by
  have h (s : E) : update ![v,w] (0 : Fin 2) s = (![s,w] : Fin 2 → E) := by
    funext i
    fin_cases i <;> simp
  simpa only [h,ContinuousAlternatingMap.coe_toAlternatingMap] using F.toAlternatingMap.map_update_add ![v,w] (0 : Fin 2) u v

private theorem twoForm_skew {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E [⋀^Fin 2]→L[ℝ] ℝ) (v w : E) :
    F ![w,v] = -F ![v,w] := by
  have h : ((![v,w] : Fin 2 → E) ∘ Equiv.swap 0 1) = ![w,v] := by
    funext i
    fin_cases i <;> rfl
  simpa only [h,ContinuousAlternatingMap.coe_toAlternatingMap] using F.toAlternatingMap.map_swap ![v,w] (i := (0 : Fin 2)) (j := 1) (by decide)

private theorem twoForm_congr_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E [⋀^Fin 2]→L[ℝ] ℝ) (v v' w : E) (h : F ![v-v',w] = 0) :
    F ![v,w] = F ![v',w] := by
  calc
    F ![v,w] = F ![(v-v')+v',w] := by rw [sub_add_cancel]
    _ = F ![v-v',w] + F ![v',w] := twoForm_add_left F _ _ _
    _ = _ := by rw [h,zero_add]

/-- Exact lift independence for both arguments of the original restricted
signed form; no chosen splitting occurs in this statement. -/
theorem actualShiftLevelRestrictedForm_lift_independent
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (hz : actualNativeShiftMoment z = 0) (v v' w w' : ActualShiftLevelKernel A z)
    (hv : (actualShiftLevelOrbitInTangent A z hz).range.mkQ v =
      (actualShiftLevelOrbitInTangent A z hz).range.mkQ v')
    (hw : (actualShiftLevelOrbitInTangent A z hz).range.mkQ w =
      (actualShiftLevelOrbitInTangent A z hz).range.mkQ w') :
    actualShiftLevelRestrictedForm A z ![v,w] = actualShiftLevelRestrictedForm A z ![v',w'] := by
  let O := (actualShiftLevelOrbitInTangent A z hz).range
  let F := actualShiftLevelRestrictedForm A z
  have hL (a b : ActualShiftLevelKernel A z) (h : O.mkQ a = O.mkQ b)
      (c : ActualShiftLevelKernel A z) : F ![a,c] = F ![b,c] := by
    have hsub : a-b ∈ O := (Submodule.Quotient.eq O).mp h
    have hrad : a-b ∈ actualShiftLevelRadical A z := by
      rw [← actualShiftLevelOrbitInTangent_range_eq_radical A z hz]
      exact hsub
    exact twoForm_congr_left F a b c ((actualShiftLevelRadical_mem_iff A z _).mp hrad c)
  calc
    F ![v,w] = F ![v',w] := hL v v' hv w
    _ = -F ![w,v'] := twoForm_skew F w v'
    _ = -F ![w',v'] := congrArg Neg.neg (hL w w' hw v')
    _ = F ![v',w'] := (twoForm_skew F w' v').symm

private theorem exists_section (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (hz : actualNativeShiftMoment z = 0) :
    ∃ S : ActualShiftReducedTangent A z hz →ₗ[ℝ] ActualShiftLevelKernel A z,
      RightInverse S (actualShiftLevelOrbitInTangent A z hz).range.mkQ := by
  let O := (actualShiftLevelOrbitInTangent A z hz).range
  obtain ⟨S,hS⟩ := O.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr O.mkQ_surjective)
  exact ⟨S,LinearMap.congr_fun hS⟩

private def actualShiftTangentLift (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (hz : actualNativeShiftMoment z = 0) :
    ActualShiftReducedTangent A z hz →L[ℝ] ActualShiftLevelKernel A z :=
  (Classical.choose (exists_section A z hz)).toContinuousLinearMap

private theorem actualShiftTangentLift_rightInverse
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (hz : actualNativeShiftMoment z = 0) :
    RightInverse (actualShiftTangentLift A z hz) (actualShiftLevelOrbitInTangent A z hz).range.mkQ :=
  Classical.choose_spec (exists_section A z hz)

/-- Actual continuous alternating two-form on the pointwise quotient. -/
def actualShiftReducedTangentForm
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (hz : actualNativeShiftMoment z = 0) : ActualShiftReducedTangent A z hz [⋀^Fin 2]→L[ℝ] ℝ :=
  (actualShiftLevelRestrictedForm A z).compContinuousLinearMap (actualShiftTangentLift A z hz)

theorem actualShiftReducedTangentForm_mkQ
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (hz : actualNativeShiftMoment z = 0) (v w : ActualShiftLevelKernel A z) :
    actualShiftReducedTangentForm A z hz
        ![(actualShiftLevelOrbitInTangent A z hz).range.mkQ v,
          (actualShiftLevelOrbitInTangent A z hz).range.mkQ w] =
      actualShiftLevelRestrictedForm A z ![v,w] := by
  let O := (actualShiftLevelOrbitInTangent A z hz).range
  let S := actualShiftTangentLift A z hz
  rw [actualShiftReducedTangentForm,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hpair : (S ∘ ![O.mkQ v,O.mkQ w]) = ![S (O.mkQ v),S (O.mkQ w)] := by
    funext i
    fin_cases i <;> rfl
  rw [hpair]
  have hs := actualShiftTangentLift_rightInverse A z hz
  exact actualShiftLevelRestrictedForm_lift_independent A z hz _ _ _ _ (hs _) (hs _)

/-- The original signed form on representatives uniquely determines the
form on this quotient, independent of the section used to construct it. -/
theorem actualShiftReducedTangentForm_unique
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (hz : actualNativeShiftMoment z = 0)
    (F : ActualShiftReducedTangent A z hz [⋀^Fin 2]→L[ℝ] ℝ)
    (hF : ∀ v w : ActualShiftLevelKernel A z,
      F ![(actualShiftLevelOrbitInTangent A z hz).range.mkQ v,
          (actualShiftLevelOrbitInTangent A z hz).range.mkQ w] =
        actualShiftLevelRestrictedForm A z ![v,w]) :
    F = actualShiftReducedTangentForm A z hz := by
  let O := (actualShiftLevelOrbitInTangent A z hz).range
  apply ContinuousAlternatingMap.ext
  intro t
  obtain ⟨v,hv⟩ := O.mkQ_surjective (t 0)
  obtain ⟨w,hw⟩ := O.mkQ_surjective (t 1)
  have ht : t = ![O.mkQ v,O.mkQ w] := by
    funext i
    fin_cases i
    · exact hv.symm
    · exact hw.symm
  rw [ht,hF,actualShiftReducedTangentForm_mkQ]

/-- The genuine descended alternating form has zero left radical. -/
theorem actualShiftReducedTangentForm_nondegenerate
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (hz : actualNativeShiftMoment z = 0) (u : ActualShiftReducedTangent A z hz)
    (hu : ∀ w : ActualShiftReducedTangent A z hz, actualShiftReducedTangentForm A z hz ![u,w] = 0) :
    u = 0 := by
  let O := (actualShiftLevelOrbitInTangent A z hz).range
  obtain ⟨v,rfl⟩ := O.mkQ_surjective u
  have hv : v ∈ actualShiftLevelRadical A z := by
    apply (actualShiftLevelRadical_mem_iff A z v).mpr
    intro w
    have he := hu (O.mkQ w)
    rwa [actualShiftReducedTangentForm_mkQ A z hz v w] at he
  have hO : v ∈ O := by
    change v ∈ (actualShiftLevelOrbitInTangent A z hz).range
    rw [actualShiftLevelOrbitInTangent_range_eq_radical A z hz]
    exact hv
  exact (Submodule.Quotient.mk_eq_zero O).mpr hO

/-- The true reduced tangent is a real plane: ambient dimension 8, actual
shifted normal rank 3, and actual infinitesimal orbit dimension 3. -/
theorem actualShiftReducedTangent_finrank_two
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (hz : actualNativeShiftMoment z = 0) :
    Module.finrank ℝ (ActualShiftReducedTangent A z hz) = 2 := by
  let D := actualNativeShiftDifferential A z
  let J := actualShiftLevelOrbitInTangent A z hz
  have hp : Module.finrank ℝ Position = 3 := finrank_euclideanSpace_fin
  have hcov : Module.finrank ℝ Cov = 3 := by
    let R : Position →L[ℝ] Cov := innerSL ℝ
    have hR : Bijective R := ⟨fun a b h => by
      change rieszCovector a = rieszCovector b at h
      simpa only [rieszVector_covector] using congrArg rieszVector h,
      fun c => ⟨rieszVector c,rieszCovector_vector c⟩⟩
    exact (LinearEquiv.ofBijective R.toLinearMap hR).finrank_eq.symm.trans hp
  have hV : Module.finrank ℝ VShift = 8 := by
    change Module.finrank ℝ ((Position × Cov) × OrthogonalPlane x) = 8
    rw [Module.finrank_prod,Module.finrank_prod,hp,hcov,actualKksModel_finrank_two x hx]
  have hD : D.toLinearMap.range = ⊤ := LinearMap.range_eq_top_of_surjective _
    (actualNativeShiftMoment_zero_regular A z hz)
  have hd : Module.finrank ℝ NativeSkewDual = 3 :=
    actualDualAxialIdentification.toLinearEquiv.finrank_eq.symm.trans hp
  have hker := LinearMap.finrank_range_add_finrank_ker (K := ℝ) (V := ActualShiftTangent x)
    (V₂ := NativeSkewDual) D.toLinearMap
  rw [hD,finrank_top,hd,hV] at hker
  have hJ : Injective J := by
    intro b c hbc
    exact actualShiftLevelOrbitDerivative_injective_at_zero A z hz (congrArg Subtype.val hbc)
  have hdimJ : Module.finrank ℝ J.range = 3 := by
    exact (LinearEquiv.ofInjective J hJ).finrank_eq.symm.trans
      (actualAxialIdentification.toLinearEquiv.finrank_eq.symm.trans hp)
  have hQ := J.range.finrank_quotient_add_finrank
  rw [hdimJ] at hQ
  change 3 + Module.finrank ℝ (ActualShiftLevelKernel A z) = 8 at hker
  change Module.finrank ℝ (ActualShiftReducedTangent A z hz) + 3 =
    Module.finrank ℝ (ActualShiftLevelKernel A z) at hQ
  omega

#print axioms actualShiftLevelOrbitInTangent_range_eq_radical
#print axioms actualShiftLevelRestrictedForm_lift_independent
#print axioms actualShiftReducedTangentForm_mkQ
#print axioms actualShiftReducedTangentForm_unique
#print axioms actualShiftReducedTangentForm_nondegenerate
#print axioms actualShiftReducedTangent_finrank_two

end CannasHarness.Chapter24ActualSO3NativeShiftTangentQuotient
