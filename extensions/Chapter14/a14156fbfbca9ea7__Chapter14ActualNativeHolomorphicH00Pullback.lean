import CannasHarness.Chapter14ActualNativeBarScalarPullback

/-!
# The actual native degree-zero Dolbeault pullback

The verified pullback carries actual scalar cycles to cycles. Its
descent is on the existing ker/im quotient in bidegree (0,0). The
class formula determines it uniquely, and the original holomorphic
scalar equivalence identifies it with precomposition.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1280000
noncomputable section

open Function ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter14ActualComplexification

section Pullback
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)

def cxActualNativeDolbeaultZeroCyclePullback (g : M → N) (hg : ContMDiff IC JC ∞ g) :
    cxActualNativeDolbeaultCycles F N 0 0 →ₗ[ℂ] cxActualNativeDolbeaultCycles E M 0 0 where
  toFun u := ⟨cxActualNativePullbackZero E M F N g hg u.val,
    cx_actual_native_holomorphic_pullback_zero_preserves_cycles E M F N g hg u⟩
  map_add' u v := Subtype.ext ((cxActualNativePullbackZero E M F N g hg).map_add u.val v.val)
  map_smul' c u := Subtype.ext ((cxActualNativePullbackZero E M F N g hg).map_smul c u.val)

def cxActualNativeDolbeaultH00Pullback (g : M → N) (hg : ContMDiff IC JC ∞ g) :
    cxActualNativeDolbeaultCohomology F N 0 0 →ₗ[ℂ] cxActualNativeDolbeaultCohomology E M 0 0 :=
  (cxActualNativeDolbeaultClass E M 0 0).comp
    ((cxActualNativeDolbeaultZeroCyclePullback E M F N g hg).comp
      (cxActualNativeZeroCycleClassEquiv F N).symm.toLinearMap)

theorem cx_actual_native_h00_pullback_class (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (u : cxActualNativeDolbeaultCycles F N 0 0) :
    cxActualNativeDolbeaultH00Pullback E M F N g hg (cxActualNativeDolbeaultClass F N 0 0 u) =
      cxActualNativeDolbeaultClass E M 0 0 (cxActualNativeDolbeaultZeroCyclePullback E M F N g hg u) :=
  congrArg (fun v : cxActualNativeDolbeaultCycles F N 0 0 =>
    cxActualNativeDolbeaultClass E M 0 0 (cxActualNativeDolbeaultZeroCyclePullback E M F N g hg v))
    ((cxActualNativeZeroCycleClassEquiv F N).symm_apply_apply u)

theorem cx_actual_native_h00_pullback_unique (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (L : cxActualNativeDolbeaultCohomology F N 0 0 →ₗ[ℂ] cxActualNativeDolbeaultCohomology E M 0 0)
    (hL : ∀ u : cxActualNativeDolbeaultCycles F N 0 0, L (cxActualNativeDolbeaultClass F N 0 0 u) =
      cxActualNativeDolbeaultClass E M 0 0 (cxActualNativeDolbeaultZeroCyclePullback E M F N g hg u)) :
    L = cxActualNativeDolbeaultH00Pullback E M F N g hg := by
  apply LinearMap.ext
  intro u
  obtain ⟨v,rfl⟩ := cx_actual_native_dolbeault_class_surjective F N 0 0 u
  exact (hL v).trans (cx_actual_native_h00_pullback_class E M F N g hg v).symm

theorem cx_actual_native_h00_scalar_read_class (u : cxActualNativeDolbeaultCycles E M 0 0) :
    ((cxActualNativeHolomorphicDegreeZeroEquiv E M).symm (cxActualNativeDolbeaultClass E M 0 0 u)).val =
      cxActualNativeZeroValue E M u.val.val :=
  congrArg (fun v : cxActualNativeDolbeaultCycles E M 0 0 => cxActualNativeZeroValue E M v.val.val)
    ((cxActualNativeZeroCycleClassEquiv E M).symm_apply_apply u)

theorem cx_actual_native_h00_pullback_scalar (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (u : cxActualNativeDolbeaultCohomology F N 0 0) :
    ((cxActualNativeHolomorphicDegreeZeroEquiv E M).symm
      (cxActualNativeDolbeaultH00Pullback E M F N g hg u)).val =
      ((cxActualNativeHolomorphicDegreeZeroEquiv F N).symm u).val ∘ g := by
  obtain ⟨v,rfl⟩ := cx_actual_native_dolbeault_class_surjective F N 0 0 u
  rw [cx_actual_native_h00_pullback_class, cx_actual_native_h00_scalar_read_class,
    cx_actual_native_h00_scalar_read_class]
  exact cx_actual_native_pullback_zero_value E M F N g hg v.val

end Pullback

section Functoriality
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]

theorem cx_actual_native_h00_pullback_id :
    cxActualNativeDolbeaultH00Pullback E M E M id contMDiff_id = LinearMap.id := by
  apply LinearMap.ext
  intro u
  apply (cxActualNativeHolomorphicDegreeZeroEquiv E M).symm.injective
  apply Subtype.ext
  simp only [cx_actual_native_h00_pullback_scalar, LinearMap.id_apply, Function.comp_id]

variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]
variable (G P : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]
    [IsScalarTower ℝ ℂ G] [FiniteDimensional ℝ G] [TopologicalSpace P] [ChartedSpace G P]
    [IsManifold 𝓘(ℂ,G) ∞ P]

theorem cx_actual_native_h00_pullback_comp (g : M → N) (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g)
    (h : N → P) (hh : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,G) ∞ h) :
    cxActualNativeDolbeaultH00Pullback E M G P (h ∘ g) (hh.comp hg) =
      (cxActualNativeDolbeaultH00Pullback E M F N g hg).comp
        (cxActualNativeDolbeaultH00Pullback F N G P h hh) := by
  apply LinearMap.ext
  intro u
  apply (cxActualNativeHolomorphicDegreeZeroEquiv E M).symm.injective
  apply Subtype.ext
  simp only [cx_actual_native_h00_pullback_scalar, LinearMap.comp_apply, Function.comp_assoc]

end Functoriality

#print axioms cxActualNativeDolbeaultZeroCyclePullback
#print axioms cxActualNativeDolbeaultH00Pullback
#print axioms cx_actual_native_h00_pullback_class
#print axioms cx_actual_native_h00_pullback_unique
#print axioms cx_actual_native_h00_scalar_read_class
#print axioms cx_actual_native_h00_pullback_scalar
#print axioms cx_actual_native_h00_pullback_id
#print axioms cx_actual_native_h00_pullback_comp

end CannasHarness.Chapter14ActualComplexification
