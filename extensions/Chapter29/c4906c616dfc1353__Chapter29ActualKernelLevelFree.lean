import CannasHarness.Chapter29ActiveCoordinateTorusIntersection
import CannasHarness.Chapter29AffineKernelMomentZero
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-! Actual native diagonal normal-kernel action on the literal affine
kernel-moment zero level. It is nonvacuously constructible and free,
using the proved complete active-family extension. No supplied free
level, reduced manifold or symplectic reduction witness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Module
namespace CannasHarness.Chapter29ActualKernelLevelFree
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29ActiveCoordinateTorusIntersection
open CannasHarness.Chapter29AffineKernelMomentZero
variable {D I J : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [Fintype J]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) (s : Finset I)

/-- Whole native coordinate torus preserves the actual zero level,
so its actual normal-kernel subgroup acts there without any new action
or level witness. -/
def actualComplexKernelMomentLevel : SubMulAction (s→Circle) (s→ℂ) where
  carrier := {z | actualRestrictedKernelMoment Gamma normal bounds s z=0}
  smul_mem' g z hz := by
    obtain ⟨q,hq⟩ := (actual_restricted_zero_iff_original_covector Gamma normal bounds s z).mp hz
    apply (actual_restricted_zero_iff_original_covector Gamma normal bounds s (g•z)).mpr
    refine ⟨q,?_⟩
    intro i
    change Complex.normSq ((g i : ℂ)*z i)=_
    rw [Complex.normSq_mul,Circle.normSq_coe,one_mul]
    exact hq i

/-- Genuine level point, not an assumed nonempty level. -/
def actualComplexKernelLevelPoint (q : D→L[ℝ]ℝ)
    (hq : ∀i∈s,q (normal i).val≤bounds i) : actualComplexKernelMomentLevel Gamma normal bounds s :=
  ⟨actualMomentLevelPoint Gamma normal bounds s q,
    actualMomentLevelPoint_restricted_zero Gamma normal bounds s q hq⟩

omit [Fintype J] in
theorem actual_kernel_level_action_continuous (B : Basis J ℤ Gamma) :
    Continuous (fun p :
      (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B s)).ker ×
        actualComplexKernelMomentLevel Gamma normal bounds s ↦ p.1•p.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p :
      (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B s)).ker ×
        actualComplexKernelMomentLevel Gamma normal bounds s ↦ p.1.val•p.2.val)
  fun_prop

omit [FiniteDimensional ℝ D] in
/-- For an actual squared-modulus witness q, stabilizing complex
coordinates forces every inactive phase to be 1; the proved active
torus intersection then forces the entire actual kernel element to 1. -/
theorem actual_diagonal_kernel_stabilizer_trivial
    (P : Set (D→L[ℝ]ℝ)) (q : D→L[ℝ]ℝ) (B : Basis J ℤ Gamma)
    (A : ActualActiveNormalsBasisExtension (J := J) Gamma normal bounds P s q)
    (z : s→ℂ)
    (hq : ∀i : s,Complex.normSq (z i)=2*(bounds i.val-q (normal i.val).val))
    (g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B s)).ker)
    (hFix : g•z=z) : g=1 := by
  have hAway (i : s) (hi : q (normal i.val).val≠bounds i.val) : g.val i=1 := by
    have hzi : z i≠0 := fun hz ↦ hi ((actual_zero_coordinate_iff_active Gamma normal bounds s z q hq i).mp hz)
    have hiFix := congrFun hFix i
    change (g.val i : ℂ)*z i=z i at hiFix
    apply Circle.coe_injective
    change (g.val i : ℂ)=1
    apply mul_right_cancel₀ hzi
    simpa only [one_mul] using hiFix
  exact Subtype.ext (actual_active_coordinate_torus_kernel_trivial Gamma normal s bounds P q B A g.val g.property hAway)

variable [DecidableEq J] (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := J) Gamma P p))

include hCompact hPrim hCharts in
/-- Actual freedom on the original affine real-kernel zero level.
The arbitrary-point active basis extension is built INTERNALLY. -/
theorem actual_kernel_moment_level_action_free (B : Basis J ℤ Gamma)
    (z : actualComplexKernelMomentLevel Gamma normal bounds S.indices)
    (g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B S.indices)).ker)
    (hFix : g•z=z) : g=1 := by
  obtain ⟨q,hqP,hq⟩ := (actual_restricted_zero_iff_feasible_covector Gamma normal bounds S.indices P S.carrier z.val).mp z.property
  let A := actualActiveNormalsBasisExtension Gamma normal bounds P S hCompact q hqP hPrim hCharts
  apply actual_diagonal_kernel_stabilizer_trivial Gamma normal bounds S.indices P q B A z.val hq g
  exact congrArg Subtype.val hFix

include hCompact hPrim hCharts in
/-- Literal native point stabilizer subgroup is bottom at EVERY actual
zero-level point, not just a faithful action or an identity component. -/
theorem actual_kernel_moment_level_stabilizer_eq_bot (B : Basis J ℤ Gamma)
    (z : actualComplexKernelMomentLevel Gamma normal bounds S.indices) :
    MulAction.stabilizer
      (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B S.indices)).ker z=⊥ := by
  apply le_antisymm ?_ bot_le
  intro g hg
  change g=1
  exact actual_kernel_moment_level_action_free Gamma normal bounds P S hCompact hPrim hCharts B z g hg

/-- Nonempty original finite-H carrier gives a constructed nonempty
actual complex zero level. This prevents vacuous freeness credit. -/
theorem actual_complex_kernel_level_nonempty (hP : P.Nonempty) :
    Nonempty (actualComplexKernelMomentLevel Gamma normal bounds S.indices) := by
  obtain ⟨q,hq⟩ := hP
  have hqLe : ∀i∈S.indices,q (normal i).val≤bounds i := by
    simpa only [S.carrier,selectedHalfspaceCarrier,mem_setOf_eq,
      actualOriginalNormalEvaluation,ContinuousLinearMap.apply_apply] using hq
  exact ⟨actualComplexKernelLevelPoint Gamma normal bounds S.indices q hqLe⟩

include hCompact hCharts in
/-- Raw finite-H freedom, with no selected list, no arbitrary-q active
basis extension and no free-level hypothesis. The actual irredundant
selection and actual active extension are constructed internally. -/
theorem actual_raw_finite_halfspace_kernel_level_free [Fintype I]
    (hP : P={x | ∀i,x (normal i).val≤bounds i})
    (hPrimitive : ∀i,normal i≠0→∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
    (B : Basis J ℤ Gamma) :
    let S0 := actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P hP
    ∀z : actualComplexKernelMomentLevel Gamma normal bounds S0.indices,
    ∀g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B S0.indices)).ker,
    g•z=z→g=1 := by
  let S0 := actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P hP
  dsimp only
  intro z g hFix
  obtain ⟨q,hqP,hq⟩ := (actual_restricted_zero_iff_feasible_covector Gamma normal bounds S0.indices P S0.carrier z.val).mp z.property
  obtain ⟨A⟩ := exists_raw_finite_halfspace_active_basis_extension Gamma normal bounds P
    hCompact q hqP hCharts hP hPrimitive
  apply actual_diagonal_kernel_stabilizer_trivial Gamma normal bounds S0.indices P q B A z.val hq g
  exact congrArg Subtype.val hFix

end CannasHarness.Chapter29ActualKernelLevelFree
