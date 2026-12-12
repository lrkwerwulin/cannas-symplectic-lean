import CannasHarness.Chapter29OriginalResidualTorusAction
import CannasHarness.Chapter29ActiveCoordinateTorusIntersection
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
namespace CannasHarness.Chapter29OriginalResidualActiveStabilizer
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29ActiveCoordinateTorusIntersection
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalFullTorusQuotientAction
open CannasHarness.Chapter29OriginalResidualTorusAction
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
local notation "N0" => OriginalNativeKernel Gamma normal Z0 S.indices
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "TD" => (S.indices→Circle)
local notation "TR" => (Fin n→Circle)
local notation "act" => actualFullTorusQuotientAction Gamma normal bounds Z0 P S
local notation "rot" => actualKernelZeroRotation Gamma normal bounds S.indices
local notation "secT" => actualResidualTorusSection Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "prT" => actualResidualTorusProjection Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "resAct" => actualResidualTorusAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

/-- The actual residual action, kept on the IDENTICAL original
orbit quotient with no replacement action or local model. -/
@[reducible] def actualOriginalResidualMulAction : MulAction TR Q0 where
  smul := resAct
  one_smul b := by
    change act (secT 1) b=b
    rw [map_one]
    exact actualFullTorusQuotientAction_one Gamma normal bounds Z0 P S b
  mul_smul t u b := by
    change act (secT (t*u)) b=act (secT t) (act (secT u) b)
    rw [map_mul]
    exact actualFullTorusQuotientAction_mul Gamma normal bounds Z0 P S _ _ _

/-- The LITERAL residual stabilizer subgroup, not an identity component. -/
def actualOriginalResidualStabilizer (b : Q0) : Subgroup TR :=
  letI := actualOriginalResidualMulAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
  MulAction.stabilizer TR b

theorem actualOriginalResidualStabilizer_mem (b : Q0) (t : TR) :
    t∈actualOriginalResidualStabilizer Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts b↔
      resAct t b=b := Iff.rfl

omit [FiniteDimensional ℝ D] in
/-- The COMPLETE active coordinate torus in the original ambient
phase group: every inactive coordinate is literally 1. -/
def actualOriginalActiveCoordinateTorus (xi : D→L[ℝ]ℝ) : Subgroup TD where
  carrier := {g | ∀i : S.indices,xi (normal i.val).val≠bounds i.val→g i=1}
  one_mem' := by intro i _;rfl
  mul_mem' := by
    intro a b ha hb i hi
    change a i*b i=1
    rw [ha i hi,hb i hi,one_mul]
  inv_mem' := by
    intro a ha i hi
    change (a i)⁻¹=1
    rw [ha i hi,inv_one]
local notation "AA" => actualOriginalActiveCoordinateTorus Gamma normal bounds P S
local notation "HH" => actualOriginalResidualStabilizer Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts

/-- Original coordinate vanishing is equivalent to ACTUAL affine
activity at the SAME quotient moment value, including all boundary strata. -/
theorem actualOriginalLevel_zero_iff_residual_active (z : Z) (i : S.indices) :
    z.val i=0↔muQ (pi0 z) (normal i.val).val=bounds i.val :=
  actual_zero_coordinate_iff_active Gamma normal bounds S.indices z.val (muQ (pi0 z))
    (actualResidualAmbientMoment_level_norms Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z) i

/-- Exact stabilizers of ORIGINAL level representatives under the
whole coordinate torus are the complete actual active groups. -/
theorem actualOriginalActiveCoordinateTorus_iff_rotation_fix (z : Z) (g : TD) :
    g∈AA (muQ (pi0 z))↔rot g z=z := by
  constructor
  · intro h
    apply Subtype.ext
    funext i
    change (g i : ℂ)*z.val i=z.val i
    by_cases hi : z.val i=0
    · rw [hi,mul_zero]
    · have he := h i (fun he↦hi ((actualOriginalLevel_zero_iff_residual_active Gamma normal bounds
        Z0 R0 h0 P S hCompact q hq hPrim hCharts z i).mpr he))
      rw [he,Circle.coe_one,one_mul]
  · intro h i hi
    have hz : z.val i≠0 := fun he↦hi ((actualOriginalLevel_zero_iff_residual_active Gamma normal bounds
        Z0 R0 h0 P S hCompact q hq hPrim hCharts z i).mp he)
    have he := congrArg (fun x : Z↦x.val i) h
    change (g i : ℂ)*z.val i=z.val i at he
    apply Circle.coe_injective
    apply mul_right_cancel₀ hz
    simpa only [Circle.coe_one,one_mul] using he

/-- At EVERY point of the actual quotient, its full residual
stabilizer is precisely the image of the actual active coordinate
torus under the SAME residual projection. No regularity/connected
stabilizer/supplied local chart is assumed. -/
theorem actualOriginalResidualStabilizer_eq_active_torus_image (b : Q0) :
    HH b=(AA (muQ b)).map prT := by
  obtain ⟨z,rfl⟩ := actualOriginalZeroQuotientProjection_surjective Gamma normal bounds Z0 P S b
  ext t
  rw [actualOriginalResidualStabilizer_mem]
  constructor
  · intro hFix
    change pi0 (rot (secT t) z)=pi0 z at hFix
    obtain ⟨a,ha⟩ := Quotient.exact hFix
    change rot a.val z=rot (secT t) z at ha
    let g : TD := a.val⁻¹*secT t
    have hgFix : rot g z=z := by
      change rot (a.val⁻¹*secT t) z=z
      rw [actualKernelZeroRotation_mul,←ha,←actualKernelZeroRotation_mul,inv_mul_cancel,
        actualKernelZeroRotation_one]
    have haK : a.val∈(prT).ker := by
      rw [actualResidualTorusProjection_kernel Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts]
      exact a.property
    have ha1 : prT a.val=1 := haK
    refine ⟨g,(actualOriginalActiveCoordinateTorus_iff_rotation_fix Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts z g).mpr hgFix,?_⟩
    change prT (a.val⁻¹*secT t)=t
    rw [map_mul,map_inv,ha1,inv_one,one_mul,actualResidualTorusProjection_section]
  · rintro ⟨g,hg,rfl⟩
    rw [←actualResidualTorusAction_factor]
    change pi0 (rot g z)=pi0 z
    rw [(actualOriginalActiveCoordinateTorus_iff_rotation_fix Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts z g).mp hg]

/-- The residual projection has TRIVIAL kernel on the genuine active
coordinate torus. The full active family extends one actual basis
by the checked geometry; independence is not assumed here. -/
theorem actualOriginalActiveCoordinateTorus_ker_trivial (xi : D→L[ℝ]ℝ) (hxi : xi∈P)
    (g : TD) (hg : g∈AA xi) (he : prT g=1) : g=1 := by
  let A := actualActiveNormalsBasisExtension Gamma normal bounds P S hCompact xi hxi hPrim hCharts
  let G0 := actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts
  exact actual_active_coordinate_torus_kernel_trivial Gamma normal S.indices bounds P xi G0.basis A g he hg

/-- The actual projection restricted to the WHOLE active torus is an
isomorphism onto the WHOLE original residual stabilizer. -/
def actualOriginalActiveTorusStabilizerEquiv (b : Q0) : AA (muQ b)≃*HH b := by
  let F : AA (muQ b)→*HH b := ((prT).comp (AA (muQ b)).subtype).codRestrict (HH b) (by
    intro g
    rw [actualOriginalResidualStabilizer_eq_active_torus_image Gamma normal bounds Z0 R0 h0 P S
       hCompact q hq hPrim hCharts b]
    exact ⟨g.val,g.property,rfl⟩)
  apply MulEquiv.ofBijective F
  constructor
  · intro g h he
    have hePr : prT g.val=prT h.val := congrArg (fun a : HH b↦a.val) he
    have he' : prT (g.val/h.val)=1 := by
      rw [map_div,hePr,div_self']
    have hb : muQ b∈P := by
      have hImg := actualOriginalResidualMoment_image Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
      exact (congrArg (fun T : Set (D→L[ℝ]ℝ)↦muQ b∈T) hImg).mp ⟨b,rfl⟩
    have hDiv := actualOriginalActiveCoordinateTorus_ker_trivial Gamma normal bounds P S
      hCompact q hq hPrim hCharts (muQ b) hb (g.val/h.val)
      ((AA (muQ b)).div_mem g.property h.property) he'
    exact Subtype.ext (div_eq_one.mp hDiv)
  · intro t
    have hMap := actualOriginalResidualStabilizer_eq_active_torus_image Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts b
    have ht : t.val∈(AA (muQ b)).map prT :=
      (congrArg (fun T : Subgroup TR↦t.val∈T) hMap).mp t.property
    obtain ⟨g,hg,he⟩ := ht
    exact ⟨⟨g,hg⟩,Subtype.ext he⟩

theorem actualOriginalActiveTorusStabilizerEquiv_value (b : Q0) (g : AA (muQ b)) :
    (actualOriginalActiveTorusStabilizerEquiv Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b g).val=
      prT g.val := rfl
end CannasHarness.Chapter29OriginalResidualActiveStabilizer
