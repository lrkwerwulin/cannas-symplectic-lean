import CannasHarness.Chapter29IntervalSmoothReduction

/-!
# The literal original interval moment zero level

Transfer the native regular embedded atlas only across the proved equality
of its two subtype predicates. The transfer is the identity on all ambient
C² coordinates, not an abstract diffeomorphic sphere replacement.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Filter
open scoped ContDiff Manifold Classical
namespace CannasHarness.Chapter29IntervalLiteralLevelReduction
open CannasHarness.Smooth
open CannasHarness.Chapter28OneDimensionalFacets
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalGlobalSymplectic
open CannasHarness.Chapter29IntervalFullProductPullback
open CannasHarness.Chapter29IntervalRegularEnergyLevel
open CannasHarness.Chapter29IntervalSmoothReduction

section PredicateTransfer
variable {α E : Type*} [TopologicalSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (P Q : α → Prop) (h : P = Q)

@[reducible] def predicateTransferChartedSpace [cQ : ChartedSpace E (Subtype Q)] :
    ChartedSpace E (Subtype P) := h.symm ▸ cQ

def predicateCast (p : Subtype P) : Subtype Q := ⟨p.val,(congrFun h p.val) ▸ p.property⟩

theorem predicateTransfer_isManifold [ChartedSpace E (Subtype Q)]
    [IsManifold 𝓘(ℝ,E) ∞ (Subtype Q)] :
    letI := predicateTransferChartedSpace (E := E) P Q h
    IsManifold 𝓘(ℝ,E) ∞ (Subtype P) := by
  cases h
  exact inferInstance

theorem predicateCast_contMDiff [ChartedSpace E (Subtype Q)] :
    letI := predicateTransferChartedSpace (E := E) P Q h
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (predicateCast P Q h) := by
  cases h
  exact contMDiff_id

theorem predicateCast_symm_contMDiff [ChartedSpace E (Subtype Q)] :
    letI := predicateTransferChartedSpace (E := E) P Q h
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (predicateCast Q P h.symm) := by
  cases h
  exact contMDiff_id
end PredicateTransfer

theorem originalPredicate_eq (a b : ℝ) :
    (fun z : C2 ↦ z ∈ intervalZeroLevel a b) = (fun z : C2 ↦ energy z = radiusSquared a b) := by
  funext z
  exact propext (mem_originalLevel_iff_energy a b z)

@[reducible] def originalLevelChartedSpace {a b : ℝ} (hab : a < b) :
    ChartedSpace EnergyModel (Level a b) := by
  letI := energyLevelChartedSpace hab
  exact predicateTransferChartedSpace _ _ (originalPredicate_eq a b)

theorem originalLevelIsManifold {a b : ℝ} (hab : a < b) :
    letI := originalLevelChartedSpace hab
    IsManifold 𝓘(ℝ,EnergyModel) ∞ (Level a b) := by
  letI := energyLevelChartedSpace hab
  letI := energyLevelIsManifold hab
  exact predicateTransfer_isManifold _ _ (originalPredicate_eq a b)

theorem originalToEnergy_contMDiff {a b : ℝ} (hab : a < b) :
    letI := energyLevelChartedSpace hab
    letI := originalLevelChartedSpace hab
    ContMDiff 𝓘(ℝ,EnergyModel) 𝓘(ℝ,EnergyModel) ∞ (levelEnergyHomeomorph a b) := by
  letI := energyLevelChartedSpace hab
  exact predicateCast_contMDiff _ _ (originalPredicate_eq a b)

theorem energyToOriginal_contMDiff {a b : ℝ} (hab : a < b) :
    letI := energyLevelChartedSpace hab
    letI := originalLevelChartedSpace hab
    ContMDiff 𝓘(ℝ,EnergyModel) 𝓘(ℝ,EnergyModel) ∞ (levelEnergyHomeomorph a b).symm := by
  letI := energyLevelChartedSpace hab
  exact predicateCast_symm_contMDiff _ _ (originalPredicate_eq a b)

/-- The literal original diagonal-circle orbit projection. -/
def originalProjection (a b : ℝ) : Level a b → OrbitQuotient a b :=
  Quotient.mk (circleSetoid a b)

section Native
variable {a b : ℝ} [hFact : Fact (a < b)]
local notation "hab" => hFact.out
local instance : ChartedSpace EnergyModel (EnergyLevel a b) := energyLevelChartedSpace hab
local instance : IsManifold 𝓘(ℝ,EnergyModel) ∞ (EnergyLevel a b) := energyLevelIsManifold hab
local instance : ChartedSpace EnergyModel (Level a b) := originalLevelChartedSpace hab
local instance : IsManifold 𝓘(ℝ,EnergyModel) ∞ (Level a b) := originalLevelIsManifold hab
local instance : ChartedSpace ℂ (OrbitQuotient a b) := actualOrbitChartedSpace hab
local instance : IsManifold 𝓘(ℝ,ℂ) ∞ (OrbitQuotient a b) := actualOrbit_isManifold hab

theorem originalInclusion_contMDiff :
    ContMDiff 𝓘(ℝ,EnergyModel) 𝓘(ℝ,C2) ∞ (Subtype.val : Level a b → C2) := by
  exact (energyLevelInclusion_contMDiff hab).comp (originalToEnergy_contMDiff hab)

theorem originalProjection_contMDiff :
    ContMDiff 𝓘(ℝ,EnergyModel) 𝓘(ℝ,ℂ) ∞ (originalProjection a b) := by
  exact (energyQuotient_contMDiff (a := a) (b := b)).comp (originalToEnergy_contMDiff hab)

/-- Intrinsic full reduction identity on the LITERAL original moment-zero
subtype, with its inherited embedded smooth atlas. -/
theorem originalFullReduction_value (p : Level a b)
    (u v : TangentSpace 𝓘(ℝ,EnergyModel) p) :
    (Form.pullback (E := EnergyModel) (M := Level a b) (originalProjection a b)
      (actualQuotientSymplecticForm hab).form p) ![u,v] =
    (Form.pullback (E := EnergyModel) (M := Level a b)
      (Subtype.val : Level a b → C2) ambientDifferentialForm p) ![u,v] := by
  have ht := originalToEnergy_contMDiff hab
  have hq := energyQuotient_contMDiff (a := a) (b := b)
  have hj := energyLevelInclusion_contMDiff hab
  have hqchain : mfderiv 𝓘(ℝ,EnergyModel) 𝓘(ℝ,ℂ) (originalProjection a b) p =
      (mfderiv 𝓘(ℝ,EnergyModel) 𝓘(ℝ,ℂ) (energyQuotient a b) (levelEnergyHomeomorph a b p)).comp
        (mfderiv 𝓘(ℝ,EnergyModel) 𝓘(ℝ,EnergyModel) (levelEnergyHomeomorph a b) p) := by
    convert! mfderiv_comp p (hq.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp)) using 1
  have hjchain : mfderiv 𝓘(ℝ,EnergyModel) 𝓘(ℝ,C2) (Subtype.val : Level a b → C2) p =
      (mfderiv 𝓘(ℝ,EnergyModel) 𝓘(ℝ,C2) (Subtype.val : EnergyLevel a b → C2)
        (levelEnergyHomeomorph a b p)).comp
        (mfderiv 𝓘(ℝ,EnergyModel) 𝓘(ℝ,EnergyModel) (levelEnergyHomeomorph a b) p) := by
    convert! mfderiv_comp p (hj.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp)) using 1
  have heq := energyFullReduction_value (levelEnergyHomeomorph a b p)
    (mfderiv 𝓘(ℝ,EnergyModel) 𝓘(ℝ,EnergyModel) (levelEnergyHomeomorph a b) p u)
    (mfderiv 𝓘(ℝ,EnergyModel) 𝓘(ℝ,EnergyModel) (levelEnergyHomeomorph a b) p v)
  unfold Form.pullback at heq ⊢
  rw [hqchain,hjchain]
  convert! heq using 1

theorem originalFullReduction_identity :
    Form.pullback (E := EnergyModel) (M := Level a b) (originalProjection a b)
      (actualQuotientSymplecticForm hab).form =
    Form.pullback (E := EnergyModel) (M := Level a b)
      (Subtype.val : Level a b → C2) ambientDifferentialForm := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hv]
  exact originalFullReduction_value p (v 0) (v 1)
end Native

/-- Public literal-zero-level reduction theorem. Only a<b is required;
there are no supplied smooth projection or reduction hypotheses. -/
theorem actualOriginalLevelReduction_identity {a b : ℝ} (hab : a < b) :
    letI := originalLevelChartedSpace hab
    letI := originalLevelIsManifold hab
    letI := actualOrbitChartedSpace hab
    letI := actualOrbit_isManifold hab
    Form.pullback (E := EnergyModel) (M := Level a b) (originalProjection a b)
      (actualQuotientSymplecticForm hab).form =
    Form.pullback (E := EnergyModel) (M := Level a b)
      (Subtype.val : Level a b → C2) ambientDifferentialForm := by
  letI : Fact (a < b) := ⟨hab⟩
  exact originalFullReduction_identity

end CannasHarness.Chapter29IntervalLiteralLevelReduction
