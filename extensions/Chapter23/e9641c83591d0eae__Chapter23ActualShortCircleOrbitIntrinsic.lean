import CannasHarness.Chapter23ActualAddCircleAtlas
import CannasHarness.Chapter23ActualShortCircleOrbitDerivative

/-! Cannas §23.2, PDF p.151 b010. The same shortened-circle orbit map is
smooth in the genuine interval smooth atlas and its intrinsic manifold
differential is injective. No stock `IsImmersion` or full embedded orbit
claim is made here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Chapter23CircleOrbitPeriod
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

variable {M : Type*} [TopologicalSpace M] [T2Space M]
variable (P : ℝ) [AddAction (AddCircle P) M] [ContinuousVAdd (AddCircle P) M]
local notation "IR" => 𝓘(ℝ,ℝ)

omit [TopologicalSpace M] [T2Space M] [ContinuousVAdd (AddCircle P) M] in
private theorem actualShortOrbit_period_pos (hP : 0 < P) (x : M)
    [Finite (pointStabilizer P x)] : 0 < shortenedOrbitPeriod P x :=
  div_pos hP (Nat.cast_pos.mpr Nat.card_pos)

/-- The same genuine (P/n)-circle with the stock inverse interval atlas. -/
@[reducible]
def actualShortOrbitChartedSpace (hP : 0 < P) (x : M)
    [Finite (pointStabilizer P x)] : ChartedSpace ℝ (AddCircle (shortenedOrbitPeriod P x)) :=
  actualAddCircleChartedSpace (shortenedOrbitPeriod P x) (actualShortOrbit_period_pos P hP x)

omit [TopologicalSpace M] [T2Space M] [ContinuousVAdd (AddCircle P) M] in
theorem actualShortOrbit_atlas_isManifold (hP : 0 < P) (x : M)
    [Finite (pointStabilizer P x)] :
    letI := actualShortOrbitChartedSpace P hP x
    IsManifold IR ∞ (AddCircle (shortenedOrbitPeriod P x)) :=
  actualAddCircle_isManifold (shortenedOrbitPeriod P x) (actualShortOrbit_period_pos P hP x)

/-- The previous actual orbit homeomorphism followed by the same subspace
inclusion, not a separately chosen map. -/
def actualShortOrbitAmbient (hP : 0 < P) (x : M) [Finite (pointStabilizer P x)]
    (q : AddCircle (shortenedOrbitPeriod P x)) : M :=
  (actualShortOrbitHomeo P hP x q : M)

theorem actualShortOrbitAmbient_preferred_coordinates (hP : 0 < P) (x : M)
    [Finite (pointStabilizer P x)] (q : AddCircle (shortenedOrbitPeriod P x)) :
    letI := actualShortOrbitChartedSpace P hP x
    actualShortOrbitAmbient P hP x ∘ (extChartAt IR q).symm =
      shortCircleOrbitInRealChart P hP x (extChartAt IR q q) := by
  letI := actualShortOrbitChartedSpace P hP x
  rw [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)

theorem actualShortOrbitAmbient_contMDiff (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] :
    letI := actualShortOrbitChartedSpace P hP x
    ContMDiff IR IM ∞ (actualShortOrbitAmbient P hP x) := by
  letI := actualShortOrbitChartedSpace P hP x
  intro q
  apply contMDiffAt_iff_source.mpr
  rw [actualShortOrbitAmbient_preferred_coordinates P hP x q]
  exact ((actual_short_circle_orbit_chart_derivative P hP hA x
    (extChartAt IR q q)).1.contMDiffAt).contMDiffWithinAt

/-- Literal chain formula comparing the ambient intrinsic derivative to the
previous actual real-chart derivative. -/
theorem actualShortOrbitAmbient_mfderiv_factor (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] (q : AddCircle (shortenedOrbitPeriod P x)) :
    letI := actualShortOrbitChartedSpace P hP x
    let e := extChartAt IR q
    mfderiv IR IM (actualShortOrbitAmbient P hP x) q =
      (mfderiv IR IM (shortCircleOrbitInRealChart P hP x (e q)) (e q)).comp
        (mfderiv IR IR e q) := by
  letI := actualShortOrbitChartedSpace P hP x
  letI := actualShortOrbit_atlas_isManifold P hP x
  let e := extChartAt IR q
  let F := actualShortOrbitAmbient P hP x
  let G := shortCircleOrbitInRealChart P hP x (e q)
  have hG : F ∘ e.symm = G := actualShortOrbitAmbient_preferred_coordinates P hP x q
  have hnear : ((F ∘ e.symm) ∘ e) =ᶠ[𝓝 q] F :=
    Filter.eventuallyEq_of_mem (extChartAt_source_mem_nhds (I:=IR) q) fun y hy =>
      congrArg F (e.left_inv hy)
  rw [hG] at hnear
  have hcont : ContMDiff IR IM ∞ G :=
    (actual_short_circle_orbit_chart_derivative P hP hA x (e q)).1
  have he : MDifferentiableAt IR IR e q :=
    mdifferentiableAt_extChartAt (I:=IR) (mem_chart_source ℝ q)
  calc
    mfderiv IR IM F q = mfderiv IR IM (G ∘ e) q :=
      (hnear.mfderiv_eq (I:=IR) (I':=IM)).symm
    _ = (mfderiv IR IM G (e q)).comp (mfderiv IR IR e q) :=
      mfderiv_comp q (hcont.mdifferentiableAt (by simp)) he

/-- The ambient orbit map has injective manifold differential at every
point of the genuine shortened-period quotient. -/
theorem actualShortOrbitAmbient_mfderiv_injective (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] (q : AddCircle (shortenedOrbitPeriod P x)) :
    letI := actualShortOrbitChartedSpace P hP x
    Injective (mfderiv IR IM (actualShortOrbitAmbient P hP x) q) := by
  letI := actualShortOrbitChartedSpace P hP x
  letI := actualShortOrbit_atlas_isManifold P hP x
  let e := extChartAt IR q
  have h₁ : Injective (mfderiv IR IM (shortCircleOrbitInRealChart P hP x (e q)) (e q)) :=
    (actual_short_circle_orbit_chart_derivative P hP hA x (e q)).2.1
  have h₂ : Injective (mfderiv IR IR e q) :=
    (isInvertible_mfderiv_extChartAt (I:=IR) (x:=q) (mem_extChartAt_source q)).injective
  rw [actualShortOrbitAmbient_mfderiv_factor P hP hA x q]
  exact h₁.comp h₂

#print axioms actualShortOrbit_atlas_isManifold
#print axioms actualShortOrbitAmbient_preferred_coordinates
#print axioms actualShortOrbitAmbient_contMDiff
#print axioms actualShortOrbitAmbient_mfderiv_factor
#print axioms actualShortOrbitAmbient_mfderiv_injective
end CannasHarness.Smooth.Chapter23CircleOrbitPeriod
