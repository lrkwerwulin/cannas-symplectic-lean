import CannasHarness.Chapter18NativeLocalFlowGermRepair
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Actual global smooth Euclidean flow from a compactly supported
C-infinity vector field, with the true native local germs supplied by
the accepted signed-Picard construction, not as a new hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeCompactEuclideanFlow
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch06CompactFlowUniformization
open CannasHarness.Smooth.Ch18NativeLocalFlowGermRepair
variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

omit [FiniteDimensional ℝ Q] in
/-- A genuine native vector-bundle section from its actual smooth
Euclidean coefficient, including all derivative orders. -/
theorem coefficient_native_smooth (V : Q → Q) (hV : ContDiff ℝ ∞ V) :
    ContMDiff 𝓘(ℝ,Q) 𝓘(ℝ,Q).tangent ∞
      (fun q ↦ (⟨q,V q⟩ : TangentBundle 𝓘(ℝ,Q) Q)) := by
  change ContMDiff 𝓘(ℝ,Q) 𝓘(ℝ,Q).tangent ∞
    ((tangentBundleModelSpaceDiffeomorph 𝓘(ℝ,Q) (⊤ : ℕ∞)).symm ∘ fun q : Q ↦ (q,V q))
  apply (tangentBundleModelSpaceDiffeomorph 𝓘(ℝ,Q) (⊤ : ℕ∞)).symm.contMDiff.comp
  rw [← modelWithCornersSelf_prod]
  exact (contDiff_id.prodMk hV).contMDiff

/-- No local flow, completeness, uniqueness or uniform radius is an
input. Actual compact support plus actual C-infinity coefficient
suffice for a native globally smooth group of diffeomorphisms. -/
theorem exists_actual_compact_flow (V : Q → Q) (hV : ContDiff ℝ ∞ V)
    (K : Set Q) (hK : IsCompact K) (hzero : ∀ q ∉ K, V q = 0) :
    ∃ ρ : Isotopy Q Q,
      ContDiff ℝ ∞ (fun z : ℝ × Q ↦ ρ.atTime z.1 z.2) ∧
      (∀ t : ℝ, ∀ q : Q, HasDerivAt (fun s : ℝ ↦ ρ.atTime s q) (V (ρ.atTime t q)) t) ∧
      (∀ s t : ℝ, ∀ q : Q, ρ.atTime (s+t) q = ρ.atTime s (ρ.atTime t q)) ∧
      IsMIntegralCurve (I := 𝓘(ℝ,Q)) (fun t ↦ ρ.atTime t 0) V := by
  have hSec := coefficient_native_smooth V hV
  let VF : SmoothVectorField Q Q := ⟨V,hSec⟩
  obtain ⟨ρ,hρ,hGrp⟩ := globalSmoothFlow_of_compactSupport V (hSec.of_le (by simp))
    K hK hzero (fun p ↦ exists_localFlowGerm VF p)
  have hSmooth : ContDiff ℝ ∞ (fun z : ℝ × Q ↦ ρ.atTime z.1 z.2) := by
    have hh := ρ.smooth.comp (contMDiff_snd.prodMk contMDiff_fst)
    have hm : ContMDiff 𝓘(ℝ,ℝ × Q) 𝓘(ℝ,Q) ∞ (fun z : ℝ × Q ↦ ρ.atTime z.1 z.2) := by
      convert! hh using 1 <;> simp +instances only [modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact hm.contDiff
  refine ⟨ρ,hSmooth,?_,hGrp,hρ 0⟩
  intro t q
  have hh := (hρ q t).hasFDerivAt
  change HasFDerivAt (fun s : ℝ ↦ ρ.atTime s q)
    ((1 : ℝ →L[ℝ] ℝ).smulRight (V (ρ.atTime t q))) t at hh
  exact hh.hasDerivAt.congr_deriv (by simp)

end CannasHarness.Chapter28NativeCompactEuclideanFlow
