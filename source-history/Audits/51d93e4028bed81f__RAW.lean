import CannasHarness.Chapter22ActualHW17CoadjointOrbitClosedTwoForm
import CannasHarness.Chapter22ActualHW17CoadjointOrbitTwoFormOverlap

set_option autoImplicit false
set_option warningAsError true
open scoped Manifold ContDiff CannasHarness.Smooth.Ch22HW17.NativeGroup
open CannasHarness.Smooth.Ch22HW17.NativeGroup Set
namespace CannasHarness.Smooth.Ch22HW17.ClosedFormRaw

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

local notation "D" => (E →L[ℝ] ℝ)
local notation "R[" ξ "]" => OrbitHorzAt I ξ (1 : G)
local notation "Q[" ξ "]" => NativeCoadjointOrbit (G := G) I ξ
local notation "𝔤" => GroupLieAlgebra I G

theorem raw_native_closed_form_at_every_point (ξ : D) (q : Q[ξ]) :
    ∃ g : G, nativeOrbitProjection I ξ g = q ∧
      q ∈ (nativeTranslatedOrbitChart I ξ g).source ∧
      (∀ u : R[ξ], (∀ v : R[ξ], actualNativeOrbitPointKksForm I ξ q u v = 0) → u = 0) ∧
      ContDiffOn ℝ ∞ (nativeOrbitChartKksTwoForm I ξ g) (nativeTranslatedOrbitChart I ξ g).target ∧
      ∀ r ∈ (nativeTranslatedOrbitChart I ξ g).target, ∀ w : Fin 3 → R[ξ],
        extDeriv (nativeOrbitChartKksTwoForm I ξ g) r w = 0 := by
  obtain ⟨g,rfl⟩ := nativeOrbitProjection_surjective (G := G) I ξ q
  have hc := homework17_5_actual_native_orbit_closed_twoForm (G := G) I ξ g
  refine ⟨g,rfl,nativeTranslatedOrbitChart_base I ξ g,?_,hc.1,?_⟩
  · intro _ hu
    exact actualNativeOrbitPointKksForm_nondegenerate I ξ _ hu
  · intro r hr w
    simp [hc.2 r hr]

theorem raw_native_closed_form_literally_signed (ξ : D) (g : G) {r : R[ξ]}
    (hr : r ∈ (nativeTranslatedOrbitChart I ξ g).target) (X Y : 𝔤) :
    (nativeOrbitChartKksTwoForm I ξ g r)
      ![nativeOrbitChartGenerator I ξ g r X,nativeOrbitChartGenerator I ξ g r Y] =
    (nativeOrbitValue I ξ ((nativeTranslatedOrbitChart I ξ g).symm r))
      (show E from (⁅X,Y⁆ : 𝔤)) :=
  nativeOrbitChartKksTwoForm_generator I ξ g hr X Y

theorem raw_native_closed_form_transforms (ξ : D) (g h : G) {r : R[ξ]}
    (hr : r ∈ ((nativeTranslatedOrbitChart I ξ g).symm.trans
      (nativeTranslatedOrbitChart I ξ h)).source) (u v : R[ξ]) :
    let τ : R[ξ] → R[ξ] := (nativeTranslatedOrbitChart I ξ h) ∘ (nativeTranslatedOrbitChart I ξ g).symm
    nativeOrbitChartKksTwoForm I ξ g r ![u,v] =
      nativeOrbitChartKksTwoForm I ξ h (τ r) ![fderiv ℝ τ r u,fderiv ℝ τ r v] :=
  nativeOrbitChartKksTwoForm_overlap I ξ g h hr u v

#print axioms raw_native_closed_form_at_every_point
#print axioms raw_native_closed_form_literally_signed
#print axioms raw_native_closed_form_transforms
end CannasHarness.Smooth.Ch22HW17.ClosedFormRaw
