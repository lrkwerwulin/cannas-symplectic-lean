import CannasHarness.CodexAIGCVolume
import CannasHarness.CodexAIGCSlices
import CannasHarness.CodexAIGCCohomology
import Mathlib.MeasureTheory.Measure.Comap

/-!
# Circle reduction and the Duistermaat–Heckman local form

Cannas da Silva, §§30.1–30.3. A presentation of a reduced space
includes the embedded level, its restricted action, the principal
bundle projection to the quotient and the descended form.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold ENNReal
open Set MeasureTheory

namespace CannasHarness.Smooth

abbrev UnitTwoSphere := ↥(Metric.sphere (0 : RealCoordinates 3) 1)

/-- Euclidean area on the unit sphere, compatible with the standard
symplectic area form used in §30.1. -/
def unitSphereArea : Measure UnitTwoSphere :=
  Measure.comap (fun p : UnitTwoSphere ↦ p.val) (μHE[2] : Measure (RealCoordinates 3))

/-- Corollary 30.4. The Lebesgue measure on the moment image is
extended by zero outside [−1,1]. -/
def sphereHeightMeasureStatement : Prop :=
  Measure.map (fun p : UnitTwoSphere ↦ p.val (2 : Fin 3)) unitSphereArea =
    ENNReal.ofReal (2 * Real.pi) • (volume : Measure ℝ).restrict (Icc (-1) 1)

variable {E M EZ Z EB B G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace Z] [ChartedSpace EZ Z] [IsManifold 𝓘(ℝ, EZ) ∞ Z]
  [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ, ℝ) ∞ G]
  [CompactSpace G] [ConnectedSpace G]

/-- Real component of the moment map of a circle action. -/
structure IsRealCircleMomentMap (ψ : SmoothAction ℝ G E M) (w : SymplecticForm E M)
    (μ : M → ℝ) : Prop where
  symplectic : ψ.IsSymplectic w
  smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ μ
  invariant : ∀ (g : G) (p : M), μ (ψ.action g p) = μ p
  generates : ∀ (p : M) (v : TangentSpace 𝓘(ℝ, E) p),
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) μ p v = Form.eval₂ w.form p (ψ.fundamental (1 : ℝ) p) v

/-- A smooth presentation of reduction at the stated level. -/
structure CircleReductionAt (ψ : SmoothAction ℝ G E M) (w : SymplecticForm E M)
    (μ : M → ℝ) (t : ℝ) (Z B : Type*)
    {EZ EB : Type*}
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [TopologicalSpace Z] [ChartedSpace EZ Z] [IsManifold 𝓘(ℝ, EZ) ∞ Z]
    [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B] where
  level : ClosedSubmanifold EZ Z E M
  image : range level.inclusion = μ ⁻¹' {t}
  action : SmoothAction ℝ G EZ Z
  restricted : ∀ (g : G) (z : Z), level.inclusion (action.action g z) = ψ.action g (level.inclusion z)
  quotient : Z → B
  principal : IsPrincipalBundle (F := EB) action quotient
  reduced : SymplecticForm EB B
  reduction_equation : IsReducedSymplecticForm (EZ := EZ) level.inclusion quotient w reduced

local instance localCylinderCharts : ChartedSpace (EZ × ℝ) (Z × ℝ) := by
  change ChartedSpace (ModelProd EZ ℝ) (Z × ℝ)
  infer_instance

/-- Lemma 30.6. The map is equivariant, preserves the two-forms,
and intertwines the original moment map with the cylinder coordinate. -/
def equivariantCylinderStatement [CompactSpace Z] (ψ : SmoothAction ℝ G E M)
    (w : SymplecticForm E M) (μ : M → ℝ)
    (R₀ : CircleReductionAt ψ w μ 0 Z B (EZ := EZ) (EB := EB)) (α : Form EZ Z 1) : Prop :=
  IsRealCircleMomentMap ψ w μ → IsProperMap μ → IsNormalizedCircleConnection R₀.action α →
    ∃ (ε : ℝ), 0 < ε ∧
    ∃ e : OpenPartialHomeomorph M (Z × ℝ),
      range R₀.level.inclusion ⊆ e.source ∧
      range (fun z : Z ↦ (z, (0 : ℝ))) ⊆ e.target ∧
      e.target ⊆ {z | |z.2| < ε} ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EZ × ℝ) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, EZ × ℝ) 𝓘(ℝ, E) ∞ e.symm e.target ∧
      (∀ z : Z, e (R₀.level.inclusion z) = (z, 0)) ∧
      (∀ (g : G) (p : M), p ∈ e.source → ψ.action g p ∈ e.source ∧
        e (ψ.action g p) = (R₀.action.action g (e p).1, (e p).2)) ∧
      ∀ p ∈ e.source, (e p).2 = μ p ∧
        (Form.pullback (E := E) e (couplingForm R₀.quotient R₀.reduced α) : Form E M 2) p =
          w.form p

section VaryLevel

variable {EZ' Z' EB' B' : Type*}
  [NormedAddCommGroup EZ'] [NormedSpace ℝ EZ'] [FiniteDimensional ℝ EZ']
  [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [FiniteDimensional ℝ EB']
  [TopologicalSpace Z'] [ChartedSpace EZ' Z'] [IsManifold 𝓘(ℝ, EZ') ∞ Z']
  [TopologicalSpace B'] [ChartedSpace EB' B'] [IsManifold 𝓘(ℝ, EB') ∞ B']

/-- Proposition 30.7. The base curvature β satisfies π*β = dα. -/
def reducedFormsVariationStatement [CompactSpace Z] (ψ : SmoothAction ℝ G E M)
    (w : SymplecticForm E M) (μ : M → ℝ)
    (R₀ : CircleReductionAt ψ w μ 0 Z B (EZ := EZ) (EB := EB))
    (α : Form EZ Z 1) (β : Form EB B 2) : Prop :=
  IsRealCircleMomentMap ψ w μ → IsProperMap μ →
  IsNormalizedCircleConnection R₀.action α →
  Form.pullback (E := EZ) R₀.quotient β = Form.exteriorDerivative α →
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
      ∀ Rt : CircleReductionAt ψ w μ t Z' B' (EZ := EZ') (EB := EB'),
        ∃ f : B' ≃ₘ⟮𝓘(ℝ, EB'), 𝓘(ℝ, EB)⟯ B,
          Form.pullback (E := EB') f (R₀.reduced.form - t • β) = Rt.reduced.form

/-- Theorem 30.8. The real first Chern class of the normalized circle
bundle is represented by −β, and the class of the transported reduced
form is [w₀] + t[−β]. -/
def reducedClassesVariationStatement [CompactSpace Z] (ψ : SmoothAction ℝ G E M)
    (w : SymplecticForm E M) (μ : M → ℝ)
    (R₀ : CircleReductionAt ψ w μ 0 Z B (EZ := EZ) (EB := EB))
    (α : Form EZ Z 1) (β : Form EB B 2) : Prop :=
  IsRealCircleMomentMap ψ w μ → IsProperMap μ →
  IsNormalizedCircleConnection R₀.action α →
  Form.pullback (E := EZ) R₀.quotient β = Form.exteriorDerivative α →
    ∃ (h₀ : R₀.reduced.form ∈ deRhamCocycles EB B univ 2)
      (hβ : -β ∈ deRhamCocycles EB B univ 2),
      let c := deRhamClass (⟨-β, hβ⟩ : deRhamCocycles EB B univ 2)
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
        ∀ Rt : CircleReductionAt ψ w μ t Z' B' (EZ := EZ') (EB := EB'),
          ∃ f : B ≃ₘ⟮𝓘(ℝ, EB), 𝓘(ℝ, EB')⟯ B',
            ∃ ht : Form.pullback (E := EB) f Rt.reduced.form ∈ deRhamCocycles EB B univ 2,
              deRhamClass (⟨Form.pullback (E := EB) f Rt.reduced.form, ht⟩ :
                deRhamCocycles EB B univ 2) =
                deRhamClass (⟨R₀.reduced.form, h₀⟩ : deRhamCocycles EB B univ 2) + t • c

end VaryLevel
end CannasHarness.Smooth
