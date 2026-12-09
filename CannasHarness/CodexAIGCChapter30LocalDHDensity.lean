import CannasHarness.CodexAIGCChapter30ReducedVolumePolynomial

/-! Cannas da Silva, Lecture 30, PDF p. 203, b001, b006 and b008–b017.
Statement about the genuine Liouville pushforward in an actual normal-form
cylinder. No change of variables or fiber integration is proved. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Module
open scoped Manifold ContDiff ENNReal

namespace CannasHarness.Smooth.Ch30LocalDHDensity
open Ch17IntegratedAdjoint Ch17TopFormLinearity Ch17CompactTopIntegral
  Ch17HodgeOverlap Ch17TopFormChartIntegral Ch30ReducedVolume

/-- The period-one convention, abstractly realizing t ↦ exp(2πit).
Its infinitesimal generator is 1 in precisely the tangent coordinates
of the action. The kernel excludes multiple covers or the 2π convention. -/
structure PeriodOneCircleCoordinates (G : Type*) [CommGroup G] [TopologicalSpace G]
    [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ, ℝ) ∞ G] where
  exponential : Multiplicative ℝ →* G
  onto : Function.Surjective exponential
  kernel_int : ∀ t : ℝ, exponential (Multiplicative.ofAdd t) = 1 ↔
    ∃ j : ℤ, (j : ℝ) = t
  smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
    (fun t : ℝ => exponential (Multiplicative.ofAdd t))
  derivative_one : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
    (fun t : ℝ => exponential (Multiplicative.ofAdd t)) 0 : ℝ →L[ℝ] ℝ) (1 : ℝ) = (1 : ℝ)

private def frame (d : ℕ) : Basis (Fin d) ℝ (RealCoordinates d) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

abbrev ReducedModel (m : ℕ) := RealCoordinates (2*m)
abbrev LevelModel (m : ℕ) := RealCoordinates (2*m+1)
abbrev AmbientModel (m : ℕ) := RealCoordinates (2*(m+1))

variable {m : ℕ} {X Z B G : Type*}
  [TopologicalSpace X] [ChartedSpace (AmbientModel m) X]
  [IsManifold 𝓘(ℝ, AmbientModel m) ∞ X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z]
  [IsManifold 𝓘(ℝ, LevelModel m) ∞ Z] [T2Space Z] [CompactSpace Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B]
  [IsManifold 𝓘(ℝ, ReducedModel m) ∞ B] [T2Space B] [CompactSpace B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ, ℝ) ∞ G]
  [CompactSpace G] [ConnectedSpace G]

variable {ψ : SmoothAction ℝ G (AmbientModel m) X}
  {w : SymplecticForm (AmbientModel m) X} {moment : X → ℝ}

abbrev Reduction (t : ℝ) :=
  CircleReductionAt ψ w moment t Z B (EZ := LevelModel m) (EB := ReducedModel m)

private local instance productCharts : ChartedSpace (LevelModel m × ℝ) (Z × ℝ) := by
  change ChartedSpace (ModelProd (LevelModel m) ℝ) (Z × ℝ)
  infer_instance

/-- The genuine cylinder comparison over the whole chosen interval:
equivariance, moment coordinate and actual coupling-form pullback. -/
def HasMomentCylinder (R₀ : Reduction (Z := Z) (B := B)
    (ψ := ψ) (w := w) (moment := moment) 0) (α : Form (LevelModel m) Z 1)
    (ε : ℝ) : Prop :=
  let U := Ioo (-ε) ε
  ∃ e : OpenPartialHomeomorph X (Z × ℝ),
    e.source = moment ⁻¹' U ∧
    e.target = {q | q.2 ∈ U} ∧
    ContMDiffOn 𝓘(ℝ, AmbientModel m) 𝓘(ℝ, LevelModel m × ℝ) ∞ e e.source ∧
    ContMDiffOn 𝓘(ℝ, LevelModel m × ℝ) 𝓘(ℝ, AmbientModel m) ∞ e.symm e.target ∧
    (∀ z : Z, e (R₀.level.inclusion z) = (z, 0)) ∧
    (∀ g p, p ∈ e.source → ψ.action g p ∈ e.source ∧
      e (ψ.action g p) = (R₀.action.action g (e p).1, (e p).2)) ∧
    ∀ p ∈ e.source, (e p).2 = moment p ∧
      (Form.pullback (E := AmbientModel m) e (couplingForm R₀.quotient R₀.reduced α) :
        Form (AmbientModel m) X 2) p = w.form p

/-- The affine family on the base, with sign fixed by dα = π*β. -/
def affineBaseTopForm (R₀ : Reduction (Z := Z) (B := B)
    (ψ := ψ) (w := w) (moment := moment) 0)
    (β : SmoothForms (E := ReducedModel m) (M := B) 2) (x : ℝ) :
    Form (ReducedModel m) B (2*m) :=
  let om : SmoothForms (E := ReducedModel m) (M := B) 2 :=
    ⟨R₀.reduced.form, R₀.reduced.isSymplectic.1⟩
  (smoothTwoFormPower (frame (2*m)) (om - x • β) m).1

/-- The native Z-integrand π*((ω₀−xβ)^m) ∧ α, before dividing by m!. -/
def orbitTopForm (R₀ : Reduction (Z := Z) (B := B)
    (ψ := ψ) (w := w) (moment := moment) 0) (α : Form (LevelModel m) Z 1)
    (β : SmoothForms (E := ReducedModel m) (M := B) 2) (x : ℝ) :
    Form (LevelModel m) Z (2*m+1) :=
  formWedge (frame (2*m+1))
    (Form.pullback (E := LevelModel m) R₀.quotient (affineBaseTopForm R₀ β x)) α

/-- The inner integral in b015 and b017, using canonical Euclidean
chart volume and the source factor 1/m!. -/
def fiberIntegralDensity (R₀ : Reduction (Z := Z) (B := B)
    (ψ := ψ) (w := w) (moment := moment) 0) (α : Form (LevelModel m) Z 1)
    (β : SmoothForms (E := ReducedModel m) (M := B) 2) (x : ℝ) : ℝ :=
  ((m.factorial : ℝ)⁻¹) * compactTopIntegral volume (frame (2*m+1)) (orbitTopForm R₀ α β x)

/-- Fixes the integration sign using the displayed positive top form
in the ordered chart coordinates, not an arbitrary atlas orientation. -/
def TopFormPositiveInAtlas {d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (RealCoordinates d) M]
    [IsManifold 𝓘(ℝ, RealCoordinates d) ∞ M]
    (A : Form (RealCoordinates d) M d) : Prop :=
  PositiveAtlas (frame d) M ∧ ∀ p : M,
    0 < topFormCoefficient (frame d) A p ((chartAt (RealCoordinates d) p) p)

/-- b006, b015–017 as a local statement on actual smooth reductions.
The affine fixed-base identification and local normal form are
geometric hypotheses, not given equalities of volumes or measures.
The conclusions are the period-one fiber integral, the RN density of
the actual DH measure, and its measurable-set Bochner formula. -/
def localDHDensityEqualsReducedVolumeStatement
    (_period : PeriodOneCircleCoordinates G) (ν : LiouvilleMeasure w) (ε : ℝ)
    (R₀ : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (R : ∀ x : Ioo (-ε) ε, Reduction (Z := Z) (B := B)
      (ψ := ψ) (w := w) (moment := moment) (x : ℝ))
    (α : Form (LevelModel m) Z 1)
    (β : SmoothForms (E := ReducedModel m) (M := B) 2) : Prop :=
  let U := Ioo (-ε) ε
  let ρ := fiberIntegralDensity R₀ α β
  let dh := duistermaatHeckmanMeasure ν moment
  0 < ε → IsRealCircleMomentMap ψ w moment → IsProperMap moment →
  IsNormalizedCircleConnection R₀.action α →
  Form.pullback (E := LevelModel m) R₀.quotient β.1 = Form.exteriorDerivative α →
  HasMomentCylinder R₀ α ε →
  (∀ x : U, (R x).reduced.form = R₀.reduced.form - (x : ℝ) • β.1) →
  (∀ x : U, TopFormPositiveInAtlas (affineBaseTopForm R₀ β x) ∧
    TopFormPositiveInAtlas (orbitTopForm R₀ α β x)) →
  (∀ x : U, ρ x = circleReducedWedgeVolume volume (frame (2*m)) (R x)) ∧
  dh.restrict U = (volume.restrict U).withDensity (fun x : ℝ => ENNReal.ofReal (ρ x)) ∧
  ∀ V : Set ℝ, MeasurableSet V → V ⊆ U →
    dh V = ENNReal.ofReal (∫ x in V, ρ x ∂volume)

#print axioms PeriodOneCircleCoordinates
#print axioms HasMomentCylinder
#print axioms orbitTopForm
#print axioms fiberIntegralDensity
#print axioms localDHDensityEqualsReducedVolumeStatement

end CannasHarness.Smooth.Ch30LocalDHDensity
