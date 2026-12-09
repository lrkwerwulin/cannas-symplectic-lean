import CannasHarness.Chapter04RegularizedAction
import CannasHarness.CodexAIGCUnnumbered04
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic.Ring

/-! # Book signed endpoint equations for the exact negative squared distance

Cannas da Silva HW4 item 3, printed pp.27–28 / PDF35:b007 and
PDF36. A family of actual constant-speed distance realizers determines
the true unit-interval energy. Given the genuine endpoint first
variation of that energy, prove the two signed covector identities and
the exact signed relation. Global existence, regularity, and uniqueness
for the initial-value geodesic flow are not assumed proved here. -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth.Ch04ArcLength
open CannasHarness.Smooth.Ch04RegularizedAction

namespace CannasHarness.Smooth.Ch04SignedDistance

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "IBase" => 𝓘(ℝ, E)
local notation "IReal" => 𝓘(ℝ, ℝ)

def negativeHalfSquaredDistance (g : SmoothRiemannianMetric E M) (p : M × M) : ℝ :=
  -((riemannianDistance g p.1 p.2) ^ 2) / 2

/-- A particular choice of actual paths, not an arbitrary energy
function. This is the distance-realizing path data before any claim
of smooth dependence on its endpoints. -/
structure ConstantSpeedRealizingFamily (g : SmoothRiemannianMetric E M) where
  path : M × M → ℝ → M
  start_at : ∀ p, path p 0 = p.1
  end_at : ∀ p, path p 1 = p.2
  smooth_path : ∀ p, ContMDiffOn IReal IBase ∞ (path p) (Icc 0 1)
  length_eq_distance : ∀ p, riemannianLength g (path p) = riemannianDistance g p.1 p.2
  const_speed : ∀ p t, t ∈ Ioo (0 : ℝ) 1 →
    intervalSpeed g.metric (path p) 0 1 t = riemannianLength g (path p)

/-- This is the literal action, not a substituted distance function. -/
def realizingAction (g : SmoothRiemannianMetric E M) (F : ConstantSpeedRealizingFamily g)
    (p : M × M) : ℝ := intervalAction g.metric (F.path p) 0 1

theorem realizingAction_eq_squaredDistance (g : SmoothRiemannianMetric E M)
    (F : ConstantSpeedRealizingFamily g) (p : M × M) :
    realizingAction g F p = (riemannianDistance g p.1 p.2) ^ 2 := calc
  _ = ∫ _ in (0 : ℝ)..1, (riemannianLength g (F.path p)) ^ 2 := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    exact congrArg (fun s : ℝ ↦ s ^ 2) (F.const_speed p t ht)
  _ = _ := by
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul,F.length_eq_distance]

theorem negativeHalfSquaredDistance_eq_energy (g : SmoothRiemannianMetric E M)
    (F : ConstantSpeedRealizingFamily g) (p : M × M) :
    negativeHalfSquaredDistance g p = (-(1 / 2 : ℝ)) • realizingAction g F p := by
  rw [negativeHalfSquaredDistance,realizingAction_eq_squaredDistance,smul_eq_mul]
  ring

variable [FiniteDimensional ℝ E]

/-- Lower the model tangent vector against the actual book metric,
into the actual cotangent fiber. -/
def metricCovector (g : RiemannianMetric E M) (x : M) (v : E) : CotangentFiber E M x :=
  let L : E →ₗ[ℝ] ℝ := (g x).bilinear v
  (⟨L,L.continuous_of_finiteDimensional⟩ : E →L[ℝ] ℝ)

def initialCovector (g : SmoothRiemannianMetric E M)
    (F : ConstantSpeedRealizingFamily g) (p : M × M) : CotangentFiber E M p.1 :=
  metricCovector g.metric p.1 (intervalVelocity (E := E) (F.path p) 0 1 0)

def terminalCovector (g : SmoothRiemannianMetric E M)
    (F : ConstantSpeedRealizingFamily g) (p : M × M) : CotangentFiber E M p.2 :=
  metricCovector g.metric p.2 (intervalVelocity (E := E) (F.path p) 0 1 1)

/-- The exact remaining geometric input: derivative in each endpoint
of the actual action of the prescribed realizing family. These are
energy derivatives, not the signed distance conclusion itself. -/
def EndpointEnergyVariation (g : SmoothRiemannianMetric E M)
    (F : ConstantSpeedRealizingFamily g) : Prop :=
  ∀ p : M × M,
    HasMFDerivAt IBase IReal (fun x ↦ realizingAction g F (x,p.2)) p.1
      ((-2 : ℝ) • initialCovector g F p) ∧
    HasMFDerivAt IBase IReal (fun y ↦ realizingAction g F (p.1,y)) p.2
      ((2 : ℝ) • terminalCovector g F p)

/-- The two literal signed equations of the book, with the endpoint
derivative hypothesis spelled out for the genuine action family. -/
theorem negativeHalfSquaredDistance_signed_partials (g : SmoothRiemannianMetric E M)
    (F : ConstantSpeedRealizingFamily g) (hFV : EndpointEnergyVariation g F) (p : M × M) :
    partialX (negativeHalfSquaredDistance g) p.1 p.2 = initialCovector g F p ∧
      -partialY (negativeHalfSquaredDistance g) p.1 p.2 = terminalCovector g F p := by
  obtain ⟨hLeft,hRight⟩ := hFV p
  have hL : HasMFDerivAt IBase IReal (fun x ↦ negativeHalfSquaredDistance g (x,p.2)) p.1
      ((-(1 / 2 : ℝ)) • ((-2 : ℝ) • initialCovector g F p)) :=
    (hLeft.const_smul (-(1 / 2 : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ negativeHalfSquaredDistance_eq_energy g F (x,p.2))
  have hR : HasMFDerivAt IBase IReal (fun y ↦ negativeHalfSquaredDistance g (p.1,y)) p.2
      ((-(1 / 2 : ℝ)) • ((2 : ℝ) • terminalCovector g F p)) :=
    (hRight.const_smul (-(1 / 2 : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ negativeHalfSquaredDistance_eq_energy g F (p.1,y))
  have hA : partialX (negativeHalfSquaredDistance g) p.1 p.2 = initialCovector g F p := calc
    _ = _ := hL.mfderiv
    _ = _ := by rw [smul_smul,show -(1 / 2 : ℝ) * (-2 : ℝ) = 1 by norm_num,one_smul]
  have hB : partialY (negativeHalfSquaredDistance g) p.1 p.2 = -terminalCovector g F p := calc
    _ = _ := hR.mfderiv
    _ = _ := by
      rw [smul_smul,show -(1 / 2 : ℝ) * 2 = -1 by norm_num]
      change (-1 : ℝ) • terminalCovector g F p = -terminalCovector g F p
      exact neg_one_smul ℝ (terminalCovector g F p)
  exact ⟨hA,(congrArg Neg.neg hB).trans (neg_neg _)⟩

/-- The actual two endpoint points of the cotangent bundle. -/
def metricEndpointPair (g : SmoothRiemannianMetric E M)
    (F : ConstantSpeedRealizingFamily g) (p : M × M) : CotangentBundle E M × CotangentBundle E M :=
  (⟨p.1,initialCovector g F p⟩,⟨p.2,terminalCovector g F p⟩)

/-- The exact signed relation is the range of actual metric endpoint
pairs. Turning this relation into the graph of the geodesic flow
requires the further initial-value and smooth invertibility results. -/
theorem generatingRelation_eq_metricEndpointPairs (g : SmoothRiemannianMetric E M)
    (F : ConstantSpeedRealizingFamily g) (hFV : EndpointEnergyVariation g F) :
    generatingCotangentRelation (negativeHalfSquaredDistance g) =
      Set.range (metricEndpointPair g F) := by
  ext z
  constructor
  · rcases z with ⟨⟨x,p⟩,⟨y,q⟩⟩
    intro h
    change p = partialX (negativeHalfSquaredDistance g) x y ∧
      q = -partialY (negativeHalfSquaredDistance g) x y at h
    have hs := negativeHalfSquaredDistance_signed_partials g F hFV (x,y)
    refine ⟨(x,y), Prod.ext ?_ ?_⟩
    · exact congrArg (fun xi : CotangentFiber E M x ↦ (⟨x,xi⟩ : CotangentBundle E M))
        (h.1.trans hs.1).symm
    · exact congrArg (fun eta : CotangentFiber E M y ↦ (⟨y,eta⟩ : CotangentBundle E M))
        (h.2.trans hs.2).symm
  · rintro ⟨p,hp⟩
    rw [← hp]
    have hs := negativeHalfSquaredDistance_signed_partials g F hFV p
    change initialCovector g F p = partialX (negativeHalfSquaredDistance g) p.1 p.2 ∧
      terminalCovector g F p = -partialY (negativeHalfSquaredDistance g) p.1 p.2
    exact ⟨hs.1.symm,hs.2.symm⟩

end CannasHarness.Smooth.Ch04SignedDistance
