import CannasHarness.Chapter28RawOriginalFiniteMomentHalfspaces
import Mathlib.Tactic.FinCases
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.GlobalHalfspaceRawAudit.Book
open CannasHarness.Smooth
open CannasHarness.Chapter28RawToricSliceComplexSupport
open CannasHarness.Chapter28RawBookLocalIntegralMomentCone
open CannasHarness.Chapter28ActualOriginalOrbitTopology
open CannasHarness.Chapter28OriginalLocalMomentOrbitFibers
open CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates
open CannasHarness.Chapter28ContinuousIntegralMomentSection
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28OriginalIntegralMomentConeGerm
open CannasHarness.Chapter28MomentMatchingOriginalNeighborhood
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
local notation "ID" => 𝓘(ℝ,D)
variable (psi : SmoothAction D G E M) (eta : SymplecticForm E M)
  (mu : M→D→L[ℝ]ℝ) (ht : IsSymplecticToric psi eta mu) (p : M)
local notation "B" => ActualOriginalOrbitSpace psi
local notation "pr" => actualOriginalOrbitProjection psi
local notation "f" => actualOriginalOrbitMoment psi mu (originalToric_moment_invariant psi eta mu ht)


open CannasHarness.Chapter28OriginalFiniteConvexImageCover
open CannasHarness.Chapter28CompactConvexChartShrink

open CannasHarness.Chapter28OriginalCompactConvexPatches
open CannasHarness.Chapter28CompactConvexPatchGlobalization


open CannasHarness.Chapter28RawOriginalGlobalMomentConvexity
open CannasHarness.Chapter28NativeAmbientUnitCircleDirections
open CannasHarness.Chapter28ActualGlobalLocalConeGerm
open CannasHarness.Chapter28ActualNativePeriodLattice
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28ActualHermitianUnitarySlice
open CannasHarness.Chapter28RawCanonicalOrbitFiber


open CannasHarness.Chapter28RawGlobalIntegralHalfspaceGerm
open CannasHarness.Chapter28ActualFiniteHalfspaceGlobalization

open CannasHarness.Chapter28RawOriginalFiniteMomentHalfspaces
local notation "F" => actualOriginalFiniteMomentHalfspaces psi eta mu ht
example : Nonempty (FiniteHalfspacePresentation (Set.range mu)
  (fun b : D ↦ Nonempty (NativeUnitPeriodCircleDirection (G := G) b))) :=
  exists_actual_original_finite_moment_halfspaces psi eta mu ht
example : Set.range mu={v : D→L[ℝ]ℝ | ∀i,v ((F).normal i)≤(F).bound i} :=
  actualOriginalFiniteMomentHalfspaces_carrier psi eta mu ht
example (i : Fin (F).count) : Nonempty (NativeUnitPeriodCircleDirection (G := G) ((F).normal i)) :=
  actualOriginalFiniteMomentHalfspaces_native_circle psi eta mu ht i
example (i : Fin (F).count) : (F).normal i≠0 := actualOriginalFiniteMomentHalfspaces_normal_ne_zero psi eta mu ht i
example : CompactHalfspacePolytope (Set.range mu) := actual_original_moment_image_compact_halfspace_polytope psi eta mu ht
example : ∃(n : ℕ)(Y : Fin n→D)(r : ℝ),0<r ∧
  (∀i,Nonempty (NativeUnitPeriodCircleDirection (G := G) (Y i))) ∧
  Set.range mu∩Metric.ball (mu p) r={v : D→L[ℝ]ℝ | ∀i,(v-mu p) (Y i)≤0}∩Metric.ball (mu p) r :=
  actual_original_GLOBAL_integral_halfspace_germ psi eta mu ht p
example (x : M) (i : Fin (F).count) : mu x ((F).normal i)≤(F).bound i := by
  have hx : mu x∈Set.range mu := ⟨x,rfl⟩
  rw [actualOriginalFiniteMomentHalfspaces_carrier psi eta mu ht] at hx
  exact hx i
example (i : Fin (F).count) : ∃rho : Circle→ₜ*G,Function.Injective rho ∧
  ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞ (fun t : ℝ ↦ rho (Circle.exp (2*Real.pi*t))) ∧
  mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) (fun t : ℝ ↦ rho (Circle.exp (2*Real.pi*t))) 0 (1 : ℝ)=(F).normal i ∧
  (∀t : ℝ,rho (Circle.exp (2*Real.pi*t))=1 ↔ ∃m : ℤ,t=(m : ℝ)) := by
  obtain ⟨c⟩ := actualOriginalFiniteMomentHalfspaces_native_circle psi eta mu ht i
  exact ⟨c.circle,c.circle_injective,c.native_smooth,c.native_jet,c.native_time_kernel⟩
example (i : Fin (F).count) : ∃rho : Circle→ₜ*G,Function.Injective rho ∧ rho 1=1 := by
  obtain ⟨c⟩ := actualOriginalFiniteMomentHalfspaces_native_circle psi eta mu ht i
  exact ⟨c.circle,c.circle_injective,c.circle.map_one⟩
end CannasHarness.GlobalHalfspaceRawAudit.Book
namespace CannasHarness.GlobalHalfspaceRawAudit.GeneralGerm
open CannasHarness.Chapter28ActualGlobalLocalConeGerm
variable {X V : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (f : X→V) (hf : Continuous f) (hInj : Function.Injective f)
  (q : X) (W : TopologicalSpace.Opens X) (hq : q∈W)
  (C : Set V) (r : ℝ) (hr : 0<r)
  (e : W ≃ₜ {v : V | v∈C ∧ v∈Metric.ball 0 r})
  (he : ∀z : W,(e z).val=f z.val-f q)
example : ∃delta : ℝ,0<delta ∧ Set.range f∩Metric.ball (f q) delta=
  {v : V | v-f q∈C}∩Metric.ball (f q) delta :=
  actual_global_image_local_cone_ball f hf hInj q W hq C r hr e he
end CannasHarness.GlobalHalfspaceRawAudit.GeneralGerm
namespace CannasHarness.GlobalHalfspaceRawAudit.GeneralSupport
open CannasHarness.Chapter28ConvexLocalHalfspaceGlobal
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
example (P : Set V) (hP : Convex ℝ P) (x : V) (hx : x∈P) (L : V→L[ℝ]ℝ) (r : ℝ) (hr : 0<r)
  (hLocal : ∀z : V,z∈P→z∈Metric.ball x r→L (z-x)≤0) : ∀y : V,y∈P→L (y-x)≤0 :=
  actual_convex_local_halfspace_supports_global P hP x hx L r hr hLocal
example {I : Type*} (P : Set V) (hP : IsClosed P) (hne : P.Nonempty)
  (C U : I→Set V) (hC : ∀i,Convex ℝ (C i)) (hU : ∀i,IsOpen (U i))
  (hSupport : ∀i,P⊆C i) (hLocal : ∀i,C i∩U i⊆P) (hCover : P⊆⋃i,U i) : P=⋂i,C i :=
  actual_closed_set_eq_inter_supporting_pieces P hP hne C U hC hU hSupport hLocal hCover
end CannasHarness.GlobalHalfspaceRawAudit.GeneralSupport
namespace CannasHarness.GlobalHalfspaceRawAudit.GeneralFinite
open CannasHarness.Chapter28ActualFiniteHalfspaceGlobalization
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
example (P : Set (D→L[ℝ]ℝ)) (hP : IsCompact P) (hConv : Convex ℝ P) (hne : P.Nonempty) (Good : D→Prop)
  (hLocal : ∀x : D→L[ℝ]ℝ,x∈P→∃(n : ℕ)(Y : Fin n→D)(r : ℝ),0<r ∧ (∀i,Good (Y i)) ∧
    P∩Metric.ball x r={v : D→L[ℝ]ℝ | ∀i,(v-x) (Y i)≤0}∩Metric.ball x r) :
  Nonempty (FiniteHalfspacePresentation P Good) := exists_actual_finite_halfspace_presentation P hP hConv hne Good hLocal
end CannasHarness.GlobalHalfspaceRawAudit.GeneralFinite
namespace CannasHarness.GlobalHalfspaceRawAudit.Calibration
open CannasHarness.Chapter28ActualFiniteHalfspaceGlobalization
def intervalHalfspaces : FiniteHalfspacePresentation
    {v : ℝ→L[ℝ]ℝ | 0≤v 1 ∧ v 1≤1} (fun _ ↦ True) where
  count := 2
  normal := Fin.cases (-1 : ℝ) (fun _ ↦ 1)
  bound := Fin.cases 0 (fun _ ↦ 1)
  normal_good := fun _ ↦ trivial
  carrier_eq := by
    ext v
    constructor
    · intro hv i
      fin_cases i
      · change v (-1)≤0
        rw [map_neg]
        exact neg_nonpos.mpr hv.1
      · exact hv.2
    · intro hv
      have h0 := hv 0
      have h1 := hv 1
      change v (-1)≤0 at h0
      rw [map_neg] at h0
      exact ⟨neg_nonpos.mp h0,h1⟩
example : intervalHalfspaces.count=2 := rfl
example : intervalHalfspaces.normal (0 : Fin 2)=(-1 : ℝ) := rfl
example : intervalHalfspaces.normal (1 : Fin 2)=(1 : ℝ) := rfl
example : {v : ℝ→L[ℝ]ℝ | 0≤v 1 ∧ v 1≤1}=
  {v : ℝ→L[ℝ]ℝ | ∀i,v (intervalHalfspaces.normal i) ≤ intervalHalfspaces.bound i} := intervalHalfspaces.carrier_eq
example (v : ℝ→L[ℝ]ℝ) (h : v 1=2) : v∉{v : ℝ→L[ℝ]ℝ | ∀i,v (intervalHalfspaces.normal i) ≤ intervalHalfspaces.bound i} := by
  intro hv
  have h1 := hv (1 : Fin 2)
  change v 1≤1 at h1
  rw [h] at h1
  norm_num at h1
end CannasHarness.GlobalHalfspaceRawAudit.Calibration

-- ALL_NEW_AXIOM_AUDITS: all explicit new proofs/objects, constructors and data projections.
#print axioms CannasHarness.Chapter28ActualFiniteHalfspaceGlobalization.exists_actual_finite_halfspace_presentation
#print axioms CannasHarness.Chapter28ActualGlobalLocalConeGerm.actual_global_image_local_cone_ball
#print axioms CannasHarness.Chapter28ConvexLocalHalfspaceGlobal.actual_convex_local_halfspace_supports_global
#print axioms CannasHarness.Chapter28ConvexLocalHalfspaceGlobal.actual_closed_set_eq_inter_supporting_pieces
#print axioms CannasHarness.Chapter28NativeAmbientUnitCircleDirections.actual_native_period_basis_ambient_unit_circle
#print axioms CannasHarness.Chapter28RawGlobalIntegralHalfspaceGerm.actual_original_GLOBAL_integral_halfspace_germ
#print axioms CannasHarness.Chapter28RawOriginalFiniteMomentHalfspaces.exists_actual_original_finite_moment_halfspaces
#print axioms CannasHarness.Chapter28RawOriginalFiniteMomentHalfspaces.actualOriginalFiniteMomentHalfspaces_carrier
#print axioms CannasHarness.Chapter28RawOriginalFiniteMomentHalfspaces.actualOriginalFiniteMomentHalfspaces_native_circle
#print axioms CannasHarness.Chapter28RawOriginalFiniteMomentHalfspaces.actualOriginalFiniteMomentHalfspaces_normal_ne_zero
#print axioms CannasHarness.Chapter28RawOriginalFiniteMomentHalfspaces.actual_original_moment_image_compact_halfspace_polytope
#print axioms CannasHarness.Chapter28ActualFiniteHalfspaceGlobalization.FiniteHalfspacePresentation
#print axioms CannasHarness.Chapter28ActualFiniteHalfspaceGlobalization.FiniteHalfspacePresentation.mk
#print axioms CannasHarness.Chapter28ActualFiniteHalfspaceGlobalization.CompactHalfspacePolytope
#print axioms CannasHarness.Chapter28NativeAmbientUnitCircleDirections.NativeUnitPeriodCircleDirection
#print axioms CannasHarness.Chapter28NativeAmbientUnitCircleDirections.NativeUnitPeriodCircleDirection.mk
#print axioms CannasHarness.Chapter28RawOriginalFiniteMomentHalfspaces.actualOriginalFiniteMomentHalfspaces
#print axioms CannasHarness.Chapter28ActualFiniteHalfspaceGlobalization.FiniteHalfspacePresentation.count
#print axioms CannasHarness.Chapter28ActualFiniteHalfspaceGlobalization.FiniteHalfspacePresentation.normal
#print axioms CannasHarness.Chapter28ActualFiniteHalfspaceGlobalization.FiniteHalfspacePresentation.bound
#print axioms CannasHarness.Chapter28ActualFiniteHalfspaceGlobalization.FiniteHalfspacePresentation.normal_good
#print axioms CannasHarness.Chapter28ActualFiniteHalfspaceGlobalization.FiniteHalfspacePresentation.carrier_eq
#print axioms CannasHarness.Chapter28NativeAmbientUnitCircleDirections.NativeUnitPeriodCircleDirection.circle
#print axioms CannasHarness.Chapter28NativeAmbientUnitCircleDirections.NativeUnitPeriodCircleDirection.circle_injective
#print axioms CannasHarness.Chapter28NativeAmbientUnitCircleDirections.NativeUnitPeriodCircleDirection.native_smooth
#print axioms CannasHarness.Chapter28NativeAmbientUnitCircleDirections.NativeUnitPeriodCircleDirection.native_jet
#print axioms CannasHarness.Chapter28NativeAmbientUnitCircleDirections.NativeUnitPeriodCircleDirection.native_time_kernel
#print axioms CannasHarness.Chapter28NativeAmbientUnitCircleDirections.NativeUnitPeriodCircleDirection.nonzero
#print axioms CannasHarness.GlobalHalfspaceRawAudit.Calibration.intervalHalfspaces
