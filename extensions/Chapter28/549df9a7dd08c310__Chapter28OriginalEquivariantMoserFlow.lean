import CannasHarness.Chapter28OriginalInvariantMoserPackage
import CannasHarness.Chapter28ActualLocalAllWindowFlow

/-! The RAW original compact-group symplectic fixed point now has an
ACTUAL local all-window Moser flow. Equivariance is proved by actual
ODE uniqueness after invariant tube shrinking; the auxiliary compact
cutoff is not silently assumed invariant. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalEquivariantMoserFlow
open CannasHarness.Smooth
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28InvariantRadialPrimitive
open CannasHarness.Chapter28NativeInvariantMoserField
open CannasHarness.Chapter28OriginalInvariantMoserPackage
open CannasHarness.Chapter28ActualLocalAllWindowFlow
open CannasHarness.Chapter28NativeCompactEuclideanFlow

section InnerTube
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Actual compact-time continuity gives a SINGLE smaller initial domain
whose trajectories stay in ANY specified true open origin neighborhood
inside the already constructed tube. No trajectory-stability premise. -/
theorem exists_common_inner_path_domain {X : ℝ × E → E} {U : Set E}
    (C : ActualAllWindowFlow X U) {L : Set E} (hL : IsOpen L) (h0L : (0 : E) ∈ L) :
    ∃ B : Set E, IsOpen B ∧ (0 : E) ∈ B ∧ B ⊆ C.domain ∧
      ∀ t ∈ closedWindow, ∀ x ∈ B, actualTimeMap C (t,x) ∈ L := by
  let O : Set (ℝ × E) := actualTimeMap C ⁻¹' L
  have hO : IsOpen O := hL.preimage (actualTimeMap_smooth C).continuous
  have hLine : closedWindow ×ˢ ({0} : Set E) ⊆ O := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have hx0 : x = 0 := mem_singleton_iff.mp hx
    subst x
    have he := congrArg Prod.snd (C.center t (closedWindow_subset_clockWindow ht))
    change actualTimeMap C (t,0) = 0 at he
    change actualTimeMap C (t,0) ∈ L
    rwa [he]
  obtain ⟨S,B,_hS,hB,hIS,h0B,hSB⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hO hLine
  refine ⟨B ∩ C.domain,hB.inter C.domain_open,⟨h0B (mem_singleton 0),C.domain_zero⟩,
    inter_subset_right,?_⟩
  intro t ht x hx
  exact hSB (show (t,x) ∈ S ×ˢ B from ⟨hIS ht,hx.1⟩)
end InnerTube

variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] in
/-- The earlier uniquely solved field is covariant on the whole open
clock strip, derived from its actual all-time pencil and primitive. -/
theorem actualMoserVector_clock_covariant {ψ : SmoothAction D G E M} {η : SymplecticForm E M}
    {p : M} {hp : ∀ g : G, ψ.action g p = p}
    (P : ActualInvariantMoserPackage ψ η p hp) (g : G) (t : ℝ) (ht : t ∈ clockWindow)
    (x : E) (hx : x ∈ P.domain) :
    fixedTangentRepresentation ψ p hp g (nativeMoserVector (modelCoefficient P.model) (t,x)) =
      nativeMoserVector (modelCoefficient P.model) (t,fixedTangentRepresentation ψ p hp g x) := by
  let R := fixedTangentRepresentation ψ p hp
  let W := modelCoefficient P.model
  have ht' : t ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hZero (a b : E) : W 0 ![R g a,R g b] = W 0 ![a,b] := by
    have h0c := P.subset_chart P.origin_mem
    have hh := P.model.coefficient_invariant g 0 h0c a b
    change W (R g (0 : E)) ![R g a,R g b] = W 0 ![a,b] at hh
    simpa only [map_zero] using hh
  have hInv (a b : E) : W (R g x) ![R g a,R g b] = W x ![a,b] :=
    P.model.coefficient_invariant g x (P.subset_chart hx) a b
  exact nativeMoserVector_covariant R W g x t (P.regular (t,x) ⟨ht',hx⟩)
    (P.regular (t,R g x) ⟨ht',P.invariant g hx⟩)
    (pencilFlat_covariant R W g x t hZero hInv) (P.primitive_invariant g x hx)

/-- Actual flow and common invariant domain, all derived from original
geometry. This structure still makes NO symplectic pullback conclusion. -/
structure ActualOriginalEquivariantMoserFlow (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
    (p : M) (hp : ∀ g : G, ψ.action g p = p) where
  package : ActualInvariantMoserPackage ψ η p hp
  localFlow : ActualAllWindowFlow (nativeMoserVector (modelCoefficient package.model)) package.domain
  domain : Set E
  domain_open : IsOpen domain
  origin_mem : (0 : E) ∈ domain
  subset_flow_domain : domain ⊆ localFlow.domain
  invariant : ∀ g : G, MapsTo (fixedTangentRepresentation ψ p hp g) domain domain
  equivariant : ∀ g : G, ∀ t ∈ openWindow, ∀ x ∈ domain,
    fixedTangentRepresentation ψ p hp g (actualTimeMap localFlow (t,x)) =
      actualTimeMap localFlow (t,fixedTangentRepresentation ψ p hp g x)

/-- RAW original theorem: TRUE all-[0,1] time-open local flow and actual
compact-group equivariance. The cutoff need NOT be invariant: true path
invariance is obtained by two compact/invariant shrinkings, and actual
ODE uniqueness proves the comparison on the entire common window. -/
theorem exists_actual_original_equivariant_moser_flow
    (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
    (p : M) (hp : ∀ g : G, ψ.action g p = p) (hη : ψ.IsSymplectic η) :
    Nonempty (ActualOriginalEquivariantMoserFlow ψ η p hp) := by
  obtain ⟨P⟩ := exists_actual_original_invariant_moser_package ψ η p hp hη
  let R := fixedTangentRepresentation ψ p hp
  let X := nativeMoserVector (modelCoefficient P.model)
  obtain ⟨C⟩ := exists_actual_all_window_flow P.domain_open P.origin_mem X P.vector_smooth
    (fun t _ht ↦ P.vector_center t)
  have hR : Continuous (fun g : G ↦ (R g).toContinuousLinearMap) :=
    (fixedTangentRepresentation_contMDiff ψ p hp).continuous
  have hJoint : Continuous (fun q : G × E ↦ R q.1 q.2) :=
    (hR.comp continuous_fst).clm_apply continuous_snd
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp C.tube_open (0 : E) C.tube_zero
  let L := invariantRadialDomain R r
  have hL : IsOpen L := invariantRadialDomain_isOpen R r hJoint
  have h0L : (0 : E) ∈ L := invariantRadialDomain_zero R hr
  have hLN : L ⊆ C.tube := (invariantRadialDomain_subset_ball R r).trans hBall
  have hLinv (g : G) : MapsTo (R g) L L := fun x hx ↦ (invariantRadialDomain_invariant R r g x).mpr hx
  obtain ⟨B,hB,h0B,hBC,hPaths⟩ := exists_common_inner_path_domain C hL h0L
  obtain ⟨s,hs,hBallB⟩ := Metric.isOpen_iff.mp hB (0 : E) h0B
  let A := invariantRadialDomain R s
  have hA : IsOpen A := invariantRadialDomain_isOpen R s hJoint
  have h0A : (0 : E) ∈ A := invariantRadialDomain_zero R hs
  have hAB : A ⊆ B := (invariantRadialDomain_subset_ball R s).trans hBallB
  have hAC : A ⊆ C.domain := hAB.trans hBC
  have hAinv (g : G) : MapsTo (R g) A A := fun x hx ↦ (invariantRadialDomain_invariant R s g x).mpr hx
  refine ⟨⟨P,C,A,hA,h0A,hAC,hAinv,?_⟩⟩
  intro g t ht x hx
  let γ : ℝ → ℝ × E := fun u ↦ (u,R g (actualTimeMap C (u,x)))
  have hγ : IsMIntegralCurveOn (I := 𝓘(ℝ,ℝ × E)) γ C.field openWindow := by
    intro u hu
    have hClock : u ∈ clockWindow := closedWindow_subset_clockWindow (Ioo_subset_Icc_self hu)
    have hpL : actualTimeMap C (u,x) ∈ L := hPaths u (Ioo_subset_Icc_self hu) x (hAB hx)
    have hpN : R g (actualTimeMap C (u,x)) ∈ C.tube := hLN (hLinv g hpL)
    have hActual : C.field (γ u) = (1,X (u,R g (actualTimeMap C (u,x)))) :=
      C.field_actual (γ u) ⟨hClock,hpN⟩
    have hd := (R g).hasFDerivAt.comp_hasDerivAt u (actualTimeMap_equation C u hu x (hAC hx))
    have hCov := actualMoserVector_clock_covariant P g u hClock
      (actualTimeMap C (u,x)) (C.tube_subset (hLN hpL))
    have hD : HasDerivAt γ (1,X (u,R g (actualTimeMap C (u,x)))) u :=
      (hasDerivAt_id u).prodMk (hd.congr_deriv hCov)
    rw [hActual]
    exact hD.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  have hρ : IsMIntegralCurveOn (I := 𝓘(ℝ,ℝ × E))
      (fun u ↦ C.ambient.atTime u (0,R g x)) C.field openWindow := by
    intro u _hu
    exact (C.ambient_derivative u (0,R g x)).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  have hInit : γ 0 = C.ambient.atTime 0 (0,R g x) := by
    rw [C.ambient.starts]
    change ((0 : ℝ),R g (actualTimeMap C (0,x))) = (0,R g x)
    rw [actualTimeMap_initial]
  have he := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (show (0 : ℝ) ∈ Ioo (-1/4 : ℝ) (5/4) from ⟨by norm_num,by norm_num⟩)
    ((coefficient_native_smooth C.field C.field_smooth).of_le (by simp)) hγ hρ hInit ht
  exact congrArg Prod.snd he

end CannasHarness.Chapter28OriginalEquivariantMoserFlow
