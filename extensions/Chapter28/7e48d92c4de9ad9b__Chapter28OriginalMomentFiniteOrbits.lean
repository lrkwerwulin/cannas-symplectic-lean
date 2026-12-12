import CannasHarness.Chapter28OriginalCircleSemifree
import CannasHarness.Chapter28MomentProductFibers

/-! Every ORIGINAL compact effective Hamiltonian circle-surface moment
fiber is a finite union of actual orbits. This is a genuine global
conclusion, but does NOT silently substitute 'single orbit' for 'finite'. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalMomentFiniteOrbits
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter28OriginalCircleCriticalLocus
open CannasHarness.Chapter28CompactOriginalCircleMoment
open CannasHarness.Chapter28OriginalCircleSemifree
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductFibers
local notation "MI" => 𝓘(ℝ,ℂ)
local notation "RI" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]

omit [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M] in
/-- The exact actual unit-period readout loses no covector information. -/
theorem scalar_moment_eq_iff (μ : M → CircleModel →L[ℝ] ℝ) (p q : M) :
    μ p generatorModel = μ q generatorModel ↔ μ p = μ q := by
  constructor
  · intro h
    ext X
    have hX := unitLieCoordinate_smul_generator X
    calc
      μ p X = μ p (unitLieCoordinate X • generatorModel) := congrArg (μ p) hX.symm
      _ = unitLieCoordinate X • μ p generatorModel := map_smul _ _ _
      _ = unitLieCoordinate X • μ q generatorModel := congrArg (fun t : ℝ ↦ unitLieCoordinate X • t) h
      _ = μ q (unitLieCoordinate X • generatorModel) := (map_smul _ _ _).symm
      _ = μ q X := congrArg (μ q) hX
  · exact fun h ↦ congrArg (fun L : CircleModel →L[ℝ] ℝ ↦ L generatorModel) h

/-- Actual original scalar moment smoothness comes from the actual full
moment map, not from an assumed radial normal expression. -/
theorem scalar_moment_contMDiff
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ) :
    ContMDiff MI RI ∞ (fun q ↦ μ q generatorModel) :=
  (show (CircleModel →L[ℝ] ℝ) →L[ℝ] ℝ from
    ContinuousLinearMap.apply ℝ ℝ generatorModel).contDiff.contMDiff.comp hm.smooth

/-- Equivariance and the literal abelian adjoint imply genuine orbit
invariance of the ORIGINAL vector moment map. -/
theorem originalCircle_moment_invariant
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ) (u : Circle) (p : M) :
    μ (ψ.action u p) = μ p := by
  ext X
  exact (hm.equivariant u p X).trans (congrArg (μ p) (circle_adjoint_eq u⁻¹ X))

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Around EVERY original point, including singular fixed points, the
whole local scalar level is precisely one ACTUAL full-Circle orbit.
The neighborhood, regularity or singular normal chart is not supplied. -/
theorem original_local_moment_fiber_orbit
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      {q | q ∈ U ∧ μ q generatorModel = μ p generatorModel} = ψ.orbit p := by
  let H : M → ℝ := fun q ↦ μ q generatorModel
  have hH : ContMDiff MI RI 1 H := (scalar_moment_contMDiff ψ η μ hm).of_le (by simp)
  have hHam (q : M) (v : ℂ) : mfderiv MI RI H q v = η.form q ![ψ.fundamental generatorModel q,v] :=
    hm.hamiltonian generatorModel q v
  by_cases hp : ∀ u : Circle, ψ.action u p = p
  · have hd := (original_moment_critical_iff_fixed ψ η H hHam p).mpr hp
    obtain ⟨U,hU,hpU,hStrict⟩ := original_critical_strict_extremum ψ η hEff hη H hH hHam p hd
    refine ⟨U,hU,hpU,?_⟩
    ext q
    constructor
    · rintro ⟨hq,he⟩
      have hqp : q = p := by
        by_contra hne
        rcases hStrict with hlt|hgt
        · exact (hlt q hq hne).ne he
        · exact (hgt q hq hne).ne he.symm
      refine ⟨1,?_⟩
      change ψ.action 1 p = q
      exact (ψ.one p).trans hqp.symm
    · rintro ⟨u,rfl⟩
      change ψ.action u p ∈ {q | q ∈ U ∧ μ q generatorModel = μ p generatorModel}
      rw [hp u]
      exact ⟨hpU,rfl⟩
  · obtain ⟨C⟩ := exists_equivariantMomentProduct ψ η μ (originalCircle_toric ψ η μ hm hη hEff) p
      (originalCircle_regular_of_nonfixed ψ η μ hm p hp)
    refine ⟨C.product.target,C.product.open_target,region_contains_original_point C,?_⟩
    have hsec : momentSection C (μ p) = p := C.center
    have he := moment_fiber_in_region_eq_orbit C C.base_center
    rw [hsec] at he
    rw [← he]
    ext q
    change (q ∈ C.product.target ∧ μ q generatorModel = μ p generatorModel) ↔
      (μ q = μ p ∧ q ∈ C.product.target)
    constructor
    · rintro ⟨hq,hμ⟩
      exact ⟨(scalar_moment_eq_iff μ q p).mp hμ,hq⟩
    · rintro ⟨hμ,hq⟩
      exact ⟨hq,(scalar_moment_eq_iff μ q p).mpr hμ⟩

/-- A whole ORIGINAL fiber is a finite union of whole actual Circle
orbits. The finite representatives are original points of that same
fiber. No original level connectedness is assumed or claimed here. -/
theorem original_moment_fiber_finite_orbit_union
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) (c : ℝ) :
    ∃ P : Set M, P.Finite ∧ P ⊆ (fun q ↦ μ q generatorModel) ⁻¹' {c} ∧
      (fun q ↦ μ q generatorModel) ⁻¹' {c} = ⋃ p ∈ P, ψ.orbit p := by
  let H : M → ℝ := fun q ↦ μ q generatorModel
  let F : Set M := H ⁻¹' {c}
  have hFc : IsCompact F := (isClosed_singleton.preimage (scalar_moment_contMDiff ψ η μ hm).continuous).isCompact
  choose U ho hp hLocal using original_local_moment_fiber_orbit ψ η μ hm hη hEff
  obtain ⟨P,hPF,hP,hCover⟩ := hFc.elim_finite_subcover_image (fun p _ ↦ ho p) (by
    intro q hq
    exact mem_iUnion₂.mpr ⟨q,hq,hp q⟩)
  refine ⟨P,hP,hPF,?_⟩
  apply subset_antisymm
  · intro q hq
    obtain ⟨p,hpP,hqU⟩ := mem_iUnion₂.mp (hCover hq)
    apply mem_iUnion₂.mpr
    refine ⟨p,hpP,?_⟩
    rw [← hLocal p]
    exact ⟨hqU,(show H q = c from hq).trans (show H p = c from hPF hpP).symm⟩
  · rintro q hq
    obtain ⟨p,hpP,u,rfl⟩ := mem_iUnion₂.mp hq
    change μ (ψ.action u p) generatorModel = c
    rw [originalCircle_moment_invariant ψ η μ hm]
    exact hPF hpP

/-- Precise remaining seam: IF one supplies original level
preconnectedness, the already proved local orbit geometry makes that
whole original level a SINGLE orbit. The premise is explicit. -/
theorem connected_original_moment_fiber_single_orbit
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) (p : M)
    (hConn : IsPreconnected ((fun q ↦ μ q generatorModel) ⁻¹' {μ p generatorModel})) :
    (fun q ↦ μ q generatorModel) ⁻¹' {μ p generatorModel} = ψ.orbit p := by
  let F : Set M := (fun q ↦ μ q generatorModel) ⁻¹' {μ p generatorModel}
  letI : PreconnectedSpace F := isPreconnected_iff_preconnectedSpace.mp hConn
  obtain ⟨U,hU,hpU,hLocal⟩ := original_local_moment_fiber_orbit ψ η μ hm hη hEff p
  let O : Set F := (Subtype.val : F → M) ⁻¹' ψ.orbit p
  have hOe : O = (Subtype.val : F → M) ⁻¹' U := by
    ext q
    change q.val ∈ ψ.orbit p ↔ q.val ∈ U
    rw [← hLocal]
    exact and_iff_left q.property
  have hOo : IsOpen O := by rw [hOe];exact hU.preimage continuous_subtype_val
  have hc : Continuous (fun u : Circle ↦ ψ.action u p) :=
    (ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)).continuous
  have hOc : IsClosed O := (isCompact_range hc).isClosed.preimage continuous_subtype_val
  have hOu : O = univ := (IsClopen.eq_univ ⟨hOc,hOo⟩) ⟨⟨p,rfl⟩,1,ψ.one p⟩
  ext q
  constructor
  · intro hq
    exact (show (⟨q,hq⟩ : F) ∈ O by rw [hOu];trivial)
  · rintro ⟨u,rfl⟩
    change μ (ψ.action u p) generatorModel = μ p generatorModel
    rw [originalCircle_moment_invariant ψ η μ hm]

end CannasHarness.Chapter28OriginalMomentFiniteOrbits
