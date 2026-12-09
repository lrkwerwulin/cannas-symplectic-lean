import CannasHarness.CodexAIGCUnnumbered29VertexCover
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.OpenPartialHomeomorph.Basic

set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant
open Set Topology
variable {d n : ℕ}

structure Ch29VertexChartData (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) where
  point : Fin n → ℝ
  extreme : point ∈ (halfspacePolytope v bounds).extremePoints ℝ
  face : Fin n ↪ Fin d
  basis : Module.Basis (Fin n) ℤ (Fin n → ℤ)
  basis_spec : ∀ i, v (face i) = basis i
  active : ∀ i, dualProjection v point i = bounds i ↔ i ∈ range face

variable {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}

def ch29VertexSourceOpens (c : Ch29VertexChartData v bounds) :
    TopologicalSpace.Opens (ch29KernelOrbitQuotient v bounds) :=
  ⟨ch29VertexQuotientPatch v bounds c.face, ch29VertexQuotientPatch_isOpen v bounds c.face⟩

def ch29VertexTargetOpens (c : Ch29VertexChartData v bounds) :
    TopologicalSpace.Opens (Fin n → ℂ) :=
  ⟨ch29SliceCoordinateDomain v bounds c.face c.basis c.basis_spec,
    ch29SliceCoordinateDomain_isOpen v bounds c.face c.basis c.basis_spec⟩

private theorem ch29VertexTarget_zero (c : Ch29VertexChartData v bounds) :
    (0 : Fin n → ℂ) ∈ ch29VertexTargetOpens c := by
  apply ch29Zero_mem_sliceCoordinateDomain v bounds c.face c.basis c.basis_spec c.point c.extreme.1
  exact c.active

def ch29VertexHomeomorphSourceToTarget (c : Ch29VertexChartData v bounds) :
    ch29VertexSourceOpens c ≃ₜ ch29VertexTargetOpens c :=
  ch29VertexQuotientHomeomorph v bounds c.face c.basis c.basis_spec

def ch29VertexSourceInclusion (c : Ch29VertexChartData v bounds) :
    OpenPartialHomeomorph (ch29VertexSourceOpens c) (ch29KernelOrbitQuotient v bounds) :=
  letI : Nonempty (ch29VertexSourceOpens c) :=
    ⟨(ch29VertexHomeomorphSourceToTarget c).symm ⟨0,ch29VertexTarget_zero c⟩⟩
  (ch29VertexSourceOpens c).openPartialHomeomorphSubtypeCoe inferInstance

def ch29VertexTargetInclusion (c : Ch29VertexChartData v bounds) :
    OpenPartialHomeomorph (ch29VertexTargetOpens c) (Fin n → ℂ) :=
  letI : Nonempty (ch29VertexTargetOpens c) := ⟨⟨0,ch29VertexTarget_zero c⟩⟩
  (ch29VertexTargetOpens c).openPartialHomeomorphSubtypeCoe inferInstance

/-- Actual vertex chart as a Mathlib open partial homeomorphism with
the already established orbit quotient topology. -/
def ch29VertexPartialHomeomorph (c : Ch29VertexChartData v bounds) :
    OpenPartialHomeomorph (ch29KernelOrbitQuotient v bounds) (Fin n → ℂ) :=
  ((ch29VertexSourceInclusion c).symm.trans
    (ch29VertexHomeomorphSourceToTarget c).toOpenPartialHomeomorph).trans
      (ch29VertexTargetInclusion c)

theorem ch29VertexPartialHomeomorph_source (c : Ch29VertexChartData v bounds) :
    (ch29VertexPartialHomeomorph c).source = ch29VertexQuotientPatch v bounds c.face := by
  unfold ch29VertexPartialHomeomorph
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
  simp only [OpenPartialHomeomorph.symm_source, Homeomorph.toOpenPartialHomeomorph_source,
    ch29VertexTargetInclusion, ch29VertexSourceInclusion,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target,
    preimage_univ, inter_univ]
  rfl

theorem ch29VertexPartialHomeomorph_target (c : Ch29VertexChartData v bounds) :
    (ch29VertexPartialHomeomorph c).target =
      ch29SliceCoordinateDomain v bounds c.face c.basis c.basis_spec := by
  unfold ch29VertexPartialHomeomorph
  rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.trans_target]
  simp only [OpenPartialHomeomorph.symm_target, Homeomorph.toOpenPartialHomeomorph_target,
    ch29VertexTargetInclusion, ch29VertexSourceInclusion,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target,
    preimage_univ, inter_univ]
  rfl

theorem ch29VertexPartialHomeomorph_cover
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (u : ch29KernelOrbitQuotient v bounds) :
    ∃ c : Ch29VertexChartData v bounds, u ∈ (ch29VertexPartialHomeomorph c).source := by
  obtain ⟨p,hp,f,b,hb,hact,hu⟩ := ch29EveryOrbit_mem_vertexQuotientPatch v bounds hD hF u
  exact ⟨⟨p,hp,f,b,hb,hact⟩, by simpa [ch29VertexPartialHomeomorph_source] using hu⟩

/-- A charted space on the actual kernel orbit quotient. Smooth overlap
compatibility is intentionally a separate theorem. -/
def ch29VertexChartedSpace
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    ChartedSpace (Fin n → ℂ) (ch29KernelOrbitQuotient v bounds) where
  atlas := range ch29VertexPartialHomeomorph
  chartAt u := ch29VertexPartialHomeomorph (ch29VertexPartialHomeomorph_cover hD hF u).choose
  mem_chart_source u := (ch29VertexPartialHomeomorph_cover hD hF u).choose_spec
  chart_mem_atlas u := ⟨(ch29VertexPartialHomeomorph_cover hD hF u).choose,rfl⟩

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch29VertexChartedSpace
